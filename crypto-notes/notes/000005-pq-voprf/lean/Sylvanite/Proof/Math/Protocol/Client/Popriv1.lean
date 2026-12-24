import Sylvanite.Proof.Math.Protocol.Closed
/-!
Lemmas for POPRIV1: programs that no continuation tells apart (`OutEq`), direct evaluation at every input, and that
the honest reply, finalized, is direct evaluation.
-/
open PMF ENNReal
namespace Sylvanite
open Sylvanite.Comp hiding pure bind

/-! ### Programs that no continuation tells apart -/
section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] (D : ∀ q, PMF (R q)) {α β : Type}

def OutEq (c c' : Comp Q R α) : Prop :=
  ∀ (γ : Type) (k : α → Comp Q R γ) L, out D (c >>= k) L = out D (c' >>= k) L

variable {D}
theorem OutEq.refl (c : Comp Q R α) : OutEq D c c := fun _ _ _ => rfl
theorem OutEq.trans {a b c : Comp Q R α} (h : OutEq D a b) (h' : OutEq D b c) : OutEq D a c :=
  fun γ k L => (h γ k L).trans (h' γ k L)

theorem OutEq.bind {c c' : Comp Q R α} {f f' : α → Comp Q R β} (h : OutEq D c c')
    (hf : ∀ a, OutEq D (f a) (f' a)) : OutEq D (c >>= f) (c' >>= f') := fun γ k L => by
  rw [bind_assoc, bind_assoc, h]
  exact out_congr D _ (fun a L => hf a γ k L) L

theorem OutEq.out {c c' : Comp Q R α} (h : OutEq D c c') (L) : out D c L = out D c' L := by
  simpa using h α pure L

/-- After `c`, two programs that give one value under every fixed oracle are interchangeable. -/
theorem OutEq.replace [∀ q, Nonempty (R q)] (c : Comp Q R α) {d d' : α → Comp Q R β}
    (h : ∀ (H : ∀ q, R q), ∀ a ∈ (c.eval H).support, ∀ b ∈ ((d a).eval H).support,
      ∀ b' ∈ ((d' a).eval H).support, b = b') : OutEq D (c >>= d) (c >>= d') := fun γ k L => by
  let t : Comp Q R (β × β) := c >>= fun a => d a >>= fun b => (b, ·) <$> d' a
  have e1 : Sylvanite.out D (c >>= d >>= k) L = Sylvanite.out D (t >>= fun o => k o.1) L := by
    simp only [t, bind_assoc, bind_map_left]
    exact out_congr D _ (fun a L => out_congr D _ (fun b L => (out_drop D _ _ L).symm) L) L
  have e2 : Sylvanite.out D (c >>= d' >>= k) L = Sylvanite.out D (t >>= fun o => k o.2) L := by
    simp only [t, bind_assoc, bind_map_left]
    exact out_congr D _ (fun a L => (out_drop D _ _ L).symm) L
  rw [e1, e2, out_bind, out_bind]
  refine bind_congr_support _ fun o ho => ?_
  have := mem_eval_of_run D t L o ho (Log.overlay o.2 fun _ => Classical.arbitrary _)
    fun q r e => by simp [Log.overlay, e]
  simp only [t, eval_bind, eval_map, mem_support_bind_iff, mem_support_map_iff] at this
  obtain ⟨a, ha, b, hb, b', hb', e⟩ := this
  rw [← e, h _ a ha b hb b' hb']
end

namespace Suite
open Params
variable {S : Suite}

/-- Direct evaluation at every input; `none` if it fails at one. -/
noncomputable def directAll (sk : S.ServerKey) (tag : S.H.Tag) (x : S.Inputs) :
    S.M (Option S.Outputs) :=
  (fun v => if ∀ i, (v i).isSome then some fun i => (v i).getD (Classical.arbitrary _) else none) <$>
    forFin fun i => S.direct sk tag (x i)

/-- Facts about a request and client state built by Blind under the fixed oracle `H`: the tag hash, nonzero points,
encryption coins, the proof and the state. -/
def BlindFacts (H : ∀ q, S.R q) (ck : S.ClientKey) (tag : S.H.Tag) (inputs : S.Inputs)
    (req : S.Request) (st : S.ClientState) : Prop :=
  ∃ h x sel c, S.H.toH (H (.inl (.ht ck.kid tag))) = some h ∧
    (∀ i, x i = S.H.toX (H (.inl (.h1 ck.kid tag (inputs i)))) ∧ x i ≠ 0) ∧
    some c ∈ (S.encCoins h (S.slotX x sel)).support ∧ req.ct = c.ct ck.K ∧
    c.wit.Short ck.K h req.ct ∧
    some req.π ∈ ((S.cl.prove ⟨ck.kid, tag, h, req.ct⟩ ck.K c.wit c.mask).eval
      fun q => H (.inr (.inl q))).support ∧
    st = ⟨ck.kid, tag, inputs, req.ct, sel, S.blindOf (S.slotX x sel) (S.P.slots c.w)⟩

/-- The honest reply, finalized, is direct evaluation, also where that fails. -/
theorem finalize_evaluate {H : ∀ q, S.R q} (hN : S.P.NoWrap) {wMax βMax : ℕ}
    (hB : S.Bounded wMax βMax) (hcl : S.cl.Complete fun _ _ _ => True) {sk : S.ServerKey}
    (hK : sk.coins.K2) (hm : sk.pk.mat = sk.coins.pub sk.A) {tag inputs} {req : S.Request}
    {st : S.ClientState} (hb : BlindFacts H ⟨sk.kid, sk.full⟩ tag inputs req st) :
    ∃ v, (S.evaluate sk tag req >>= fun r => r.elim (pure none) (S.finalize st)).eval H = PMF.pure v
      ∧ (directAll sk tag inputs).eval H = PMF.pure v := by
  obtain ⟨h, x, sel, c, hh, hx, hc, hct, hs, hπ, rfl⟩ := hb
  dsimp only at hh hx hct hs hπ ⊢
  set k := S.P.tagKey sk.coins.k h
  have hdir : ∀ i, (S.direct sk tag (inputs i)).eval H = PMF.pure (if k + x i = 0 then none else
      some (H (.inl (.h2 sk.kid tag (inputs i) (S.P.chi (k + x i)))))) := fun i => by
    simp only [direct, prf, eval_bind, eval_hash, PMF.pure_bind, hh, ← (hx i).1, (hx i).2, false_or]
    split_ifs
    · rfl
    · rw [eval_map, eval_hash, PMF.pure_map, (hx i).1]
  have hf : sk.full = ⟨sk.coins.pub sk.A, sk.A⟩ := by rw [ServerKey.full, hm]
  have hdec : decrypt sk.coins.S req.ct = fun j => S.muOf (S.slotX x sel) (S.P.slots c.w) j
      * k + S.P.slots c.w j := funext fun j => by
    rw [hct, hf]
    exact decrypt_honest hB hc hN hK (S.H.toH_short _ _ hh) (by rw [← hf, ← hct]; exact hs) j
  have hv := hcl _ _ _ _ _ _ trivial hπ
  rw [directAll, eval_map, eval_forFin hdir, PMF.pure_map]
  refine ⟨_, ?_, rfl⟩
  by_cases hz : ∀ i, k + x i ≠ 0
  · obtain ⟨resp, h1, h2⟩ := finalize_respond H sk.kid tag inputs req.ct sel
      (fun i => ⟨(hx i).2, hz i⟩) (mem_encCoins hc).2.1
    simp [evaluate, hh, hv, hdec, h1, h2, PMF.pure_map, hz]
  · obtain ⟨i, hi⟩ := not_forall.1 hz
    replace hi := not_not.1 hi
    have h0 : S.P.chi (decrypt sk.coins.S req.ct (S.P.main i)) ^ S.P.l ≠ 1 := by
      have : decrypt sk.coins.S req.ct (S.P.main i) = 0 := by
        have := (hx i).2
        simp only [hdec, muOf, slotX, Fin.addCases_left]
        rw [eq_neg_of_add_eq_zero_left hi]; field_simp; ring
      rw [this, (chi_eq_zero_iff _ _).2 rfl, zero_pow (NeZero.ne _)]; exact zero_ne_one
    have hr : ∀ st hc, (S.finalize st ⟨fun i => S.P.chi (decrypt sk.coins.S req.ct (S.P.main i)),
        hc⟩).eval H = PMF.pure none := fun st hc => by
      rw [finalize, accept, if_pos ⟨i, h0⟩]; simp
    rw [if_neg (fun e => by simpa [hi] using e i)]
    by_cases hn : S.P.nChk = 0 <;> simp [evaluate, hh, hv, respond, hn, hr, PMF.pure_map]

end Suite
end Sylvanite
