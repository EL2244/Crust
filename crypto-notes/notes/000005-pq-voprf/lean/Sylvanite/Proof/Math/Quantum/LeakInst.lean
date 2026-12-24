import Sylvanite.Proof.Math.Quantum.LeakBody
import Sylvanite.Proof.Math.Quantum.ThinServers
import Sylvanite.Proof.Math.Uc.LeakNear
import Sylvanite.Proof.Math.Leak.QSecure
import Sylvanite.Proof.Math.Leak.KeyOne
import Sylvanite.Spec.QuantumLeak
/-! Unforgeability with leakage from reductions of the form `Final.Thin`. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Suite Nizk Final Quantum Seeding Bridge Scheme Model Consts
open Sylvanite.Comp hiding pure

namespace Nizk.Iop
variable {St Wit Coins Msg Part Leaf X : Type}
  (P : Iop St Wit Coins Msg Part Leaf X) (shown : St → List Msg → List X → Words)
  (tried : X → Words) (H : ∀ q, Ans St Msg Leaf Digest X q)

theorem grind_findNonceL (h : Digest) (r s : ℕ) {l n x}
    (e : (P.findNonceL romOracle h r s).val H = some (l, some (n, x))) : P.grind x := by
  induction r generalizing s l with
  | zero => cases e
  | succ r ih =>
    rw [findNonceL] at e
    erw [val_bind, val_ask, Option.bind_some] at e
    split_ifs at e with g
    · cases e; exact g
    · erw [val_bind] at e
      obtain ⟨⟨l', o'⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      cases e2
      exact ih _ e1

theorem val_proveL_guard (st w c) {o}
    (e : (P.proveL shown tried romOracle st w c).val H = some o) :
    (P.proveL shown (fun x => if P.grind x then tried x else []) romOracle st w c).val H = some o := by
  rw [proveL] at e ⊢
  simp only [val_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨h₀, a₀, ds, a₁, t, a₂, h₁, e₁, ⟨l', o⟩, e₂, e⟩ := e
  refine ⟨h₀, a₀, ds, a₁, t, a₂, h₁, e₁, ⟨l', o⟩, e₂, ?_⟩
  rcases o with _ | ⟨h, ms, xs⟩
  · exact e
  simp only [val_bind, Option.bind_eq_some_iff] at e ⊢
  obtain ⟨⟨g, o⟩, e₃, e⟩ := e
  refine ⟨⟨g, o⟩, e₃, ?_⟩
  rcases o with _ | ⟨nonce, x⟩
  · exact e
  simpa only [if_pos (P.grind_findNonceL H _ _ _ e₃)] using e

variable {P H} {H' : ∀ q, Ans St Msg Leaf Digest X q} {enc}
  (h : Near P.grind P.pos enc (fnOracle H) (fnOracle H'))
include h

theorem same_replayRounds (st rest d ms) {xs : List X} (hl : xs.length + rest.length ≤ 2 ^ 32)
    (hm : ∀ i m, rest[i]? = some m → enc (xs.length + i) m) :
    SameLaw H H' (replayRounds shown romOracle st rest d ms xs) := by
  induction rest generalizing d ms xs with
  | nil => exact .pure _
  | cons mi rest ih =>
    simp only [List.length_cons] at hl
    exact (SameLaw.ask (H := H) (H' := H') (q := .inr (.chal xs.length d))
      (h.chal _ (by omega) _)).bind fun x => (SameLaw.ask (H := H) (H' := H')
      (q := .inl (.absorb xs.length d mi)) (h.absorb _ (by omega) _ _ (hm 0 _ rfl))).bind fun _ =>
        (ih _ _ (by simp; omega) fun i m e => by
          simpa [add_assoc, add_comm 1] using hm (i + 1) m e).bind fun _ => .pure _

theorem same_replayShown (ht : ∀ d, ∀ n < 2 ^ 32, P.grind (H' (.inr (.query d n))) →
      tried (H (.inr (.query d n))) = tried (H' (.inr (.query d n)))) (hn : P.n ≤ 2 ^ 32) (st)
    {π : Proof Msg Part Digest} (hm : ∀ i m, π.msgs[i]? = some m → enc i m) (hs : π.nonce < 2 ^ 32) :
    SameLaw H H' (P.replayShown shown (fun x => if P.grind x then tried x else []) romOracle st π) := by
  refine (SameLaw.ask (H := H) (H' := H') (q := .inl (.init st)) (h.init _)).bind fun d =>
    (SameLaw.ask (H := H) (H' := H') (q := .inl (.root d π.rt)) (h.root ..)).bind fun _ =>
    (same_replayRounds shown h _ _ _ _ (by simp; omega) fun i m e => by
      rw [List.getElem?_take] at e; split at e; exacts [by simpa using hm i m e, by cases e]).bind
      fun l => ?_
  have g : P.grind (H (.inr (.query l.2 π.nonce))) = P.grind (H' (.inr (.query l.2 π.nonce))) :=
    (h.query _ _ hs).1
  refine congrArg (fun t : Words => PMF.pure (l.1 ++ (List.replicate π.nonce [0] ++ [[1]]) ++ t)) ?_
  show (if P.grind (H (.inr (.query l.2 π.nonce))) then _ else _) =
    if P.grind (H' (.inr (.query l.2 π.nonce))) then _ else _
  rw [g]; split
  exacts [ht _ _ hs (by assumption), rfl]

end Nizk.Iop

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

namespace Leak

theorem KeyShows.lazy (h : KeyShows (shows C.hashes c k) (keptShown C c k) 10) :
    KeyShows (shows C.hashes c k) (keptLazy C c k) 10 where
  ok := h.ok
  det := h.det
  apart := h.apart
  cost pk π _ := (Cost.ask _).bind' (m := 9) (fun raw => Cost.bind (n := 9) (m := 0)
    (Cost.subst (w := fun _ => 1) (w' := fun _ => 1)
      (fun q => Cost.ask (R := (C.suite (proofs C.hashes c k)).R) (w := fun _ => 1) (.inr (.inr q)))
      (Iop.qbound_replayShown ((k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)) k.shown _ pk π))
    fun _ => .pure _ _) le_rfl
  detKept _ _ _ := (Det.ask _).bind fun _ => Det.bind (Det.subst (Iop.det_replayShown ..)
    fun q => Det.ask (R := (C.suite (proofs C.hashes c k)).R) (.inr (.inr q))) fun _ => .pure _
  noKid pk π p := .bind0 (quiet_hash _ rfl) fun _ => .bind0
    (Cost.subst (fun q => Cost.ask (w := wKid) (.inr (.inr q))) (Cost.zero _)) fun _ => .pure ..
  replay H t l sk e := by
    classical
    unfold keyAttempt at e
    erw [val_bind, val_hash, Option.bind_some] at e
    dsimp only at e
    split at e
    swap; · cases e
    rename_i A hA
    by_cases h2 : (C.keyCoins t.2).K2
    swap; · rw [if_pos h2] at e; cases e
    rw [if_neg (not_not.2 h2)] at e
    split at e
    swap; · cases e
    by_cases h1 : (proofs C.hashes c k).cert (C.keyCoins t.2).wit
    swap; · rw [if_pos h1] at e; cases e
    rw [if_neg (not_not.2 h1)] at e
    erw [val_bind, val_liftPk] at e
    obtain ⟨⟨l', o⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
    rcases o with _ | π
    · cases e
    erw [val_bind, val_hash, Option.bind_some] at e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj (Option.some.inj e)
    cases e'
    have := Iop.val_replayShown _ _ _ _ _ _ _ (Iop.val_proveL_guard _ _ _ _ _ _ _ e1)
    unfold keptLazy
    erw [val_bind, val_hash, Option.bind_some, val_bind, val_liftPk, hA, this]
    simp [Words.bit, h1, h2, pattern]

theorem heat_keptLazy {w} (pk π p) : (keptLazy C c k pk π p).Cost (heat w) 0 :=
  .bind0 (heat_hash _) fun _ => .bind0 (Cost.subst
    (fun q => Cost.ask (w := heat w) (.inr (.inr q))) (Cost.zero _)) fun _ => .pure ..

end Leak

namespace Final
open Leak

theorem wCl_le {N : Proofs P C.hashes} {α} {p : (C.seeding N).M α}
    (h : p.Cost (heatZ fun _ => 1) 0) : p.Cost QPrf.wCl 0 :=
  h.mono_weight (by rintro ((_ | _ | _) | _) <;> first | exact Nat.zero_le _ | exact le_rfl)

variable (h : C.Fits) (f : ProofFits c k) (s : C.Small c k) (z : LazyFits c k) {a : ℕ} (ok : c.Ok)
  (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks)
include s z

theorem leak_reads {M : Reg Bytes} (Y d nZ zS Good t u) (hW : Function.Injective (C.wire c k).pk)
    (A : (Qrom M).Adv Srv (Srv.Ans Shown) Scheme.Forgery) (hA : Calls A wOther 0) :
    Thin.Reads (M := M) ⟨bridge h (proofBytes h f), lazyTyped (bridge h (proofBytes h f)),
      ok.thin C.hashes hn ha pk, Y, d, Cost.pubS (bridge h (proofBytes h f)) nZ zS⟩
      (cache (C.wire c k) t (redKey (shows C.hashes c k) (C.wire c k) (keptLazy C c k)
        (guessOne (shows C.hashes c k) (C.wire c k) Good (bridge h (proofBytes h f)) u A))) := by
  refine ⟨fun key => ShortPk C k key.π, pubS_short h f s z nZ zS, fun key hk O G => ?_⟩
  have l := readAlike h f s z ok hn ha pk O
  have al := lazy_agree h f s z O
  have nr := lazy_nearShows O h f s z
  have hL : (shows C.hashes c k).Ok := shows_ok ..
  have y := al.partiesL hL nr
  refine l.val (lazyTyped_at _ O) (read_at _ _ O) (l.forgerL (lazyTyped_at _ O) (read_at _ _ O)
    ⟨fun sd _ d e => ?_, fun sk t r => .map ?_ _, fun sk t x o => ?_,
      fun _ _ => .quiet (wCl_le (cost_upkeep hL (a := 0) (n := 0) (fun _ => le_rfl) heat_keyGen))
        (y.upkeep ..)⟩ Good t u hA key.pk hk hW (.quiet (wCl_le (heat_lift
      ((cost_own hL heat_attempt heat_keptLazy ..).mono (by simp)))) (Near.lift ?_)))
  · refine .quiet (.bind (m := 0) (wCl_le (cost_keyGenLoad hL (a := 0) (fun _ => le_rfl)
      (heat_keyGen _))) ?_) ((y.keyGen sd).bind' ?_)
    · rintro ⟨l, _ | ⟨i, sk⟩⟩
      exacts [.pure _ _, .bind (m := 0) (Cost.ask _) fun _ => .pure _ _]
    · rintro ⟨l', _ | ⟨i, sk⟩⟩ e
      · exact .pure _
      · exact (al.near.x (.kid2 sk.π) (by rintro _ ⟨⟩; exact y.key _ _ _ _ e)).bind fun _ => .pure _
  · unfold wEvaluate; split
    swap; · exact .pure _
    rename_i e
    exact (l.evaluate _ _ (l.req _ _ (partialInv_eq e))).map _
  · show SameT _ _ _ (Leak.verify _ sk t x o)
    unfold Leak.verify; split
    swap; · exact .pure _
    refine (l.hash _).bind fun raw => ?_
    split
    swap; · exact .pure _
    refine SameT.bind ?_ fun _ => .pure _
    unfold wPrf; split
    exacts [l.prf _ _ _ _, .pure _]
  · refine (SameLaw.coin _).bind fun ts => (same_firstL (fun t => (al.keyAttemptL hL nr t).map _) _).bind
      fun r => ?_
    split
    swap; · exact .pure _
    refine .map ((al.near.hsh _).bind fun raw => SameLaw.bind (Near.liftPk ?_) fun _ => .pure _) _
    have := countable_of_st (fun _ => rfl) (stPk_inj h)
    have : NeZero k.B := ⟨f.Bk⟩
    exact Iop.same_replayShown (P := (k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)) _
      (Raw.tried k.logD k.l) (wire_near O (pkCodec_ok h f).inj (g := k.g) (logN := k.logD) z.pk.1
        z.pk.2.1 (fun _ => rfl) (fun _ _ => used_pk h s)
        (H := fun q => lazyFn O (bridge h (proofBytes h f)) (.inr (.inl (.inr (.inr q)))))
        (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
      (fun a b => by exact wire_tried O (pkCodec_ok h f).inj z.pk.1 z.pk.2.1 (fun _ _ => used_pk h s) a b)
      (show 3 ≤ _ by decide) _ hk.1.msg hk.1.nonce

omit s z
variable {M : Reg Bytes} (T : Setting C (proofs C.hashes c k)) {ρ E Y d pub} {K₁ K₂ : Type}
  [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve T.β E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂)

theorem Setting.thin_unforgeableL {cF κ g : ℕ} {n : Numbers} (hk : n.K = κ) (hK : κ ≤ 2 ^ 19) {X}
    (hC : (T.SL (shows _ c k)).Costs X (2 ^ 41) (2 ^ 9) (2 ^ 38) (2 ^ 9) cF 4) (ap : T.Apart)
    (h256 : P.keyTries = 256) (hε : T.ε = (2 ^ 16 : ℕ) * (2 ^ 256)⁻¹) (hc : T.cv + 1 ≤ 2 ^ 9)
    {w} (hw : ∀ q, w q ≤ 4) (hv : ∀ st K π, ((C.full c k).cl.verify st K π).Cost w 28)
    (ks : KeyShows (shows C.hashes c k) (keptShown C c k) 10)
    (hn : P.keyTries * (T.cpk + 2 + 2) + 11 ≤ 2 ^ 41 - 5)
    (hf : (T.qmodel M).run (allFail (T.qmodel M) P.keyTries) true ≤ (1 / 2) ^ 256)
    (one : T.ThinOne ρ Y d pub κ₁ κ₂ w κ g) (t good)
    (rd : ∀ u A, Calls A wOther 0 → (T.thin ρ E Y d pub).Reads (M := M) (cache T.W t
      (redKey (shows _ c k) T.W (keptLazy C c k) (T.qguessL (shows _ c k) u A))))
    (hρ : ∀ q, (ρ q).Cost (fun b => if Used b then 0 else 1) 0) :
    (T.thin ρ E Y d pub).Unforgeable κ₁ κ₂ (((T.SL (shows _ c k)).lower T.β.lower).play good (Qrom M))
      ((T.SL (shows _ c k)).lower T.β.lower) n (fun u A => cache T.W t
        (redKey (shows _ c k) T.W (keptLazy C c k) (T.qguessL (shows _ c k) u A))) (κ * g + 34) := by
  intro A m V a hu h1 h2 h3 hU
  obtain ⟨u, e⟩ : ∃ v, m.key = v + 1 := ⟨m.key - 1, by omega⟩
  have hH := a.hash.upA (ι := T.β.lower) askStr_qbound
  have cs : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls (upA T.β.lower askStr A) w m :=
    fun h => .upA (h.mono_weight (by simp))
  have o : Calls (upA T.β.lower askStr A) wOther 0 := by
    have := ((cs a.value).add (cs a.session)).add (cs a.close)
    rwa [h1, h2, h3] at this
  have o' : Calls A wOther 0 := by
    have c : ∀ {w m}, Calls A (fun q => ([q].map w).sum) m → Calls A w m :=
      fun h => h.mono_weight (by simp)
    have := ((c a.value).add (c a.session)).add (c a.close)
    rwa [h1, h2, h3] at this
  rw [e] at hU
  have ck := e ▸ cs a.key
  have b : ((T.SL (shows _ c k)).fresh.guess (u + 1) (upA T.β.lower askStr A)).Bounded _ _ _ :=
    fun k => ⟨guess_hashes hC.fresh hH ck (cs a.upkeep) (cs a.eval) (cs a.check) o k,
      guess_eval (cs a.eval) k, guess_check (cs a.check) k⟩
  have b' := redKey_bounded (W := T.W) ks.lazy (qb_attempt T) b
  have := Nat.mul_le_mul_right m.eval hc
  obtain ⟨p, q⟩ := one (V := V) (s := m.sharp) (rd (u + 1) A o') (cache_bounded (W := T.W) T.costCl t b')
    (cache_hot hv _ t (by omega) (redKey_hot ks.ok heat_keptLazy _ fun k =>
      (guess_hot hC (warm_leak ks.ok hv hw _ _) hH (cs a.eval) (cs a.check) o k).mono
        (by unfold Count.sharp; omega)))
    (by unfold Count.sharp; omega) (by unfold Count.sharp; omega) (by omega)
  have p := one_q_add T ks.lazy h256 hf t b b' hε hc (U := V) (by omega) (by omega) (by omega) p
  rw [e]
  refine ⟨?_, q, fun p₀ v m hm k => (playR_strings (p₀ := p₀) (fun q => (hρ q).odd v) k ((forgerL_strings (p₀ := p₀)
    (v := fun b => if Used b then 0 else v b) _ _ T.Good t _ o' (hm.mono_weight ?_) k.pk k.π).mono_weight
    ?_)).mono_weight ?_⟩
  rotate_left
  · rintro ((_ | _) | _) <;> exact le_rfl
  · rintro ((_ | _ | _) | _) <;> exact le_rfl
  · rintro (((_ | _ | _) | _) | _) <;> exact le_rfl
  refine (omuAdv_up _ (askStr_lower T.β) A).trans_le
    ((omu_le_one (T.qpointwise M) (Setting.q_kdfCore_closed ap _ M) hH ck o).trans ?_)
  have : ((8 * (u + 1) * (m.hash + (u + 1)) : ℕ) : ℝ≥0∞) / 2 ^ num(digestBits / 2) ≤ (u + 1 : ℕ) * (16 * V / 2 ^ num(digestBits / 2)) := by
    rw [← mul_div_assoc]; gcongr
    exact_mod_cast (by nlinarith : 8 * (u + 1) * (m.hash + (u + 1)) ≤ (u + 1) * (16 * V))
  refine (add_le_add this (mul_le_mul' le_rfl p)).trans ?_
  rw [← mul_add, add_comm (16 * _ / _), Numbers.qserver, hk]
  simp only [add_assoc (rt _)]
  grw [sq_add_le]
  gcongr
  exact rt_mono (slack_le hK (by omega) _ (by omega))

end Final
end Sylvanite
