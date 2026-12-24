import Sylvanite.Proof.Math.Quantum.AimOps
import Sylvanite.Proof.Math.Leak.QStopLight
import Sylvanite.Proof.Math.Leak.QRedSeek
/-! The operations of the searches for the parties with leakage. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
namespace Sylvanite.Final
open Model Scheme Bridge Suite Suite.QPrf QPrf Seeding Leak Setting
open Quantum hiding hon
open Sylvanite.Comp hiding pure

theorem Owns.tellAt {Q Leak Leak' α : Type} {R : Q → Type} {M : Model Q R} {p₀ : M.E → ℕ} {v : Q → ℕ}
    {n c qF} (ρ : Retell Q R Leak Leak') (hρ : ∀ r t n, (ρ.look r t n).Cost v c)
    {A : M.Adv Srv (Srv.Ans Leak') α} (h : Owns p₀ v A n) (hF : Calls A Srv.wValue qF)
    (h0 : Calls A Srv.wFat 0) (s) : Owns p₀ v (ρ.tell s A) (n + c * qF) := by
  refine (h.wrapAt (fun q s => ?_) ((hF.add h0).smul c) _).map _
  have p := fun q n => (Owns.call (p₀ := p₀) (v := v) (M := M) (RG := Srv.Ans Leak) q).mono (Nat.zero_le n)
  cases q
  case value =>
    exact (Owns.hon (ρ.cost_looked hρ ..)).bind' (m := 0) (fun _ => (p ..).map _) (by simp [Srv.wValue, Srv.wFat])
  case check =>
    exact (Owns.hon (ρ.cost_looked hρ ..)).bind' (m := 0) (fun _ => (p ..).map _) (by simp [Srv.wValue, Srv.wFat])
  all_goals exact (p ..).map _

namespace QPrfL
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {L : N.Shows} {T : Setting C N}
  {M : Reg Bytes} {E : (C.suite N).cl.Thin} {u : ℕ} {α : Type} {d : (C.suite N).ServerKey} {kept : Kept C N}
  {ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q)}

theorem size_afterTag {sz : (C.seeding N).Q → ℕ} (h : ∀ k t, sz (.inl (.inl (.ht k t))) ≤ 65) (r x m w) :
    (afterTag T.W r x m w).Cost (bySize sz) 65 := by
  unfold afterTag; split
  exacts [Cost.map (Cost.liftR ((Cost.ask _).mono (h ..))) _, .pure ..]

variable (L T kept E ρ) in
/-- `Setting.Thrifty` for these parties. -/
def ThriftyL : Prop := ∃ sz, SizesR E ρ sz 65 (2 ^ 23) (2 ^ 23) ∧
  Rates (bySize sz) (T.LL L) (T.EL L) (2 ^ 30) (7 * 2 ^ 43) 1 (2 ^ 31) 65 ∧
  ∀ u, (makerL L T kept).Strings ρ u (2 ^ 42 * (u + 1))

theorem owns_restAt {sz} (z : ∀ k t, sz (.inl (.inl (.ht k t))) ≤ 65) {cL cS cF cA cV}
    (r : Rates (bySize sz) (T.LL L) (T.EL L) cL cS cF cA cV) {p₀ n}
    {B : (T.qmodel M).Adv Srv (Srv.Ans Shown) α} {qH qK qU qE qF qV qS qN}
    (b : SrvBound B qH qK qU qE qF qV qS qN) (h : Owns p₀ (bySize sz) B n) (l) :
    Owns p₀ (bySize sz) (restSL L T B l) (n + (cA * qE + cV * qV + (cL + cS + cF + cA + cF) * qS + cF * qN) +
      65 * (qF + qV + P.nMain * qS)) :=
  Owns.tellAt (retell T.W) (fun _ _ _ => size_afterTag z ..) (Owns.slimAt r b h _)
    (slimRest_value' start_capL b.value b.check b.session _) (slimRest_slim ..) _

variable {b : ℕ} (ho : OuterL L T b) (h : ThriftyL L T E kept ρ) {n : Count} (hu : n.key = u + 1)
include ho h hu

theorem ThriftyL.exp_prf {A : (Qrom M).Adv Srv (Srv.Ans Shown) Bool} (a : AtServers A n) (two m)
    [NeZero m] (k) : (expG (u := u) T E ρ d (makerL L T kept) (prfOn L T A) two m k).Cost opsM n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  have a' := qboundL (T := T) a
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  refine (exp_ops (y u) z (ho.slimBoundS a') (owns_restAt z.ht r a' (owns_up a.hash)) two m k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega

theorem ThriftyL.exp_pw {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes} {g p}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hl : Calls A (Pw.wLoose g p) 0) (two m) [NeZero m] (k) :
    (expG (u := u) T E ρ d (makerL L T kept) (guessOn L T g A) two m k).Cost opsM n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right n.finish hF
  have a' := pwBoundL (T := T) a
  have hB := pwPrf_bound hC a' g p
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  rw [guessOn, pwPlain_eq (M := T.qmodel M) (p := p) _ (.upA hl)]
  refine (exp_ops (y u) z (ho.slimBoundS hB) (owns_restAt z.ht r hB
    ((Owns.blankAt r a' (owns_up a.hash) _).map _)) two m k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega

theorem ThriftyL.seek_omu {A : (Qrom M).Adv Srv (Srv.Ans Shown) Forgery} (a : AtServers A n) (W k) :
    (seekG T d E ρ (makerL L T kept) (fun i : Fin (u + 1) => omuOn L T u i A) W k).Cost opsS n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  have hB := fun i => omu_focusS_bound (S := T.SL L) (u := u + 1) (n := i) (qboundL (T := T) a)
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  have m : n.eval * (T.SL L).nOut ≤ n.eval * 31 := Nat.mul_le_mul_left _ ho.cores.main.2
  refine (seek_ops (y u) z (fun i => ho.slimBoundS (hB i))
    (fun i => owns_restAt z.ht r (hB i) ((owns_up a.hash).focusS _ _).omu) W k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega

theorem ThriftyL.seek_pw {A : (Qrom M).Adv Pw (Pw.Ans Shown) Bytes} {g p}
    (a : Within A Pw.srvCalls Pw.cliCalls n) (hl : Calls A (Pw.wLoose g p) 0) (W k) :
    (seekG T d E ρ (makerL L T kept) (fun i : Fin (u + 1) => pwOn L T g u i A) W k).Cost opsS n.ops := by
  obtain ⟨sz, z, r, y⟩ := h
  obtain ⟨cF, hF, hC⟩ := ho.cores.costs
  have n4 := Nat.mul_le_mul_right n.finish hF
  have e : ∀ i, pwPlain (T.XL L) g (focus (u + 1) i (upA T.β.lower askStr A : (T.qmodel M).Adv ..)) =
      pwPrf (T.XL L) g p (focus (u + 1) i (upA T.β.lower askStr A)) := fun _ =>
    pwPlain_eq (M := T.qmodel M) _ (calls_focus rfl
      (fun _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) (.upA hl))
  have a' := fun i => focus_bound (u := u + 1) (n := i) (pwBoundL (T := T) a)
  have := Nat.mul_le_mul_right n.session ho.cores.main.2
  simp only [pwOn, e]
  refine (seek_ops (y u) z (fun i => ho.slimBoundS (pwPrf_bound hC (a' i) g p))
    (fun i => owns_restAt z.ht r (pwPrf_bound hC (a' i) g p)
      ((Owns.blankAt r (a' i) ((owns_up a.hash).focus _ _) _).map _)) W k).mono ?_
  change P.nMain * _ ≤ _ at this
  rw [Count.ops, hu]; omega
end QPrfL

section
open Nizk Consts QPrfL
theorem Asks.firstL {Q B T α : Type} {R : Q → Type} {RB : B → Type} {ι : ∀ q, Comp B RB (R q)}
    {c : T → Comp Q R (Words × Option α)} {n} (h : ∀ t, Asks ι (c t) n) (ts : List T) :
    Asks ι (firstL c ts) (ts.length * n) := by
  induction ts with
  | nil => exact .pure ..
  | cons t ts ih =>
    refine (h t).bind (m := ts.length * n) (fun ⟨l, o⟩ => ?_) (by simp [add_mul, add_comm])
    cases o
    exacts [ih.map _, .pure ..]

theorem Prices.keyAttempt {S : Suite} {Z : Seeding S} {B : Type} {RB : B → Type}
    {ι : ∀ q : Z.Q, Comp B RB (Z.R q)} {aA aT aK aB cp cv cpk cvk} (p : Prices ι aA aT aK aB cp cv cpk cvk) (t) :
    Asks (onS ι) (Z.keyAttempt t) (aA + cpk + 3) := by
  refine .bind (m := cpk + 3) (p.hExpA _) (fun r => ?_) (by omega)
  dsimp only
  split
  · split_ifs
    · split
      · refine .bind (asks_pk (p.provePk ..)) (fun π => ?_) le_rfl
        split
        exacts [.bind (p.hKid ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
      · exact .pure ..
    · exact .pure ..
  · exact .pure ..

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

/-- Attempts of one's own, and what the published key showed. -/
theorem asks_own {B : Type} {RB : B → Type} {ι : ∀ q : (C.seeded c k).Q, Comp B RB ((C.seeded c k).R q)}
    {aA aT aK aB cp cv cpk cvk m} (p : Prices ι aA aT aK aB cp cv cpk cvk)
    (hm : ∀ q, (onPk ι q).QBound m) (pk π) :
    Asks (onS ι) (Leak.own (shows C.hashes c k) (keptLazy C c k) pk π)
      (P.keyTries * (aA + cpk + 3) + (aA + m * 9)) := by
  refine Asks.bind (Asks.coin _) (fun ts => Asks.bind (Asks.mono (Asks.firstL (n := aA + cpk + 3)
    (fun t => Asks.map (Asks.of_mapped (f := Prod.snd) ?_) _) _) (by simp)) (fun r => ?_) le_rfl) (zero_add _).le
  · exact snd_keyAttempt (shows_ok ..) t ▸ p.keyAttempt t
  split
  swap; · exact .pure ..
  refine Asks.map (.bind (p.hExpA _) (fun raw => .bind (m := 0) (asks_pk ?_) (fun _ => .pure ..) le_rfl)
    le_rfl) _
  exact Cost.subst (w := fun _ => m * 1) (fun q => (hm q).mono (by simp)) (Cost.smul m
    (Iop.qbound_replayShown ((k.tail C.hashes).iop.comap (·, (C.toA raw).getD 0)) k.shown _ pk π))

variable (h : C.Fits) (f : ProofFits c k) (z : LazySizes C c k)
include z

theorem size_pk (q) : lazySize (bridge h (proofBytes h f)) (.inl (.inr (.inr q))) ≤ 2 ^ 28 := by
  have := z.kB
  rcases q with q | _ | _
  · exact (Fintype.card_le_one_iff_subsingleton.2 (inferInstanceAs (Subsingleton Unit))).trans (by omega)
  · show Fintype.card _ ≤ _
    rw [← Nat.card_eq_fintype_card]
    exact (show Nat.card (Fin 2 × Fin k.B) ≤ _ by simp; omega)
  · show num(nonceBlocks + 1) ≤ _; omega

theorem thriftyL_lazy {T : Setting C (proofs C.hashes c k)} (eβ : T.β = bridge h (proofBytes h f)) {a}
    (ok : c.Ok) (hn : c.Norms num(level)) (ha : c.k + c.l ≤ a) (pk : c.Picks) :
    ThriftyL (shows C.hashes c k) T (ok.thin C.hashes hn ha pk) (keptLazy C c k) (lazyTyped T.β) := by
  have l := lightL_lazy h f z eβ (shows_ok C.hashes c k)
  have s := sizes_lazy h f z ok hn ha pk
  refine ⟨lazySize T.β, eβ ▸ s, ⟨l.validate,
    fun sh _ => (Cost.liftR (Cost.map (eβ ▸ load_lazy h f z sh) _)).map _,
    l.start, l.finish, l.reply, l.again, fun _ _ _ _ _ => ?_⟩, fun u key => ⟨2 ^ 42, _, ?_, l.key, by omega⟩⟩
  · dsimp only [LL, Leak.lastT]; split_ifs
    exacts [(size_afterTag (eβ ▸ s.ht) ..).map _, .pure ..]
  have p := (lazy_prices h f).noCl
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul z.n z.B
  have kB := z.kB
  have k1 := z.pk.1
  rw [eβ]
  show ((ownK _ _ key).subst _).QBound _
  unfold ownK
  erw [subst_subst]
  refine Asks.subst ?_
  simp only [subst_ask]
  refine asks_lift (.bind (m := P.n * P.n * C.B) (asks_own p (m := 2 ^ 28) (fun q => ?_) ..)
    (fun g => ((p.hExpA _).map _).map _) ((Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul z.tries.2 (?_ : _ ≤ 2 ^ 33)) _) _).trans (by omega)))
  · exact (congrArg (Comp.QBound · _) (subst_ask ..)).mpr
      ((s.read (.inl (.inr (.inr q)))).mono (size_pk h f z q))
  · simp only [provePrice]; omega
end

end Sylvanite.Final
