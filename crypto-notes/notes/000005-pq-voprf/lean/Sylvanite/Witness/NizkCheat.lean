import Sylvanite.Proof.Math.Nizk.RestartTails
import Sylvanite.Proof.Math.Nizk.RomComplete
import Sylvanite.Proof.Math.Nizk.RomSoundPot
import Sylvanite.Spec.Math.Nizk.TailASound
import Sylvanite.Proof.Math.Nizk.TailBSound
/-!
Cheating provers for weakened verifiers. Each runs the honest prover's code once on an arbitrary table: unchanged,
with the projection set to zero, or with messages built from a second table that is picked after a challenge.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Witness.Cheat
open Nizk Privacy

section Generic
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [DecidableEq D] [Fintype D]
  [Fintype X] [Nonempty X] [Fintype Coins] [Nonempty Coins] [DecidableEq (Q St Msg Leaf D)]

/-- The probability that the verifier `V` does not accept what the prover `P` makes from `w`. -/
noncomputable def refused (D : Type) [Inhabited D] [DecidableEq D] [Fintype D]
    [DecidableEq (Q St Msg Leaf D)] (P V : Iop St Wit Coins Msg Part Leaf X) (st : St) (w : Wit) :
    ℝ≥0∞ :=
  Pr (((Comp.coin (U Coins) >>= P.prove (D := D) romOracle st w) >>= fun o =>
    o.elim (pure false) (V.verify romOracle st)).run (ro (unif _)) []) fun o => o.1 = false

/-- The same verifier without its last algebraic test. -/
def noFinal (P : Iop St Wit Coins Msg Part Leaf X) : Iop St Wit Coins Msg Part Leaf X :=
  { P with final := fun _ _ _ => true }

/-- A complete system refuses only when the prover restarts. -/
theorem refused_le {P : Iop St Wit Coins Msg Part Leaf X} {Rel} (hc : P.Complete Rel)
    (hpos : ∀ x S, P.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
    {st w} (hw : Rel st w) : refused D P P st w ≤
      Pr ((Comp.coin (U Coins) >>= P.prove (D := D) romOracle st w).run (ro (unif _)) [])
        fun o => o.1 = none := by
  rw [refused, Comp.run_bind, Pr_bind, Pr_eq_Ex]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases ho : o ∈ ((Comp.coin (U Coins) >>= P.prove (D := D) romOracle st w).run
      (ro (unif _)) []).support
  · refine mul_le_mul' le_rfl ?_
    obtain ⟨_ | π, L⟩ := o
    · simp
    · rw [Comp.coin_bind, Comp.run_sample] at ho
      obtain ⟨c, -, h⟩ := (PMF.mem_support_bind_iff ..).1 ho
      refine (Pr_mono _ (F := fun _ => False) fun a ha e => ?_).trans ((Pr_false _).trans_le zero_le)
      rw [P.run_verify_prove hc hpos hw h (.refl _) a ha] at e
      cases e
  · rw [(PMF.apply_eq_zero_iff ..).2 ho, zero_mul, zero_mul]

theorem noFinal_complete {P : Iop St Wit Coins Msg Part Leaf X} {Rel} (hc : P.Complete Rel) :
    (noFinal P).Complete Rel := fun st w c xs hw hl hok => ⟨rfl, (hc st w c xs hw hl hok).2⟩

theorem prove_noFinal (P : Iop St Wit Coins Msg Part Leaf X) :
    (noFinal P).prove (D := D) romOracle = P.prove romOracle := by
  have r : ∀ st w c n h ms xs, (noFinal P).rounds (D := D) romOracle st w c n h ms xs =
      P.rounds romOracle st w c n h ms xs := fun st w c n => by
    induction n with
    | zero => intros; rfl
    | succ n ih => intros; simp only [Iop.rounds, ih]; rfl
  have g : ∀ h n s, (noFinal P).findNonce (D := D) romOracle h n s = P.findNonce romOracle h n s :=
    fun h n => by
      induction n with
      | zero => intros; rfl
      | succ n ih => intros; simp only [Iop.findNonce, ih]; rfl
  funext st w c
  simp only [Iop.prove, r, g]; rfl

/-- The same verifier when it is sent whole leaves and checks only that they were committed. -/
def noColumns (P : Iop St Wit Coins Msg Part Leaf X) : Iop St Wit Coins Msg Leaf Leaf X :=
  { P with part := id, derive := fun _ _ _ _ v => v }

/-- The same system with other prover messages. -/
def withMsg (P : Iop St Wit Coins Msg Part Leaf X) (msg : St → Wit → Coins → List X → Msg) :
    Iop St Wit Coins Msg Part Leaf X := { P with msg := msg }

theorem refused_withMsg (P : Iop St Wit Coins Msg Part Leaf X) (msg st w) :
    refused D (withMsg P msg) P st w = refused D (withMsg P msg) (withMsg P msg) st w := rfl

theorem verify_withMsg (P : Iop St Wit Coins Msg Part Leaf X) (msg) :
    (withMsg P msg).verify (D := D) romOracle = P.verify romOracle := rfl

theorem refused_noFinal {P : Iop St Wit Coins Msg Part Leaf X} {Rel} (hc : P.Complete Rel)
    (hpos : ∀ x S, P.pos x = some S → S ≠ [] ∧ S.Pairwise (· < ·) ∧ ∀ i ∈ S, i < 2 ^ P.logN)
    {st w} (hw : Rel st w) (msg) : refused D P (withMsg (noFinal P) msg) st w ≤
      Pr ((Comp.coin (U Coins) >>= P.prove (D := D) romOracle st w).run (ro (unif _)) [])
        fun o => o.1 = none := by
  have h := refused_le (D := D) (noFinal_complete hc) hpos hw
  rw [refused, prove_noFinal] at h
  rwa [refused, verify_withMsg]

theorem noColumns_complete (P : Iop St Wit Coins Msg Part Leaf X) (msg)
    (h : ∀ st w c xs ms, ms = ((List.range xs.length).map fun i => msg st w c (xs.take (i + 1))) →
      xs.length = P.n → (∀ i < P.n, P.ok st (ms.take (i + 1)) (xs.take (i + 1)) = true) →
      P.final st ms xs = true) : (withMsg (noColumns P) msg).Complete fun _ _ => True :=
  fun st w c xs _ hx hok => ⟨h st w c xs _ rfl hx hok, fun _ _ => rfl⟩

/-- Fresh leaves are all that the restart bound needs. -/
noncomputable def freshOnly [Inhabited X] {P : Iop St Wit Coins Msg Part Leaf X} {p₀}
    (h : ∀ st w i ℓ, Pr (U Coins) (fun c => P.leaf st w c i = ℓ) ≤ p₀) :
    Hvzk P (fun _ _ => True) (fun _ _ _ => ()) 0 1 1 p₀ where
  good _ _ := False
  sim _ _ _ _ := PMF.pure ([], [])
  rare _ := Pr_le_one ..
  same _ _ _ _ _ _ h := h.elim
  hidden _ _ _ _ _ _ _ _ _ h := h.elim
  fresh := h

end Generic

section TailA
variable {F K St X D : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [DecidableEq F] [DecidableEq K] [Inhabited D] [DecidableEq D] [Fintype D] [Inhabited X]
  [Fintype X] {m k l η e nz g : ℕ} (T : TailA F K St X m k l η e nz)
  [DecidableEq (Q St (TailA.Msg F K (k + l) η nz) (Leaf F (TailA.Row m e) η) D)]

/-- Failures of the samplers of tail A. -/
structure Fail (φΓ φγ δr φp : ℝ≥0∞) : Prop where
  hΓ : Pr (U X) (fun x => T.decΓ x = none) ≤ φΓ
  hγ : Pr (U X) (fun x => T.decγ x = none) ≤ φγ
  hr : Pr (U X) (fun x => T.decr x = none) ≤ δr
  hp : Pr (U X) (fun x => T.grind x = true ∧ T.pos x = none)
      ≤ φp * Pr (U X) fun x => T.grind x = true

/-- The chance of a restart that is not due to `z`. -/
noncomputable def slackA (D : Type) [Fintype D] (φΓ φγ δr φp : ℝ≥0∞) : ℝ≥0∞ :=
  (φΓ + φγ + T.μ * (δr + 2 / Fintype.card K))
    + (Pr (U X) (fun x => T.grind x = false) ^ T.maxNonce + φp)
    + (((Fintype.card F : ℝ≥0∞) ^ η)⁻¹ + (Fintype.card D : ℝ≥0∞)⁻¹)

/-- The verifier does not test `z`. -/
def noNorm : TailA F K St X m k l η e nz :=
  { T with front := { T.front with zok := fun _ _ => true } }

/-- The prover takes the projection to be zero. -/
def zeroProj : TailA F K St X m k l η e nz := { T with front := { T.front with A := 0, b := 0 } }

theorem noFinal_zeroProj : noFinal T.iop = withMsg (noFinal (zeroProj T).iop) T.msg := by
  have h1 : (zeroProj T).derive = T.derive := by
    funext st ms xs i p
    simp only [TailA.derive, TailA.chalr, TailA.chalΓ, TailA.comb, zeroProj]
  have h2 : (zeroProj T).ok = T.ok := by
    funext st ms xs
    simp only [TailA.ok, zeroProj]
  have h3 : (zeroProj T).rows = T.rows := by
    funext W c r
    rcases r with (r | r) | r <;> simp only [TailA.rows, TailA.plane, zeroProj]
  simp only [noFinal, withMsg, TailA.iop, h1, h2, h3]
  simp only [zeroProj]

theorem zeroProj_proj (st x W) : (zeroProj T).front.proj st x W = 0 := by
  funext r; simp [Front.proj, zeroProj]

theorem slackA_zeroProj (D : Type) [Fintype D] (a b c d) :
    slackA (zeroProj T) D a b c d = slackA T D a b c d := rfl

theorem ok_congr (st xs) {ms ms' : List (TailA.Msg F K (k + l) η nz)} (e : ms[1]? = ms'[1]?) :
    T.ok st ms xs = T.ok st ms' xs := by simp only [TailA.ok, TailA.getZ, e]

theorem final_congr (st xs) {ms ms' : List (TailA.Msg F K (k + l) η nz)}
    (e : ∀ j, 1 ≤ j → ms[j]? = ms'[j]?) : T.final st ms xs = T.final st ms' xs := by
  have ec : ∀ t rs j, TailA.claim t ms rs j = TailA.claim t ms' rs j := fun t rs j => by
    induction j with
    | zero => rfl
    | succ j ih => simp only [TailA.claim, ih, TailA.getS, e (2 + j) (by omega)]
  have eZ : TailA.getZ ms = TailA.getZ ms' := by simp only [TailA.getZ, e 1 le_rfl]
  have eV : TailA.getV T.μ ms = TailA.getV T.μ ms' := by
    simp only [TailA.getV, e (2 + T.μ) (by omega)]
  unfold TailA.final
  exact decide_eq_decide.2 (by rw [eZ, eV, ec])

variable {T} {φΓ φγ δr φp : ℝ≥0∞} (wf : T.Wf g) (hl : 0 < l) (f : Fail T φΓ φγ δr φp)
include wf f in
theorem restartA {st W} (hz : ∀ x, T.front.zok st (T.front.proj st x W) = true) :
    Pr ((Comp.coin (U _) >>= T.iop.prove (D := D) romOracle st W).run (ro (unif _)) [])
      (fun o => o.1 = none) ≤ slackA T D φΓ φγ δr φp := by
  refine (T.restart_le wf f.hΓ f.hγ f.hr f.hp st W (T₀ := 0) [] le_rfl).trans (le_of_eq ?_)
  rw [Pr_eq_zero _ fun x => by simp [hz x]]
  simp [slackA]

include wf hl f

/-- If `z` always passes its test, the verifier refuses only after a restart. -/
theorem acceptsA {st W} (hz : ∀ x, T.front.zok st (T.front.proj st x W) = true) :
    refused D T.iop T.iop st W ≤ slackA T D φΓ φγ δr φp :=
  (refused_le (T.complete wf) (wf.pos.opens hl) trivial).trans (restartA wf f hz)

/-- Without the test on `z`, every statement is accepted. -/
theorem noNormA (st W) :
    refused D (noNorm T).iop (noNorm T).iop st W ≤ slackA T D φΓ φγ δr φp :=
  acceptsA (T := noNorm T) { wf with } hl { f with } fun _ => rfl

/-- Without the last sumcheck equation, every statement for which `z = 0` passes its test is accepted: the prover sends
that `z`. -/
theorem noFinalA {st} (W) (hz : T.front.zok st 0 = true) :
    refused D (zeroProj T).iop (noFinal T.iop) st W ≤ slackA T D φΓ φγ δr φp := by
  have wf₀ : (zeroProj T).Wf g := { wf with }
  have f₀ : Fail (zeroProj T) φΓ φγ δr φp := { f with }
  have h : ∀ x, (zeroProj T).front.zok st ((zeroProj T).front.proj st x W) = true := fun x =>
    (congrArg _ (zeroProj_proj T st x W)).trans hz
  rw [noFinal_zeroProj, ← slackA_zeroProj]
  exact (refused_noFinal ((zeroProj T).complete wf₀) (wf₀.pos.opens hl) trivial _).trans
    (restartA wf₀ f₀ h)

omit hl f in
theorem pick_final (pick : X → Fin m → Fin k → F) (st) (_ : Fin m → Fin k → F) (c xs ms)
    (hm : ms = (List.range xs.length).map fun i =>
      T.msg st (pick ((xs.take (i + 1)).getD 1 default)) c (xs.take (i + 1)))
    (hx : xs.length = T.iop.n)
    (hok : ∀ i < T.iop.n, T.iop.ok st (ms.take (i + 1)) (xs.take (i + 1)) = true) :
    T.iop.final st ms xs = true := by
  have e : ∀ j, 1 ≤ j → ms[j]? =
      (T.iop.transcript st (pick (xs.getD 1 default)) c xs)[j]? := fun j hj => by
    by_cases h : j < xs.length
    · rw [T.transcript_getElem? _ _ _ h, hm, List.getElem?_map, List.getElem?_range h,
        Option.map_some, show (xs.take (j + 1)).getD 1 default = xs.getD 1 default by
          simp [List.getD_eq_getElem?_getD, show 1 < j + 1 by omega]]
    · rw [List.getElem?_eq_none (by simpa [hm] using h), List.getElem?_eq_none (by simpa using h)]
  exact (final_congr T st xs e).trans (T.complete wf st (pick (xs.getD 1 default)) c xs trivial hx
    fun i hi => (ok_congr T st _ (by simp only [List.getElem?_take, e 1 le_rfl])).trans
      (hok i hi)).1

/-- Without the check of the opened columns against the messages, the prover picks the table `pick x` after it has seen
the challenge `x` of the projection. It is accepted if the projection of that table always passes its test. -/
theorem noColumnsA {st} (W) (pick : X → Fin m → Fin k → F)
    (hz : ∀ x, T.front.zok st (T.front.proj st x (pick x)) = true) :
    refused D (withMsg (noColumns T.iop) fun st _ c xs => T.msg st (pick (xs.getD 1 default)) c xs)
      (noColumns T.iop) st W ≤ slackA T D φΓ φγ δr φp := by
  have : Inhabited (TailA.Msg F K (k + l) η nz) := ⟨.z 0⟩
  have : Inhabited F := ⟨0⟩
  rw [refused_withMsg]
  set P := withMsg (noColumns T.iop) fun st _ c xs => T.msg st (pick (xs.getD 1 default)) c xs
  have hc : P.Complete fun _ _ => True := noColumns_complete _ _ (pick_final wf pick)
  let φ : ℕ → ℝ≥0∞
    | 0 => φΓ
    | 1 => 0
    | 2 => φγ
    | _ => δr + 2 / Fintype.card K
  refine (refused_le hc (wf.pos.opens hl) trivial).trans
    (((freshOnly (P := P) (TailA.hvzk wf f.hr).fresh).restart_le st W (φ := φ) (T₀ := 0)
      (fun c xs _ => ?_) f.hp [] le_rfl).trans (le_of_eq ?_))
  · match xs with
    | [] => exact (Pr_isSome_false _).trans_le f.hΓ
    | [_] => exact (Pr_eq_zero _ fun x h => by cases (hz x).symm.trans h).le
    | [_, _] => exact (Pr_isSome_false _).trans_le f.hγ
    | a :: b :: d :: ys =>
      refine (Pr_mono' _ (F := fun x => T.decr x = none ∨ ∃ c, T.decr x = some c ∧ (c = 0 ∨ c = 1))
        fun x hx => ?_).trans ((Pr_or _ _ _).trans (add_le_add f.hr
          ((wf.ur.pr_le _).trans ((Pr_or _ _ _).trans ?_))))
      · simp only [P, withMsg, noColumns, TailA.iop, TailA.ok, List.getLastD_concat] at hx
        rw [if_neg (by simp), if_neg (by simp), if_neg (by simp)] at hx
        cases h : T.decr x with
        | none => exact .inl rfl
        | some c => exact .inr ⟨c, rfl, by rw [h] at hx; simp at hx; tauto⟩
      · rw [Pr_U_eq, Pr_U_eq, ← two_mul, div_eq_mul_inv]
  · change ∑ i ∈ Finset.range (T.μ + 3), φ i + _ + _ = _
    simp only [Finset.sum_range_succ', φ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, slackA]
    simp only [zero_add, Nat.cast_one, one_mul, add_zero]
    congr 2; ring

end TailA
end Sylvanite.Witness.Cheat
