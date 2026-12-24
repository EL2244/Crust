import Selection.Proof.Ratio.Log
import Selection.Proof.Ratio.Count
/-! Bounds over the sessions of the ideal world, from bounds for each challenge. -/
namespace Selection.Ratio
open Faest
open Faest.Prog hiding pure bind
variable {κ n : Nat} {S : Scheme} (T : Transcripts S κ n) (C : CipherIn S.O κ n) (E : Cipher κ n)

/-- The hidden calls of one session. -/
abbrev hiddenFor (pk : S.PK) (w : S.Key) (ch : Option S.Ch) : P0 (List (Call κ n)) :=
  (T.seen ch).bind (hiddenAt T pk w)

theorem innerProb_le {a b : Rat}
    (ha : ∀ pk w ch, 0 < mass (withFns (C.fns E) S.gen) (pk, w) → pr (hiddenFor T pk w ch) (clashes · [] = true) ≤ a)
    (hb : ∀ pk w ch ch', 0 < mass (withFns (C.fns E) S.gen) (pk, w) →
      (hiddenFor T pk w ch).expect (fun H => pr (hiddenFor T pk w ch') (Meets H)) ≤ b) (qp : Nat) :
    innerProb T C E qp ≤ qp * a + choose qp 2 * b := by
  refine expect_le_on (all_mass_pos _) fun k hk => ?_
  refine Rat.le_trans (pr_mono _ fun _ => clashes_flatten.1) (Rat.le_trans (pr_or_le ..) ?_)
  have h1 := pr_vec_exists ((seenAt T C E).bind (hiddenAt T k.1 k.2)) (clashes · [] = true) qp
  have h2 := pr_vec_pair (p := (seenAt T C E).bind (hiddenAt T k.1 k.2)) (F := Meets) (b := b) (by
    simp only [seenAt, bind_assoc', expect_bind (challengeAt C E)]
    refine expect_le _ fun ch => ?_
    rw [expect_comm]
    exact expect_le _ fun ch' => hb k.1 k.2 ch ch' hk) qp
  have h3 : pr ((seenAt T C E).bind (hiddenAt T k.1 k.2)) (clashes · [] = true) ≤ a := by
    simp only [seenAt, bind_assoc', pr_bind (challengeAt C E)]
    exact expect_le _ fun ch => ha k.1 k.2 ch hk
  have := Rat.mul_le_mul_of_nonneg_left h3 (Rat.natCast_nonneg (a := qp))
  grind

theorem pr_idealRun_le (qp D) (bad : S.PK → S.Key → List T.Seen → Prop) {x : Rat}
    (h : ∀ pk w, 0 < mass (withFns (C.fns E) S.gen) (pk, w) →
      pr (vec (seenAt T C E) qp) (fun vs => bad pk w vs.toList) ≤ x) :
    pr (idealRun T C E qp D) (fun r => bad r.1.1 r.1.2.1 r.1.2.2) ≤ x := by
  rw [pr_eq, expect_idealRun T C E qp D fun pk w vs => ind (bad pk w vs)]
  exact expect_le_on (all_mass_pos _) fun k hk => h k.1 k.2 hk

/-- More than `ν` sessions have a common label. -/
theorem pr_sharedLabels {L : Type} [DecidableEq L] (labels : T.Seen → List L) {m : Nat} {δ : Rat} (h0 : 0 ≤ δ)
    (hm : ∀ ch, All (fun v => (labels v).length ≤ m) (T.seen ch)) (hδ : ∀ ch a, pr (T.seen ch) (a ∈ labels ·) ≤ δ)
    (qp D) (ν : Nat) :
    pr (idealRun T C E qp D) (fun r => ∃ a, ν < r.1.2.2.countP (a ∈ labels ·)) ≤ m * choose qp (ν + 1) * δ ^ ν :=
  pr_idealRun_le T C E qp D (fun _ _ vs => ∃ a, ν < vs.countP (a ∈ labels ·)) fun _ _ _ =>
    sharedLabels_all h0 (all_bind.2 (all_of_forall hm _))
      (fun a => Rat.le_trans (le_of_eq' (pr_bind ..)) (expect_le _ fun ch => hδ ch a)) qp ν

/-- More than `ν` sessions agree in a value, such as a part of the salt. -/
theorem pr_sharedValue {L : Type} [DecidableEq L] (value : T.Seen → L) {δ : Rat} (h0 : 0 ≤ δ)
    (hδ : ∀ ch a, pr (T.seen ch) (value · = a) ≤ δ) (qp D) (ν : Nat) :
    pr (idealRun T C E qp D) (fun r => ∃ a, ν < r.1.2.2.countP (value · = a)) ≤ choose qp (ν + 1) * δ ^ ν := by
  have := pr_sharedLabels T C E (fun v => [value v]) (m := 1) h0 (fun _ => all_of_forall (fun _ => Nat.le_refl 1) _)
    (fun ch a => by simpa only [List.mem_singleton, eq_comm] using hδ ch a) qp D ν
  simpa only [List.mem_singleton, eq_comm (b := value _), Rat.natCast_ofNat, Rat.one_mul] using this

end Selection.Ratio
