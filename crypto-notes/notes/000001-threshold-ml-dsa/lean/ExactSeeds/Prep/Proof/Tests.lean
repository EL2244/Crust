import ExactSeeds.Prep.Statement.Tests
import SeedEngine.Proof.HonestIdeal
/-! # The calls of an honest batch, by kind -/
noncomputable section
namespace ExactSeeds.Prep.Proof
open Classical Finset Common Design
open SeedEngine.Setting (Plan Call hashing)
open SeedEngine.Proof.Honest

variable {G : SeedEngine.Setting} [G.Chosen] {X : G.Profile} {p : G.Plan} {c : G.Call → Bool}
section Steps
variable (hash : ∀ z, c (.hash z) = false)
omit [G.Chosen] in
include hash in
theorem hashing_free {α : Type} (q : Prog G.Hash (SeedEngine.Setting.Hash.Ans G) α) : (hashing q).Calls c 0 := by
  simpa [hashing] using Prog.Calls.via (o := fun _ => false) (o' := c) (k := 0) (g := fun z => call (Call.hash z))
    (fun z => .call_zero (x := Call.hash z) (hash z) _) (.none q 0)
include hash in
theorem sends_free {ν v} {f : G.H → Prog G.Call (Call.Ans G) G.Sent} {m : ℕ} (h : ∀ i, (f i).Calls c m) (y) :
    (p.sends X ν v f y).Calls c (Fintype.card G.H * m) :=
  inTurn_calls fun i => .ite (h i) (.ite (.map ((hashing_free hash _).mono (Nat.zero_le _))) trivial)
include hash in
theorem rounds_free {ν} {m : ℕ} (h : ∀ i n e y, (c (.reply i n e y)).toNat ≤ m) :
    ∀ n v o a, (p.rounds X ν n v o a).Calls c (n * (Fintype.card G.H * m))
  | 0, _, _, _ => trivial
  | n + 1, v, o, a => by
    refine .bind_le (b := Fintype.card G.H * m + n * (Fintype.card G.H * m)) (hashing_free hash _) (fun x => ?_) (by ring_nf; rfl)
    cases x with
    | none => trivial
    | some v' => exact .bind (sends_free hash (fun _ => (Prog.Calls.call _).mono (h ..)) _) fun _ => rounds_free h n _ _ _
end Steps
/-- The close of a batch, for a class that holds no private reply and no result. -/
theorem close_calls {w : ℕ} (aside : ∀ i n x y, c (.aside i n x y) = false) (result : ∀ i n, c (.result i n) = false)
    (verdict : ∀ i n y, (c (.verdict i n y)).toNat ≤ w) (a o) : (p.close a o).Calls c (Fintype.card G.H * w) :=
  .bind_le (ask_calls (m := Fintype.card G.Place * 0) _ fun _ => inTurn_calls fun _ => .ite (.call_zero (aside ..) _) trivial)
    (fun _ => .bind (ask_calls _ fun _ => (Prog.Calls.call _).mono (verdict ..)) fun _ =>
      ask_calls (m := 0) _ fun _ => .call_zero (result ..) _) (by simp)
/-- The whole batch, from bounds on its parts. -/
theorem run_parts {h d s j r w : ℕ} (fix : ∀ k, c (.fix k) = false) (store : ∀ s l v y, c (.store s l v y) = false)
    (name : ∀ z, (c (.hash z)).toNat ≤ h) (draw : ∀ i, (c (.draw i)).toNat ≤ d) (start : ∀ i x y, (c (.start i x y)).toNat ≤ s)
    (join : ∀ ν v (y : G.H → G.Mac) (e : G.H → G.Read → G.Entry) e', (p.sends X ν v (fun i => call (Call.join i 1 (y i) (e i))) e').Calls c j)
    (rounds : ∀ ν v o a, (p.rounds X ν p.prog.last v o a).Calls c r) (close : ∀ a o, (p.close a o).Calls c w) :
    (p.run X).Calls c (Fintype.card G.H * d + h + Fintype.card G.H * s + j + r + w) := by
  refine .bind_le (a := 0) (.call_zero (fix _) _) (fun _ => .bind (inTurn_calls (m := 0) fun l => ?_) fun _ =>
    .bind (ask_calls (m := d) _ fun _ => (Prog.Calls.call _).mono (draw _)) fun _ => .bind ((Prog.Calls.call _).mono (name _)) fun _ =>
    .bind (ask_calls (m := s) _ fun _ => (Prog.Calls.call _).mono (start ..)) fun _ => .bind (join ..) fun _ =>
    .bind (b := w) (rounds ..) fun y => ?_) (by omega)
  · cases p.lasting l.1 l.2
    exacts [trivial, .call_zero (store ..) _]
  · rcases y with ⟨a, _ | z⟩
    exacts [trivial, .map (close ..)]
/-- The batch, for a class that holds no call of the hash. -/
theorem run_free {d s j r w : ℕ} (hash : ∀ z, c (.hash z) = false) (fix : ∀ k, c (.fix k) = false)
    (store : ∀ s l v y, c (.store s l v y) = false) (aside : ∀ i n x y, c (.aside i n x y) = false)
    (result : ∀ i n, c (.result i n) = false) (draw : ∀ i, (c (.draw i)).toNat ≤ d) (start : ∀ i x y, (c (.start i x y)).toNat ≤ s)
    (join : ∀ i n y e, (c (.join i n y e)).toNat ≤ j) (reply : ∀ i n e y, (c (.reply i n e y)).toNat ≤ r)
    (verdict : ∀ i n y, (c (.verdict i n y)).toNat ≤ w) :
    (p.run X).Calls c (Fintype.card G.H * (d + s + j + p.prog.last * r + w)) :=
  (run_parts (h := 0) fix store (fun z => (congrArg Bool.toNat (hash z)).le) draw start
    (fun _ _ _ _ _ => sends_free hash (fun _ => (Prog.Calls.call _).mono (join ..)) _)
    (fun _ => rounds_free hash reply _) (close_calls aside result verdict)).mono (by ring_nf; rfl)

theorem apart : Apart := fun G _ X p sh => by
  refine ⟨(run_parts (h := 1) (d := 0) (s := 0) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => sends_calls sh (fun _ => .call_one _) _) (fun _ => rounds_calls sh _)
      (close_calls (w := 0) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ _ => le_rfl)).mono ?_,
    (run_free (d := 0) (s := 1) (j := 1) (r := 1) (w := 0) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ _ => le_rfl).mono ?_,
    (run_free (d := 1) (s := 0) (j := 0) (r := 0) (w := 0) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ _ => le_rfl).mono ?_,
    (run_free (d := 0) (s := 0) (j := 1) (r := 0) (w := 1) (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) fun _ _ _ => le_rfl).mono ?_,
    run_names⟩
  all_goals simp only [Design.apart]
  all_goals nlinarith [Nat.zero_le (Fintype.card G.H * SeedEngine.parts G.deep)]
theorem manyBatches : ManyBatches := fun G p nine last deep => by
  have parts : SeedEngine.parts G.deep ≤ 406 := (SeedEngine.Proof.LinkTree.parts_mono deep).trans_eq (by decide)
  have b : batches ≤ 2 ^ 62 := by norm_num [batches]
  have h : (p.prog.last + 1) * ((9 + 1) * (2 + 9 * SeedEngine.parts G.deep)) ≤ 152 * (10 * (2 + 9 * 406)) := by gcongr; omega
  simp only [repeated, Design.apart, nine]
  refine ⟨trivial, by norm_num [batches], (Nat.mul_le_mul b (Nat.add_le_add_left h 1)).trans (by norm_num),
    (Nat.mul_le_mul b (show 9 * (p.prog.last + 2) ≤ 9 * 153 by omega)).trans (by norm_num), ?_, ?_, ?_⟩
  all_goals omega
end ExactSeeds.Prep.Proof
