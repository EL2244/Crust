import Graupel.Keygen.Joins.Proof.Committees.Light
/-! # Caps on the calls of an adversary carry over to the reductions for many committees

Each message lies in one committee. So the calls get weights, and no reduction raises the weight. -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Committee
open Classical Function Common
open Links.Counts (Weighs weighs_plus direct)
open Joins.Counts (price price_pub committee_light)
open Graupel.Proof.Whole (costs_via costs_of_calls)

variable {α : Type} {p q : (c : Committee α) → c.system.Adversary → Prop} {l : List (Committee α)} {A : (all l).Adversary} {n a b k j : ℕ}
theorem Each.and (h : Each p l A) (h' : Each q l A) : Each (fun c B => p c B ∧ q c B) l A := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨⟨h.1, h'.1⟩, ih h.2 h'.2⟩
theorem Each.imp (h : Each p l A) (e : ∀ c ∈ l, ∀ B, p c B → q c B) : Each q l A := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨e c (.head _) _ h.1, ih h.2 fun d m => e d (.tail _ m)⟩
/-- A weight on the moves of each committee, read on the moves of all. -/
def weights (w : (c : Committee α) → c.system.Q → ℕ) : (l : List (Committee α)) → (all l).Q → ℕ
  | [], x => x.elim | c :: l, x => x.elim (w c) (weights w l)
section
variable {o : Public → ℕ} {w : (c : Committee α) → c.system.Q → ℕ}
theorem light_all (h : ∀ c ∈ l, c.system.Light o (w c)) : (all l).Light o (weights w l) := by
  induction l with
  | nil => exact fun _ => ⟨trivial, fun y => y.elim⟩
  | cons c l ih => exact (h c (.head _)).both (ih fun d m => h d (.tail _ m))
theorem each_weighs (h : ∀ c ∈ l, c.system.Light o (w c)) (u : ∀ x, Weighs (Sum.elim o (weights w l)) (A x) n) :
    Each (fun c B => ∀ x, Weighs (Sum.elim o (w c)) (B x) n) l A := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    exact ⟨fun x => System.weighs_left (light_all fun d m => h d (.tail _ m)) (u x),
      ih (fun d m => h d (.tail _ m)) fun x => System.weighs_right (h c (.head _)) (u x)⟩
end
theorem each_calls {f : (c : Committee α) → c.system.Q → Bool} (u : ∀ x, (A x).Calls (Sum.elim (fun _ => false) (marks f l)) n) :
    Each (fun c B => ∀ x, (B x).Calls (Sum.elim (fun _ => false) (f c)) n) l A := by
  induction l with
  | nil => trivial
  | cons c l ih => exact ⟨fun x => System.calls_left (u x), ih fun x => System.calls_right (u x)⟩
theorem weights_price (l : List (Committee α)) (y) : weights (fun _ => price a b k) l y = a * (marks (later (fun _ => isOracle) false) l y).toNat +
    b * (marks (later (fun _ => isHash) false) l y).toNat + k * (marks (later (fun _ => isMessage) true) l y).toNat := by
  induction l with
  | nil => exact y.elim
  | cons c l ih => cases y; exacts [rfl, ih _]
theorem Capped.each {qH q₂ M m q₁} (h : Capped l A qH q₂ M m q₁) (three : 3 ≤ j) (ok : ∀ c ∈ l, c.Ok j m)
    (e : j * a + 128 * b ≤ k) :
    Each (fun _ B => ∀ x, Weighs (Sum.elim (direct a b) (price a b k)) (B x) (a * qH + b * q₂ + k * M)) l A := by
  refine each_weighs (fun c u => letI := c.add; committee_light (ok c u).2.2.1 three e) fun x => (weighs_plus (weighs_plus
    (costs_of_calls (h.oracles x) fun _ => le_rfl) (costs_of_calls (h.vows x) fun _ => le_rfl))
      (costs_of_calls (h.moves x) fun _ => le_rfl)).weaken ?_ le_rfl
  rintro (z | y)
  exacts [Nat.le_add_right .., (weights_price l y).le]
theorem weighs_seated {c : Committee α} {B : c.system.Adversary} (h : ∀ x, Weighs (Sum.elim (direct a b) (price a b k)) (B x) n) (y) :
    letI := c.add; Weighs (price a b k) (seated B y) n := fun _ _ => by
  refine costs_via (fun z => ?_) (h _)
  cases z; exacts [⟨(price_pub _).le, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
theorem calls_seated {c : Committee α} {B : c.system.Adversary} {f f' : c.system.Q → Bool} (h : ∀ x, (B x).Calls (Sum.elim (fun _ => false) f) n)
    (e : ∀ z, f' (.inl (.inl (.base z))) = false) (e' : ∀ z, f' z = f z) (y) : letI := c.add; (seated B y).Calls f' n := fun _ => by
  refine (Prog.Calls.via (k := 1) (fun z => ?_) (h _)).mono (one_mul n).le
  cases z; exacts [⟨by simp [e], fun _ => trivial⟩, ⟨by simp [e'], fun _ => trivial⟩]
theorem bounded {qH q₂ M m q₁} (h : Capped l A qH q₂ M m q₁) (three : 3 ≤ j) (ok : ∀ c ∈ l, c.Ok j m) :
    Each (fun c B => letI := c.add; Bounded (seated B) (qH + j * M) (q₂ + 128 * M) M m q₁) l A := by
  refine (((h.each (a := 1) (b := 0) (k := j) three ok (by omega)).and ((h.each (a := 0) (b := 1) (k := 128) three ok (by omega)).and
    (h.each (a := 0) (b := 0) (k := 1) three ok (by omega)))).and ((each_calls h.messages).and (each_calls h.hashes))).imp
    fun c u B ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ => ⟨fun y => ?_, fun y => ?_, fun y => ?_, calls_seated h₄ (fun _ => rfl) ?_,
      calls_seated h₅ (fun _ => rfl) ?_, (ok c u).2.2.2⟩
  · exact ((weighs_seated h₁ y).mono (by omega)).calls fun _ => by unfold price; omega
  · exact ((weighs_seated h₂ y).mono (by omega)).calls fun _ => by unfold price; omega
  · exact ((weighs_seated h₃ y).mono (by omega)).calls fun _ => by unfold price; omega
  all_goals rintro ((y | y) | y) <;> (try cases y) <;> rfl
end Graupel.Keygen.Links.Joins.Committee
