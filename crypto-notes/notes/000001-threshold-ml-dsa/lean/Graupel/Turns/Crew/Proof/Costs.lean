import Graupel.Turns.Crew.Proof.Counted
import Graupel.Turns.Crew.Proof.Directions
import Graupel.Turns.Crew.Statement.Costs
/-! # Graupel by turns: the calls of the two reductions to the PRF -/
noncomputable section
namespace Graupel.Turns.Crew.Priced
open Classical Function Common Common.Threshold
open Graupel.Proof
open Graupel.Proof.Whole (Pays sided costs_call costs_map costs_add costs_le costs_ite costs_elim costs_each costs_via)
variable {Q Q' P α β : Type} {R : Q → Type} {R' : Q' → Type} {V : P → Type} {E : Evaluator} {a e : ℕ} {f : Approval → ℕ}

theorem free (p : Prog Q R β) : Whole.Costs (fun _ => 0) p 0 := by
  induction p with
  | ret _ => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem free_via {w : Q' → ℕ} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Whole.Costs w (r x) 0) (p : Prog Q R β) :
    Whole.Costs w (p.via r) 0 := costs_via (w := fun _ => 0) h (free p)
/-- The value names its pair in order, and one of the two as the receiver. -/
def Shaped (x : Approval) : Prop := x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi)
/-- A value of Graupel's PRF weighs e, and an approval value x weighs f x. -/
def rate (e : ℕ) (f : Approval → ℕ) : Call E ⊕ Extra → ℕ | .inl x => callRate 0 e x | .inr (.mask _) => 0 | .inr (.approval _ x) => f x
theorem rate_old {p : Graupel.Code E β} {n} (h : Rated 0 e p n) : Whole.Costs (rate e f) (old p) n :=
  costs_via (fun _ => costs_call _ le_rfl) h
theorem rate_among {D : Finset Party} {g : Party → Code E Key} {n} (h : ∀ j, Whole.Costs (rate e f) (g j) n) :
    Whole.Costs (rate e f) (among D g) (128 * n) := costs_each fun _ => costs_ite (fun _ => costs_map (h _)) trivial
theorem rate_gate (p view j k) : Whole.Costs (rate e f) (gateValue (E := E) p view j k) e := costs_call _ le_rfl
variable (h : ∀ x, Shaped x → f x ≤ a)
include h
theorem rate_approval (p : Secrets) (rid S μ j k) (u : k = p.id ∨ k = j) :
    Whole.Costs (rate e f) (approvalValue (E := E) p rid S μ j k) a := by
  refine costs_call _ (h _ ⟨min_le_max, ?_⟩)
  rcases le_total p.id j with v | v <;> rcases u with rfl | rfl <;> simp [v]
theorem rate_step (Z : Sizes) (s : State E) (r x) : Whole.Costs (rate e f) (step Z s r x) (max (14504 * e) (256 * e + 128 * a)) := by
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · rw [step]
    split
    swap; · trivial
    refine costs_ite (fun _ => Whole.Costs.mono ?_ (le_max_right ..)) trivial
    refine costs_le (rate_old (rated_digest ..)) (fun _ => costs_le (rate_old (rated_hash _)) (fun _ => ?_) (Nat.zero_add _).le)
      (Nat.zero_add _).le
    refine costs_le (n := 128 * e + 128 * a) (m := 128 * e) (costs_add (rate_among fun _ => rate_gate ..) fun _ =>
      costs_map (rate_among fun _ => rate_approval h _ _ _ _ _ _ (.inl rfl))) (fun _ => ?_) (by omega)
    refine costs_add (m := 0) (rate_among fun _ => rate_gate ..) fun _ => costs_add (n := 0) (m := 0) ?_ fun _ => trivial
    exact costs_each (n := 0) fun _ => costs_elim trivial fun _ => costs_map (costs_call _ le_rfl)
  · refine costs_ite (fun _ => ?_) trivial
    exact costs_le (rate_old (rated_digest ..)) (fun _ => costs_map (rate_among fun _ => rate_approval h _ _ _ _ _ _ (.inr rfl)))
      (by omega)
  · exact costs_map ((rate_old (rated_step s r x)).mono (by omega))
/-- The run of a layer that plays the game, where w weighs the calls of its problem. -/
theorem costs_playing {F : Primitives E} {Z : Sizes} {C : Finset Party} {win : Goal (scheme F Z) α} {ν : (z : P) → PMF (V z)}
    {ora : (z : Oracle) → Prog (Q ⊕ P) (Two R V) z.Ans} {hidden : (c : PrfCall) → Prog (Q ⊕ P) (Two R V) c.Ans}
    {approval : Approval → Prog (Q ⊕ P) (Two R V) Key} (w : Q → ℕ) (h₀ : ∀ z, Whole.Costs (sided w 0) (ora z) 0)
    (h₁ : ∀ i j x, Whole.Costs (sided w 0) (hidden ((min i j, max i j), x)) e) (h₂ : ∀ x, Whole.Costs (sided w 0) (approval x) (f x))
    {A : Adversary F Z α} {qH M} (b : Bounded F Z A qH M) :
    Whole.Costs w ((playing F Z C win ν ora hidden approval).run A ()) (max (14504 * e) (256 * e + 128 * a) * M) := by
  refine (costs_run (a := 0) (b := 0) (w := fun x => if Move.isOracle x then 0 else max (14504 * e) (256 * e + 128 * a))
    ⟨fun _ => costs_map (costs_map (free_via (fun z => h₀ (.inl z)) _)), ?_, fun _ _ => costs_map (free_via h₀ _)⟩
    (fun i => costs_two (b i).1 (b i).2) ()).mono (by omega)
  rintro (z | ⟨i, r, x⟩ | i | ⟨_, x⟩) ⟨c, u⟩
  · exact costs_map (costs_map (h₀ z))
  · refine costs_ite (fun _ => costs_map (costs_elim trivial fun _ => costs_map (costs_via ?_ (rate_step h ..)))) trivial
    rintro ((z | y | ⟨j, y⟩) | (q | ⟨j, y⟩))
    exacts [h₀ _, trivial, costs_ite (fun _ => trivial) (h₁ ..), h₀ _, costs_ite (fun _ => trivial) (h₂ _)]
  · trivial
  · exact x.elim
omit h
/-- Each call of the PRF names the pair of its key. -/
def Naming (i : Party) : Call E ⊕ Extra → Prop
  | .inl (.prf j x) => (min i j, max i j) = namedPair (.inl x) | .inr (.approval _ x) => x.lo ≤ x.hi | _ => True
theorem naming_step (Z : Sizes) (s : State E) (r) {x} (h : ∀ y, x = .other y → NoSign y) : Only (Naming s.secrets.id) (step Z s r x) := by
  have low {β : Type} {p : Graupel.Code E β} (u : Only (Usual s.secrets.id) p) : Only (Naming s.secrets.id) (old p) :=
    u.via fun x v => only_call (by
      rcases x with _ | _ | ⟨_, _ | _ | _⟩
      exacts [trivial, trivial, Prod.ext v.2.1.symm v.2.2.symm, v.elim, by simp [Naming, namedPair, v.1, v.2]])
  have dig (pk m) := low (only_digest (fun _ => only_call trivial) pk m : Only _ (digest (shake (E := E)) pk m))
  have gate (view j k) : Only (Naming s.secrets.id) (gateValue (E := E) s.secrets view j k) := ⟨rfl, fun _ => trivial⟩
  have value (rid S μ j k) : Only (Naming s.secrets.id) (approvalValue (E := E) s.secrets rid S μ j k) := ⟨min_le_max, fun _ => trivial⟩
  have hash (y) : Only (Naming s.secrets.id) (old (Graupel.hash (E := E) y)) := ⟨trivial, fun _ => trivial⟩
  rcases x with ⟨S, rid, I, msg⟩ | ⟨S, rid, D, msg⟩ | x
  · unfold step; dsimp only; split
    · refine Only.ite ((dig ..).bind fun _ => (hash _).bind fun _ => Only.bind ?_ fun _ =>
        (only_among fun _ _ => gate ..).bind fun _ => Only.bind (only_each fun a => ?_) fun _ => trivial) trivial
      · exact (only_among fun _ _ => gate ..).bind fun _ => (only_among fun _ _ => value ..).map
      · exact Option.rec trivial (fun _ => Only.map (only_call trivial)) (ite ..)
    · trivial
  · exact Only.ite ((dig ..).bind fun _ => (only_among fun _ _ => value ..).map) trivial
  · exact (low (usual_step s r (h x rfl))).map
theorem calls_only {P : Q → Prop} {_ : ∀ x, Decidable (¬ P x)} {p : Prog Q R β} (h : Only P p) :
    Law.Calls (fun x => decide (¬ P x)) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨by simp [h.1], fun r => (Nat.zero_sub _).symm ▸ ih r (h.2 r)⟩
theorem named_pairs {F : Primitives E} {Z : Sizes} {C} (win : Goal (scheme F Z) α) (A : Adversary F Z α) :
    Only (fun c : PairCall => c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2) ((toPairPrf F Z C win).run A ()) := by
  let P : PairCall ⊕ Oracle → Prop := Sum.elim (fun c => c.1.1 ≤ c.1.2 ∧ c.1 = namedPair c.2) fun _ => True
  refine Only.map (Only.served (P := P) (J := fun _ => True) (Only.bind ?_ fun _ => Only.bind ((only_true _).served
    (J := fun _ => True) ?_ _ trivial) fun _ => ?_) ?_ _ trivial)
  · exact Only.map (Only.map ((only_true _).via fun _ _ => only_call trivial))
  · refine fun x ⟨g, u⟩ _ _ => ⟨?_, Hop.leaves_true _⟩
    rcases x with z | ⟨i, r, x⟩ | i | ⟨_, x⟩
    · exact Only.map (Only.map (only_call trivial))
    · dsimp only [toPairPrf, playing]
      rw [hosting_step]
      refine Only.ite (Only.map ?_) trivial
      cases e : input Z (g.state i : State E).secrets x with
      | none => trivial
      | some x =>
        refine Only.map ((naming_step Z (g.state i) r fun z u => input_noSign Z (u ▸ e)).via ?_)
        rintro ((z | y | ⟨k, y⟩) | (q | ⟨k, y⟩)) u
        exacts [only_call trivial, trivial, Only.ite trivial (only_call ⟨min_le_max, u⟩), only_call trivial,
          Only.ite trivial (Only.map (only_call ⟨u, rfl⟩))]
    · trivial
    · exact x.elim
  · exact Only.map ((only_true _).via fun _ _ => only_call trivial)
  · rintro (x | y) T u -
    · exact ⟨⟨u, fun _ => trivial⟩, Hop.leaves_true _⟩
    · refine ⟨?_, Hop.leaves_true _⟩
      cases e : T y <;> simp only [keeps, e]
      exacts [fun _ => trivial, trivial]
end Graupel.Turns.Crew.Priced
namespace Graupel.Turns.Crew
open Classical Common Priced Graupel.Proof.Whole
theorem costs_hold : Costs := fun _ F Z C _ win A qH M b => by
  intro pairs approvals
  simp only [pairs, approvals, toPairPrf, toApprovalPrf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Costs.calls (w := fun _ => 1) (Costs.mono (costs_playing (e := 1) (a := 1) (f := fun _ => 1) (fun _ _ => le_rfl) _
      ?_ ?_ ?_ b) (Nat.mul_le_mul_right _ (by norm_num))) fun _ => le_rfl
    exacts [fun _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl, fun _ => costs_map (costs_call _ le_rfl)]
  · exact calls_only (named_pairs win A)
  · refine Costs.calls (w := fun _ => 1) (Costs.mono (costs_playing (e := 0) (a := 1) (f := fun _ => 1) (fun _ _ => le_rfl) _
      ?_ ?_ ?_ b) (Nat.mul_le_mul_right _ (by norm_num))) fun _ => le_rfl
    exacts [fun _ => costs_call _ le_rfl, fun _ _ _ => costs_call _ le_rfl, fun _ => costs_call _ le_rfl]
  · let w (x : Approval) := (decide (¬ (x.lo ≤ x.hi ∧ (x.receiver = x.lo ∨ x.receiver = x.hi)))).toNat
    exact ((costs_playing (e := 0) (a := 0) (f := w) (fun x u => by simp only [w, u.1, u.2, and_self, not_true, decide_false]; rfl)
      w (fun _ => costs_call _ le_rfl) (fun _ _ _ => costs_call _ le_rfl) (fun _ => costs_call _ le_rfl) b).mono
      (by simp)).calls fun _ => le_rfl
end Graupel.Turns.Crew
