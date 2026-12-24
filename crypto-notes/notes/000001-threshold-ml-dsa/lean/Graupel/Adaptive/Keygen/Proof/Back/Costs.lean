import Graupel.Adaptive.Keygen.Statement.BackCosts
import Graupel.Adaptive.Keygen.Proof.Pads
import Graupel.Adaptive.Keygen.Proof.Back.Eager
import Graupel.Adaptive.Keygen.Proof.Back.Counts
import Graupel.Adaptive.Keys.Proof.All
/-! # The way back: the calls of the layers and of the solvers -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold Common.Hop Graupel.Falls Graupel.Proof Graupel.Proof.Hops.Tool
open Graupel.Keygen.Whole (Names Made Public Halves)
open Graupel.Keygen.Whole.Counting (serve_two serve_one calls_aside)
open Graupel.Proof.Whole (Pays byMark costs_map costs_drawn)
open Graupel.Falls.Signer (costs_run steps_fewer)
open Counting After.Exact
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E} {c : Count}

theorem calls_draw {Q α β : Type} {R : Q → Type} {m : Q → Bool} {μ : PMF β} {f : β → Prog Q R α} {n : ℕ} (u : ∀ b, Law.Calls m (f b) n) :
    Law.Calls m (sample μ >>= f) n := fun b _ => u b

/-! ## The layer for one guess -/
theorem flagged_calls {m : Solo.Call T N F ⊕ Names → Bool} {k k' : ℕ}
    (play : ∀ x s, Law.Calls m (playing T N h F loads D x s) (if isOracle T N F (.inl x) then k else k'))
    (name : ∀ σ, (m (.inr σ)).toNat ≤ k') {A : Keygen.Adversary T N loads D F c} {qH M : ℕ} (u : Counted T N loads D F c A qH M) :
    Law.Calls m (guess T N loads D F c h A ()) (k * qH + k' * M) := by
  refine calls_draw fun _ => calls_draw fun _ =>
    Hop.calls_add (m := 0) (serve_two (fun x s => Law.calls_map.2 ?_) u.1 u.2 _) fun _ => trivial
  rcases x with x | σ
  · exact Law.calls_map.2 (play x _)
  · exact calls_ite trivial fun _ _ => ⟨name _, fun _ => trivial⟩
variable {A : Pads.Adversary T N D F} {qH M : ℕ}
theorem guess_within (u : Pads.Counted T N D F A qH M) :
    Law.Calls (fun _ => true) (guess T N loads D F c h (Pads.padding T N loads D F c A) ()) (qH + 9 * M) := by
  have := flagged_calls (h := h) playing_all (fun _ => by simp) (Pads.costs T N loads D E F c A qH M u)
  rwa [show 1 * (qH + 3 * M) + 6 * M = qH + 9 * M by ring] at this
theorem forger_bounded (u : Pads.Counted T N D F A qH M) : After.Bounded F T N (forger T N loads D F c h A) (qH + 9 * M) (M + 1) := by
  have v := Pads.costs T N loads D E F c A qH M u
  have := forger_calls (flagged_calls (h := h) playing_asks (fun _ => Nat.zero_le _) v)
    (flagged_calls playing_steps (fun _ => Nat.zero_le _) v) (flagged_calls playing_moves (fun _ => Nat.zero_le _) v)
  rwa [show 1 * (qH + 3 * M) + 3 * M + 3 * (0 * (qH + 3 * M) + 1 * M) = qH + 9 * M by ring,
    show 0 * (qH + 3 * M) + 1 * M + 1 = M + 1 by ring] at this

/-! ## The run on dummy secrets -/
theorem acting_calls {m : After.Call After.ideal F T N → Bool} {k k' j : ℕ} (oracle : ∀ z, (m (.inl (.inl (.oracle z)))).toNat ≤ k)
    (move : ∀ x : Move (scheme F T N), (m (.inl (.inl x))).toNat ≤ if x.isOracle then k else k')
    (change : ∀ d, (m (.inl (.inr d))).toNat ≤ j) (step : k * 3 + j ≤ k') (P d b x s) :
    Law.Calls (onBelow m) (acting T N loads D F P d b x s) (if isOracle T N F x then k else k') := by
  obtain ⟨n, s⟩ := s
  rcases x with (x | z | ⟨i, r, O, u⟩ | i) | σ
  · exact Law.calls_map.2 (calls_ite (calls_call _ (move x)) trivial)
  · exact Law.calls_map.2 (Law.calls_mono (stream_calls _ z) (Nat.zero_le _))
  · refine calls_ite trivial (calls_le (calls_via (step_calls _ _ i r O u) fun z =>
      Law.calls_mono (relay_calls oracle _ z) (Nat.mul_one k).ge) (fun y => ?_) step)
    exact calls_ite ⟨change _, fun _ => trivial⟩ trivial
  · exact calls_ite trivial (Law.calls_map.2 (calls_call _ (move (.corrupt i))))
  · exact calls_ite trivial fun _ _ => trivial
theorem padded_calls (u : Pads.Counted T N D F A qH M) (fell k) :
    let p := aside (fun _ => unif Keygen.Whole.Padded) (Prod.fst <$> (A ()).serve (Pads.answer T N D F fell) k)
    Law.Calls (isOracle T N F) p (qH + 3 * M) ∧ Law.Calls (!isOracle T N F ·) p M := by
  refine ⟨calls_aside _ (Law.calls_map.2 ?_), calls_aside _ (Law.calls_map.2 (serve_one (Pads.answer_calls (a := 0)
    (n := fun x => (!Pads.isOracle T N F x).toNat) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) _) u.2 _))⟩
  have := serve_two (k := 1) (k' := 3) (Pads.answer_calls (D := D) (c := isOracle T N F) (a := 1)
    (n := fun x => if Pads.isOracle T N F x then 1 else 3) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x => by split_ifs; exacts [Bool.toNat_le _, (Bool.toNat_le _).trans (by omega)]) (fun _ _ _ _ _ => le_rfl) fell) u.1 u.2 k
  rwa [one_mul] at this
theorem dummy_calls {m : After.Call After.ideal F T N → Bool} {k k' j : ℕ} (act : ∀ P d b x s,
      Law.Calls (onBelow m) (acting T N loads D F P d b x s) (if isOracle T N F x then k else k')) (choice : ∀ x, (m (.inr x)).toNat ≤ j)
    (u : Pads.Counted T N D F A qH M) (κ y) : Law.Calls m (dummy T N loads D F κ A y) (j + (k * (qH + 3 * M) + k' * M)) := by
  refine calls_aside _ (Law.calls_map.2 (calls_draw fun P => calls_draw fun _ => calls_draw fun _ => calls_draw fun _ =>
    Hop.calls_add ?_ fun b => calls_draw fun _ => calls_draw fun _ => Law.calls_map.2 (serve_two (act _ _ _) (padded_calls u _ _).1 (padded_calls u _ _).2 _)))
  cases rounding κ.s
  exacts [trivial, ⟨choice _, fun _ => trivial⟩]
theorem dummy_bounded (u : Pads.Counted T N D F A qH M) (κ) : After.Bounded F T N (dummy T N loads D F κ A) (qH + 6 * M) (M + 1) := fun y =>
  ⟨Law.calls_mono (dummy_calls (k := 1) (k' := 3) (j := 0) (acting_calls (j := 0) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) le_rfl) (fun _ => le_rfl) u κ y) (by omega),
    Law.calls_mono (dummy_calls (k := 0) (k' := 1) (j := 1) (acting_calls (j := 1) (fun _ => le_rfl)
      (fun x => by cases x <;> simp [After.isOracle, onBelow, Move.isOracle]) (fun _ => le_rfl) le_rfl) (fun _ => le_rfl) u κ y) (by omega)⟩
theorem reseeded_bounded {B : After.Adversary After.ideal F T N} {q m : ℕ} (b : After.Bounded F T N B q m) :
    After.Bounded F T N (reseeded T N F B) q m := by
  refine fun y => ⟨reseeded_calls (fun s t x b => ?_) (fun y => (b y).1) y, reseeded_calls (fun s t x b => ?_) (fun y => (b y).2) y⟩ <;>
    rcases x with (((z | z) | _ | _ | _) | _) | _ <;> (try cases z) <;> exact ⟨le_rfl, fun _ => trivial⟩

/-! ## The layers below -/
theorem pays_sign (E : Evaluator) (n : ℕ) (x : Party → RQ) (d s g : ℕ) : Pays (toSign E n x) (After.rate (Signer.Call.rate d s g) g) 0
    (After.rate (Sums.Call.rate d s (35 * d + g)) (35 * d + g)) (3 * d) 0 := by
  have old := After.paid After.ideal E n d s g
  refine ⟨old.first, fun y u => ?_, old.last⟩
  by_cases e : ∃ i, y = .inl (.inl (.fall i))
  · obtain ⟨i, rfl⟩ := e
    rcases u with ⟨b, W, t, v⟩ | ⟨b, W, t, v⟩
    · exact costs_map (After.costs_widen (costs_map (Whole.costs_ite (fun _ => costs_map (costs_map (costs_drawn fun _ => trivial))) trivial)))
    · exact costs_map (After.costs_widen (costs_map (Whole.costs_ite (fun _ => costs_map (costs_map (costs_drawn fun _ => trivial))) trivial)))
  · refine (show (toSign E n x).host y u = (After.toSign After.ideal E n).host y u from ?_) ▸ old.host y u
    rcases y with (z | y) | y
    · have hz (i) : z ≠ .fall i := fun a => e ⟨i, a ▸ rfl⟩
      rcases u with ⟨b, u⟩ | ⟨b, u⟩
      · exact congrArg (fun p => _ <$> Prog.via _ (ite _ (_ <$> p) _)) (Shown.serve_other hz ..)
      · exact congrArg (fun p => _ <$> Prog.via _ (_ <$> p)) (Shown.serve_other hz ..)
    all_goals rcases u with ⟨_ | _, u⟩ | u <;> rfl
variable {B : After.Adversary After.ideal F T N} {q m : ℕ}
theorem central_costs (t : 1 ≤ T) (l : T ≤ N) (l' : N ≤ 128) (b : After.Bounded F T N B q m) (x d s g i) :
    Whole.Costs (After.rate (Signer.Call.rate d s g) g) (central F T N x B i)
      (3 * d + (max d s * (q + 2 ^ 14 * m + 3) + (40 * d + 260 * s + 3 * (35 * d + g)) * (2 ^ 21 * m) + 3 * d + 0)) :=
  let c := After.fronted _ E F T N B q m t l l' b
  costs_run (pays_sign E T x d s g) (After.imitated _ E F T N _ _ _ d s _ c.1 c.2) i
attribute [local irreducible] Leaves in
theorem central_hinted (x i) : Leaves Key.Hinted (central F T N x B i) := by
  have none : Key.Hinted none := nofun
  have few (f : Forgery types) : Key.Hinted (if Common.weight f.sig.h ≤ 55 then some (f.msg, f.sig) else Option.none) := by
    intro x hx; split_ifs at hx with h
    · cases hx; exact h
    · cases hx
  have a (i) : Leaves Key.Hinted ((After.front After.ideal F T N).run B i) :=
    After.leaves_through (P := fun _ => True) (fun f _ => few f) none (fun _ => leaves_true _) i
  have b (i) : Leaves Key.Hinted ((After.imitate After.ideal F T N).run ((After.front After.ideal F T N).run B) i) :=
    After.leaves_through (fun _ => id) none a i
  exact After.leaves_through (fun _ => id) none b i
/-- The calls of any kind that reach the ideal signer. -/
def reach (q m : ℕ) : ℕ := 3 * 1 + (max 1 1 * (q + 2 ^ 14 * m + 3) + (40 * 1 + 260 * 1 + 3 * (35 * 1 + 1)) * (2 ^ 21 * m) + 3 * 1 + 0)
theorem marks_le (x : (Signer.Call Sign.Top Sign.Batch ⊕ GeneratorSeed × Tamper.Near) ⊕ IdealKeygen.Choice) :
    true.toNat ≤ After.rate (Signer.Call.rate 1 1 1) 1 x := by
  rcases x with (x | _) | _; exacts [Signer.le_rate x, le_rfl, le_rfl]
attribute [local irreducible] Law.Calls Whole.Costs in
/-- The forger calls the hash once for an oracle call and at most 35 times for any other call. -/
theorem asks_forger (rel : Bool) {X} {n : ℕ} (b : ∀ i, Whole.Costs (Sum.elim (Signer.Call.rate 1 0 35) fun _ => 35) (X i) n) (i) :
    Asks ((toForger rel).run (fresh X) i) (n + 68) := by
  have low (i) : Whole.Costs (byMark (onBelow Sign.Call.isOra) 1 34) (fresh X i) n := by
    have := costs_run (After.pays_toStatic exactly 1 0 34 0 35) (costs_run (After.pays_toInner exactly 1 0 35 0 zero_le_one) b) i
    simp only [zero_add, add_zero] at this
    exact this.weaken (fun | .inl _ => le_rfl | .inr _ => (by decide : 34 ≤ 35)) le_rfl
  generalize fresh X = Y at low
  have e : 34 + (n + 34) = n + 68 := by omega
  cases rel
  · exact e ▸ After.calls_moved (L := Graupel.toForger caps Graupel.engine) (Solver.shaped_profile forger_shaped) (by decide)
      (steps_fewer forger_shaped.2 (by omega)) (fun r s => ({ s.1 with r }, s.2)) (fun _ _ i => i) low i
  · exact e ▸ After.calls_moved (L := LastMessage.toForger caps Graupel.engine)
      (Solver.shaped_profile (LastMessage.forger_shaped caps Graupel.engine)) (by decide)
      (steps_fewer (LastMessage.forger_shaped caps Graupel.engine).2 le_rfl) (fun r s => ({ s.1 with r }, s.2)) (fun _ _ i => i) low i
theorem calls_sample {Q β : Type} {R : Q → Type} (μ : PMF β) : Asks (sample μ : Prog Q R β) 0 := fun _ _ => trivial
theorem asks_none {Q α : Type} {R : Q → Type} (p : Prog Empty Nothing α) : Asks (p.via (·.elim) : Prog Q R α) 0 :=
  calls_via (c := fun _ => false) (k := 0) (n := 0) (avoids_iff.1 (avoids_none p)) (·.elim)
theorem asks_solving (rel S) {β : Type} (rows) : Asks (solving rel S (β := β) rows) 1 := ⟨le_rfl, fun _ _ _ => asks_none _⟩
theorem asks_tries {Q α : Type} {R : Q → Type} {β : Type} (ν : PMF β) (f : β → Option α) (n : ℕ) :
    Asks (firstSome (f <$> sample ν : Prog Q R _) n) 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    intro b _
    show Law.Calls _ ((f b).elim _ _) 0
    cases f b
    exacts [ih, trivial]
attribute [local irreducible] Law.Calls Whole.Costs firstSome in
theorem costs : Costs := fun T N loads D E F c A qH M t l l' u => by
  refine ⟨fun h => ⟨forger_bounded u, asks_solving .., asks_solving .., fun i => ?_⟩, dummy_bounded u, fun i => ?_⟩
  · have low := After.central_costs After.fronted After.imitated After.paid t l l' (forger_bounded (loads := loads) (c := c) (h := h) u) 1 0 35
    refine calls_le (asks_tries _ _ _) (fun o => ?_) (Nat.zero_add _).le
    cases o
    · unfold Law.Calls; trivial
    refine calls_le (calls_sample _) (fun _ => calls_le (calls_sample _) (fun _ => calls_le (calls_sample _) (fun _ =>
      calls_le (calls_sample _) (fun a => Law.calls_mono (asks_forger _ (costs_run (pays_rows _ a _ 1 0 35 0 zero_le_one) low) i) ?_)
        (Nat.zero_add _).le) (Nat.zero_add _).le) (Nat.zero_add _).le) (Nat.zero_add _).le
    rw [Nat.max_zero]; omega
  · refine calls_le (calls_sample _) (fun κ => Law.calls_mono (asks_forger _ (costs_run (After.pays_toCore exactly 1 0 35 0 zero_le_one)
      (central_costs t l l' (reseeded_bounded (dummy_bounded u κ)) _ 1 0 35)) i) ?_) (Nat.zero_add _).le
    rw [Nat.max_zero]; omega
end Graupel.Adaptive.Keygen.Back
