import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.Costs
/-! # Key generation under adaptive corruption: the calls of the two layers -/
noncomputable section
namespace Graupel.Adaptive.Keygen
open Classical Finset Function Common Common.Threshold Common.Hop
open Graupel.Keygen.Whole (Names View Reply Public)
open Graupel.Keygen.Whole.Counting (serve_two serve_one dite_calls calls_aside take_calls)
namespace Counting
/-- A host that pays k for a call of the first mark and k' for a call of the second. -/
theorem serve_pair {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {a b : Q → Bool} {c : Q' → Bool}
    {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {k k' : ℕ} (hg : ∀ x s, Law.Calls c (g x s) (k * (a x).toNat + k' * (b x).toNat))
    {p : Prog Q R α} {m m' : ℕ} (u : Law.Calls a p m) (u' : Law.Calls b p m') (s : σ) :
    Law.Calls c (p.serve g s) (k * m + k' * m') := by
  induction p generalizing m m' s with
  | ret a => trivial
  | draw q f ih => exact fun b hb => ih b (u b hb) (u' b hb) s
  | ask x f ih =>
    refine calls_le (p := g x s) (hg x s) (fun r => ih r.1 (u.2 r.1) (u'.2 r.1) r.2) (le_of_eq ?_)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le u.1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le u'.1
    simp only [Nat.add_sub_cancel_left]; ring
variable {T N : ℕ} {h : Party} {loads : Table → Prop} {D : Tape} {E : Evaluator} {F : Primitives E}

/-! ## Steps -/
theorem views_calls {v : View} {ι : ℕ} {r : Reply} {α : Type} (a : α) (f : View → α) :
    Law.Calls (fun _ => true) ((v.take ι r).elim (pure a) fun p => f <$> onViews p) 3 := by
  rcases e : v.take ι r with _ | p
  · trivial
  · exact Law.calls_map.2 (calls_via (k := 1) (take_calls v ι r p e) fun z => by cases z <;> exact calls_one _)
theorem step_calls (C : Finset Party) (s : Run) (i r O u) : Law.Calls (fun _ => true) (s.step T N C loads i r O u) 3 := views_calls ..
theorem solo_calls (C : Finset Party) (s : Solo) (r) : Law.Calls (fun _ => true) (s.step T N h C r) 3 :=
  calls_ite trivial (views_calls ..)

/-! ## The layer that plays all parties but h -/
section
variable {c : Solo.Call T N F ⊕ Names → Bool} {k k' a b : ℕ}
  (oracle : ∀ z, (c (.inl (.move (.oracle z)))).toNat ≤ k) (stream : ∀ z, (c (.inl (.stream z))).toNat ≤ k)
  (list : ∀ i, (c (.inl (.list i))).toNat ≤ a) (reply : ∀ r, (c (.inl (.reply r))).toNat ≤ b)
  (change : ∀ d, (c (.inl (.change d))).toNat ≤ b) (step : a + (k * 3 + b) ≤ k')
  (move : ∀ x : Move (scheme F T N), (c (.inl (.move x))).toNat ≤ if x.isOracle then k else k')
  (fall : ∀ i, (c (.inl (.move (.corrupt i)))).toNat + (c (.inl (.point i))).toNat ≤ k')
include oracle stream list reply change in
theorem stepping_calls (C s i r O u) : Law.Calls c (stepping T N h F loads C s i r O u) (a + (k * 3 + b)) := by
  refine calls_add (calls_ite trivial (Law.calls_map.2 (calls_call _ (list i)))) fun s =>
    calls_add (calls_via (step_calls C s i _ O u) fun z => ?_) ?_
  · rcases z with z | z
    exacts [calls_call _ ((oracle z).trans (Nat.mul_one k).ge), calls_call _ ((stream z).trans (Nat.mul_one k).ge)]
  · rintro ⟨_ | m | p, s'⟩
    · trivial
    · exact calls_ite trivial (Law.calls_map.2 (calls_call _ (reply _)))
    · exact calls_ite trivial (Law.calls_map.2 (calls_call _ (change _)))
include oracle stream list reply change step move fall
/-- The answer to a call of an oracle or a stream makes at most k marked calls, and any other answer at most k'. -/
theorem playing_calls (x s) : Law.Calls c (playing T N h F loads D x s) (if isOracle T N F (.inl x) then k else k') := by
  rcases x with x | z | ⟨i, r, O, u⟩ | i
  · exact calls_ite (Law.calls_map.2 (calls_call _ (move x))) trivial
  · exact Law.calls_map.2 (calls_call _ (stream z))
  · exact calls_ite trivial (Law.calls_map.2 (Law.calls_mono (stepping_calls oracle stream list reply change _ _ i r O u) step))
  · refine calls_ite trivial (calls_le (calls_call _ le_rfl) (fun u => ?_) (fall i))
    cases u
    exacts [trivial, Law.calls_map.2 (calls_call _ le_rfl)]
end

/-! ## Four marks on the calls of the game with one party -/
/-- The calls that lead to oracle calls below, to a step of h, and to other moves below. -/
def asks : Solo.Call T N F ⊕ Names → Bool | .inl (.move x) => x.isOracle | _ => false
def steps : Solo.Call T N F ⊕ Names → Bool | .inl (.reply _) => true | _ => false
def moves : Solo.Call T N F ⊕ Names → Bool | .inl (.move x) => !x.isOracle | .inl (.change _) => true | _ => false
theorem playing_all (x s) : Law.Calls (fun _ => true) (playing T N h F loads D x s) (if isOracle T N F (.inl x) then 1 else 6) :=
  playing_calls (a := 1) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (by norm_num) (fun x => by split_ifs <;> simp) (fun _ => by simp) x s
theorem playing_asks (x s) : Law.Calls asks (playing T N h F loads D x s) (if isOracle T N F (.inl x) then 1 else 3) :=
  playing_calls (a := 0) (b := 0) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) le_rfl
    (fun x => by cases x <;> simp [asks, Move.isOracle]) (fun _ => Nat.zero_le _) x s
theorem playing_steps (x s) : Law.Calls steps (playing T N h F loads D x s) (if isOracle T N F (.inl x) then 0 else 1) :=
  playing_calls (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => zero_le_one) le_rfl
    (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _) x s
theorem playing_moves (x s) : Law.Calls moves (playing T N h F loads D x s) (if isOracle T N F (.inl x) then 0 else 1) :=
  playing_calls (a := 0) (b := 1) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ => le_rfl) le_rfl
    (fun x => by cases x <;> simp [moves, Move.isOracle]) (fun _ => le_rfl) x s
/-- The layer over the ideal engine adds one call, which names the shares. -/
theorem guess_calls {c : Solo.Call T N F ⊕ Names → Bool} {k k' : ℕ}
    (play : ∀ x s, Law.Calls c (playing T N h F loads D x s) (if isOracle T N F (.inl x) then k else k'))
    (name : ∀ σ, (c (.inr σ)).toNat ≤ k') {n : Count} {A : Adversary T N loads D F n} {qH M : ℕ} (u : Counted T N loads D F n A qH M) :
    Law.Calls c (guess T N h F loads D A ()) (k * qH + k' * M) := fun s _ => by
  refine calls_add (m := 0) (p := (A ()).serve (guessing T N h F loads D) (false, s)) (serve_two (fun x s => ?_) u.1 u.2 _)
    fun _ => trivial
  rcases x with x | σ
  · exact Law.calls_map.2 (play x _)
  · exact calls_ite trivial fun _ _ => ⟨name _, fun _ => trivial⟩

/-! ## The reduction -/
section
variable {c : After.Call After.ideal F T N → Bool}
theorem relay_calls {k : ℕ} (oracle : ∀ z, (c (.inl (.inl (.oracle z)))).toNat ≤ k) (P : Public) (z : Ask) :
    Law.Calls (onBelow c) (relay T N F P z) k := by
  rcases z with z | (ω | ω | ω)
  · exact calls_call _ (oracle z)
  all_goals exact calls_ite trivial (calls_call _ (Nat.zero_le _))
theorem stream_calls (P : Public) (z) : Law.Calls (onBelow c) (relay T N F P (.inr z)) 0 := by
  rcases z with ω | ω | ω <;> exact calls_ite trivial (calls_call _ (Nat.zero_le _))
theorem answering_calls {k : ℕ} {n : Solo.Call T N F ⊕ Names → ℕ} (oracle : ∀ z, (c (.inl (.inl (.oracle z)))).toNat ≤ k)
    (move : ∀ x, (c (.inl (.inl x))).toNat ≤ n (.inl (.move x))) (reply : ∀ r, k * 3 ≤ n (.inl (.reply r)))
    (change : ∀ d d', (c (.inl (.inr d'))).toNat ≤ n (.inl (.change d))) (x s) :
    Law.Calls (onBelow c) (answering T N h F x s) (n x) := by
  rcases x with ((z | ⟨i, run, y⟩ | i | ⟨_, y⟩) | z | r | i | i | d) | σ
  · exact Law.calls_map.2 (calls_call _ (move _))
  · exact Law.calls_map.2 (calls_call _ (move _))
  · exact calls_ite trivial (Law.calls_map.2 (calls_call _ (move _)))
  · exact y.elim
  · exact Law.calls_map.2 (Law.calls_mono (stream_calls _ z) (Nat.zero_le _))
  · exact Law.calls_map.2 (Law.calls_mono (calls_via (solo_calls _ _ r) fun z =>
      Law.calls_mono (relay_calls oracle _ z) (Nat.mul_one k).ge) (reply r))
  · trivial
  · trivial
  · exact calls_ite (Law.calls_map.2 (calls_call _ (change d _))) trivial
  · trivial
theorem first_calls {j : ℕ} (choice : ∀ x, (c (.inr x)).toNat ≤ j) (y) : Law.Calls (onBelow c) ((toIdeal T N h F).first y) j := by
  intro _ _ _ _ _ _ _ _ _ _ _ _
  exact dite_calls (fun _ => ⟨choice _, fun _ _ _ => trivial⟩) fun _ _ _ => trivial
theorem reseeded_calls (same : ∀ s t x b, Law.Calls c (exchange T N F s t x b) (c x).toNat)
    {B : After.Adversary After.ideal F T N} {n : ℕ} (u : ∀ y, Law.Calls c (B y) n) (y) : Law.Calls c (reseeded T N F B y) n :=
  fun _ _ => Law.calls_map.2 (serve_one (same _ _) (u _) _)
end
/-- The counts of the forger for an adversary in the game with one party. -/
theorem forger_calls {n : Count} {B : (solo T N h F n).Adversary} {a b m : ℕ} (ua : Law.Calls asks (B ()) a)
    (ub : Law.Calls steps (B ()) b) (um : Law.Calls moves (B ()) m) :
    After.Bounded F T N (Solo.forger T N F n h B) (a + 3 * b) (m + 1) := by
  have one (y) : Law.Calls (After.isOracle F T N) ((toIdeal T N h F).run B y) (a + 3 * b) := by
    refine calls_aside _ (calls_le (first_calls (j := 0) (fun _ => le_rfl) y) (fun _ => calls_add (m := 0)
      (serve_pair (k := 1) (k' := 3) (answering_calls (k := 1) (fun _ => le_rfl) (fun x => ?_) (fun _ => le_rfl) fun _ _ => le_rfl)
        ua ub _) fun _ => trivial) (by omega))
    cases x <;> exact le_rfl
  have two (y) : Law.Calls (!After.isOracle F T N ·) ((toIdeal T N h F).run B y) (m + 1) := by
    refine calls_aside _ (calls_le (first_calls (j := 1) (fun _ => le_rfl) y) (fun _ => calls_add (m := 0)
      (serve_one (answering_calls (k := 0) (fun _ => le_rfl) (fun x => ?_) (fun _ => le_rfl) fun _ _ => le_rfl) um _)
        fun _ => trivial) (by omega))
    cases x <;> exact le_rfl
  refine fun y => ⟨reseeded_calls (fun s t x b => ?_) one y, reseeded_calls (fun s t x b => ?_) two y⟩ <;>
    rcases x with (((z | z) | _ | _ | _) | _) | _ <;> (try cases z) <;> exact ⟨le_rfl, fun _ => trivial⟩
end Counting
open Counting

theorem guessCalls : GuessCalls := fun T N loads D E F c A qH M h u => by
  have := guess_calls (h := h) playing_all (fun _ => by simp) u
  rwa [one_mul] at this
theorem costs : Costs := fun T N loads D E F c A qH M h u => by
  have := forger_calls (guess_calls (h := h) playing_asks (fun _ => Nat.zero_le _) u)
    (guess_calls playing_steps (fun _ => Nat.zero_le _) u) (guess_calls playing_moves (fun _ => Nat.zero_le _) u)
  rwa [show 1 * qH + 3 * M + 3 * (0 * qH + 1 * M) = qH + 6 * M by ring, show 0 * qH + 1 * M + 1 = M + 1 by ring] at this
end Graupel.Adaptive.Keygen
