import MoulinMajority.Sealed.OnBytes.Chosen.Proof.TablesBase
import MoulinMajority.Sealed.OnBytes.Proof.TablesDraw
/-! # Hedges, draws, secrets, coins and pair keys are hidden -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Chosen
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
open Many (Up low lowLaw isEval)
set_option exponentiation.threshold 600

theorem primed_eq (k : ℕ) (B : Caller (Prim.Ans (G := G))) :
    (primed G k).chance B = (lazy (wideLaw G) ((B ()).via (direct k)) (fun _ => none) true).toReal := by
  rw [primed, chance_on]
  refine congrArg (fun p => (lazy (wideLaw G) p (fun _ => none) true).toReal) ?_
  show (B ()).serve (fun x s => (·, s) <$> direct k x) () >>= (fun r => pure r.1) = _
  induction B () with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih =>
    show ((_ <$> direct _ x) >>= _) >>= _ = direct _ x >>= _
    rw [bind_map_left, LawfulMonad.bind_assoc]; exact congrArg _ (funext ih)
def Ends {Q : Type} {R : Q → Type} : Prog Q R α → Prop | .ret _ => True | _ => False
/-- One call that reads no hidden name. -/
def Once {N K X Z : Type} {Y : X → Type} {V : Z → Type} : Prog _ (Up N K Y V) α → Prop
  | .ask a f => (∀ y, Ends (f y)) ∧ isEval a = false | _ => False
theorem Once.out {N K X Z : Type} {Y : X → Type} {V : Z → Type} {p : Prog _ (Up N K Y V) α} (h : Once p) :
    ∃ a, ∃ f : Up N K Y V a → α, p = .ask a (fun y => .ret (f y)) ∧ ¬ isEval a := by
  cases p with
  | ask a k =>
    have : ∀ y, ∃ b, k y = .ret b := fun y => by
      have := h.1 y
      cases e : k y <;> rw [e] at this
      exacts [⟨_, rfl⟩, this.elim, this.elim]
    choose f e using this
    exact ⟨a, f, congrArg _ (funext e), by rw [h.2]; exact Bool.false_ne_true⟩
  | _ => exact h.elim
/-- One level: the cells of both games lie among the cells of the box, through the map e. -/
theorem level {N K X : Type} [Fintype N] [Nonempty N] {Y : X → Type} [∀ x, Countable (Y x)] (ν : (x : X) → PMF (Y x)) (k : ℕ)
    (e : WideAt G → Hop.Keyed.Cell N K X ⊕ WideAt G) (c : ∀ z, Many.Low N K Y (Wide G) (e z) = Wide G z)
    (inj : Injective e) (law : ∀ z, (lowLaw ν (wideLaw G) (e z)).map (cast (c z)) = wideLaw G z)
    (r : (z : WideAt G) → Prog _ (Up N K Y (Wide G)) (Wide G z))
    (early : ∀ q, (direct k q).via (fun z => cast (c z) <$> call (e z)) = ((direct (k + 1) q).via r).via (low false))
    (late : ∀ q, (direct (k + 1) q).via (fun z => cast (c z) <$> call (e z)) = ((direct (k + 1) q).via r).via (low true))
    (o cnt : Prim G → Bool)
    (marked : ∀ q : Prim G, o q → Once ((direct (k + 1) q).via r))
    (quiet : ∀ q : Prim G, ¬ o q → Law.Calls Many.isAsk ((direct (k + 1) q).via r) 0)
    (few : ∀ q : Prim G, Upto isEval ((direct (k + 1) q).via r) (cnt q).toNat)
    (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds o B) (h : Law.Calls cnt (B ()) m) :
    Near ((primed G k).chance B) ((primed G (k + 1)).chance B) (v.hideX 1 0 (m / Fintype.card N))
      (v.hideE 1 0 (m / Fintype.card N) + m ^ 2 / (2 * Fintype.card N)) := by
  have := Many.hidden m ν (wideLaw G) (fun q => (direct (k + 1) q).via r) o (fun q u => (marked q u).out) quiet B v hv (Upto.via ⟨h⟩ few).1
  rw [via_twice, via_twice, ← funext early, ← funext late, ← via_twice, ← via_twice,
    tools.tables.1 _ _ _ _ _ _ _ e (fun z => cast (c z)) _ inj law, tools.tables.1 _ _ _ _ _ _ _ e (fun z => cast (c z)) _ inj law] at this
  rwa [primed_eq k, primed_eq (k + 1)]

/-! ## Level 0 -/
def place₀ : WideAt G → Hop.Keyed.Cell Dig (Party G) (Source) ⊕ WideAt G
  | .inl (.inl (.inl (.base (.draw k s)))) => .inl (.base k s)
  | .inr (.hedge i) => .inl (.name i)
  | .inr (.draw i s) => .inl (.own i s)
  | z => .inr z
def back₀ : Hop.Keyed.Cell Dig (Party G) (Source) ⊕ WideAt G → WideAt G
  | .inl (.base k s) => .inl (.inl (.inl (.base (.draw k s))))
  | .inl (.name i) => .inr (.hedge i)
  | .inl (.own i s) => .inr (.draw i s)
  | .inr z => z
def route₀ : (z : WideAt G) → Prog _ (Up Dig (Party G) (fun _ : Source => Dig) (Wide G)) (Wide G z)
  | .inl (.inl (.inl (.base (.draw k s)))) => .ask (.inl (.ask k s)) .ret
  | .inr (.draw i s) => .ask (.inl (.eval i s)) .ret
  | z => .ask (.inr z) .ret
theorem same₀ (z : WideAt G) : Many.Low Dig (Party G) (fun _ : Source => Dig) (Wide G) (place₀ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
theorem level₀ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G 0).chance B) ((primed G 1).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (fun _ => unif Dig) 0 place₀ same₀ (LeftInverse.injective (g := back₀) fun z => ?_) (fun z => ?_) route₀ (fun q => ?_) (fun q => ?_)
    Prim.marked Prim.draws (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)

/-! ## Level 1 -/
def place₁ : WideAt G → Hop.Keyed.Cell Dig (Party G × Source) (Bool × Party G × ℕ) ⊕ WideAt G
  | .inl (.inl (.inl (.base (.nonce dr i n)))) => .inl (.base dr (false, i, n))
  | .inl (.inl (.inl (.base (.secret dr i n)))) => .inl (.base dr (true, i, n))
  | .inl (.inl (.inl (.nonce i s))) => .inl (.own (i, s) (false, i, s.1 % 2 ^ 64))
  | .inr (.draw i s) => .inl (.name (i, s))
  | .inr (.secret i s) => .inl (.own (i, s) (true, i, s.1 % 2 ^ 64))
  | z => .inr z
def back₁ : Hop.Keyed.Cell Dig (Party G × Source) (Bool × Party G × ℕ) ⊕ WideAt G → WideAt G
  | .inl (.base dr (false, i, n)) => .inl (.inl (.inl (.base (.nonce dr i n))))
  | .inl (.base dr (true, i, n)) => .inl (.inl (.inl (.base (.secret dr i n))))
  | .inl (.own k (false, _)) => .inl (.inl (.inl (.nonce k.1 k.2)))
  | .inl (.own k (true, _)) => .inr (.secret k.1 k.2)
  | .inl (.name k) => .inr (.draw k.1 k.2)
  | .inr z => z
def route₁ : (z : WideAt G) → Prog _ (Up Dig (Party G × Source) (fun _ : Bool × Party G × ℕ => Dig) (Wide G)) (Wide G z)
  | .inl (.inl (.inl (.base (.nonce dr i n)))) => .ask (.inl (.ask dr (false, i, n))) .ret
  | .inl (.inl (.inl (.base (.secret dr i n)))) => .ask (.inl (.ask dr (true, i, n))) .ret
  | .inl (.inl (.inl (.nonce i s))) => .ask (.inl (.eval (i, s) (false, i, s.1 % 2 ^ 64))) .ret
  | .inr (.secret i s) => .ask (.inl (.eval (i, s) (true, i, s.1 % 2 ^ 64))) .ret
  | z => .ask (.inr z) .ret
theorem same₁ (z : WideAt G) : Many.Low Dig (Party G × Source) (fun _ : Bool × Party G × ℕ => Dig) (Wide G) (place₁ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
theorem level₁ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G 1).chance B) ((primed G 2).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (fun _ => unif Dig) 1 place₁ same₁ (LeftInverse.injective (g := back₁) fun z => ?_) (fun z => ?_) route₁ (fun q => ?_) (fun q => ?_)
    Prim.marked Prim.draws (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)

abbrev Rest₂ (G : Setup) := (Dig × Party G) ⊕ Deal G × Party G × Party G
abbrev Rest₂.Ans (G : Setup) : Rest₂ G → Type := Two (fun _ => Fin 64 → Dig) fun _ => Short
instance (x : Rest₂ G) : Countable (Rest₂.Ans G x) := by cases x <;> infer_instance
instance (x : Keyed G) : Countable x.Ans := by cases x <;> infer_instance
instance (x : Locked G) : Countable x.Ans := by cases x <;> infer_instance
/-! ## Level 2 -/
def place₂ : WideAt G → Hop.Keyed.Cell Dig (Party G × Source) (Rest₂ G) ⊕ WideAt G
  | .inl (.inl (.inl (.base (.seeds sv th i)))) => .inl (.base sv (.inl (th, i)))
  | .inl (.inl (.inr (.base (.coins sv t i j)))) => .inl (.base sv (.inr (t, i, j)))
  | .inl (.inl (.inl (.seeds i s th))) => .inl (.own (i, s) (.inl (th, i)))
  | .inr (.coins i s t j) => .inl (.own (i, s) (.inr (t, i, j)))
  | .inr (.secret i s) => .inl (.name (i, s))
  | z => .inr z
def back₂ : Hop.Keyed.Cell Dig (Party G × Source) (Rest₂ G) ⊕ WideAt G → WideAt G
  | .inl (.base sv (.inl x)) => .inl (.inl (.inl (.base (.seeds sv x.1 x.2))))
  | .inl (.base sv (.inr x)) => .inl (.inl (.inr (.base (.coins sv x.1 x.2.1 x.2.2))))
  | .inl (.own k (.inl x)) => .inl (.inl (.inl (.seeds k.1 k.2 x.1)))
  | .inl (.own k (.inr x)) => .inr (.coins k.1 k.2 x.1 x.2.2)
  | .inl (.name k) => .inr (.secret k.1 k.2)
  | .inr z => z
def route₂ : (z : WideAt G) → Prog _ (Up Dig (Party G × Source) (Rest₂.Ans G) (Wide G)) (Wide G z)
  | .inl (.inl (.inl (.base (.seeds sv th i)))) => .ask (.inl (.ask sv (.inl (th, i)))) .ret
  | .inl (.inl (.inr (.base (.coins sv t i j)))) => .ask (.inl (.ask sv (.inr (t, i, j)))) .ret
  | .inl (.inl (.inl (.seeds i s th))) => .ask (.inl (.eval (i, s) (.inl (th, i)))) .ret
  | .inr (.coins i s t j) => .ask (.inl (.eval (i, s) (.inr (t, i, j)))) .ret
  | z => .ask (.inr z) .ret
theorem same₂ (z : WideAt G) : Many.Low Dig (Party G × Source) (Rest₂.Ans G) (Wide G) (place₂ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
theorem level₂ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked B) (h : Law.Calls Prim.draws (B ()) m) :
    Near ((primed G 2).chance B) ((primed G 3).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (laws (fun _ => unif (Fin 64 → Dig)) fun _ => unif Short) 2 place₂ same₂ (LeftInverse.injective (g := back₂) fun z => ?_) (fun z => ?_) route₂ (fun q => ?_) (fun q => ?_)
    Prim.marked Prim.draws (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)

/-! ## Level 3 -/
def place₃ : WideAt G → Hop.Keyed.Cell Short (Party G × Source × Deal G × Party G) (Party G) ⊕ WideAt G
  | .inl (.inl (.inr (.made j m))) => .inl (.base m j)
  | .inr (.coins i s t j) => .inl (.name (i, s, t, j))
  | .inl (.inl (.inr (.sent i s t j))) => .inl (.own (i, s, t, j) j)
  | z => .inr z
def back₃ : Hop.Keyed.Cell Short (Party G × Source × Deal G × Party G) (Party G) ⊕ WideAt G → WideAt G
  | .inl (.base m j) => .inl (.inl (.inr (.made j m)))
  | .inl (.name k) => .inr (.coins k.1 k.2.1 k.2.2.1 k.2.2.2)
  | .inl (.own k _) => .inl (.inl (.inr (.sent k.1 k.2.1 k.2.2.1 k.2.2.2)))
  | .inr z => z
def route₃ : (z : WideAt G) → Prog _ (Up Short (Party G × Source × Deal G × Party G) (fun _ : Party G => Ct) (Wide G)) (Wide G z)
  | .inl (.inl (.inr (.made j m))) => .ask (.inl (.ask m j)) .ret
  | .inl (.inl (.inr (.sent i s t j))) => .ask (.inl (.eval (i, s, t, j) j)) .ret
  | z => .ask (.inr z) .ret
theorem same₃ (z : WideAt G) : Many.Low Short (Party G × Source × Deal G × Party G) (fun _ : Party G => Ct) (Wide G) (place₃ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
theorem level₃ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.encs B) (h : Law.Calls Prim.sends (B ()) m) :
    Near ((primed G 3).chance B) ((primed G 4).chance B) (v.hideX 1 0 (m / Fintype.card Short))
      (v.hideE 1 0 (m / Fintype.card Short) + m ^ 2 / (2 * Fintype.card Short)) := by
  refine level (fun _ => unif Ct) 3 place₃ same₃ (LeftInverse.injective (g := back₃) fun z => ?_) (fun z => ?_) route₃ (fun q => ?_) (fun q => ?_)
    Prim.encs Prim.sends (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)

/-! ## Level 6 -/
def place₆ : WideAt G → Hop.Keyed.Cell Dig (Option (Handle G) × Party G × Party G) (Locked G) ⊕ WideAt G
  | .inl (.inl (.inl (.base (.keyed k u)))) => .inl (.base k (.inl u))
  | .inl (.inl (.inr (.base (.pad k rid a b)))) => .inl (.base k (.inr (rid, a, b)))
  | .inl (.inl (.inr (.pad h rid a b))) => .inl (.own (h, pairOf a b) (.inr (rid, a, b)))
  | .inr (.key h p) => .inl (.name (h, p))
  | .inl (.inl (.inr (.run h rid p))) => .inl (.own (h, p) (.inl (.run rid p)))
  | .inl (.inl (.inr (.echo h a b v e))) => .inl (.own (h, pairOf a b) (.inl (.echo a b v e)))
  | .inl (.inl (.inr (.mark h l a b v))) => .inl (.own (h, pairOf a b) (.inl (.mark l a b v)))
  | z => .inr z
def back₆ : Hop.Keyed.Cell Dig (Option (Handle G) × Party G × Party G) (Locked G) ⊕ WideAt G → WideAt G
  | .inl (.base k (.inl u)) => .inl (.inl (.inl (.base (.keyed k u))))
  | .inl (.base k (.inr x)) => .inl (.inl (.inr (.base (.pad k x.1 x.2.1 x.2.2))))
  | .inl (.name k) => .inr (.key k.1 k.2)
  | .inl (.own k u) => .inl (.inl (.inr (extraOf k.1 u)))
  | .inr z => z
def route₆ : (z : WideAt G) → Prog _ (Up Dig (Option (Handle G) × Party G × Party G) (Locked.Ans (G := G)) (Wide G)) (Wide G z)
  | .inl (.inl (.inl (.base (.keyed k u)))) => .ask (.inl (.ask k (.inl u))) .ret
  | .inl (.inl (.inr (.base (.pad k rid a b)))) => .ask (.inl (.ask k (.inr (rid, a, b)))) .ret
  | .inl (.inl (.inr (.pad h rid a b))) => .ask (.inl (.eval (h, pairOf a b) (.inr (rid, a, b)))) .ret
  | .inl (.inl (.inr (.run h rid p))) => .ask (.inl (.eval (h, p) (.inl (.run rid p)))) .ret
  | .inl (.inl (.inr (.echo h a b v e))) => .ask (.inl (.eval (h, pairOf a b) (.inl (.echo a b v e)))) .ret
  | .inl (.inl (.inr (.mark h l a b v))) => .ask (.inl (.eval (h, pairOf a b) (.inl (.mark l a b v)))) .ret
  | z => .ask (.inr z) .ret
theorem same₆ (z : WideAt G) : Many.Low Dig (Option (Handle G) × Party G × Party G) (Locked.Ans (G := G)) (Wide G) (place₆ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
theorem level₆ (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ) (hv : v.Bounds Prim.marked' B) (h : Law.Calls Prim.evals (B ()) m) :
    Near ((primed G 6).chance B) ((primed G 7).chance B) (v.hideX 1 0 (m / Fintype.card Dig))
      (v.hideE 1 0 (m / Fintype.card Dig) + m ^ 2 / (2 * Fintype.card Dig)) := by
  refine level (Locked.law) 6 place₆ same₆ (LeftInverse.injective (g := back₆) fun z => ?_) (fun z => ?_) route₆ (fun q => ?_) (fun q => ?_)
    Prim.marked' Prim.evals (fun q u => ?_) (fun q u => ?_) (fun q => ?_) B v m hv h
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
  · rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · cases c with | base x => cases x <;> exact PMF.map_id _ | _ => exact PMF.map_id _
    · exact PMF.map_id _
    · cases c <;> exact PMF.map_id _
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> rfl
    | more x => cases x <;> rfl
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> rfl
    | _ => rfl
  · cases q with
    | ask x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | more x => cases x <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
    | _ => first | exact absurd u Bool.false_ne_true | exact ⟨fun _ => trivial, rfl⟩
  · cases q with
    | ask x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => first | exact absurd rfl u | repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
  · refine ⟨?_⟩
    cases q with
    | ask x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | more x => cases x <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | eval h' w => cases h' <;> rcases w with (_ | _ | _) | _ <;> repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)
    | _ => repeat' (first | exact trivial | refine ⟨Nat.zero_le _, fun _ => ?_⟩ | refine ⟨Nat.le_refl _, fun _ => ?_⟩)

theorem card_dig : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem card_short : ((Fintype.card Short : ℕ) : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem drawsHidden : DrawsHidden := fun G B v m hv h k hk => by
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num, ← card_dig]
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  exacts [level₀ B v m hv h, level₁ B v m hv h, level₂ B v m hv h]
theorem keysHidden : KeysHidden := fun G B v m hv h => by
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 by norm_num, ← card_dig]; exact level₆ B v m hv h
theorem coinsHidden : CoinsHidden := fun G B m e hm he => by
  have := level₃ B (.counted e) m ((tools.meets _ _ _ _ Prim.encs).1 B e fun _ => he) hm
  simp only [Near, Gains.counted, card_short, add_zero, Nat.cast_one, one_mul, Nat.cast_zero] at this
  rw [show (2 : ℝ) ^ 257 = 2 * 2 ^ 256 by norm_num, mul_div_assoc]
  exact (Real.sqrt_le_sqrt_iff (add_nonneg (chance_nonneg ..) (by positivity))).1 this
end MoulinMajority.Sealed.OnBytes.Chosen
