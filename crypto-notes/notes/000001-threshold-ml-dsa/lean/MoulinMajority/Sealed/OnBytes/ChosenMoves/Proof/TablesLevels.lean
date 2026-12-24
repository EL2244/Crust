import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.TablesBase
import MoulinMajority.Sealed.OnBytes.Proof.TablesDraw
/-! # Hedges, draws, secrets, coins and pair keys are hidden -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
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
abbrev Rest₂ (G : Setup) := (Dig × ℕ) ⊕ Deal G × Party G × Party G
abbrev Rest₂.Ans (G : Setup) : Rest₂ G → Type := Two (fun _ => Fin 64 → Dig) fun _ => Short
instance (x : Rest₂ G) : Countable (Rest₂.Ans G x) := by cases x <;> infer_instance
/-! ## Level 2 -/
def place₂ : WideAt G → Hop.Keyed.Cell Dig (Party G × Source) (Rest₂ G) ⊕ WideAt G
  | .inl (.inl (.inl (.base (.seeds sv th i)))) => .inl (.base sv (.inl (th, i)))
  | .inl (.inl (.inr (.base (.coins sv t i j)))) => .inl (.base sv (.inr (t, i, j)))
  | .inl (.inl (.inl (.seeds i s th))) => .inl (.own (i, s) (.inl (th, G.point i)))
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
  | .inl (.inl (.inl (.seeds i s th))) => .ask (.inl (.eval (i, s) (.inl (th, G.point i)))) .ret
  | .inr (.coins i s t j) => .ask (.inl (.eval (i, s) (.inr (t, i, j)))) .ret
  | z => .ask (.inr z) .ret
theorem same₂ (z : WideAt G) : Many.Low Dig (Party G × Source) (Rest₂.Ans G) (Wide G) (place₂ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · rfl
    · cases c <;> rfl
/-! ## Level 6 -/
/-- What a pair key reads beside itself. -/
abbrev Rest₆ (G : Setup) := Keying G ⊕ Dig × Labels G
abbrev Rest₆.Ans (G : Setup) : Rest₆ G → Type := Two Keying.Ans fun _ => Pad
def Rest₆.law : (u : Rest₆ G) → PMF (Rest₆.Ans G u)
  | .inl (.run ..) => unif _ | .inl (.echo ..) => unif _ | .inl (.mark ..) => unif _ | .inr _ => unif _
instance (x : Keying G) : Countable x.Ans := by cases x <;> infer_instance
instance (x : Rest₆ G) : Countable (Rest₆.Ans G x) := by cases x <;> infer_instance
abbrev Named₆ (G : Setup) := Option (Handle G) × Party G × Party G
def place₆ : WideAt G → Hop.Keyed.Cell Dig (Named₆ G) (Rest₆ G) ⊕ WideAt G
  | .inl (.inl (.inl (.base (.keyed k u)))) => .inl (.base k (.inl u))
  | .inl (.inl (.inr (.base (.pad k rid n)))) => .inl (.base k (.inr (rid, n)))
  | .inr (.key h p) => .inl (.name (h, p))
  | .inl (.inl (.inr (.run h rid p n))) => .inl (.own (h, p) (.inl (.run rid n)))
  | z@(.inl (.inl (.inr (.pad h rid a b n)))) => if ∃ R, n = marks h R a b then .inl (.own (h, pairOf a b) (.inr (rid, n))) else .inr z
  | z@(.inl (.inl (.inr (.echo h a b n v e)))) => if ∃ R, n = marks h R a b then .inl (.own (h, pairOf a b) (.inl (.echo n v e))) else .inr z
  | z@(.inl (.inl (.inr (.mark h l a b n v)))) => if ∃ R, n = nums h R a b then .inl (.own (h, pairOf a b) (.inl (.mark l n v))) else .inr z
  | z => .inr z
/-- The direction of the pair p that has the labels n. -/
def facing (f : Finset (Party G) → Party G → Party G → Labels G) (p : Party G × Party G) (n : Labels G) : Party G × Party G :=
  if ∃ R, n = f R p.1 p.2 then p else p.swap
theorem facing_eq {f : Finset (Party G) → Party G → Party G → Labels G} (sw : ∀ R R' a b, a ≠ b → f R a b ≠ f R' b a) {a b n} (e : ∃ R, n = f R a b) :
    facing f (pairOf a b) n = (a, b) := by
  unfold facing
  rcases le_or_gt a b with c | c
  · rw [show pairOf a b = (a, b) from Prod.ext (min_eq_left c) (max_eq_right c), if_pos e]
  · obtain ⟨R, rfl⟩ := e
    rw [show pairOf a b = (b, a) from Prod.ext (min_eq_right c.le) (max_eq_left c.le), if_neg fun ⟨R', u⟩ => sw _ _ _ _ c.ne' u]; rfl
def back₆ : Hop.Keyed.Cell Dig (Named₆ G) (Rest₆ G) ⊕ WideAt G → WideAt G
  | .inl (.base k (.inl u)) => .inl (.inl (.inl (.base (.keyed k u))))
  | .inl (.base k (.inr x)) => .inl (.inl (.inr (.base (.pad k x.1 x.2))))
  | .inl (.name k) => .inr (.key k.1 k.2)
  | .inl (.own k (.inl (.run rid n))) => .inl (.inl (.inr (.run k.1 rid k.2 n)))
  | .inl (.own k (.inl (.echo n v e))) => let x := facing (marks k.1) k.2 n; .inl (.inl (.inr (.echo k.1 x.1 x.2 n v e)))
  | .inl (.own k (.inl (.mark l n v))) => let x := facing (nums k.1) k.2 n; .inl (.inl (.inr (.mark k.1 l x.1 x.2 n v)))
  | .inl (.own k (.inr y)) => let x := facing (marks k.1) k.2 y.2; .inl (.inl (.inr (.pad k.1 y.1 x.1 x.2 y.2)))
  | .inr z => z
theorem back_place₆ (z : WideAt G) : back₆ (place₆ z) = z := by
  rcases z with ((c | c) | z) | c
  · cases c with | base x => cases x <;> rfl | _ => rfl
  · cases c with
    | base x => cases x <;> rfl
    | echo | pad => simp only [place₆]; split_ifs with e; exacts [by simp only [back₆, facing_eq (fun _ _ _ _ => marks_swap) e], rfl]
    | mark => simp only [place₆]; split_ifs with e; exacts [by simp only [back₆, facing_eq (fun _ _ _ _ => nums_swap) e], rfl]
    | _ => rfl
  · rfl
  · cases c <;> rfl
def route₆ : (z : WideAt G) → Prog _ (Up Dig (Named₆ G) (Rest₆.Ans G) (Wide G)) (Wide G z)
  | .inl (.inl (.inl (.base (.keyed k u)))) => .ask (.inl (.ask k (.inl u))) .ret
  | .inl (.inl (.inr (.base (.pad k rid n)))) => .ask (.inl (.ask k (.inr (rid, n)))) .ret
  | .inl (.inl (.inr (.run h rid p n))) => .ask (.inl (.eval (h, p) (.inl (.run rid n)))) .ret
  | .inl (.inl (.inr (.pad h rid a b n))) => if ∃ R, n = marks h R a b then .ask (.inl (.eval (h, pairOf a b) (.inr (rid, n)))) .ret
    else .ask (.inr (.inl (.inl (.inr (.pad h rid a b n))))) .ret
  | .inl (.inl (.inr (.echo h a b n v e))) => if ∃ R, n = marks h R a b then .ask (.inl (.eval (h, pairOf a b) (.inl (.echo n v e)))) .ret
    else .ask (.inr (.inl (.inl (.inr (.echo h a b n v e))))) .ret
  | .inl (.inl (.inr (.mark h l a b n v))) => if ∃ R, n = nums h R a b then .ask (.inl (.eval (h, pairOf a b) (.inl (.mark l n v)))) .ret
    else .ask (.inr (.inl (.inl (.inr (.mark h l a b n v))))) .ret
  | z => .ask (.inr z) .ret
theorem same₆ (z : WideAt G) : Many.Low Dig (Named₆ G) (Rest₆.Ans G) (Wide G) (place₆ z) = Wide G z := by
    rcases z with ((c | c) | z) | c
    · cases c with | base x => cases x <;> rfl | _ => rfl
    · cases c with
      | base x => cases x <;> rfl
      | echo | pad | mark => simp only [place₆]; split_ifs <;> rfl
      | _ => rfl
    · rfl
    · cases c <;> rfl
/-- What a use of a key with the name h reads. -/
def Locked.rest (h : Option (Handle G)) (R : Finset (Party G)) : Locked G → Rest₆ G
  | .inl u => .inl (keying h R u) | .inr x => .inr (x.1, marks h R x.2.1 x.2.2)
theorem place_extra (h R) (u : Locked G) : place₆ (.inl (.inl (.inr (extraOf h R u)))) = .inl (.own (h, u.pair) (u.rest h R)) := by
  rcases u with (_ | _ | _) | _
  exacts [rfl, if_pos ⟨R, rfl⟩, if_pos ⟨R, rfl⟩, if_pos ⟨R, rfl⟩]
theorem at_place₆ {z w} (h : place₆ (G := G) z = w) (e : Many.Low Dig (Named₆ G) (Rest₆.Ans G) (Wide G) w = Wide G z) :
    cast (same₆ z) <$> (call (place₆ z) : Prog _ (Many.Low Dig (Named₆ G) (Rest₆.Ans G) (Wide G)) _) = cast e <$> call w := by subst h; rfl

theorem card_dig : ((Fintype.card Dig : ℕ) : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
theorem card_short : ((Fintype.card Short : ℕ) : ℝ) = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
end MoulinMajority.Sealed.OnBytes.ChosenMoves
