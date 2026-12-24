import Moulin.Counted.Lay
import MoulinMajority.Counted.Proof.Forgery.AnsRun
import MoulinMajority.Counted.Proof.Programs.AnsPick
open Cost MoulinMajority.Counted.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 10300
namespace MoulinMajority.Counted.Forgery.Ans
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common Cost.Circuit
open Cost.Data (code)
open MoulinMajority.Counted.Programs.Ans (ex_yes ex_no run_above above dispatch)
variable {Q' Z : Type} {V : Z → Type} [Data Q'] {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {G : Setup} {π : Prices} {l : ℕ → ℕ}
  {e : Z → ℕ × Val} {f : (z : Z) → Val → V z} {t : Val} {a₀ a₁ a₂ a₃ a₄ : Code} {below : Bool} {b : ℕ} {T : Shape}

theorem runs_of {hash expand ora gen pub}
    (x₀ : ∀ y, Does R' E π l e f t (pair (num 9) (code y)) (hash y) a₀ 0)
    (x₁ : ∀ y, Does R' E π l e f t (pair (num 10) (code y)) (expand y) a₁ 1)
    (x₂ : ∀ y, Does (α := Dig) R' E π l e f t (pair (num 11) (code y)) (pub (.hash y, .hash)) a₂ 2)
    (x₃ : ∀ w y, Does R' E π l e f t (pair (num 12) (code (w, y)))
      (joined <$> (rowAt w y).elim (gen w y .low) (fun x => ora (.tie x.1 x.2.1 x.2.2)) <*> gen w y .high) a₃ 3)
    (x₄ : ∀ k w y, Does R' E π l e f t (pair (num 13) (code (k, w, y))) (joined <$> pub (.prf k w y, .low) <*> pub (.prf k w y, .high)) a₄ 4)
    (z : Call G) (hz : z.isOra) : Sim 0 (Port.low E R' (2 ^ 14) e f)
      (fun r (w : Val × ℕ) g => sized (2 ^ 29) r w.1 ∧ w.2 + (code z).size + g ≤ steps π l z.kind (code z).size)
      (answers hash expand ora gen pub z) (run E (dispatch a₀ a₁ a₂ a₃ a₄) (pair (code z) t)) := by
  have fin {α : Type} [Data α] {z : Val} {p : Prog (Q' ⊕ Z) (Two R' V) α} {c n k j}
      (h : _root_.Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (pair z t) p (sized (2 ^ 29)) c k) (h1 : k ≤ n + 60)
      (h2 : n + 60 + z.size ≤ steps π l j z.size) : Sim 0 (Port.low E R' (2 ^ 14) e f)
      (fun r (v : Val × ℕ) g => sized (2 ^ 29) r v.1 ∧ v.2 + z.size + g ≤ steps π l j z.size) p (run E c (pair z t)) :=
    h.out.mono fun _ _ _ q => ⟨q.1, by have := q.2; omega⟩
  cases z with
  | h y => obtain ⟨n, h, q⟩ := x₀ y; exact fin (z := pair (num 9) _) (ex_no run_above (ex_no run_above (ex_no run_above h))) (by omega) q
  | a y =>
    obtain ⟨n, h, q⟩ := x₁ y
    exact fin (z := pair (num 10) _) (ex_no run_above (ex_no run_above (ex_yes (w := num 1) run_above (by simp) h))) (by omega) q
  | hash y => obtain ⟨n, h, q⟩ := x₂ y; exact fin (z := pair (num 11) _) (ex_no run_above (ex_yes (w := num 1) run_above (by simp) h)) (by omega) q
  | g w y => obtain ⟨n, h, q⟩ := x₃ w y; exact fin (z := pair (num 12) _) (ex_yes (w := num 1) run_above (by simp) (ex_no run_above h)) (by omega) q
  | prf k w y =>
    obtain ⟨n, h, q⟩ := x₄ k w y
    exact fin (z := pair (num 13) _) (ex_yes (w := num 2) run_above (by simp) (ex_yes (w := num 1) run_above (by simp) h)) (by omega) q
  | _ => cases hz
theorem flows_above {L : Lent} {a g : ℕ} (i k : ℕ) {s : Shape} (hi : i.size = 4 := by decide) (hk : k.size = 4 := by decide) :
    Flows L a g (Ans.above k) (.node (.node (.known (num i)) s) T) (.known (num (i - k))) fun _ => 16 := by
  have o : Flows L a g (.op .sub) (.known (pair (num i) (num k))) (.known (num (i - k))) fun _ => 10 :=
    laid_le (k := (0, ·)) fun _ => show i.size + k.size + 1 + 1 + 0 ≤ 10 by omega
  exact (((flows_fst.comp flows_fst).pair (flows_num k)).comp o).le fun _ => le_rfl
theorem lays_of (g₀ : Lays l below b T a₀ 0) (g₁ : Lays l below b T a₁ 1) (g₂ : Lays l below b T a₂ 2) (g₃ : Lays l below b T a₃ 3)
    (g₄ : Lays l below b T a₄ 4) : ∀ j < 5, ∀ a ≥ b, ∀ g u v w, ∃ x ∈ lay (lends below) a g (dispatch a₀ a₁ a₂ a₃ a₄) (.node (site j u v w) T),
      ∀ d, x.pre + (x.back d).1 ≤ units l a g j (u + v + w) (perms j d) := by
  intro j hj a ha g u v w
  have done {c} (h : Lays l below b T c j) (hc : ∀ o n, Flows (lends below) a g c (.node (site j u v w) T) o n →
      Flows (lends below) a g (dispatch a₀ a₁ a₂ a₃ a₄) (.node (site j u v w) T) o fun d => n d + 60) :
      ∃ x ∈ lay (lends below) a g (dispatch a₀ a₁ a₂ a₃ a₄) (.node (site j u v w) T),
        ∀ d, x.pre + (x.back d).1 ≤ units l a g j (u + v + w) (perms j d) := by
    obtain ⟨x, h1, h2⟩ := h a ha g u v w
    obtain ⟨y, k1, -, k2⟩ := hc x.out (fun d => x.pre + (x.back d).1) ⟨x, h1, rfl, fun _ => le_rfl⟩
    exact ⟨y, k1, fun d => (k2 d).trans (h2 d)⟩
  have yes {b c c' t o n i} (h : Flows (lends below) a g b t (.known (num (i + 1))) fun _ => 16) (h' : Flows (lends below) a g c t o n) :
      Flows (lends below) a g (.ite b c c') t o fun d => n d + 16 + 1 := h.test (by rwa [if_neg (by simp)])
  have no {b c c' t o n} (h : Flows (lends below) a g b t (.known (num 0)) fun _ => 16) (h' : Flows (lends below) a g c' t o n) :
      Flows (lends below) a g (.ite b c c') t o fun d => n d + 16 + 1 := h.test (by rwa [if_pos rfl])
  obtain rfl | rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  · exact done g₀ fun o n h => (no (flows_above 9 11) (no (flows_above 9 10) (no (flows_above 9 9) h))).le fun _ => by omega
  · exact done g₁ fun o n h => (no (flows_above 10 11) (no (flows_above 10 10) (yes (i := 0) (flows_above 10 9) h))).le fun _ => by omega
  · exact done g₂ fun o n h => (no (flows_above 11 11) (yes (i := 0) (flows_above 11 10) h)).le fun _ => by omega
  · exact done g₃ fun o n h => (yes (i := 0) (flows_above 12 11) (no (flows_above 12 12) h)).le fun _ => by omega
  · exact done g₄ fun o n h => (yes (i := 1) (flows_above 13 11) (yes (i := 0) (flows_above 13 12) h)).le fun _ => by omega
theorem answers_of {hash expand ora gen pub} {φ : Shape}
    (x₀ : ∀ y, Does R' E π l e f t (pair (num 9) (code y)) (hash y) a₀ 0)
    (x₁ : ∀ y, Does R' E π l e f t (pair (num 10) (code y)) (expand y) a₁ 1)
    (x₂ : ∀ y, Does (α := Dig) R' E π l e f t (pair (num 11) (code y)) (pub (.hash y, .hash)) a₂ 2)
    (x₃ : ∀ w y, Does R' E π l e f t (pair (num 12) (code (w, y)))
      (joined <$> (rowAt w y).elim (gen w y .low) (fun x => ora (.tie x.1 x.2.1 x.2.2)) <*> gen w y .high) a₃ 3)
    (x₄ : ∀ k w y, Does R' E π l e f t (pair (num 13) (code (k, w, y))) (joined <$> pub (.prf k w y, .low) <*> pub (.prf k w y, .high)) a₄ 4)
    (g₀ : Lays l below b (φ.fill t) a₀ 0) (g₁ : Lays l below b (φ.fill t) a₁ 1) (g₂ : Lays l below b (φ.fill t) a₂ 2)
    (g₃ : Lays l below b (φ.fill t) a₃ 3) (g₄ : Lays l below b (φ.fill t) a₄ 4) :
    Answers (G := G) E π l b e f (answers hash expand ora gen pub) (dispatch a₀ a₁ a₂ a₃ a₄) below φ t :=
  ⟨runs_of x₀ x₁ x₂ x₃ x₄, lays_of g₀ g₁ g₂ g₃ g₄⟩

open MoulinMajority.Counted.Programs (hAt)
variable [Throws E] [Tolls E π.g]
theorem kem_fun (x : Fun × Part) : Keeps R' E π kemAt kemOf (kemFun x) (part x.2) (funSpot x).2 x.2.bits := by
  rcases x with ⟨_ | _ | _, p⟩ <;> exact keeps_part (e := kemAt) (f := kemOf) (.inl (.inr _)) p rfl (part_of p)
theorem kem_tie (a b c) : Keeps (α := Low) R' E π kemAt kemOf (kemOra (.tie a b c)) dig (pieceAt (.tie a b c)).2 10240 :=
  keeps_part (e := kemAt) (f := kemOf) (.inl (.inl (.inr (.tie a b c)))) .low rfl (part_of .low)
theorem kem_h (y) : Keeps (α := Out) R' E π kemAt kemOf (kemOra (.h y)) dig (pieceAt (.h y)).2 2048 :=
  keeps_of (e := kemAt) (f := kemOf) (.inl (.inl (.inr (.h y)))) rfl (dig_of 256)
theorem kem_a (y) : _root_.Cost.Ex E 0 (Port.low E R' (2 ^ 14) kemAt kemOf) (code y) (kemOra (.a y)) (sized (α := Mat) (2 ^ 29)) (.keep 2)
    (192000 + 2 * (code y).size + 300 * π.g) := keeps_matrix (e := kemAt) (f := kemOf) (.inl (.inl (.inr (.a y)))) rfl (by rw [Ans.size_fn y]; decide) matrix_ok
variable {V : Z → Type} {e : UpZ ⊕ Z → ℕ × Val} {f : (z : UpZ ⊕ Z) → Val → Two UpV V z} (he : ∀ z, e (.inl z) = upAt z)
  (hf : ∀ z, f (.inl z) = upOf z)
include he hf
theorem up_cell (x : (Fun ⊕ Place) × Part) : Keeps R' E π e f (upCell x) (part x.2) (evenSpot x).2 x.2.bits := by
  rcases x with ⟨(_ | _ | _) | _, p⟩ <;> exact keeps_of (e := e) (f := f) (.inl (.inl (.inl (.inl (.inr _))))) (he _) (hf _ ▸ part_of p)
theorem up_tie (a b c) : Keeps (α := Low) R' E π e f (upOra (.tie a b c)) dig (pieceAt (.tie a b c)).2 10240 :=
  keeps_of (e := e) (f := f) (.inl (.inr (.tie a b c))) (he _) (hf _ ▸ part_of .low)
theorem up_a (y) : _root_.Cost.Ex E 0 (Port.low E R' (2 ^ 14) e f) (code y) (upOra (.a y)) (sized (α := Mat) (2 ^ 29)) (.keep 2)
    (192000 + 2 * (code y).size + 300 * π.g) := keeps_matrix (e := e) (f := f) (.inl (.inr (.a y))) (he _) (by rw [Ans.size_fn y]; decide)
    (hf _ ▸ matrix_ok)
omit he hf
theorem key_h (y) : Keeps (α := Out) Nothing E π keyAt keyRead
    (call (R := Two Nothing (Two UpV fun _ : Bytes => Out)) (.inr (.inr y))) dig (hAt y).2 2048 :=
  keeps_of (e := keyAt) (f := keyRead) (.inr y) rfl (dig_of 256)
end MoulinMajority.Counted.Forgery.Ans
