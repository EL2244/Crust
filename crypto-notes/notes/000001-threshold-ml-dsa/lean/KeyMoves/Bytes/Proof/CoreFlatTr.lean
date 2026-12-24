import KeyMoves.Bytes.Proof.CoreFlatAhead

/-! # What the parts of the translator spend -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β : Type} {n m : ℕ}

section
variable {Q : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop}
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_seq {P' : β → Prop} (h : Leaves P p) (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_length {X : Type} (l : List X) (g : X → Prog Q R α) : Leaves (·.length = l.length) (l.mapM g) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact leaves_seq (leaves_any _) fun _ _ => leaves_seq ih fun _ e => congrArg (· + 1) e
theorem Flat.bind_of {ok : Q → Prop} {c : Q → ℕ} (h : Flat ok c p n) (l : Leaves P p) (hf : ∀ a, P a → Flat ok c (f a) m) : Flat ok c (p >>= f) (n + m) := by
  induction p generalizing n with
  | ret a => exact (hf a l).mono (Nat.le_add_left ..)
  | draw => exact h
  | ask x k ih => exact ⟨h.1, h.2.1.trans (Nat.le_add_right ..), fun r => (ih r (h.2.2 r) (l r)).mono (by have := h.2.1; omega)⟩
end
/-- A marked act costs 1, and each string that is looked up costs `κ`. -/
def price (o : Act (On T) → Bool) (κ : ℕ) : Beg T → ℕ
  | .act x => (o x).toNat | .read _ => 0 | .note l l' g => κ * (l.length + l'.length + g.length)
/-- The acts that the translator adds are not marked. -/
structure Mark (o : Act (On T) → Bool) : Prop where
  look : ∀ k w, o (.look k w) = false
  unwrap : ∀ w, o (.unwrap w) = false
  openSeal : ∀ k, o (.openSeal k) = false
  roots : ∀ p i x, o (.roots p i x) = false
  file : ∀ p i x, o (.file p i x) = false
/-- The program draws nothing, makes no marked act and looks up at most `n` strings. -/
structure Costs (o : Act (On T) → Bool) (κ : ℕ) (p : Tr F α) (n : ℕ) : Prop where out : Flat (fun _ => True) (price o κ) p (κ * n)
variable {o : Act (On T) → Bool} {κ : ℕ}
namespace Costs
variable {p : Tr F α} {f : α → Tr F β}
theorem mono (h : Costs o κ p n) (le : n ≤ m) : Costs o κ p m := ⟨h.out.mono (Nat.mul_le_mul_left _ le)⟩
theorem bind (h : Costs o κ p n) (hf : ∀ a, Costs o κ (f a) m) : Costs o κ (p >>= f) (n + m) := ⟨mul_add κ n m ▸ h.out.bind fun a => (hf a).out⟩
theorem bind_of {P : α → Prop} (h : Costs o κ p n) (l : Leaves P p) (hf : ∀ a, P a → Costs o κ (f a) m) : Costs o κ (p >>= f) (n + m) :=
  ⟨mul_add κ n m ▸ h.out.bind_of l fun a e => (hf a e).out⟩
theorem free (h : Costs o κ p 0) (hf : ∀ a, Costs o κ (f a) m) : Costs o κ (p >>= f) m := (h.bind hf).mono (by omega)
theorem last (h : Costs o κ p n) (hf : ∀ a, Costs o κ (f a) 0) : Costs o κ (p >>= f) n := h.bind hf
theorem zero (h : Costs o κ p 0) : Costs o κ p n := h.mono (Nat.zero_le _)
theorem pure (a : α) : Costs o κ (pure a : Tr F α) n := ⟨trivial⟩
theorem map {g : α → β} (h : Costs o κ p n) : Costs o κ (g <$> p) n := h.last fun _ => pure _
theorem ite (c : Prop) [Decidable c] {q : Tr F α} (h : Costs o κ p n) (h' : Costs o κ q n) : Costs o κ (if c then p else q) n := by split <;> assumption
theorem elim {X : Type} (x : Option X) {g : X → Tr F α} (h : Costs o κ p n) (h' : ∀ y, Costs o κ (g y) n) : Costs o κ (x.elim p g) n := by
  cases x
  exacts [h, h' _]
theorem mapM {X : Type} {g : X → Tr F α} {w : X → ℕ} (l : List X) (h : ∀ x, Costs o κ (g x) (w x)) : Costs o κ (l.mapM g) (l.map w).sum := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.last fun _ => pure _
theorem mapZero {X : Type} {g : X → Tr F α} (l : List X) (h : ∀ x, Costs o κ (g x) 0) : Costs o κ (l.mapM g) 0 := (mapM (w := fun _ => 0) l h).mono (by simp)
theorem act {x : Act (On T)} (h : o x = false) : Costs o κ (Tr.act (F := F) x) 0 := ⟨trivial, by simp [price, h], fun _ => trivial⟩
theorem read (σ : Term T) : Costs o κ (Tr.read (F := F) σ) 0 := ⟨trivial, le_rfl, fun _ => trivial⟩
theorem note (l l' g) : Costs o κ (Tr.note (F := F) l l' g) (l.length + l'.length + g.length) := ⟨trivial, le_rfl, fun _ => trivial⟩
end Costs
theorem sum_zip_le {X Y : Type} (l : List X) (l' : List Y) (w : X → ℕ) : ((l.zip l').map fun z => w z.1).sum ≤ (l.map w).sum := by
  induction l generalizing l' with
  | nil => simp
  | cons a l ih => cases l' <;> simp [ih]

variable (G : Scene F)
theorem costs_get (σ) : Costs o κ (Tr.get G σ) 0 := .map (.read _)
theorem costs_bitsOf (k) : Costs o κ (Tr.bitsOf G k) 0 := by cases k <;> first | exact .pure _ | exact costs_get ..
theorem costs_digest (d) : Costs o κ (Tr.digest G d) 0 := .elim _ (.pure _) fun _ => costs_get ..
theorem costs_label (s d) : Costs o κ (Tr.label G s d) 4 :=
  (Costs.note ..).bind (m := 1) fun b => (Costs.note ..).mono (by cases G.aim (b.name G d) <;> simp)
theorem costs_macKey (k) : Costs o κ (Tr.macKey G k) 0 := .ite _ (.pure _) (.map (.note [] [] []))
theorem costs_passes (v ev y) : Costs o κ (Tr.passes G v ev y) 1 := by
  cases y
  · refine .free (costs_get ..) fun _ => ?_
    dsimp only; split
    exacts [.free (.read _) fun _ => .last (.note [_] [] []) fun _ => .pure _, .last (.note [_] [] []) fun _ => .pure _]
  · exact .elim _ (.pure _) fun _ => .free (costs_get ..) fun _ => .pure _
theorem costs_check (v ev K j w) : Costs o κ (Tr.passes G v ev (.sig K j w)) 0 := .elim _ (.pure _) fun _ => .free (costs_get ..) fun _ => .pure _
theorem costs_needs (v x) : Costs o κ (Tr.needs G v x) 0 := by
  cases x
  case file =>
    simp only [Tr.needs]; split
    exacts [.free (.read _) fun _ => .free (costs_macKey ..) fun _ => .pure _, .pure _]
  all_goals exact .pure _
theorem costs_uncover (k w) : Costs o κ (Tr.uncover G k w) w.keys.length :=
  ((Costs.mapZero _ fun _ => .map (costs_get ..)).bind_of (m := w.keys.length) (leaves_length ..) fun l e =>
    .last ((Costs.note l [] []).mono (by simpa using e.le)) fun _ => .pure _).mono (by omega)
theorem costs_signs (l s) : Costs o κ (Tr.signs G l s) 0 := by
  induction l generalizing s with
  | nil => exact .pure _
  | cons y l ih => exact .free (costs_digest ..) fun _ => .free (.read _) fun _ => .free (ih _) fun _ => .pure _
theorem costs_macs (l) : Costs o κ (Tr.macs G l) 0 := .mapZero _ fun _ => costs_get ..
variable (ho : Mark o)
include ho
theorem costs_bytes (w) : Costs o κ (Tr.bytes G w) 0 := .mapZero _ fun _ => .free (.note [] [] []) fun _ => .ite _
  (.free (.act (ho.unwrap _)) fun _ => .free (costs_bitsOf ..) fun _ => .free (costs_get ..) fun _ => .pure _) (costs_get ..)
theorem costs_value (b z) : Costs o κ (Tr.value G b z) 0 := by
  unfold Tr.value; split
  exacts [.map (.read _), .map (.act (ho.look ..))]

end KeyMoves.Bytes
