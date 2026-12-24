import Sylvanite.Proof.Math.Nizk.RomZkSlot
import Sylvanite.Proof.Math.Nizk.Prob
/-! The tape of the simulator holds independent uniform answers. -/
open ENNReal
namespace Sylvanite.Nizk
open Privacy
variable {St Wit Coins Msg Part Leaf X D : Type}

/-- Overwrites entry `i` of a finite table, if there is one. -/
def set' {α : Type} {n : ℕ} (f : Fin n → α) (i : ℕ) (a : α) : Fin n → α :=
  fun j => if j.val = i then a else f j

section
variable {α : Type} [Inhabited α] {n : ℕ}

theorem at'_set'_same (f : Fin n → α) {i : ℕ} (h : i < n) (a : α) : at' (set' f i a) i = a := by
  simp [at', set', h]

theorem at'_set'_ne (f : Fin n → α) {i j : ℕ} (h : j ≠ i) (a : α) :
    at' (set' f i a) j = at' f j := by
  simp [at', set', h]

omit [Inhabited α] in
theorem set'_set' (f : Fin n → α) (i : ℕ) (a b : α) : set' (set' f i a) i b = set' f i b := by
  funext j; simp only [set']; split_ifs <;> rfl

theorem set'_at' (f : Fin n → α) (i : ℕ) : set' f i (at' f i) = f := by
  funext j; simp only [set']; split_ifs with h
  · subst h; simp [at']
  · rfl
end

/-- Overwriting one component of a uniform value with a uniform value changes nothing. -/
theorem resample_lens {T α : Type} [Fintype T] [Nonempty T] [Fintype α] [Nonempty α]
    (get : T → α) (set : T → α → T) (h1 : ∀ t a, get (set t a) = a)
    (h2 : ∀ t a b, set (set t a) b = set t b) (h3 : ∀ t, set t (get t) = t) :
    ((U α).bind fun a => (U T).map fun t => set t a) = U T := by
  let e : α × T ≃ α × T :=
    { toFun := fun x => (get x.2, set x.2 x.1), invFun := fun x => (get x.2, set x.2 x.1)
      left_inv := fun x => by simp [h1, h2, h3], right_inv := fun x => by simp [h1, h2, h3] }
  have := uniform_map_snd (α := α) (β := T)
  rw [← uniform_map_equiv e, PMF.map_comp, uniform_prod, PMF.map_bind] at this
  simp only [PMF.map_comp, Function.comp_def] at this
  exact this

namespace Iop
variable (P : Iop St Wit Coins Msg Part Leaf X)

/-- Overwrites the answer in the slot of a query. -/
def upd (t : P.Tape D) : ∀ q : Q St Msg Leaf D, Ans St Msg Leaf D X q → P.Tape D
  | .inl (.init _), _ => t
  | .inl (.leaf i _), r => (set' t.1 i r, t.2)
  | .inl (.node i _ _), r => (set' t.1 i r, t.2)
  | .inl (.root _ _), r => (t.1, set' t.2.1 0 r, t.2.2)
  | .inl (.absorb i _ _), r => (t.1, set' t.2.1 (i + 1) r, t.2.2)
  | .inr (.chal i _), r => (t.1, t.2.1, set' t.2.2.1 i r, t.2.2.2)
  | .inr (.query _ s), r => (t.1, t.2.1, t.2.2.1, set' t.2.2.2 s r)

variable [Inhabited D] [Inhabited X]

theorem ans_upd_same (t : P.Tape D) (q : Q St Msg Leaf D) (r) (h : slotOf q ∈ P.slots) :
    P.ans (P.upd t q r) q = r := by
  rcases q with (_ | _ | _ | _ | _) | (_ | _)
  · exact h.elim
  all_goals first | exact at'_set'_same _ h _ | exact at'_set'_same t.2.1 h _

theorem ans_upd_other (t : P.Tape D) (q : Q St Msg Leaf D) (r) (q' : Q St Msg Leaf D)
    (h : slotOf q' ≠ slotOf q) : P.ans (P.upd t q r) q' = P.ans t q' := by
  rcases q with (_ | _ | _ | _ | _) | (_ | _) <;> rcases q' with (_ | _ | _ | _ | _) | (_ | _) <;>
    first
    | rfl
    | exact absurd rfl h
    | exact at'_set'_ne _ (fun e => h (by simp only [slotOf]; rw [e])) _

omit [Inhabited D] [Inhabited X] in
theorem upd_upd (t : P.Tape D) (q : Q St Msg Leaf D) (a b) :
    P.upd (P.upd t q a) q b = P.upd t q b := by
  rcases q with (_ | _ | _ | _ | _) | (_ | _) <;> simp only [upd, set'_set']

theorem upd_ans (t : P.Tape D) (q : Q St Msg Leaf D) : P.upd t q (P.ans t q) = t := by
  rcases q with (_ | _ | _ | _ | _) | (_ | _) <;> simp only [upd, ans, set'_at']

variable [Fintype D] [Fintype X]

noncomputable def tapeLaw :
    TapeLaw (Ans St Msg Leaf D X) slotOf P.slots (P.Tape D) where
  ans := P.ans
  upd := P.upd
  ans_same := P.ans_upd_same
  ans_other := P.ans_upd_other
  resample q h := resample_lens (fun t => P.ans t q) (fun t r => P.upd t q r)
    (fun t a => P.ans_upd_same t q a h) (fun t a b => P.upd_upd t q a b) fun t => P.upd_ans t q

theorem resample_setX (h : 2 ≤ P.n) :
    ((U X).bind fun x => (U (P.Tape D)).map fun t => P.setX t x) = U (P.Tape D) :=
  resample_lens (fun t : P.Tape D => at' t.2.2.1 1) P.setX
    (fun t a => at'_set'_same t.2.2.1 h a)
    (fun t a b => congrArg (fun f => (t.1, t.2.1, f, t.2.2.2)) (set'_set' t.2.2.1 1 a b))
    (fun t => congrArg (fun f => (t.1, t.2.1, f, t.2.2.2)) (set'_at' t.2.2.1 1))

theorem Pr_tape_xs (E : (Fin P.n → X) → Prop) :
    Pr (U (P.Tape D)) (fun t => E t.2.2.1) = Pr (U (Fin P.n → X)) E := by
  rw [Pr_U_snd (fun t : _ × (Fin P.n → X) × _ => E t.2.1),
    Pr_U_snd (fun t : (Fin P.n → X) × _ => E t.1), Pr_U_fst E]

theorem Pr_tape_tree {i : ℕ} (h : i < 2 * 2 ^ P.logN) (a : D) :
    Pr (U (P.Tape D)) (fun t => at' t.1 i = a) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ := by
  simp only [at', dif_pos h]
  rw [Pr_U_fst (fun f : Fin (2 * 2 ^ P.logN) → D => f ⟨i, h⟩ = a), Pr_U_coord _ (· = a), Pr_U_eq]

theorem Pr_tape_chain {i : ℕ} (h : i < P.n + 1) (a : D) :
    Pr (U (P.Tape D)) (fun t => at' t.2.1 i = a) ≤ (Fintype.card D : ℝ≥0∞)⁻¹ := by
  simp only [at', dif_pos h]
  rw [Pr_U_snd (fun t : (Fin (P.n + 1) → D) × _ => t.1 ⟨i, h⟩ = a),
    Pr_U_fst (fun f : Fin (P.n + 1) → D => f ⟨i, h⟩ = a), Pr_U_coord _ (· = a), Pr_U_eq]

end Iop
end Sylvanite.Nizk
