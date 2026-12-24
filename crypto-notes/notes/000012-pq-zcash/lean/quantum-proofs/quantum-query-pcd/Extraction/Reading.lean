import Extraction.Extractor
/-! How one cell changes what is read. -/
open Finset Classical Matrix LowDegreeOracle
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
lemma P_coord {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V] (i : I) (E : (I → V) → Prop) {e : ℝ}
    (h : ∀ v, P (fun y => E (Function.update v i y)) ≤ e) : P E ≤ e := by
  have pos : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have pos' : (0:ℝ) < Fintype.card (I → V) := by exact_mod_cast Fintype.card_pos
  let s : (I → V) × V ≃ (I → V) × V := Function.Involutive.toPerm (fun x => (Function.update x.1 i x.2, x.1 i)) fun x => by simp
  have a := Equiv.sum_comp s fun x => if E x.1 then (1:ℝ) else 0
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at a
  have b : ∑ x : I → V, ∑ _y : V, (if E x then (1:ℝ) else 0) = Fintype.card V * ∑ x, if E x then (1:ℝ) else 0 := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [sum_const, card_univ, nsmul_eq_mul]
  replace a := a.trans b
  rw [P_eq_sum, div_le_iff₀ pos']
  refine le_of_mul_le_mul_left (a ▸ (sum_le_sum (g := fun _ => e * Fintype.card V) fun v _ => ?_).trans (le_of_eq ?_)) pos
  · have := h v
    rw [P_eq_sum, div_le_iff₀ pos] at this
    exact this
  · simp; ring
lemma thin_of {V T : Type} [Fintype V] {g : Option V → T} {η : ℝ} (E : V → Prop) (h : P E ≤ η) (c : ∀ v, ¬ E v → g (some v) = g none) :
    Thin g η := ⟨univ.filter E, h, fun v hv => c v (by simpa using hv)⟩
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
lemma cl_app {w} (h : S.App w) : S.cl (S.bits w) = none := dif_neg fun ⟨x, e, n⟩ => n (S.bits.injective e ▸ h)
lemma cl_bits {w} (h : ¬ S.App w) : S.cl (S.bits w) = some (S.Z.hd w) := by
  have e : ∃ x, S.bits x = S.bits w ∧ ¬ S.App x := ⟨w, rfl, h⟩
  rw [cl, dif_pos e, S.bits.injective e.choose_spec.1]
def val {i} (v : Val S.cl Y i) (w : W) : Y := if h : S.cl (S.bits w) = i then v ⟨_, h⟩ else 0
def Live (a : W) : Prop := S.cl (S.bits a) = some a
def dg (a : W) (v : Val S.cl Y (some a)) : Dig := S.Z.M.τ (S.Z.o a + S.val v a)
variable {S} {D : DB S.cl Y}
lemma raw_of {w i} (h : S.cl (S.bits w) = i) : S.raw D w = (D i).map (S.val · w) := by
  subst h; simp [raw, val]
lemma q_of {w} (n : ¬ S.App w) : S.q D w = (D (some (S.Z.hd w))).map fun v => S.Z.o w + S.val v w := by
  rw [q, if_neg n, raw_of (S.cl_bits n), Option.map_map]; rfl
lemma q_some {w y} (h : S.q D w = some y) : ¬ S.App w ∧ D (some (S.Z.hd w)) ≠ none := by
  have n : ¬ S.App w := fun a => by simp [q, a] at h
  exact ⟨n, fun e => by simp [q_of n, e] at h⟩
lemma q_congr {D' : DB S.cl Y} {w} (h : ¬ S.App w → D' (some (S.Z.hd w)) = D (some (S.Z.hd w))) : S.q D' w = S.q D w := by
  by_cases n : S.App w
  · simp [q, n]
  · rw [q_of n, q_of n, h n]
lemma seek_congr {D' : DB S.cl Y} {w t} (h : ∀ d x, S.Z.M.slot w t = some d → S.Z.hd x = x → S.Z.M.ty x = t →
    (S.Z.M.Inv (S.q D') t d x ↔ S.Z.M.Inv (S.q D) t d x)) : S.seek D' w t = S.seek D w t := by
  unfold seek
  cases e : S.Z.M.slot w t with
  | none => rfl
  | some d =>
    have : S.Z.M.Inv (S.q D') t d = S.Z.M.Inv (S.q D) t d := funext fun x => propext (by
      by_cases c : S.Z.M.ty x = t
      · exact h d x e (S.Z.head_ty w d x (c ▸ e)) c
      · exact ⟨fun a => absurd a.1 c, fun a => absurd a.1 c⟩)
    simp only [Option.bind_some, this]
lemma seek_some {w t w'} (h : S.seek D w t = some w') : S.Z.M.Child (S.q D) w t w' := by
  obtain ⟨d, e, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with c
  cases h; exact ⟨d, e, c.choose_spec⟩
lemma seek_child (nc : S.Z.M.NoColl (S.q D)) {w t w'} (h : S.Z.M.Child (S.q D) w t w') : S.seek D w t = some w' := by
  obtain ⟨d, e, i⟩ := h
  have c : ∃ x, S.Z.M.Inv (S.q D) t d x := ⟨w', i⟩
  rw [seek, e, Option.bind_some, dif_pos c, nc _ _ _ _ _ e c.choose_spec i]
lemma child_hd {q : Db W Y} {w t w'} (h : S.Z.M.Child q w t w') :
    S.Z.hd w' = w' ∧ S.Z.M.ty w' = t ∧ t < S.Z.M.ty w ∧ ∃ y, q w' = some y := by
  obtain ⟨d, e, i, y, c, -⟩ := h
  exact ⟨S.Z.head_ty w d w' (i ▸ e), i, S.Z.M.slot_lt _ _ _ e, y, c⟩
lemma walk_cons {w t p w'} (h : S.walk D w (t :: p) = some w') : ∃ x, S.seek D w t = some x ∧ S.walk D x p = some w' :=
  Option.bind_eq_some_iff.1 h
lemma walk_entry {p w w'} (h : S.walk D w p = some w') : (p = [] ∧ w' = w) ∨
    (S.Z.hd w' = w' ∧ S.Z.M.ty w' < S.Z.M.ty w ∧ ∃ y, S.q D w' = some y) := by
  induction p generalizing w with
  | nil => cases h; exact .inl ⟨rfl, rfl⟩
  | cons t p ih =>
    obtain ⟨x, a, b⟩ := walk_cons h
    obtain ⟨a1, a2, a3, a4⟩ := child_hd (seek_some a)
    rcases ih b with ⟨-, rfl⟩ | ⟨c1, c2, c3⟩
    · exact .inr ⟨a1, a2 ▸ a3, a4⟩
    · exact .inr ⟨c1, c2.trans (a2 ▸ a3), c3⟩
lemma walk_snoc {p w w' t} (h : S.walk D w p = some w') : S.walk D w (p ++ [t]) = S.seek D w' t := by
  induction p generalizing w with
  | nil => cases h; simp [walk]
  | cons a p ih => obtain ⟨x, c, b⟩ := walk_cons h; simp [walk, c, ih b]
lemma under_congr {D' : DB S.cl Y} {w} (h : ∀ p w' t, S.walk D w p = some w' → S.seek D' w' t = S.seek D w' t)
    (e : ∀ p ≠ [], ∀ w', S.walk D w p = some w' → D' (some w') = D (some w')) : S.under D' w = S.under D w := by
  have k : ∀ p w, (∀ p w' t, S.walk D w p = some w' → S.seek D' w' t = S.seek D w' t) → S.walk D' w p = S.walk D w p := by
    intro p
    induction p with
    | nil => exact fun _ _ => rfl
    | cons t p ih =>
      intro w h
      simp only [walk, h [] w t rfl]
      cases c : S.seek D w t with
      | none => rfl
      | some x => exact ih x fun p w' t' b => h (t :: p) w' t' (by simp [walk, c, b])
  funext i
  simp only [under, k _ w h]
  split_ifs with c
  · obtain ⟨p, n, w', a, rfl⟩ := c; exact e p n w' a
  · rfl
lemma under_self (w o) : S.under (Function.update D (some w) o) w = S.under D w := by
  refine under_congr (fun p w' t a => seek_congr fun d x s hx tx => ?_) fun p n w' a => ?_
  · have : x ≠ w := by
      rintro rfl
      have l := S.Z.M.slot_lt _ _ _ s
      rcases walk_entry a with ⟨-, rfl⟩ | ⟨-, c, -⟩
      · exact l.ne tx.symm
      · exact (l.trans c).ne tx.symm
    unfold Fmt1.Inv
    rw [q_congr fun _ => Function.update_of_ne (by simpa [hx] using this) _ _]
  · rcases walk_entry a with ⟨c, -⟩ | ⟨-, c, -⟩
    · exact absurd c n
    · exact Function.update_of_ne (by rintro ⟨⟩; exact c.ne rfl) _ _
variable {a : W} {v : Val S.cl Y (some a)}
lemma q_put {w} (h : S.Z.hd w ≠ a) (o) : S.q (Function.update D (some a) o) w = S.q D w :=
  q_congr fun _ => Function.update_of_ne (by simpa using h) _ _
lemma q_here {w} (n : ¬ S.App w) (h : S.Z.hd w = a) : S.q (Function.update D (some a) (some v)) w = some (S.Z.o w + S.val v w) := by
  subst h; simp [q_of n]
lemma q_ne (e : D (some a) = none) {w y} (h : S.q D w = some y) : S.Z.hd w ≠ a := fun c => (q_some h).2 (c ▸ e)
lemma q_sub (e : D (some a) = none) (o) : Db.Sub (S.q D) (S.q (Function.update D (some a) o)) :=
  fun _ _ h => (q_put (q_ne e h) o).trans h
lemma under_put (e : D (some a) = none) {w}
    (h : S.Live a → ∀ p w', S.walk D w p = some w' → S.Z.M.slot w' (S.Z.M.ty a) ≠ some (S.dg a v)) :
    S.under (Function.update D (some a) (some v)) w = S.under D w := by
  refine under_congr (fun p w' t b => seek_congr fun d x s hx tx => ?_) fun p n w' b => ?_
  · by_cases c : x = a
    · subst c
      refine ⟨fun ⟨_, y, i, j⟩ => ?_, fun ⟨_, y, i, _⟩ => absurd hx (q_ne e i)⟩
      have n := (q_some i).1
      rw [q_here n hx] at i; cases i
      exact absurd (tx ▸ s.trans (congrArg _ j.symm)) (h ((S.cl_bits n).trans (congrArg _ hx)) p w' b)
    · unfold Fmt1.Inv; rw [q_put (by rwa [hx])]
  · rcases walk_entry b with ⟨c, -⟩ | ⟨c, -, y, i⟩
    · exact absurd c n
    · exact Function.update_of_ne (by simpa [c] using q_ne e i) _ _
lemma walk_path {p w w' t} (h : S.walk D w p = some w') (s : S.Z.M.slot w' t ≠ none) : TyPath S.Z.M (S.Z.M.ty w) (p ++ [t]) := by
  induction p generalizing w with
  | nil => cases h; exact ⟨⟨_, rfl, s⟩, trivial⟩
  | cons b p ih =>
    obtain ⟨x, c, d⟩ := walk_cons h
    obtain ⟨σ, e, i, -⟩ := seek_some c
    exact ⟨⟨w, rfl, by simp [e]⟩, i ▸ ih d⟩
/-- at most one digest of a type is sought under w -/
lemma one_sought (D : DB S.cl Y) (w t) (d0 : Dig) : ∃ d, ∀ p w' d', S.walk D w p = some w' → S.Z.M.slot w' t = some d' → d' = d := by
  by_cases c : ∃ p w' d, S.walk D w p = some w' ∧ S.Z.M.slot w' t = some d
  · obtain ⟨p, x, d, b, s⟩ := c
    refine ⟨d, fun p' x' d' b' s' => ?_⟩
    obtain rfl := S.once _ _ _ _ (walk_path (t := t) b (by simp [s])) (walk_path b' (by simp [s']))
    rw [b] at b'; cases b'; rw [s] at s'; cases s'; rfl
  · exact ⟨d0, fun p w' d' b s => absurd ⟨p, w', d', b, s⟩ c⟩
end Sys
end QueryPcd
