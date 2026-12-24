import Refine.Freshet.Proof.Carry.Hidden.Watch
import Refine.Freshet.Proof.Carry.Hidden.Odds
/-! # The chance that a string meets a hidden value -/
noncomputable section
namespace Refine.Freshet.Whole.Hid
open Aeneas Aeneas.Std Common Rust freshet Spec Prepare Classical Function
open Refine.RangeKeys.Spec (Vals cut zeros pack numbers)
open _root_.Freshet
open _root_.Freshet.Dealing (Point DealOut)
open scoped ENNReal
variable [Lock] {Y : Setting}
open Frame Oracle

/-- The string begins with the names of a link. -/
def Named (t : Kept Y) (x : Bytes) : Prop := ∃ κ i m, ∃ e ∈ ends t κ i m, pair e.1 (i + 1) (m + 1) <+: x
variable {a : Rho × Mat} {g : Group} {κ : Fin Y.U} {l : Party Y} {R : Fresh Y} {t t' : Kept Y} {S : Store Y} {sh sh' : Salts Y} {x : Bytes}
theorem hidden_fill (h : Hidden (fill S sh t).notes sh x) : ∃ κ i, (t.notes κ i).seed.isSome ∧ x = .ofFn (S κ i).1 ∨
    ∃ m, ∃ e ∈ ends t κ i m, ∃ b, x = pair e.1 (i + 1) (m + 1) ++ .ofFn ((S κ i).2 m b) := by
  obtain ⟨κ, i, ⟨d, hd, rfl⟩ | ⟨m, -, e, he, b, hb, rfl⟩⟩ := h
  · obtain ⟨_, hd', rfl⟩ := Option.mem_map.1 hd
    exact ⟨κ, i, .inl ⟨by rw [Option.mem_def.1 hd']; rfl, rfl⟩⟩
  · obtain ⟨e, he', rfl⟩ := Option.mem_map.1 he
    exact ⟨κ, i, .inr ⟨m, (e.sid, e.secret), by rw [ends, Option.mem_def.1 he']; rfl, b, by simp only [resalt, if_neg hb]⟩⟩
theorem guess_mass (ok : Y.Ok) (sane : Sane a t sh) (x : Bytes) : mean (unif (Store Y)) (fun S => ind (Hidden (fill S sh t).notes sh x)) ≤
    Y.U * Y.s.n * ε' + if Named t x then Y.lots * ε else 0 := by
  refine (mean_ind_mono _ (E' := fun S => (∃ e ∈ (Finset.univ : Finset (Fin Y.U × Party Y)), x = .ofFn (S e.1 e.2).1) ∨
    ∃ κ i m, ∃ e ∈ ends t κ i m, ∃ b, x = pair e.1 (i + 1) (m + 1) ++ .ofFn ((S κ i).2 m b)) fun S _ h => ?_).trans
      ((mean_ind_or_le ..).trans (add_le_add ?_ ?_))
  · obtain ⟨κ, i, h⟩ := hidden_fill h
    exact h.imp (fun c => ⟨(κ, i), Finset.mem_univ _, c.2⟩) fun c => ⟨κ, i, c⟩
  · refine (mean_ind_exists_le ..).trans ((Finset.sum_le_card_nsmul _ _ ε' fun e _ => ?_).trans_eq (by simp))
    rw [mean_secret fun h => ind (x = .ofFn h.1)]; exact seed_mass x
  split
  · rename_i c
    obtain ⟨κ, i, m, e, he, u, rfl⟩ := c
    refine le_trans (mean_ind_mono _ fun S _ ⟨κ', i', m', e', he', b, h⟩ => ?_) ((mean_secret (κ := κ) (l := i) fun h =>
      ind (∃ b, pair e.1 (i + 1) (m + 1) ++ u = pair e.1 (i + 1) (m + 1) ++ .ofFn (h.2 m b))).trans_le (salt_mass ..))
    obtain ⟨e1, rfl, rfl, e2⟩ := pair_inj ok ((sane.1 _ _ _ e he).1.trans (sane.1 _ _ _ e' he').1.symm) h
    obtain rfl := (sane.1 _ _ _ e he).2 κ' e' he' e1.symm
    exact ⟨b, by rw [e2]⟩
  · rename_i c
    exact mean_le _ fun S _ => (ind_neg fun ⟨κ, i, m, e, he, b, h⟩ => c ⟨κ, i, m, e, he, h ▸ List.prefix_append ..⟩).le

omit [Lock] in
theorem list_mass {α : Type} {p : PMF α} {E : Bytes → α → Prop} {P : Bytes → Prop} [DecidablePred P] {c d : ℝ≥0∞} (L : List Bytes)
    (h : ∀ x, mean p (fun v => ind (E x v)) ≤ c + if P x then d else 0) :
    mean p (fun v => ind (∃ x ∈ L, E x v)) ≤ L.length * c + L.countP (P ·) * d := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.mem_cons, exists_eq_or_imp]
    refine (mean_ind_or_le ..).trans ((add_le_add (h x) ih).trans_eq ?_)
    rw [List.countP_cons, List.length_cons]
    by_cases c : P x <;> simp only [c, decide_true, decide_false, if_true, if_false, Bool.false_eq_true] <;> push_cast <;> ring
/-- A string meets the seed or a salt of the new dealing. -/
def Meets (t t' : Kept Y) (κ : Fin Y.U) (l : Party Y) (x : Bytes) (h : Secret Y) : Prop := x = .ofFn h.1 ∨
  t'.notes κ l ≠ t.notes κ l ∧ ∃ m b, x = pair (t.notes κ l).sid (l + 1) (m.val + 1) ++ .ofFn (h.2 m b)
theorem named_mono {z} (u : Undealt g t sh κ l z) (d : Dealt κ l R t t') (h : Named t x) : Named t' x := by
  obtain ⟨κ', i, m, e, he, c⟩ := h
  refine ⟨κ', i, m, e, ?_, c⟩
  rwa [ends, d.1 κ' i fun q => by cases q; rw [u.2.2.1] at he; cases he]
theorem meets_mass (ok : Y.Ok) (sane : Sane a t sh) {z} (u : Undealt g t sh κ l z) (d : Dealt κ l R t t') (x : Bytes) :
    mean (unif (Secret Y)) (fun h => ind (Meets t t' κ l x h)) ≤ ε' + if Named t' x ∧ ¬ Named t x then Y.lots * ε else 0 := by
  refine (mean_ind_or_le ..).trans (add_le_add (seed_mass x) ?_)
  by_cases c : t'.notes κ l ≠ t.notes κ l ∧ ∃ m : Party Y, pair (t.notes κ l).sid (l + 1) (m.val + 1) <+: x
  swap; · exact (mean_le _ fun h _ => (ind_neg fun ⟨q, m, b, e⟩ => c ⟨q, m, e ▸ List.prefix_append ..⟩).le).trans zero_le
  obtain ⟨ne, m, v, rfl⟩ := c
  obtain ⟨e, he, es, -⟩ := d.2.resolve_left ne m
  have new : ¬ Named t (pair (t.notes κ l).sid (l + 1) (m.val + 1) ++ v) := fun ⟨κ', i, m', e', he', w, q⟩ => by
    obtain ⟨e1, rfl, -⟩ := pair_inj ok ((sane.1 _ _ _ e' he').1.trans u.2.1.symm) q
    exact u.2.2.2.2.2 κ' m' e' he' e1
  rw [if_pos ⟨⟨κ, l, m, (e.sid, e.secret), by rw [ends, he]; rfl, es ▸ List.prefix_append ..⟩, new⟩]
  refine le_trans (mean_ind_mono _ fun h _ ⟨_, m', b, q⟩ => ?_)
    (salt_mass (pair (t.notes κ l).sid (l + 1) (m.val + 1) ++ v) (pair (t.notes κ l).sid (l + 1) (m.val + 1)) m)
  obtain ⟨-, -, rfl, -⟩ := pair_inj ok rfl q
  exact ⟨b, q⟩

/-- A guess meets a hidden value, or two salts of a link are equal. -/
def Bad (S : Store Y) (t : Kept Y) (w : Watch Y) : Prop :=
  (∃ x ∈ w.tried, Hidden (fill S w.shown t).notes w.shown x) ∨ ¬ Spread (fill S w.shown t)
theorem Same.fill (h : Same t t') : Same (fill S sh t) (fill S sh t') := fun κ i => by
  rw [fill_notes, fill_notes, fillNote, fillNote, (h κ i).1, (h κ i).2]; exact ⟨rfl, rfl⟩
theorem Same.hidden (h : Same t t') (c : Hidden t'.notes sh x) : Hidden t.notes sh x := by
  simpa only [Hidden, (h _ _).1, (h _ _).2] using c
theorem Same.spread (h : Same t t') (c : Spread t) : Spread t' := by simpa only [Spread, (h _ _).1] using c
theorem Same.ends (h : Same t t') : ends t' = ends t := by funext κ i m; rw [Hid.ends, (h κ i).1, Hid.ends]
theorem hidden_mono {N : Fin Y.U → Party Y → Notes Y} (h : sh ≤ sh') (c : Hidden N sh' x) : Hidden N sh x :=
  let ⟨κ, i, c⟩ := c; ⟨κ, i, c.imp_right fun ⟨m, hm, e, he, b, hb, q⟩ => ⟨m, hm, e, he, b, fun s => hb (h _ _ _ _ s), q⟩⟩
theorem fill_patch (P : Salts Y) (V S S₀ : Store Y) : fill (patch P V S) sh t = fill S (sh ⊔ P) (fill (patch P V S₀) sh t) := by
  refine congrArg (fun N => ({ t with notes := N } : Kept Y)) (funext₂ fun κ i => ?_)
  refine congrArg₂ (fun A B => ({ t.notes κ i with links := A, seed := B } : Notes Y)) (funext fun m => ?_) ?_
  · beta_reduce
    rw [fill_notes, fillNote, Option.map_map]
    refine congrArg (Option.map · _) (funext fun e => congrArg (fun γ => ({ e with grain := γ } : Link Y)) (funext fun b => ?_))
    by_cases c : sh κ i m b <;> by_cases d : P κ i m b <;> simp [resalt, patch, c, d]
  · beta_reduce
    rw [fill_notes, fillNote, Option.map_map]; rfl
/-- After a dealing with different salts, a new fault is a string that meets the new values. -/
theorem bad_dealt {w : Watch Y} {z} {h : Secret Y} (u : Undealt g t w.shown κ l z) (d : Dealt κ l R t t') (good : ∀ m, Injective (h.2 m))
    (fine : ¬ Bad S t w) (bad : Bad (put κ l h S) t' w) : ∃ x ∈ w.tried, Meets t t' κ l x h := by
  have away κ' j (c : (κ', j) ≠ (κ, l)) : (fill (put κ l h S) w.shown t').notes κ' j = (fill S w.shown t).notes κ' j := by
    rw [fill_notes, fill_notes, put, update_away _ _ c, d.1 _ _ c]
  have own : (fill (put κ l h S) w.shown t').notes κ l = fillNote h (w.shown κ l) (t'.notes κ l) := by rw [fill_notes, put, update_at]
  have link m e (he : e ∈ (fillNote h (w.shown κ l) (t'.notes κ l)).links m) :
      t'.notes κ l ≠ t.notes κ l ∧ e.sid = (t.notes κ l).sid ∧ e.grain = h.2 m := by
    obtain ⟨e, he₀, rfl⟩ := Option.mem_map.1 he
    have ne : t'.notes κ l ≠ t.notes κ l := fun c => by
      have := u.2.2.1 m
      rw [ends, ← c, Option.mem_def.1 he₀] at this; cases this
    obtain ⟨e', he', es, -⟩ := d.2.resolve_left ne m
    cases he'.symm.trans he₀
    exact ⟨ne, es, funext fun b => if_neg (u.2.2.2.2.1 m b)⟩
  rcases bad with ⟨x, hx, κ', i, c⟩ | bad
  · by_cases e : (κ', i) = (κ, l)
    · cases e
      rw [own] at c
      refine ⟨x, hx, c.imp (fun ⟨_, hd, q⟩ => ?_) fun ⟨m, _, e, he, b, _, q⟩ => ?_⟩
      · obtain ⟨_, -, rfl⟩ := Option.mem_map.1 hd; exact q
      · obtain ⟨h1, h2, h3⟩ := link m e he
        exact ⟨h1, m, b, by rw [q, h2, h3]⟩
    · rw [away _ _ e] at c
      exact (fine (.inl ⟨x, hx, κ', i, c⟩)).elim
  · refine (bad fun κ' i m hm e he => ?_).elim
    by_cases c : (κ', i) = (κ, l)
    · cases c
      rw [own] at he
      exact (link m e he).2.2 ▸ good m
    · rw [away _ _ c] at he
      exact not_not.1 (fun q => fine (.inr q)) κ' i m hm e he

end Refine.Freshet.Whole.Hid
