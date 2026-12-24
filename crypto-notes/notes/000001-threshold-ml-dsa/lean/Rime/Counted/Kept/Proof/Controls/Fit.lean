import Rime.Counted.Kept.Claim
import Rime.Counted.Kept.Proof.Library.SoundFit
import Rime.Counted.Proof.Library.Circuit.ControlOthers
import Rime.Counted.Witness.Proof.Lay
open Cost Cost.Circuit Cost.Kept Rime.Counted.Witness
noncomputable section
set_option exponentiation.threshold 1100
namespace Rime.Counted.Kept.Control
open Classical Common Cost.Val Cost.Circuit Cost.Circuit.Shape Rime.Counted.Kept.Library.Sound Rime.Counted
open Common (Bytes Out)
open Cost.Kept (Table value tip)
open Cost.Data (code)
variable {x : Caps} {i j a g u b ρ : ℕ} {C : Chain} {E : Library} {w w' : Table} {t o : Shape} {v : Val} {l : Option ℕ}

def Serves (i j : ℕ) (t : Shape) : Prop := if i = 4 then j = 1 else t.right.left.value = some (num j)
theorem laned_cases (h : (laned x i j C).out l t = some o) : l = some 16 ∧ C.below ∧ Serves i j t ∧ (lends x i).out none t = some o ∨
    l = some 17 ∧ (C.own ∧ t = Shape.bits t.width) ∧ (lends x i).out (some (2 + j)) t = some o ∨ l ≠ some 16 ∧ l ≠ some 17 ∧ (lends x i).out l t = some o := by
  obtain ⟨c, h⟩ := Option.ite_none_left_eq_some.1 h
  by_cases p : l = some 16
  · subst p; exact .inl ⟨rfl, by_contra fun n => c (.inl ⟨rfl, fun q => n q.1⟩), by_contra fun n => c (.inl ⟨rfl, fun q => n q.2⟩), h⟩
  by_cases q : l = some 17
  · subst q; exact .inr (.inl ⟨rfl, by_contra fun n => c (.inr ⟨rfl, n⟩), h⟩)
  refine .inr (.inr ⟨p, q, ?_⟩)
  dsimp only at h
  split at h
  exacts [(p rfl).elim, (q rfl).elim, h]
theorem through_other (p : l ≠ some 16) (q : l ≠ some 17) : through j u b w (point l v) = w (point l v) := by
  rcases l with _ | l
  · rfl
  simp only [through, point]
  split
  · next h => exact (p (congrArg some (Prod.mk.inj (Sum.inr.inj h)).1)).elim
  · next h => exact (q (congrArg some (Prod.mk.inj (Sum.inr.inj h)).1)).elim
  · rfl
theorem laned_full : (laned x i j C).Full := fun _ _ _ h => by
  obtain ⟨-, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ := laned_cases h <;> exact rime_full x i _ _ _ h
theorem own_shape {k : ℕ} (t' : Shape) (h : (lends x i).out (some k) t = some o) : (lends x i).out (some k) t' = some o := by
  match k, h with
  | 2, h | 3, h => exact h
  | 0, h | 1, h | _ + 4, h => cases h
theorem below_shape {t' : Shape} (h : (lends x i).out none t = some o) (p : t'.left.value = t.left.value)
    (q : t'.right.left.value = t.right.left.value) : (lends x i).out none t' = some o := by
  simp only [lends] at h ⊢
  rwa [p, q]
theorem retag {f : ℕ → ℕ} (h : (lends x i).out none t = some o) (s : t.Holds v) :
    ∃ t', (lends x i).out none t' = some o ∧ t'.Holds (tip f v) := by
  by_cases e : i = 4
  · subst e; exact ⟨known _, h, rfl⟩
  obtain ⟨p, hp, q, hq⟩ : ∃ p, t.left.value = some p ∧ ∃ q, t.right.left.value = some q := by
    obtain ⟨k, h, -⟩ := Option.map_eq_some_iff.1 h
    dsimp only at h
    split at h
    exacts [(e rfl).elim, ⟨_, ‹_›, _, ‹_›⟩, nomatch h]
  rcases v with n | ⟨p', n | ⟨q', v⟩⟩
  · exact ⟨cell (f n).size (known p) (node (known q) (known q)), below_shape h hp.symm hq.symm, le_rfl⟩
  · exact ⟨node (known p) (cell (f n).size (known q) (known q)), below_shape h hp.symm hq.symm, Circuit.value_eq hp (parts_hold s).1, le_rfl⟩
  · exact ⟨node (known p) (node (known q) (known _)), below_shape h hp.symm hq.symm, Circuit.value_eq hp (parts_hold s).1,
      Circuit.value_eq hq (parts_hold (parts_hold s).2).1, rfl⟩
theorem fit_through (F : Fit (lends x i) w) (u b : ℕ) : Fit (laned x i j C) (through j u b w) := fun l t o v h s r e => by
  obtain ⟨rfl, -, -, h⟩ | ⟨rfl, -, h⟩ | ⟨p, q, h⟩ := laned_cases h
  · obtain ⟨t', h', s'⟩ := retag (f := fun z => if z = 0 then 0 else u % 2 ^ b + 2 ^ b * z) h s
    exact F none t' o _ h' s' r e
  · exact F (some (2 + j)) (known _) o _ (own_shape _ h) rfl r e
  · exact F l t o v h s r ((through_other p q).symm.trans e)
section
variable {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ z, Data (R' z)]
theorem laned_fit (F : (lends x i).Fits R' E ρ) (T : Kept.Truly E R' ρ w) (u b : ℕ) : Fit (laned x i j C) (through j u b w) :=
  fit_through (lent_fit F T) u b
variable (x i R' E) in
def Stands : Prop := (∃ w, Kept.Truly E R' (2 ^ 23) w ∧ ∀ z : Q', ∃ r, w (.inl (code z)) = some r) ∧
  ∀ w, Kept.Truly E R' (2 ^ 23) w → Fit (lends x i) w ∧ ∀ j C u b, Fit (laned x i j C) (through j u b w)
theorem stands_of (F : (lends x i).Fits R' E (2 ^ 23)) (h : ∀ z, ∃ r : R' z, (code r).size ≤ 2 ^ 23) : Stands x i E R' :=
  ⟨truly_full h, fun _ T => ⟨lent_fit F T, fun _ _ => laned_fit F T⟩⟩
end
theorem hash_fits (D y) : (lends x 4).Fits (fun _ : Bytes => Out) (library x D y 4) ρ :=
  ⟨fun t o e _ _ r _ => hash_below x t o e r, Witness.laws x D y 4⟩
open Rime.Counted.Witness Rime in
theorem rime_stands (x : Caps) (D y) (H : Hyps x D) : let E := library x D y
    Stands x 0 (E 0) (Shake.Signs x.L Bytes) ∧ Stands x 1 (E 1) Decaps ∧ Stands x 2 (E 2) Use.Ans ∧ Stands x 3 (E 3) Nothing ∧
    Stands x 4 (E 4) fun _ : Bytes => Out := by
  obtain ⟨-, a, -, b, c, d⟩ := fits x D H
  have none' {Q' : Type} {R' : Q' → Type} [Data Q'] [∀ q, Data (R' q)] (i) (hi : i ∈ [1, 2, 3]) :
      (lends x i).Fits R' (library x D y i) (2 ^ 23) := ⟨fun t _ e => absurd ((none_below x i hi t).symm.trans e) nofun, Witness.laws x D y i⟩
  refine ⟨stands_of ⟨fun t u e z hz r _ => signs x t u e z hz r, Witness.laws x D y 0⟩ ?_, stands_of (none' 1 (by decide)) fun _ => ⟨none, b _⟩,
    stands_of (none' 2 (by decide)) fun u => ?_, stands_of (none' 3 (by decide)) (·.elim), stands_of (hash_fits D y) fun _ => ⟨0, d _⟩⟩
  · rintro ((z | z) | z)
    exacts [⟨0, a (.inl z) _⟩, ⟨0, a (.inr z) _⟩, ⟨none, show 1 ≤ 2 ^ 23 by decide⟩]
  · have : Nonempty u.Ans := by cases u <;> infer_instance
    exact ⟨this.some, c u _⟩
theorem value_agree {L : Lent} (F : Fit L w) (U : L.Full) (A : ∀ l t o v, L.out l t = some o → t.Holds v → w' (point l v) = w (point l v)) :
    ∀ {c : Code} {t : Shape} {z : Laid} {v : Val}, lay L a g c t = some z → t.Holds v → Kept.value E w' c v = Kept.value E w c v := by
  intro c
  induction c with intro t z v h s
  | id | fst | snd | num | op => rfl
  | ask => obtain ⟨o, e, -⟩ := lay_call h; rw [value_ask, value_ask]; exact A none t o v e s
  | keep k => obtain ⟨o, e, -⟩ := lay_call h; rw [value_keep, value_keep]; exact A (some k) t o v e s
  | pair c c' ih ih' => obtain ⟨_, _, p, q, -⟩ := lay_pair h; rw [value_pair, value_pair, ih p s, ih' q s]
  | comp c c' ih ih' =>
    obtain ⟨_, _, p, q, -⟩ := lay_comp h
    rw [value_comp, value_comp, ih' p s]
    exact Option.bind_congr fun r e => ih q (value_holds F U p s e)
  | ite b c c' ib ih ih' =>
    obtain ⟨k, p, K⟩ := lay_ite h
    rw [value_ite, value_ite, ib p s]
    refine Option.bind_congr fun r e => ?_
    have n := value_holds F U p s e
    obtain ⟨_, _, _, _, _, -, q, q', -⟩ | ⟨_, z, q, -⟩ | ⟨_, z, q, -⟩ := K
    · rw [ih q s, ih' q' s]
    · rw [if_pos (z _ n), if_pos (z _ n), ih' q s]
    · rw [if_neg (z _ n), if_neg (z _ n), ih q s]
  | _ => cases h
end Rime.Counted.Kept.Control
