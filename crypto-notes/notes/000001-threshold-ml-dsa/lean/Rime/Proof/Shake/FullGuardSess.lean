import Rime.Proof.Shake.FullGuardBase
open Common Rime.Masked Rime.Model
noncomputable section
namespace Rime.Shake.Guarding
open Classical Function Shared.Games Shared.GamesRime Common
section
variable {Q α β : Type} {R : Q → Type} {good : Q → Prop} {rare : (x : Q) → R x → Prop} {D : Bytes → Prop} {hd : Bytes}
theorem fine_each {P : α → Prop} {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Fine good rare P (f i)) :
    Fine good rare (fun v => ∀ i, P (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).bind fun a u => (ih fun i => h i.succ).bind fun v w i => by refine Fin.cases u w i
theorem Fine.map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (h : Fine good rare P p) (i : ∀ a, P a → P' (f a)) :
    Fine good rare P' (f <$> p) := h.bind i
theorem Fine.any {P : α → Prop} {p : Prog Q R α} (h : Fine good rare P p) : Fine good rare (fun _ => True) p := h.imp fun _ _ => trivial
theorem take_len (m : ℕ) (o : Out) (h : m ≤ 256) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn, min_eq_left h]
theorem pack_len {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : (bitPack b v).length = n * b / 8 := List.length_ofFn
def Long (D : Bytes → Prop) (hd : Bytes) : Prop := ∀ y, D y → y.take 64 = hd ∧ 2000 < y.length
variable (long : Long D hd) {hash : Bytes → Prog Q R Out}
  (call : ∀ y, ¬ D y → Fine good rare (fun o => take 64 o ≠ hd) (hash y))
include long call
theorem fine_short {y : Bytes} (h : y.length ≤ 2000) : Fine good rare (fun o => take 64 o ≠ hd) (hash y) :=
  call y fun d => by have := (long y d).2; omega
theorem fine_digest (k : PK) (m : Bytes) : Fine good rare (·.length = 64) (digest hash k m) :=
  (fine_short long call (by rw [PK.encode_form, List.length_append, pack_len, List.length_ofFn]; omega)).bind fun o u =>
    (call _ fun d => u (by rw [← (long _ d).1, List.take_left' (take_len 64 o (by omega))])).bind fun o _ => take_len 64 o (by omega)
theorem fine_point {mu : Bytes} (h : mu.length = 64) (w) : Fine good rare (fun _ => True) (hash (mu ++ w1Encode w)) :=
  (fine_short long call (by rw [List.length_append, w1Encode_form, pack_len, h]; omega)).any
theorem fine_steer (A t hi) {mu : Bytes} (h : mu.length = 64) (w) : Fine good rare (fun _ => True) (steer hash A t hi mu w) :=
  (fine_each (P := (·.length = 48)) fun _ => (fine_point long call h _).map fun o _ => take_len 48 o (by omega)).bind fun ct u =>
    (fine_each (P := fun _ => True) fun j => (fine_short long call (by rw [u j]; omega)).map fun _ _ => trivial).bind fun _ _ => trivial
theorem fine_recompute (k m) {s : Sig} (h : s.ct.length ≤ 2000) : Fine good rare (·.1.length = 64) (recompute hash k m s) :=
  (fine_digest long call k m).bind fun _ u => (fine_short long call h).bind fun _ _ => u
theorem fine_pointOf (k m y) : Fine good rare (fun _ => True) (pointOf hash k m y) := by
  unfold pointOf
  rcases e : Strong.sigDecode y with _ | s
  · trivial
  have h : s.ct.length ≤ 2000 := by
    (rewrite [Strong.sigDecode_fun] at e; beta_reduce at e)
    split_ifs at e
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact (List.length_take_le ..).trans (by omega)
  have v : Fine good rare (fun _ => True) (verify hash k m s) :=
    (fine_recompute long call k m h).bind fun r u => (fine_point long call u _).bind fun _ _ => trivial
  exact v.bind fun _ _ => (fine_recompute long call k m h).bind fun _ _ => trivial
end

variable {ρ : Row} {W : World ρ.n} {α β : Type} {D : Bytes → Prop} {hd : Bytes}
def goodA (D : Bytes → Prop) : Ask (Model.setting ρ W) (Masked.Point ρ W) → Prop | .f y => ¬ D y | _ => True
def rareA (hd : Bytes) : (z : Ask (Model.setting ρ W) (Masked.Point ρ W)) → z.Reply Masked.Point.Ans → Prop | .f _, o => take 64 o = hd | _, _ => False
def Calm (D : Bytes → Prop) (hd : Bytes) (p : Masked.Z ρ W α) : Prop := Fine (goodA D) (rareA hd) (fun _ => True) p
theorem Calm.pure (a : α) : Calm D hd (Pure.pure a : Masked.Z ρ W α) := trivial
theorem Calm.bind {p : Masked.Z ρ W α} {f : α → Masked.Z ρ W β} (h : Calm D hd p) (h' : ∀ a, Calm D hd (f a)) : Calm D hd (p >>= f) :=
  Fine.bind h fun a _ => h' a
theorem Calm.map {p : Masked.Z ρ W α} {f : α → β} (h : Calm D hd p) : Calm D hd (f <$> p) := Fine.bind h fun _ _ => trivial
theorem Calm.each {n : ℕ} {f : Fin n → Masked.Z ρ W α} (h : ∀ i, Calm D hd (f i)) : Calm D hd (Common.each n f) := (fine_each h).any
theorem Calm.ite {b : Prop} {d : Decidable b} {p q : Masked.Z ρ W α} (h : Calm D hd p) (h' : Calm D hd q) :
    Calm D hd (@_root_.ite _ b d p q) := by split_ifs; exacts [h, h']
theorem Calm.elim {o : Option β} {p : Masked.Z ρ W α} {f : β → Masked.Z ρ W α} (h : Calm D hd p) (h' : ∀ a, Calm D hd (f a)) :
    Calm D hd (o.elim p f) := by cases o; exacts [h, h' _]
theorem calm_H (x : Masked.Point ρ W) : Calm D hd (Masked.H x) := And.intro trivial fun _ => .inr trivial
theorem calm_own (u) : Calm D hd (Masked.own (W := W) u) := And.intro trivial fun _ => .inr trivial
theorem calm_pair (j u) : Calm D hd (call (Ask.pair j u) : Masked.Z ρ W _) := And.intro trivial fun _ => .inr trivial
theorem calm_offer : Calm D hd (Masked.offer (W := W)) := fun r => calm_H (.handle r)
theorem calm_values (g a u salt) : Calm D hd (Masked.values (W := W) g a u salt) := by
  unfold Masked.values
  repeat' first
    | with_reducible first
      | exact Calm.pure _ | exact calm_H _ | exact calm_own _ | apply Calm.bind | apply Calm.each | apply Calm.map | intro _
    | dsimp only
theorem calm_masks (a S lab) : Calm D hd (Masked.masks (W := W) a S lab) := by
  unfold Masked.masks
  with_reducible exact Calm.bind (Calm.each fun _ => Calm.ite (Calm.map (calm_pair ..)) (Calm.pure _)) fun _ => Calm.pure _
theorem calm_share (a S v X k c) : Calm D hd (Masked.share (W := W) a S v X k c) := by
  unfold Masked.share
  refine Calm.bind (calm_H (.coin ..)) fun _ => Calm.bind (calm_own (.coins _)) fun _ => ?_
  generalize accept _ _ _ _ _ _ _ = b
  exact Calm.ite (Calm.bind (calm_H (.mask ..)) fun _ => Calm.bind (calm_masks ..) fun _ => Calm.pure _) (Calm.pure _)
theorem fips_fine (y) (h : ¬ D y) : Fine (goodA D) (rareA hd) (fun o => take 64 o ≠ hd) (Masked.fips (W := W) y) :=
  And.intro h fun o => Classical.em (take 64 o = hd)
def Kept (s : Store ρ W) : Prop := ∀ u, ∀ y ∈ s.revealed u, y.2.mu.length = 64
theorem Kept.drop {s : Store ρ W} (h : Kept s) (u) : Kept { s with revealed := update s.revealed u none } := fun u' y e => by
  by_cases c : u' = u
  · subst c; simp at e
  · exact h u' y (by simpa [update_of_ne c] using e)
theorem calm_then {P : β → Prop} {p : Masked.Z ρ W α} {f : α → Masked.Z ρ W β} (h : Calm D hd p)
    (h' : ∀ a, Fine (goodA D) (rareA hd) P (f a)) : Fine (goodA D) (rareA hd) P (p >>= f) := Fine.bind h fun a _ => h' a
theorem fine_ite {P : β → Prop} {b : Prop} {d : Decidable b} {p q : Masked.Z ρ W β} (h : Fine (goodA D) (rareA hd) P p)
    (h' : Fine (goodA D) (rareA hd) P q) : Fine (goodA D) (rareA hd) P (@ite _ b d p q) := by split_ifs; exacts [h, h']
theorem fine_session (long : Long D hd) (g a y) {s : Store ρ W} (h : Kept s) :
    Fine (goodA D) (rareA hd) (fun r => Kept r.2.1) (session g a y s) := by
  cases y <;> simp only [session]
  · exact calm_then calm_offer fun _ => h
  · exact fine_ite (calm_then (calm_values ..) fun _ => fine_ite (calm_then calm_offer fun _ => h) h) h
  · split
    · refine fine_ite (fine_ite ((fine_digest long fips_fine ..).bind fun mu u => calm_then (calm_H _) fun _ u' y e => ?_) h) h
      rename_i hd' _ _ _ _ _ _ _ _ _
      by_cases c : u' = hd'
      · subst c; obtain rfl : _ = y := by simpa using e
        exact u
      · exact h u' y (by simpa [update_of_ne c] using e)
    · exact h
  · split
    · rename_i e
      refine calm_then (Calm.each fun _ => Calm.ite (calm_H _) (Calm.pure _)) fun _ => fine_ite (calm_then
        (Calm.each fun _ => fine_steer long fips_fine _ _ _ (h _ _ e) _) fun _ => fine_ite (calm_then (calm_H _) fun _ =>
          calm_then (Calm.each fun _ => Calm.elim (Calm.pure _) fun _ => calm_share ..) fun _ => h.drop _) (h.drop _)) (h.drop _)
    · exact h
end Rime.Shake.Guarding
