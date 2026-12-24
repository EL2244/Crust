import Refine.GlazeLasting.Proof.Coin.Tape
/-! # Cells of any width: add, add_sum and put -/
noncomputable section
namespace Refine.GlazeLasting.Coin
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Glaze (F)
open MoulinUnaided (Word)

/-- n cells of width w. -/
def Grid (l : List U64) (w n : ℕ) (g : ℕ → ℕ → F) : Prop := l.length = n * w ∧ ∀ i < n, ∀ j < w, Word l[i * w + j]! (g i j)
/-- A atoms, and then the formed cells. -/
def join {M : Type} (A : ℕ) (a c : ℕ → M) (i : ℕ) : M := if i < A then a i else c (i - A)
theorem join_atom {M : Type} {A i} (a c : ℕ → M) (h : i < A) : join A a c i = a i := if_pos h
theorem join_cell {M : Type} (A i) (a c : ℕ → M) : join A a c (A + i) = c i := by simp [join]
theorem join_update {M : Type} (A x) (a c : ℕ → M) (f) : Function.update (join A a c) (A + x) f = join A a (Function.update c x f) := by
  funext i
  by_cases e : i = A + x
  · subst e; simp [join]
  · rw [Function.update_of_ne e]; unfold join; split
    · rfl
    · rw [Function.update_of_ne (by omega)]
theorem cell_lt {i j n w : ℕ} (hi : i < n) (hj : j < w) : i * w + j < n * w := by
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi); rw [Nat.succ_mul] at this; omega
theorem cell_le {i n : ℕ} (w : ℕ) (hi : i < n) : i * w + w ≤ n * w := by
  have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hi); rwa [Nat.succ_mul] at this
theorem Grid.congr {l w n g g'} (h : Grid l w n g) (e : ∀ i < n, ∀ j < w, g i j = g' i j) : Grid l w n g' :=
  ⟨h.1, fun i hi j hj => e i hi j hj ▸ h.2 i hi j hj⟩
theorem Grid.has {l w n g} (h : Grid l w n g) : Has l (n * w) fun x => g (x / w) (x % w) := ⟨h.1, fun x hx => by
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by simp [e] at hx
  have := h.2 (x / w) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) (x % w) (Nat.mod_lt _ hw)
  rwa [Nat.div_add_mod' x w] at this⟩
theorem Grid.of {l w n f} (h : Has l (n * w) f) : Grid l w n fun i j => f (i * w + j) := ⟨h.1, fun _ hi _ hj => h.2 _ (cell_lt hi hj)⟩
theorem Grid.push {l l' w n g} (h : Grid l w n g) (h' : Has l' w (g n)) : Grid (l ++ l') w (n + 1) g := by
  have := (h.has.append h')
  rw [← Nat.succ_mul] at this
  refine (Grid.of this).congr fun i hi j hj => ?_
  split
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
  · rename_i c
    obtain rfl : i = n := by
      by_contra e
      exact c (cell_lt (by omega) hj)
    simp
theorem Grid.row {l w n g} (h : Grid l w n g) {i} (hi : i < n) : Has (l.slice (i * w) (i * w + w)) w (g i) := by
  have := h.has.slice (a := i * w) (cell_le w hi)
  rw [Nat.add_sub_cancel_left] at this
  refine this.congr fun j hj => ?_
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.zero_add]
theorem Has.setSlice {l v n m f g} (h : Has l n f) (hv : Has v m g) {a} (ha : a + m ≤ n) :
    Has (l.setSlice! a v) n fun i => if a ≤ i ∧ i < a + m then g (i - a) else f i := by
  have := h.1; have := hv.1
  refine ⟨by simp [*], fun i hi => ?_⟩
  dsimp only
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega)]; exact hv.2 _ (by omega)
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]; exact h.2 _ hi
theorem Grid.put {l v w n g f} (h : Grid l w n g) (hv : Has v w f) {i} (hi : i < n) : Grid (l.setSlice! (i * w) v) w n (Function.update g i f) := by
  refine (Grid.of (h.has.setSlice hv (cell_le w hi))).congr fun k hk j hj => ?_
  by_cases e : k = i
  · subst e; rw [if_pos (by omega)]; simp
  · rw [Function.update_of_ne e, if_neg, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt hj,
      Nat.mod_eq_of_lt hj, Nat.zero_add]
    rcases Nat.lt_or_gt_of_ne e with c | c
    · have := cell_le w c; omega
    · have := cell_le w c; omega

variable {w n : ℕ} {g : ℕ → ℕ → F} {f : ℕ → F}
theorem add_spec {cells out : Slice U64} {cell : Usize} {c} {y : F} (hg : Grid cells.val w n g) (hc : cell.val < n) (hy : Word c y) (ho : Has out.val w f) :
    program.Tape.add cells cell c out ⦃ r => Has r.val w (f + y • g cell.val) ⦄ := by
  unfold program.Tape.add program.Tape.add_loop
  have e1 := ho.1; have e2 := hg.1; have e3 := cells.property
  refine index_loop _ (fun k (x : Slice U64) => Has x.val w fun j => if j < k then f j + y * g cell.val j else f j) _ _ _ _ (by simp)
    (ho.congr (by simp)) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < w := by simpa [e1] using hi
    have := hx.1; have := cell_lt hc hi
    simp only [program.Tape.add_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a, ha⟩; step as ⟨b, hb⟩; step as ⟨d, hd⟩; step as ⟨u, hu⟩
    have wa : Word a (f i.val) := by have := hx.get (i := i.val) (by omega); rw [if_neg (by omega)] at this; simpa [ha] using this
    have wu : Word u (g cell.val i.val) := by
      have := hg.2 _ hc _ hi
      rw [getElem!_pos _ _ (by omega)] at this
      simp_all
    step with MoulinUnaided.fp_mul hy wu as ⟨p, hp⟩; step with MoulinUnaided.fp_add wa hp as ⟨s, hs⟩; step as ⟨z, hz⟩
    refine ⟨z, rfl, ?_⟩
    rw [hz, Slice.set_val_eq]
    refine (hx.set i.val hs).congr fun j hj => ?_
    by_cases q : j = i.val
    · subst q; simp
    · rw [Function.update_of_ne q]; split <;> split <;> first | rfl | omega
  · intro it it' x e hx
    simp only [program.Tape.add_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hx.congr fun j hj => by rw [if_pos (by simpa [e1] using hj)]; rfl⟩

variable {t : program.Tape} {L : Layout} {far : ℕ}
theorem one_spec (hL : L.Fits) (h : TapeIs t L far) : t.one ⦃ r => r.val = L.one ⦄ := by
  have := hL.squares_le; have := h.2.1; have := h.2.2.1
  unfold program.Tape.one program.Tape.plain Layout.one Layout.squares at *
  step*
theorem atoms_spec (hL : L.Fits) (h : TapeIs t L far) : t.atoms ⦃ r => r.val = L.atoms ⦄ := by
  have := hL.atoms_le; have := h.2.2.1
  unfold program.Tape.atoms Layout.atoms at *
  step with one_spec hL h; step*
theorem value_snoc {M : Type} [AddCommGroup M] [Module F M] (c : ℕ → M) (s : Terms) {k} (hk : k < s.length) :
    Layout.value c (s.take (k + 1)) = Layout.value c (s.take k) + s[k].2 • c s[k].1 := by
  unfold Layout.value
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, List.sum_append]; simp
theorem add_sum_spec (hL : L.Fits) (h : TapeIs t L far) {a c : ℕ → ℕ → F} {cells out : Slice U64} {sum : alloc.vec.Vec (Usize × U64)} {s x} {y : F}
    (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) (hs : TermsAre sum.val s) (lt : ∀ z ∈ s, z.1 < 55) (hy : Word x y) (ho : Has out.val w f) :
    t.add_sum cells sum x out ⦃ r => Has r.val w (f + y • Layout.value c s) ⦄ := by
  unfold program.Tape.add_sum program.Tape.add_sum_loop
  have e1 := hs.length_eq; have := hL.atoms_le
  refine index_loop _ (fun k (o : Slice U64) => Has o.val w (f + y • Layout.value c (s.take k))) _ _ _ _ (by simp)
    (ho.congr (by simp [Layout.value])) ?_ ?_
  · intro i it it' o hi e hx
    have hi : i.val < sum.val.length := by simpa using hi
    have q := hs.get hi (by omega)
    have := lt _ (List.getElem_mem (show i.val < s.length by omega))
    simp only [List.get_eq_getElem] at q
    simp only [program.Tape.add_sum_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with atoms_spec hL h as ⟨A, hA⟩; step as ⟨p, p', hp⟩
    have e2 : p.val = s[i.val].1 := by rw [← q.1, ← hp]
    step as ⟨b, hb⟩; step as ⟨u', u, hu⟩
    have wu : Word u s[i.val].2 := by have := q.2; rwa [← hu] at this
    step with MoulinUnaided.fp_mul hy wu as ⟨m, hm⟩
    step with add_spec (cell := b) hg (by omega) hm hx as ⟨z, hz⟩
    refine ⟨z, rfl, hz.congr fun j _ => ?_⟩
    rw [value_snoc c s (by omega), hb, hA, join_cell, e2, smul_add, smul_smul, add_assoc]
  · intro it it' x e hx
    simp only [program.Tape.add_sum_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [e1] using hx⟩
theorem put_spec (hL : L.Fits) (h : TapeIs t L far) {a c : ℕ → ℕ → F} {cells value : Slice U64} {x : Usize}
    (hg : Grid cells.val w (L.atoms + 55) (join L.atoms a c)) (hx : x.val < 55) (hv : Has value.val w f) :
    t.put cells x value ⦃ r => Grid r.val w (L.atoms + 55) (join L.atoms a (Function.update c x.val f)) ⦄ := by
  unfold program.Tape.put
  have := hL.atoms_le; have e1 := hv.1; have e2 := hg.1; have e3 := cells.property
  have := cell_le w (show L.atoms + x.val < L.atoms + 55 by omega)
  step with atoms_spec hL h as ⟨A, hA⟩; step as ⟨b, hb⟩
  step as ⟨p, hp⟩
  have hp : p.val = (L.atoms + x.val) * w := by rw [hp, hb, hA]; simp [e1]
  step as ⟨q, hq⟩; step as ⟨s, back, h1, h2, h3⟩
  have : s.length = value.length := by rw [h2, hq]; simp
  step as ⟨z, hz⟩
  rw [← join_update, h3, hz, hp, Slice.setSlice!_val]
  exact hg.put hv (by omega)

end Refine.GlazeLasting.Coin
