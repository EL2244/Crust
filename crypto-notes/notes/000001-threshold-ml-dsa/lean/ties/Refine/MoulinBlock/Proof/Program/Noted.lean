import Refine.MoulinUnaided.Proof.Program.Noted
import Refine.MoulinBlock.Proof.Program.Access
import Refine.MoulinBlock.Proof.Program.Steps
/-! # The sets of rows of a block, and what they note -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.MoulinBlock.Prog
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout
variable [moulin_unaided.Ext] {V : View} {R : Run} {p : program.Program} {ls ms : List Lab} {h c n w m : ℕ} {ρ : ℕ → RowId}
  {S : mac.Placed} {sets : List mac.Placed} {v : program.Wires} {X : ℕ → Lin} {k : Kind}

/-! ## The number of each row's set -/
def setNo : RowId → ℕ
  | .key _ => 0 | .tag => 715 | .gate t => 1 + 3 * t.val | .cell t => 1 + 3 * t.val + 1 | .digit t _ => 1 + 3 * t.val + 2
  | .cover t _ => 716 + t.val | _ => 0
theorem tn_val {a : ℕ} (ha : a < 238) : (tn a).val = a := Nat.mod_eq_of_lt ha
theorem tn_self (t : Tn) : tn t.val = t := Fin.ext (tn_val t.2)
theorem sets_len : setsOf.length = 954 := by
  simp only [setsOf, List.length_cons, List.length_append, List.length_map, List.length_range]
  rw [flatMap_len _ (c := 3) fun _ => rfl]
theorem sets_tag : setsOf[715]? = some (1, 2946, fun _ => .tag) := by
  simp only [setsOf]
  rw [List.getElem?_append_right (by rw [List.length_cons, flatMap_len _ (c := 3) fun _ => rfl]), List.length_cons,
    flatMap_len _ (c := 3) fun _ => rfl]; rfl
theorem sets_key : setsOf[0]? = some (982, 9, fun r => .key (.ofNat _ r)) := rfl
theorem sets_cover {a : ℕ} (ha : a < 238) : setsOf[716 + a]? = some (429, 1, fun r => .cover (tn a) (.ofNat _ r)) := by
  simp only [setsOf]
  rw [List.getElem?_append_right (by rw [List.length_cons, flatMap_len _ (c := 3) fun _ => rfl]; omega), List.length_cons,
    flatMap_len _ (c := 3) fun _ => rfl, show 716 + a - (3 * 238 + 1) = a + 1 by omega]
  simp [ha]
theorem sets_three {a j : ℕ} (ha : a < 238) (hj : j < 3) : setsOf[1 + 3 * a + j]? =
    [(1, 3201, fun _ => .gate (tn a)), (1, 120, fun _ => .cell (tn a)), (256, 3, fun r => .digit (tn a) (.ofNat _ r))][j]? := by
  simp only [setsOf]
  rw [List.getElem?_append_left (by rw [List.length_cons, flatMap_len _ (c := 3) fun _ => rfl]; omega),
    show 1 + 3 * a + j = 3 * a + j + 1 by omega, List.getElem?_cons_succ, flatMap_get _ (c := 3) (fun _ => rfl) ha hj]
theorem same_rows {α β γ : Type} {o : Option (α × β × γ)} {a a' b b' c c'} (h : o = some (a, b, c)) (h' : o = some (a', b', c')) :
    c' = c := by cases h.symm.trans h'; rfl
theorem setNo_eq {j r : ℕ} (hj : setsOf[j]? = some (n, w, ρ)) : setNo (ρ r) = j := by
  have lt := (List.getElem?_eq_some_iff.1 hj).1
  rw [sets_len] at lt
  rcases (show j = 0 ∨ (∃ a < 238, ∃ e < 3, j = 1 + 3 * a + e) ∨ j = 715 ∨ ∃ a < 238, j = 716 + a by
    by_cases h0 : j = 0
    · exact .inl h0
    by_cases h1 : j < 715
    · exact .inr (.inl ⟨(j - 1) / 3, by omega, (j - 1) % 3, by omega, by omega⟩)
    by_cases h2 : j = 715
    · exact .inr (.inr (.inl h2))
    · exact .inr (.inr (.inr ⟨j - 716, by omega, by omega⟩))) with rfl | ⟨a, ha, e, he, rfl⟩ | rfl | ⟨a, ha, rfl⟩
  · rw [same_rows sets_key hj]; rfl
  · have hj := (sets_three ha he).symm.trans hj
    obtain rfl | rfl | rfl : e = 0 ∨ e = 1 ∨ e = 2 := by omega
    · rw [same_rows rfl hj]; exact congrArg (1 + 3 * ·) (tn_val ha)
    · rw [same_rows rfl hj]; exact congrArg (1 + 3 * · + 1) (tn_val ha)
    · rw [same_rows rfl hj]; exact congrArg (1 + 3 * · + 2) (tn_val ha)
  · rw [same_rows sets_tag hj]; rfl
  · rw [same_rows (sets_cover ha) hj]; exact congrArg (716 + ·) (tn_val ha)
/-- Each row of a block lies in its set. -/
theorem row_in_set (hk : k = .block) {x : RowId} (hx : x.Uses k) :
    ∃ n w ρ, ∃ r < n, setsOf[setNo x]? = some (n, w, ρ) ∧ ρ r = x := by
  subst hk
  cases x with
  | tag => exact ⟨_, _, _, 0, Nat.one_pos, sets_tag, rfl⟩
  | key b => exact ⟨_, _, _, b, b.2, sets_key, by rw [Ord.ofNat_val]⟩
  | tie g => rcases hx with e | e <;> cases e
  | omega g => rcases hx with e | e <;> cases e
  | bits => cases hx
  | tz y => cases hx
  | gate t => exact ⟨_, _, _, 0, Nat.one_pos, sets_three (j := 0) t.2 (by omega), by rw [tn_self]⟩
  | cell t => exact ⟨_, _, _, 0, Nat.one_pos, sets_three (j := 1) t.2 (by omega), by rw [tn_self]⟩
  | digit t g => exact ⟨_, _, _, g, g.2, sets_three (j := 2) t.2 (by omega), by rw [tn_self, Ord.ofNat_val]⟩
  | cover t g => exact ⟨_, _, _, g, g.2, sets_cover t.2, by rw [tn_self, Ord.ofNat_val]⟩

/-! ## Frames -/
theorem maskAt_inj {a b : RowId} {i j : ℕ} (hi : i < a.size) (hj : j < b.size) (e : maskAt a i = maskAt b j) : a = b ∧ i = j := by
  unfold maskAt at e
  injection e with e1 e2
  subst e1
  have := congrArg Fin.val (eq_of_heq e2)
  rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact ⟨rfl, this⟩
theorem spotOf_append {l : Lab} (hl : l ∈ ls) : spotOf V (ls ++ ms) l = spotOf V ls l := by
  unfold spotOf; rw [List.idxOf_append_of_mem hl]
theorem PlacementIs.carried {pl} (a : PlacementIs V.k pl) (hl : NoRows ls) : AllCarried V pl.sets.val ls :=
  a.sets.imp fun S x b => ⟨b.1, fun r hr i hi => by
    have lt : r * x.2.1 + i < S.carried.val.length := b.1.carried ▸ cell_lt hr hi
    dsimp only
    rw [if_neg (show Lab.tie (maskAt _ _) ∉ ls from hl.1 _ _), getElem!_pos S.carried.val _ lt]; exact b.2 _ (List.getElem_mem lt),
    fun _ _ _ _ _ _ hm => absurd hm (hl.2 _ _ _)⟩
theorem Carried.frame (a : Carried V S n w ρ ls)
    (hm : ∀ r < n, (∀ i, Lab.tie (.mask (ρ r) i) ∉ ms) ∧ ∀ u l, Lab.tie (.key (ρ r) u l) ∉ ms) : Carried V S n w ρ (ls ++ ms) := by
  refine ⟨a.toSited, fun r hr i hi => ?_, fun r hr u hu pos j hl => ?_⟩
  · dsimp only
    rw [a.tie r hr i hi]
    by_cases e : Lab.tie (maskAt (ρ r) i) ∈ ls
    · rw [if_pos e, if_pos (List.mem_append_left _ e), spotOf_append e]
    · rw [if_neg e, if_neg fun b => (List.mem_append.1 b).elim e ((hm r hr).1 _)]
  · have e := (List.mem_append.1 hl).resolve_right ((hm r hr).2 _ _)
    rw [spotOf_append e]; exact a.link r hr u hu pos j e
theorem AllCarried.frame (a : AllCarried V sets ls) (hm : NoRows ms) : AllCarried V sets (ls ++ ms) :=
  List.Forall₂.imp (fun _ _ b => b.frame fun _ _ => ⟨hm.1 _, hm.2 _⟩) a
theorem AllCarried.get (a : AllCarried V sets ls) {j : ℕ} (hj : setsOf[j]? = some (n, w, ρ)) :
    j < sets.length ∧ Carried V sets[j]! n w ρ ls := forall₂_get a hj
/-- One set has taken labels of its own rows, which no other set holds. -/
theorem AllCarried.set' (a : AllCarried V sets ls) {j : ℕ} (hj : setsOf[j]? = some (n, w, ρ))
    (b : Carried V S n w ρ (ls ++ ms))
    (hm : ∀ l ∈ ms, ∃ r, (∃ i, l = .tie (.mask (ρ r) i)) ∨ ∃ u i, l = .tie (.key (ρ r) u i)) :
    AllCarried V (sets.set j S) (ls ++ ms) := by
  refine forall₂_of_get (by rw [List.length_set]; exact a.length_eq) fun j' ⟨n', w', ρ'⟩ hj' => ?_
  rw [get_set]
  split
  · rename_i e
    obtain rfl := e.1
    cases hj.symm.trans hj'; exact b
  · rename_i e
    have ne (r r') (e' : ρ' r' = ρ r) : False := e ⟨by rw [← setNo_eq (r := r) hj, ← e', setNo_eq hj'], (a.get hj).1⟩
    refine (a.get hj').2.frame fun r' _ => ⟨fun i hl => ?_, fun u i hl => ?_⟩
    all_goals
      obtain ⟨r, ⟨_, e'⟩ | ⟨_, _, e'⟩⟩ := hm _ hl <;> injection e' with e' <;>
        first | (injection e' with e'; exact ne _ _ e') | cases e'
/-- One set has taken ties to masks of its own rows, which no other set holds. -/
theorem AllCarried.set (a : AllCarried V sets ls) {j : ℕ} (hj : setsOf[j]? = some (n, w, ρ))
    (b : Carried V S n w ρ (ls ++ ms)) (hm : ∀ l ∈ ms, ∃ r < n, ∃ i, l = .tie (maskAt (ρ r) i)) :
    AllCarried V (sets.set j S) (ls ++ ms) :=
  a.set' hj b fun l hl => let ⟨r, _, _, e⟩ := hm l hl; ⟨r, .inl ⟨_, e⟩⟩
theorem carried_cell (a : Sited k S n w ρ) {r i : Usize} (hr : r.val < n) (hi : i.val < w) {β : Type} {f : Usize → Result β}
    {Q : β → Prop} (hf : ∀ x : Usize, x.val = r.val * w + i.val → x.val < S.carried.val.length → f x ⦃ y => Q y ⦄) :
    (do let a ← r * S.masks; let b ← a + i; f b) ⦃ y => Q y ⦄ := by
  have lt := a.carried ▸ cell_lt hr hi
  have e := a.masks
  refine spec_bind (Usize.mul_spec (by rw [e]; scalar_tac)) fun x hx => ?_
  rw [e] at hx
  refine spec_bind (Usize.add_spec (by scalar_tac)) fun y hy => hf y (by omega) (by omega)
theorem carried_at_spec (a : Carried V S n w ρ ls) {r i : Usize} (hr : r.val < n) (hi : i.val < w)
    (hl : Lab.tie (maskAt (ρ r) i) ∈ ls) : S.carried_at r i ⦃ y => y.val = spotOf V ls (.tie (maskAt (ρ r) i)) ⦄ := by
  unfold mac.Placed.carried_at
  refine carried_cell a.toSited hr hi fun x hx lt => spec_bind (index_at _ lt) fun y hy => spec.ret ?_
  rw [castSize, hy, hx, a.tie r hr i hi, if_pos hl]
/-- The note of one more tie. -/
theorem note_spec (a : Carried V S n w ρ ls) {r i x : Usize} (hr : r.val < n) (hi : i.val < w)
    (hl : Lab.tie (maskAt (ρ r) i) ∉ ls) (hx : x.val = next V ls) (small : next V ls < 2 ^ 32) :
    S.note r i x ⦃ y => Carried V y n w ρ (ls ++ [.tie (maskAt (ρ r) i)]) ⦄ := by
  unfold mac.Placed.note
  refine carried_cell a.toSited hr hi fun y hy lt => ?_
  step as ⟨z, back, hz, hb⟩
  simp only [Std.lift, bind_tc_ok]
  refine spec.ret ⟨⟨a.stacked, a.rows, a.masks, a.uses, a.apart, a.starts, a.places, a.links, by simp [hb, a.carried]⟩,
    fun r' hr' i' hi' => ?_, fun r' hr' u hu pos j hl' => ?_⟩
  · have e : (back (UScalar.cast .U32 x)).val = S.carried.val.set y.val (UScalar.cast .U32 x) := by simp [hb]
    dsimp only
    rw [e, get_set]
    split
    · rename_i b
      obtain ⟨rfl, rfl⟩ := MoulinUnaided.Proof.Placing.two (m := w) (j := r.val) (j' := r') hi hi' (by rw [Nat.mul_comm w, Nat.mul_comm w r', ← hy, b.1])
      rw [if_pos (by simp), cast32 (by omega), hx, spotOf, List.idxOf_append_of_notMem hl]; simp [next]
    · rename_i b
      have ne : Lab.tie (maskAt (ρ r') i') ∉ [Lab.tie (maskAt (ρ r) i)] := fun z => by
        obtain ⟨e1, e2⟩ := maskAt_inj ((a.uses _ hr').2 ▸ hi') ((a.uses _ hr).2 ▸ hi) (Lab.tie.inj (List.mem_singleton.1 z))
        exact b ⟨by rw [hy, a.apart _ hr' _ hr e1, e2], lt⟩
      rw [a.tie r' hr' i' hi']
      by_cases e : Lab.tie (maskAt (ρ r') i') ∈ ls
      · rw [if_pos e, if_pos (List.mem_append_left _ e), spotOf_append e]
      · rw [if_neg e, if_neg fun b => (List.mem_append.1 b).elim e ne]
  · have e := (List.mem_append.1 hl').resolve_right (by simp [maskAt])
    rw [spotOf_append e]; exact a.link r' hr' u hu pos j e
theorem ties_succ (i : ℕ) (μ : ℕ → Mask) : ties (i + 1) μ = ties i μ ++ [.tie (μ i)] := by simp [ties, List.range_succ]
theorem ties_len (i : ℕ) (μ : ℕ → Mask) : (ties i μ).length = i := by simp [ties]
theorem ties_prefix {i j : ℕ} (hi : i ≤ j) (μ : ℕ → Mask) : ties i μ <+: ties j μ :=
  (List.prefix_iff_eq_take.2 (by simp [List.take_range, Nat.min_eq_left hi])).map _
/-- Tie number i of a run of the plan is new. -/
theorem Told.new (T : Told V R) {μ : ℕ → Mask} (hp : ls ++ ties m μ <+: plan V) {i : ℕ} (hi : i < m) :
    Lab.tie (μ i) ∉ ls ++ ties i μ := by
  have := (plan_nodup T.valid).sublist (((List.prefix_append_right_inj ls).2 (ties_prefix (show i + 1 ≤ m from hi) μ)).trans hp).sublist
  rw [ties_succ, ← List.append_assoc] at this
  exact fun z => (List.nodup_append.1 this).2.2 _ z _ (List.mem_singleton_self _) rfl
theorem note_step (T : Told V R) {μ : ℕ → Mask} (hp : ls ++ ties m μ <+: plan V) (small : next V ls + m < 2 ^ 32) {t : ℕ} (ht : t < m)
    (a : Carried V S n w ρ (ls ++ ties t μ)) {r i x : Usize} (hr : r.val < n) (hi : i.val < w) (e : μ t = maskAt (ρ r) i)
    (hx : x.val = next V ls + t) : S.note r i x ⦃ y => Carried V y n w ρ (ls ++ ties (t + 1) μ) ⦄ := by
  have nx : next V (ls ++ ties t μ) = next V ls + t := by simp [next, ties_len, Nat.add_assoc]
  rw [ties_succ, ← List.append_assoc, e]
  exact note_spec a hr hi (e ▸ T.new hp ht) (by omega) (by omega)
theorem Go.first0 {p' p'' d d'} (g : Go V R p p' ls [] h c d) (g' : Go V R p' p'' ls ms h (c + d) d') :
    Go V R p p'' ls ms h c (d + d') := by simpa using g.trans (by simpa using g')
theorem Go.small {p' d} (g : Go V R p p' ls ms h c d) : next V ls + ms.length < 2 ^ 31 := by
  have := g.st.count; have := g.st.good.small.2.2
  simp only [next, List.length_append, Prog.size] at *; omega
theorem first_key_spec (hk : V.k = .block) (a : Sited V.k S n w ρ) (pos : 0 < n) (g : Good R p) (one : oneAt p = oneOf V.k)
    (room : Room p 4) : S.first_key p ⦃ y => Listed R p y.2 4 ∧
      Names V y.2 y.1 3 fun l => .mask (.key (ρ 0) (ρ 0).first (.ofNat _ l)) ⦄ := by
  have use (l : Fin 3) : (Name.mask (.key (ρ 0) (ρ 0).first l)).Uses V.k :=
    ⟨(a.uses 0 pos).1, (a.uses 0 pos).2 ▸ (show V.k.c * 0 < w from a.size_pos pos)⟩
  unfold mac.Placed.first_key
  refine spec_bind (key_spec hk a (r := 0#usize) pos (by decide)) fun w0 h0 => ?_
  refine spec_bind (key_spec hk a (r := 0#usize) pos (by decide)) fun w1 h1 => ?_
  refine spec_bind (key_spec hk a (r := 0#usize) pos (by decide)) fun w2 h2 => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (list_at g (n := 3) rfl (fun i hi => ?_) (fun i _ => name_wire hk g one (use _)) room)
    fun y hy => ⟨hy.1, hy.2, fun _ _ => use _⟩
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  exacts [h0, h1, h2]
end Refine.MoulinBlock.Prog
