import Refine.GlazeNamed.Argument.Proof.Exact.Verdict
import Refine.GlazeNamed.Argument.Proof.Exact.Encode
import Refine.GlazeNamed.Proof.Grown
/-! # The bytes of a proof give the proof back -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed each Prog)
open Fips204.Keccak (encodeString leftEncode)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Glaze.Game.Setting}

section
variable (g : (z : Ora₃ Γ) → z.Ans) (x : ℕ → Common.Seed)
/-- The value at place i of level j, and the k siblings above it, from the top. -/
def valueAt (j i : ℕ) : Common.Seed := lev (fun l r => g (.node l r)) x j i
def siblings (j k i : ℕ) : List Common.Seed := ((List.range k).map fun t => valueAt g x (j + t) (i / 2 ^ t ^^^ 1)).reverse
theorem siblings_succ (j k i : ℕ) : siblings g x j (k + 1) i = siblings g x (j + 1) k (i / 2) ++ [valueAt g x j (i ^^^ 1)] := by
  rw [siblings, List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.map_map, siblings]
  congr 2
  · refine List.map_congr_left fun t _ => ?_
    rw [Function.comp, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, ← pow_succ', show j + (t + 1) = j + 1 + t by ring]
  · simp
def known (j : ℕ) (idx : List ℕ) : List (ℕ × Bytes) := idx.map fun i => (i, .ofFn (valueAt g x j i))
def holding (j k : ℕ) (idx : List ℕ) : List (ℕ × List Common.Seed) := idx.map fun i => (i, siblings g x j k i)
theorem parent_at (j i : ℕ) : (if i % 2 = 0 then nodeAt g (.ofFn (valueAt g x j i)) (.ofFn (valueAt g x j (i ^^^ 1)))
    else nodeAt g (.ofFn (valueAt g x j (i ^^^ 1))) (.ofFn (valueAt g x j i))) = .ofFn (valueAt g x (j + 1) (i / 2)) := by
  simp only [nodeAt, valueAt, lev]
  split
  · rw [Nat.xor_one_of_even (Nat.even_iff.2 ‹_›), show 2 * (i / 2) = i by omega, fix_ofFn, fix_ofFn]
  · rw [Nat.xor_one_of_odd (Nat.odd_iff.2 (by omega)), show 2 * (i / 2) = i - 1 by omega, show i - 1 + 1 = i by omega, fix_ofFn, fix_ofFn]
theorem level (j k : ℕ) (idx : List ℕ) (h0 : idx.Pairwise (· < ·)) : (lonely (holding g x j (k + 1) idx)).2 = holding g x (j + 1) k (ups idx) ∧
    ∀ rest, climb (nodeAt g) (known g x j idx) ((lonely (holding g x j (k + 1) idx)).1.map .ofFn ++ rest) = some (known g x (j + 1) (ups idx), rest) ∧
      ∀ i ∈ idx, (beside (known g x j idx) ((lonely (holding g x j (k + 1) idx)).1.map .ofFn ++ rest)).lookup i =
        some (.ofFn (valueAt g x j (i ^^^ 1))) := by
  fun_induction lone idx with
  | case1 => exact ⟨rfl, fun _ => ⟨rfl, nofun⟩⟩
  | case2 i =>
    simp only [holding, known, List.map_cons, List.map_nil, lonely, siblings_succ, List.getLastD_concat, List.dropLast_concat, ups, List.cons_append,
      List.nil_append, climb, parent_at, beside, true_and, List.mem_singleton, forall_eq, List.headD_cons, List.lookup_cons_self, implies_true]
  | case3 i i' rest c ih =>
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 h0
    obtain ⟨a3, a4⟩ := List.pairwise_cons.1 a2
    obtain ⟨k1, k2⟩ := ih a4
    have x1 : i ^^^ 1 = i' := by rw [Nat.xor_one_of_even (Nat.even_iff.2 c.1), c.2]
    have x2 : i' ^^^ 1 = i := by rw [← x1, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have p := parent_at g x j i
    rw [if_pos c.1, x1] at p
    simp only [holding, known, List.map_cons] at k1 k2 ⊢
    rw [lonely, if_pos c, ups, if_pos c, k1]
    refine ⟨by simp only [siblings_succ, List.dropLast_concat, List.map_cons], fun r => ⟨?_, fun y hy => ?_⟩⟩
    · rw [climb.eq_def]; simp only [if_pos c, (k2 r).1, Option.map_some, p, List.map_cons]
    · rw [beside, if_pos c]
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [List.lookup_cons_self, x1]
      have n1 : (y == i) = false := by have := a1 y hy; simp; omega
      rcases List.mem_cons.1 hy with rfl | hy
      · simp only [List.lookup_cons, n1, BEq.rfl, x2]
      · have n2 : (y == i') = false := by have := a3 y hy; simp; omega
        simp only [List.lookup_cons, n1, n2]
        exact (k2 r).2 y hy
  | case4 i i' rest c ih =>
    obtain ⟨a1, a2⟩ := List.pairwise_cons.1 h0
    obtain ⟨k1, k2⟩ := ih a2
    simp only [holding, known, List.map_cons] at k1 k2 ⊢
    rw [lonely, if_neg c, ups, if_neg c, k1]
    refine ⟨by simp only [siblings_succ, List.dropLast_concat, List.map_cons], fun r => ⟨?_, fun y hy => ?_⟩⟩
    · rw [climb.eq_def]
      simp only [if_neg c, List.map_cons, List.cons_append, (k2 r).1, Option.map_some, siblings_succ g x j k i, List.getLastD_concat, parent_at]
    · rw [beside, if_neg c]
      rcases List.mem_cons.1 hy with rfl | hy
      · simp only [List.lookup_cons_self, List.map_cons, List.cons_append, List.headD_cons, siblings_succ g x j k y, List.getLastD_concat]
      · have n1 : (y == i) = false := by have := a1 y hy; simp; omega
        simp only [List.lookup_cons, n1, List.map_cons, List.cons_append, List.tail_cons]
        exact (k2 r).2 y hy
theorem known_fst (j idx) : (known g x j idx).map Prod.fst = idx := by simp [known, Function.comp_def]
theorem all_levels (turns : List ℕ) : ∀ j (idx : List ℕ), idx.Pairwise (· < ·) → idx ≠ [] → (∀ i ∈ idx, i < 2 ^ turns.length) →
    let s := (known g x j idx, (sent turns.length (holding g x j turns.length idx)).map List.ofFn)
    turns.foldlM (fun s _ => climb (nodeAt g) s.1 s.2) s = some ([(0, .ofFn (valueAt g x (j + turns.length) 0))], []) ∧
    ∀ i ∈ idx, pathOf (nodeAt g) turns.length s i = (siblings g x j turns.length i).map .ofFn := by
  induction turns with
  | nil =>
    intro j idx h0 ne lt
    obtain rfl : idx = [0] := by
      rcases idx with _ | ⟨a, _ | ⟨b, t⟩⟩
      · exact (ne rfl).elim
      · have := lt a (.head _); simp at this; rw [this]
      · have := lt b (.tail _ (.head _)); have := (List.pairwise_cons.1 h0).1 b (.head _); simp at *; omega
    exact ⟨rfl, fun _ _ => rfl⟩
  | cons a turns ih =>
    intro j idx h0 ne lt
    obtain ⟨k1, k2⟩ := level g x j turns.length idx h0
    rw [List.length_cons] at lt ⊢
    dsimp only
    rw [sent, List.map_append, k1]
    obtain ⟨k3, k4⟩ := k2 ((sent turns.length (holding g x (j + 1) turns.length (ups idx))).map List.ofFn)
    obtain ⟨p1, -, p3⟩ := climb_parent _ _ _ (by rwa [known_fst]) _ k3
    rw [known_fst] at p1
    have half (i) (hi : i ∈ idx) : i / 2 ∈ ups idx := by
      rw [← known_fst g x (j + 1) (ups idx)]
      exact List.mem_map_of_mem (p3 _ (List.mem_map_of_mem hi))
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨i1, i2⟩ := ih (j + 1) (ups idx) p1 (List.ne_nil_of_mem (half b hb)) fun i hi => by
      obtain ⟨y, hy, rfl⟩ := (ups_le idx).2.2 i hi
      have := lt y hy; rw [pow_succ] at this; omega
    refine ⟨?_, fun i hi => ?_⟩
    · rw [List.foldlM_cons, k3, show j + (turns.length + 1) = j + 1 + turns.length by ring]; exact i1
    · rw [pathOf, k3, Option.getD_some, i2 _ (half i hi), k4 i hi, siblings_succ, List.map_append]; rfl
theorem fixed_grown (d : ℕ) (x : ℕ → Common.Seed) :
    fixed g (HashTree.grow (fun l r => ora₃ (.node l r)) d x) = .pure (grown (fun l r => g (.node l r)) d x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [HashTree.grow, fixed_bind g _ _ _ (ih _), fixed_bind g _ _ _ (ih _)]; rfl
end

theorem lonely_le (l : List (ℕ × List Common.Seed)) : (lonely l).1.length ≤ l.length ∧ (lonely l).2.length ≤ l.length := by
  fun_induction lonely l with
  | case1 => simp
  | case2 => simp
  | case3 _ _ _ _ _ _ ih => simp only [List.length_cons]; omega
  | case4 _ _ _ _ _ _ ih => simp only [List.length_cons] at ih ⊢; omega
theorem sent_le : ∀ k (l : List (ℕ × List Common.Seed)), (sent k l).length ≤ k * l.length
  | 0, _ => by simp [sent]
  | k + 1, l => by
    have := sent_le k (lonely l).2
    have := Nat.mul_le_mul_left k (lonely_le l).2
    have := (lonely_le l).1
    rw [sent, List.length_append, Nat.succ_mul]; omega
theorem flatMap_len {α β : Type} (l : List α) (f : α → List β) (n : ℕ) (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  simp [List.length_flatMap, h]
/-- The lengths of the message of a proof that shows n positions. -/
theorem message_lengths (π : Glaze.Game.Proof) : let m := messageOf π
    let n := ((List.finRange 8192).filterMap fun p => (π.shown p).map (p.val, ·)).length
    m.root.length = 48 ∧ m.test.length = 20 * 83 ∧ m.later.length = 671 ∧ (m.q1.length = 5 ∧ ∀ q ∈ m.q1, q.length = 174) ∧
    (m.q2.length = 5 ∧ ∀ q ∈ m.q2, q.length = 57) ∧ m.v.length = 6 * 221 ∧ m.vbar.length = 6 * (4 * 27) ∧ m.cols.length = n * (4 * 16) ∧
    m.salts.length = n * 24 ∧ m.nodes.length ≤ 13 * n ∧ ∀ d ∈ m.nodes, d.length = 48 := by
  have rows {a b : ℕ} (f : Fin a → Fin b → Score) : (List.ofFn fun j => List.ofFn (f j)).length = a ∧
      ∀ q ∈ List.ofFn fun j => List.ofFn (f j), q.length = b :=
    ⟨List.length_ofFn, fun q hq => by obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hq; exact List.length_ofFn⟩
  simp only [messageOf]
  refine ⟨List.length_ofFn, flat_length _, by rw [listed, List.length_map, lengths.2], rows _, rows _,
    flat_length _, by rw [cube_eq, flat_length], flatMap_len _ _ _ fun _ => flat_length _,
    flatMap_len _ _ _ fun _ => List.length_ofFn, ?_, fun d hd => ?_⟩
  · exact (List.length_map _).le.trans ((sent_le _ _).trans (by rw [List.length_map]))
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hd; exact List.length_ofFn
theorem flatten_len {α : Type} {x : List (List α)} {n : ℕ} (h : ∀ r ∈ x, r.length = n) : x.flatten.length = x.length * n := by
  rw [List.length_flatten, List.map_congr_left h]; simp
theorem crate_short (π : Glaze.Game.Proof) : (crateBytes π).length < 2 ^ 24 := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := message_lengths π
  have n : ((List.finRange 8192).filterMap fun p => (π.shown p).map (p.val, ·)).length ≤ 8192 :=
    (List.length_filterMap_le _ _).trans List.length_finRange.le
  rw [crateBytes, packed_length]
  generalize messageOf π = m at *
  have c {α : Type} (x : List α) (w : ℕ) (f : α → ℕ) : ((x.map fun y => (w, f y)).map (·.1)).sum = x.length * w := by
    simp [Function.comp_def]
  simp only [wide, fields, List.map_append, List.sum_append, c, flatten_len l4.2, flatten_len l5.2, flatten_len l11, l1, l2, l3, l4.1, l5.1, l6, l7,
    l8, l9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem recovers : Recovers := by
  refine ⟨crate_short, fun Γ g b s d x π leaves T => ?_⟩
  intro t w hT top hn card shows each'
  obtain rfl := pure_same ((fixed_grown g 13 leaves).symm.trans hT)
  let places := (List.finRange 8192).filter (· ∈ w.2)
  have inp : ∀ p, p ∈ places ↔ p ∈ w.2 := fun p => by rw [List.mem_filter, decide_eq_true_iff, and_iff_right (List.mem_finRange p)]
  have nd : places.Nodup := (List.nodup_finRange _).filter _
  have lp : places.length = 27 := by
    rw [← card, ← List.toFinset_card_of_nodup nd]
    exact congrArg _ (Finset.ext fun p => List.mem_toFinset.trans (inp p))
  let col (p : Fin 8192) : Column := (π.shown p).getD default
  have sh (p) : π.shown p = if p ∈ w.2 then some (col p) else none := by
    have := shows p
    cases e : π.shown p with
    | none => rw [e] at this; rw [if_neg fun k => by simpa using this.2 k]
    | some y => rw [e] at this; rw [if_pos (this.1 rfl)]; simp only [col, e, Option.getD_some]
  have opened : ((List.finRange 8192).filterMap fun p => (π.shown p).map (p.val, ·)) = places.map fun p => (p.val, col p) := by
    rw [← List.filterMap_eq_map', List.filterMap_filter]
    exact List.filterMap_congr fun p _ => by rw [sh p]; by_cases k : p ∈ w.2 <;> simp [k]
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := message_lengths π
  rw [opened, List.length_map, lp] at l8 l9 l10
  obtain ⟨n1, n2, -⟩ := numbers192
  have sM : Shaped level192 (messageOf π) := ⟨l1, by rw [l2, n2]; rfl, l3, l4, l5, by rw [l6, n1]; rfl, l7, l8, l9, l10, l11⟩
  have by0 : carriedBy (messageOf π) = { π with shown := fun _ => none } := by
    have row {a n : ℕ} (f : Fin a → Fin n → Score) : (fun (j : Fin a) (r : Fin n) => ((List.ofFn fun j => List.ofFn (f j)).getD j []).getD r 0) = f :=
      funext fun j => funext fun r => by simp
    simp only [carriedBy, messageOf, fix_ofFn, Glaze.Game.Proof.mk.injEq, true_and, and_true]
    refine ⟨funext fun j => funext fun r => flat_getD _ _ _ j.2 r.2 _, funext fun c => ?_,
      Prod.ext (row π.q.1) (row π.q.2),
      Prod.ext (funext fun j => funext fun r => flat_getD _ _ _ j.2 r.2 _) (funext fun i => funext fun k => funext fun u => cube_getD _ _ _ _ i.2 k.2 u.2 _)⟩
    have m := (mem_later c.1).2 c.2
    rw [listed, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact List.idxOf_lt_length_iff.2 m), List.getElem_map, List.getElem_idxOf]
    simp only [spot_of, c.2, dif_pos]
  have at' (n) (h : n < 27) : places.getD n 0 ∈ places := by rw [List.getD_eq_getElem _ _ (lp ▸ h)]; exact List.getElem_mem _
  have listing {α : Type} (f : Fin 8192 → α) : places.map f = List.ofFn fun n : Fin 27 => f (places.getD n 0) :=
    List.ext_getElem (by simp [lp]) fun n k _ => by
      rw [List.getElem_map, List.getElem_ofFn, List.getD_eq_getElem]
  have tops (n) (h : n < 27) : (fun (k : Fin 4) (r : Fin 16) => (messageOf π).cols.getD ((n * 4 + k) * 16 + r) 0) = (col (places.getD n 0)).1 := by
    funext k r
    simp only [messageOf]
    rw [opened, List.flatMap_def, List.map_map, listing]
    exact cube_getD (fun n : Fin 27 => (col (places.getD n 0)).1) n k r h k.2 r.2 0
  have salts (n) (h : n < 27) : fix 24 (part (messageOf π).salts (n * 24) 24) = (col (places.getD n 0)).2.1 := by
    simp only [messageOf]
    rw [opened, List.flatMap_def, List.map_map, listing]
    exact (congrArg _ (part_flat (fun n : Fin 27 => (col (places.getD n 0)).2.1) n h)).trans (fix_ofFn _)
  have mine (p) (h : p ∈ places) := each' p (col p) (by rw [sh, if_pos ((inp p).1 h)]; rfl)
  have path (p : Fin 8192) : (grown (fun l r => g (.node l r)) 13 leaves).path 13 p = siblings g leaves 0 13 p := by
    rw [← List.reverse_inj, grown_path _ 13 leaves p p.2, siblings, List.reverse_reverse]; simp only [valueAt, Nat.zero_add]
  have nodes : (messageOf π).nodes = (sent 13 (holding g leaves 0 13 (places.map Fin.val))).map List.ofFn := by
    simp only [messageOf]
    rw [opened, List.map_map, holding, List.map_map]
    exact congrArg (fun l => (sent 13 l).map _) (List.map_congr_left fun p hp => Prod.ext rfl ((mine p hp).1.trans (path p)))
  obtain ⟨u1, u2⟩ := all_levels g leaves (List.range 13) 0 (places.map Fin.val)
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).filter _)) (by rw [ne_eq, List.map_eq_nil_iff, ← List.length_eq_zero_iff, lp]; decide)
    fun i hi => by obtain ⟨p, -, rfl⟩ := List.mem_map.1 hi; rw [List.length_range]; exact p.2
  have up := fixed_rising g (List.range 13) (known g leaves 0 (places.map Fin.val), (messageOf π).nodes)
  rw [List.length_range] at u1 u2 up
  rw [← nodes] at u1 u2
  rw [u1, Option.map_some] at up
  have kn : known g leaves 0 (places.map Fin.val) = List.ofFn fun n : Fin 27 => ((places.getD n 0).val, List.ofFn (leaves (places.getD n 0))) := by
    rw [known, List.map_map, listing]; rfl
  have leafs (n : Fin 27) : g (.leaf b (places.getD n 0) (Glaze.Game.leafValues (g (.degree b π.root)) π.test (g (.points t π.q)) π.v
      (places.getD n 0) fun k r => (messageOf π).cols.getD ((n * 4 + k) * 16 + r) 0) (fix 24 (part (messageOf π).salts (n * 24) 24))) =
      leaves (places.getD n 0) := by rw [tops n n.2, salts n n.2]; exact (mine _ (at' n n.2)).2
  rw [rebuilt, crateBytes, decode_packed sM hn, Option.elim_some, by0, fixed_ora, fixed_ora, fixed_ora, if_neg (not_not.2 lp)]
  refine (fixed_bind g _ _ _ (fixed_each g 27 _ (fun n => leaves (places.getD n 0)) fun n => ?_)).trans ?_
  · exact congrArg PMF.pure (leafs n)
  rw [← kn, fixed_bind g _ _ _ up]
  refine congrArg PMF.pure ?_
  have root : List.ofFn (valueAt g leaves (0 + 13) 0) = (messageOf π).root := congrArg _ ((grown_top _ 13 leaves).symm.trans top)
  rw [Option.bind_some, root, if_pos rfl]
  refine congrArg (fun f => some { π with shown := f }) (funext fun p => ?_)
  show (if p ∈ places then _ else _) = _
  rw [sh p]
  by_cases c : p ∈ places
  · have k : places.idxOf p < 27 := lp ▸ List.idxOf_lt_length_iff.2 c
    have back : places.getD (places.idxOf p) 0 = p := by rw [List.getD_eq_getElem _ _ (lp ▸ k), List.getElem_idxOf]
    rw [if_pos c, if_pos ((inp p).1 c)]
    have e1 := tops _ k
    have e2 := salts _ k
    have e3 : (pathOf (nodeAt g) 13 (known g leaves 0 (places.map Fin.val), (messageOf π).nodes) p).map (fix 48) = (col p).2.2 := by
      rw [u2 _ (List.mem_map_of_mem c), List.map_map, (mine p c).1, path, List.map_congr_left (f := fix 48 ∘ List.ofFn) (g := id) fun y _ => fix_ofFn y, List.map_id]
    rw [back] at e1 e2
    dsimp only
    rw [e1, e2, e3]
  · rw [if_neg c, if_neg fun k => c ((inp p).2 k)]

end Refine.Glaze.Argument
