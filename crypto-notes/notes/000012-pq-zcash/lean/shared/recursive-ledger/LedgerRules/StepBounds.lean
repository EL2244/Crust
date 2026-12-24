import BlakeMatrices.Block
import LedgerRules.CompletenessAssignment
import CellSpec.HighRowDump
import LedgerRules.LaneCallLimit
import LedgerRules.LaneNetworkRun
import LedgerRules.AppendOnlyTree
import LedgerRules.QuadHistorySlot
import LedgerRules.SpanWideChildren
import RecursiveNode.GateRelations
import RecursiveVerifier.PlainHashLayer
import RecursiveGate.RootCheckExec
/-! The counts on which the recursive design's validator, relations and mechanical checks recurse do not run out, or running out refuses. -/
namespace StepBounds
open LedgerRules LedgerRules.ChainCircuits CompiledCircuits
theorem settle {α} {T : Nat → α} {a} (s : ∀ h, a ≤ h → T (h + 1) = T h) {h} (l : a ≤ h) : T h = T a := by
  induction l with
  | refl => rfl
  | step l ih => exact (s _ l).trans ih
theorem pow_le {a h} (l : a ≤ h) : 2 ^ a ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) l

/-! Heights of hash trees: from a height that holds the input on, all heights give one result. -/
theorem words_tree {a h t r xs} (f : xs.length ≤ 32 * 2 ^ a) (l : a ≤ h) : ByteBridge.tree h t r xs = ByteBridge.tree a t r xs :=
  settle (T := (ByteBridge.tree · t r xs)) (fun h l => by have := pow_le l; rw [ByteBridge.tree, if_pos (by omega)]) l
theorem words_hash (xs) {h} (l : xs.length.log2 ≤ h) : ByteBridge.tree h 0 8 xs = ByteBridge.hash xs :=
  words_tree (by have := @Nat.lt_log2_self xs.length; omega) l
theorem bytes_tree {k fl b a h t lim} (f : lim ≤ 1024 * (t + 2 ^ a)) (l : a ≤ h) : BackendDecider.tree k fl b h t lim = BackendDecider.tree k fl b a t lim :=
  settle (T := (BackendDecider.tree k fl b · t lim)) (fun h l => by have := pow_le l; rw [BackendDecider.tree, if_pos (by omega)]) l
theorem bytes_xof (k fl) (b : ByteArray) {h} (l : (b.size / 1024).log2.succ ≤ h) :
    BackendDecider.tree k fl b h 0 b.size = BackendDecider.tree k fl b (b.size / 1024).log2.succ 0 b.size :=
  bytes_tree (by have := @Nat.lt_log2_self (b.size / 1024); rw [Nat.succ_eq_add_one]; omega) l
theorem keyed_tree {c k m a h x n f} (u : n ≤ 2 ^ a) (l : a ≤ h) : RecursiveGate.tr c k m h x n f = RecursiveGate.tr c k m a x n f :=
  settle (T := (RecursiveGate.tr c k m · x n f)) (fun h l => by have := pow_le l; rw [RecursiveGate.tr, if_pos (by omega)]) l
/-- Messages of the verifiers have at most 2,048 words (the type Wi; the tests Top and msgOk). -/
theorem keyed_top (c k) {m : List TowerField.K} (u : m.length ≤ 2048) {h} (l : 4 ≤ h) : RecursiveGate.tr c k m h 0 ((m.length + 127) / 128) true = RecursiveGate.top c k m :=
  keyed_tree (by omega) l
theorem text_parents {o ky v h x n f} (u : n ≤ 16) (l : 4 ≤ h) : RecursiveVerifier.NodeText.WideChildren.parP o ky v h x n f = RecursiveVerifier.NodeText.WideChildren.parP o ky v 4 x n f :=
  settle (T := (RecursiveVerifier.NodeText.WideChildren.parP o ky v · x n f)) (fun h l => by have := pow_le l; rw [RecursiveVerifier.NodeText.WideChildren.parP, if_pos (by omega)]) l
theorem model_parents {key h rt xs} (u : xs.length ≤ 16) (l : 4 ≤ h) : BackendDecider.WideChildrenModel.parG key h rt xs = BackendDecider.WideChildrenModel.parG key 4 rt xs :=
  settle (T := (BackendDecider.WideChildrenModel.parG key · rt xs)) (fun h l => by have := pow_le l; rw [BackendDecider.WideChildrenModel.parG, if_pos (by omega)]) l

/-! Merkle trees of a given depth: every leaf lies under the root when the list fits. -/
section
variable {W : Type} [DecidableEq W] (o : Ops W) (t : Nat)
inductive Under (nd : W → W → W) (x : W) : W → Prop
  | here : Under nd x x
  | left {a} (b) : Under nd x a → Under nd x (nd a b)
  | right (a) {b} : Under nd x b → Under nd x (nd a b)
theorem halves {α} {l : List α} {d x} (f : l.length ≤ 2 ^ (d + 1)) (m : x ∈ l) :
    (x ∈ l.take (2 ^ d) ∨ x ∈ l.drop (2 ^ d)) ∧ (l.take (2 ^ d)).length ≤ 2 ^ d ∧ (l.drop (2 ^ d)).length ≤ 2 ^ d :=
  ⟨List.mem_append.1 (by rwa [List.take_append_drop]), List.length_take_le .., by rw [List.length_drop]; omega⟩
theorem root_under : ∀ d (l : List W) x, l.length ≤ 2 ^ d → x ∈ l → Under (fun a b => o.H t [a, b]) x (root o t d l)
  | 0, [_], _, _, m => by cases List.mem_singleton.1 m; exact .here
  | 0, _ :: _ :: _, _, f, _ => by simp at f
  | d + 1, a :: l, x, f, m => by
    have ⟨u, p, q⟩ := halves f m
    rw [root]; exact u.elim (.left _ <| root_under d _ x p ·) (.right _ <| root_under d _ x q ·); nofun
theorem append_under (nd : W → W → W) (z) : ∀ d (l : List W) x, l.length ≤ 2 ^ d → x ∈ l → Under nd x (AppendTrees.root nd z d l)
  | 0, [_], _, _, m => by cases List.mem_singleton.1 m; exact .here
  | 0, _ :: _ :: _, _, f, _ => by simp at f
  | d + 1, a :: l, x, f, m => by
    have ⟨u, p, q⟩ := halves f m
    rw [AppendTrees.root]; exact u.elim (.left _ <| append_under nd z d _ x p ·) (.right _ <| append_under nd z d _ x q ·)
theorem least_fits (n : Nat) : n ≤ 2 ^ (2 * n - 1).log2 := by have := @Nat.lt_log2_self (2 * n - 1); omega
theorem tree_under {l : List W} {x} (m : x ∈ l) : Under (fun a b => o.H t [a, b]) x (tree o t l) := root_under o t _ l x (least_fits _) m
/-- The four top nodes of an epoch tree span all its leaves. -/
theorem epoch_fits (ks : List W) : ks.length / 3 < 4 * 4 ^ depQuad ks := by
  have := @Nat.lt_log2_self (ks.length / 3)
  have : 2 ^ ((ks.length / 3).log2 + 1) ≤ 2 ^ (2 * (depQuad ks + 1)) := pow_le (by unfold depQuad; omega)
  rw [Nat.pow_mul, Nat.pow_succ (m := depQuad ks), show 2 ^ 2 = 4 from rfl] at this; omega

/-! Counts that follow the length of a list. -/
open RecursiveRows in
theorem level_le (dup d) : ∀ (l : List W) j, 2 * (level o dup d l j).1.length ≤ l.length + 1
  | a :: b :: r, j => by have := level_le dup d r j.tail; simp only [level, List.length_cons]; omega
  | [a], j => by unfold level; split <;> simp
  | [], _ => by simp [level]
open RecursiveRows in
theorem join_tree (dup d) : ∀ n m (l : List W) j, l.length ≤ n + 1 → l.length ≤ m + 1 → RecursiveRows.tree o dup d n l j = RecursiveRows.tree o dup d m l j
  | n, m, [], _, _, _ | n, m, [_], _, _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _ :: _, _, f, _ | _ + 1, 0, _ :: _ :: _, _, _, f => by simp at f
  | n + 1, m + 1, a :: b :: r, j, f, g => by
    have := level_le o dup d (a :: b :: r) j
    simp only [List.length_cons] at f g this
    simp only [RecursiveRows.tree]; rw [join_tree dup d n m _ _ (by omega) (by omega)]
omit [DecidableEq W] in
theorem cut_lists (c) : ∀ n m (l : List W), l.length ≤ n → l.length ≤ m → RecursiveRows.chunks c n l = RecursiveRows.chunks c m l
  | n, m, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, f, _ | _ + 1, 0, _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: l, f, g => by
    simp only [List.length_cons] at f g
    simp only [RecursiveRows.chunks]; rw [cut_lists c n m _ (by simp; omega) (by simp; omega)]
end
section
open RecursiveRows.RecursiveSoundness
variable {W N B : Type} (A : Alg W N B)
theorem levA_le : ∀ (l : List W) j, 2 * (levA A l j).1.length ≤ l.length + 1
  | a :: b :: r, j => by have := levA_le r j.tail; simp only [levA, List.length_cons]; omega
  | [a], j => by simp [levA]
  | [], _ => by simp [levA]
theorem gate_tree : ∀ n m (l : List W) j, l.length ≤ n + 1 → l.length ≤ m + 1 → treeA A n l j = treeA A m l j
  | n, m, [], _, _, _ | n, m, [_], _, _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _ :: _, _, f, _ | _ + 1, 0, _ :: _ :: _, _, _, f => by simp at f
  | n + 1, m + 1, a :: b :: r, j, f, g => by
    have := levA_le A (a :: b :: r) j
    simp only [List.length_cons] at f g this
    simp only [treeA]; exact gate_tree n m _ _ (by omega) (by omega)
end
open RecursiveGate.RootCheck in
theorem bundles_count : ∀ n m (s : List UInt8), s.length ≤ n → s.length ≤ m → bundles n s = bundles m s
  | n, m, [], _, _ => by cases n <;> cases m <;> rfl
  | n, m, [_], _, _ | n, m, [_, _], _, _ | n, m, [_, _, _], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _ :: _ :: _ :: _, f, _ | _ + 1, 0, _ :: _ :: _ :: _ :: _, _, f => by simp at f
  | n + 1, m + 1, a :: b :: c :: d :: r, f, g => by
    simp only [List.length_cons] at f g
    simp only [bundles]; rw [bundles_count n m _ (by simp; omega) (by simp; omega)]
theorem merge_count : ∀ n m (a b : Kv), a.length + b.length ≤ n → a.length + b.length ≤ m → addF n a b = addF m a b
  | n, m, [], _, _, _ => by cases n <;> cases m <;> rfl
  | n, m, _ :: _, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _ :: _, _ :: _, f, _ | _ + 1, 0, _ :: _, _ :: _, _, f => by simp at f
  | n + 1, m + 1, x :: a, y :: b, f, g => by
    simp only [List.length_cons] at f g
    simp only [addF]
    rw [merge_count n m a b (by omega) (by omega), merge_count n m a (y :: b) (by simp; omega) (by simp; omega), merge_count n m (x :: a) b (by simp; omega) (by simp; omega)]
theorem rows_count (b : ByteArray) : ∀ n m o a, b.size / 8 ≤ o + n → b.size / 8 ≤ o + m → rowsF b n o a = rowsF b m o a
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, _, _, f, _ => by simp only [rowsF]; rw [if_pos (by omega)]
  | _ + 1, 0, _, _, _, f => by simp only [rowsF]; rw [if_pos (by omega)]
  | n + 1, m + 1, _, _, f, g => by simp only [rowsF]; rw [rows_count b n m _ _ (by omega) (by omega)]
/-- Cutting the number of rows at the size of the file changes nothing, wherever the rows begin. -/
theorem rows_cut (b : ByteArray) (n o a) : rowsF b (min n (b.size / 8)) o a = rowsF b n o a := by
  rcases Nat.le_total n (b.size / 8) with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h]; exact rows_count b _ _ _ _ (by omega) (by omega)

/-! The transparent pool. -/
section
variable {W E : Type} [DecidableEq W] (P : Lane.Par W E)
theorem pick_len {α q} {l : List α} {y} (h : Lane.pick q l = some y) : y.2.length + 1 = l.length := (Lane.pick_perm h).length_eq
theorem ready_count : ∀ n m s l, l.length ≤ n → l.length ≤ m → Lane.ready P n s l = Lane.ready P m s l
  | n, m, _, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _, _ :: _, f, _ | _ + 1, 0, _, _ :: _, _, f => by simp at f
  | n + 1, m + 1, s, a :: l, f, g => by
    simp only [Lane.ready]
    refine Option.bind_congr fun y h => Option.bind_congr fun s' _ => ?_
    have := pick_len h; rw [ready_count n m s' _ (by omega) (by omega)]
theorem ready_calls : ∀ n m s l, l.length ≤ n → l.length ≤ m → Lane.cReady P n s l = Lane.cReady P m s l
  | n, m, _, [], _, _ => by cases n <;> cases m <;> rfl
  | 0, _, _, _ :: _, f, _ | _ + 1, 0, _, _ :: _, _, f => by simp at f
  | n + 1, m + 1, s, a :: l, f, g => by
    simp only [Lane.cReady]
    cases h : Lane.pick (fun x => x.ins.all fun i => s.U.any (·.id = i.id)) (a :: l) with
    | none => rfl
    | some y =>
      have := pick_len h
      have e : (fun s' => Lane.cReady P n s' y.2) = fun s' => Lane.cReady P m s' y.2 := funext fun s' => ready_calls n m s' _ (by omega) (by omega)
      simp only [Lane.th, Option.toList_some, List.flatMap_cons, List.flatMap_nil, e]
end
open TransparentLane in
/-- The tree on ids ends if the hash answers on words of 256 bits, the entries consist of such words, and the ids differ in their low d bits. -/
theorem pool_tree {W E} (c : Cf W E) (t : ∀ i (l : List Nat), (∀ x ∈ l, x < 2 ^ 256) → ∃ y < 2 ^ 256, c.P.h i l = some y) :
    ∀ d (l : List (Lane.Ent Nat)), (∀ e ∈ l, ∀ x ∈ [e.id, e.v, e.d, e.w, e.ht, e.cb.toNat], x < 2 ^ 256) → (l.map (·.id % 2 ^ d)).Nodup → ∃ y < 2 ^ 256, tr c d l = some y
  | d, [], _, _ => by cases d <;> exact t 0 [] nofun
  | d, [e], f, _ => by cases d <;> exact t 17 _ (f e (.head _))
  | 0, _ :: _ :: _, _, n => by simp [Nat.mod_one] at n
  | d + 1, a :: b :: l, f, n => by
    have k : ∀ (p : Lane.Ent Nat → Bool) v, (∀ e, p e → e.id.testBit d = v) → (((a :: b :: l).filter p).map (·.id % 2 ^ d)).Nodup := fun p v h => by
      rw [List.Nodup, List.pairwise_map] at n ⊢
      refine (List.pairwise_filter.2 (n.imp fun {x y} u p q e => u ?_))
      rw [Nat.mod_pow_succ, Nat.mod_pow_succ, e, ← Nat.toNat_testBit, ← Nat.toNat_testBit, h x p, h y q]
    obtain ⟨x, p, u⟩ := pool_tree c t d _ (fun e m => f e (List.mem_filter.1 m).1) (k (!·.id.testBit d) false (by simp))
    obtain ⟨y, q, v⟩ := pool_tree c t d _ (fun e m => f e (List.mem_filter.1 m).1) (k (·.id.testBit d) true (by simp))
    rw [tr, u, v]; exacts [t 0 [x, y] (List.forall_mem_cons.2 ⟨p, List.forall_mem_singleton.2 q⟩), nofun, nofun]
open TransparentLane in
/-- The network's own pool: with distinct ids, the 256 levels suffice. -/
theorem pool_net (net sub must) {l : List (Lane.Ent Nat)} (f : ∀ e ∈ l, ∀ x ∈ [e.id, e.v, e.d, e.w, e.ht, e.cb.toNat], x < 2 ^ 256) (n : (l.map (·.id)).Nodup) :
    (tr (cfNet net sub must) 256 l).isSome := by
  have e : l.map (·.id % 2 ^ 256) = l.map (·.id) := List.map_congr_left fun e m => Nat.mod_eq_of_lt (f e m _ (.head _))
  obtain ⟨_, _, u⟩ := pool_tree (cfNet net sub must) (fun i l h => ⟨_, W4.toNat_lt _, if_pos (by simpa using h)⟩) 256 l f (e ▸ n)
  rw [u]; rfl
open TransparentLane in
/-- A block after which either tree gives none is refused. -/
theorem pool_refuses {W E} [DecidableEq W] {o : Ops W} {c : Cf W E} (on : c.off = 0) {s n lb hs ms t} (h : block o c s n lb hs ms = .ok t) :
    (tr c 256 t.U).isSome ∧ (tr c 256 (t.seen.map kept)).isSome := by
  obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨-, h⟩ := need_ok on h; obtain ⟨-, h⟩ := need_ok on h; obtain ⟨-, h⟩ := need_ok on h
  obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨-, h⟩ := need_ok on h; obtain ⟨-, h⟩ := need_ok on h; obtain ⟨-, h⟩ := need_ok on h
  obtain ⟨a, h⟩ := need_ok on h; cases h
  simp only [Bool.and_eq_true, beq_iff_eq, stDig, Option.bind_eq_some_iff] at a
  obtain ⟨-, _, u, _, v, -⟩ := a; rw [u, v]; exact ⟨rfl, rfl⟩

/-! Substitution in the completeness test: any count keeps the value (CompiledCircuits.ev_red), and a count that left nothing to substitute is as good as any larger one. -/
theorem red_settled (σ : Sg) : ∀ n m x, (red σ n x).any (σ.contains ·.1) = false → n ≤ m → red σ m x = red σ n x
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, x, h, _ => by rw [red] at h; rw [red, red, if_neg (by simp [h])]
  | n + 1, m + 1, x, h, l => by
    rw [red] at h; rw [red, red]
    split
    · next c => rw [if_pos c] at h; exact red_settled σ n m _ h (by omega)
    · rfl
theorem red_value {w σ} (h : SgOk w σ) (n m x) : ev w (red σ n x) = ev w (red σ m x) := (ev_red h n x).trans (ev_red h m x).symm

/-! Rows of the bit matrices. -/
theorem digits : ∀ n m x, x < 65536 ^ n → n ≤ m → Bits.dec m x = Bits.dec n x
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, x, h, _ => by rw [show x = 0 by omega]; rfl
  | n + 1, m + 1, x, h, l => by
    rw [Bits.dec, Bits.dec, digits n m _ (by rw [Nat.pow_succ] at h; omega) (by omega)]
theorem matrices : ∀ M ∈ [Dump.A, Dump.B, Dump.C, UpperBlocks.A, UpperBlocks.B, UpperBlocks.C], ∀ r ∈ M, ∀ x ∈ r, x < 65536 ^ 128 := by decide +kernel
/-- 128 digits hold every row of the six matrices. -/
theorem matrix_digits {n} (l : 128 ≤ n) : ∀ M ∈ [Dump.A, Dump.B, Dump.C, UpperBlocks.A, UpperBlocks.B, UpperBlocks.C], ∀ r ∈ M, ∀ x ∈ r, Bits.dec n x = Bits.dec 128 x :=
  fun M a r b x c => digits 128 n x (matrices M a r b x c) l
#print axioms pool_net
#print axioms pool_refuses
#print axioms words_hash
#print axioms bytes_xof
#print axioms keyed_top
#print axioms text_parents
#print axioms model_parents
#print axioms tree_under
#print axioms append_under
#print axioms epoch_fits
#print axioms join_tree
#print axioms cut_lists
#print axioms gate_tree
#print axioms bundles_count
#print axioms merge_count
#print axioms rows_cut
#print axioms ready_count
#print axioms ready_calls
#print axioms pool_tree
#print axioms red_settled
#print axioms red_value
#print axioms matrix_digits
end StepBounds
