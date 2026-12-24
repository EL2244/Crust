import Gyre.Async.Quantum.Proof.Hashed.DoomChain
import Gyre.Async.Quantum.Proof.Hashed.Opens
open Gyre.Async.Game Common
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
noncomputable section
namespace Gyre.Async.Hashed.Doom
open Gyre.Async.Arith Gyre.Async Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
open Gyre.Async.Hashed.Opening (Tabled below_succ below_mono find_mem find_head find_eq find_mono getD_take getD_drop)
open Gyre.Async.Dealing (members_bounds members_nodup)
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {h : In (V L) → Ans L} {D D' : Db L} {B : Base L}
  {s : Sd L} {i l : ℕ} {Hd : Header ℕ (V L)}

theorem nodes_in (hf : Tabled h D) : ∀ (k d) (ds : List ℕ), (∀ n < 2 ^ k, below D k d n = some (ds.getD n 0)) →
    ∀ y ∈ nodePts p h k ds, (y, h y) ∈ D
  | 0, _, _, _ => by simp [nodePts]
  | k + 1, d, ds, e => by
    obtain ⟨l, r, h1, -⟩ := below_succ.1 (e 0 (by positivity))
    have sub n (hn : n < 2 ^ (k + 1)) : (if n < 2 ^ k then below D k l n else below D k r (n - 2 ^ k)) = some (ds.getD n 0) := by
      obtain ⟨l', r', h2, h3⟩ := below_succ.1 (e n hn)
      cases h1.symm.trans h2
      exact h3
    have a1 : ∀ n < 2 ^ k, below D k l n = some ((ds.take (2 ^ k)).getD n 0) := fun n hn => by
      have := sub n (by rw [pow_succ]; omega)
      rwa [if_pos hn, ← getD_take ds hn] at this
    have a2 : ∀ n < 2 ^ k, below D k r n = some ((ds.drop (2 ^ k)).getD n 0) := fun n hn => by
      have := sub (2 ^ k + n) (by rw [pow_succ]; omega)
      rwa [if_neg (by omega), Nat.add_sub_cancel_left, ← getD_drop] at this
    intro y hy
    simp only [nodePts, List.mem_append, List.mem_singleton] at hy
    rcases hy with (hy | hy) | rfl
    · exact nodes_in hf k l _ a1 y hy
    · exact nodes_in hf k r _ a2 y hy
    · rw [Opening.below_tree hf k l _ a1, Opening.below_tree hf k r _ a2]
      obtain ⟨v, h2, -⟩ := find_mem h1
      exact (show v = h _ from hf _ h2) ▸ h2
theorem nodes_len : ∀ (k) (ds : List ℕ), (nodePts p h k ds).length + 1 = 2 ^ k
  | 0, _ => rfl
  | k + 1, ds => by
    have a := nodes_len k (ds.take (2 ^ k))
    have b := nodes_len k (ds.drop (2 ^ k))
    simp only [nodePts, List.length_append, List.length_singleton, pow_succ]
    omega
theorem nodes_form : ∀ (k) (ds : List ℕ), ∀ y ∈ nodePts p h k ds, ∃ l r, y = .node l r
  | 0, _ => by simp [nodePts]
  | k + 1, ds => fun y hy => by
    simp only [nodePts, List.mem_append, List.mem_singleton] at hy
    exact hy.elim (·.elim (nodes_form k _ y) (nodes_form k _ y)) fun e => ⟨_, _, e⟩
def Named (p : Game.Setup L) (h : In (V L) → Ans L) (k : ℕ) (ds : List ℕ) (y : In (V L)) (v : ℕ) : Prop :=
  v = tree (digs p h h) k ds ∨ ∃ b ∈ nodePts p h k ds, b ≠ y ∧ v ∈ names b
theorem Named.up {k ds y v} (top : In.node (tree (digs p h h) k (ds.take (2 ^ k))) (tree (digs p h h) k (ds.drop (2 ^ k))) ≠ y)
    (e : Named p h k (ds.take (2 ^ k)) y v ∨ Named p h k (ds.drop (2 ^ k)) y v) : Named p h (k + 1) ds y v := by
  rcases e with (rfl | ⟨b, h1, h2⟩) | rfl | ⟨b, h1, h2⟩
  · exact .inr ⟨_, by simp [nodePts], top, by simp [names]⟩
  · exact .inr ⟨b, by simp [nodePts, h1], h2⟩
  · exact .inr ⟨_, by simp [nodePts], top, by simp [names]⟩
  · exact .inr ⟨b, by simp [nodePts, h1], h2⟩
theorem nodes_named : ∀ (k) (ds : List ℕ), ∀ y ∈ nodePts p h k ds, Named p h k ds y (h y).1
  | 0, _ => by simp [nodePts]
  | k + 1, ds => fun y hy => by
    by_cases top : In.node (tree (digs p h h) k (ds.take (2 ^ k))) (tree (digs p h h) k (ds.drop (2 ^ k))) = y
    · exact .inl (top ▸ rfl)
    simp only [nodePts, List.mem_append, List.mem_singleton] at hy
    exact Named.up top ((hy.resolve_right fun e => top e.symm).imp (nodes_named k _ y) (nodes_named k _ y))
theorem leaf_named (lf : Leaf ℕ (V L)) (u : ℕ) : ∀ (k) (ds : List ℕ), ∀ n < 2 ^ k, Named p h k ds (.leaf lf u) (ds.getD n 0)
  | 0, ds, n, hn => by
    obtain rfl : n = 0 := by simpa using hn
    exact .inl (by cases ds <;> rfl)
  | k + 1, ds, n, hn => by
    refine Named.up (by simp) ?_
    by_cases e : n < 2 ^ k
    · exact .inl (getD_take ds e ▸ leaf_named lf u k _ n e)
    · have := leaf_named lf u k (ds.drop (2 ^ k)) (n - 2 ^ k) (by rw [pow_succ] at hn; omega)
      rw [getD_drop, Nat.add_sub_cancel' (not_lt.1 e)] at this
      exact .inr this
def Grove (h : In (V L) → Ans L) (D : Db L) (R : List ℕ) (T : List (In (V L))) : Prop :=
  ∀ y ∈ T, (y, h y) ∈ D ∧ part y = none ∧ (((h y).1 : ℕ) ∈ R ∨ ∃ b ∈ T, b ≠ y ∧ ((h y).1 : ℕ) ∈ names b)
theorem lg_le {m : ℕ} (e : m ≤ 128) : Plan.lg m ≤ 7 := by
  unfold Plan.lg
  split_ifs
  · omega
  · have : Nat.log2 (m - 1) < 7 := (Nat.log2_lt (by omega)).2 (by omega)
    omega
theorem find_in (hf : Tabled h D) {d x} (e : find D d = some x) : (x, h x) ∈ D := by
  obtain ⟨v, h2, -⟩ := find_mem e
  exact (show v = h _ from hf _ h2) ▸ h2
theorem find_keep (hf : Tabled h D) (hD : Apart D) (hs : D' ⊆ D) {d x} (e : find D d = some x) (m : (x, h x) ∈ D') :
    find D' d = some x := find_head hf e ▸ find_eq (hD.mono hs).heads m
theorem Grove.top {R R' T y} (g : Grove h D R' T) (m : (y, h y) ∈ D) (hp : part y = none) (hR : ((h y).1 : ℕ) ∈ R)
    (hn : ∀ d ∈ R', d ∈ names y) : Grove h D R (y :: T) := fun x hx => by
  by_cases e : y = x
  · exact e ▸ ⟨m, hp, .inl hR⟩
  obtain ⟨a1, a2, a3⟩ := g x ((List.mem_cons.1 hx).resolve_left (Ne.symm e))
  exact ⟨a1, a2, .inr (a3.elim (fun k => ⟨y, List.mem_cons_self, e, hn _ k⟩) fun ⟨b, b1, b2⟩ => ⟨b, List.mem_cons_of_mem _ b1, b2⟩)⟩
theorem Grove.low {R T y} (g : Grove h D R T) (m : (y, h y) ∈ D) (hp : part y = none)
    (hn : ((h y).1 : ℕ) ∈ R ∨ ∃ b ∈ T, b ≠ y ∧ ((h y).1 : ℕ) ∈ names b) : Grove h D R (y :: T) := fun x hx => by
  obtain ⟨a1, a2, a3⟩ : (x, h x) ∈ D ∧ part x = none ∧ (((h x).1 : ℕ) ∈ R ∨ ∃ b ∈ T, b ≠ x ∧ ((h x).1 : ℕ) ∈ names b) :=
    (List.mem_cons.1 hx).elim (fun e => e ▸ ⟨m, hp, hn⟩) (g x)
  exact ⟨a1, a2, a3.imp_right fun ⟨b, b1, b2⟩ => ⟨b, List.mem_cons_of_mem _ b1, b2⟩⟩
theorem Grove.append {R R' R'' T T'} (g : Grove h D R T) (g' : Grove h D R' T') (k : R ⊆ R'') (k' : R' ⊆ R'') :
    Grove h D R'' (T ++ T') := fun y hy => (List.mem_append.1 hy).elim
  (fun a => ⟨(g y a).1, (g y a).2.1, (g y a).2.2.imp (@k _) fun ⟨b, a1, a2⟩ => ⟨b, List.mem_append_left _ a1, a2⟩⟩)
  fun a => ⟨(g' y a).1, (g' y a).2.1, (g' y a).2.2.imp (@k' _) fun ⟨b, a1, a2⟩ => ⟨b, List.mem_append_right _ a1, a2⟩⟩
theorem below_path (hf : Tabled h D) (hD : Apart D) : ∀ (k d n a), below D k d n = some a → ∃ T, T.length ≤ k ∧ Grove h D [d] T ∧
    (∀ y, (∀ l r, y ≠ .node l r) → a ∈ [d] ∨ ∃ b ∈ T, b ≠ y ∧ a ∈ names b) ∧
    ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → below D' k d n = some a
  | 0, d, n, a, e => ⟨[], le_rfl, fun _ k => (nomatch k), fun _ _ => .inl (by cases e; simp), fun _ _ _ => e⟩
  | k + 1, d, n, a, e => by
    obtain ⟨l, r, h1, h2⟩ := below_succ.1 e
    obtain ⟨d', n', hd, h3, h4⟩ : ∃ d' n', d' ∈ names (In.node l r : In (V L)) ∧ below D k d' n' = some a ∧
        ∀ D' : Db L, (if n < 2 ^ k then below D' k l n else below D' k r (n - 2 ^ k)) = below D' k d' n' := by
      split_ifs at h2 ⊢
      exacts [⟨l, n, by simp [names], h2, fun _ => rfl⟩, ⟨r, _, by simp [names], h2, fun _ => rfl⟩]
    obtain ⟨T, t1, t2, t3, t4⟩ := below_path hf hD k d' n' a h3
    refine ⟨.node l r :: T, Nat.succ_le_succ t1, t2.top (find_in hf h1) rfl (by simp [find_head hf h1]) (by simpa using hd),
      fun y hy => .inr ((t3 y hy).elim (fun k => ⟨_, List.mem_cons_self, (hy _ _).symm, List.mem_singleton.1 k ▸ hd⟩)
        fun ⟨b, b1, b2⟩ => ⟨b, List.mem_cons_of_mem _ b1, b2⟩), fun D' hs hT => below_succ.2 ⟨l, r,
      find_keep hf hD hs h1 (hT _ List.mem_cons_self), (h4 D').trans (t4 D' hs fun y k => hT y (List.mem_cons_of_mem _ k))⟩⟩

variable {z w lf : Leaf ℕ (V L)} {j k d : ℕ}
theorem halves_iff {y} : halves D z = some y ↔ find D (z.h - 130) = some (.node y.1 y.2) := by
  rw [halves, Option.bind_eq_some_iff]
  refine ⟨fun ⟨x, h1, h2⟩ => ?_, fun e => ⟨_, e, rfl⟩⟩
  cases x <;> cases h2
  exact h1
theorem leafIn_iff {y} : leafIn D z j = some y ↔ y.1 = ⟨z.sid, z.b, z.i, z.l, j, y.1.part, []⟩ ∧ ∃ t u a,
    find D (z.h - 130) = some (.node t u) ∧ below D (Plan.lg z.sid.m) t (z.sid.members.idxOf j) = some a ∧
      find D a = some (.leaf y.1 y.2) := by
  simp only [leafIn, Option.bind_eq_some_iff, halves_iff]
  refine ⟨fun ⟨x, ⟨a, ⟨u, h1, h2⟩, h3⟩, h4⟩ => ?_, fun ⟨e, t, u, a, h1, h2, h3⟩ => ⟨_, ⟨a, ⟨(t, u), h1, h2⟩, h3⟩, if_pos e⟩⟩
  cases x <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h4
  obtain ⟨h4, rfl⟩ := h4
  exact ⟨h4, _, _, _, h1, h2, h3⟩
theorem keyIn_iff : keyIn D z = some w ↔ w = keyLeaf z.sid z.b z.i z.l w.part ∧ ∃ t u,
    find D (z.h - 130) = some (.node t u) ∧ find D u = some (.leaf w 0) := by
  simp only [keyIn, Option.bind_eq_some_iff, halves_iff]
  refine ⟨fun ⟨x, ⟨u, h1, h2⟩, h4⟩ => ?_, fun ⟨e, t, u, h1, h2⟩ => ⟨_, ⟨(t, u), h1, h2⟩, if_pos ⟨e, rfl⟩⟩⟩
  cases x <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h4
  obtain ⟨⟨h4, rfl⟩, rfl⟩ := h4
  exact ⟨h4, _, _, h1, h2⟩
theorem sliceIn_iff {xs} : sliceIn D z d = some xs ↔ xs.length < 2 ^ 30 ∧ find D d = some (.list { z with part := 0, frag := xs }) := by
  rw [sliceIn, Option.bind_eq_some_iff]
  refine ⟨fun ⟨x, h1, h2⟩ => ?_, fun ⟨e, h1⟩ => ⟨_, h1, if_pos ⟨rfl, e⟩⟩⟩
  cases x <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h2
  rename_i v
  obtain ⟨⟨h2, h3⟩, rfl⟩ := h2
  refine ⟨h3, h1.trans (congrArg (fun y => some (In.list y)) ?_)⟩
  cases v
  cases h2
  rfl
theorem sumIn_iff (hl : w.l ≠ 0) : sumIn D z j = some w ↔ ¬ (j = z.i ∨ j ∈ empties z) ∧ w = totLeaf z.sid z.b z.i j w.frag ∧
    ∃ a, below D (Plan.lg z.sid.m) (z.h - 130) (z.sid.members.idxOf j) = some a ∧ find D a = some (.list w) := by
  rw [sumIn, Option.bind_eq_some_iff]
  refine ⟨fun ⟨a, h1, h2⟩ => ?_, fun ⟨e1, e2, a, h1, h2⟩ => ⟨a, h1, by rw [if_neg e1, h2]; exact if_pos e2⟩⟩
  split_ifs at h2 with e1 e2
  · cases h2
    exact absurd rfl hl
  obtain ⟨x, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  cases x <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at h4
  obtain ⟨h4, rfl⟩ := h4
  exact ⟨e1, h4, a, h1, h3⟩
def Sh (z : Leaf ℕ (V L)) : Prop := 130 ≤ z.h ∧ z.part = 0 ∧ z.frag = [] ∧ z.sid.n ≤ 128 ∧ z.sid.members ≠ [] ∧ z.l ≠ 0
def Hit (D : Db L) (z : Leaf ℕ (V L)) (k : ℕ) (lf : Leaf ℕ (V L)) : Prop := if z.l ≤ 128 then
    (∃ j y xs, z.sid.members[k]? = some j ∧ leafIn D z j = some y ∧ sliceIn D y.1 y.2 = some xs ∧ lf = { y.1 with frag := xs }) ∨
      k = z.sid.m ∧ keyIn D z = some lf
  else ∃ j, z.sid.members[k]? = some j ∧ sumIn D z j = some lf
theorem hit_of {r} (e : (openRoot D r)[k]? = some lf) (h1 : lf.l ≠ 0) (h2 : lf.h < 130) (h3 : lf.frag.length < 2 ^ 30) :
    ∃ z, r = [z] ∧ Sh z ∧ Hit D z k lf := by
  rcases r with _ | ⟨z, r⟩
  · simp [openRoot] at e
  by_cases c : r = [] ∧ Sh z
  swap
  · unfold Sh at c
    rw [openRoot, if_neg c] at e
    rcases List.mem_append.1 (List.mem_of_getElem? e) with k | k
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 k
      exact absurd rfl h1
    · exact absurd (congrArg Leaf.l (List.mem_singleton.1 k)) h1
  obtain ⟨rfl, c⟩ := c
  refine ⟨z, rfl, c, ?_⟩
  have tail {p : Prop} [Decidable p] {n : ℕ} (e : (if p then [] else [z])[n]? = some lf) : False := by
    have : lf = z := by split_ifs at e <;> simpa using List.mem_of_getElem? e
    have := c.1
    subst lf
    omega
  rw [openRoot, if_pos ⟨rfl, c⟩] at e
  unfold Hit
  by_cases lt : k < z.sid.members.length
  · by_cases hz : z.l ≤ 128
    · rw [if_pos hz, List.getElem?_append_left (by simpa using lt), List.getElem?_map] at e
      obtain ⟨j, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rw [if_pos hz]
      refine .inl ?_
      cases e3 : leafIn D z j with
      | none => rw [e3] at e2; exact absurd (congrArg Leaf.l e2.symm) h1
      | some y =>
        rw [e3] at e2
        change filled D y.1 y.2 = lf at e2
        cases e4 : sliceIn D y.1 y.2 with
        | none =>
          have : lf.frag.length = 2 ^ 30 + y.2 := by rw [← e2, filled, e4]; exact List.length_replicate
          omega
        | some xs => exact ⟨j, y, xs, e1, e3, e4, by rw [← e2, filled, e4]; rfl⟩
    · rw [if_neg hz, List.getElem?_append_left (by simpa using lt), List.getElem?_map] at e
      obtain ⟨j, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rw [if_neg hz]
      cases e3 : sumIn D z j with
      | none => rw [e3] at e2; exact absurd (congrArg Leaf.l e2.symm) h1
      | some y => rw [e3] at e2; exact ⟨j, e1, e3.trans (congrArg some e2)⟩
  · by_cases hz : z.l ≤ 128
    · rw [if_pos hz, List.getElem?_append_right (by simpa using lt), List.length_map] at e
      rw [if_pos hz]
      rcases hk : k - z.sid.members.length with _ | n <;> rw [hk] at e
      · refine .inr ⟨by unfold Sid.m; omega, ?_⟩
        cases e3 : keyIn D z with
        | none => rw [e3] at e; exact absurd (congrArg Leaf.l (Option.some.inj e).symm) h1
        | some y => rw [e3] at e; exact e
      · exact (tail e).elim
    · rw [if_neg hz, List.getElem?_append_right (by simpa using lt)] at e
      exact (tail e).elim
theorem of_hit (c : Sh z) (e : Hit D z k lf) : (openRoot D [z])[k]? = some lf := by
  rw [openRoot, if_pos ⟨rfl, c⟩]
  unfold Hit at e
  by_cases hz : z.l ≤ 128
  · rw [if_pos hz] at e ⊢
    rcases e with ⟨j, y, xs, e1, e2, e3, rfl⟩ | ⟨rfl, e⟩
    · rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 e1).1), List.getElem?_map, e1]
      simp [e2, filled, e3]
    · rw [List.getElem?_append_right (by simp [Sid.m])]
      simp [Sid.m, e]
  · rw [if_neg hz] at e ⊢
    obtain ⟨j, e1, e2⟩ := e
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 e1).1), List.getElem?_map, e1]
    simp [e2]
theorem Hit.mono (hD : Apart D) (hs : D' ⊆ D) (hl : lf.l ≠ 0) (e : Hit D' z k lf) : Hit D z k lf := by
  have f {d x} := find_mono (d := d) (x := x) hD.heads hs
  unfold Hit at e ⊢
  split_ifs at e ⊢
  · rcases e with ⟨j, y, xs, e1, e2, e3, e4⟩ | ⟨e1, e2⟩
    · obtain ⟨a, t, u, b, a1, a2, a3⟩ := leafIn_iff.1 e2
      exact .inl ⟨j, y, xs, e1, leafIn_iff.2 ⟨a, t, u, b, f a1, below_mono hD.heads hs a2, f a3⟩,
        sliceIn_iff.2 ((sliceIn_iff.1 e3).imp_right f), e4⟩
    · obtain ⟨a, t, u, a1, a2⟩ := keyIn_iff.1 e2
      exact .inr ⟨e1, keyIn_iff.2 ⟨a, t, u, f a1, f a2⟩⟩
  · obtain ⟨j, e1, e2⟩ := e
    obtain ⟨a1, a2, a, a3, a4⟩ := (sumIn_iff hl).1 e2
    exact ⟨j, e1, (sumIn_iff hl).2 ⟨a1, a2, a, below_mono hD.heads hs a3, f a4⟩⟩
theorem lg_sh (c : Sh z) : Plan.lg z.sid.m ≤ 7 :=
  lg_le ((List.length_filter_le ..).trans (by simpa [Sid.positions] using c.2.2.2.1))
theorem Hit.grove (hf : Tabled h D) (hD : Apart D) (c : Sh z) (hl : lf.l ≠ 0) (e : Hit D z k lf) : ∃ T, T.length ≤ 10 ∧
    Grove h D [z.h - 130] T ∧ ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → Hit D' z k lf := by
  have lg := lg_sh c
  unfold Hit at e ⊢
  split_ifs at e ⊢
  · rcases e with ⟨j, y, xs, e1, e2, e3, e4⟩ | ⟨e1, e2⟩
    · obtain ⟨a, t, u, b, a1, a2, a3⟩ := leafIn_iff.1 e2
      obtain ⟨b1, b2⟩ := sliceIn_iff.1 e3
      obtain ⟨T, t1, t2, t3, t4⟩ := below_path hf hD _ _ _ _ a2
      refine ⟨.node t u :: .list _ :: .leaf y.1 y.2 :: T, by simp; omega,
        ((t2.low (find_in hf a3) rfl (find_head hf a3 ▸ t3 _ (by simp))).low (find_in hf b2) rfl
          (.inr ⟨_, List.mem_cons_self, by simp, by simp [names, ← find_head hf b2]⟩)).top (find_in hf a1) rfl
          (by simp [← find_head hf a1]) (by simp [names]), fun D' hs hT => .inl ⟨j, y, xs, e1, ?_, ?_, e4⟩⟩
      · exact leafIn_iff.2 ⟨a, t, u, b, find_keep hf hD hs a1 (hT _ (by simp)), t4 D' hs fun y k => hT y (by simp [k]),
          find_keep hf hD hs a3 (hT _ (by simp))⟩
      · exact sliceIn_iff.2 ⟨b1, find_keep hf hD hs b2 (hT _ (by simp))⟩
    · obtain ⟨a, t, u, a1, a2⟩ := keyIn_iff.1 e2
      refine ⟨[.node t u, .leaf lf 0], by simp, (Grove.low (R := [u]) (T := []) (fun _ k => nomatch k) (find_in hf a2) rfl
        (.inl (by simp [← find_head hf a2]))).top (find_in hf a1) rfl (by simp [← find_head hf a1]) (by simp [names]),
        fun D' hs hT => .inr ⟨e1, keyIn_iff.2 ⟨a, t, u, find_keep hf hD hs a1 (hT _ (by simp)),
          find_keep hf hD hs a2 (hT _ (by simp))⟩⟩⟩
  · obtain ⟨j, e1, e2⟩ := e
    obtain ⟨a1, a2, a, a3, a4⟩ := (sumIn_iff hl).1 e2
    obtain ⟨T, t1, t2, t3, t4⟩ := below_path hf hD _ _ _ _ a3
    exact ⟨.list lf :: T, by simp; omega, t2.low (find_in hf a4) rfl (find_head hf a4 ▸ t3 _ (by simp)),
      fun D' hs hT => ⟨j, e1, (sumIn_iff hl).2 ⟨a1, a2, a, t4 D' hs fun y k => hT y (by simp [k]),
        find_keep hf hD hs a4 (hT _ (by simp))⟩⟩⟩
theorem entry_mono (hD : Apart D) (hs : D' ⊆ D) {r} (e : (openRoot D' r)[k]? = some lf) (h1 : lf.l ≠ 0) (h2 : lf.h < 130)
    (h3 : lf.frag.length < 2 ^ 30) : (openRoot D r)[k]? = some lf := by
  obtain ⟨z, rfl, c, e⟩ := hit_of e h1 h2 h3
  exact of_hit c (e.mono hD hs h1)
theorem entry_grove (hf : Tabled h D) (hD : Apart D) {r} (e : (openRoot D r)[k]? = some lf) (h1 : lf.l ≠ 0) (h2 : lf.h < 130)
    (h3 : lf.frag.length < 2 ^ 30) : ∃ T, T.length ≤ 10 ∧ r ≠ [] ∧ Grove h D (digsOf [r]) T ∧
      ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → (openRoot D' r)[k]? = some lf := by
  obtain ⟨z, rfl, c, e⟩ := hit_of e h1 h2 h3
  obtain ⟨T, t1, t2, t3⟩ := e.grove hf hD c h1
  exact ⟨T, t1, by simp, t2, fun D' hs hT => of_hit c (t3 D' hs hT)⟩
theorem digs_root (hl : 1 ≤ l) (hn : l ≤ k) (e : rootOf Hd l ≠ []) : digsOf [rootOf Hd l] ⊆ digsOf (Hd.roots.take k) := by
  rw [rootOf, List.getD_eq_getElem?_getD] at e ⊢
  cases k' : Hd.roots[l - 1]? with
  | none => simp [k'] at e
  | some r =>
    exact List.filterMap_subset _ (List.cons_subset.2
      ⟨List.mem_of_getElem? ((List.getElem?_take_of_lt (by omega)).trans k'), List.nil_subset _⟩)

theorem whole_position {r b} {F : ℕ → Leaf ℕ (V L)} {κ} (hl : l ∈ s.members) (e : openRoot D r = s.members.map F ++ [keyLeaf s b i l κ]) :
    ∃ d t u, r = root s b i l d ∧ s.n ≤ 128 ∧ find D d = some (.node t u) ∧ find D u = some (.leaf (keyLeaf s b i l κ) 0) ∧
      Fills D s t ∧ ∀ j ∈ s.members, ∃ a v, below D (Plan.lg s.m) t (s.members.idxOf j) = some a ∧ (F j).frag.length < 2 ^ 30 ∧
        find D a = some (.leaf { F j with frag := [] } v) ∧ find D v = some (.list { F j with part := 0 }) := by
  have m := members_bounds hl
  have ek : (openRoot D r)[s.m]? = some (keyLeaf s b i l κ) := by simp [e, Sid.m]
  obtain ⟨z, rfl, sh, hit⟩ := hit_of ek (by show l ≠ 0; omega) (by show 0 < 130; omega) (Nat.two_pow_pos 30)
  obtain ⟨hz, hkey⟩ : z.l ≤ 128 ∧ keyIn D z = some (keyLeaf s b i l κ) := by
    unfold Hit at hit
    split_ifs at hit with hz
    · refine ⟨hz, hit.elim (fun ⟨j, y, xs, e1, e2, _, e4⟩ => ?_) (·.2)⟩
      have := (members_bounds (List.mem_of_getElem? e1)).1
      have a : 0 = j := (congrArg Leaf.h e4).trans (congrArg Leaf.h (leafIn_iff.1 e2).1)
      omega
    · obtain ⟨j, -, e2⟩ := hit
      exact absurd (congrArg Leaf.h ((sumIn_iff (by show l ≠ 0; omega)).1 e2).2.1) (Nat.succ_ne_zero _).symm
  obtain ⟨nm, t, u, k1, k2⟩ := keyIn_iff.1 hkey
  rw [openRoot, if_pos ⟨rfl, sh⟩, if_pos hz] at e
  obtain ⟨zs, zb, zi, zl, zh, zp, zf⟩ := z
  obtain ⟨n1, n2, n3, n4, -⟩ := Leaf.mk.inj nm
  obtain ⟨s1, s2, s3, s4, -⟩ := sh
  dsimp only at n1 n2 n3 n4 s1 s2 s3 s4 k1
  subst zs zb zi zl zp zf
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp only [List.length_map])
  have e3 := ite_eq_left_iff.1 (List.cons.inj e2).2
  obtain ⟨w1, -, y0, w2, w3⟩ := not_not.1 (mt e3 (List.cons_ne_nil _ _))
  replace w2 := halves_iff.1 (Option.mem_def.1 w2)
  obtain ⟨t', u'⟩ := y0
  dsimp only at w2 w3
  rw [k1, Option.some.injEq, In.node.injEq] at w2
  rw [← w2.1] at w3
  refine ⟨_, _, _, by rw [root, Nat.add_sub_cancel' s1], s4, k1, k2, w3, fun j hj => ?_⟩
  obtain ⟨y, y1, y2⟩ := w1 j hj
  obtain ⟨xs, y2⟩ := Option.isSome_iff_exists.1 y2
  have a := List.map_inj_left.1 e1 j hj
  rw [Option.mem_def.1 y1] at a
  change filled D y.1 y.2 = F j at a
  rw [filled, y2, Option.getD_some] at a
  obtain ⟨a0, _, _, b, a1, a2, a3⟩ := leafIn_iff.1 (Option.mem_def.1 y1)
  dsimp only at a0 a1 a2
  rw [k1, Option.some.injEq, In.node.injEq] at a1
  rw [← a1.1] at a2
  obtain ⟨b1, b2⟩ := sliceIn_iff.1 y2
  rw [← a]
  exact ⟨b, y.2, a2, b1, a3.trans (by rw [a0]), b2⟩
theorem stub_in (lf : Leaf ℕ (V L)) : stubIn (stub (digs p h h) lf) = .leaf { lf with frag := [] } (h (.list { lf with part := 0 })).1 := by
  simp only [stubIn, stub, Nat.unpair_pair, digs]
theorem leaf_dig (lf : Leaf ℕ (V L)) : leafDig (digs p h h) lf = (h (stubIn (stub (digs p h h) lf))).1 := by
  simp only [leafDig, stubDig, stubIn, Opening.leaf_eq]
theorem whole_pts (hf : Tabled h D) {c : Ctx Fq (V L) ℕ} {r prev N key item} (hl : l ∈ s.members)
    (e : openRoot D r = c.mkRoot s i prev N l key item) : s.n ≤ 128 ∧ (c.cols s prev).length < 2 ^ 30 ∧
      r = rootOn (digs p h h) s (prev.length + 1) i l (c.mkRoot s i prev N l key item) ∧
      ∀ y ∈ rootPts p h s (c.mkRoot s i prev N l key item), (y, h y) ∈ D := by
  let F := c.mkLeaf s i prev N l key item
  obtain ⟨d, t, u, rfl, s4, k1, k2, w3, w1⟩ := whole_position (F := F) hl e
  let y0 := (t, u)
  have leaf j (hj : j ∈ s.members) : (F j).frag.length < 2 ^ 30 ∧ (∀ y ∈ leafPts p h (F j), (y, h y) ∈ D) ∧
      below D (Plan.lg s.m) y0.1 (s.members.idxOf j) = some (leafDig (digs p h h) (F j)) := by
    obtain ⟨a, v, a1, a2, a3, a4⟩ := w1 j hj
    rw [find_head hf a4, ← stub_in (p := p)] at a3
    refine ⟨a2, fun y hy => ?_, by rw [leaf_dig, ← find_head hf a3]; exact a1⟩
    simp only [leafPts, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    exacts [find_in hf a4, find_in hf a3]
  have drop : (c.mkRoot s i prev N l key item).dropLast = s.members.map F := List.dropLast_concat
  have last : (c.mkRoot s i prev N l key item).getLast? = some (keyLeaf s (prev.length + 1) i l (key.headD 0)) := List.getLast?_concat
  have all : ∀ n < 2 ^ Plan.lg s.m, below D (Plan.lg s.m) y0.1 n = some (((s.members.map F).map (leafDig (digs p h h))).getD n 0) :=
    fun n hn => by
    by_cases k : n < s.members.length
    · have := (leaf _ (List.getElem_mem k)).2.2
      rw [members_nodup.idxOf_getElem n k] at this
      rw [this, List.getD_eq_getElem _ _ (by simpa using k), List.getElem_map, List.getElem_map]
    · rw [w3 n hn (not_lt.1 k), List.getD_eq_default _ _ (by simpa using k)]
  have top := Opening.below_tree (p := p) hf _ _ _ all
  have kd : (digs p h h).leaf (keyLeaf s (prev.length + 1) i l (key.headD 0)) 0 = y0.2 := by
    exact (Opening.leaf_eq ..).trans (find_head hf k2).symm
  refine ⟨s4, Slices.slice_length c s prev _ l ▸ (leaf l hl).1, ?_, fun y hy => ?_⟩
  · simp only [rootOn, drop, last, Option.elim, top, kd]
    exact congrArg (root s _ i l) (find_head hf k1)
  · simp only [rootPts, drop, last, top, List.mem_append, List.mem_flatMap, List.mem_map, Option.toList_some,
      List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (⟨_, ⟨j, hj, rfl⟩, hy⟩ | hy) | ⟨_, rfl, rfl | rfl⟩
    exacts [(leaf j hj).2.1 y hy, nodes_in hf _ _ _ all y hy, find_in hf k2, kd ▸ find_in hf k1]
theorem reopen (hf : Tabled h D) (hf' : Tabled h D') (hD : Apart D') (w : B.Whole D s i Hd l)
    (k : ∀ y ∈ rootPts B.E.p h s (openRoot D (rootOf Hd l)), (y, h y) ∈ D') : openRoot D' (rootOf Hd l) = openRoot D (rootOf Hd l) := by
  obtain ⟨hl, key, item, e⟩ := w
  obtain ⟨a1, a2, a3, -⟩ := whole_pts (p := B.E.p) hf hl e
  rw [e] at k ⊢
  rw [a3]
  exact ((opens B.E.p B.c h D' hf').2 hD.heads).1 s i _ _ l key item a1 hl a2 k
theorem Apart.tabled (hD : Apart D) : ∃ h, Tabled h D :=
  ⟨fun x => if e : ∃ y, (x, y) ∈ D then e.choose else 0, fun a ha => by
    have e : ∃ y, (a.1, y) ∈ D := ⟨a.2, ha⟩
    simp only [dif_pos e]
    exact congrArg Prod.snd (hD.fn _ ha _ e.choose_spec rfl)⟩
theorem whole_same (hD : Apart D) (hs : D' ⊆ D) (w : B.Whole D' s i Hd l) : openRoot D (rootOf Hd l) = openRoot D' (rootOf Hd l) := by
  obtain ⟨h, hf⟩ := hD.tabled
  refine reopen (fun y k => hf y (hs k)) hf hD w fun y k => hs ?_
  obtain ⟨hl, key, item, e⟩ := w
  exact (whole_pts (fun y k => hf y (hs k)) hl e).2.2.2 y (e ▸ k)
theorem whole_of (w : B.Whole D s i Hd l) (e : openRoot D' (rootOf Hd l) = openRoot D (rootOf Hd l)) : B.Whole D' s i Hd l :=
  ⟨w.1, w.2.imp fun _ k => k.imp fun _ k => e.trans k⟩
theorem tree_of (hf : Tabled h D) (hD : Apart D) (w : B.Whole D s i Hd l) : ∃ T, T.length ≤ 385 ∧
    Grove h D (digsOf [rootOf Hd l]) T ∧ rootOf Hd l ≠ [] ∧ s.n ≤ 128 ∧
    ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → openRoot D' (rootOf Hd l) = openRoot D (rootOf Hd l) := by
  obtain ⟨hl, key, item, e⟩ := id w
  obtain ⟨hn, -, root, pts⟩ := whole_pts (p := B.E.p) hf hl e
  have hm : s.m ≤ 128 := (List.length_filter_le ..).trans (by simpa [Sid.positions] using hn)
  refine ⟨_, ?_, fun y hy => ⟨pts y hy, ?_⟩, by rw [root]; simp [rootOn, Hashed.root], hn,
    fun D' hs hT => reopen hf (fun y k => hf y (hs k)) (hD.mono hs) w (e ▸ hT)⟩
  all_goals
    set F := B.c.mkLeaf s i Hd.prev Hd.N l key item
    have drop : (B.c.mkRoot s i Hd.prev Hd.N l key item).dropLast = s.members.map F := List.dropLast_concat
    have last : (B.c.mkRoot s i Hd.prev Hd.N l key item).getLast? = some (keyLeaf s (Hd.prev.length + 1) i l (key.headD 0)) :=
      List.getLast?_concat
  · have a := nodes_len (p := B.E.p) (h := h) (Plan.lg s.m) ((s.members.map F).map (leafDig (digs B.E.p h h)))
    have b : 2 ^ Plan.lg s.m ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (lg_le hm)
    have c : ((s.members.map F).flatMap (leafPts B.E.p h)).length = 2 * s.m := by
      simp [List.length_flatMap, leafPts, Function.comp_def, Sid.m, Nat.mul_comm]
    simp only [rootPts, drop, last, List.length_append, c, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.length_cons, List.length_nil]
    omega
  · rw [root]
    simp only [rootOn, drop, last, Option.elim]
    set ds := (s.members.map F).map (leafDig (digs B.E.p h h))
    set kd := (digs B.E.p h h).leaf (keyLeaf s (Hd.prev.length + 1) i l (key.headD 0)) 0 with hkd
    have mem {y} : y ∈ rootPts B.E.p h s (B.c.mkRoot s i Hd.prev Hd.N l key item) ↔ ((∃ j ∈ s.members, y ∈ leafPts B.E.p h (F j)) ∨
        y ∈ nodePts B.E.p h (Plan.lg s.m) ds) ∨ y = .leaf (keyLeaf s (Hd.prev.length + 1) i l (key.headD 0)) 0 ∨
        y = .node (tree (digs B.E.p h h) (Plan.lg s.m) ds) kd := by
      simp [rootPts, drop, last, ds, kd, or_assoc]
    by_cases top : In.node (tree (digs B.E.p h h) (Plan.lg s.m) ds) kd = y
    · subst top
      exact ⟨rfl, .inl (by simp [digsOf, Hashed.root, digs])⟩
    have up {v} (k : Named B.E.p h (Plan.lg s.m) ds y v) :
        ∃ b ∈ rootPts B.E.p h s (B.c.mkRoot s i Hd.prev Hd.N l key item), b ≠ y ∧ v ∈ names b :=
      k.elim (fun k => ⟨_, mem.2 (.inr (.inr rfl)), top, by simp [names, k]⟩) fun ⟨b, h1, h2⟩ => ⟨b, mem.2 (.inl (.inr h1)), h2⟩
    rcases mem.1 hy with (⟨j, hj, k⟩ | k) | rfl | rfl
    · simp only [leafPts, List.mem_cons, List.not_mem_nil, or_false] at k
      rcases k with rfl | rfl
      · exact ⟨rfl, .inr ⟨stubIn (stub (digs B.E.p h h) (F j)), mem.2 (.inl (.inl ⟨j, hj, by simp [leafPts]⟩)), by simp [stubIn],
          by simp [stub_in, names]⟩⟩
      · obtain ⟨n, kn, rfl⟩ := List.getElem_of_mem hj
        have := leaf_named (p := B.E.p) (h := h) { stub (digs B.E.p h h) (F s.members[n]) with
          b := (stub (digs B.E.p h h) (F s.members[n])).b.unpair.1 } (stub (digs B.E.p h h) (F s.members[n])).b.unpair.2 _ ds n
          (kn.trans_le (Plan.le_two_pow_lg _))
        rw [List.getD_eq_getElem _ _ (by simpa [ds] using kn), List.getElem_map, List.getElem_map] at this
        refine ⟨rfl, .inr (up ?_)⟩
        rw [← leaf_dig]
        exact this
    · obtain ⟨_, _, rfl⟩ := nodes_form _ _ y k
      exact ⟨rfl, .inr (up (nodes_named _ _ _ k))⟩
    · exact ⟨rfl, .inr ⟨_, mem.2 (.inr (.inr rfl)), top, by simp [names, hkd, digs]⟩⟩
    · exact absurd rfl top
theorem grove_of (hf : Tabled h D) (hD : Apart D) (R : List ℕ) (zs : List (ℕ × Header ℕ (V L) × ℕ))
    (e : ∀ z ∈ zs, B.Whole D s z.1 z.2.1 z.2.2 ∧ digsOf ((z.2.1.roots.take s.n).take 128) ⊆ R) : ∃ T, T.length ≤ zs.length * 385 ∧
      Grove h D R T ∧ ∀ D' ⊆ D, (∀ y ∈ T, (y, h y) ∈ D') → ∀ z ∈ zs,
        openRoot D' (rootOf z.2.1 z.2.2) = openRoot D (rootOf z.2.1 z.2.2) := by
  induction zs with
  | nil => exact ⟨[], Nat.zero_le _, fun _ k => (nomatch k), fun _ _ _ _ k => (nomatch k)⟩
  | cons z zs ih =>
    obtain ⟨w, sub⟩ := e z List.mem_cons_self
    obtain ⟨T, h1, h2, h4, hn, h3⟩ := tree_of hf hD w
    obtain ⟨T', k1, k2, k3⟩ := ih fun y hy => e y (List.mem_cons_of_mem _ hy)
    rw [List.take_take, min_eq_right hn] at sub
    refine ⟨T ++ T', by rw [List.length_append, List.length_cons, Nat.succ_mul]; omega,
      h2.append k2 (List.Subset.trans (digs_root (members_bounds w.1).1 (members_bounds w.1).2 h4) sub) (List.Subset.refl _),
      fun D' hs hT y hy => ?_⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h3 D' hs fun y k => hT y (List.mem_append_left _ k)
    · exact k3 D' hs (fun y k => hT y (List.mem_append_right _ k)) y hy
end Gyre.Async.Hashed.Doom
