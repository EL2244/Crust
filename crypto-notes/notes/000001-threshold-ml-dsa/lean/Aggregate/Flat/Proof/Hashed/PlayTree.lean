import Aggregate.Flat3.Proof.Run
open Aggregate.Iop.Compile

/-! # An honest Merkle tree passes `climb` -/

noncomputable section
namespace Aggregate.Flat3
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Outer
open Aggregate.Reader (Nw cut posOf)

/-- The indices one height up, and the other child of a node. -/
def up : List ℕ → List ℕ
  | [] => []
  | [a] => [a / 2]
  | a :: b :: l => if a % 2 = 0 ∧ b = a + 1 then a / 2 :: up l else a / 2 :: up (b :: l)
@[inherit_doc up]
def sib (a : ℕ) : ℕ := if a % 2 = 0 then a + 1 else a - 1

theorem up_lt : ∀ {xs : List ℕ} {n : ℕ}, (∀ x ∈ xs, x < 2 ^ (n + 1)) → ∀ y ∈ up xs, y < 2 ^ n
  | [], _, _ => by simp [up]
  | [a], n, h => by
    simp only [up, List.mem_singleton, forall_eq]
    have := h a (by simp)
    rw [pow_succ] at this
    omega
  | a :: b :: l, n, h => by
    have ha := h a (by simp)
    rw [pow_succ] at ha
    unfold up
    split
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · exact up_lt (fun x hx => h x (by simp [hx])) y hy
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · exact up_lt (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy

theorem up_ge : ∀ {xs : List ℕ} {m : ℕ}, (∀ x ∈ xs, m ≤ x) → ∀ y ∈ up xs, m / 2 ≤ y
  | [], _, _ => by simp [up]
  | [a], m, h => by simp only [up, List.mem_singleton, forall_eq]; exact Nat.div_le_div_right (h a (by simp))
  | a :: b :: l, m, h => by
    have ha := Nat.div_le_div_right (c := 2) (h a (by simp))
    unfold up
    split
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · exact up_ge (fun x hx => h x (by simp [hx])) y hy
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · exact up_ge (fun x hx => h x (List.mem_cons_of_mem _ hx)) y hy

theorem up_sorted : ∀ {xs : List ℕ}, xs.Pairwise (· < ·) → (up xs).Pairwise (· < ·)
  | [], _ => by simp [up]
  | [a], _ => by simp [up]
  | a :: b :: l, h => by
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨⟨hab, hal⟩, hbl, hl⟩ := h
    unfold up
    split
    · rename_i hc
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, up_sorted hl⟩
      have := up_ge (m := a + 2) (fun x hx => by have := hbl x hx; omega) y hy
      omega
    · rename_i hc
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, up_sorted (List.pairwise_cons.2 ⟨hbl, hl⟩)⟩
      have := up_ge (m := b) (fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exacts [le_rfl, (hbl x hx).le]) y hy
      omega

theorem up_ne : ∀ {xs : List ℕ}, xs ≠ [] → up xs ≠ []
  | [], h => (h rfl).elim
  | [a], _ => by simp [up]
  | a :: b :: l, _ => by unfold up; split <;> simp

variable [F : Frame] (dg : ℕ → ℕ → Dig)
/-- The siblings that a proof sends at height `h`, and at `n` heights from `h` on, for the digests `dg` by height and index. -/
def sibs (h : ℕ) : List ℕ → List Word
  | [] => []
  | [a] => List.ofFn (dg h (sib a))
  | a :: b :: l => if a % 2 = 0 ∧ b = a + 1 then sibs h l else List.ofFn (dg h (sib a)) ++ sibs h (b :: l)
@[inherit_doc sibs]
def path : ℕ → List ℕ → ℕ → List Word
  | _, _, 0 => []
  | h, xs, n + 1 => sibs dg h xs ++ path (h + 1) (up xs) n

/-- The log holds each row and node of the tree, with the digests `dg`. -/
def Hashes (D : Log) (tree : Compile.Tree) (rows : ℕ → List Word) (depth : ℕ) : Prop :=
  (∀ j < 2 ^ depth, ∃ u, D (.leaf tree (leaf j) (cut (rows j))) = some u ∧ dig u = dg 0 j) ∧
    ∀ h < depth, ∀ j < 2 ^ (depth - (h + 1)),
      ∃ u, D (.node (posOf tree (h + 1) j) (dg h (2 * j)) (dg h (2 * j + 1))) = some u ∧ dig u = dg (h + 1) j

variable {dg} {D : Log} {tree : Compile.Tree} {rows : ℕ → List Word}
omit F in
theorem ofFn_getD {n : ℕ} (f : Fin n → Word) : (fun i : Fin n => (List.ofFn f).getD i 0) = f :=
  funext fun i => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

theorem beside_complete (h a : ℕ) (t : Tx) (rest : List Word) (hr : t.rest = List.ofFn (dg h (sib a)) ++ rest) :
    Yields D (beside (a, dg h a)) t (a / 2, dg h (2 * (a / 2)), dg h (2 * (a / 2) + 1)) { t with rest := rest } := by
  refine yields_bind.2 ⟨_, _, yields_hint.2 ⟨by rw [hr]; simp, rfl, rfl⟩, yields_pure.2 ⟨?_, ?_⟩⟩
  · rw [hr, List.take_left' (by simp), ofFn_getD]
    refine congrArg _ ?_
    unfold sib
    split_ifs with e
    · rw [show 2 * (a / 2) = a by omega]
    · rw [show 2 * (a / 2) = a - 1 by omega, show a - 1 + 1 = a by omega]
  · rw [hr, List.drop_left' (by simp)]

theorem paired_complete (h : ℕ) : ∀ (xs : List ℕ) (t : Tx) (rest : List Word), t.rest = sibs dg h xs ++ rest →
    Yields D (paired (xs.map fun j => (j, dg h j))) t ((up xs).map fun j => (j, dg h (2 * j), dg h (2 * j + 1)))
      { t with rest := rest }
  | [], t, rest, hr => by
    rw [List.map_nil, paired]
    exact yields_pure.2 ⟨rfl, by rw [← show t.rest = rest from hr]⟩
  | [a], t, rest, hr => by
    rw [List.map_cons, List.map_nil, paired]
    exact yields_bind.2 ⟨_, _, beside_complete h a t rest hr, yields_pure.2 ⟨rfl, rfl⟩⟩
  | a :: b :: l, t, rest, hr => by
    rw [List.map_cons, List.map_cons, paired]
    simp only
    by_cases hc : a % 2 = 0 ∧ b = a + 1
    · rw [if_pos hc]
      rw [sibs, if_pos hc] at hr
      refine yields_bind.2 ⟨_, _, paired_complete h l t rest hr, yields_pure.2 ⟨?_, rfl⟩⟩
      rw [up, if_pos hc, List.map_cons, show 2 * (a / 2) = a by omega, hc.2]
    · rw [if_neg hc]
      rw [sibs, if_neg hc, List.append_assoc] at hr
      refine yields_bind.2 ⟨_, _, beside_complete h a t _ hr, yields_bind.2 ⟨_, _,
        paired_complete h (b :: l) { t with rest := sibs dg h (b :: l) ++ rest } rest rfl, yields_pure.2 ⟨?_, rfl⟩⟩⟩
      rw [up, if_neg hc, List.map_cons]

/-- Steps that keep the link and the unread words give their values in turn. -/
theorem mapM_complete {X Y : Type} {f : X → Act Y} {a : ℕ → X} {b : ℕ → Y} : ∀ (xs : List ℕ) (t : Tx),
    (∀ x ∈ xs, ∀ s, ∃ s', Yields D (f (a x)) s (b x) s' ∧ s'.link = s.link ∧ s'.rest = s.rest) →
    ∃ t', Yields D ((xs.map a).mapM f) t (xs.map b) t' ∧ t'.link = t.link ∧ t'.rest = t.rest
  | [], t, _ => ⟨t, yields_mapM_nil.2 ⟨rfl, rfl⟩, rfl, rfl⟩
  | x :: xs, t, h => by
    obtain ⟨s, h0, l0, r0⟩ := h x List.mem_cons_self t
    obtain ⟨t', h1, h2, h3⟩ := mapM_complete xs s fun y hy => h y (List.mem_cons_of_mem _ hy)
    exact ⟨t', yields_mapM_cons.2 ⟨_, _, _, h0, h1, rfl⟩, h2.trans l0, h3.trans r0⟩

theorem heights_complete {depth : ℕ} (hf : Hashes dg D tree rows depth) :
    ∀ (n h : ℕ) (xs : List ℕ) (t : Tx) (rest : List Word), h + n = depth → xs ≠ [] → xs.Pairwise (· < ·) →
    (∀ x ∈ xs, x < 2 ^ n) → t.rest = path dg h xs n ++ rest →
    ∃ t', Yields D ((List.range' (h + 1) n).foldlM
        (fun known k => paired known >>= fun out => out.mapM (hashNode tree k)) (xs.map fun j => (j, dg h j)))
      t [(0, dg depth 0)] t' ∧ t'.link = t.link ∧ t'.rest = rest
  | 0, h, xs, t, rest, e, hne, hs, hx, hr => by
    obtain rfl : h = depth := e
    obtain rfl : xs = [0] := by
      rcases xs with _ | ⟨a, _ | ⟨b, l⟩⟩
      · exact (hne rfl).elim
      · simpa using hx
      · have := hx b (by simp)
        have := List.rel_of_pairwise_cons hs List.mem_cons_self
        omega
    exact ⟨t, yields_pure.2 ⟨rfl, rfl⟩, rfl, hr⟩
  | n + 1, h, xs, t, rest, e, hne, hs, hx, hr => by
    rw [path, List.append_assoc] at hr
    obtain ⟨t1, p2, l2, r2⟩ := mapM_complete (D := D) (f := hashNode tree (h + 1))
      (a := fun j => (j, dg h (2 * j), dg h (2 * j + 1))) (b := fun j => (j, dg (h + 1) j)) (up xs)
      { t with rest := path dg (h + 1) (up xs) n ++ rest } fun y hy s => by
        obtain ⟨u, hu, e'⟩ := hf.2 h (by omega) y (by rw [show depth - (h + 1) = n by omega]; exact up_lt hx y hy)
        exact ⟨{ s with nodes := fun q => if q = posOf tree (h + 1) y then some (dg h (2 * y), dg h (2 * y + 1)) else s.nodes q },
          ⟨u, hu, by rw [← e']; rfl⟩, rfl, rfl⟩
    obtain ⟨t2, p3, l3, r3⟩ := heights_complete hf n (h + 1) (up xs) t1 rest (by omega) (up_ne hne) (up_sorted hs) (up_lt hx) r2
    refine ⟨t2, ?_, l3.trans l2, r3⟩
    rw [List.range'_succ, List.foldlM_cons]
    exact yields_bind.2 ⟨_, _, yields_bind.2 ⟨_, _, paired_complete h xs t _ hr, p2⟩, p3⟩

/-- **An honest tree passes.** With rows at rising positions and the siblings that `path` lists, `climb` reaches the root,
and it keeps the link and the rest of the proof. -/
theorem climb_complete {depth : ℕ} (hf : Hashes dg D tree rows depth) {xs : List ℕ} (hne : xs ≠ []) (hs : xs.Pairwise (· < ·))
    (hx : ∀ x ∈ xs, x < 2 ^ depth) (t : Tx) (rest : List Word) (hr : t.rest = path dg 0 xs depth ++ rest) :
    ∃ t', Yields D (climb tree depth (xs.map fun x => (x, rows x)) (dg depth 0)) t () t' ∧ t'.link = t.link ∧ t'.rest = rest := by
  obtain ⟨t1, h1, l1, r1⟩ := mapM_complete (D := D) (f := hashLeaf tree) (a := fun x => (x, rows x))
    (b := fun x => (x, dg 0 x)) xs t fun x hx' s => by
      obtain ⟨u, hu, e⟩ := hf.1 x (hx x hx')
      exact ⟨{ s with rows := fun i j => if i = tree ∧ j = leaf x then some (cut (rows x)) else s.rows i j },
        ⟨u, hu, by rw [← e]; rfl⟩, rfl, rfl⟩
  obtain ⟨t2, h2, l2, r2⟩ := heights_complete hf depth 0 xs t1 rest (Nat.zero_add _) hne hs hx (r1.trans hr)
  exact ⟨t2, yields_bind.2 ⟨_, _, h1, yields_bind.2 ⟨_, _, h2, yields_need.2 ⟨rfl, rfl⟩⟩⟩, l2.trans l1, r2⟩

end Aggregate.Flat3
