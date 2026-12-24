import Aggregate.Flat.Proof.Hashed.VrWalk
import Aggregate.Outer.Proof.Reader.Climb
import Aggregate.Outer.Proof.Reading.Count
open Aggregate.Iop.Compile

/-!
# An honest prover for the transcript of Vr: Merkle trees

The prover hashes every row and node of a tree, and later sends the rows at the drawn positions with the siblings that
the check's climb reads, height by height.
-/

noncomputable section
namespace Aggregate.Hashed.OnVr
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Reader
open Aggregate.Outer (keyCell)

variable {O : Type}

/-- Asks the cells in turn, and goes on with their values. -/
def askAll : List KCell → (List Val → VPlan O) → VPlan O
  | [], k => k []
  | c :: cs, k => .ask c fun v => askAll cs fun vs => k (v :: vs)

theorem askAll_reaches {L : KCell → Option Val} {π : O} : ∀ {cs : List KCell} {k : List Val → VPlan O},
    (askAll cs k).Reaches L π → ∃ vs, List.Forall₂ (fun c v => L c = some v) cs vs ∧ (k vs).Reaches L π
  | [], _, h => ⟨[], .nil, h⟩
  | c :: cs, _, ⟨v, hv, h⟩ => by
    obtain ⟨vs, h1, h2⟩ := askAll_reaches h
    exact ⟨v :: vs, .cons hv h1, h2⟩

theorem askAll_risk {ε : ℝ} : ∀ {cs : List KCell} {k : List Val → VPlan O}, (∀ vs, (k vs).Risk ε) →
    (askAll cs k).Risk ε
  | [], _, h => h []
  | c :: cs, _, h => fun v => askAll_risk fun vs => h (v :: vs)

theorem askAll_fresh : ∀ {cs : List KCell} {k : List Val → VPlan O} {used : Set KCell}, cs.Nodup →
    (∀ c ∈ cs, c ∉ used) → (∀ vs, (k vs).Fresh (used ∪ {c | c ∈ cs})) → (askAll cs k).Fresh used
  | [], k, used, _, _, h => by
    have := h []
    rwa [show used ∪ {c | c ∈ ([] : List KCell)} = used from Set.ext fun c => by simp] at this
  | c :: cs, _, used, hn, hu, h => by
    refine ⟨hu c (.head _), fun v => askAll_fresh (List.nodup_cons.1 hn).2 (fun c' hc' hm => ?_) fun vs => ?_⟩
    · rcases hm with rfl | hm
      · exact (List.nodup_cons.1 hn).1 hc'
      · exact hu c' (.tail _ hc') hm
    · convert h (v :: vs) using 1
      refine Set.ext fun c' => ?_
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_setOf_eq, List.mem_cons]
      tauto

/-! ## The check's climb on honest hints -/

/-- The parents of indices, as the check's `paired` makes them. -/
def ups : List ℕ → List ℕ
  | [] => []
  | [a] => [a / 2]
  | a :: b :: l => if a % 2 = 0 ∧ b = a + 1 then a / 2 :: ups l else a / 2 :: ups (b :: l)
/-- The sibling of an index. -/
def sib (a : ℕ) : ℕ := if a % 2 = 0 then a + 1 else a - 1
/-- The siblings that `paired` reads, for the digests `T` of the height. -/
def sibs (T : ℕ → Dig) : List ℕ → List Word
  | [] => []
  | [a] => List.ofFn (T (sib a))
  | a :: b :: l => if a % 2 = 0 ∧ b = a + 1 then sibs T l else List.ofFn (T (sib a)) ++ sibs T (b :: l)

variable {D : Log}

theorem yields_beside_of (T : ℕ → Dig) (a : ℕ) {t : Tx} {r : List Word} (hr : t.rest = List.ofFn (T (sib a)) ++ r) :
    Yields D (beside (a, T a)) t (a / 2, T (2 * (a / 2)), T (2 * (a / 2) + 1)) { t with rest := r } := by
  unfold beside
  refine yields_bind.2 ⟨List.ofFn (T (sib a)), { t with rest := r }, yields_hint.2 ⟨by simp [hr], by simp [hr], by simp [hr]⟩,
    yields_pure.2 ⟨?_, rfl⟩⟩
  have e : ((fun i : Fin 4 => (List.ofFn (T (sib a))).getD i 0) : Dig) = T (sib a) := funext fun i => by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rw [e, sib]
  rcases Nat.mod_two_eq_zero_or_one a with h | h
  · rw [if_pos h, if_pos h]
    congr 2 <;> congr 1 <;> omega
  · rw [if_neg (by omega), if_neg (by omega)]
    congr 2 <;> congr 1 <;> omega

/-- **The check pairs honest digests,** reading the siblings that `sibs` lists. -/
theorem yields_paired_of (T : ℕ → Dig) : ∀ (P : List ℕ) {t : Tx} {r : List Word}, t.rest = sibs T P ++ r →
    Yields D (paired (P.map fun a => (a, T a))) t ((ups P).map fun p => (p, T (2 * p), T (2 * p + 1)))
      { t with rest := r }
  | [], t, r, hr => yields_pure.2 ⟨rfl, by cases t; simp_all [sibs]⟩
  | [a], t, r, hr => by
    simp only [List.map, paired, ups]
    exact yields_bind.2 ⟨_, _, yields_beside_of T a (by simpa [sibs] using hr), yields_pure.2 ⟨rfl, rfl⟩⟩
  | a :: b :: l, t, r, hr => by
    simp only [List.map, paired, ups, sibs] at hr ⊢
    by_cases hp : a % 2 = 0 ∧ b = a + 1
    · rw [if_pos hp, if_pos hp]
      rw [if_pos hp] at hr
      refine yields_bind.2 ⟨_, _, yields_paired_of T l hr, yields_pure.2 ⟨?_, rfl⟩⟩
      obtain ⟨h1, rfl⟩ := hp
      simp only [List.map_cons]
      congr 3 <;> congr 1 <;> omega
    · rw [if_neg hp, if_neg hp]
      rw [if_neg hp, List.append_assoc] at hr
      refine yields_bind.2 ⟨_, { t with rest := sibs T (b :: l) ++ r }, yields_beside_of T a hr, ?_⟩
      refine yields_bind.2 ⟨_, _, yields_paired_of T (b :: l) rfl, yields_pure.2 ⟨rfl, rfl⟩⟩

/-- The digests of a tree as the log holds them: rows, then nodes height by height. -/
def digD (D : Log) (tree : Compile.Tree) (rowsOf : ℕ → List Word) : ℕ → ℕ → Dig
  | 0, x => dig ((D (.leaf tree (leaf x) (cut (rowsOf x)))).getD 0)
  | h + 1, p => dig ((D (.node ⟨tree, Fin.ofNat _ (h + 1), leaf p⟩ (digD D tree rowsOf h (2 * p))
      (digD D tree rowsOf h (2 * p + 1)))).getD 0)

/-- The log holds the cell of each row below `2^depth` and each node above them. -/
def Full (D : Log) (tree : Compile.Tree) (rowsOf : ℕ → List Word) (depth : ℕ) : Prop :=
  (∀ x < 2 ^ depth, D (.leaf tree (leaf x) (cut (rowsOf x))) ≠ none) ∧
  ∀ h < depth, ∀ p < 2 ^ (depth - (h + 1)), D (.node ⟨tree, Fin.ofNat _ (h + 1), leaf p⟩ (digD D tree rowsOf h (2 * p))
    (digD D tree rowsOf h (2 * p + 1))) ≠ none

/-- The state moves only in the trees that it records and the words that it reads. -/
def Moves (t t' : Tx) : Prop := t'.link = t.link ∧ t'.block = t.block ∧ t'.taken = t.taken

theorem Moves.trans {a b c : Tx} (h : Moves a b) (h' : Moves b c) : Moves a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.trans h.2.2⟩

theorem yields_leaves_of (tree : Compile.Tree) (rowsOf : ℕ → List Word) : ∀ (P : List ℕ) {t : Tx},
    (∀ x ∈ P, D (.leaf tree (leaf x) (cut (rowsOf x))) ≠ none) →
    ∃ t', Yields D ((P.map fun x => (x, rowsOf x)).mapM (hashLeaf tree)) t (P.map fun x => (x, digD D tree rowsOf 0 x)) t' ∧
      Moves t t' ∧ t'.rest = t.rest
  | [], t, _ => ⟨t, yields_mapM_nil.2 ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  | x :: P, t, h => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (h x (.head _))
    let t₁ : Tx := { t with rows := fun i j => if i = tree ∧ j = leaf x then some (cut (rowsOf x)) else t.rows i j }
    obtain ⟨t', h1, h2, h3⟩ := yields_leaves_of tree rowsOf P (t := t₁) fun y hy => h y (.tail _ hy)
    refine ⟨t', yields_mapM_cons.2 ⟨(x, dig v), t₁, _, ⟨v, hv, rfl⟩, h1, by simp [digD, hv]⟩, ?_, h3⟩
    exact ⟨h2.1, h2.2.1, h2.2.2⟩

theorem yields_nodes_of (tree : Compile.Tree) (rowsOf : ℕ → List Word) (h : ℕ) : ∀ (Q : List ℕ) {t : Tx},
    (∀ p ∈ Q, D (.node ⟨tree, Fin.ofNat _ (h + 1), leaf p⟩ (digD D tree rowsOf h (2 * p))
      (digD D tree rowsOf h (2 * p + 1))) ≠ none) →
    ∃ t', Yields D ((Q.map fun p => (p, digD D tree rowsOf h (2 * p), digD D tree rowsOf h (2 * p + 1))).mapM
      (hashNode tree (h + 1))) t (Q.map fun p => (p, digD D tree rowsOf (h + 1) p)) t' ∧ Moves t t' ∧ t'.rest = t.rest
  | [], t, _ => ⟨t, yields_mapM_nil.2 ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩
  | p :: Q, t, hd => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hd p (.head _))
    let q : Pos := ⟨tree, Fin.ofNat _ (h + 1), leaf p⟩
    let t₁ : Tx := { t with nodes := fun q' => if q' = q then some (digD D tree rowsOf h (2 * p),
      digD D tree rowsOf h (2 * p + 1)) else t.nodes q' }
    obtain ⟨t', h1, h2, h3⟩ := yields_nodes_of tree rowsOf h Q (t := t₁) fun y hy => hd y (.tail _ hy)
    refine ⟨t', yields_mapM_cons.2 ⟨(p, dig v), t₁, _, ⟨v, hv, rfl⟩, h1, ?_⟩, ?_, h3⟩
    · simp only [List.map_cons, digD]
      erw [hv]
      rfl
    exact ⟨h2.1, h2.2.1, h2.2.2⟩

/-- The indices after `n` heights. -/
def upsN : ℕ → List ℕ → List ℕ
  | 0, Q => Q
  | n + 1, Q => upsN n (ups Q)
/-- The siblings that the climb reads from height `k` on, over `n` heights, for the digests `T`. -/
def climbWordsT (T : ℕ → ℕ → Dig) : ℕ → ℕ → List ℕ → List Word
  | _, 0, _ => []
  | k, n + 1, Q => sibs (T k) Q ++ climbWordsT T (k + 1) n (ups Q)
/-- The same for the digests of the log. -/
abbrev climbWords (D : Log) (tree : Compile.Tree) (rowsOf : ℕ → List Word) : ℕ → ℕ → List ℕ → List Word :=
  climbWordsT (digD D tree rowsOf)
/-- The log holds the nodes that the climb asks. -/
def NodesIn (D : Log) (tree : Compile.Tree) (rowsOf : ℕ → List Word) : ℕ → ℕ → List ℕ → Prop
  | _, 0, _ => True
  | k, n + 1, Q => (∀ p ∈ ups Q, D (.node ⟨tree, Fin.ofNat _ (k + 1), leaf p⟩ (digD D tree rowsOf k (2 * p))
      (digD D tree rowsOf k (2 * p + 1))) ≠ none) ∧ NodesIn D tree rowsOf (k + 1) n (ups Q)

theorem yields_heights_of (tree : Compile.Tree) (rowsOf : ℕ → List Word) : ∀ (k n : ℕ) (Q : List ℕ) {t : Tx} {r : List Word},
    t.rest = climbWords D tree rowsOf k n Q ++ r → NodesIn D tree rowsOf k n Q →
    ∃ t', Yields D ((List.range' (k + 1) n).foldlM (fun known h => do (← paired known).mapM (hashNode tree h))
      (Q.map fun x => (x, digD D tree rowsOf k x))) t ((upsN n Q).map fun x => (x, digD D tree rowsOf (k + n) x)) t' ∧
      Moves t t' ∧ t'.rest = r
  | k, 0, Q, t, r, hr, _ => ⟨t, by simpa [upsN] using yields_pure.2 ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by simpa [climbWords, climbWordsT] using hr⟩
  | k, n + 1, Q, t, r, hr, hn => by
    rw [climbWords, climbWordsT, List.append_assoc] at hr
    have hp := yields_paired_of (D := D) (digD D tree rowsOf k) Q hr
    obtain ⟨t₂, h2, m2, r2⟩ := yields_nodes_of (D := D) tree rowsOf k (ups Q) (t := { t with rest := climbWords D tree rowsOf (k + 1) n (ups Q) ++ r }) hn.1
    obtain ⟨t₃, h3, m3, r3⟩ := yields_heights_of tree rowsOf (k + 1) n (ups Q) (t := t₂) (r := r) (by rw [r2]) hn.2
    refine ⟨t₃, ?_, Moves.trans (Moves.trans ⟨rfl, rfl, rfl⟩ m2) m3, r3⟩
    rw [show List.range' (k + 1) (n + 1) = (k + 1) :: List.range' (k + 1 + 1) n from rfl, List.foldlM_cons]
    refine yields_bind.2 ⟨_, t₂, yields_bind.2 ⟨_, _, hp, h2⟩, ?_⟩
    simpa [upsN, Nat.add_assoc, Nat.add_comm 1 n] using h3

theorem mem_ups : ∀ {Q : List ℕ} {x : ℕ}, x ∈ ups Q → ∃ y ∈ Q, x = y / 2
  | [], _, h => nomatch h
  | [a], _, h => ⟨a, .head _, List.mem_singleton.1 h⟩
  | a :: b :: l, x, h => by
    unfold ups at h
    split_ifs at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, .head _, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_ups h
        exact ⟨y, .tail _ (.tail _ hy), rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact ⟨a, .head _, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_ups h
        exact ⟨y, .tail _ hy, rfl⟩

theorem ups_ne_nil : ∀ {Q : List ℕ}, Q ≠ [] → ups Q ≠ []
  | [], h => (h rfl).elim
  | [a], _ => by simp [ups]
  | a :: b :: l, _ => by unfold ups; split_ifs <;> simp

theorem ups_sorted : ∀ {Q : List ℕ}, Q.Pairwise (· < ·) → (ups Q).Pairwise (· < ·)
  | [], _ => .nil
  | [a], _ => by simp [ups]
  | a :: b :: l, h => by
    have hab := List.rel_of_pairwise_cons h (.head _)
    unfold ups
    split_ifs with hp
    · refine List.Pairwise.cons (fun x hx => ?_) (ups_sorted (List.Pairwise.of_cons (List.Pairwise.of_cons h)))
      obtain ⟨y, hy, rfl⟩ := mem_ups hx
      have := List.rel_of_pairwise_cons (List.Pairwise.of_cons h) hy
      omega
    · refine List.Pairwise.cons (fun x hx => ?_) (ups_sorted (List.Pairwise.of_cons h))
      obtain ⟨y, hy, rfl⟩ := mem_ups hx
      have hby : b ≤ y := by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact le_rfl
        · exact (List.rel_of_pairwise_cons (List.Pairwise.of_cons h) hy).le
      omega

theorem upsN_zero : ∀ (n : ℕ) {Q : List ℕ}, Q.Pairwise (· < ·) → Q ≠ [] → (∀ x ∈ Q, x < 2 ^ n) → upsN n Q = [0]
  | 0, Q, hs, hne, hb => by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have ha : a = 0 := by have := hb a (.head _); omega
    subst ha
    cases l with
    | nil => rfl
    | cons b l =>
      have := List.rel_of_pairwise_cons hs (.head _)
      have := hb b (.tail _ (.head _))
      omega
  | n + 1, Q, hs, hne, hb => upsN_zero n (ups_sorted hs) (ups_ne_nil hne) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_ups hx
      have := hb y hy
      rw [pow_succ] at this
      omega

theorem nodesIn_of {tree : Compile.Tree} {rowsOf : ℕ → List Word} {depth : ℕ} (hF : Full D tree rowsOf depth) :
    ∀ (k n : ℕ) (Q : List ℕ), k + n ≤ depth → (∀ x ∈ Q, x < 2 ^ (depth - k)) → NodesIn D tree rowsOf k n Q
  | _, 0, _, _, _ => trivial
  | k, n + 1, Q, hk, hQ => by
    have hb : ∀ x ∈ ups Q, x < 2 ^ (depth - (k + 1)) := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_ups hx
      have := hQ y hy
      rw [show depth - k = depth - (k + 1) + 1 by omega, pow_succ] at this
      omega
    exact ⟨fun p hp => hF.2 k (by omega) p (hb p hp), nodesIn_of hF (k + 1) n (ups Q) (by omega) hb⟩

/-- **The check's climb passes on an honest tree,** with the rows at the positions `P`. -/
theorem climb_of {tree : Compile.Tree} {rowsOf : ℕ → List Word} {depth : ℕ} (hF : Full D tree rowsOf depth)
    {P : List ℕ} (hs : P.Pairwise (· < ·)) (hne : P ≠ []) (hb : ∀ x ∈ P, x < 2 ^ depth) {t : Tx} {r : List Word}
    (hr : t.rest = climbWords D tree rowsOf 0 depth P ++ r) :
    ∃ t', Yields D (climb tree depth (P.map fun x => (x, rowsOf x)) (digD D tree rowsOf depth 0)) t () t' ∧
      Moves t t' ∧ t'.rest = r := by
  obtain ⟨t₁, h1, m1, r1⟩ := yields_leaves_of (D := D) tree rowsOf P (t := t) fun x hx => hF.1 x (hb x hx)
  obtain ⟨t₂, h2, m2, r2⟩ := yields_heights_of (D := D) tree rowsOf 0 depth P (t := t₁) (r := r) (by rw [r1, hr])
    (nodesIn_of hF 0 depth P (by omega) (by simpa using hb))
  refine ⟨t₂, ?_, m1.trans m2, r2⟩
  unfold climb
  refine yields_bind.2 ⟨_, t₁, h1, yields_bind.2 ⟨_, t₂, h2, yields_need.2 ⟨?_, rfl⟩⟩⟩
  rw [upsN_zero depth hs hne hb]
  simp

/-! ## The prover hashes a whole tree -/

/-- The cell of row `x`, and of node `p` at height `h`. -/
def leafCell (key : Fin 8 → Word) (tree : Compile.Tree) (rowsOf : ℕ → List Word) (x : ℕ) : KCell :=
  (some key, .leaf tree (leaf x) (cut (rowsOf x)))
@[inherit_doc leafCell]
def nodeCell (key : Fin 8 → Word) (tree : Compile.Tree) (h p : ℕ) (a b : Dig) : KCell :=
  (some key, .node ⟨tree, Fin.ofNat _ h, leaf p⟩ a b)

/-- The nodes from height `h + 1` up, above the digests `tab h` of height `h`. -/
def nodesPlan (key : Fin 8 → Word) (tree : Compile.Tree) (depth : ℕ) (k : (ℕ → ℕ → Dig) → VPlan O) (h : ℕ)
    (tab : ℕ → ℕ → Dig) : VPlan O :=
  if h < depth then
    askAll ((List.range (2 ^ (depth - (h + 1)))).map fun p => nodeCell key tree (h + 1) p (tab h (2 * p)) (tab h (2 * p + 1)))
      fun vs => nodesPlan key tree depth k (h + 1) (Function.update tab (h + 1) fun p => dig (vs.getD p 0))
  else k tab
termination_by depth - h

/-- **The prover hashes the tree** of the rows `rowsOf x` for `x < 2^depth`, and goes on with its digests. -/
def treePlan (key : Fin 8 → Word) (tree : Compile.Tree) (rowsOf : ℕ → List Word) (depth : ℕ) (k : (ℕ → ℕ → Dig) → VPlan O) :
    VPlan O :=
  askAll ((List.range (2 ^ depth)).map (leafCell key tree rowsOf)) fun vs =>
    nodesPlan key tree depth k 0 fun _ x => dig (vs.getD x 0)

theorem forall2_range {L : KCell → Option Val} {f : ℕ → KCell} {n : ℕ} {vs : List Val}
    (h : List.Forall₂ (fun c v => L c = some v) ((List.range n).map f) vs) : ∀ i < n, L (f i) = some (vs.getD i 0) := by
  intro i hi
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.1 h
  simp only [List.length_map, List.length_range] at hl
  have := hg i (by simp; omega) (by omega)
  simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range] at this
  rwa [List.getD_eq_getElem _ _ (by omega)]

theorem nodesPlan_reaches {key : Fin 8 → Word} {tree : Compile.Tree} {rowsOf : ℕ → List Word} {depth : ℕ}
    {k : (ℕ → ℕ → Dig) → VPlan O} {L : KCell → Option Val} {π : O} :
    ∀ (h : ℕ) (tab : ℕ → ℕ → Dig), h ≤ depth →
    (∀ h' ≤ h, ∀ j < 2 ^ (depth - h'), tab h' j = digD (fun c => L (keyCell key c)) tree rowsOf h' j) →
    (∀ h' < h, ∀ p < 2 ^ (depth - (h' + 1)), L (nodeCell key tree (h' + 1) p
      (digD (fun c => L (keyCell key c)) tree rowsOf h' (2 * p)) (digD (fun c => L (keyCell key c)) tree rowsOf h' (2 * p + 1))) ≠ none) →
    (nodesPlan key tree depth k h tab).Reaches L π →
    ∃ tab', (k tab').Reaches L π ∧
      (∀ h' ≤ depth, ∀ j < 2 ^ (depth - h'), tab' h' j = digD (fun c => L (keyCell key c)) tree rowsOf h' j) ∧
      ∀ h' < depth, ∀ p < 2 ^ (depth - (h' + 1)), L (nodeCell key tree (h' + 1) p
        (digD (fun c => L (keyCell key c)) tree rowsOf h' (2 * p)) (digD (fun c => L (keyCell key c)) tree rowsOf h' (2 * p + 1))) ≠ none := by
  intro h tab hh ht hn hr
  by_cases lt : h < depth
  · rw [nodesPlan, if_pos lt] at hr
    obtain ⟨vs, h1, h2⟩ := askAll_reaches hr
    have hv := forall2_range h1
    have new : ∀ p < 2 ^ (depth - (h + 1)), L (nodeCell key tree (h + 1) p
        (digD (fun c => L (keyCell key c)) tree rowsOf h (2 * p)) (digD (fun c => L (keyCell key c)) tree rowsOf h (2 * p + 1))) =
        some (vs.getD p 0) := fun p hp => by
      have e1 := ht h le_rfl (2 * p) (by rw [show depth - h = depth - (h + 1) + 1 by omega, pow_succ]; omega)
      have e2 := ht h le_rfl (2 * p + 1) (by rw [show depth - h = depth - (h + 1) + 1 by omega, pow_succ]; omega)
      rw [← e1, ← e2]
      exact hv p hp
    refine nodesPlan_reaches (h + 1) _ (by omega) (fun h' hh' j hj => ?_) (fun h' hh' p hp => ?_) h2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hh') with hh' | rfl
      · rw [Function.update_of_ne (by omega)]
        exact ht h' (by omega) j hj
      · rw [Function.update_self]
        have := new j hj
        simp only [digD]
        erw [this]
        rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hh' with hh' | rfl
      · exact hn h' hh' p hp
      · rw [new p hp]; simp
  · rw [nodesPlan, if_neg lt] at hr
    have e : h = depth := by omega
    subst e
    exact ⟨tab, hr, ht, hn⟩
termination_by h => depth - h

/-- **The prover's tree is in the log:** the log holds each row and node, and the digests that the prover went on with
are those of the log. -/
theorem treePlan_reaches {key : Fin 8 → Word} {tree : Compile.Tree} {rowsOf : ℕ → List Word} {depth : ℕ}
    {k : (ℕ → ℕ → Dig) → VPlan O} {L : KCell → Option Val} {π : O} (h : (treePlan key tree rowsOf depth k).Reaches L π) :
    ∃ tab, (k tab).Reaches L π ∧ Full (fun c => L (keyCell key c)) tree rowsOf depth ∧
      ∀ h ≤ depth, ∀ j < 2 ^ (depth - h), tab h j = digD (fun c => L (keyCell key c)) tree rowsOf h j := by
  obtain ⟨vs, h1, h2⟩ := askAll_reaches h
  have hv := forall2_range h1
  obtain ⟨tab, h3, h4, h5⟩ := nodesPlan_reaches 0 _ (Nat.zero_le _) (fun h' hh' j hj => by
    obtain rfl : h' = 0 := by omega
    simp only [digD]
    erw [hv j hj]
    rfl) (fun _ h _ _ => absurd h (Nat.not_lt_zero _)) h2
  exact ⟨tab, h3, ⟨fun x hx e => Option.some_ne_none _ ((hv x hx).symm.trans e), h5⟩, h4⟩

variable {key : Fin 8 → Word} {tree : Compile.Tree} {rowsOf : ℕ → List Word} {depth : ℕ} {k : (ℕ → ℕ → Dig) → VPlan O}

theorem nodesPlan_risk {ε : ℝ} (hk : ∀ tab, (k tab).Risk ε) (h : ℕ) (tab) : (nodesPlan key tree depth k h tab).Risk ε := by
  rw [nodesPlan]
  split_ifs
  exacts [askAll_risk fun _ => nodesPlan_risk hk _ _, hk _]
termination_by depth - h

theorem tree_risk {ε : ℝ} (hk : ∀ tab, (k tab).Risk ε) : (treePlan key tree rowsOf depth k).Risk ε :=
  askAll_risk fun _ => nodesPlan_risk hk _ _

theorem askAll_cost {c : ℕ} : ∀ {cs : List KCell} {k : List Val → VPlan O}, (∀ vs, (k vs).Cost c) →
    (askAll cs k).Cost (cs.length + c)
  | [], _, h => cost_mono (h []) (by simp)
  | _ :: cs, _, h => ⟨by simp; omega, fun v => cost_mono (askAll_cost fun vs => h (v :: vs)) (by simp)⟩

theorem nodesPlan_cost {c : ℕ} (hk : ∀ tab, (k tab).Cost c) (h : ℕ) (tab) :
    (nodesPlan key tree depth k h tab).Cost (2 ^ (depth - h) + c) := by
  rw [nodesPlan]
  split_ifs with lt
  · refine cost_mono (askAll_cost fun _ => nodesPlan_cost hk _ _) ?_
    rw [List.length_map, List.length_range, show depth - h = depth - (h + 1) + 1 by omega, pow_succ]
    omega
  · exact cost_mono (hk _) (Nat.le_add_left _ _)
termination_by depth - h

theorem leaf_eq {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (h : leaf a = leaf b) : a = b := by
  have := congrArg Fin.val h
  rwa [inner_val ha, inner_val hb] at this

variable {n τ : ℕ}
theorem nodesPlan_fresh (hd : depth ≤ 32) (hk : ∀ tab used, Clear key used n (τ + 1) → (k tab).Fresh used) (h : ℕ) (tab)
    (used : Set KCell) (hu : Clear key used n (τ + 1))
    (hh : ∀ p a b, (some key, Cell.node p a b) ∈ used → p.tree = treeOf τ → p.height.val ≤ h) :
    (nodesPlan key (treeOf τ) depth k h tab).Fresh used := by
  rw [nodesPlan]
  split_ifs with lt
  swap
  · exact hk _ _ hu
  have hv : (Fin.ofNat 256 (h + 1)).val = h + 1 := Nat.mod_eq_of_lt (by omega)
  have b32 : 2 ^ (depth - (h + 1)) ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos (by omega)
  refine askAll_fresh (List.nodup_range.map_on fun a ha b hb e => ?_) (fun c hc hm => ?_) fun vs =>
    nodesPlan_fresh hd hk _ _ _ (fun c hc => ?_) fun p a b hc e => ?_
  · injection e with _ e
    injection e with e
    injection e with _ _ e
    exact leaf_eq ((List.mem_range.1 ha).trans_le b32) ((List.mem_range.1 hb).trans_le b32) e
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    have := hh _ _ _ hm rfl
    simp only [hv] at this
    omega
  · rcases hc with hc | hc
    · exact hu c hc
    · obtain ⟨p, -, e⟩ := List.mem_map.1 hc
      injection e with _ e
      subst e
      exact ⟨τ, Nat.lt_succ_self _, rfl⟩
  · rcases hc with hc | hc
    · exact (hh _ _ _ hc e).trans (Nat.le_succ _)
    · obtain ⟨q, -, e⟩ := List.mem_map.1 hc
      injection e with _ e
      injection e with e
      subst e
      exact hv.le
termination_by depth - h

theorem tree_tidy {l : Link} {R B c : ℕ} (hd : depth ≤ 32) (hτ : τ < 241)
    (hk : ∀ tab, Tidy key (k tab) l (τ + 1) R B c) :
    Tidy key (treePlan key (treeOf τ) rowsOf depth k) l τ R B (2 ^ (depth + 1) + c) := fun a b => by
  have new {j} (hj : j < τ) : treeOf τ ≠ treeOf j := fun e => by have := treeOf_inj hτ (by omega) e; omega
  have b32 : 2 ^ depth ≤ 2 ^ 32 := Nat.pow_le_pow_right two_pos hd
  refine ⟨fun used hu => askAll_fresh (List.nodup_range.map_on fun a ha b hb e => ?_) (fun c hc hm => ?_) fun vs =>
    nodesPlan_fresh hd (fun tab => (hk tab a b).1) _ _ _ (fun c hc => ?_) fun p a b hc e => ?_,
    cost_mono (askAll_cost fun _ => nodesPlan_cost (fun tab => (hk tab a b).2) _ _) ?_⟩
  · injection e with _ e
    injection e with _ e
    exact leaf_eq ((List.mem_range.1 ha).trans_le b32) ((List.mem_range.1 hb).trans_le b32) e
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, e⟩ := hu _ hm
    exact new hj e
  · rcases hc with hc | hc
    · have := hu c hc
      cases c <;> first | exact this | exact this.imp fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩
    · obtain ⟨p, -, e⟩ := List.mem_map.1 hc
      injection e with _ e
      subst e
      exact ⟨τ, Nat.lt_succ_self _, rfl⟩
  · rcases hc with hc | hc
    · obtain ⟨j, hj, e'⟩ := hu _ hc
      exact (new hj (e.symm.trans e')).elim
    · obtain ⟨q, -, e⟩ := List.mem_map.1 hc
      injection e with _ e
      cases e
  · rw [List.length_map, List.length_range, Nat.sub_zero, pow_succ]
    omega

end Aggregate.Hashed.OnVr
