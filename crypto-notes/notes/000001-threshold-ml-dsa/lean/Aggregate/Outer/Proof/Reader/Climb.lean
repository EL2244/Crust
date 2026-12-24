import Aggregate.Outer.Proof.Reader.Run
open Aggregate.Iop.Compile

namespace Aggregate.Reader
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter

variable {D : Log}

theorem inner_val {x : ℕ} (h : x < 2 ^ 32) : (leaf x).val = x := Nat.mod_eq_of_lt h

theorem inner_ne {x y : ℕ} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (h : x < y) : leaf x ≠ leaf y := fun e => by
  have := congrArg Fin.val e
  rw [inner_val hx, inner_val hy] at this
  omega

theorem forall2_left {A B : Type} {R : A → B → Prop} {a : List A} {b : List B} (h : List.Forall₂ R a b) :
    ∀ x ∈ a, ∃ y ∈ b, R x y := by
  induction h with
  | nil => simp
  | cons h1 _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨y, hy, h2⟩ := ih x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, h2⟩

theorem forall2_fst {A B : Type} {R : ℕ × A → ℕ × B → Prop} {a : List (ℕ × A)} {b : List (ℕ × B)}
    (h : List.Forall₂ (fun x y => y.1 = x.1 ∧ R x y) a b) : b.map Prod.fst = a.map Prod.fst := by
  induction h with
  | nil => rfl
  | cons h1 _ ih => rw [List.map_cons, List.map_cons, ih, h1.1]

theorem yields_beside {a : ℕ × Dig} {z : ℕ × Dig × Dig} {s s' : Tx} (h : Yields D (beside a) s z s') :
    s'.link = s.link ∧ s'.rows = s.rows ∧ s'.nodes = s.nodes ∧ z.1 = a.1 / 2 ∧
      a.2 = if a.1 % 2 = 0 then z.2.1 else z.2.2 := by
  obtain ⟨w, s1, h1, h2⟩ := yields_bind.1 h
  obtain ⟨-, rfl, rfl⟩ := yields_hint.1 h1
  obtain ⟨rfl, rfl⟩ := yields_pure.1 h2
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  by_cases e : a.1 % 2 = 0 <;> simp [e]

def PairedOk (known : List (ℕ × Dig)) (out : List (ℕ × Dig × Dig)) : Prop :=
  (out.map Prod.fst).Pairwise (· < ·) ∧
    (∀ y ∈ known, ∃ z ∈ out, z.1 = y.1 / 2 ∧ y.2 = if y.1 % 2 = 0 then z.2.1 else z.2.2) ∧
    ∀ z ∈ out, ∃ y ∈ known, z.1 = y.1 / 2

theorem yields_paired : ∀ (known : List (ℕ × Dig)) {out : List (ℕ × Dig × Dig)} {s s' : Tx},
    (known.map Prod.fst).Pairwise (· < ·) → Yields D (paired known) s out s' →
      s'.link = s.link ∧ s'.rows = s.rows ∧ s'.nodes = s.nodes ∧ PairedOk known out
  | [], out, s, s', _, h => by
    rw [paired] at h
    obtain ⟨rfl, rfl⟩ := yields_pure.1 h
    exact ⟨rfl, rfl, rfl, List.Pairwise.nil, by simp, by simp⟩
  | [a], out, s, s', _, h => by
    rw [paired] at h
    obtain ⟨z, s1, h1, h2⟩ := yields_bind.1 h
    obtain ⟨rfl, rfl⟩ := yields_pure.1 h2
    obtain ⟨e1, e2, e3, e4, e5⟩ := yields_beside h1
    refine ⟨e1, e2, e3, by simp, ?_, ?_⟩
    · simpa using ⟨e4, e5⟩
    · simpa using e4
  | a :: b :: l, out, s, s', hk, h => by
    rw [paired] at h
    simp only [List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map, forall_eq_or_imp,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hk
    obtain ⟨⟨hab, hal⟩, hbl, hl⟩ := hk
    split at h
    · rename_i hc
      obtain ⟨r, s1, h1, h2⟩ := yields_bind.1 h
      obtain ⟨rfl, rfl⟩ := yields_pure.1 h2
      obtain ⟨e1, e2, e3, p1, p2, p3⟩ := yields_paired l hl h1
      refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun i hi => ?_, p1⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
        obtain ⟨y, hy, e⟩ := p3 z hz
        have := hbl y hy
        show a.1 / 2 < z.1
        omega
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨_, List.mem_cons_self, rfl, by rw [if_pos hc.1]⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
          · show a.1 / 2 = y.1 / 2
            omega
          · rw [if_neg (by omega)]
        · obtain ⟨z, hz, e⟩ := p2 y hy
          exact ⟨z, List.mem_cons_of_mem _ hz, e⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨a, List.mem_cons_self, rfl⟩
        · obtain ⟨y, hy, e⟩ := p3 z hz
          exact ⟨y, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy), e⟩
    · rename_i hc
      obtain ⟨p, s1, h1, h⟩ := yields_bind.1 h
      obtain ⟨r, s2, h2, h3⟩ := yields_bind.1 h
      obtain ⟨rfl, rfl⟩ := yields_pure.1 h3
      obtain ⟨f1, f2, f3, f4, f5⟩ := yields_beside h1
      obtain ⟨e1, e2, e3, p1, p2, p3⟩ := yields_paired (b :: l)
        (by rw [List.map_cons, List.pairwise_cons]; exact ⟨by simpa using hbl, hl⟩) h2
      refine ⟨e1.trans f1, e2.trans f2, e3.trans f3, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨fun i hi => ?_, p1⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
        obtain ⟨y, hy, e⟩ := p3 z hz
        rw [f4, e]
        rcases List.mem_cons.1 hy with rfl | hy
        · omega
        · have := hbl y hy
          omega
      · intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact ⟨p, List.mem_cons_self, f4, f5⟩
        · obtain ⟨z, hz, e⟩ := p2 y hy
          exact ⟨z, List.mem_cons_of_mem _ hz, e⟩
      · intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨a, List.mem_cons_self, f4⟩
        · obtain ⟨y, hy, e⟩ := p3 z hz
          exact ⟨y, List.mem_cons_of_mem _ hy, e⟩

theorem yields_hashLeaf {tree : Compile.Tree} {x : ℕ × List Word} {y : ℕ × Dig} {s s' : Tx}
    (h : Yields D (hashLeaf tree x) s y s') : ∃ u, D (.leaf tree (leaf x.1) (cut x.2)) = some u ∧
      y = (x.1, dig u) ∧
      s' = { s with rows := fun i j => if i = tree ∧ j = leaf x.1 then some (cut x.2) else s.rows i j } := by
  obtain ⟨u, h1, h2⟩ := h
  cases h2
  exact ⟨u, h1, rfl, rfl⟩

def posOf (tree : Compile.Tree) (h i : ℕ) : Pos := ⟨tree, Fin.ofNat _ h, leaf i⟩

theorem yields_hashNode {tree : Compile.Tree} {k : ℕ} {x : ℕ × Dig × Dig} {y : ℕ × Dig} {s s' : Tx}
    (h : Yields D (hashNode tree k x) s y s') : ∃ u, D (.node (posOf tree k x.1) x.2.1 x.2.2) = some u ∧
      y = (x.1, dig u) ∧ s' = { s with nodes := fun q => if q = posOf tree k x.1 then some x.2 else s.nodes q } := by
  obtain ⟨u, h1, h2⟩ := h
  cases h2
  exact ⟨u, h1, rfl, rfl⟩

theorem yields_leaves (tree : Compile.Tree) : ∀ (rows : List (ℕ × List Word)) {ks : List (ℕ × Dig)} {s s' : Tx},
    rows.Pairwise (fun x y => leaf x.1 ≠ leaf y.1) → Yields D (rows.mapM (hashLeaf tree)) s ks s' →
      s'.link = s.link ∧ s'.nodes = s.nodes ∧
      (∀ i j, (i = tree → ∀ x ∈ rows, j ≠ leaf x.1) → s'.rows i j = s.rows i j) ∧
      (∀ x ∈ rows, s'.rows tree (leaf x.1) = some (cut x.2)) ∧
      List.Forall₂ (fun x y => y.1 = x.1 ∧ ∃ u, D (.leaf tree (leaf x.1) (cut x.2)) = some u ∧ y.2 = dig u) rows ks
  | [], ks, s, s', _, h => by
    obtain ⟨rfl, rfl⟩ := yields_mapM_nil.1 h
    exact ⟨rfl, rfl, fun _ _ _ => rfl, by simp, .nil⟩
  | x :: rows, ks, s, s', hp, h => by
    obtain ⟨y, s1, z, h1, h2, rfl⟩ := yields_mapM_cons.1 h
    obtain ⟨u, hu, rfl, rfl⟩ := yields_hashLeaf h1
    rw [List.pairwise_cons] at hp
    obtain ⟨e1, e2, e3, e4, e5⟩ := yields_leaves tree rows hp.2 h2
    refine ⟨e1, e2, fun i j hj => ?_, fun x' hx' => ?_, .cons ⟨rfl, u, hu, rfl⟩ e5⟩
    · rw [e3 i j fun e x' hx' => hj e x' (List.mem_cons_of_mem _ hx')]
      exact if_neg fun e => hj e.1 x List.mem_cons_self e.2
    · rcases List.mem_cons.1 hx' with rfl | hx'
      · rw [e3 tree _ fun _ => hp.1]
        exact if_pos ⟨rfl, rfl⟩
      · exact e4 x' hx'

theorem yields_nodes (tree : Compile.Tree) (k : ℕ) : ∀ (out : List (ℕ × Dig × Dig)) {ks : List (ℕ × Dig)} {s s' : Tx},
    out.Pairwise (fun x y => leaf x.1 ≠ leaf y.1) → Yields D (out.mapM (hashNode tree k)) s ks s' →
      s'.link = s.link ∧ s'.rows = s.rows ∧
      (∀ q, (∀ z ∈ out, q ≠ posOf tree k z.1) → s'.nodes q = s.nodes q) ∧
      (∀ z ∈ out, s'.nodes (posOf tree k z.1) = some z.2) ∧
      List.Forall₂ (fun z y => y.1 = z.1 ∧ ∃ u, D (.node (posOf tree k z.1) z.2.1 z.2.2) = some u ∧ y.2 = dig u)
        out ks
  | [], ks, s, s', _, h => by
    obtain ⟨rfl, rfl⟩ := yields_mapM_nil.1 h
    exact ⟨rfl, rfl, fun _ _ => rfl, by simp, .nil⟩
  | x :: out, ks, s, s', hp, h => by
    obtain ⟨y, s1, z, h1, h2, rfl⟩ := yields_mapM_cons.1 h
    obtain ⟨u, hu, rfl, rfl⟩ := yields_hashNode h1
    rw [List.pairwise_cons] at hp
    obtain ⟨e1, e2, e3, e4, e5⟩ := yields_nodes tree k out hp.2 h2
    refine ⟨e1, e2, fun q hq => ?_, fun x' hx' => ?_, .cons ⟨rfl, u, hu, rfl⟩ e5⟩
    · rw [e3 q fun x' hx' => hq x' (List.mem_cons_of_mem _ hx')]
      exact if_neg (hq x List.mem_cons_self)
    · rcases List.mem_cons.1 hx' with rfl | hx'
      · rw [e3 _ fun z hz e => hp.1 z hz (congrArg Pos.index e)]
        exact if_pos rfl
      · exact e4 x' hx'

def Waits (nodes : Pos → Option (Dig × Dig)) (tree : Compile.Tree) (k : ℕ) (known : List (ℕ × Dig)) (h : ℕ) (j : Index)
    (d : Dig) : Prop :=
  (h = k ∧ (j.val, d) ∈ known) ∨ ∃ p a b, nodes p = some (a, b) ∧ p.tree = tree ∧ p.height.val = h + 1 ∧
    p.index.val = j.val / 2 ∧ d = if j.val % 2 = 0 then a else b

structure Mid (D : Log) (s : Tx) (tree : Compile.Tree) (depth len k : ℕ) (known : List (ℕ × Dig)) : Prop where
  rows : ∀ j r, s.rows tree j = some r → r.1.length = len ∧
    ∃ u, D (.leaf tree j r) = some u ∧ Waits s.nodes tree k known 0 j (dig u)
  nodes : ∀ p a b, p.tree = tree → s.nodes p = some (a, b) → p.height ≠ 0 ∧ p.height.val ≤ k ∧
    ∃ u, D (.node p a b) = some u ∧ Waits s.nodes tree k known p.height.val p.index (dig u)
  sorted : (known.map Prod.fst).Pairwise (· < ·)
  small : ∀ i ∈ known.map Prod.fst, i < 2 ^ (depth - k)

theorem rising_inner {A : Type} {l : List (ℕ × A)} (hs : (l.map Prod.fst).Pairwise (· < ·))
    (hb : ∀ x ∈ l, x.1 < 2 ^ 32) : l.Pairwise fun x y => leaf x.1 ≠ leaf y.1 :=
  (List.pairwise_map.1 hs).imp_of_mem fun hx hy h => inner_ne (hb _ hx) (hb _ hy) h

theorem yields_height {tree : Compile.Tree} {depth len k : ℕ} {known known' : List (ℕ × Dig)} {s s' : Tx}
    (hd : depth ≤ 32) (hk : k < depth) (m : Mid D s tree depth len k known)
    (h : Yields D (paired known >>= fun out => out.mapM (hashNode tree (k + 1))) s known' s') :
    Mid D s' tree depth len (k + 1) known' ∧ s'.link = s.link ∧ s'.rows = s.rows ∧
      ∀ q : Pos, q.tree ≠ tree → s'.nodes q = s.nodes q := by
  obtain ⟨out, s1, h1, h2⟩ := yields_bind.1 h
  obtain ⟨e1, e2, e3, p1, p2, p3⟩ := yields_paired known m.sorted h1
  have hsm : ∀ z ∈ out, z.1 < 2 ^ (depth - (k + 1)) := fun z hz => by
    obtain ⟨y, hy, e⟩ := p3 z hz
    have := m.small y.1 (List.mem_map_of_mem hy)
    rw [show depth - k = depth - (k + 1) + 1 by omega, pow_succ] at this
    omega
  have h32 : ∀ z ∈ out, z.1 < 2 ^ 32 := fun z hz =>
    (hsm z hz).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨f1, f2, f3, f4, f5⟩ := yields_nodes tree (k + 1) out (rising_inner p1 h32) h2
  have hh : ∀ i, (posOf tree (k + 1) i).height.val = k + 1 := fun _ => Nat.mod_eq_of_lt (by omega)
  have old : ∀ p a b, p.tree = tree → s.nodes p = some (a, b) → s'.nodes p = some (a, b) := fun p a b hp e => by
    rw [f3 p fun z _ e' => ?_, e3, e]
    have := (m.nodes p a b hp e).2.1
    rw [e', hh] at this
    omega
  have lift : ∀ h j d, Waits s.nodes tree k known h j d → Waits s'.nodes tree (k + 1) known' h j d := by
    rintro h j d (⟨rfl, hm⟩ | ⟨p, a, b, q1, q2, q3⟩)
    · obtain ⟨z, hz, g1, g2⟩ := p2 _ hm
      exact .inr ⟨_, z.2.1, z.2.2, f4 z hz, rfl, hh _, (inner_val (h32 z hz)).trans g1, g2⟩
    · exact .inr ⟨p, a, b, old p a b q2 q1, q2, q3⟩
  have hfst := forall2_fst f5
  refine ⟨⟨fun j r hr => ?_, fun p a b hp e => ?_, hfst ▸ p1, fun i hi => ?_⟩, f1.trans e1, f2.trans e2,
    fun q hq => ?_⟩
  · obtain ⟨g1, u, g2, g3⟩ := m.rows j r (by rw [← e2, ← f2]; exact hr)
    exact ⟨g1, u, g2, lift _ _ _ g3⟩
  · by_cases hz : ∃ z ∈ out, p = posOf tree (k + 1) z.1
    · obtain ⟨z, hz, rfl⟩ := hz
      obtain ⟨y, hy, g1, u, g2, g3⟩ := forall2_left f5 z hz
      rw [f4 z hz] at e
      rw [Option.some.inj e] at g2
      refine ⟨fun e' => ?_, (hh _).le, u, g2, .inl ⟨hh _, ?_⟩⟩
      · have := hh z.1
        rw [e'] at this
        simp at this
      · rw [show (posOf tree (k + 1) z.1).index.val = z.1 from inner_val (h32 z hz), ← g1, ← g3]
        exact hy
    · rw [f3 p fun z hz' e' => hz ⟨z, hz', e'⟩, e3] at e
      obtain ⟨g1, g2, u, g3, g4⟩ := m.nodes p a b hp e
      exact ⟨g1, by omega, u, g3, lift _ _ _ g4⟩
  · rw [hfst] at hi
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
    exact hsm z hz
  · rw [f3 q fun z _ e => hq (congrArg Pos.tree e), e3]

theorem yields_heights {tree : Compile.Tree} {depth len : ℕ} (hd : depth ≤ 32) {top : List (ℕ × Dig)} {s' : Tx} :
    ∀ (n k : ℕ) (known : List (ℕ × Dig)) (s : Tx), k + n = depth → Mid D s tree depth len k known →
      Yields D ((List.range' (k + 1) n).foldlM
        (fun known h => paired known >>= fun out => out.mapM (hashNode tree h)) known) s top s' →
      Mid D s' tree depth len depth top ∧ s'.link = s.link ∧ s'.rows = s.rows ∧
        ∀ q : Pos, q.tree ≠ tree → s'.nodes q = s.nodes q
  | 0, k, known, s, e, m, h => by
    obtain ⟨rfl, rfl⟩ := yields_pure.1 h
    obtain rfl : k = depth := e
    exact ⟨m, rfl, rfl, fun _ _ => rfl⟩
  | n + 1, k, known, s, e, m, h => by
    obtain ⟨known', s1, h1, h2⟩ := yields_bind.1 h
    obtain ⟨m1, e1, e2, e3⟩ := yields_height hd (by omega) m h1
    obtain ⟨m2, f1, f2, f3⟩ := yields_heights hd n (k + 1) known' s1 (by omega) m1 h2
    exact ⟨m2, f1.trans e1, f2.trans e2, fun q hq => (f3 q hq).trans (e3 q hq)⟩

theorem climb_sound {D : Log} {tree : Compile.Tree} {depth len : ℕ} {rows : List (ℕ × List Word)} {root : Dig} {t t' : Tx}
    (h : Yields D (climb tree depth rows root) t () t') (hd : depth ≤ 32) (hl : len ≤ Nw)
    (hs : (rows.map Prod.fst).Pairwise (· < ·)) (hr : ∀ x ∈ rows, x.1 < 2 ^ depth ∧ x.2.length = len)
    (hb : Bare t tree) :
    Planted D t' tree depth len root ∧ (∀ x ∈ rows, t'.rows tree (leaf x.1) = some (cut x.2)) ∧
      t'.link = t.link ∧ ∀ i, i ≠ tree → Same t t' i := by
  obtain ⟨ks, s0, h0, h⟩ := yields_bind.1 h
  obtain ⟨top, s1, h1, h2⟩ := yields_bind.1 h
  obtain ⟨ht, rfl⟩ := yields_need.1 h2
  have h32 : ∀ x ∈ rows, x.1 < 2 ^ 32 := fun x hx =>
    (hr x hx).1.trans_le (Nat.pow_le_pow_right (by norm_num) hd)
  obtain ⟨e1, e2, e3, e4, e5⟩ := yields_leaves tree rows (rising_inner hs h32) h0
  have hfst := forall2_fst e5
  have m0 : Mid D s0 tree depth len 0 ks := by
    refine ⟨fun j r e => ?_, fun p a b hp e => ?_, hfst ▸ hs, fun i hi => ?_⟩
    · by_cases hj : ∃ x ∈ rows, j = leaf x.1
      · obtain ⟨x, hx, rfl⟩ := hj
        obtain ⟨y, hy, g1, u, g2, g3⟩ := forall2_left e5 x hx
        rw [e4 x hx] at e
        obtain rfl := Option.some.inj e
        refine ⟨?_, u, g2, .inl ⟨rfl, ?_⟩⟩
        · show (x.2.take Nw).length = len
          rw [List.length_take, (hr x hx).2, min_eq_right hl]
        · rw [inner_val (h32 x hx), ← g1, ← g3]
          exact hy
      · rw [e3 tree j fun _ x hx e' => hj ⟨x, hx, e'⟩, hb.1] at e
        cases e
    · rw [e2, hb.2 p hp] at e
      cases e
    · rw [hfst] at hi
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      exact (hr x hx).1
  obtain ⟨m, f1, f2, f3⟩ := yields_heights hd depth 0 ks s0 (Nat.zero_add _) m0 h1
  have done : ∀ k j d, Waits t'.nodes tree depth top k j d → Placed t'.nodes tree depth root k j d := by
    refine fun k j d => Or.imp_left fun ⟨g1, g2⟩ => ⟨g1, ?_, ?_⟩
    · have := m.small _ (List.mem_map_of_mem g2)
      rw [Nat.sub_self, pow_zero] at this
      exact Fin.ext (Nat.lt_one_iff.1 this)
    · have := List.mem_map_of_mem (f := Prod.snd) g2
      rw [ht] at this
      exact List.mem_singleton.1 this
  refine ⟨⟨fun j r e => ?_, fun p a b hp e => ?_⟩, fun x hx => by rw [f2, e4 x hx], f1.trans e1,
    fun i hi => ⟨?_, fun p hp => ?_⟩⟩
  · obtain ⟨g1, u, g2, g3⟩ := m.rows j r e
    exact ⟨g1, u, g2, done _ _ _ g3⟩
  · obtain ⟨g1, -, u, g2, g3⟩ := m.nodes p a b hp e
    exact ⟨g1, u, g2, done _ _ _ g3⟩
  · rw [f2]
    exact funext fun j => e3 i j fun e => (hi e).elim
  · rw [f3 p (hp ▸ hi), e2]

end Aggregate.Reader
