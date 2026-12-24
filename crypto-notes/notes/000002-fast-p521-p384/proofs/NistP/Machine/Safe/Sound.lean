import NistP.Machine.Safe.SumSound
/-! # Soundness of the safety checker -/
namespace Isa.Safe
open Isa.Core X86 Sym

variable {g : Cfg} {cx : Cx} {γ : Nat → W} {N : Names} {S : St} {s : State} {r0 : Loc → W} {nIn : Nat} {σ : Trie Off}

def Cx.at (cx : Cx) (M : Nat) : Cx := { cx with M }

theorem Cfg.WF.at (G : g.WF cx) (M : Nat) : g.WF (cx.at M) := ⟨G.loaded, G.outer, G.rs, G.al, G.code, G.data, G.sums⟩

theorem foldl_set_mem {α β : Type} (key : α → Nat) (val : α → β) {k : Nat} {v : β} : ∀ (l : List α) (t : Trie β),
    (l.foldl (fun t e => t.set (key e) (val e)) t).get k = some v → t.get k = some v ∨ ∃ e ∈ l, key e = k ∧ val e = v
  | [], _, h => Or.inl h
  | a :: l, t, h => by
    rcases foldl_set_mem key val l _ h with h | ⟨e, m, r⟩
    · rw [Trie.get_set] at h
      split at h
      · cases h; exact Or.inr ⟨a, List.mem_cons_self, Eq.symm ‹_›, rfl⟩
      · exact Or.inl h
    · exact Or.inr ⟨e, List.mem_cons_of_mem _ m, r⟩

theorem foldl_cell_mem {b k : Nat} {v : AV} : ∀ (l : List (Nat × Nat × AV)) (m : Trie (Trie AV)),
    cellOf (l.foldl (fun m e => setCell m e.1 e.2.1 e.2.2) m) b k = some v → cellOf m b k = some v ∨ (b, k, v) ∈ l
  | [], _, h => Or.inl h
  | a :: l, m, h => by
    rcases foldl_cell_mem l _ h with h | h
    · rw [cellOf_set] at h
      split at h
      · rename_i z; cases h; exact Or.inr (by rw [z.1, z.2]; exact List.mem_cons_self)
      · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The meaning of the names of a node. -/
def rename (nIn : Nat) (σ : Trie Off) (γ : Nat → W) : Nat → W := fun i => (image nIn σ (.g i)).val γ

theorem val_rename (o : Off) : o.val (rename nIn σ γ) = (image nIn σ o).val γ := by cases o <;> rfl

theorem sameOff_val (h : N.Ok cx γ) {a b : Off} (e : sameOff N a b = true) : a.val γ = b.val γ := by
  simp only [sameOff, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
  rcases e with rfl | ⟨e1, e2⟩
  · rfl
  · obtain ⟨v, e1⟩ := Option.isSome_iff_exists.1 e1
    rw [eq_of_exact h e1, eq_of_exact h (e2 ▸ e1)]

theorem Off.in_of_lt {o : Off} {n : Nat} (h : o.lt n = true) : o.In n := by
  cases o
  · trivial
  · simpa [Off.lt, Off.In] using h

theorem matchAV_is {rs : List Region} (nw : ∀ r ∈ rs, (cx.β r.base).toNat + r.hi ≤ 2 ^ 64) (h : N.Ok cx γ) {t v : AV} {x : W} {n M : Nat}
    (m : matchAV rs nIn σ N t v = true) (i : v.Is cx γ N.next x)
    (b : t.offs.all (·.lt n) = true) : t.Is (cx.at M) (rename nIn σ γ) n x := by
  unfold matchAV at m
  split at m
  · trivial
  all_goals try simp only [AV.offs, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at b m
  · rename_i a _ _ _
    have l := (h.fact a).lo
    have := of_decide_eq_true m.1.1
    exact ⟨Off.in_of_lt b, by rw [val_rename, sameOff_val h m.2, m.1.2]; exact (i.2.2 (by omega)).1⟩
  · exact ⟨Off.in_of_lt b, by rw [val_rename, sameOff_val h m]; exact i.2⟩
  · exact ⟨Off.in_of_lt b, by rw [val_rename, sameOff_val h m.2, m.1]; exact i.2⟩
  · exact m ▸ i
  · exact ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, by simp only [val_rename, sameOff_val h m.1, sameOff_val h m.2]; exact i.2⟩
  · obtain ⟨⟨⟨rfl, rfl⟩, m1⟩, m2⟩ := m
    exact ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, by simp only [val_rename, sameOff_val h m1, sameOff_val h m2]; exact i.2⟩
  · rename_i a _ _ _ _ d
    obtain ⟨⟨⟨⟨rfl, m1⟩, m2⟩, m3⟩, m4⟩ := m
    have l1 := (h.fact (image nIn σ a)).lo
    have l2 := (h.fact d).lo
    simp only [decide_eq_true_eq] at m1 m3
    refine ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, fun e => ?_, fun _ => ⟨by rw [val_rename, sameOff_val h m2]; exact i.2, fun e => ?_⟩⟩
    · rw [val_rename] at e; omega
    · have := below_val nw m4 (h.fact d).hi
      rw [← i.2, e] at this; simp at this; omega
  · rename_i a _ _ _ _
    have l := (h.fact (image nIn σ a)).hi
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at m
    refine ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, fun e => ?_, fun e => ?_⟩ <;> rw [val_rename] at e
    · exact m.elim (fun m => by rw [i.2, eq_of_exact h m.2]; rfl) (by omega)
    · exact m.elim (fun m => by have := h.exact m.1; omega) (by omega)
  · rename_i a _ _ _ _ _ _
    have l := (h.fact (image nIn σ a)).hi
    have := of_decide_eq_true m
    exact ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, fun e => by rw [val_rename] at e; omega, fun e => by rw [val_rename] at e; omega⟩
  · exact ⟨Off.in_of_lt b, by simp only [Cond.Holds, val_rename, sameOff_val h m]; exact i.2⟩
  · exact ⟨Off.in_of_lt b, by simp only [Cond.Holds, val_rename, sameOff_val h m]; exact i.2⟩
  · exact ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, by simp only [Cond.Holds, val_rename, sameOff_val h m.1, sameOff_val h m.2]; exact i.2⟩
  · exact ⟨⟨Off.in_of_lt b.1, Off.in_of_lt b.2⟩, by simp only [Cond.Holds, val_rename, sameOff_val h m.1, sameOff_val h m.2]; exact i.2⟩
  · cases m

theorem factOk_holds (h : N.Ok cx γ) {e : Nat × Fact} {n M : Nat} (k : factOk nIn σ N e = true)
    (z : (e.2.zeq.all fun z => z.1.lt n && z.2.lt n) = true) :
    Fact.Holds M (rename nIn σ γ) n { e.2 with rel := 0, full := false, plus := none } (rename nIn σ γ e.1) := by
  have f := h.fact (image nIn σ (.g e.1))
  simp only [factOk, Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := k
  have := f.lo; have := f.hi
  refine ⟨k1.trans f.lo, f.hi.trans k2, ?_, by simp, by simp, fun a b q => ?_, by simp, by simp,
    bits_of fun j t => bit_of (beq_iff_eq.1 k0) (by
      split
      · rwa [show (N.fact (image nIn σ (.g e.1))).lo = (rename nIn σ γ e.1).toNat by simp only [rename]; omega]
      · exact bit_of f.bits t)⟩
  · split at k3
    · rw [show (rename nIn σ γ e.1).toNat = (N.fact (image nIn σ (.g e.1))).lo by simp only [rename]; omega]
      exact beq_iff_eq.1 k3
    · simp only [Bool.and_eq_true, beq_iff_eq] at k3
      exact Eq.trans (f.res.of_dvd (Nat.dvd_of_mod_eq_zero k3.1)) k3.2
  · simp only at q
    rw [q] at k4 z
    simp only [Option.all_some, Bool.and_eq_true] at z
    split at k4
    · cases ‹some _ = none›
    · rename_i q1 q2
      cases q1
      simp only [Bool.and_eq_true] at k4
      refine ⟨Off.in_of_lt z.1, Off.in_of_lt z.2, ?_⟩
      rw [val_rename, val_rename, sameOff_val h k4.1, sameOff_val h k4.2]
      exact (f.zeq _ _ q2).2.2
    · cases k4

def Node.level (n : Node) (γ : Nat → W) : Nat :=
  match n.measure with
  | some t => (γ t).toNat
  | none => 0

theorem soft_is (h : N.Ok cx γ) {v : AV} {x : W} (i : v.Is cx γ N.next x) : (soft N v).Is cx γ N.next x := by
  unfold soft; split
  · exact i
  · exact norm_is h i

theorem covers_sound {n : Node} (G : g.WF cx) (R : Rel g cx r0 γ S s) (wf : n.wf g nIn = true) (c : n.covers g.rs nIn σ S = true) :
    Rel g (cx.at (n.level (rename nIn σ γ))) r0 (rename nIn σ γ) n.state s := by
  simp only [Node.wf, Node.covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at wf c
  obtain ⟨⟨⟨⟨⟨_, _⟩, w1⟩, w2⟩, w3⟩, w4⟩ := wf
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  have base : ∀ i f, (n.facts.foldl (fun t e => t.set e.1 { e.2 with rel := 0, full := false, plus := none }) Trie.nil).get i = some f →
      i < n.next ∧ f.rel = 0 ∧ f.Holds (n.level (rename nIn σ γ)) (rename nIn σ γ) n.next (rename nIn σ γ i) := fun i f q => by
    rcases foldl_set_mem (·.1) (fun e : Nat × Fact => { e.2 with rel := 0, full := false, plus := none }) _ _ q with q | ⟨e, m, rfl, rfl⟩
    · cases q
    · exact ⟨(w3 e m).1, rfl, factOk_holds R.names (c4 e m) (w3 e m).2⟩
  refine ⟨⟨fun i f q => ?_, by simp [Node.state], by simp [Node.state]⟩, fun l => ?_, fun b k v q => ?_, ?_, R.data, R.high⟩
  · simp only [Node.state] at q ⊢
    split at q
    · rename_i t mt
      rw [Trie.get_set] at q
      split at q
      · subst i; cases q
        rw [mt] at w4
        refine ⟨of_decide_eq_true w4, ?_⟩
        have f : Fact.Holds (n.level (rename nIn σ γ)) (rename nIn σ γ) n.next
            (((n.facts.foldl (fun t e => t.set e.1 { e.2 with rel := 0, full := false, plus := none }) Trie.nil).get t).getD {})
            (rename nIn σ γ t) := by
          cases w : (n.facts.foldl (fun t e => t.set e.1 { e.2 with rel := 0, full := false, plus := none }) Trie.nil).get t with
          | none => exact holds_default _
          | some f => exact (base t f w).2.2
        exact ⟨f.lo, f.hi, f.res, fun _ => by simp [Cx.at, Node.level, mt], by simp, f.zeq, f.full, f.plus, f.bits⟩
      · exact ⟨(base i f q).1, (base i f q).2.2⟩
    · exact ⟨(base i f q).1, (base i f q).2.2⟩
  · cases q : n.state.regs.get l with
    | none => trivial
    | some v =>
      rcases foldl_set_mem (fun e : Loc × AV => e.1) (·.2) n.regs .nil q with q | ⟨e, m, rfl, rfl⟩
      · cases q
      · exact matchAV_is G.nowrap R.names (c2 e m) (norm_is R.names (R.regs _)) (List.all_eq_true.2 (w1 e m))
  · rcases foldl_cell_mem _ _ q with q | m
    · cases q
    · refine ⟨(w2 _ m).1.2, matchAV_is G.nowrap R.names (c3 _ m) (soft_is R.names ?_) (List.all_eq_true.2 (w2 _ m).1.1)⟩
      cases w : S.cell b k with
      | none => trivial
      | some a => exact (R.cells b k a w).2
  · have := R.rip; rw [c1] at this; exact this

theorem allFrom_get {α : Type} {f : Nat → α → Bool} : ∀ {l : List α} {k i : Nat} {a : α}, allFrom f k l = true →
    l[i]? = some a → f (k + i) a = true
  | [], _, _, _, _, h => by cases h
  | b :: l, k, 0, a, h, e => by cases e; exact (Bool.and_eq_true_iff.1 h).1
  | b :: l, k, i + 1, a, h, e => by
    have := allFrom_get (Bool.and_eq_true_iff.1 h).2 (show l[i]? = some a from e)
    rwa [show k + 1 + i = k + (i + 1) by omega] at this

theorem le_sum : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | b :: l, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum h; simp; omega

def rank (l : List Node) (i : Nat) (n : Node) (γ : Nat → W) : Nat :=
  (((l.map (·.group)).sum - n.group) * 2 ^ 64 + n.level γ) * (l.length + 1) + (l.length - i)

theorem level_lt (n : Node) (γ : Nat → W) : n.level γ < 2 ^ 64 := by
  unfold Node.level; split
  · exact (γ _).isLt
  · decide

theorem lex_lt {a a' b b' k : Nat} (hb : b' < k) (h : a' < a ∨ (a' ≤ a ∧ b' < b)) : a' * k + b' < a * k + b := by
  rcases h with h | ⟨h, h'⟩
  · have := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right k h; omega

/-- The run has reached an exit state. -/
def Done (j : Job) (g : Cfg) (cx : Cx) (r0 : Loc → W) (x : List W) (s : State) : Prop :=
  ∃ S γ M, Rel g (cx.at M) r0 γ S s ∧ exitOk j S = true ∧ ∀ i, i < j.nIn → γ i = x.getD i 0

def AtNode (j : Job) (g : Cfg) (cx : Cx) (r0 : Loc → W) (x : List W) (k : Nat) (s : State) : Prop :=
  ∃ i n γ, j.nodes[i]? = some n ∧ rank j.nodes i n γ = k ∧ Rel g (cx.at (n.level γ)) r0 γ n.state s ∧
    ∀ i, i < j.nIn → γ i = x.getD i 0

theorem rename_in {x : List W} (h : ∀ i, i < nIn → γ i = x.getD i 0) (i : Nat) (k : i < nIn) : rename nIn σ γ i = x.getD i 0 := by
  simp only [rename, image, k, ite_true, Off.val, h i k]

theorem nodes_sound {j : Job} {x : List W} (G : g.WF cx) (h : allFrom (nodeOk j g (Trie.ofList j.nodes)) 0 j.nodes = true) :
    ∀ k s, AtNode j g cx r0 x k s → Reach cx.env g.p g.c cx.β s (Done j g cx r0 x) := by
  refine Reach.loop ?_
  rintro k s ⟨i, n, γ, hn, rfl, R, hx⟩
  have ok := allFrom_get h hn
  rw [Nat.zero_add] at ok
  simp only [nodeOk, Bool.and_eq_true] at ok
  obtain ⟨wf, ok⟩ := ok
  split at ok
  · cases ok
  rename_i l q
  refine (runA_sound (G.at _) _ R q).mono ?_
  rintro s' ⟨S1, m1, γ1, e1, R1⟩
  obtain ⟨S2, m2, _, R2⟩ := splitA_mem R1 n.split
  have lim : j.nIn ≤ n.next := by
    simp only [Node.wf, Bool.and_eq_true, decide_eq_true_eq] at wf; exact wf.1.1.1.1.1
  have hx1 : ∀ i, i < j.nIn → γ1 i = x.getD i 0 := fun i hi => (e1.2 i (Nat.lt_of_lt_of_le hi lim)).trans (hx i hi)
  rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 ok S2 (List.mem_flatMap.2 ⟨S1, m1, m2⟩)) with d | d
  · exact Or.inl ⟨S2, γ1, _, R2, d, hx1⟩
  · obtain ⟨t, _, d⟩ := List.any_eq_true.1 d
    simp only [edgeOk, Trie.get_ofList] at d
    split at d
    · cases d
    rename_i nt ht
    simp only [Bool.and_eq_true] at d
    have wt : nt.wf g j.nIn = true := (Bool.and_eq_true_iff.1 (allFrom_get h ht)).1
    refine Or.inr ⟨_, ?_, t, nt, _, ht, rfl, covers_sound (cx := cx.at (n.level γ)) (G.at _) R2 wt d.1, rename_in hx1⟩
    have g1 := le_sum (List.mem_map_of_mem (f := (·.group)) (List.mem_of_getElem? ht))
    have t1 := (List.getElem?_eq_some_iff.1 ht).1
    refine lex_lt (by omega) ?_
    rcases Bool.or_eq_true_iff.1 d.2 with a | a
    · exact Or.inl (lex_lt (level_lt _ _) (Or.inl (by have := of_decide_eq_true a; omega)))
    · simp only [Bool.and_eq_true, beq_iff_eq] at a
      obtain ⟨a1, a2⟩ := a
      rw [a1]
      split at a2
      · rename_i m1 m2
        exact Or.inr ⟨by simp [Node.level, m1, m2], by have := of_decide_eq_true a2; omega⟩
      · rename_i y m1 m2
        have f := R2.names.fact (image j.nIn (nt.bind j.nIn S2) (.g y))
        have lv : nt.level (rename j.nIn (nt.bind j.nIn S2) γ1) = ((image j.nIn (nt.bind j.nIn S2) (.g y)).val γ1).toNat := by
          simp only [Node.level, m2, rename]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at a2
        rw [lv]
        rcases a2 with a2 | a2
        · have : _ < n.level γ := f.lt (by omega)
          exact Or.inl (by omega)
        · have : _ ≤ n.level γ := f.le (by omega)
          exact Or.inr ⟨by omega, by omega⟩
      · cases a2

theorem sumsTrie_get : ∀ {l : List Sum} {i k}, (sumsTrie l).get i = some k → ∀ u ∈ k, u ∈ l
  | [], _, _, h, _, _ => by simp [sumsTrie] at h
  | a :: t, i, k, h, u, hu => by
    simp only [sumsTrie, Trie.get_set] at h
    split at h
    · cases h
      rcases List.mem_cons.1 hu with rfl | hu
      · exact List.mem_cons_self ..
      · cases e : (sumsTrie t).get a.c.entry with
        | none => rw [e] at hu; cases hu
        | some k => rw [e] at hu; exact List.mem_cons_of_mem _ (sumsTrie_get e u hu)
    · exact List.mem_cons_of_mem _ (sumsTrie_get h u hu)

theorem ownVal_is {v : Val} {x y : List W} {w : W} {n : Nat} (i : v.Is cx.env cx.β x y w) (b : ∀ k, v = .inp k → k < n) :
    (ownVal v).Is cx (fun k => x.getD k 0) n w := by
  cases v with
  | c v => exact ⟨trivial, i⟩
  | ptr b o => exact ⟨trivial, i⟩
  | code j => exact i
  | inp k => exact ⟨b k rfl, i⟩
  | _ => trivial

theorem is_of_own (h : N.Ok cx γ) {v : Val} {a : AV} {x y : List W} {w : W} (m : matchAV [] nIn .nil N (ownVal v) a = true)
    (t : ownVal v ≠ .top) (i : a.Is cx γ N.next w) (hx : ∀ k, k < nIn → γ k = x.getD k 0) (b : ∀ k, v = .inp k → k < nIn) :
    v.Is cx.env cx.β x y w := by
  have := matchAV_is (n := nIn) (M := 0) (by simp) h m i (by cases v <;> simp [ownVal, AV.offs, Off.lt]; exact b _ rfl)
  cases v with
  | c v => exact this.2
  | ptr b o => exact this.2
  | code j => exact this
  | inp k => exact this.2.trans (rename_in hx k (b k rfl))
  | _ => exact absurd rfl t

theorem start_regs {l : Loc} {v : AV} : ∀ (p : List (Place × Val)) (t : Trie AV),
    (p.foldl (fun t e => match e.1 with | .reg l => t.set l (ownVal e.2) | _ => t) t).get l = some v →
      t.get l = some v ∨ ∃ w, (Place.reg l, w) ∈ p ∧ v = ownVal w
  | [], _, h => Or.inl h
  | (pl, w) :: p, t, h => by
    rcases start_regs p _ h with h | ⟨w, m, r⟩
    · cases pl with
      | reg a =>
        simp only [Trie.get_set] at h
        split at h
        · rename_i z; rw [z]; exact Or.inr ⟨w, List.mem_cons_self, (Option.some.inj h).symm⟩
        · exact Or.inl h
      | cell => exact Or.inl h
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ m, r⟩

theorem start_cells {b k : Nat} {v : AV} : ∀ (p : List (Place × Val)) (m : Trie (Trie AV)),
    cellOf (p.foldl (fun m e => match e.1 with | .cell b k => setCell m b k (ownVal e.2) | _ => m) m) b k = some v →
      cellOf m b k = some v ∨ ∃ w, (Place.cell b k, w) ∈ p ∧ v = ownVal w
  | [], _, h => Or.inl h
  | (pl, w) :: p, t, h => by
    rcases start_cells p _ h with h | ⟨w, m, r⟩
    · cases pl with
      | reg a => exact Or.inl h
      | cell b' k' =>
        simp only [cellOf_set] at h
        split at h
        · rename_i z; cases h; exact Or.inr ⟨w, by rw [z.1, z.2]; exact List.mem_cons_self, rfl⟩
        · exact Or.inl h
    · exact Or.inr ⟨w, List.mem_cons_of_mem _ m, r⟩

def ownAt (β : Nat → W) (s : State) : Place → W
  | .reg l => s.reg l
  | .cell b k => wd β s.mem b (8 * k)

theorem at_is (R : Rel g cx r0 γ S s) (pl : Place) : (S.at pl).Is cx γ S.N.next (ownAt cx.β s pl) := by
  cases pl with
  | reg l => exact R.regs l
  | cell b k =>
    simp only [St.at]
    cases w : S.cell b k with
    | none => trivial
    | some a => exact (R.cells b k a w).2

theorem place_of_own {env β rs x y} {e : Place × Val} (h : e.2.Is env β x y (ownAt β s e.1)) : Place.Is env β rs x y s e := by
  obtain ⟨pl, v⟩ := e
  cases pl with
  | reg l => exact h
  | cell b k => exact ⟨_, h, fun _ _ j hj _ => by rw [ownAt, wd_eq_rd]; exact (byteOf_rd _ _ _ _ 8 j hj (Nat.le_refl _)).symm⟩

theorem check1_sound {env : Env} {p : Program} {j : Job} (hl : Loaded env p) (h : check1 (tables p) j = true)
    (hs : ∀ u ∈ j.sums, u.Usable env p) : j.u.Holds env p := fun β x s u L pre px => by
  simp only [check1, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨tidy, po⟩, ts⟩, pc⟩, ib⟩, first⟩, all⟩ := h
  simp only [ownOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at tidy
  obtain ⟨t1, t5⟩ := tidy
  let cx : Cx := ⟨env, β, 0⟩
  have G : (j.cfg (tables p)).WF cx := by
    refine ⟨hl, ⟨L, rfl, fun _ h => h, fun _ h => h, t5⟩, rfl, fun a ha => ?_, fun i => ?_, fun i => ?_,
      fun i l e v hv => ⟨hs v (sumsTrie_get e v hv), ts v (sumsTrie_get e v hv)⟩⟩
    · rcases List.mem_append.1 ha with ha | ha
      · exact L.align a ha
      · obtain ⟨i, d, hd, rfl⟩ := dataAligns_mem ha
        simpa using (L.data i d hd).2
    · simp only [Job.cfg, tables, Trie.get_ofList, List.getElem?_map]
      cases p.code[i]? <;> rfl
    · simp [Job.cfg, tables]
  have inp : ∀ e ∈ j.u.c.pre, ∀ k, e.2 = .inp k → k < j.nIn := fun e he k q => by
    have := t1 e he
    rw [q] at this
    exact (List.getElem?_eq_some_iff.1 (beq_iff_eq.1 this)).1
  have R0 : Rel (j.cfg (tables p)) cx s.reg (fun k => x.getD k 0) j.start s := by
    refine ⟨⟨fun i f q => ?_, by simp [Job.start], by simp [Job.start]⟩, fun l => ?_, fun b k v q => ?_, pre.rip, pre.data, fun _ _ => rfl⟩
    · rcases foldl_set_mem (fun e : Nat × Nat × Nat => e.1) (fun e => ({ lo := e.2.1, hi := e.2.2 } : Fact)) j.u.inB .nil q with q | ⟨e, m, rfl, rfl⟩
      · cases q
      · exact ⟨ib e m, Fact.plain (px e m).1 (px e m).2 Nat.modEq_one rfl rfl rfl⟩
    · cases q : j.start.regs.get l with
      | none => trivial
      | some v =>
        rcases start_regs _ _ q with q | ⟨w, m, rfl⟩
        · cases q
        · exact ownVal_is (cx := cx) (pre.places _ m) (inp _ m)
    · rcases start_cells _ _ q with q | ⟨w, m, rfl⟩
      · cases q
      · obtain ⟨r, hr, rb, r1, r2, _⟩ := accOk_iff.1 (pc _ m)
        obtain ⟨y, y1, y2⟩ := pre.places _ m
        refine ⟨accOk_iff.2 ⟨r, List.mem_append_right _ hr, rb, r1, r2, by simp⟩, ?_⟩
        rw [wd_of_bytes fun i hi => y2 r (List.mem_append_right _ hr) i hi ⟨rb, by omega, by omega⟩]
        exact ownVal_is (cx := cx) y1 (inp _ m)
  split at first
  case h_2 => cases first
  rename_i n rest hn
  have h0 : j.nodes[0]? = some n := by rw [hn]; rfl
  have wf : n.wf (j.cfg (tables p)) j.nIn = true := (Bool.and_eq_true_iff.1 (allFrom_get all h0)).1
  obtain ⟨k, s', tr, run, safe, ⟨md, _⟩, S, γ, M, R, ex, hx⟩ :=
    nodes_sound (x := x) G all _ s ⟨0, n, _, h0, rfl, covers_sound G R0 wf first, rename_in fun _ _ => rfl⟩ u
  simp only [exitOk, postOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, List.mem_range] at ex po
  obtain ⟨⟨⟨x1, x2⟩, x3⟩, x4⟩ := ex
  obtain ⟨⟨⟨p0, p1⟩, p2⟩, p3⟩ := po
  have key : ∀ pl : Place, ((j.u.c.post.foldl (fun t e => t.set (pkey e.1) ()) Trie.nil).get (pkey pl)).isSome = true →
      ∃ e ∈ j.u.c.post, (pkey e.1) = (pkey pl) := fun pl q => by
    obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 q
    rcases foldl_set_mem (fun e : Place × Val => (pkey e.1)) (fun _ => ()) _ _ q with q | ⟨e, m, a, _⟩
    · cases q
    · exact ⟨e, m, a⟩
  refine ⟨k, s', tr, (j.u.c.outPlaces j.u.nOut).map (ownAt β s'), run, ⟨?_, fun e he => place_of_own ?_, fun l hl => ?_, fun a => ?_⟩,
    ⟨by simp [Contract.outPlaces], fun e he => ?_⟩, safe⟩
  · exact is_of_own (cx := cx.at M) R.names x1 x2 R.rip hx fun k q => by rw [q] at p0; exact of_decide_eq_true p0
  · have q := (p3 e he).2
    by_cases kept : e ∈ j.u.c.kept
    · exact is_of_own (cx := cx.at M) R.names (x3 e kept).2 (x3 e kept).1 (at_is R e.1) hx fun k z => by
        rw [z] at q; exact of_decide_eq_true q
    · simp only [Contract.kept, List.mem_filter, he, true_and] at kept
      split at kept
      · rename_i k z
        rw [z] at q ⊢
        show _ = _
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, beq_iff_eq.1 q]; rfl
      · rename_i z; rw [z]; trivial
      · exact absurd rfl kept
  · refine R.high l (Nat.le_of_not_lt fun c => ?_)
    obtain ⟨⟨pl, v⟩, m, a⟩ := key (.reg l) (p1 l c)
    cases pl with
    | reg l' => simp only [pkey] at a; exact hl v ((Nat.eq_of_mul_eq_mul_left (by decide) a : l' = l) ▸ m)
    | cell => simp only [pkey] at a; omega
  · rcases md a with q | ⟨r, hr, o, o1, o2, q⟩
    · exact Or.inl q
    · have w := List.mem_filter.1 hr
      refine Or.inr ⟨r, w.1, w.2, o, ⟨rfl, o1, o2⟩, q, ?_⟩
      obtain ⟨⟨pl, v⟩, m, a⟩ := key (.cell r.base (r.lo / 8 + (o / 8 - r.lo / 8))) ((p2 r hr).2 _ (by omega))
      have lim := (p2 r hr).1
      cases pl with
      | reg l' => simp only [pkey] at a; omega
      | cell b k =>
        have := (p3 _ m).1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        simp only [pkey] at a
        exact ⟨v, (show b = r.base by omega) ▸ (show k = o / 8 by omega) ▸ m⟩
  · have q := x4 e he
    split at q
    · rename_i o z
      obtain ⟨pl, z1, z2⟩ := Option.map_eq_some_iff.1 z
      have i := at_is R pl
      rw [z2] at i
      simp only [Bool.and_eq_true, decide_eq_true_eq] at q
      have := (R.names.fact o).lo; have := (R.names.fact o).hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, z1, Option.map_some, Option.getD_some, show ownAt β s' pl = _ from i.2]
      omega
    · cases q

/-- STATUS: If the safety checker accepts a certificate and the contracts that it applies hold, the code ends without fault for all
inputs within the stated bounds, touches only the named memory, and keeps what the contract says it keeps. -/
theorem check_sound {env : Env} {p : Program} {j : Job} (hl : Loaded env p) (h : check p j = true)
    (hs : ∀ u ∈ j.sums, u.Usable env p) : j.u.Holds env p := by
  unfold check checkWith at h
  split at h
  · exact check1_sound hl h hs
  rename_i f0
  split at h
  case h_2 => cases h
  rename_i b m r rest ha
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨m0, dv⟩, len⟩, all⟩ := h
  intro β x s u L pre px
  have al : (β b).toNat % m = r := L.align (b, m, r) (ha ▸ List.mem_cons_self)
  have lt : (β b).toNat % j.finer / m < j.cases.length := by
    rw [len]
    exact Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero dv) (Nat.mod_lt _ (by omega))
  have ok := allFrom_get all (List.getElem?_eq_getElem lt)
  rw [Nat.zero_add] at ok
  obtain ⟨n, s', tr, y, a1, a2, a3, a4⟩ := check1_sound hl ok hs β x s u
    ⟨L.data, L.nowrap, fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · rw [← al, ← Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero dv)]; exact (Nat.div_add_mod _ _).symm
      · exact L.align a ha, L.sep⟩ ⟨pre.rip, pre.data, pre.places⟩ px
  exact ⟨n, s', tr, y, a1, ⟨a2.rip, a2.places, a2.regs, a2.mem⟩, a3, a4⟩

theorem Sum.Holds.usable {env p} {u : Sum} (h : u.Holds env p) : u.Usable env p :=
  ValidR.mono h (fun _ a => a) fun _ _ _ r => r.2

/-- A contract of the symbolic executor without assumptions can be applied. -/
theorem Sum.usable_of_valid {env p c f P} (h : Valid env p c f P) (t : ∀ x, P x) : Sum.Usable env p ⟨c, [], 0, []⟩ :=
  h.toR.mono (fun x _ => t x) fun _ _ _ _ => by simp [InBounds]

end Isa.Safe
