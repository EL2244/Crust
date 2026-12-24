import Sylvanite.Proof.Math.Sponge.Defs
/-! The invariant of the simulator's tables while no fresh capacity value repeats an old one. -/
namespace Sylvanite.Sponge
variable {M R C : Type} (S : Sponge M R C) [DecidableEq M] {l : ℕ}

/-- The capacity values in use. -/
def caps (t : Tab R C) : List C := S.iv.2 :: (t.pairs.map (·.1.2) ++ t.pairs.map (·.2.2))

/-- The node that the pair `e` adds below `n`. -/
abbrev child (n : Node R C) (e : (R × C) × (R × C)) : Node R C :=
  ⟨e.2.2, n.path ++ [S.xor n.out e.1.1], e.2.1⟩

structure Inv (l : ℕ) (t : Tab R C) (L : Log M fun _ => R) : Prop where
  ins : (t.pairs.map Prod.fst).Nodup
  outs : (t.pairs.map Prod.snd).Nodup
  paths : (t.nodes.map Node.path).Nodup
  capInj : ∀ n ∈ t.nodes, ∀ n' ∈ t.nodes, n.cap = n'.cap → n = n'
  capIn : ∀ n ∈ t.nodes, n.cap ∈ S.caps t
  root : ⟨S.iv.2, [], S.iv.1⟩ ∈ t.nodes
  abs : ∀ π, Extends π t → ∀ n ∈ t.nodes, S.absorb π n.path = (n.out, n.cap)
  closed : ∀ e ∈ t.pairs, ∀ n ∈ t.nodes, n.cap = e.1.2 → n.path.length < l →
    S.child n e ∈ t.nodes
  parent : ∀ n' ∈ t.nodes, n'.path = [] ∨
    ∃ n ∈ t.nodes, ∃ e ∈ t.pairs, n.cap = e.1.2 ∧ n'.path = (S.child n e).path
  log : ∀ n ∈ t.nodes, ∀ m, S.unpad n.path = some m → L.get m = some n.out

/-- Some node has the padded message as its path. -/
def Seen (t : Tab R C) (m : M) : Prop := ∃ n ∈ t.nodes, n.path = S.pad m

omit [DecidableEq M] in
theorem length_caps (t : Tab R C) : (S.caps t).length = 2 * t.pairs.length + 1 := by
  simp [caps]; omega

omit [DecidableEq M] in
theorem xor_inj {a b b' : R} (h : S.xor a b = S.xor a b') : b = b' := by
  rw [← S.xor_xor a b, h, S.xor_xor]

theorem inv_start : S.Inv l S.start [] := by
  have : S.unpad [] = none := Option.eq_none_iff_forall_ne_some.2 fun m e =>
    S.pad_ne m ((S.unpad_iff _ _).1 e)
  constructor <;> simp [start, caps, absorb, this]

variable {S} {t : Tab R C} {L L' : Log M fun _ => R}

omit [DecidableEq M] in
theorem mem_caps_in {e} (he : e ∈ t.pairs) : e.1.2 ∈ S.caps t :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem he))

omit [DecidableEq M] in
theorem mem_caps_out {e} (he : e ∈ t.pairs) : e.2.2 ∈ S.caps t :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))

omit [DecidableEq M] in
theorem caps_cons {c e ns} (h : c ∈ S.caps t) : c ∈ S.caps ⟨e :: t.pairs, ns⟩ := by
  simp only [caps, List.mem_cons, List.mem_append, List.map_cons] at h ⊢
  tauto

theorem Inv.mono (h : S.Inv l t L) (hL : L.Le L') : S.Inv l t L' :=
  { h with log := fun n hn m e => hL _ _ (h.log n hn m e) }

/-- A new pair that extends no path. -/
theorem Inv.free (h : S.Inv l t L) {x y : R × C} (hx : x ∉ t.pairs.map Prod.fst)
    (hy : y ∉ t.pairs.map Prod.snd) (hn : ∀ n ∈ t.nodes, n.cap = x.2 → l ≤ n.path.length) :
    S.Inv l { t with pairs := (x, y) :: t.pairs } L where
  ins := List.nodup_cons.2 ⟨hx, h.ins⟩
  outs := List.nodup_cons.2 ⟨hy, h.outs⟩
  paths := h.paths
  capInj := h.capInj
  capIn n m := caps_cons (h.capIn n m)
  root := h.root
  abs π e := h.abs π fun a ha => e a (List.mem_cons_of_mem _ ha)
  closed e he n m c d := by
    rcases List.mem_cons.1 he with rfl | he
    · exact absurd d (hn n m c).not_gt
    · exact h.closed e he n m c d
  parent n' m := (h.parent n' m).imp_right fun ⟨n, a, e, b, c⟩ =>
    ⟨n, a, e, List.mem_cons_of_mem _ b, c⟩
  log := h.log

/-- A new pair below the node `n`, with a fresh capacity value. -/
theorem Inv.node (h : S.Inv l t L) {x y : R × C} {n : Node R C} (hx : x ∉ t.pairs.map Prod.fst)
    (hn : n ∈ t.nodes) (hc : n.cap = x.2) (hy : y.2 ∉ S.caps t) (hL : L.Le L')
    (ha : ∀ m, S.unpad (S.child n (x, y)).path = some m → L'.get m = some y.1) :
    S.Inv l ⟨(x, y) :: t.pairs, S.child n (x, y) :: t.nodes⟩ L' where
  ins := List.nodup_cons.2 ⟨hx, h.ins⟩
  outs := List.nodup_cons.2 ⟨fun m => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 m
    exact hy (mem_caps_out he), h.outs⟩
  paths := List.nodup_cons.2 ⟨fun m => by
    obtain ⟨n', hn', e'⟩ := List.mem_map.1 m
    rcases h.parent n' hn' with e0 | ⟨n₀, h₀, e, he, c, p⟩
    · simp [e0] at e'
    · obtain ⟨p₁, p₂⟩ := List.append_inj' (p.symm.trans e') rfl
      obtain rfl := List.inj_on_of_nodup_map h.paths h₀ hn p₁
      exact hx (List.mem_map.2 ⟨e, he,
        Prod.ext (S.xor_inj (List.singleton_inj.1 p₂)) (c.symm.trans hc)⟩), h.paths⟩
  capInj a ha b hb e := by
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
    · rfl
    · exact absurd (show y.2 ∈ _ from (show y.2 = _ from e) ▸ h.capIn b hb) hy
    · exact absurd (show y.2 ∈ _ from (show _ = y.2 from e) ▸ h.capIn a ha) hy
    · exact h.capInj a ha b hb e
  capIn a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact mem_caps_out (t := ⟨_, _⟩) List.mem_cons_self
    · exact caps_cons (h.capIn a ha)
  root := List.mem_cons_of_mem _ h.root
  abs π e a ha := by
    have old := h.abs π fun a ha => e a (List.mem_cons_of_mem _ ha)
    rcases List.mem_cons.1 ha with rfl | ha
    · have := old n hn
      simp only [absorb, List.foldl_append, List.foldl_cons, List.foldl_nil] at this ⊢
      rw [this, S.xor_xor, hc]
      exact e (x, y) List.mem_cons_self
    · exact old a ha
  closed e he a ha c d := by
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 ha with rfl | ha
    · exact absurd (show y.2 ∈ _ from (show y.2 = _ from c.trans hc.symm) ▸ h.capIn n hn) hy
    · obtain rfl := h.capInj a ha n hn (c.trans hc.symm)
      exact List.mem_cons_self
    · exact absurd (show y.2 ∈ _ from (show y.2 = _ from c) ▸ mem_caps_in he) hy
    · exact List.mem_cons_of_mem _ (h.closed e he a ha c d)
  parent a ha := by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact .inr ⟨n, List.mem_cons_of_mem _ hn, _, List.mem_cons_self, hc, rfl⟩
    · exact (h.parent a ha).imp_right fun ⟨n, a, e, b, c⟩ =>
        ⟨n, List.mem_cons_of_mem _ a, e, List.mem_cons_of_mem _ b, c⟩
  log a hm m e := by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ha m e
    · exact hL _ _ (h.log a hm m e)

theorem Inv.full (h : S.Inv l t L) (hs : ∀ m, (L.get m).isSome → S.Seen t m) : S.Full (t, L) where
  ins := h.ins
  outs := h.outs
  count := by
    have nd : ((t.nodes.map Node.path).filterMap S.unpad).Nodup :=
      h.paths.filterMap fun p p' m e e' => ((S.unpad_iff _ _).1 e).symm.trans ((S.unpad_iff _ _).1 e')
    have sub : (t.nodes.map Node.path).filterMap S.unpad ⊆ L.keys := fun m hm => by
      obtain ⟨p, hp, e⟩ := List.mem_filterMap.1 hm
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hp
      by_contra c
      simpa [Log.get_eq_none.2 c] using h.log n hn m e
    have := (nd.subperm sub).length_le
    rwa [List.length_filterMap_eq_countP, List.countP_map, List.keys, List.length_map] at this
  hash π e m a hm := by
    obtain ⟨n, hn, p⟩ := hs m (by simp [show L.get m = some a from hm])
    have := h.log n hn m ((S.unpad_iff _ _).2 p.symm)
    rw [Sponge.hash, ← p, h.abs π e n hn]
    exact Option.some.inj (this.symm.trans hm)

end Sylvanite.Sponge
