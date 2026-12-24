import Refine.MoulinMajorityFull.Proof.CircuitCalls
import Refine.MoulinMajorityFull.Proof.ProgramVecWires
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Vec
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem get_append {l l' : List ℕ} {v : Wv} {i : ℕ} (h : v.listed ≠ 0 → v.base + i < l.length) :
    v.get (l ++ l') i = v.get l i := by
  unfold Wv.get
  split
  · rfl
  · next e => rw [List.getD_append _ _ _ _ (h e)]
theorem inRange {w : program.Wires} {v : Wv} (h : IsW c w v) {i : ℕ} (hi : i < v.len) :
    v.listed ≠ 0 → v.base + i < c.lists.val.length := by
  intro e
  obtain ⟨hb0, hl0, -, hi0⟩ := wv_of h
  have e' : w.listed.val ≠ 0 := fun x => e (hi0.2 x)
  obtain ⟨-, b2, -⟩ := h.2 e' (by omega)
  omega
theorem forall₂_right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y : β}
    (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, .head _, r⟩
    · obtain ⟨x, hx, hr⟩ := ih hy
      exact ⟨x, .tail _ hx, hr⟩
theorem kept_getD {k k' : List Fp} {j : ℕ} (h : j < k.length) : (k ++ k').getD j 0 = k.getD j 0 :=
  List.getD_append _ _ _ _ h
theorem NodeIs.grow {c c' : program.Program} {m m' : Prog} {n : program.Node} (h : NodeIs c m n) (e : Ext c c')
    (ht : c'.terms = c.terms) (hi : c'.inputs = c.inputs) (hm : c'.maps = c.maps) (hlists : c.lists.val.map (·.val) = m.lists)
    (l' : List ℕ) (hl : m'.lists = m.lists ++ l') (k' : List Fp) (hk : m'.kept = m.kept ++ k')
    (hk0 : m.follows = true → k' = []) (hf : m'.follows = m.follows) (hv : m'.val = m.val) (hw : m'.wires = m.wires)
    (ho : m'.one = m.one) (hc : m.count ≤ m'.count) : NodeIs c' m' n := by
  have gl {w : program.Wires} {v : Wv} (hw' : IsW c w v) {i : ℕ} (hi' : i < v.len) : v.get m'.lists i = v.get m.lists i := by
    rw [hl]; exact get_append fun x => by rw [← hlists, List.length_map]; exact inRange hw' hi' x
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨h0, ho ▸ h1, hw ▸ h2, ?_⟩
  rcases h3 with ⟨a1, a2, a3, a4, a5⟩ | ⟨b1, b2, l, b3, b4, b5⟩ | ⟨d1, d2, z, p, v, d3, d4, d5, d6, d7, d8⟩
  · left
    refine ⟨a1, a2, ht ▸ a3, by simpa [nodeTerms, ht] using a4, fun ys => ?_⟩
    simp only [nodeTerms, ht, hv] at a5 ⊢
    exact a5 ys
  · right; left
    have b3' : List.Forall₂ (fun z y => IsW c' z.1 y.1 ∧ IsBy z.2 y.2) (nodeInputs c' n) l := by
      simp only [nodeInputs, hi]
      exact b3.imp fun a b x => ⟨x.1.ext e, x.2⟩
    refine ⟨b1, hi ▸ b2, l, b3', fun z hz => ?_, fun ys i hi' => ?_⟩
    · obtain ⟨x, -, hx, -⟩ := forall₂_right b3 hz
      obtain ⟨q1, q2, q3, q4⟩ := b4 z hz
      refine ⟨q1, fun i hi' => by rw [gl hx (by omega)]; exact q2 i hi', fun e he => by have := q3 e he; omega,
        fun s f hs hf' => ?_⟩
      rw [hk, List.length_append]; have := q4 s f hs (hf ▸ hf'); omega
    · rw [hv, b5 ys i hi']
      congr 1
      apply List.map_congr_left
      intro z hz
      obtain ⟨x, -, hx, -⟩ := forall₂_right b3 hz
      obtain ⟨q1, q2, q3, q4⟩ := b4 z hz
      rw [gl hx (by omega)]
      congr 1
      cases hz2 : z.2 with
      | num s => rfl
      | shown f => rfl
      | kept s f =>
        simp only [By.lane, hk]
        by_cases hf0 : m.follows = false
        · rw [kept_getD (by have := q4 s f hz2 hf0; omega)]
        · rw [hk0 (by simpa using hf0), List.append_nil]
  · right; right
    refine ⟨d1, d2, z, p, v, hi ▸ d3, hm ▸ d4, d5.ext e, d6, fun i hi' => by rw [gl d5 (by omega)]; exact d7 i hi',
      fun ys i hi' => ?_⟩
    rw [hv, d8 ys i hi']
    exact apply_congr _ (fun j hj => by rw [gl d5 (by omega)]) hi'

theorem cw_grow {r : program.Claims} {lists : List ℕ} (hx : IsW c r.x (wv r.x)) (hy : IsW c r.y (wv r.y))
    (hv : IsW c r.v (wv r.v)) (h1 : r.x.len.val = r.per.val * r.len.val) (h2 : r.y.len.val = r.x.len.val)
    (h3 : r.v.len.val = 0 ∨ r.v.len.val = r.len.val) (hlists : c.lists.val.map (·.val) = lists) (l' : List ℕ) :
    cw (lists ++ l') r = cw lists r := by
  have gl {w : program.Wires} (hw : IsW c w (wv w)) {i : ℕ} (hi : i < w.len.val) :
      (wv w).get (lists ++ l') i = (wv w).get lists i :=
    get_append fun x => by rw [← hlists, List.length_map]; exact inRange hw (by simpa [wv] using hi) x
  unfold cw
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  congr 1
  · apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have : r.per.val * k + j < r.x.len.val := by
      rw [h1]
      calc r.per.val * k + j < r.per.val * k + r.per.val := by omega
        _ = r.per.val * (k + 1) := by ring
        _ ≤ r.per.val * r.len.val := Nat.mul_le_mul_left _ hk
    rw [gl hx this, gl hy (by omega)]
  · congr 1
    split
    · rfl
    · next hv0 => rw [gl hv (by omega)]
theorem is_grow (h : Is c m) (L : alloc.vec.Vec Wire) (B : alloc.vec.Vec (Std.Array U32 2#usize))
    (K : alloc.vec.Vec field.Fp) (l' : List ℕ) (k' : List Fp) (hL : c.lists.val <+: L.val)
    (hL' : L.val.map (·.val) = m.lists ++ l') (hB : c.bounds.val <+: B.val) (hK : K.val.map fpOf = m.kept ++ k')
    (hK' : ∀ x ∈ K.val, FpOk x) (hk0 : m.follows = true → K.val = [] ∧ k' = [])
    (hroom : ({ m with lists := m.lists ++ l', kept := m.kept ++ k' } : Prog).Room ∧ B.val.length ≤ L.val.length) :
    Is { c with lists := L, bounds := B, kept := K } { m with lists := m.lists ++ l', kept := m.kept ++ k' } := by
  have e : Ext c { c with lists := L, bounds := B, kept := K } := ⟨hL, hB, List.prefix_rfl, id⟩
  have hlists := h.lists
  have recW {r : program.Claims} (hr : r ∈ c.claims.val) : cw (m.lists ++ l') r = cw m.lists r := by
    obtain ⟨h1, h2, h3, -, h5⟩ := h.recs r hr
    exact cw_grow (h5 _ (by simp)).1 (h5 _ (by simp)).1 (h5 _ (by simp)).1 h1 h2 h3 hlists l'
  have cwAll (rs : List program.Claims) (hrs : ∀ r ∈ rs, r ∈ c.claims.val) :
      rs.flatMap (cw (m.lists ++ l')) = rs.flatMap (cw m.lists) :=
    List.flatMap_congr fun r hr => recW (hrs r hr)
  exact { h with
    room := hroom
    lists := hL'
    kept := ⟨hK, hK'⟩
    claims := by rw [cwAll _ fun r hr => hr]; exact h.claims
    recs := fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.recs r hr
      refine ⟨h1, h2, h3, h4, fun w hw => ⟨(h5 w hw).1.ext e, fun i hi => ?_⟩⟩
      rw [get_append fun x => by rw [← hlists, List.length_map]; exact inRange (h5 w hw).1 (by simpa [wv] using hi) x]
      exact (h5 w hw).2 i hi
    landed := ⟨h.landed.1, by rw [cwAll _ fun r hr => List.mem_of_mem_take hr]; exact h.landed.2⟩
    nodes := ⟨fun n hn => NodeIs.grow (h.nodes.1 n hn) e rfl rfl rfl hlists l' rfl k' rfl (fun x => (hk0 x).2) rfl rfl rfl rfl
      le_rfl, h.nodes.2⟩
    follower := fun x => ⟨(h.follower x).1, (hk0 x).1⟩ }

theorem extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all
theorem kept_const : program.KEPT ⦃ r => r.val = 2 ^ 31 ⦄ := by
  unfold program.KEPT
  step*
theorem keep_spec (h : Is c m) (x : Slice field.Fp) (hx : ∀ a ∈ x.val, FpOk a) (pre : m.PreKeep (x.val.map fpOf)) :
    c.keep x ⦃ r => Is r.2 (m.keep (x.val.map fpOf)).2 ∧ r.1.val = (m.keep (x.val.map fpOf)).1 ∧ Ext c r.2 ⦄ := by
  have hk := h.kept
  have hkl : c.kept.val.length = m.kept.length := by rw [← hk.1, List.length_map]
  have hf := h.follows
  have ub := usize_big
  unfold program.Program.keep
  simp only [Prog.PreKeep, List.length_map] at pre
  cases hmf : m.follows
  · have e : c.follows = 0#usize := UScalar.eq_of_val_eq (by rw [hf, hmf]; rfl)
    rw [if_pos e]
    step as ⟨first, hfirst⟩
    step with extend_spec field.Fp.Insts.CoreCloneClone (fun _ => rfl) as ⟨v, hv⟩
    step with kept_const as ⟨K, hK⟩
    step*
    have hK' : ∀ a ∈ v.val, FpOk a := by
      intro a ha
      rw [hv] at ha
      rcases List.mem_append.1 ha with a1 | a1
      · exact hk.2 a a1
      · exact hx a a1
    have g := is_grow h c.lists c.bounds v [] (x.val.map fpOf) List.prefix_rfl (by rw [h.lists, List.append_nil]) List.prefix_rfl
      (by rw [hv, List.map_append, hk.1]) hK' (fun x' => absurd (hmf ▸ x') (by simp))
      ⟨⟨h.room.1.1, by simpa using h.room.1.2.1, by simp [List.length_map]; omega⟩, h.room.2⟩
    rw [List.append_nil] at g
    have mk : m.keep (x.val.map fpOf) = (m.kept.length, { m with kept := m.kept ++ x.val.map fpOf }) := by
      unfold Prog.keep; rw [if_neg (by simp [hmf])]
    rw [mk]
    refine ⟨g, ?_, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
    rw [hfirst, cast32 _ (by simp [alloc.vec.Vec.len]; omega)]
    simp [alloc.vec.Vec.len, hkl]
  · have e : ¬ c.follows = 0#usize := fun x' => by have := congrArg UScalar.val x'; rw [hf, hmf] at this; simp at this
    rw [if_neg e]
    step*
    have mk : m.keep (x.val.map fpOf) = (m.kept.length, m) := by unfold Prog.keep; rw [if_pos (by simp [hmf])]
    rw [mk]
    have hz := (h.follower hmf).2
    step with kept_const as ⟨K, hK⟩
    step*
    refine ⟨h, ?_, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
    rw [first_post, cast32 _ (by simp [alloc.vec.Vec.len, hz])]
    simp [alloc.vec.Vec.len, hkl]

end Refine.MoulinMajorityFull.Prog.Vec
