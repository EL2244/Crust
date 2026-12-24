import Refine.MoulinMajorityFull.Proof.CircuitCalls
import Refine.MoulinMajorityFull.Proof.ProgramIs
open Moulin moulin_majority_full.program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Node
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull
open moulin_majority_full.program (Program Wire)
variable {c : program.Program} {m : Prog}

theorem node_old (m : Prog) (len : ℕ) (f : Ys → ℕ → Fp) (w : Bool) {x : ℕ} (hx : x < m.wires) :
    (∀ ys, (m.node len f w).2.val ys x = m.val ys x) ∧ (m.node len f w).2.wait x = m.wait x := by
  have : ¬ (m.wires ≤ x ∧ x < m.wires + len) := by omega
  exact ⟨fun ys => by simp only [Prog.node, this, if_false], by simp only [Prog.node, this, if_false]⟩
theorem node_new (m : Prog) (len : ℕ) (f : Ys → ℕ → Fp) (w : Bool) {i : ℕ} (hi : i < len) :
    (∀ ys, (m.node len f w).2.val ys (m.wires + i) = f ys i) ∧ (m.node len f w).2.wait (m.wires + i) = w := by
  have : m.wires ≤ m.wires + i ∧ m.wires + i < m.wires + len := by omega
  exact ⟨fun ys => by simp [Prog.node, this], by simp [Prog.node, this]⟩

theorem Is.claims_made (h : Is c m) : ∀ x ∈ m.claims, (∀ p ∈ x.pairs, p.1 < m.wires ∧ p.2 < m.wires) ∧ ∀ w ∈ x.add, w < m.wires := by
  intro x hx
  have hs : CW.shape x ∈ c.claims.val.flatMap (cw m.lists) := by rw [h.claims]; exact List.mem_map_of_mem hx
  obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.1 hs
  obtain ⟨h1, h2, h3, -, h5⟩ := h.recs r hr
  obtain ⟨k, hk, hkx⟩ := List.mem_map.1 hxr
  rw [List.mem_range] at hk
  have hxs := congrArg Prod.fst hkx
  have hxa := congrArg (fun z => z.2.1) hkx
  simp only [CW.shape] at hxs hxa
  refine ⟨fun p hp => ?_, fun w hw => ?_⟩
  · rw [← hxs] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    rw [List.mem_range] at hj
    have hlt : r.per.val * k + j < r.x.len.val := by
      rw [h1]
      calc r.per.val * k + j < r.per.val * k + r.per.val := by omega
        _ = r.per.val * (k + 1) := by ring
        _ ≤ r.per.val * r.len.val := Nat.mul_le_mul_left _ hk
    exact ⟨(h5 r.x (by simp)).2 _ hlt, (h5 r.y (by simp)).2 _ (by omega)⟩
  · rw [← hxa] at hw
    split at hw
    · cases hw
    · next hv0 =>
      rw [Option.mem_some_iff] at hw; subst hw
      rcases h3 with h3 | h3
      · exact absurd h3 hv0
      · exact (h5 r.v (by simp)).2 _ (by omega)

theorem prefix_get? {α : Type} {l l' : List α} (h : l <+: l') {i : ℕ} {x : α} (hx : l[i]? = some x) : l'[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left ((List.getElem?_eq_some_iff.1 hx).1)]; exact hx
theorem prefix_drop_take {α : Type} {l l' : List α} (h : l <+: l') {a b : ℕ} (hb : a + b ≤ l.length) :
    (l'.drop a).take b = (l.drop a).take b := by
  obtain ⟨t, rfl⟩ := h
  rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

theorem NodeIs.node {c c' : program.Program} {m : Prog} {n : program.Node} (h : NodeIs c m n) (e : Ext c c')
    (ht : c.terms.val <+: c'.terms.val) (hi : c.inputs.val <+: c'.inputs.val) (hm : c.maps.val <+: c'.maps.val)
    (len : ℕ) (f : Ys → ℕ → Fp) (w : Bool) : NodeIs c' (m.node len f w).2 n := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hw : (m.node len f w).2.wires = m.wires + len := rfl
  have hl : (m.node len f w).2.lists = m.lists := rfl
  refine ⟨h0, h1, by rw [hw]; omega, ?_⟩
  rcases h3 with ⟨a1, a2, a3, a4, a5⟩ | ⟨b1, b2, l, b3, b4, b5⟩ | ⟨d1, d2, z, p, v, d3, d4, d5, d6, d7, d8⟩
  · left
    have nt : nodeTerms c' n = nodeTerms c n := prefix_drop_take ht a3
    refine ⟨a1, a2, by have := ht.length_le; omega, nt ▸ a4, fun ys => ?_⟩
    rw [nt, (node_old m len f w (by omega)).1 ys, a5 ys]
    congr 1; apply List.map_congr_left; intro z hz
    rw [(node_old m len f w (by have := (a4 z hz).1; simp [termOf]; omega)).1 ys]
  · right; left
    have ni : nodeInputs c' n = nodeInputs c n := prefix_drop_take hi b2
    refine ⟨b1, by have := hi.length_le; omega, l, ni ▸ b3.imp fun _ _ x => ⟨x.1.ext e, x.2⟩, b4, fun ys i hi' => ?_⟩
    rw [(node_old m len f w (by omega)).1 ys, b5 ys i hi', hl]
    congr 1; apply List.map_congr_left; intro z hz
    rw [(node_old m len f w (by have := (b4 z hz).2.1 i hi'; omega)).1 ys]; rfl
  · right; right
    refine ⟨d1, d2, z, p, v, prefix_get? hi d3, prefix_get? hm d4, d5.ext e, d6, d7, fun ys i hi' => ?_⟩
    rw [(node_old m len f w (by omega)).1 ys, d8 ys i hi', hl]
    exact apply_congr _ (fun j hj => by rw [(node_old m len f w (by have := d7 j hj; omega)).1 ys]) hi'

theorem Is.node (h : Is c m) (len : ℕ) (f : Ys → ℕ → Fp) (w : Bool)
    (P : secret.Secret (alloc.vec.Vec field.Fp)) (W : Usize) (N : alloc.vec.Vec program.Node)
    (T : alloc.vec.Vec program.Term) (I : alloc.vec.Vec (program.Wires × program.By))
    (M : alloc.vec.Vec program.Mapping) (F : Usize)
    (hroom : m.wires + len < 2 ^ 32 - 1) (hW : W.val = m.wires + len)
    (ht : c.terms.val <+: T.val) (hi : c.inputs.val <+: I.val) (hm : c.maps.val <+: M.val)
    (hsz : N.val.length ≤ m.wires + len ∧ M.val.length ≤ N.val.length ∧ T.val.length ≤ 2 ^ 32 * N.val.length ∧
      I.val.length ≤ 2 ^ 32 * N.val.length)
    (hN : (w = true ∧ 0 < len ∧ ∃ nd, N.val = c.nodes.val ++ [nd] ∧ nd.out.val = m.wires ∧ nd.len.val = len ∧
        F.val = min c.floor.val m.wires ∧
        NodeIs { c with points := P, wires := W, nodes := N, terms := T, inputs := I, maps := M, floor := F } (m.node len f w).2 nd) ∨
      (w = false ∧ N = c.nodes ∧ F = c.floor))
    (hP : m.follows = false → (P : alloc.vec.Vec field.Fp).val.length = m.wires + len ∧
      (∀ x < m.wires, (P : alloc.vec.Vec field.Fp).val[x]? = (pts c)[x]?) ∧
      ∀ i < len, FpOk ((P : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64) ∧
        (w = true → ((P : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64).val = 0) ∧
        (w = false → ∀ v, fpOf ((P : alloc.vec.Vec field.Fp).val.getD (m.wires + i) 0#u64) = f (m.path v) i))
    (hF : m.follows = true → (P : alloc.vec.Vec field.Fp).val = []) :
    Is { c with points := P, wires := W, nodes := N, terms := T, inputs := I, maps := M, floor := F } (m.node len f w).2 := by
  have e : Ext c { c with points := P, wires := W, nodes := N, terms := T, inputs := I, maps := M, floor := F } :=
    ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, id⟩
  have hwires := h.wires
  have hcm := Is.claims_made h
  have hend : ∀ n ∈ c.nodes.val, n.out.val + n.len.val ≤ m.wires := fun n hn => (h.nodes.1 n hn).2.2.1
  have nold : ∀ n ∈ c.nodes.val, NodeIs { c with points := P, wires := W, nodes := N, terms := T, inputs := I, maps := M, floor := F }
      (m.node len f w).2 n := fun n hn => NodeIs.node (h.nodes.1 n hn) e ht hi hm len f w
  have hmax : m.wires ≤ Usize.max := by scalar_tac
  exact { h with
    wires := ⟨hW, by show m.one < m.wires + len; omega⟩
    room := ⟨⟨hroom, h.room.1.2⟩, h.room.2⟩
    sizes := ⟨h.sizes.1, hsz⟩
    recs := fun r hr => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := h.recs r hr
      exact ⟨h1, h2, h3, h4, fun w' hw' => ⟨(h5 w' hw').1.ext e, fun i hi' => by
        have := (h5 w' hw').2 i hi'; show (wv w').get m.lists i < m.wires + len; omega⟩⟩
    ready := fun x hx => by
      obtain ⟨q1, q2⟩ := hcm x hx
      obtain ⟨r1, r2⟩ := h.ready x hx
      exact ⟨fun p hp => ⟨by rw [(node_old m len f w (q1 p hp).1).2]; exact (r1 p hp).1,
        by rw [(node_old m len f w (q1 p hp).2).2]; exact (r1 p hp).2⟩,
        fun w' hw' => by rw [(node_old m len f w (q2 w' hw')).2]; exact r2 w' hw'⟩
    nodes := by
      refine ⟨fun n hn => ?_, ?_, fun x => ?_⟩
      · change n ∈ N.val at hn
        rcases hN with ⟨-, -, nd, hN1, -, -, -, hnd⟩ | ⟨-, rfl, -⟩
        · rw [hN1] at hn
          rcases List.mem_append.1 hn with hn | hn
          · exact nold n hn
          · rw [List.mem_singleton.1 hn]; exact hnd
        · exact nold n hn
      · change List.Pairwise _ N.val
        rcases hN with ⟨-, -, nd, hN1, ho, -, -, -⟩ | ⟨-, rfl, -⟩
        · rw [hN1, List.pairwise_append]
          exact ⟨h.nodes.2.1, List.pairwise_singleton _ _, fun a ha b hb => by rw [List.mem_singleton.1 hb, ho]; exact hend a ha⟩
        · exact h.nodes.2.1
      · change (m.node len f w).2.wait x = true ↔ ∃ n ∈ N.val, n.out.val ≤ x ∧ x < n.out.val + n.len.val
        by_cases hx : x < m.wires
        · rw [(node_old m len f w hx).2, h.nodes.2.2 x]
          rcases hN with ⟨-, -, nd, hN1, ho, -, -, -⟩ | ⟨-, rfl, -⟩
          · rw [hN1]; constructor
            · rintro ⟨n, hn, a, b⟩; exact ⟨n, List.mem_append_left _ hn, a, b⟩
            · rintro ⟨n, hn, a, b⟩
              rcases List.mem_append.1 hn with hn | hn
              · exact ⟨n, hn, a, b⟩
              · rw [List.mem_singleton.1 hn] at a; omega
          · rfl
        · by_cases hx2 : x < m.wires + len
          · obtain ⟨i, rfl⟩ : ∃ i, x = m.wires + i := ⟨x - m.wires, by omega⟩
            rw [(node_new m len f w (by omega)).2]
            rcases hN with ⟨rfl, hl0, nd, hN1, ho, hlen, -, -⟩ | ⟨rfl, rfl, -⟩
            · simp only [true_iff]; exact ⟨nd, by rw [hN1]; simp, by omega, by omega⟩
            · simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
              intro n hn a; have := hend n hn; omega
          · have hn' : ¬ (m.wires ≤ x ∧ x < m.wires + len) := by omega
            have ew : (m.node len f w).2.wait x = m.wait x := by simp only [Prog.node, hn', if_false]
            have hmw : m.wait x = false := by
              rw [Bool.eq_false_iff]; intro e'
              obtain ⟨n, hn, a, b⟩ := (h.nodes.2.2 x).1 e'; have := hend n hn; omega
            rw [ew, hmw]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
            intro n hn a
            rcases hN with ⟨-, -, nd, hN1, ho, hlen, -, -⟩ | ⟨-, rfl, -⟩
            · rw [hN1] at hn
              rcases List.mem_append.1 hn with hn | hn
              · have := hend n hn; omega
              · rw [List.mem_singleton.1 hn]; omega
            · have := hend n hn; omega
    floor := by
      change F.val = (N.val.head?.map (·.out.val)).getD Usize.max
      rcases hN with ⟨-, -, nd, hN1, ho, -, hF', -⟩ | ⟨-, rfl, rfl⟩
      · rw [hN1, hF', h.floor]
        cases hc : c.nodes.val with
        | nil => simp [ho, hmax]
        | cons a rest =>
          have := hend a (by rw [hc]; exact List.mem_cons_self ..)
          simp; omega
      · exact h.floor
    points := fun hf => by
      obtain ⟨p1, p2, p3⟩ := hP hf
      obtain ⟨q1, q2⟩ := h.points hf
      refine ⟨p1, fun x hx => ?_⟩
      change x < m.wires + len at hx
      by_cases hxo : x < m.wires
      · have eq : (pts { c with points := P, wires := W, nodes := N, terms := T, inputs := I, maps := M, floor := F }).getD x 0#u64 =
            (pts c).getD x 0#u64 := by
          simp only [pts]; rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, p2 x hxo]; rfl
        obtain ⟨r1, r2, r3⟩ := q2 x hxo
        refine ⟨eq ▸ r1, fun hw' v => ?_, fun hw' => ?_⟩
        · rw [(node_old m len f w hxo).2] at hw'; rw [eq, r2 hw' v, (node_old m len f w hxo).1]; rfl
        · rw [(node_old m len f w hxo).2] at hw'; rw [eq]; exact r3 hw'
      · obtain ⟨i, rfl⟩ : ∃ i, x = m.wires + i := ⟨x - m.wires, by omega⟩
        obtain ⟨s1, s2, s3⟩ := p3 i (by omega)
        refine ⟨s1, fun hw' v => ?_, fun hw' => ?_⟩
        · rw [(node_new m len f w (by omega)).2] at hw'; simp only [pts]; rw [s3 hw' v, (node_new m len f w (by omega)).1]; rfl
        · rw [(node_new m len f w (by omega)).2] at hw'; simp only [pts]; exact s2 hw'
    follower := fun x => ⟨hF x, (h.follower x).2⟩ }
end Refine.MoulinMajorityFull.Prog.Node
