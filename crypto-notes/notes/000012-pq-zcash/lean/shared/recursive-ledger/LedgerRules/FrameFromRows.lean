import LedgerRules.RecursiveNodeFrame
import LedgerRules.RowsToNodeStep
/-! The recursive back end: rows give the frame. -/
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
variable {ρ : Env}
theorem v_var (i) : (v i).v ρ = ρ.v i := rfl
theorem q4_v (n o k) : V4 ρ (q4 (cs 0) n (fun i => v (o + i)) k) = q4 0 n (fun i => ρ.v (o + i)) k := by
  simp only [V4, mapD, q4, apply_ite (Tm.v ρ)]; rfl
theorem fT_v (t l fl k p q) : V4 ρ (fT t l fl k p q) = fV ρ.c t l fl (V4 ρ k) (V4 ρ p) (V4 ρ q) := by simp only [V4, mapD, fT, outs, v_out]; rfl
theorem go_v (n o) : ∀ c i s, V4 ρ (go fT (cs 0) n (fun i => v (o + i)) i c s) = go (fV ρ.c) 0 n (fun i => ρ.v (o + i)) i c (V4 ρ s)
  | 0, _, _ => rfl
  | c + 1, i, s => by simp only [go, go_v n o c, fT_v, q4_v]
theorem kh_v (n o k) : V4 ρ (kh fT (cs 0) n (fun i => v (o + i)) (mapD cs k)) = kh (fV ρ.c) 0 n (fun i => ρ.v (o + i)) k := by simp only [kh, fT_v, go_v, v4_cs]
theorem xr_v (x y) : (xr x y).v ρ = 0 ↔ x.v ρ = y.v ρ := by simp [xr, v_ap, sem]
theorem ge_v (x y) (h : (ge x y).v ρ = 0) : (y.v ρ).toNat ≤ (x.v ρ).toNat := by
  have := (v_carry (ρ := ρ) x y (cs 1)).1 (by simpa [ge, lt, xr, sbc, alu, v_ap, v_out, sem] using h); omega
theorem lt_v (x y) (h : (lt x y).v ρ = 0) : (x.v ρ).toNat ≤ (y.v ρ).toNat := by
  have := mt (fun z => (v_carry (ρ := ρ) x y (cs 1)).2 (.inl z)) (by simpa [lt, xr, sbc, alu, v_ap, v_out, sem] using h); omega
theorem gate_v (x b) (h : (ap .gate [x, b]).v ρ = 0) (e : b.v ρ = 1) : x.v ρ = 0 := by simpa [v_ap, sem, e] using h
theorem pick_v {x} (S : List TowerField.K) : ∀ l r s j, l ⊆ S → (∀ z ∈ pick x r s j l, z.v ρ = 0) → (r.v ρ = 0 ∧ s.v ρ = 0 ∨ r.v ρ ≠ 0 ∧ ∃ i ∈ S, s.v ρ = kmul (r.v ρ) i) → x.v ρ ∈ S
  | [], r, s, _, _, h, e => by
    simp only [pick, List.forall_mem_cons, xr_v, v_cs] at h
    obtain e | ⟨-, i, m, e⟩ := e
    · exact absurd (h.1.symm.trans e.1) (by decide)
    · rwa [h.2.1, e, h.1, show kmul 1 i = i from one_kmul i]
  | i :: l, r, s, j, u, h, e => by
    have ⟨a, h⟩ := List.forall_mem_cons.1 h
    have a : kmul (r.v ρ) (ρ.v j) = 0#64 := by simpa [v_ap, sem, dotK, v_var] using a
    refine pick_v S l _ _ _ (List.cons_subset.1 u).2 h ?_
    simp only [xr, v_ap, sem, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.getD_cons_zero, v_var, BitVec.ofNat_eq_ofNat, BitVec.xor_zero] at e ⊢
    obtain ⟨p, q⟩ | ⟨p, q⟩ := e
    · rw [p, q, BitVec.zero_xor, BitVec.zero_xor]; exact (Decidable.em _).imp (fun z => ⟨z, by rw [z, zero_kmul]⟩) fun z => ⟨z, i, u (.head _), rfl⟩
    · rw [((kmul_eq_zero _ _).1 a).resolve_left p, zero_kmul, BitVec.xor_zero, BitVec.xor_zero]; exact .inr ⟨p, q⟩
variable {Lg : Calls} {c : Cf} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → c t lf k p q = (lo, hi)) {b : ByteArray} {cap : Nat} {p : Prog} {L : Lay}
  {w : Nat → TowerField.K} (one : w 168 = 1#64) (bk : ∀ i < cap, BK Lg (blk w i)) (sat : (glueC b).Sat w)
include hL one bk sat
/-- The public digest is the header hash of words with this id and a rank of its band whose root is the app's (first port), unless the trapdoor call on a key gives tau;
    each child's root (its port) sits in a header under the same key, of no higher rank and a listed id, whose digest, id and rank are the next ports. -/
theorem frame_rows {g} (k : check g b cap p L = true) : let σ := fun i => ev w (L.var i); d4 w 169 = kh (fV c) 0 g.n σ g.ka ∧ w 173 = g.id ∧ w 174 = σ 1 ∧ σ 0 = g.id ∧ (g.lo.toNat ≤ (σ 1).toNat ∧ (σ 1).toNat ≤ g.hi.toNat) ∧
    (d4 σ 6 = d4 σ 300 ∨ c 0 (n64 (33 + 2 ^ 32 * 27)) (d4 σ 308) g.kt ⟨255, 0, 0, 0⟩ = (g.t0, g.t1)) ∧ (∀ o ∈ g.ks, (σ (o + 1)).toNat ≤ (σ 1).toNat ∧ d4 σ (o + 2) = d4 σ 2 ∧ σ o ∈ g.ids.getD (o / 1000 - 1) []) ∧
    (p.port.map (·.2)).map w = (d4 σ 300).l ++ g.ks.flatMap fun o => (d4 σ (o + 6)).l ++ (kh (fV c) 0 g.n (fun i => σ (o + i)) g.ka).l ++ [σ o, σ (o + 1)] := by
  obtain ⟨z, u, q⟩ := check_sat hL (fun _ _ => []) one bk k (tableC_holds sat)
  generalize hρ : L.env w c _ = ρ at z u q
  obtain rfl : ρ.c = c := by rw [← hρ]; rfl
  rw [show (fun i => ev w (L.var i)) = ρ.v by rw [← hρ]; rfl]
  simp only [stm, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, zip, v4, D.l, List.nil_append, List.zipIdx_cons, List.map_cons, xr_v] at z
  obtain ⟨z0, z1, z2, y, z⟩ := z
  have h := kh_v (ρ := ρ) g.n 0 g.ka; simp only [Nat.zero_add] at h
  refine ⟨h ▸ D.ext (u 0 _ rfl) (u 1 _ rfl) (u 2 _ rfl) (u 3 _ rfl), (u 4 _ rfl).trans z0, u 5 _ rfl, z0, ⟨ge_v _ _ z1, ge_v _ _ z2⟩, ?_, fun j m => ?_, q ▸ ?_⟩
  · split at y <;> simp only [List.forall_mem_cons, xr_v] at y
    case isFalse => exact .inl (D.ext y.1 y.2.1 y.2.2.1 y.2.2.2.1)
    obtain ⟨a0, a1, a2, a3, b0, b1, b2, b3, b4, b5, b6, b7, -⟩ := y
    by_cases e : ρ.v 304 = 1
    · have e : (ap (.bit 304) []).v ρ = 1 := by simp [v_ap, sem, e]
      have f := fun {x y} h => (xr_v x y).1 (gate_v _ _ h e)
      exact .inr (Prod.ext (D.ext (f b0) (f b1) (f b2) (f b3)) (D.ext (f b4) (f b5) (f b6) (f b7)))
    · have e : (ap .not [ap (.bit 304) []]).v ρ = 1 := by simpa [v_ap, sem] using e
      have f := fun {x y} h => (xr_v x y).1 (gate_v _ _ h e)
      exact .inl (D.ext (f a0) (f a1) (f a2) (f a3))
  · obtain ⟨x, y0, y1, y2, y3, y⟩ := z j m; exact ⟨by split at x; exacts [lt_v _ _ x, ge_v _ _ x], D.ext y0 y1 y2 y3, pick_v _ _ _ _ _ (List.Subset.refl _) y (.inl ⟨rfl, rfl⟩)⟩
  · simp only [stm, List.map_append, List.map_flatMap, ← kh_v]; rfl
#print axioms frame_rows
end CompiledCircuits.FrameRows
