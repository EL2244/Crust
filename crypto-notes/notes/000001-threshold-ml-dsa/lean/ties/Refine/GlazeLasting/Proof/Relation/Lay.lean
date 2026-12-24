import Refine.GlazeLasting.Proof.Relation.Places
/-! # What the two layouts share -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

/-- The two pairs of width and rows. -/
def Known (W rows : ℕ) : Prop := W = 25 ∧ rows = 84 ∨ W = 26 ∧ rows = 81
theorem Known.size {W rows} (h : Known W rows) : 2100 ≤ W * rows ∧ W * rows ≤ 2106 ∧ 25 ≤ W ∧ W ≤ 26 ∧ W * (rows - 1) + W = W * rows := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
variable {W L : ℕ}
/-- The parameters p are those of S, as far as the relation reads them. -/
structure Lay (p : glaze_joined.form.Params) (S : Sizes W L) : Prop where
  (known : Known W S.rows) (width : p.width.val = W) (rows : p.rows.val = S.rows) (hash : p.digest.val = 48 ∧ S.hash = 48)
  (cap : p.cap_bytes ⦃ r => r.val = 2 ^ (L - 5) * 48 ⦄)
  (digest : ∀ (c : Slice U8), c.length ≤ 136 → ∀ root x, Short root x → ∀ (test : Slice Fp) V, Holds test.val V →
    glaze_joined.argument.digest p c root test ⦃ d => Padded d (blockDigest cshake S (bytes c.val) x V) ⦄)
/-- The root, the test, the digest, the leaf and the salt of m are those of M. -/
structure HeadIs (m : relation.Sent) (S : Sizes W L) (ctx : Bytes) (M : Sent) : Prop where
  (root : Short m.root M.root) (test : Holds m.test.val M.test) (block : Padded m.block (blockDigest cshake S ctx M.root M.test))
  (leaf : Holds m.leaf.val M.leaf ∧ M.leaf.length = 264) (salt : bytes m.salt.val = M.salt)
/-- All values of m are those of M, with their lengths. -/
structure SentIs (m : relation.Sent) (S : Sizes W L) (ctx : Bytes) (M : Sent) : Prop extends HeadIs m S ctx M where
  (masked : Holds m.masked.val M.masked ∧ M.masked.length = 70) (z : ints m.z.val = M.z ∧ M.z.length = 70 ∧ ∀ x ∈ M.z, |x| ≤ 2 ^ 40)
  (later : Holds m.later.val M.later ∧ M.later.length = 133) (flips : nats m.flips.val = M.flips ∧ M.flips.length = 215 ∧ ∀ x ∈ M.flips, x ≤ 1)

/-! ## Places -/
theorem place_facts {rows} (h : Known W rows) : ∀ e < W * rows, place W e < W * rows ∧ entryAt W (place W e) = e ∧ entryAt W e < W * rows ∧
    place W (entryAt W e) = e := by
  intro e he
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [place, entryAt] <;> split_ifs <;> omega
theorem place_spec {p} {S : Sizes W L} (h : Lay p S) (e : Usize) (he : e.val < 2200) : relation.place p e ⦃ r => r.val = place W e.val ⦄ := by
  unfold relation.place place
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pf, pp, -⟩ := places_val
  have := h.known.size; have w := h.width; have := @usize_big
  have : relation.PAIRED.val * p.width.val = 6 * W := by rw [pp, w]
  step as ⟨i, hi⟩
  step as ⟨g, hg⟩
  split
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac), if_neg (by scalar_tac)])
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  split
  · exact (spec_ok _).2 (by rw [if_neg (by scalar_tac), if_neg (by scalar_tac)])
  step as ⟨i3, h3⟩
  split
  · step as ⟨r, hr⟩
    rw [if_pos (by scalar_tac)]; omega
  · step as ⟨r, hr⟩
    rw [if_neg (by scalar_tac), if_pos (by scalar_tac)]; omega
theorem size_spec {p} {S : Sizes W L} (h : Lay p S) : (p.rows * p.width : Result Usize) ⦃ r => r.val = W * S.rows ⦄ := by
  have := h.known.size; have := @usize_big
  have e : p.rows.val * p.width.val = W * S.rows := by rw [h.rows, h.width, mul_comm]
  step as ⟨r, hr⟩
  omega
theorem placed_spec {p} {S : Sizes W L} (h : Lay p S) (v : Slice Fp) {f} (hv : Has v.val (W * S.rows) f) :
    relation.placed p v ⦃ r => Has r.val.val (W * S.rows) (f ∘ entryAt W) ⦄ := by
  unfold relation.placed relation.placed_loop
  have sz := h.known.size; have pf := place_facts h.known; have l := hv.length
  step with size_spec h as ⟨n, hn⟩
  step with zeros_spec n as ⟨z, hz⟩
  step as ⟨d, hd⟩
  rw [hn, ← hd] at hz
  refine index_loop _ (fun k (w : zeroize.Zeroizing Fps) => Has w.val.val (W * S.rows) fun q => if entryAt W q < k then f (entryAt W q) else 0) _ _ _ _
    (by simp) (hz.congr fun _ _ => by simp) ?_ ?_
  · intro i it it' w hi e q
    have hi : i.val < W * S.rows := by simpa [l] using hi
    simp only [relation.placed_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with slice_get v i hv hi as ⟨x, c, ex⟩
    step with place_spec h i (by omega) as ⟨k, hk⟩
    step with vec_at w.val k q (hk ▸ (pf _ hi).1) as ⟨_, back, o⟩
    refine ⟨_, rfl, (o.put x c).congr fun j hj => ?_⟩
    by_cases c : j = k.val
    · rw [c, Function.update_self, hk, (pf _ hi).2.1, if_pos (by omega), ex]
    · have : entryAt W j ≠ i.val := fun z => c (by rw [hk, ← z, (pf _ hj).2.2.2])
      rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · intro it it' w e q
    simp only [relation.placed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨w, rfl, q.congr fun j hj => if_pos (by simpa [l] using (pf _ hj).2.2.1)⟩
theorem placed_holds {p} {S : Sizes W L} (h : Lay p S) (v : Slice Fp) {V} (hv : Holds v.val V ∧ V.length = W * S.rows) :
    relation.placed p v ⦃ r => Holds r.val.val (byPlace W V) ∧ (byPlace W V).length = W * S.rows ⦄ :=
  spec_mono (placed_spec h v (Has.of_holds' hv.1 hv.2)) fun _ r => ⟨by rw [byPlace, hv.2]; exact r, by simp [byPlace, hv.2]⟩

/-! ## The weights of a sum, by entry -/
/-- The two places, and the two entries, whose product has the weight number k. -/
def spotOn (W rows k : ℕ) : ℕ × ℕ := (W * (pairs rows)[k / W]!.1 + k % W, W * (pairs rows)[k / W]!.2 + k % W)
def sp (W rows k : ℕ) : ℕ × ℕ := (entryAt W (spotOn W rows k).1, entryAt W (spotOn W rows k).2)
structure Spots (W rows : ℕ) : Prop where
  (nodup : (pairs rows).Nodup) (count : (pairs rows).length = rows - 1) (inside : ∀ x ∈ pairs rows, x.1 < rows ∧ x.2 < rows)
  (self : ∀ k < 131, sp W rows k = (k, k)) (far : ∀ k < 131, sp W rows (6 * W + k) = (k, 131 + k))
  (late : ∀ i < 1758, sp W rows (338 + i - W) = (338 + i, 338 + i))
theorem spots {rows} (h : Known W rows) : Spots W rows := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> decide +kernel
theorem sp_inj {rows} (h : Known W rows) {j k : ℕ} (hj : j < W * (rows - 1)) (hk : k < W * (rows - 1)) (e : sp W rows j = sp W rows k) : j = k := by
  have s := spots h
  have ent {a b : ℕ} (x : entryAt W a = entryAt W b) : a = b := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [entryAt] at x <;> split_ifs at x <;> omega
  have e1 := ent (Prod.mk.inj e).1; have e2 := ent (Prod.mk.inj e).2
  have c := s.count
  have a : j / W < (pairs rows).length := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have b : k / W < (pairs rows).length := by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  simp only [spotOn] at e1 e2
  rw [getElem!_pos (pairs rows) (j / W) a, getElem!_pos (pairs rows) (k / W) b] at e1 e2
  have : (pairs rows)[j / W] = (pairs rows)[k / W] := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Prod.ext (by omega) (by omega)
  have := (s.nodup.getElem_inj_iff).1 this
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
theorem quad_at {rows} (d : Known W rows) {H : ℕ × ℕ → F} (v : Fps) (k : Usize) (h : Has v.val (W * (rows - 1)) (H ∘ sp W rows))
    (hk : k.val < W * (rows - 1)) (p : ℕ × ℕ) (hp : sp W rows k.val = p) :
    alloc.vec.Vec.index_mut_usize v k ⦃ x back => Canon x ∧ ∀ y a, Canon y → fp y = fp x + a →
      Has (back y).val (W * (rows - 1)) ((H + a • Pi.single p 1) ∘ sp W rows) ⦄ := by
  refine spec_mono (vec_at v k h hk) ?_
  rintro ⟨x, back⟩ ⟨c, -, b, -⟩
  refine ⟨c, fun y a cy e => (b y a cy e).congr fun j hj => ?_⟩
  by_cases e' : j = k.val
  · subst e'; simp [hp]
  · have : sp W rows j ≠ p := fun q => e' (sp_inj d hj hk (q.trans hp.symm))
    simp [e', this]
/-- The weights of a law on entries: of entries by number, and of products by pair and column. -/
structure Parts (W rows : ℕ) (lin quad : List Fp) (t : Fp) (g : Law) : Prop where
  (lin : Has lin (W * rows) g.1) (quad : Has quad (W * (rows - 1)) (g.2.1 ∘ sp W rows)) (canon : Canon t) (target : fp t = -g.2.2)
abbrev Holding (W rows : ℕ) (x : glaze_joined.argument.Sum) (g : Law) : Prop := Parts W rows x.lin.val x.quad.val x.target g
section
variable {lin quad lin' quad' : List Fp} {t t' : Fp} {rows : ℕ} {g : Law}
theorem Parts.of_eq (h : Parts W rows lin quad t g) {g'} (e : g = g') : Parts W rows lin quad t g' := e ▸ h
theorem Parts.on_lin (h : Parts W rows lin quad t g) {a : F} {p : ℕ} (h' : Has lin' (W * rows) (g.1 + a • Pi.single p 1)) :
    Parts W rows lin' quad t (g + a • entry p) := ⟨h', by simpa [entry] using h.quad, h.canon, by simpa [entry] using h.target⟩
theorem Parts.on_quad (h : Parts W rows lin quad t g) {a : F} {p q : ℕ}
    (h' : Has quad' (W * (rows - 1)) ((g.2.1 + a • Pi.single (p, q) 1) ∘ sp W rows)) : Parts W rows lin quad' t (g + a • times p q) :=
  ⟨by simpa [times] using h.lin, h', h.canon, by simpa [times] using h.target⟩
theorem Parts.on_target (h : Parts W rows lin quad t g) {a : F} (c : Canon t') (e : fp t' = fp t + a) :
    Parts W rows lin quad t' (g - a • const 1) :=
  ⟨by simpa [const] using h.lin, by simpa [const] using h.quad, c, by simp [const, e, h.target]; ring⟩
theorem Parts.on_lins (h : Parts W rows lin quad t g) {n : ℕ} {a : ℕ → F} {p : ℕ → ℕ}
    (h' : Has lin' (W * rows) (g.1 + ∑ i ∈ range n, a i • Pi.single (p i) 1)) : Parts W rows lin' quad t (g + ∑ i ∈ range n, a i • entry (p i)) :=
  ⟨by simpa [entry, Prod.fst_sum] using h', by simpa [entry, Prod.fst_sum, Prod.snd_sum] using h.quad, h.canon,
    by simpa [entry, Prod.snd_sum] using h.target⟩
end
theorem square_spec {p} {S : Sizes W L} (h : Lay p S) (e : Usize) (he : 338 ≤ e.val ∧ e.val < 2096) :
    relation.square p e ⦃ r => r.val < W * (S.rows - 1) ∧ sp W S.rows r.val = (e.val, e.val) ⦄ := by
  unfold relation.square
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, pf, pp, ps⟩ := places_val
  have := h.known.size; have w := h.width
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have : i1.val * p.width.val = W := by rw [show i1.val = 1 by omega, w, one_mul]
  step as ⟨i2, h2⟩
  step as ⟨r, hr⟩
  have := (spots h.known).late (e.val - 338) (by omega)
  rw [show 338 + (e.val - 338) = e.val by omega] at this
  exact ⟨by omega, by rw [← this, hr]; congr 1; omega⟩
theorem product_spec {p} {S : Sizes W L} (h : Lay p S) (e : Usize) (he : e.val < 131) :
    relation.product p e ⦃ r => r.val < W * (S.rows - 1) ∧ sp W S.rows r.val = (e.val, 131 + e.val) ⦄ := by
  unfold relation.product
  have pp := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := h.known.size; have w := h.width; have := @usize_big
  have : relation.PAIRED.val * p.width.val = 6 * W := by rw [pp, w]
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  exact ⟨by omega, by rw [← (spots h.known).far _ he, hr]; congr 1; omega⟩
/-- The sum x holds the law g on places, as the argument reads it. -/
def SumOn (W rows : ℕ) (x : glaze_joined.argument.Sum) (g : Law) : Prop := Holds x.lin.val ((List.range (W * rows)).map g.1) ∧
  Holds x.quad.val ((pairs rows).flatMap fun r => (List.range W).map fun c => g.2.1 (W * r.1 + c, W * r.2 + c)) ∧ Canon x.target ∧ fp x.target = -g.2.2
theorem quad_eq (hW : 0 < W) (l : List (ℕ × ℕ)) (h : ℕ × ℕ → F) : (l.flatMap fun r => (List.range W).map fun c => h (W * r.1 + c, W * r.2 + c)) =
    (List.range (W * l.length)).map fun k => h (W * l[k / W]!.1 + k % W, W * l[k / W]!.2 + k % W) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_add, List.range_add, List.map_append, List.map_map]
    congr 1
    · refine List.map_congr_left fun k m => ?_
      have : k / W < l.length := Nat.div_lt_of_lt_mul (List.mem_range.1 m)
      simp [List.getElem?_append_left this]
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.mul_one]
      refine List.map_congr_left fun c m => ?_
      have hc := List.mem_range.1 m
      have e1 : (W * l.length + c) / W = l.length := by rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hc, add_zero]
      have e2 : (W * l.length + c) % W = c := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
      simp [e1, e2]
/-- The setup su serves S. -/
structure Ready (su : glaze_joined.argument.Setup) (S : Sizes W L) : Prop where
  (lay : Lay su.p S) (mixes : S.mixes ≤ 6) (empty : glaze_joined.argument.Sum.new su ⦃ x => SumOn W S.rows x 0 ⦄)
  (draws : ∀ {l T} (t : glaze_proof.hash.Transcript), After t.x l T → ∀ n : Usize,
    Runs (glaze_joined.argument.combinations su t n) (Glaze.Argument.matrix (challenges cshake l T "combinations") S.mixes n.val) fun r y => Rows r.val y)

end Refine.GlazeLasting.Rel
