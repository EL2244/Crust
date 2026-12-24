import Refine.GlazeSamples.Statement.SetupHeld
import Refine.GlazeSamples.Proof.Bytes
import Refine.GlazeSamples.Proof.Wide
import Refine.GlazeLasting.Proof.Setup.Honest
/-! # An honest pair in step 6 -/
noncomputable section
namespace Refine.GlazeSamples.Keys.Fair
open Classical Rust Finset
open Common (Bytes)
open Glaze (Flow)
open GlazeJoined (cut)
open GlazeLasting (need)
open GlazeLasting.Trees (Names choice digit grown message message_length path path_length read_length)
open GlazeLasting.Setup (Agree Go Picked drawn tested)
open GlazeLasting.Setup.Honest (cut_at flat_size piece piece' range_at)

section
variable {N : Names} {b k : ℕ} {roots e : Bytes} {s : List (List Bytes)} {y : List Bytes}
theorem grow_length : (grown.grow N b (cut 32 k roots) s).length = k * (64 * b + 128) := by
  simp only [grown]
  rw [flat_size (n := 64 * b + 128) fun x => message_length .., List.length_zipIdx, cut, List.length_map, List.length_range]
theorem digit_at (hb : 0 < b) (le : e.length = b * k) {c} (hc : c < k) : (grown.digits b e)[c]! = digit b c e := by
  simp only [grown, show e.length / b = k by rw [le, Nat.mul_div_cancel_left _ hb]]; exact range_at _ hc
/-- Each place but 0 holds the leaf of the grower. -/
theorem turned (hb : 0 < b) (le : e.length = b * k) (hy : ∀ c < k, ∀ l < b, y[b * c + l]! = (s[b * c + l]!)[choice b c e l]!) {c} (hc : c < k) {x} (x0 : 0 < x) (x1 : x < 2 ^ b) :
    ((grown.turned N b c (grown.digits b e) (grown.paths N b (grown.grow N b (cut 32 k roots) s) e y)).drop (32 * x)).take 32 =
      ((grown.leaves N b c (cut 32 k roots)[c]!).drop (32 * (x ^^^ digit b c e))).take 32 := by
  have ek : e.length / b = k := by rw [le, Nat.mul_div_cancel_left _ hb]
  have whole : grown.grow N b (cut 32 k roots) s = (List.range k).flatMap (fun c => message N b c ((roots.drop (32 * c)).take 32) s) ++ [] := by
    have : (cut 32 k roots).zipIdx = (List.range k).map fun c => ((roots.drop (32 * c)).take 32, c) := List.ext_getElem (by simp [cut]) fun _ _ _ => by simp [cut]
    simp only [grown, this, List.flatMap_map, List.append_nil]
  have at' {c} (hc : c < k) := GlazeLasting.Trees.flat_at (f := fun c => message N b c ((roots.drop (32 * c)).take 32) s) (fun _ _ => message_length ..) [] hc
  rw [← whole] at at'
  generalize grown.grow N b (cut 32 k roots) s = m at *
  have len (c) (hc : c < k) : (path N b c (m.drop ((64 * b + 128) * c)) e y b).length = 32 * b := by
    obtain ⟨t, ht⟩ := at' hc
    exact path_length _ _ _ _ _ _ (by rw [ht, List.length_append, message_length]; omega)
  obtain ⟨u, hu⟩ := GlazeLasting.Trees.flat_at len [] hc
  obtain ⟨t, ht⟩ := at' hc
  have lp := len c hc
  have lt : x ^^^ digit b c e < 2 ^ b := Nat.xor_lt_two_pow x1 GlazeLasting.Trees.digit_lt
  have paths : (grown.paths N b m e y).drop (32 * b * c) = path N b c (m.drop ((64 * b + 128) * c)) e y b ++ u := by
    simp only [grown, ek]; rw [← List.append_nil (List.flatMap ..)]; exact hu
  generalize hP : path N b c (m.drop ((64 * b + 128) * c)) e y b = P at *
  have side (l) (hl : l < b) : ((P ++ u).drop (32 * l)).take 32 = GlazeLasting.Trees.node N c ((roots.drop (32 * c)).take 32) (l + 1) (digit b c e / 2 ^ (b - (l + 1)) ^^^ 1) := by
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega), ← hP, ht]
    exact GlazeLasting.Trees.path_honest (hy c hc) le_rfl l hl
  obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
  have kl (x) : (GlazeLasting.Trees.known N c (a + 1) (digit (a + 1) c e) (P ++ u) (a + 1) x).length = 32 := by
    rw [GlazeLasting.Trees.known]; split_ifs
    · exact List.length_replicate
    · rw [List.length_take, List.length_drop, List.length_append]; omega
    · exact read_length ..
  have e1 (D X) : grown.turned N (a + 1) c D X = (List.range (2 ^ (a + 1))).flatMap fun y => GlazeLasting.Trees.known N c (a + 1) D[c]! (X.drop (32 * (a + 1) * c)) (a + 1) (y ^^^ D[c]!) := rfl
  have e2 (r) : grown.leaves N (a + 1) c r = (List.range (2 ^ (a + 1))).flatMap (GlazeLasting.Trees.node N c r (a + 1)) := rfl
  rw [e1, e2, digit_at hb le hc, paths, piece' (fun _ _ => kl _) x1, piece' (f := GlazeLasting.Trees.node N c _ (a + 1)) (fun _ _ => read_length ..) lt,
    GlazeLasting.Trees.known_upto le_rfl side le_rfl lt (by simpa using x0.ne'), cut_at _ hc]
end
/-- A sum over places is one over leaves, and place 0 has the weight 0. -/
theorem turn_sum {b δ : ℕ} (h : δ < 2 ^ b) (f g : ℕ → ℤ) (e : ∀ y, 0 < y → y < 2 ^ b → f y = g (y ^^^ δ)) (a : ℤ) :
    ∑ y ∈ range (2 ^ b), ((δ : ℤ) - (y ^^^ δ : ℕ)) * f y = (δ + a) * ∑ x ∈ range (2 ^ b), 1 * g x - ∑ x ∈ range (2 ^ b), (x + a) * g x := by
  have lt (x) (hx : x ∈ range (2 ^ b)) : x ^^^ δ ∈ range (2 ^ b) := mem_range.2 (Nat.xor_lt_two_pow (mem_range.1 hx) h)
  have back (x : ℕ) : x ^^^ δ ^^^ δ = x := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_bij' (fun y _ => y ^^^ δ) (fun x _ => x ^^^ δ) lt lt (fun y _ => back y) (fun x _ => back x) fun y hy => ?_
  rcases Nat.eq_zero_or_pos y with rfl | y0
  · simp
  · rw [e y y0 (mem_range.1 hy)]; ring
theorem put_length (x) : (put x).length = 17472 := by rw [put, flat_size (n := 7) fun _ => by simp, List.length_range]
theorem got_put {x : ℕ → ℤ} (h : Fit 14 9984 x) (r : Bytes) {i} (hi : i < 9984) : got (put x ++ r) i = x i := by
  have small (l) (hl : l < 4) : (x (4 * (i / 4) + l) + 2 ^ 13).toNat < 2 ^ 14 := by have := h (4 * (i / 4) + l) (by omega); omega
  have a0 := small 0 (by omega); have a1 := small 1 (by omega); have a2 := small 2 (by omega); have a3 := small 3 (by omega)
  have at' := h i hi
  rw [got, put, piece (w := 7) (fun _ _ => by simp) (show i / 4 < 2496 by omega), number_le, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  have e : i = 4 * (i / 4) + i % 4 := by omega
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases this with q | q | q | q <;> rw [q] at e ⊢ <;> rw [← e] at * <;> omega
theorem depth_le (t) : 0 < depth t ∧ depth t ≤ 6 ∧ (t ≠ 0 → depth t = 5) := by unfold depth; split <;> omega
theorem chosen {s p} (h : Agree 220 s p) {t} (ht : t < 2) : ∀ c < 20, ∀ l < depth t, (cut 32 (20 * depth t) (p.strings.drop (32 * 120 * t)))[depth t * c + l]! =
    (((cut 64 (20 * depth t) (s.drop (64 * 120 * t))).map (cut 32 2))[depth t * c + l]!)[choice (depth t) c ((p.choices.drop (120 * t)).take (20 * depth t)) l]! := by
  intro c hc l hl
  have d := depth_le t
  have lt : depth t * c + l < 20 * depth t := by nlinarith
  have top : 120 * t + 20 * depth t ≤ 220 := by rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [depth]
  generalize depth t = b at *
  obtain ⟨le, e⟩ := h.2 (120 * t + (b * c + l)) (by omega)
  have pick : ((p.choices.drop (120 * t)).take (20 * b))[b * c + l]! = p.choices[120 * t + (b * c + l)]! := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt lt, List.getElem?_drop]
  rw [cut_at _ lt, List.drop_drop, show 32 * 120 * t + 32 * (b * c + l) = 32 * (120 * t + (b * c + l)) by ring, e, cut, List.map_map, range_at _ lt, Function.comp, GlazeLasting.Trees.choice, pick,
    Nat.mod_eq_of_lt (by omega), cut_at _ (by omega), List.drop_take, List.take_take, List.drop_drop, List.drop_drop, min_eq_left (by omega)]
  congr 2; ring
theorem roots_at (R : Bytes) {t} (ht : t < 2) : ((cut 32 40 R).drop (20 * t)).take 20 = cut 32 20 (R.drop (640 * t)) := by
  refine List.ext_getElem (by simp [cut]; omega) fun i _ _ => ?_
  simp only [cut, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range, List.drop_drop]
  congr 2; ring
theorem counters_fit (n y rs) : (Tags.counters onQ n y rs).length = 20 * ((n + 27) / 28) ∧ ∀ t ∈ Tags.counters onQ n y rs, t < 256 := by
  refine ⟨by rw [Tags.counters, flat_size (n := (n + 27) / 28) fun _ => by simp, List.length_range], fun t m => ?_⟩
  obtain ⟨c, -, m⟩ := List.mem_flatMap.1 m
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
  unfold Tags.counter
  cases e : List.find? _ (List.range 255) with
  | none => simp
  | some a => have := List.mem_range.1 (List.mem_of_find?_eq_some e); simp; omega
theorem wide_at {f : ℕ → ℤ} (h : ∀ m < 4, 0 ≤ f m ∧ f m < Q2) (r : Bytes) {m} (hm : m < 4) : (number (((packWide (listOf 4 f) ++ r).drop (22 * m)).take 22) : ℤ) = f m := by
  have q : (Q2 : ℤ) < 256 ^ 22 := by unfold Q2; norm_num [Moulin.P, GlazeLasting.Q]
  have := h m hm
  rw [packWide, listOf, List.flatMap_map, piece (w := 22) (fun _ _ => by simp) hm, number_le, Nat.mod_eq_of_lt (by zify; rw [Int.toNat_of_nonneg this.1]; omega), Int.toNat_of_nonneg this.1]

/-- hold with no test on the range of long keys. -/
def hold0 [moulin_core.Ext] (G : GlazeLasting.Trees.Grown) (sid : Bytes) (j h : ℕ) (choices strings m listed : Bytes) : Go Held := do
  let some counters := Packed.readCounters (20 * 294) (m.drop Shape.keys) | throw .Form
  let some samples := Packed.readSamples 148 8207 listed | throw .Form
  let part τ := m.drop (19200 + 17560 * τ)
  let moves x := number (((part (x / 4)).drop (17472 + 22 * (x % 4))).take 22)
  tested (need (∀ x < 160, moves x < Q2) .Form)
  let M t := (m.drop (10240 * t)).take (20 * (64 * depth t + 128)); let e t := (choices.drop (120 * t)).take (20 * depth t)
  let s t := cut 32 (20 * depth t) (strings.drop (32 * 120 * t))
  tested (need (∀ t < 2, G.Passes (names sid j h t) (depth t) (M t) (e t) (s t)) .Transfer)
  let δ τ := (G.digits (depth (τ / 20)) (e (τ / 20)))[τ % 20]!
  let f τ := let t := τ / 20; leaf sid j h τ (G.turned (names sid j h t) (depth t) (τ % 20) (G.digits (depth t) (e t))
    (G.paths (names sid j h t) (depth t) (M t) (e t) (s t))) (δ τ)
  let w τ y : ℤ := δ τ - (y ^^^ δ τ : ℕ); let ν τ : ℤ := δ τ + least (τ / 20)
  let trees x := let τ := x / 9984; vector τ (f τ) (w τ) (x % 9984) + ν τ * got (part τ) (x % 9984)
  let long := byColumn 9984 trees; let digits := byColumn 1 ν
  tested (need True .Column)
  let V ← drawn (vectors sid j)
  pure ⟨ν, digits, trees, fun x => (residue (x / 4) (f (x / 4)) (w (x / 4)) (x % 4) + moves x * ν (x / 4)) % Q2, long,
    fun i => Tags.key onQ (digits (i / 8207)) samples[i % 8207]! (Inner.table V 39 all long i) counters[294 * (i / 8207) + i % 8207 / 28]!⟩
/-- Honest, for it. -/
def Honest0 : Prop := ∀ [moulin_core.Ext] (o : Own) sid key j h strings p x m c listed z, GlazeLasting.Setup.Agree 220 strings p →
  commit GlazeLasting.Trees.grown o sid key j h strings = .ok (x, m, c) → (Packed.readSamples 148 8207 listed).isSome →
  (hold0 GlazeLasting.Trees.grown sid j h p.choices p.strings (m ++ Packed.counters c) listed).run = some z → ∃ y, z = .ok y ∧
    (∀ τ < 40, (∀ i < 9984, y.keys.trees (9984 * τ + i) = y.missing τ * o.secret i - x.trees (9984 * τ + i)) ∧
      ∀ l < 4, y.keys.masks (4 * τ + l) ≡ y.missing τ * o.masks l - x.masks (4 * τ + l) [ZMOD Q2]) ∧
    ∀ c < 20, ∀ i < 9984, y.keys.long (9984 * c + i) = y.digits c * o.secret i - x.long (9984 * c + i)

attribute [local irreducible] listOf put Tags.counters in
theorem untested : Honest0 := by
  intro _ o sid key j h strings p x m c listed z agree made some ran
  obtain ⟨S, eS⟩ := Option.isSome_iff_exists.1 some
  unfold commit at made
  generalize Mldsa.read (GlazeLasting.Draws.stream key "root" h) 0 1280 = R at made
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → Flow, f = fun τ => leaf sid j h τ (grown.leaves (names sid j h (τ / 20)) (depth (τ / 20)) (τ % 20) (cut 32 40 R)[τ]!) 0 := ⟨_, rfl⟩
  have hf' (τ) : leaf sid j h τ (grown.leaves (names sid j h (τ / 20)) (depth (τ / 20)) (τ % 20) (cut 32 40 R)[τ]!) 0 = f τ := by rw [hf]
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Bytes, M = fun t => grown.grow (names sid j h t) (depth t) (cut 32 20 (R.drop (640 * t)))
    ((cut 64 (20 * depth t) (strings.drop (64 * 120 * t))).map (cut 32 2)) := ⟨_, rfl⟩
  have hM' (t) : grown.grow (names sid j h t) (depth t) (cut 32 20 (R.drop (640 * t))) ((cut 64 (20 * depth t) (strings.drop (64 * 120 * t))).map (cut 32 2)) = M t := by rw [hM]
  simp only [hf', roots_at R (show 0 < 2 by omega), roots_at R (show 1 < 2 by omega), hM', need] at made
  split_ifs at made with fit
  swap
  · cases made
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] using made
  clear made
  have lM (t) : (M t).length = 20 * (64 * depth t + 128) := hM' t ▸ grow_length
  have l0 : (M 0).length = 10240 := lM 0
  have l1 : (M 1).length = 8960 := lM 1
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Bytes, g = fun τ => put (fun i => o.secret i - vector τ (f τ) 1 i) ++ packWide (listOf 4 fun m => (o.masks m - residue τ (f τ) 1 m) % Q2) := ⟨_, rfl⟩
  have lg (τ) : (g τ).length = 17560 := by rw [hg, List.length_append, put_length, Wide.Own.packWide_length, listOf, List.length_map, List.length_range]
  rw [← hg] at ran
  generalize hC : Tags.counters onQ 8207 _ o.rests = C at ran
  have fits : C.length = 20 * 294 ∧ ∀ t ∈ C, t < 256 := hC ▸ counters_fit 8207 _ _
  generalize hy : M 0 ++ M 1 ++ (List.range 40).flatMap g ++ Packed.counters C = y at ran
  have lf : ((List.range 40).flatMap g).length = 40 * 17560 := by rw [flat_size lg, List.length_range]
  have tail : y.drop Shape.keys = Packed.counters C := by rw [← hy, List.drop_left' (by simp only [List.length_append, l0, l1, lf]; rfl)]
  have part (τ) (hτ : τ < 40) : ∃ r, y.drop (19200 + 17560 * τ) = g τ ++ r := by
    rw [← hy, ← List.drop_drop, List.append_assoc, List.drop_left' (by rw [List.length_append, l0, l1])]
    exact GlazeLasting.Trees.flat_at (fun i _ => lg i) _ hτ
  have front (t) (ht : t < 2) : (y.drop (10240 * t)).take (20 * (64 * depth t + 128)) = M t := by
    rw [← hy, ← lM t]
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.mul_zero, List.drop_zero, List.append_assoc, List.take_left']
    · rw [List.append_assoc, List.append_assoc, List.drop_left' (by rw [l0]), List.take_left' rfl]
  have q2 : (0 : ℤ) < Q2 := by unfold Q2; norm_num [Moulin.P, GlazeLasting.Q]
  have moves (τ) (hτ : τ < 40) (l) (hl : l < 4) : (number (((y.drop (19200 + 17560 * τ)).drop (17472 + 22 * l)).take 22) : ℤ) = (o.masks l - residue τ (f τ) 1 l) % Q2 := by
    obtain ⟨r, e⟩ := part τ hτ
    rw [e, hg, ← List.drop_drop, List.append_assoc, List.drop_left' (put_length _)]
    exact wide_at (fun _ _ => ⟨Int.emod_nonneg _ q2.ne', Int.emod_lt_of_pos _ q2⟩) r hl
  have le (t) (ht : t < 2) : ((p.choices.drop (120 * t)).take (20 * depth t)).length = depth t * 20 := by
    rw [List.length_take, List.length_drop, agree.1]; rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [depth]
  unfold hold0 at ran
  rw [tail, ← fits.1, Packed.claim.2.1.2.2.1 C fits.2, eS] at ran
  dsimp only at ran
  rw [need, if_pos fun x hx => by
      have := moves (x / 4) (by omega) (x % 4) (by omega)
      have := Int.emod_lt_of_pos (o.masks (x % 4) - residue (x / 4) (f (x / 4)) 1 (x % 4)) q2
      omega,
    need, if_pos fun t ht => by
      rw [front t ht, ← hM']; exact (GlazeLasting.Trees.honest _ _ 20 _ _ _ _ [] [] (depth_le t).1 (le t ht) (chosen agree ht)).1, need] at ran
  rw [if_pos trivial] at ran
  cases eV : vectors sid j <;> rw [eV] at ran
  · cases ran
  refine ⟨_, (Option.some.inj ran).symm, ?_⟩
  clear ran
  dsimp only
  generalize hδ : (fun τ => (grown.digits (depth (τ / 20)) ((p.choices.drop (120 * (τ / 20))).take (20 * depth (τ / 20))))[τ % 20]!) = δ
  have hδ' (τ) : (grown.digits (depth (τ / 20)) ((p.choices.drop (120 * (τ / 20))).take (20 * depth (τ / 20))))[τ % 20]! = δ τ := by rw [← hδ]
  have same (τ) (hτ : τ < 40) : δ τ < 2 ^ depth (τ / 20) ∧ ∀ u, 0 < u → u < 2 ^ depth (τ / 20) → let t := τ / 20; let e := (p.choices.drop (120 * t)).take (20 * depth t)
      leaf sid j h τ (grown.turned (names sid j h t) (depth t) (τ % 20) (grown.digits (depth t) e) (grown.paths (names sid j h t) (depth t)
        ((y.drop (10240 * t)).take (20 * (64 * depth t + 128))) e (cut 32 (20 * depth t) (p.strings.drop (32 * 120 * t))))) (δ τ) u = f τ (u ^^^ δ τ) := by
    have ht : τ / 20 < 2 := by omega
    have d := (hδ' τ).symm.trans (digit_at (depth_le _).1 (le _ ht) (show τ % 20 < 20 by omega))
    have lt : δ τ < 2 ^ depth (τ / 20) := d ▸ GlazeLasting.Trees.digit_lt
    refine ⟨lt, fun u u0 u1 => ?_⟩
    have root : (cut 32 20 (R.drop (640 * (τ / 20))))[τ % 20]! = (cut 32 40 R)[τ]! := by
      rw [cut_at _ (by omega), cut_at _ hτ, List.drop_drop]; congr 2; omega
    simp only [← hf', leaf, Leaves.stream, listOf]
    rw [front _ ht, ← hM', turned (depth_le _).1 (le _ ht) (chosen agree ht) (by omega) u0 u1, ← d, root, range_at _ u1, range_at _ (Nat.xor_lt_two_pow u1 lt), Nat.xor_zero]
  simp only [hδ']
  have trees (τ) (hτ : τ < 40) (i) (hi : i < 9984) := turn_sum (same τ hτ).1 _ (fun u => Leaves.entry (f τ u) i) (fun u a b => congrArg (Leaves.entry · i) ((same τ hτ).2 u a b)) (least (τ / 20))
  have got' (τ) (hτ : τ < 40) (i) (hi : i < 9984) : got (y.drop (19200 + 17560 * τ)) i = o.secret i - vector τ (f τ) 1 i := by
    obtain ⟨r, e⟩ := part τ hτ
    rw [e, hg, List.append_assoc]; exact got_put (fit.1 τ hτ) _ hi
  have div (τ i : ℕ) (hi : i < 9984) : (9984 * τ + i) / 9984 = τ ∧ (9984 * τ + i) % 9984 = i := by omega
  refine (and_iff_left_of_imp fun A c hc i hi => ?long).2 fun τ hτ => ⟨fun i hi => ?trees, fun l hl => ?masks⟩
  case masks =>
    have := turn_sum (same τ hτ).1 _ (fun u => Leaves.mask (f τ u) l) (fun u a b => congrArg (Leaves.mask · l) ((same τ hτ).2 u a b)) (least (τ / 20))
    simp only [show (4 * τ + l) / 4 = τ by omega, show (4 * τ + l) % 4 = l by omega, moves τ hτ l hl, residue, Pi.one_apply] at this ⊢
    rw [this]
    generalize (δ τ : ℤ) + least (τ / 20) = ν
    generalize ∑ x ∈ range _, 1 * Leaves.mask (f τ x) l = A
    generalize ∑ x ∈ range _, _ * Leaves.mask (f τ x) l = B
    refine (Int.mod_modEq ..).trans (((Int.mod_modEq ..).add (((Int.mod_modEq ..).trans ((Int.mod_modEq A _).sub_left _)).mul_right ν)).trans ?_)
    rw [show ν * A - B + (o.masks l - A) * ν = ν * o.masks l - B by ring]
    exact ((Int.mod_modEq B _).sub_left _).symm
  case long =>
    have a := (A c (by omega)).1 i hi; have b := (A (20 + c) (by omega)).1 i hi
    rw [show 9984 * (20 + c) + i = 20 * 9984 + (9984 * c + i) by ring] at b
    simp only [byColumn, Nat.mul_one] at a b ⊢
    rw [a, b]; ring
  case trees =>
    have := trees τ hτ i hi
    simp only [(div τ i hi).1, (div τ i hi).2, got' τ hτ i hi, vector, Pi.one_apply] at this ⊢
    rw [this]; ring
attribute [local irreducible] listOf put Tags.counters Inner.value Inner.places Packed.readSamples Packed.readCounters Packed.samples in
theorem link [moulin_core.Ext] {sid j h ch st m l y} (e : (hold0 grown sid j h ch st m l).run = some (.ok y)) (f : Fit 24 199680 y.keys.long) :
    (hold grown sid j h ch st m l).run = some (.ok y) := by
  unfold hold0 at e; unfold hold
  split at e
  swap; · cases e
  split at e
  swap; · cases e
  rename_i C hC _ S hS
  rw [hC, hS]
  cases hV : vectors sid j with
  | none => simp only [hV, need, tested, drawn] at e; split_ifs at e <;> cases e
  | some V =>
    simp only [hV, need, tested, drawn] at e ⊢
    split_ifs at e with a b
    · cases e; rw [if_pos a, if_pos b, if_pos f]; rfl
    all_goals cases e
attribute [local irreducible] listOf put Tags.counters Inner.value Inner.places Packed.readSamples Packed.readCounters Packed.samples in
theorem unlink [moulin_core.Ext] {sid j h ch st m l z} (e : (hold grown sid j h ch st m l).run = some z) : z = .error .Column ∨ (hold0 grown sid j h ch st m l).run = some z := by
  unfold hold at e; unfold hold0
  cases hC : Packed.readCounters (20 * 294) (m.drop Shape.keys) <;> rw [hC] at e
  · exact .inr e
  cases hS : Packed.readSamples 148 8207 l <;> rw [hS] at e
  · exact .inr e
  simp only [need] at e ⊢
  split_ifs at e ⊢
  · exact .inr e
  · exact .inl (Option.some.inj e).symm
  all_goals exact .inr e
theorem honest : Honest := fun o sid key j h strings p x m c listed z a b s e => (unlink e).imp_right (untested o sid key j h strings p x m c listed z a b s)
attribute [local irreducible] listOf put Tags.counters Inner.value Inner.places Packed.readSamples Packed.readCounters Packed.samples in
theorem ends [moulin_core.Ext] {sid j h ch st m l} (hV : (vectors sid j).isSome) :
    ∃ z, (hold0 grown sid j h ch st m l).run = some z ∧ ∀ y, z = .ok y → y.digits = chosenDigits ch := by
  obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 hV
  unfold hold0
  cases Packed.readCounters (20 * 294) (m.drop Shape.keys)
  · exact ⟨_, rfl, fun _ e => nomatch e⟩
  cases Packed.readSamples 148 8207 l
  · exact ⟨_, rfl, fun _ e => nomatch e⟩
  simp only [hV, need]
  split_ifs
  · exact ⟨_, rfl, fun _ e => by cases e; rfl⟩
  all_goals exact ⟨_, rfl, fun _ e => nomatch e⟩
theorem passes : Passes := by
  intro _ o sid key j h strings p x m c listed a b s hV t
  obtain ⟨z, e, d⟩ := ends (h := h) (ch := p.choices) (st := p.strings) (m := m ++ Packed.counters c) (l := listed) hV
  obtain ⟨y, rfl, -, r⟩ := untested o sid key j h strings p x m c listed z a b s e
  refine ⟨y, link e fun i hi => ?_, d y rfl⟩
  have := r (i / 9984) (by omega) (i % 9984) (by omega)
  rw [Nat.div_add_mod, d y rfl] at this
  rw [this]; exact t i hi
/-- No digit passes 1,024 in size. -/
theorem digit_size {ch : Bytes} (l : ch.length = 220) {c} (hc : c < 20) : |chosenDigits ch c| ≤ 1024 := by
  have le (t) (ht : t < 2) : ((ch.drop (120 * t)).take (20 * depth t)).length = depth t * 20 := by
    rw [List.length_take, List.length_drop, l]; rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [depth]
  have lt (t) (ht : t < 2) : (grown.digits (depth t) ((ch.drop (120 * t)).take (20 * depth t)))[c]! < 2 ^ depth t :=
    digit_at (depth_le t).1 (le t ht) hc ▸ GlazeLasting.Trees.digit_lt
  have a := lt 0 (by omega); have b := lt 1 (by omega)
  simp only [chosenDigits, byColumn, Nat.mul_one, show c / 20 = 0 by omega, show (20 + c) / 20 = 1 by omega, show c % 20 = c by omega, show (20 + c) % 20 = c by omega]
  generalize (grown.digits (depth 0) _)[c]! = u at a ⊢
  generalize (grown.digits (depth 1) _)[c]! = v at b ⊢
  simp only [depth, least] at a b ⊢
  norm_num at a b ⊢
  rw [abs_le]; omega
end Refine.GlazeSamples.Keys.Fair
