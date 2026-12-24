import Refine.PingoHelped.Proof.Reloads
/-! # Rounds 3 to 5 of several runs -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open Refine.Pingo.Witness (Eats)
namespace Rd
open Refine.Pingo.Rd Refine.Pingo.Rl
open Refine.Pingo.Run (coeffs below)

/-- A message of round 3 on the stream f and the contribution (u, w). -/
def entryOf (x : Plan) (f : Flow) (u w : List ℕ) : Bytes :=
  read f 0 64 ++ xor (putBits (.replicate x.steps 10) u ++ putBits (.replicate 1536 23) w) (read f 64 x.part)
def Form (x : Plan) (u w : List ℕ) : Prop := (u.length = x.steps ∧ ∀ v ∈ u, v < 2 ^ 10) ∧ w.length = 1536 ∧ ∀ v ∈ w, v < Common.q
theorem entry_length (x f u w) : (entryOf x f u w).length = 64 + x.part := by
  rw [entryOf, List.length_append, lr, Refine.Pingo.xor, List.length_zipWith, lr, List.length_append, bits_length, bits_length, Rl.steps_bytes]
  exact congrArg _ (min_self _)
/-- The record that round 5 forms on the opened values y. -/
def recordOf (s : Run) (y : List (List ℕ × List ℕ)) : Record :=
  let steps := (range s.k.x.steps).map fun c => (y.map (·.1[c]!)).sum % 1024
  let less := Run.imageOf s.k.x s.rho (fun c => (steps[c.val]! : ℕ), fun c => (steps[1280 + c.val]! : ℕ))
  ⟨s.did, s.k.sid, hashed "pingo/key-list" (s.k.sid ++ s.listed) 64, s.k.salt, s.rho, steps,
    ofFn fun c => (((y.map (·.2[c.val]!)).sum : ℕ) - less c).val⟩
/-- Round 5 passes on any strings sd and any well-formed contributions, and sums just these. -/
theorem opens (C : Crypto) (s : Run) (sd : ℕ → Bytes) (u w : ℕ → List ℕ)
    (hsd : ∀ j < s.N, (sd j).length = 64) (hf : ∀ j < s.N, Form s.k.x (u j) (w j))
    (hl : s.listed = (range s.N).flatMap fun j => entryOf s.k.x (s.sealing j (sd j)) (u j) (w j)) :
    (∃ st sg, (s.certify C ((range s.N).flatMap sd)).run =
      some (.ok ((recordText (recordOf s ((range s.N).map fun j => (u j, w j))), st, sg), []))) ∨
    (s.certify C ((range s.N).flatMap sd)).run = some (.error .Own) ∧
      ¬ s.Signs C (recordText (recordOf s ((range s.N).map fun j => (u j, w j)))) := by
  have q23 : Common.q < 2 ^ 23 := by norm_num [Common.q]
  have g1 (j) (hj : j < s.N) := bits_back s.k.x.steps 10 (u j) (hf j hj).1.1 (hf j hj).1.2
  have g2 (j) (hj : j < s.N) := bits_back 1536 23 (w j) (hf j hj).2.1 fun v hv => ((hf j hj).2.2 v hv).trans q23
  have l1 (j) : (putBits (.replicate s.k.x.steps 10) (u j)).length = s.k.x.steps * 10 / 8 := (bits_length ..).trans (Rl.steps_bytes _)
  have l2 (j) : (putBits (.replicate 1536 23) (w j)).length = 4416 := bits_length ..
  have e (j) (hj : j < s.N) : slice s.listed (64 + s.k.x.part) j = entryOf s.k.x (s.sealing j (sd j)) (u j) (w j) := by
    rw [hl, slice_flat _ (64 + s.k.x.part) _ j (by simpa using hj) fun _ _ => entry_length .., List.getElem_range]
  unfold Run.Signs Run.certify image' recordOf
  dsimp only
  unfold entryOf at e
  generalize getBits (.replicate s.k.x.steps 10) = G at *
  generalize getBits (.replicate 1536 23) = G' at *
  generalize putBits (.replicate s.k.x.steps 10) = A at *
  generalize putBits (.replicate 1536 23) = B at *
  have m := Eats.mapM (f := fun j => (do
      let sd ← take 64
      need (read (s.sealing j sd) 0 64 = (slice s.listed (64 + s.k.x.part) j).take 64) .Test
      within (xor ((slice s.listed (64 + s.k.x.part) j).drop 64) (read (s.sealing j sd) 64 s.k.x.part)) do pure (← orElse .Malformed (G (← take (s.k.x.steps * 10 / 8))), ← (do
        let t ← orElse .Malformed (G' (← take 4416))
        need (∀ v ∈ t, v < Common.q) .Malformed
        pure t)) : P (List ℕ × List ℕ))) (range s.N) sd (fun j => (u j, w j)) fun j hj => by
    have hj : j < s.N := by simpa using hj
    have lo : (A (u j) ++ B (w j)).length = s.k.x.part := by rw [List.length_append, l1, l2, Plan.part]
    refine (Eats.take (hsd j hj)).bind1 ((Eats.need ?_).bind0 ?_)
    · rw [e j hj]; exact (List.take_left' (lr ..)).symm
    · rw [e j hj, List.drop_left' (lr ..), xor_twice _ _ (by rw [lo, lr])]
      exact Eats.within ((Eats.take (l1 j)).bind ((Eats.orElse (g1 j hj)).bind0
        (((Eats.take (l2 j)).bind1 ((Eats.orElse (g2 j hj)).bind0 ((Eats.need (hf j hj).2.2).bind0 (f := fun _ => pure (w j)) (.pure (w j))))).bind1 (.pure _))))
  have := m []
  rw [List.append_nil] at this
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_orElse]
  generalize C.sign _ _ _ _ = o
  cases o
  exacts [.inr ⟨rfl, nofun⟩, .inl ⟨_, _, rfl⟩]
/-- Round 4 passes on each list of the right length with the own entry in place. -/
theorem opened (s : Run) (l : Bytes) (h : l.length = (64 + s.k.x.part) * s.N) (o : slice l (64 + s.k.x.part) s.k.i = s.own ++ s.part) :
    (s.open l).run = some (.ok (({ s with listed := l }, s.sd), [])) := by
  have := (Eats.take h) []
  rw [List.append_nil] at this
  unfold Run.open
  rw [run_bind, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_done, if_pos rfl]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [run_bind, run_need, if_pos o]
  rfl
theorem taken_length (x : Plan) (z : Common.Pair) : ((coeffs z).take x.steps).length = x.steps := by
  rw [List.length_take, Refine.Pingo.Run.coeffs, List.length_append, List.length_ofFn, List.length_ofFn]
  unfold Plan.steps; split <;> omega
/-- What round 3 sends has the form that round 5 opens. -/
theorem committed (s : Run) (m : Bytes) (y) (h : (s.commit m).run = some (.ok y)) :
    ∃ u w, Form s.k.x u w ∧ y.1.2 = entryOf s.k.x (s.sealing s.k.i y.1.1.sd) u w ∧ y.1.1.own ++ y.1.1.part = y.1.2 ∧ y.1.1.sd.length = 64 ∧
      y.1.1.k.sid = s.k.sid ∧ y.1.1.k.i = s.k.i ∧ (y.1.1.did = s.did ∧ y.1.1.k.x = s.k.x) ∧
      y.1.1.rho = (hashed "pingo/key-toss" (s.k.sid ++ m.take (64 * s.N)) 96).take 32 ∧
      y.1.1.k.salt = (hashed "pingo/key-toss" (s.k.sid ++ m.take (64 * s.N)) 96).drop 32 := by
  unfold Run.commit at h
  obtain ⟨c, hc, h⟩ := inv h
  have hc' : c.1 = m.take (64 * s.N) := by
    rw [run_take] at hc
    split at hc
    · exact (congrArg Prod.fst (Except.ok.inj (Option.some.inj hc))).symm
    · exact absurd hc (by simp)
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨ms, -, h⟩ := inv h
  have fl (z : Common.Pair) (g : ℕ → ℤ → ℤ) : (((coeffs z).take s.k.x.steps).mapIdx fun c v => (g c v % 1024).toNat).length = s.k.x.steps ∧
      ∀ v ∈ ((coeffs z).take s.k.x.steps).mapIdx fun c v => (g c v % 1024).toNat, v < 2 ^ 10 := by
    refine ⟨by rw [List.length_mapIdx, taken_length], fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hv
    generalize g _ _ = z
    omega
  rw [run_pure] at h
  have e := Except.ok.inj (Option.some.inj h)
  subst e
  rw [← hc']
  have ee (f u w) : read f 0 64 ++ xor (putBits (.replicate s.k.x.steps 10) u ++ putBits (.replicate 1536 23) w) (read f 64 s.k.x.part) =
    entryOf s.k.x f u w := rfl
  dsimp only
  refine ⟨_, _, ?_, ee _ _ _, rfl, hashed_length .., rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
  exact ⟨fl _ _, fn_length _, fn_lt _⟩

/-- What the runs of all parties share after round 3. -/
theorem shared {x s m y sid did coins} (h : Passed x s m y sid did coins) : ∃ u w : ℕ → List ℕ, ∀ j < x.row.N, Form x (u j) (w j) ∧
    (y j).1.2 = entryOf x (cshake "pingo/key-commit" (sid ++ two j ++ (y j).1.1.sd)) (u j) (w j) ∧ (y j).1.1.own ++ (y j).1.1.part = (y j).1.2 ∧
    (y j).1.1.sd.length = 64 ∧ (y j).1.1.k.sid = sid ∧ (y j).1.1.k.i = j ∧ (y j).1.1.did = did ∧ (y j).1.1.k.x = x ∧
    (y j).1.1.rho = (hashed "pingo/key-toss" (sid ++ coins) 96).take 32 ∧ (y j).1.1.k.salt = (hashed "pingo/key-toss" (sid ++ coins) 96).drop 32 := by
  have h := h.2
  have c (j) (hj : j < x.row.N) := committed (s j) (m j) (y j) (h j hj).2.2.2.2.2
  choose! u w c using c
  refine ⟨u, w, fun j hj => ?_⟩
  obtain ⟨e0, e1, e2, e3, e4, -⟩ := h j hj
  obtain ⟨c1, c2, c3, c4, c5, c6, ⟨c7, c8⟩, c9, c10⟩ := c j hj
  rw [Run.sealing, e0, e1, e2] at c2
  rw [Run.N, e0, e2, e4] at c9 c10
  exact ⟨e0 ▸ c1, c2, c3, c4, c5.trans e2, c6.trans e1, c7.trans e3, c8.trans e0, c9, c10⟩
/-- Round 5 at party j on the relayed messages. -/
theorem opens_at (C : Crypto) {x : Plan} (y : ℕ → (Run × Bytes) × Bytes) (sid : Bytes) (u w : ℕ → List ℕ) (j : ℕ) (ex : (y j).1.1.k.x = x)
    (es : (y j).1.1.k.sid = sid) (c : ∀ l < x.row.N, Form x (u l) (w l) ∧ (y l).1.1.sd.length = 64 ∧
      (y l).1.2 = entryOf x (cshake "pingo/key-commit" (sid ++ two l ++ (y l).1.1.sd)) (u l) (w l)) :
    let r : Run := { (y j).1.1 with listed := (range x.row.N).flatMap fun j => (y j).1.2 }
    let o := (r.certify C ((range x.row.N).flatMap fun j => (y j).1.1.sd)).run
    let z := recordText (recordOf r ((range x.row.N).map fun j => (u j, w j)))
    (∃ st sg, o = some (.ok ((z, st, sg), []))) ∨ o = some (.error .Own) ∧ ¬ r.Signs C z := by
  subst ex es
  exact opens C ({ (y j).1.1 with listed := (range (y j).1.1.k.x.row.N).flatMap fun j => (y j).1.2 } : Run) (fun j => (y j).1.1.sd) u w
    (fun l hl => (c l hl).2.1) (fun l hl => (c l hl).1) (List.flatMap_congr fun l hl => (c l (by simpa using hl)).2.2)
theorem honest : Finishes := by
  intro C x s m y sid did coins h
  obtain ⟨u, w, c⟩ := shared h
  have len (j) (hj : j ∈ range x.row.N) : (y j).1.2.length = 64 + x.part := by rw [(c j (by simpa using hj)).2.1, entry_length]
  let toss := hashed "pingo/key-toss" (sid ++ coins) 96
  let r : Run := ⟨did, [], [], [], 0, ⟨x, sid, toss.drop 32, [], 0, fun _ => []⟩, [], [], (range x.row.N).flatMap fun j => (y j).1.2, toss.take 32, [], []⟩
  have same (a b : Run) (z) (h0 : a.k.x = b.k.x) (h1 : a.did = b.did) (h2 : a.k.sid = b.k.sid) (h3 : a.listed = b.listed) (h4 : a.k.salt = b.k.salt)
      (h5 : a.rho = b.rho) : recordOf a z = recordOf b z := by unfold recordOf; rw [h0, h1, h2, h3, h4, h5]
  refine ⟨recordText (recordOf r ((range x.row.N).map fun j => (u j, w j))), fun j hj => ?_⟩
  obtain ⟨-, -, c3, -, c5, c6, c7, c8, c9, c10⟩ := c j hj
  refine ⟨opened _ _ ?_ ?_, ?_⟩
  · rw [flat_length _ _ _ len, List.length_range, Run.N, c8]
  · rw [c6, c8, slice_flat _ _ _ j (by simpa using hj) len, List.getElem_range, c3]
  · have e := opens_at C y sid u w j c8 c5 fun l hl => ⟨(c l hl).1, (c l hl).2.2.2.1, (c l hl).2.1⟩
    dsimp only at e
    rwa [same ({ (y j).1.1 with listed := (range x.row.N).flatMap fun j => (y j).1.2 } : Run) r _ c8 c7 c5 rfl c10 c9] at e

section
variable (s : Run)
def strm (l : String) (j : ℕ) : Flow := cshake l (s.k.salt ++ le 8 (s.pair j) ++ s.k.root (s.pair j))
def uOf : List ℕ := ((coeffs s.k.carried).take s.k.x.steps).mapIdx fun c v =>
  ((v + (s.others.map fun j => sg s.k.i j * number (read (strm s "pingo/key-fraction" j) (2 * c) 2)).sum) % 1024).toNat
def wOf : List ℕ := ofFn fun c => (Run.imageOf s.k.x s.rho s.k.carried c + ((s.others.zip (s.others.map fun j =>
  (below (strm s "pingo/key-mask" j)).getD [])).map fun y => (sg s.k.i y.1 : Fq) * (y.2[c.val]! : ℕ)).sum).val
end
/-- The values behind the pad of round 3. -/
theorem committed_values (s : Run) (m : Bytes) (y) (h : (s.commit m).run = some (.ok y)) :
    y.1.2 = entryOf s.k.x (s.sealing s.k.i y.1.1.sd) (uOf y.1.1) (wOf y.1.1) := by
  unfold Run.commit at h
  obtain ⟨c, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨_, -, h⟩ := inv h
  obtain ⟨⟨ms, rest⟩, hm, h⟩ := inv h
  have hm := mapM_ends _ [] _ _ _ hm
  dsimp only at hm
  subst hm
  rw [run_pure] at h
  have e := Except.ok.inj (Option.some.inj h)
  subst e
  have ee (f f' u u' w w') (a : f = f') (b : u = u') (c : w = w') :
      read f 0 64 ++ xor (putBits (.replicate s.k.x.steps 10) u ++ putBits (.replicate 1536 23) w) (read f 64 s.k.x.part) =
        entryOf s.k.x f' u' w' := by
    subst a b c; rfl
  dsimp only
  refine ee _ _ _ _ _ _ rfl ?_ ?_
  · unfold uOf strm sg; rfl
  · unfold wOf strm sg; rfl
/-- With one salt and equal roots of pairs the masks cancel in both sums. -/
theorem masks_cancel {x : Plan} (z : ℕ → Run) (salt : Bytes) (h : ∀ j < x.row.N, (z j).k.i = j ∧ (z j).k.salt = salt ∧ (z j).k.x = x)
    (pair : ∀ i < x.row.N, ∀ j < x.row.N, (z i).k.root (2 ^ i ||| 2 ^ j) = (z j).k.root (2 ^ j ||| 2 ^ i)) :
    (∀ c < x.steps, ((((range x.row.N).map fun j => (uOf (z j))[c]!).sum : ℕ) : ZMod 1024) =
      ((((range x.row.N).map fun j => (coeffs (z j).k.carried)[c]!).sum : ℤ) : ZMod 1024)) ∧
    ∀ c, ((((range x.row.N).map fun j => (wOf (z j))[c.val]!).sum : ℕ) : Fq) = ((range x.row.N).map fun j => Run.imageOf x (z j).rho (z j).k.carried c).sum := by
  have st (l) (i) (hi : i < x.row.N) (j) (hj : j < x.row.N) : strm (z i) l j = strm (z j) l i := by
    unfold strm Run.pair; rw [(h i hi).1, (h j hj).1, (h i hi).2.1, (h j hj).2.1, pair i hi j hj, Nat.or_comm]
  have ot (j) (hj : j < x.row.N) : (z j).others = (range x.row.N).filter (· ≠ j) := by rw [Run.others, Run.N, (h j hj).1, (h j hj).2.2]
  have key {R : Type} [CommRing R] (a b : ℕ → R) (M : ℕ → ℕ → ℤ) (sym : ∀ i < x.row.N, ∀ j < x.row.N, M i j = M j i)
      (e : ∀ j < x.row.N, a j = b j + (((((range x.row.N).filter (· ≠ j)).map fun l => sg j l * M j l).sum : ℤ) : R)) :
      ((range x.row.N).map a).sum = ((range x.row.N).map b).sum := by
    have := congrArg (Int.cast : ℤ → R) (cancel x.row.N M sym)
    rw [Int.cast_list_sum, List.map_map, Int.cast_zero] at this
    rw [List.map_congr_left fun j hj => e j (by simpa using hj), List.sum_map_add]
    exact add_eq_left.2 this
  refine ⟨fun c hc => ?_, fun c => ?_⟩
  · rw [Nat.cast_list_sum, Int.cast_list_sum, List.map_map, List.map_map]
    refine key _ _ (fun i j => number (read (strm (z i) "pingo/key-fraction" j) (2 * c) 2)) (fun i hi j hj => by rw [st _ i hi j hj]) fun j hj => ?_
    have l := taken_length x (z j).k.carried
    simp only [Function.comp]
    unfold uOf
    rw [(h j hj).2.2]
    generalize coeffs (z j).k.carried = L at l
    rw [getElem!_pos _ c (by rw [List.length_mapIdx]; omega), getElem!_pos L c (by simp at l; omega), List.getElem_mapIdx, List.getElem_take, ot j hj, (h j hj).1, ← Int.cast_add,
      ← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
    exact ZMod.intCast_mod _ 1024
  · rw [Nat.cast_list_sum, List.map_map]
    refine key _ _ (fun i j => (((below (strm (z i) "pingo/key-mask" j)).getD [])[c.val]! : ℕ)) (fun i hi j hj => by rw [st _ i hi j hj]) fun j hj => ?_
    simp only [Function.comp]
    unfold wOf
    have zp (L : List ℕ) (g : ℕ → List ℕ) (n : ℕ) : ((L.zip (L.map g)).map fun y => (sg j y.1 : Fq) * (y.2[n]! : ℕ)).sum =
        (((L.map fun l => sg j l * ((g l)[n]! : ℕ)).sum : ℤ) : Fq) := by
      induction L with
      | nil => rfl
      | cons a L ih => rw [List.map_cons, List.zip_cons_cons, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [getElem!_pos _ c.val (by rw [List.length_ofFn]; exact c.2), List.getElem_ofFn, ZMod.natCast_zmod_val, ot j hj, (h j hj).1, (h j hj).2.2, zp]
theorem form_of (s : Run) : Form s.k.x (uOf s) (wOf s) := by
  refine ⟨⟨by rw [uOf, List.length_mapIdx, taken_length], fun v hv => ?_⟩, fn_length _, fn_lt _⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hv
  omega
attribute [local irreducible] uOf wOf entryOf Keyed.carried Run.imageOf in
theorem cancelled : Cancels := by
  intro C x s m y sid did coins h pair j hj r hr
  obtain ⟨u, w, c⟩ := shared h
  have e := opens_at C y sid (fun j => uOf (y j).1.1) (fun j => wOf (y j).1.1) j (c j hj).2.2.2.2.2.2.2.1 (c j hj).2.2.2.2.1 fun l hl =>
    ⟨by have := form_of (y l).1.1; rwa [(c l hl).2.2.2.2.2.2.2.1] at this, (c l hl).2.2.2.1, by
      rw [committed_values (s l) (m l) (y l) (h.2 l hl).2.2.2.2.2, Run.sealing, (h.2 l hl).1, (h.2 l hl).2.1, (h.2 l hl).2.2.1]⟩
  dsimp only at e
  rw [hr] at e
  obtain ⟨st, sg, e⟩ | ⟨e, -⟩ := e
  swap
  · cases e
  obtain rfl := Except.ok.inj (Option.some.inj e)
  obtain ⟨a, b⟩ := masks_cancel (x := x) (fun j => (y j).1.1) ((hashed "pingo/key-toss" (sid ++ coins) 96).drop 32) (fun j hj =>
    ⟨(c j hj).2.2.2.2.2.1, (c j hj).2.2.2.2.2.2.2.2.2, (c j hj).2.2.2.2.2.2.2.1⟩) pair
  have ex := (c j hj).2.2.2.2.2.2.2.1
  have g1 (N : ℕ) (f : ℕ → ℕ) (n) (hn : n < N) : ((range N).map f)[n]! = f n := by
    rw [getElem!_pos _ n (by rw [List.length_map, List.length_range]; exact hn), List.getElem_map, List.getElem_range]
  have g2 {N : ℕ} (f : Fin N → ℕ) (n : Fin N) : (ofFn f)[n.val]! = f n := by
    rw [getElem!_pos _ n.val (by rw [List.length_ofFn]; exact n.2), List.getElem_ofFn]
  have p0 (r : Run) (z) : (recordOf r z).rho = r.rho := by unfold recordOf; dsimp only
  have p1 (r : Run) (z) : (recordOf r z).steps = (range r.k.x.steps).map fun c => (z.map (·.1[c]!)).sum % 1024 := by unfold recordOf; dsimp only
  have p2 (r : Run) (z) : (recordOf r z).t = ofFn fun c => (((z.map (·.2[c.val]!)).sum : ℕ) -
      Run.imageOf r.k.x (recordOf r z).rho (fun c => ((recordOf r z).steps[c.val]! : ℕ), fun c => ((recordOf r z).steps[1280 + c.val]! : ℕ)) c).val := by
    unfold recordOf; dsimp only
  have rg (n : ℕ) (f : ℕ → ℕ) : ((range n).map fun c => f c % 1024).length = n ∧ ∀ v ∈ (range n).map fun c => f c % 1024, v < 2 ^ 10 :=
    ⟨by simp, fun v hv => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv; exact Nat.mod_lt _ (by norm_num)⟩
  subst ex
  refine ⟨_, rfl, ⟨p0 _ _, by rw [p1]; exact rg _ _, by rw [p2]; exact ⟨fn_length _, fn_lt _⟩⟩, fun n hn => ?_, fun n => ?_⟩
  · rw [← a n hn, p1, g1 _ _ n hn, List.map_map]
    exact ZMod.natCast_mod _ 1024
  · rw [← b n, p2, g2, ZMod.natCast_zmod_val, List.map_map]
    rfl
end Rd

theorem finishes : Finishes := Rd.honest
theorem cancels : Cancels := Rd.cancelled

end Refine.PingoHelped
