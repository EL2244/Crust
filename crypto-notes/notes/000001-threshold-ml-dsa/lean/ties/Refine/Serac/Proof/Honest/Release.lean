import Refine.Serac.Proof.Honest.Parts
import Refine.Serac.Proof.Release.Base
import Refine.NunatakCores.Proof.Honest.Base
import Refine.NunatakCores.Proof.Honest.Tags
import Refine.SeedEngine.Proof.Terms.Pieces
import Refine.Serac.Proof.Profile.Facts
/-! # A release opens on the keepers' keys -/
noncomputable section
namespace Refine.Serac.Proof.Honest.Rel
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Pads Ident)
open Refine.NunatakCores.Proof.Honest (Paired cancel sum_listed mem_listed sum_others many_len mapM_map sum_upTo fold_residues)
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read)

/-! ## Draws of four values -/
/-- The next four values of a stream. -/
def fourDraw (t : Tape) : Draws Four := do pure (← nextK t, ← nextF t, ← nextSix t, ← nextK t)
/-- n draws of four values. -/
def fours (t : Tape) (n : ℕ) : Option (List Four) := ((List.replicate n ()).mapM fun _ => fourDraw t).run' 0

theorem padFour_eq (t : Tape) (σ : ℤ) (x : Four) : padFour t σ x = (fun π => x + σ • π) <$> fourDraw t := by
  simp only [padFour, fourDraw, map_bind, map_pure]

theorem mapM_padFour (t : Tape) (σ : ℤ) : ∀ (x : List Four) (i : ℕ), (x.mapM (padFour t σ)).run i =
    (((List.replicate x.length ()).mapM fun _ => fourDraw t).run i).map fun r => (List.zipWith (fun a π => a + σ • π) x r.1, r.2)
  | [], i => by simp [List.mapM_nil, StateT.run_pure]
  | a :: x, i => by
    rw [List.mapM_cons, List.length_cons, List.replicate_succ, List.mapM_cons, padFour_eq]
    simp only [StateT.run_bind, StateT.run_map]
    cases h : (fourDraw t).run i with
    | none => simp
    | some p =>
      simp only [Option.map_eq_map, Option.map_some, Option.bind_eq_bind, Option.bind_some, StateT.run_pure]
      rw [mapM_padFour t σ x p.2]
      cases ((List.replicate x.length ()).mapM fun _ => fourDraw t).run p.2 <;> rfl

theorem mapM_padFour_run (t : Tape) (σ : ℤ) (x : List Four) :
    (x.mapM (padFour t σ)).run' 0 = (fours t x.length).map fun π => List.zipWith (fun a p => a + σ • p) x π := by
  simp only [fours, StateT.run'_eq, mapM_padFour]
  cases ((List.replicate x.length ()).mapM fun _ => fourDraw t).run 0 <;> rfl

/-! ## Folds of pads -/
theorem mapM_length {α β : Type} (g : α → Draws β) : ∀ (l : List α) (i : ℕ) (r : List β) (j : ℕ), (l.mapM g).run i = some (r, j) → r.length = l.length
  | [], i, r, j, e => by simp [List.mapM_nil, StateT.run_pure] at e; obtain ⟨rfl, -⟩ := e; rfl
  | a :: l, i, r, j, e => by
    rw [List.mapM_cons, StateT.run_bind] at e
    obtain ⟨⟨b, i'⟩, -, e⟩ := Option.bind_eq_some_iff.1 e
    rw [StateT.run_bind] at e
    obtain ⟨⟨c, i''⟩, ec, e⟩ := Option.bind_eq_some_iff.1 e
    have e' : (b :: c, i'') = (r, j) := Option.some.inj e
    cases e'
    rw [List.length_cons, List.length_cons, mapM_length g l _ _ _ ec]

theorem fours_length {t n π} (e : fours t n = some π) : π.length = n := by
  unfold fours at e
  rw [StateT.run'_eq] at e
  obtain ⟨⟨r, j⟩, er, rfl⟩ := Option.map_eq_some_iff.1 e
  simpa using mapM_length _ _ _ _ _ er

/-- Lane k of the n draws of four values of a stream. -/
def drawnFour (t : Tape) (n k : ℕ) : Four := ((fours t n).getD [])[k]!

theorem fold_fours {P : Pads} {label : String} {n : ℕ} : ∀ {L : List ℕ} {x y : List Four}, x.length = n →
    L.foldlM (fun x l => (x.mapM (padFour (P.tape label 0 l) (P.sign l))).run' 0) x = some y →
    y.length = n ∧ ∀ k < n, y[k]! = x[k]! + (L.map fun l => (P.sign l : Four) * drawnFour (P.tape label 0 l) n k).sum
  | [], _, _, hx, e => by cases e; simp [hx]
  | l :: L, x, y, hx, e => by
    rw [List.foldlM_cons] at e
    obtain ⟨w, ew, e⟩ := Option.bind_eq_some_iff.1 e
    rw [mapM_padFour_run] at ew
    obtain ⟨π, eπ, rfl⟩ := Option.map_eq_some_iff.1 ew
    rw [hx] at eπ
    have lπ := fours_length eπ
    obtain ⟨h1, h2⟩ := fold_fours (n := n) (by simp [hx, lπ]) e
    refine ⟨h1, fun k hk => ?_⟩
    rw [h2 k hk, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    rw [getElem!_pos _ k (by simp [hx, lπ, hk]), List.getElem_zipWith, zsmul_eq_mul, drawnFour, eπ, Option.getD_some,
      getElem!_pos x k (by omega), getElem!_pos π k (by omega)]

theorem padQ_run (t : Tape) (σ : ℤ) (z : List Fq) :
    (padQ t σ z).run' 0 = (manyBelowQ t z.length 0).map fun a => List.zipWith (fun (v : Fq) (p : ℕ) => v + σ * p) z a.1 := by
  rw [StateT.run'_eq]
  cases h : manyBelowQ t z.length 0 <;> simp [padQ, StateT.run, h]

/-! ## Bytes -/
theorem unpackQ_fBytes (y : F) : unpackQ 11 (fBytes y) = some (fCoeffs y) := by
  have := Batch.Proof.Codes.unpackQ_pack (Batch.fCoeffs_spec y).2.1
  rwa [(Batch.fCoeffs_spec y).1] at this
theorem unpackP_sixBytes (y : Six) : unpackP 6 (sixBytes y) = some (sixCoeffs y) := by
  obtain ⟨l6, lt, -⟩ := Proof.sixCoeffs_spec y
  have h := Batch.Proof.Codes.unpack_pack (w := 49) (l := sixCoeffs y) fun x hx => (lt x hx).trans (by decide)
  rw [l6] at h
  simp only [unpackP, sixBytes, h, Option.filter_some]
  simpa using lt
theorem parseThree_three (y : K × F × Six) : parseThree (three y) = some y := by
  have hk := Batch.Proof.Terms.kBytes_length y.1
  have hf := Batch.fBytes_length y.2.1
  simp only [parseThree, three, List.append_assoc]
  rw [List.take_left' hk, List.drop_left' hk, List.take_left' hf, show (64 : ℕ) = 32 + 32 from rfl, ← List.drop_drop,
    List.drop_left' hk, List.drop_left' hf, unpackQ_fBytes, unpackP_sixBytes, Batch.Proof.Terms.kOf_kBytes]
  simp [(Batch.fCoeffs_spec _).2.2, (Proof.sixCoeffs_spec _).2.2]

/-! ## The message of a release, unfolded -/
section
variable (sh : key.Share) (layer : List Bytes) (S : ℕ) (vw : Bytes) (k : Shown) (a : attempts.Attempt) (rest : List Fq) (point : Fp)
  (κ : items.Kit) (σ : Secrets)
theorem releaseMessage_parts {terms msg} (ht : releaseTerms sh S vw k a rest point κ σ = some terms)
    (e : releaseMessage sh layer S vw k a rest point κ σ = some msg) :
    let P := padsOf sh layer S vw
    let keys := three (front σ.own)
    ∃ x z z', P.others.foldlM (fun x l => (x.mapM (padFour (P.tape "serac/release-pad" 0 l) (P.sign l))).run' 0) terms = some x ∧
      P.others.foldlM (fun z l => (padQ (P.tape "serac/response" 0 l) (P.sign l) z).run' 0) (response sh S k.c a) = some z ∧
      (sh.me.val ∈ keepers sh S → underLock vw sh.me.val (keys ++ kBytes σ.own.2.2.2) 1 z = some z') ∧
      (sh.me.val ∉ keepers sh S → z' = z) ∧
      msg = x.flatMap (fun y => three (front y)) ++
        (if sh.me.val ∈ keepers sh S then underWrap vw sh.me.val keys (x.flatMap fun y => kBytes y.2.2.2) else x.flatMap fun y => kBytes y.2.2.2) ++
        qBytes z' := by
  intro P keys
  unfold releaseTerms at ht
  unfold releaseMessage at e
  cases hw : weighed sh vw k a rest with
  | none => simp [hw] at ht
  | some w =>
    obtain ⟨top, low⟩ := w
    simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at ht e
    subst ht
    obtain ⟨x, ex, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨z, ez, e⟩ := Option.bind_eq_some_iff.1 e
    by_cases hj : sh.me.val ∈ keepers sh S
    · simp only [hj, if_true] at e
      obtain ⟨⟨l', z'⟩, ez', e⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨z'', ez'', e'⟩ := Option.map_eq_some_iff.1 ez'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨rfl, rfl⟩ := e'
      exact ⟨x, z, _, ex, ez, fun _ => ez'', fun h => absurd hj h, by simp [hj] at e ⊢; exact e.symm⟩
    · simp only [hj, if_false] at e
      exact ⟨x, z, z, ex, ez, fun h => absurd h hj, fun _ => rfl, by simp [hj] at e ⊢; exact e.symm⟩
end

/-! ## Strings of bytes under xor -/
/-- The bits of a string, as values modulo 2. -/
def bitsOf (b : Bytes) : ℕ → ZMod 2 := fun i => ((number b).testBit i).toNat

theorem toNat_xor (x y : Bool) : (((x ^^ y).toNat : ℕ) : ZMod 2) = x.toNat + y.toNat := by cases x <;> cases y <;> decide

theorem xorBytes_length {a b : Bytes} (h : a.length = b.length) : (xorBytes a b).length = a.length := by simp [xorBytes, h]

theorem bitsOf_xor {a b : Bytes} (h : a.length = b.length) : bitsOf (xorBytes a b) = bitsOf a + bitsOf b := by
  funext i
  simp only [bitsOf, Pi.add_apply, Batch.Proof.Terms.number_xor h, Nat.testBit_xor, toNat_xor]

theorem bitsOf_inj {a b : Bytes} (h : a.length = b.length) (e : bitsOf a = bitsOf b) : a = b := by
  have : number a = number b := Nat.eq_of_testBit_eq fun i => by
    have := congrFun e i
    simp only [bitsOf] at this
    cases h1 : (number a).testBit i <;> cases h2 : (number b).testBit i <;> simp_all
  rw [← Batch.Proof.Terms.le_number a, ← Batch.Proof.Terms.le_number b, this, h]

theorem number_zeros : ∀ L : ℕ, number (List.replicate L (0 : Fin 256)) = 0
  | 0 => rfl
  | L + 1 => by
    have := number_zeros L
    simp only [number, List.replicate_succ, List.map_cons, Nat.ofDigits_cons] at this ⊢
    rw [this]; rfl

theorem bitsOf_zeros (L : ℕ) : bitsOf (List.replicate L 0) = 0 := by
  funext i; simp [bitsOf, number_zeros]

theorem kBytes_len (y : K) : (kBytes y).length = 32 := Batch.Proof.Terms.kBytes_length y

theorem kBytes_add (a b : K) : kBytes (a + b) = xorBytes (kBytes a) (kBytes b) := by
  have l : (xorBytes (kBytes a) (kBytes b)).length = 32 := by rw [xorBytes_length (by rw [kBytes_len, kBytes_len]), kBytes_len]
  rw [← Batch.Proof.Terms.kBytes_kOf l, Batch.Proof.Terms.kOf_xor (by rw [kBytes_len, kBytes_len]), Batch.Proof.Terms.kOf_kBytes,
    Batch.Proof.Terms.kOf_kBytes]

theorem kBytes_zero : kBytes 0 = List.replicate 32 0 := by
  have l : (List.replicate 32 (0 : Fin 256)).length = 32 := List.length_replicate
  have e : kOf (List.replicate 32 0) = 0 := by
    show digits gen (number (List.replicate 32 0)) = 0
    rw [number_zeros]; simp [digits]
  rw [← e, Batch.Proof.Terms.kBytes_kOf l]

theorem flat_add : ∀ (l m : List K), l.length = m.length →
    (List.zipWith (· + ·) l m).flatMap kBytes = xorBytes (l.flatMap kBytes) (m.flatMap kBytes)
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    simp only [List.zipWith_cons_cons, List.flatMap_cons]
    rw [kBytes_add, flat_add l m (by simpa using h), xorBytes, xorBytes, xorBytes,
      List.zipWith_append (by rw [kBytes_len, kBytes_len])]

theorem flat_length (l : List K) : (l.flatMap kBytes).length = 32 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, kBytes_len, ih]; ring

theorem flatten_zeros : ∀ n : ℕ, (List.replicate n (List.replicate 32 (0 : Fin 256))).flatten = List.replicate (32 * n) 0
  | 0 => rfl
  | n + 1 => by
    rw [show List.replicate (n + 1) (List.replicate 32 (0 : Fin 256)) = List.replicate 32 0 :: List.replicate n (List.replicate 32 0) from rfl,
      List.flatten_cons, flatten_zeros n, ← List.replicate_add]
    congr 1; ring

theorem bits_sum (n : ℕ) (g : ℕ → ℕ → K) : ∀ s : Finset ℕ,
    bitsOf (((List.range n).map fun i => ∑ j ∈ s, g j i).flatMap kBytes) = ∑ j ∈ s, bitsOf (((List.range n).map (g j)).flatMap kBytes) := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have : ((List.range n).map fun _ : ℕ => (0 : K)).flatMap kBytes = List.replicate (32 * n) 0 := by
      rw [List.map_const', List.flatMap_replicate, kBytes_zero, List.length_range, flatten_zeros]
    simp only [Finset.sum_empty]
    rw [this, bitsOf_zeros]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show ((List.range n).map fun i => g a i + ∑ j ∈ s, g j i) =
        List.zipWith (· + ·) ((List.range n).map (g a)) ((List.range n).map fun i => ∑ j ∈ s, g j i) by
      simp [List.zipWith_map, List.zipWith_self]]
    rw [flat_add _ _ (by simp), bitsOf_xor (by rw [flat_length, flat_length]; simp), ih]

theorem fold_xor (L : ℕ) : ∀ (l : List Bytes) (b : Bytes), b.length = L → (∀ c ∈ l, c.length = L) →
    (l.foldl xorBytes b).length = L ∧ bitsOf (l.foldl xorBytes b) = bitsOf b + (l.map bitsOf).sum
  | [], b, hb, _ => by simp [hb]
  | c :: l, b, hb, hl => by
    have hc := hl c (by simp)
    obtain ⟨h1, h2⟩ := fold_xor L l (xorBytes b c) (by rw [xorBytes_length (by rw [hb, hc]), hb]) fun d hd => hl d (by simp [hd])
    refine ⟨by simpa using h1, ?_⟩
    rw [List.foldl_cons, h2, bitsOf_xor (by rw [hb, hc]), List.map_cons, List.sum_cons, add_assoc]

theorem fold_wrap (vw : Bytes) (L : ℕ) (f : ℕ → ℕ) : ∀ (l : List (Bytes × ℕ)) (b : Bytes), b.length = L →
    (l.foldl (fun b x => underWrap vw (f x.2) x.1 b) b).length = L ∧
    bitsOf (l.foldl (fun b x => underWrap vw (f x.2) x.1 b) b) =
      bitsOf b + (l.map fun x => bitsOf (Refine.Mldsa.read (oracle "serac/wrap" (vw ++ le 1 (f x.2) ++ x.1)) 0 L)).sum
  | [], b, hb => by simp [hb]
  | x :: l, b, hb => by
    have lw : (underWrap vw (f x.2) x.1 b).length = L := by simp [underWrap, xorBytes, Refine.Mldsa.read, hb]
    obtain ⟨h1, h2⟩ := fold_wrap vw L f l _ lw
    refine ⟨by simpa using h1, ?_⟩
    rw [List.foldl_cons, h2, underWrap, hb, bitsOf_xor (by simp [Refine.Mldsa.read, hb]), List.map_cons, List.sum_cons, add_assoc]

/-! ## Lists -/
theorem flat_block {α : Type} [Inhabited α] (f : α → Bytes) (w : ℕ) (hf : ∀ y, (f y).length = w) :
    ∀ (l : List α) (i : ℕ) (rest : Bytes), i < l.length → ((l.flatMap f ++ rest).drop (w * i)).take w = f l[i]!
  | [], i, _, h => absurd h (by simp)
  | a :: l, 0, rest, _ => by simp [List.flatMap_cons, List.append_assoc, List.take_left' (hf a)]
  | a :: l, i + 1, rest, h => by
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf a),
      flat_block f w hf l i rest (by simpa using h)]
    simp

theorem flat_len {α : Type} (f : α → Bytes) (w : ℕ) (hf : ∀ y, (f y).length = w) (l : List α) : (l.flatMap f).length = w * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, hf, ih]; ring

theorem front_sum {ι : Type} (s : Finset ι) (x : ι → Four) : front (∑ j ∈ s, x j) = ∑ j ∈ s, front (x j) := by
  simp only [front, Prod.fst_sum, Prod.snd_sum]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem list_eq_map {β : Type} [Inhabited β] (l : List β) : l = (List.range l.length).map fun i => l[i]! := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem?_eq_getElem h1]

/-- Within a list with no repeats, a sum over the first n members is a sum over the members that the first n hold. -/
theorem sum_first {M : Type} [AddCommMonoid M] (S n : ℕ) (hn : n ≤ (listed S).length) (F : ℕ → M) :
    ∑ j ∈ members S, (if j ∈ (listed S).take n then F j else 0) = ∑ i ∈ Finset.range n, F (listed S)[i]! := by
  have nd := Batch.Proof.listed_nodup S
  rw [← Finset.sum_filter]
  have e : (members S).filter (· ∈ (listed S).take n) = ((listed S).take n).toFinset := by
    ext j; simp only [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨mem_listed.1 (List.mem_of_mem_take h), h⟩⟩
  rw [e, List.sum_toFinset _ (nd.sublist (List.take_sublist _ _))]
  rw [list_eq_map ((listed S).take n), List.map_map, List.length_take, min_eq_left hn, sum_upTo]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  simp only [Function.comp]
  congr 1
  rw [getElem!_pos _ i (show i < ((listed S).take n).length by simp; omega), getElem!_pos _ i (show i < (listed S).length by omega),
    List.getElem_take]

/-! ## A team of signers -/
theorem team_paired {g S sh layer} (h : Team g S sh layer) (d : Bytes) : Paired S fun j => padsOf (sh j) (layer j) S d := by
  refine ⟨fun j hj => ⟨(h.own j hj).2.1, rfl⟩, fun j hj l hl label i => ?_⟩
  simp only [Pads.tape, padsOf, (h.own j hj).1, (h.own j hj).2.1, (h.own l hl).1, (h.own l hl).2.1, h.keys j hj l hl, min_comm j l,
    max_comm j l]

theorem releaseTerms_length {sh S vw k a rest point κ σ terms} (e : releaseTerms sh S vw k a rest point κ σ = some terms) :
    terms.length = f sh.group.profile + 1 := by
  unfold releaseTerms at e
  cases hw : weighed sh vw k a rest with
  | none => simp [hw] at e
  | some w =>
    obtain ⟨top, low⟩ := w
    simp only [hw, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at e
    rw [← e]; simp

theorem response_length (sh : key.Share) (S : ℕ) (c : Fips204.Rq) (a : attempts.Attempt) : (response sh S c a).length = a.y.val.length := by
  simp [response, Refine.NunatakCores.shifted]

/-! ## Locks and indices -/
theorem zipIdx_range {β : Type} (n : ℕ) (g : ℕ → β) : ((List.range n).map g).zipIdx = (List.range n).map fun i => (g i, i) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_zipIdx]

theorem sixBytes_len (y : Six) : (sixBytes y).length = 37 := by
  rw [sixBytes, Batch.Proof.Codes.pack_length, (Proof.sixCoeffs_spec y).1]

theorem three_len (y : K × F × Six) : (three y).length = 101 := by
  simp [three, kBytes_len, Batch.fBytes_length, sixBytes_len]

theorem qBytes_unpack {z : List Fq} (h : z.length = 1280) : unpackQ 1280 (qBytes z) = some (z.map ZMod.val) := by
  have := Batch.Proof.Codes.unpackQ_pack (l := z.map ZMod.val) fun v hv => by
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    exact ZMod.val_lt u
  rwa [List.length_map, h] at this

theorem qBytes_len (z : List Fq) : (qBytes z).length = (z.length * 23 + 7) / 8 := by
  simp [qBytes, Batch.Proof.Codes.pack_length]

theorem underLock_eq {vw l keys σ z z'} (e : underLock vw l keys σ z = some z') :
    ∃ π m, manyBelowQ (oracle "serac/lock" (vw ++ le 1 l ++ keys)) z.length 0 = some (π, m) ∧
      z' = List.zipWith (fun (v : Fq) (p : ℕ) => v + σ * p) z π := by
  unfold underLock at e
  rw [padQ_run] at e
  obtain ⟨⟨π, m⟩, eπ, rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨π, m, eπ, rfl⟩

theorem fold_locks (vw : Bytes) (L : ℕ → ℕ) (B : ℕ → Bytes) (π : ℕ → List ℕ) (m : ℕ → ℕ) :
    ∀ (I : List ℕ) (z : List Fq), (∀ i ∈ I, manyBelowQ (oracle "serac/lock" (vw ++ le 1 (L i) ++ B i)) 1280 0 = some (π i, m i)) →
      (∀ i ∈ I, (π i).length = 1280) → z.length = 1280 →
      I.foldlM (fun z i => underLock vw (L i) (B i) (-1) z) z =
        some ((List.range 1280).map fun k => z[k]! - (I.map fun i => (((π i)[k]! : ℕ) : Fq)).sum)
  | [], z, _, _, hz => by
    simp only [List.foldlM_nil, List.map_nil, List.sum_nil, sub_zero]
    exact congrArg some (list_eq_map z |>.trans (by rw [hz]))
  | i :: I, z, hπ, hl, hz => by
    rw [List.foldlM_cons]
    have e : underLock vw (L i) (B i) (-1) z = some (List.zipWith (fun (v : Fq) (p : ℕ) => v + (-1 : ℤ) * p) z (π i)) := by
      unfold underLock; rw [padQ_run, hz, hπ i (by simp)]; rfl
    have lz : (List.zipWith (fun (v : Fq) (p : ℕ) => v + (-1 : ℤ) * p) z (π i)).length = 1280 := by
      simp [hz, hl i (by simp)]
    rw [e]
    show Option.bind (some _) _ = _
    rw [Option.bind_some, fold_locks vw L B π m I _ (fun j hj => hπ j (by simp [hj])) (fun j hj => hl j (by simp [hj])) lz]
    refine congrArg some (List.map_congr_left fun k hk => ?_)
    have hk := List.mem_range.1 hk
    rw [getElem!_pos _ k (by omega), List.getElem_zipWith, List.map_cons, List.sum_cons, getElem!_pos z k (by omega),
      getElem!_pos (π i) k (by rw [hl i (by simp)]; exact hk)]
    push_cast; ring

/-! ## The claim -/
theorem opensHonest_holds : OpensHonest := by
  intro g S sh layer h kind vw k a rest point κ σ terms msg p hm hk
  set n := f p + 1 with hn
  have prof : ∀ j ∈ members S, (sh j).group.profile = p := fun j hj => by rw [(h.own j hj).1]
  have me : ∀ j ∈ members S, (sh j).me.val = j := fun j hj => (h.own j hj).2.1
  have len : (listed S).length = T p := by rw [Batch.Proof.listed_length, h.signers.1]
  have hT : n ≤ (listed S).length := by rw [len]; exact h.row.sizes.2.2.1
  have kp : ∀ j ∈ members S, keepers (sh j) S = (listed S).take n := fun j hj => by simp [keepers, prof j hj, hn]
  set L : ℕ → ℕ := fun i => (listed S)[i]! with hL
  have j0 : (listed S)[0]! ∈ members S := mem_listed.1 (by rw [getElem!_pos _ 0 (by omega)]; exact List.getElem_mem _)
  have hk' : ∀ i < n, ∑ j ∈ members S, (terms j)[i]! = (σ (L i)).own := fun i hi => by
    have := hk i hi
    simp only [kp _ j0] at this
    rw [getElem!_pos _ i (by simp; omega), List.getElem_take] at this
    rw [hL]; simp only
    rw [getElem!_pos _ i (by omega)]
    exact this
  have tl : ∀ j ∈ members S, (terms j).length = n := fun j hj => by rw [releaseTerms_length (hm j hj).2.1, prof j hj]
  have yl : ∀ j ∈ members S, (response (sh j) S k.c (a j)).length = 1280 := fun j hj => by
    rw [response_length, ((hm j hj).1).y.1]
  have parts : ∀ j ∈ members S, ∃ x z z',
      (padsOf (sh j) (layer j) S vw).others.foldlM (fun x l => (x.mapM (padFour ((padsOf (sh j) (layer j) S vw).tape "serac/release-pad" 0 l)
        ((padsOf (sh j) (layer j) S vw).sign l))).run' 0) (terms j) = some x ∧
      (padsOf (sh j) (layer j) S vw).others.foldlM (fun z l => (padQ ((padsOf (sh j) (layer j) S vw).tape "serac/response" 0 l)
        ((padsOf (sh j) (layer j) S vw).sign l) z).run' 0) (response (sh j) S k.c (a j)) = some z ∧
      (j ∈ keepers (sh j) S → underLock vw j (three (front (σ j).own) ++ kBytes (σ j).own.2.2.2) 1 z = some z') ∧
      (j ∉ keepers (sh j) S → z' = z) ∧
      msg j = x.flatMap (fun y => three (front y)) ++
        (if j ∈ keepers (sh j) S then underWrap vw j (three (front (σ j).own)) (x.flatMap fun y => kBytes y.2.2.2)
          else x.flatMap fun y => kBytes y.2.2.2) ++ qBytes z' := fun j hj => by
    have := releaseMessage_parts (sh j) (layer j) S vw k (a j) (rest j) (point j) (κ j) (σ j) (hm j hj).2.1 (hm j hj).2.2
    rw [me j hj] at this
    exact this
  choose! x z z' ex ez ez' ez'' emsg using parts
  have pair := team_paired h vw
  have fx := fun j (hj : j ∈ members S) => fold_fours (tl j hj) (ex j hj)
  have sumx : ∀ i < n, ∑ j ∈ members S, (x j)[i]! = (σ (L i)).own := fun i hi => by
    have c := cancel pair (R := Four) (fun j l => drawnFour ((padsOf (sh j) (layer j) S vw).tape "serac/release-pad" 0 l) n i)
      fun j hj l hl => by rw [pair.tape j hj l hl]
    rw [← hk' i hi, ← add_zero (∑ j ∈ members S, (terms j)[i]!), ← c, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => (fx j hj).2 i hi
  have fz : ∀ j ∈ members S, (z j).length = 1280 ∧ ∀ i < 1280, (z j)[i]! = (response (sh j) S k.c (a j))[i]! +
      ((padsOf (sh j) (layer j) S vw).others.map fun l => ((padsOf (sh j) (layer j) S vw).sign l : Fq) *
        Refine.NunatakCores.Proof.Honest.drawn ((padsOf (sh j) (layer j) S vw).tape "serac/response" 0 l) 1280 i).sum := fun j hj => by
    refine fold_residues (yl j hj) ?_
    rw [← ez j hj]
    congr 1
    funext w l
    rw [padQ_run]
  have sumz : ∀ i < 1280, ∑ j ∈ members S, (z j)[i]! = ∑ j ∈ members S, (response (sh j) S k.c (a j))[i]! := fun i hi => by
    have c := cancel pair (R := Fq) (fun j l => (Refine.NunatakCores.Proof.Honest.drawn ((padsOf (sh j) (layer j) S vw).tape "serac/response" 0 l) 1280 i : Fq))
      fun j hj l hl => by rw [pair.tape j hj l hl]
    rw [← add_zero (∑ j ∈ members S, (response (sh j) S k.c (a j))[i]!), ← c, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => (fz j hj).2 i hi
  have locks : ∀ j ∈ members S, j ∈ (listed S).take n → ∃ π m,
      manyBelowQ (oracle "serac/lock" (vw ++ le 1 j ++ (three (front (σ j).own) ++ kBytes (σ j).own.2.2.2))) 1280 0 = some (π, m) ∧
      z' j = List.zipWith (fun (v : Fq) (p : ℕ) => v + (1 : ℤ) * p) (z j) π := fun j hj hk => by
    obtain ⟨π, m, e1, e2⟩ := underLock_eq (ez' j hj (by rw [kp j hj]; exact hk))
    rw [(fz j hj).1] at e1
    exact ⟨π, m, e1, e2⟩
  choose! πl ml eπ ez2 using locks
  have xl : ∀ j ∈ members S, (x j).length = n := fun j hj => (fx j hj).1
  have Alen : ∀ j ∈ members S, ((x j).flatMap fun y => three (front y)).length = 101 * n := fun j hj => by
    rw [flat_len _ 101 (fun y => three_len _), xl j hj]
  have klen : ∀ j ∈ members S, ((x j).flatMap fun y => kBytes y.2.2.2).length = 32 * n := fun j hj => by
    rw [flat_len _ 32 (fun y => kBytes_len _), xl j hj]
  have Blen : ∀ j ∈ members S, (if j ∈ keepers (sh j) S then underWrap vw j (three (front (σ j).own)) ((x j).flatMap fun y => kBytes y.2.2.2)
      else (x j).flatMap fun y => kBytes y.2.2.2).length = 32 * n := fun j hj => by
    split
    · rw [underWrap, xorBytes_length (by rw [Refine.Mldsa.read, List.length_ofFn]), klen j hj]
    · exact klen j hj
  have block : ∀ j ∈ members S, ∀ i < n, (((msg j).drop (101 * i)).take 101) = three (front (x j)[i]!) := fun j hj i hi => by
    rw [emsg j hj, List.append_assoc, flat_block (fun y => three (front y)) 101 (fun y => three_len _) (x j) i _ (by rw [xl j hj]; exact hi)]
  have m1 : (List.range n).mapM (fun i => (((listed S).map msg).mapM fun m => parseThree ((m.drop (101 * i)).take 101)).map
      fun l => three l.sum) = some ((List.range n).map fun i => three (front (σ (L i)).own)) := by
    refine mapM_map _ _ fun i hi => ?_
    have hi := List.mem_range.1 hi
    rw [List.mapM_map, mapM_map _ (fun j => front (x j)[i]!) fun j hj => by
      rw [Function.comp_apply, block j (mem_listed.1 hj) i hi, parseThree_three]]
    rw [Option.map_some, sum_listed, ← front_sum, sumx i hi]
  have z'l : ∀ j ∈ members S, (z' j).length = 1280 := fun j hj => by
    by_cases hk : j ∈ (listed S).take n
    · rw [ez2 j hj hk, List.length_zipWith, (fz j hj).1, many_len (eπ j hj hk)]; rfl
    · rw [ez'' j hj (by rw [kp j hj]; exact hk), (fz j hj).1]
  have tail : ∀ j ∈ members S, (msg j).drop (133 * n) = qBytes (z' j) := fun j hj => by
    rw [emsg j hj, List.drop_left' (by rw [List.length_append, Alen j hj, Blen j hj]; ring)]
  have m2 : ((listed S).map msg).mapM (fun m => unpackQ 1280 (m.drop (133 * n))) = some ((listed S).map fun j => (z' j).map ZMod.val) := by
    rw [List.mapM_map]
    exact mapM_map _ _ fun j hj => by rw [Function.comp_apply, tail j (mem_listed.1 hj), qBytes_unpack (z'l j (mem_listed.1 hj))]
  unfold released
  rw [m1, m2]
  dsimp only
  set want := ((List.range n).map fun i => (σ (L i)).own.2.2.2).flatMap kBytes with hwant
  have wl : want.length = 32 * n := by rw [hwant, flat_len _ 32 (fun y => kBytes_len _)]; simp
  have piece : ∀ j ∈ members S, List.take (32 * n) (List.drop (101 * n) (msg j)) = (if j ∈ keepers (sh j) S then
      underWrap vw j (three (front (σ j).own)) ((x j).flatMap fun y => kBytes y.2.2.2) else (x j).flatMap fun y => kBytes y.2.2.2) :=
    fun j hj => by rw [emsg j hj, List.append_assoc, List.drop_left' (Alen j hj), List.take_left' (Blen j hj)]
  have kf : ∀ j ∈ members S, (x j).flatMap (fun y => kBytes y.2.2.2) = ((List.range n).map fun i => (x j)[i]!.2.2.2).flatMap kBytes :=
    fun j hj => by
      conv_lhs => rw [list_eq_map (x j), xl j hj]
      rw [List.flatMap_map, List.flatMap_map]
  have hlast : List.foldl (fun b x => underWrap vw (listed S)[x.2]! x.1 b)
      (List.foldl (fun b m => xorBytes b (List.take (32 * n) (List.drop (101 * n) m))) (List.replicate (32 * n) 0) (List.map msg (listed S)))
      (List.map (fun i => three (front (σ (L i)).own)) (List.range n)).zipIdx = want := by
    rw [List.foldl_map, ← List.foldl_map (g := xorBytes) (f := fun m => List.take (32 * n) (List.drop (101 * n) (msg m)))]
    have pl : ∀ c ∈ (listed S).map fun m => List.take (32 * n) (List.drop (101 * n) (msg m)), c.length = 32 * n := fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      rw [piece j (mem_listed.1 hj), Blen j (mem_listed.1 hj)]
    obtain ⟨s1, s2⟩ := fold_xor (32 * n) _ (List.replicate (32 * n) 0) (by simp) pl
    obtain ⟨w1, w2⟩ := fold_wrap vw (32 * n) (fun i => (listed S)[i]!) _ _ s1
    refine bitsOf_inj (by rw [w1, wl]) ?_
    rw [w2, s2, bitsOf_zeros, zero_add, zipIdx_range, List.map_map, List.map_map, sum_listed, sum_upTo]
    have e1 : ∀ j ∈ members S, bitsOf (List.take (32 * n) (List.drop (101 * n) (msg j))) =
        bitsOf (((List.range n).map fun i => (x j)[i]!.2.2.2).flatMap kBytes) + if j ∈ (listed S).take n then
          bitsOf (Refine.Mldsa.read (oracle "serac/wrap" (vw ++ le 1 j ++ three (front (σ j).own))) 0 (32 * n)) else 0 := fun j hj => by
      rw [piece j hj, kp j hj]
      split
      · rw [underWrap, bitsOf_xor (by rw [Refine.Mldsa.read, List.length_ofFn]), klen j hj, kf j hj]
      · rw [kf j hj, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (show (bitsOf ∘ fun m => List.take (32 * n) (List.drop (101 * n) (msg m))) j = _ from e1 j hj),
      Finset.sum_add_distrib, sum_first S n hT, ← bits_sum n (fun j i => (x j)[i]!.2.2.2) (members S)]
    have e2 : ((List.range n).map fun i => ∑ j ∈ members S, (x j)[i]!.2.2.2) = (List.range n).map fun i => (σ (L i)).own.2.2.2 :=
      List.map_congr_left fun i hi => by rw [← sumx i (List.mem_range.1 hi), Prod.snd_sum, Prod.snd_sum, Prod.snd_sum]
    rw [e2, ← hwant, add_assoc]
    have two : ∀ y : ℕ → ZMod 2, y + y = 0 := fun y => funext fun i => CharTwo.add_self_eq_zero (y i)
    simp only [Function.comp_apply]
    rw [two, add_zero]
  rw [hlast, zipIdx_range, List.foldlM_map]
  have slice : ∀ i < n, (want.drop (32 * i)).take 32 = kBytes (σ (L i)).own.2.2.2 := fun i hi => by
    have := flat_block kBytes 32 (fun y => kBytes_len _) ((List.range n).map fun i => (σ (L i)).own.2.2.2) i [] (by simpa using hi)
    rw [List.append_nil] at this
    rw [hwant, this, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range]
  have Lmem : ∀ i < n, L i ∈ members S ∧ L i ∈ (listed S).take n := fun i hi => by
    have e : L i = ((listed S).take n)[i]'(by simp; omega) := by rw [hL]; simp only; rw [getElem!_pos _ i (by omega), List.getElem_take]
    exact ⟨mem_listed.1 (List.mem_of_mem_take (e ▸ List.getElem_mem _)), e ▸ List.getElem_mem _⟩
  have z0l : ((List.range 1280).map fun i => ((((listed S).map fun j => (z' j).map ZMod.val).map fun z => ((z[i]! : ℕ) : Fq)).sum)).length = 1280 := by simp
  have fl := fold_locks vw (fun i => (listed S)[i]!) (fun i => three (front (σ (L i)).own) ++ (want.drop (32 * i)).take 32)
    (fun i => πl (L i)) (fun i => ml (L i)) (List.range n) _
    (fun i hi => by
      have hi := List.mem_range.1 hi
      rw [slice i hi]
      exact eπ (L i) (Lmem i hi).1 (Lmem i hi).2)
    (fun i hi => many_len (eπ (L (i)) (Lmem i (List.mem_range.1 hi)).1 (Lmem i (List.mem_range.1 hi)).2)) z0l
  dsimp only at fl ⊢
  rw [fl]
  refine congrArg (some ∘ Except.ok) (List.map_congr_left fun kk hk => ?_)
  have hk := List.mem_range.1 hk
  rw [getElem!_pos _ kk (by simpa using hk), List.getElem_map, List.getElem_range, List.map_map, sum_listed, sum_upTo]
  have ez3 : ∀ j ∈ members S, ((((List.map ZMod.val (z' j))[kk]! : ℕ) : Fq)) =
      (z j)[kk]! + if j ∈ (listed S).take n then (((πl j)[kk]! : ℕ) : Fq) else 0 := fun j hj => by
    rw [getElem!_pos _ kk (by rw [List.length_map, z'l j hj]; exact hk), List.getElem_map, ZMod.natCast_zmod_val]
    split
    · rename_i hkp
      have lπ := many_len (eπ j hj hkp)
      simp only [ez2 j hj hkp, List.getElem_zipWith, Int.cast_one, one_mul]
      rw [getElem!_pos (z j) kk (by rw [(fz j hj).1]; exact hk), getElem!_pos (πl j) kk (by rw [lπ]; exact hk)]
    · rename_i hkp
      rw [add_zero, getElem!_pos (z j) kk (by rw [(fz j hj).1]; exact hk)]
      simp only [ez'' j hj (by rw [kp j hj]; exact hkp)]
  rw [Finset.sum_congr rfl fun j hj => (show ((fun z : List ℕ => ((z[kk]! : ℕ) : Fq)) ∘ fun j => List.map ZMod.val (z' j)) j = _ from ez3 j hj),
    Finset.sum_add_distrib, sum_first S n hT, add_sub_cancel_right, sumz kk hk]
  rfl

end Refine.Serac.Proof.Honest.Rel
