import Refine.SeedEngineFirm.Proof.Honest.Account.Own
/-! # An honest prover is cleared -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Proof Refine.SeedEngineFirm.Proof.Account
variable {β : Type → Type} {s : Shape} {y : Book}

theorem digest_length (l : String) (b : Bytes) : (digest l b).length = 64 := by simp [digest]
theorem scan_succ (f : Bytes → Bytes → Bytes) : ∀ (l : List Bytes) (a : Bytes) {n}, n < l.length → (l.scanl f a)[n + 1]! = f (l.scanl f a)[n]! l[n]!
  | x :: l, a, 0, _ => by cases l <;> simp
  | x :: l, a, n + 1, h => by simpa using scan_succ f l (f a x) (Nat.lt_of_succ_lt_succ h)
theorem scan_length : ∀ (l : List Bytes) {a : Bytes}, a.length = 64 → ∀ x ∈ l.scanl nextDigest a, x.length = 64
  | [], _, h => by simpa using h
  | x :: l, _, h => by simpa using ⟨h, scan_length l (digest_length ..)⟩
theorem tail_parts (s : Shape) {j : ℕ} (hj : j < 32) {rows : Bytes} (hr : rows.length = 64) {D : List Bytes} (hD : ∀ x ∈ D, x.length = 64) (rest : Bytes) :
    let tail := s.head j ++ rows ++ D.flatten ++ rest
    (tail.getD 0 0).val = j ∧ (tail.drop 1).take 2 = (s.head 0).drop 1 ∧ (tail.drop 3).take 64 = rows ∧ (∀ n < D.length, digestAt tail n = D[n]!) ∧
      tail.drop (67 + 64 * D.length) = rest ∧ tail.length = 67 + 64 * D.length + rest.length := by
  have e : (s.head j ++ rows).length = 67 := by simp [Shape.head, hr]
  have d := Batch.Proof.Codes.flatten_length hD
  refine ⟨by simp [Shape.head, le]; omega, by simp [Shape.head, le], by simp [Shape.head, le, ← hr], fun n hn => ?_,
    List.drop_left' (by rw [List.length_append, e, d]), by simp only [List.length_append, e, d]⟩
  have : 64 * (n + 1) ≤ 64 * D.length := by omega
  rw [digestAt, List.append_assoc, ← List.drop_drop, List.drop_left' e, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega), Batch.Proof.Codes.chunk_flatten hD hn, getElem!_pos D n hn]
theorem vecs_has (f : ∀ {R : Type} [CommRing R], Checks R → ℕ → β R → List R) (x : Six β) {n : ℕ → ℕ} (h : Both (fun C i p _ => (f C i p).length = n i) x x)
    {i} (hi : i < 6) : (vecsOf f x)[i]!.Has accountRings[i]! (n i) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.imp (Q := fun C i p _ => (C.wrap (f C i p)).Has accountRings[i]! (n i)) fun C i p _ _ k e => e ▸ k.has _
  interval_cases i
  exacts [a1, a2, a3, a4, a5, a6]
theorem vec_has (a : Six fun R => R) {i} (hi : i < 6) : (vecAt a i).Has accountRings[i]! 1 :=
  vecs_has (fun _ _ a => [a]) a (n := fun _ => 1) (Both.all _ _ fun _ _ _ _ _ _ => rfl) hi
theorem vec_congr {κ x₀ kept} {x x' : ℕ → Vec} {shadow i} (hi : i < 6) (e : x i = x' i) :
    vecAt (gaps κ s y x₀ kept x shadow) i = vecAt (gaps κ s y x₀ kept x' shadow) i := by
  interval_cases i <;> simp only [vecAt, gaps, two, asList, List.getElem!_cons_zero, List.getElem!_cons_succ, e]
theorem cancel {a b : Six fun R => R} (h : Both (fun _ _ a b => a + b = 0) a b) {i} (hi : i < 6) :
    ((vecAt a i).add (vecAt b i)).add (.zero (widened accountRings[i]!) 1) = .zero accountRings[i]! 1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.imp (Q := fun C i a b => ((C.wrap [a]).add (C.wrap [b])).add (.zero (widened accountRings[i]!) 1) =
      .zero accountRings[i]! 1) fun C i a b _ k e => by
    rw [k.sum a (k.has [b]) (zero_has ..), k.back, k.zero.2.2, List.getD_cons_zero, List.getD_cons_zero, e, add_zero, ← k.zero.2.1, (k.read (zero_has ..)).1]
  interval_cases i
  exacts [a1, a2, a3, a4, a5, a6]
theorem Shaped.ends_back (h : Shaped s y) {x u : ℕ → Vec} (hx : ∀ i < 6, (x i).Has accountRings[i]! (if s.blocks[i]! = [] then 0 else 1))
    (hu : ∀ i < 6, (u i).Has accountRings[i]! 1) (rest : Bytes) :
    let ends := s.rings.flatMap fun i => encode 2 accountRings[i]! (x i) ++ encode 2 accountRings[i]! (u i)
    67 + 64 * (s.levels + 3) + ends.length = s.tail ∧ vectorsIn (listing s) (ends ++ rest) = some (s.rings.flatMap fun i => [x i, u i]) := by
  have key (l : List ℕ) (hl : ∀ i ∈ l, i < 6) : let L := l.flatMap fun i => [(accountRings[i]!, if s.blocks[i]! = [] then 0 else 1), (accountRings[i]!, 1)]
      HasAll L (l.flatMap fun i => [x i, u i]) ∧ (l.flatMap fun i => encode 2 accountRings[i]! (x i) ++ encode 2 accountRings[i]! (u i)) =
        codes L (l.flatMap fun i => [x i, u i]) ∧
      (L.map fun a => ringBytes a.1 a.2).sum = (l.map fun i => ringBytes accountRings[i]! 1 * if s.blocks[i]! = [] then 1 else 2).sum := by
    induction l with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons a l ih =>
      obtain ⟨ha, hl⟩ := List.forall_mem_cons.1 hl
      obtain ⟨h1, h2, h3⟩ := ih hl
      refine ⟨.cons ⟨(account_in ha).1, hx a ha⟩ (.cons ⟨(account_in ha).1, hu a ha⟩ h1), by rw [List.flatMap_cons, h2, List.append_assoc]; rfl, ?_⟩
      simp only [List.flatMap_cons, List.map_append, List.sum_append, h3, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
      split_ifs
      · rw [(account_ok ha).2.2]; omega
      · omega
  obtain ⟨h1, h2, h3⟩ := key s.rings fun i hi => h.lt hi
  simp only [h2, listing, h1.back rest, h3, Shape.tail, and_true]
  omega

theorem proverFits : ProverFits := fun aes t setup seed A k b kid case p shadow j message sm sig h O hj H names o' c' shape e units signs len => by
  obtain ⟨o, cl, -⟩ := H.books j hj
  have same := same_of o o' cl c' shape
  obtain ⟨s, a1, a2, a3, a4, zero, w, a5, c, g, z, a6, a7, a8, a9, tail, a10, rfl⟩ := proved_ok e
  have hs := shaped a1
  have pj := (names j hj).2.1
  rw [pj] at a2
  simp only [pj] at a5 a6 a7 a9
  generalize hst : statementOf kid case shadow = st at *
  generalize hμ : maskOf aes (k j) j st s.asks = μ at *
  have back (rest) := parts_back (hμ ▸ sent_parts same o hs aes (k j) j st c) (by simp) rest
  generalize hp : (inputBytes _ μ :: _ : List Bytes) = parts at a9 back
  generalize hv : (_ :: List.map _ _ : List (List Vec)) = all at back
  subst a9
  have cut := (back []).1
  rw [List.append_nil] at cut
  have l1 : parts.length = s.levels + 2 := by simp [← hp]
  let D := parts.scanl nextDigest st
  have d0 : D = st :: D.tail := by cases parts <;> simp [D]
  have d1 (n) (hn : n ≤ s.levels) : D[n + 1]! = g n := by
    induction n with
    | zero => rw [scan_succ _ _ _ (by omega), a6, ← hp]; simp
    | succ n ih => rw [scan_succ _ _ _ (by omega), ih (by omega), (a7 n).2, ← sent_level (by omega), ← hp]; simp [show n < s.levels + 1 by omega]
  have d2 (n) : D.tail[n]! = D[n + 1]! := by conv_rhs => rw [d0, List.getElem!_cons_succ]
  let v (l i : ℕ) := (all[l]!)[1 + i]!
  have v0 : v 0 = fun i => (vecsOf (fun C i e => less C e (μ (1 + i))) ((p j).book.add shadow.book).inner)[i]! :=
    funext fun i => by simp only [v, ← hv, Nat.add_comm 1, List.getElem!_cons_succ, List.getElem!_cons_zero]
  have v1 (l) (hl : l ≤ s.levels) : v (1 + l) = fun i => (vecsOf (sentAt s μ l) (c l))[i]! :=
    funext fun i => by simp [v, ← hv, Nat.add_comm 1, show l < s.levels + 1 by omega]
  have u0 : ((all[0]!)[0]!).ss = List.zipWith (· - ·) ((p j).book.add shadow.book).shortInner (μ 0).ss := by rw [← hv]; rfl
  have sh := same_enter o' (s := ((all[0]!)[0]!).ss) (by
    rw [u0, List.length_zipWith, ← hμ, short_sum same o hs aes (k j) j st, min_self, short_length, (hs.same same).inputs.1]) (sixOf (v 0))
  have sum := same_sum same
  have su := same_enter (sum.ok o) (shortInner_length (sum.ok o)) ((p j).book.add shadow.book).inner
  have fit := weights_fit a5
  rw [same_dims su, same_dims sum] at a5
  have ok {x₀ kept x sh' h₀ h e f out} := core_ok (x₀ := x₀) (kept := kept) (x := x) (shadow := sh') (h₀ := h₀) (h := h) (e := e) (f := f) (out := out)
    ((hs.same same).same sh) (sh.ok o') (sh.closed c')
  have t1 := tailOf_ok.1 a10
  simp only [cut, hst, (back []).2.2, Option.some.injEq, exists_eq_left'] at t1
  obtain ⟨ends, b1, b2⟩ := t1
  obtain ⟨κ', ⟨-, -, b3⟩, -⟩ := ok.1 b1
  let κ : Luck := ⟨w, z, κ'.θ⟩
  have of : κ.Of s (dims (p j).book) D.tail[0]! (fun l => D.tail[1 + l]!) D.tail[s.levels + 1]! :=
    ⟨by rw [d2, d1 0 (by omega), a6]; exact a5, fun l hl => by simp only [d2, Nat.add_comm 1, d1 _ hl]; exact a8 l hl, b3⟩
  have b4 := Except.ok.inj (Option.some.inj (b1.symm.trans (ok.2 ⟨κ, by rwa [same_dims sh, same_dims same], rfl⟩)))
  let G := gaps κ s (shadow.book.enter ((all[0]!)[0]!).ss (sixOf (v 0))) (fun i => .zero accountRings[i]! 1) (fun l => v (1 + l)) (v (s.levels + 1)) true
  obtain ⟨e1, e2⟩ := hs.ends_back (x := v (s.levels + 1)) (u := vecAt G) (fun i hi => by
    rw [Nat.add_comm, v1 _ le_rfl]
    exact vecs_has _ _ (n := fun i => if s.blocks[i]! = [] then 0 else 1) (Both.all _ _ fun C i p _ _ _ => by
      simp only [sentAt, lt_irrefl, if_false, lastOf, apply_ite List.length]; rfl) hi) (fun i hi => vec_has G hi) sig
  generalize hl : (s.rings.flatMap fun i => [v (s.levels + 1) i, vecAt G i]) = listed at e2
  rw [← b4] at e1 e2
  have lt : j < 32 := (mem_members.1 hj).1
  have b5 : tail ++ sig = s.head j ++ rowsName shadow ++ D.flatten ++ (ends ++ sig) := by
    rw [b2, a2]
    conv_rhs => rw [d0]
    simp only [List.flatten_cons, List.append_assoc, D]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := tail_parts s lt (rows := rowsName shadow) (digest_length ..) (scan_length parts (a := st) (by rw [← hst]; exact digest_length ..)) (ends ++ sig)
  have l2 : D.length = s.levels + 3 := by simp [D, l1]
  simp only [← b5, show parts.scanl nextDigest st = D from rfl, l2] at f1 f2 f3 f4 f5 f6
  have l3 : tail.length = s.tail := by simp only [List.length_append] at f6; omega
  have g0 : digestAt (tail ++ sig) 0 = st := by rw [f4 0 (by omega), d0]; rfl
  refine ⟨tail ++ sig, ?_, ?_⟩
  · have : (tailOf kid case shadow s (parts.flatten ++ sig)).run = some (.ok tail) := by
      refine tailOf_ok.2 ?_
      simp only [(back sig).1, hst, (back []).2.2, Option.some.injEq, exists_eq_left']
      exact ⟨ends, b1, b2⟩
    simp only [summarized, (same_shape same).trans a1, a3, a4, and_self, decide_true, Option.filter_some, if_true, Option.elim, ← (back []).2.1,
      List.length_append, len, this, Option.map_some, List.drop_left, a2, signs, hs.mark f2]
  let veil (l : ℕ) := veilOf aes (k l) j (summaryOf kid case tail) (s.rings.map (accountRings[·]!))
  let r (l i : ℕ) := reply κ s aes (k l) j st (p l).book listed (veil l) i
  rw [hs.mark f2]
  refine ⟨fun l => s.rings.flatMap fun i => encode 2 accountRings[i]! (r l i), fun l => s.rings.map (r l), fun l hl ne => ⟨?_,
    hs.each fun i hi => sum_has _ (hs.lt hi) (hs.listed e2 hi) (hs.veil _ _ _ _ hi)⟩,
    hs.at (Q := fun ring y => Lie t ring 1 A fun l => if l = j then .zero ring 1 else y l) fun i hi => ?_⟩
  · obtain ⟨n1, n2, n3⟩ := names l hl
    refine (answer_ok (H.books l hl).1 (H.books l hl).2.1).2 ⟨s, (same_shape (hands_same H hj hl)).trans a1, n1, by rw [List.length_append, l3, len], f2,
      summaryOf kid case tail, ?_, by rw [n2, (O.2 l hl).2.2.1]; exact ne.symm, by rw [f3, rowsName, rowsName, n3], listed, f5 ▸ e2, κ, ?_, by rw [n2, g0]⟩
    · have : 131 ≤ s.tail := by unfold Shape.tail; omega
      simp only [signedBy, f1, List.length_append, len, Nat.add_sub_cancel, List.take_left, List.drop_left, signs, if_true, n2]
      rw [if_neg (by omega)]; rfl
    · rw [same_dims (hands_same H hj hl), f4 _ (by omega), f4 _ (by omega), ← d2, ← d2]
      exact ⟨of.1, fun l hl => by
        dsimp only; rw [f4 _ (by omega), show 2 + l = 1 + l + 1 by omega, ← d2]; exact of.2.1 l hl, of.2.2⟩
  refine Fit.lie_congr (replies_fit h O H hj hs κ aes j st (summaryOf kid case tail) e2
    (veil := fun l n => if l = j then .zero (widened (s.rings.map (accountRings[·]!))[n]!) 1 else veil l n) (fun l _ i hi => ?_) hi) fun l _ => ?_
  · by_cases c : l = j
    · exact .inr ⟨c, by simp [c, List.idxOf_lt_length_of_mem hi]⟩
    · exact .inl (if_neg c)
  by_cases lj : l = j
  swap
  · simp only [lj, reply, if_false, r]
  have pair := pair_at (S := Eq) (f := v (s.levels + 1)) (g := vecAt G) (v := listed) (by rw [hl]; exact List.forall₂_refl _) i hi
  have own := own_zero same o cl hs aes (k j) j st κ c v
  simp only [terms, hμ] at own
  have unit : ∀ u ∈ w.stars, IsUnit (1 + u.getD 0 0 ^ 256) := fun u hu => by
    have q := weigh_eq shadow.book (coinsAfter (nextDigest st (inputBytes ((p j).book.add shadow.book) μ))) ⟨[], [], [], [], [], []⟩
    rw [same_dims same, a5, Option.map_some, Option.map_eq_some_iff] at q
    obtain ⟨x, q1, q2⟩ := q
    refine units s ((same_shape same).trans a1) x ?_ _ ((Prod.mk.inj q2).2 ▸ List.mem_map_of_mem hu)
    rwa [hst, show parts.flatten.take (partBytes s.inputs) = _ from (List.cons.inj (cut.trans hp.symm)).1]
  simp only [lj, if_true, reply, terms, hμ, ← pair.2, show (s.rings.map (accountRings[·]!))[s.rings.idxOf i]! = accountRings[i]! by
    simp [List.idxOf_lt_length_of_mem hi]]
  rw [vec_congr (hs.lt hi) pair.1.symm]
  exact cancel (by simpa only [G, u0] using own fit zero unit (fun l => (a7 l).1) v0 v1) (hs.lt hi)

end Refine.SeedEngineFirm.Honest.Account
