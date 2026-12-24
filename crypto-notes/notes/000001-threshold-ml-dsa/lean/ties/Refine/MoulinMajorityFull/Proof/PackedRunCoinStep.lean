import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedRunCoinBlind
import Refine.MoulinMajorityFull.Proof.PackedRunFlew
import MoulinMajority.Proof.Packed.FlowSteps
import MoulinMajority.Proof.Packed.ShapeCoins
import MoulinMajority.Proof.Packed.ShapeCount
import MoulinMajority.Proof.Packed.ShapeOnce
open Refine.MoulinMajorityFull.Packed Moulin MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Classical Moulin.Proof moulin_majority_full MoulinMajority MoulinMajority.Program Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {G : Setup} {t : MoulinMajority.Task G} {V V' : Dealt} {n : ℕ} {m m' : Prog} {ys : Ys}
variable {Q Q' : Program Fp (ℕ → Option (ℕ → Fp))}

theorem agrees_refl (t : MoulinMajority.Task G) (n : ℕ) (V : Dealt) : Agrees t n V V := fun _ _ _ => rfl
theorem agrees_next {V'' : Dealt} (h : Agrees t n V V') (h' : Agrees t (n + 1) V' V'') : Agrees t n V V'' := fun b j hj =>
  (h' b j (by rw [place_succ]; omega)).trans (h b j hj)
theorem Follows.agrees (h : Follows t V n Q) (hV : Agrees t n V V') : Follows t V' n Q :=
  fun V'' h' => h V'' fun b j hj => (h' b j hj).trans (hV b j hj)
theorem count_false (t : MoulinMajority.Task G) : (Packed.count t false).1 = rest t false + Packed.start t 11 + 24 := rfl
theorem ptsW_mask (V : Dealt) {j : ℕ} (hj : j < Packed.start t 11) : ptsW t V false j = readAt V (plainValue t j) := by
  have := count_false t
  simp only [ptsW, lastFirst, Bool.false_eq_true, if_false, if_pos (show j < (Packed.count t false).1 - rest t false by omega)]
  rfl
theorem Follows.first (ht : Ok t) (h4 : 4 ≤ n) (h11 : n ≤ 11) (h : Follows t V n Q) : ∃ k k', prog t (n - 4) = .step (claimsAt t n) k ∧
    Q = .step ((claimsAt t n).map (Relation.map' (readAt V))) k' ∧ ∀ V', Agrees t n V V' → ∀ r : List (Fp × Affine),
      (k r).Maps' (readAt V') (fun a c => c = coinMap' (readAt V') a) (k' (r.map fun z => (z.1, readAt V' z.2))) := by
  obtain ⟨k, hk, -⟩ := claims_prof ht.facts coins_prof (n := n) (Finset.mem_Icc.2 ⟨h4, h11⟩)
  have one (V' : Dealt) (hV : Agrees t n V V') : ∃ k', Q = .step ((claimsAt t n).map (Relation.map' (readAt V'))) k' ∧
      ∀ r : List (Fp × Affine), (k r).Maps' (readAt V') (fun a c => c = coinMap' (readAt V') a) (k' (r.map fun z => (z.1, readAt V' z.2))) := by
    have := h V' hV
    rw [hk] at this
    rcases Maps'.cases _ this with ⟨a, b, e, -⟩ | ⟨e, -⟩ | ⟨c, k₁, k', e, e', h⟩
    · cases e
    · cases e
    · cases e; exact ⟨k', e', h⟩
  obtain ⟨k', e, -⟩ := one V (agrees_refl t n V)
  refine ⟨k, k', hk, e, fun V' hV => ?_⟩
  obtain ⟨k'', e', h⟩ := one V' hV
  rw [e] at e'
  injection e' with _ e'
  exact e' ▸ h
theorem Follows.step (ht : Ok t) (h5 : 5 ≤ n) (h10 : n ≤ 10) (h : Follows t V n Q) (hb : Blind Q)
    (hs : Steps (ptsW t V) ys m m' [Q] [Q']) (tk : m.taken false = Packed.start t n) :
    m'.board ys = m.board ys ++ (tailing t n).map (evalP V) ∧ (∀ c ∈ claimsAt t n, c.pairs ≠ []) ∧
    ∀ V', Agrees t n V V' → (∀ j < zeroed t n, ys (m.count + j) =
      V' false (place t false n + if n = 5 then polysPerVector t + j else j)) → Follows t V' (n + 1) Q' := by
  obtain ⟨k, k', hk, rfl, hm⟩ := h.first ht (by omega) (by omega)
  obtain ⟨-, hB, e⟩ := steps_one.1 hs
  have len : (claimsAt t n).length = zeroed t n := by
    rw [claims_len ht.facts coins_prof (Finset.mem_Icc.2 ⟨by omega, by omega⟩), if_neg (by omega), add_zero]
  have top : Packed.start t n + zeroed t n ≤ Packed.start t 11 := by
    rw [← start_succ t (by omega)]; exact start_mono (by omega)
  have mk := masks_same (pts := ptsW t V) (o := some false) (c := (claimsAt t n).map (Relation.map' (readAt V))) (fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (kinds_of ht.facts coins_prof).1 n (Finset.mem_Icc.2 ⟨by omega, h10⟩) y hy) m.taken
  simp only [Program.first] at hB e
  refine ⟨?_, fun c hc => ?_, fun V' hV hy V'' hV' => ?_⟩
  · rw [hB.1, mk]
    refine congrArg _ (List.ext_getElem (by simp [tailing]) fun j h1 h2 => ?_)
    have hj : j < zeroed t n := by simpa [tailing, len] using h2
    simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, tailing, List.getElem_zipIdx, Option.elim, tk, zero_add,
      ptsW_mask V (show Packed.start t n + j < Packed.start t 11 by omega)]
    rfl
  · have := hb.2 (Relation.map' (readAt V) c) (List.mem_map_of_mem hc)
    exact fun e => this (by rw [Relation.map', e]; rfl)
  · have a := hm V'' (agrees_next hV hV') ((List.range (claimsAt t n).length).map fun j => (0, out t (n - 4 + 4) j))
    rw [show n + 1 - 4 = n - 4 + 1 by omega, Frame.prog_succ hk, e]
    convert a using 1
    refine hb.1 _ _ (List.ext_getElem (by simp [reply, masks_length]) fun j h1 h2 => ?_)
    have hj : j < zeroed t n := by simpa [len] using h2
    have pl : (Packed.count t false).1 ≤ place t false n := (place_3 t false).symm.trans_le (place_mono t false (by omega))
    have gv : (if n = 5 then polysPerVector t + j else j) < gives t false n := by
      interval_cases n <;> simp [gives, zeroed] at hj ⊢ <;> omega
    have c1 := count_false t
    simp only [reply, mk, List.getElem_map, List.getElem_zipIdx, List.getElem_range, Option.elim, tk, zero_add,
      ptsW_mask V (show Packed.start t n + j < Packed.start t 11 by omega), hy j hj, show n - 4 + 4 = n by omega]
    show V false _ + V' false _ = V'' false _ + V'' false _
    rw [agrees_next hV hV' false _ (by omega), hV' false _ (by rw [place_succ]; omega)]

variable {Self S : Type} (C : Setting G Self S) {r : Broadcast G}
theorem nextW_eq (h3 : n ≠ 3) (m : Prog) : nextW C V' r n m =
    (m.land ((List.range (openedIn C.t n)).map (landedAt C.t V' r n))).settle := by
  rw [nextW, landW, if_neg h3]
theorem path_next (h5 : 5 ≤ n) (h10 : n ≤ 10) (ht : Ok C.t) (hp : ∀ c ∈ claimsAt C.t n, c.pairs ≠ [])
    (hv : m'.values.length = placesTo C.t n) (ys : Ys) {j : ℕ} (hj : j < zeroed C.t n) :
    (nextW C V' r n m').path ys (placesTo C.t n + Packed.ahead C.t n + j) =
      V' false (place C.t false n + if n = 5 then polysPerVector C.t + j else j) := by
  have len : (claimsAt C.t n).length = zeroed C.t n := by
    rw [claims_len ht.facts coins_prof (Finset.mem_Icc.2 ⟨by omega, by omega⟩), if_neg (by omega), add_zero]
  have sh : openedIn C.t n = Packed.ahead C.t n + zeroed C.t n := by rw [openedIn, if_neg (by omega), add_zero]
  have kind : kindAt C.t r n (Packed.ahead C.t n + j) = .Masked := by
    have e : (showsAt C.t r n)[Packed.ahead C.t n + j]?.map (·.pairs.isEmpty) = some false := by
      rw [showsAt, if_neg (by omega), if_pos (by omega), less, List.getElem?_append_right (by rw [leading_len]; omega),
        leading_len, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem (by omega)]
      simpa using hp _ (List.getElem_mem _)
    rw [kindAt, if_neg (by omega), if_neg (by rintro ⟨rfl, h⟩; simp [Packed.ahead] at h), if_neg (by rintro ⟨rfl, h⟩; simp [Packed.ahead] at h),
      if_neg (by omega), e]
    rfl
  rw [nextW_eq C (by omega)]
  simp only [Prog.path, Prog.settle, Prog.land, List.length_append, hv, List.length_map, List.length_range]
  rw [if_pos (by omega), List.getD_append_right _ _ _ _ (by omega), hv, add_assoc, Nat.add_sub_cancel_left,
    List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, landedAt, kind]
  show V' false _ = V' false _
  refine congrArg _ ?_
  unfold Packed.ahead
  split_ifs <;> omega
theorem seg_next (s : List Fp) : ∀ {l k}, SegAt m ((m.land s).path ys) l k → SegAt (m.land s).settle ys l k ∧ SegFree (m.land s).settle l
  | [], _, h => ⟨h, trivial⟩
  | _ :: _, _, ⟨x, k, e, a, b, h⟩ => ⟨⟨x, k, e, a, b, (seg_next s h).1⟩, ⟨a.1, rfl⟩, fun c => ⟨(b c).1, rfl⟩, (seg_next s h).2⟩
theorem segs_next (s : List Fp) {L K} (h : m.SegsAt ((m.land s).path ys) L K) :
    (m.land s).settle.SegsAt ys L K ∧ (m.land s).settle.SegsFree L := by
  refine ⟨h.imp fun _ _ h => (seg_next s h).1, ?_⟩
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons a _ ih => exact List.forall_mem_cons.2 ⟨(seg_next s a).2, ih⟩
theorem has_land (s : List Fp) {v k} {f : Ys → ℕ → Fp} (h : m.Has v k f) :
    (m.land s).settle.Has v k fun ys => f ((m.land s).path ys) :=
  ⟨h.len, h.listed, fun i hi => ⟨(h.val i hi).1, fun _ => (h.val i hi).2 _⟩⟩
theorem coinAt_land (s : List Fp) {x : circuit.Coin} {b} {p : Ys → ℕ → Fp} {L : Ys → List (List (Fp × Fp))} {z : ℕ → Ys → ℕ → Fp} (bits : ∃ B, CoinBits m x B b) (pairs : ∃ Q, CoinPairs m x Q p)
    (segs : if n = 6 then segsOf x.comparisons = [] else (segsOf x.comparisons).map (·.length) = lensAt (n - 7) ∧
      ∀ ys, m.SegsAt ys (segsOf x.comparisons) (L ys)) (sets : n ≠ 6 → CoinSets m x (if n = 7 then made1 else made2) z) :
    CoinAt n (m.land s).settle x b (fun ys => p ((m.land s).path ys)) (fun ys => L ((m.land s).path ys))
      fun k ys => z k ((m.land s).path ys) := by
  obtain ⟨B, hB⟩ := bits
  obtain ⟨Q, hQ⟩ := pairs
  have free (v : Wv) : ¬ (m.land s).settle.Waits v := fun ⟨_, _, e⟩ => by cases e
  refine ⟨⟨B, hB.numbers, hB.noise, hB.candidates, has_land s hB.has, free _⟩, ⟨Q, ⟨hQ.parts, has_land s hQ.has⟩, free _⟩, ?_,
    fun h => ⟨fun k hk => ⟨fun ys => (sets h k hk).1 _, fun y hy => ⟨((sets h k hk).2 y hy).1, fun ys => ((sets h k hk).2 y hy).2 _⟩⟩,
      fun _ _ _ _ => rfl⟩⟩
  split
  · next h => rwa [if_pos h] at segs
  · next h =>
    rw [if_neg h] at segs
    exact ⟨segs.1, fun ys => (segs_next s (segs.2 _)).1, (segs_next (ys := 0) s (segs.2 _)).2⟩
end Refine.MoulinMajorityFull.PackedRun
