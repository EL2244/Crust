import Refine.SeedEngineFirm.Proof.SearchOwner.TiePads
/-! # The last test on ties names no true owner -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit (mem_listed' sum_listed members_lt)
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own R}
  {log : ℕ → ℕ → Bytes} {setup : Bytes} {W : Walk R} {board : Board}
variable {m j : ℕ} {V : Mem}

def othersOf (C : Dead R T) (v : View R) (h : ℕ) : List ℕ :=
  if C.whole = .F then ((listed (preparers v.P)).erase h).filter fun l => shared v.P (2 ^ h + 2 ^ l) ≠ [] else []
def ownPart (C : Dead R T) (v : View R) (o : Own R) (a : ℕ × ℕ × ℕ) : R := (sumOf C v a.1 a.2.1 a.2.2).elim 0 (whole C v o)
def mineOf (C : Dead R T) (v : View R) (o : Own R) : List R := (tieSums C v).map (ownPart C v o) ++
  (othersOf C v o.me).map fun l => weighedPads C v o l (0, (shared v.P (2 ^ o.me + 2 ^ l)).length)
theorem said_at {o : Own R} (h : Honestly C I v len o log) {b} (an : onTies C v o = some b) :
    C.takeAll (.replicate ((tieSums C v).length + (othersOf C v o.me).length) True) b = some (mineOf C v o) := by
  simp only [onTies, Option.map_eq_some_iff] at an
  obtain ⟨sums, es, rfl⟩ := an
  have each := mapM_each es
  rw [mapM_all (g := ownPart C v o) fun a m => by
    have := each a m
    cases e : sumOf C v a.1 a.2.1 a.2.2 with
    | none => simp [e] at this
    | some S =>
      obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 this
      rw [e, Option.bind_some] at ez
      simp only [ownPart, e, whole, Option.bind_some, Option.elim_some, ez, Option.getD_some]] at es
  obtain rfl := Option.some.inj es
  have := takeAll_whole h (mineOf C v o)
  simp only [mineOf, List.length_append, List.length_map] at this ⊢
  convert this using 4
  simp only [othersOf]
  split
  · rw [← List.filterMap_eq_map, List.filterMap_filter]
    exact List.filterMap_congr fun l _ => by simp [List.length_eq_zero_iff]
  · rfl
theorem tie_ring {P} (K : Known P C) {i} (e : gapRing (modOf P i) = C.whole) : ∃ m, TieRing C m ∧ Nonempty (Res m →+* R) := by
  unfold gapRing at e
  cases K <;> split at e <;> first | cases e | skip
  exacts [⟨0, tieF, ⟨toF⟩⟩, ⟨1, tieP, ⟨AdjoinRoot.of _⟩⟩]
theorem drawn_weights {P : Plan} {z rid y} (e : Trace.drawn P z rid = some y) : ∀ i < P.ties.val.length, y.1.weights[i]!.length = sumCount (modOf P i) := by
  simp only [Trace.drawn, linkWeigh, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨_, ⟨a, -, b, -, rfl⟩, e⟩ := e
  split at e <;> cases e
  intro i hi
  simp [weightsIn, hi]

variable (h : Jointly C I v len A x o log) (hs : Honest.Slotted v.P) (K : TieRing C m) (φ : Res m →+* R) (lk : v.link.isSome)
include h hs K φ lk
/-- The parts of the gap of a true owner add up to its numbers at sum places. -/
theorem gaps_true (hj : j ∈ members A) (tt : Tied C v A x o log V j) :
    (((gaps v.P C.whole).filter (·.1 = j)).map fun b => gapOn C v (fun w i => worth C v A x w i b.2) b.1 b.2).sum =
      if C.whole = .F then (((summed v.P).zipIdx.filter fun a => Sends (step v.P a.1.place.val) j).map fun a =>
        ∑ n ∈ range (step v.P a.1.place.val).count.val, laneWeight C v (a.2, n) * ownSum v.P V j a.1.tie.val n).sum else 0 := by
  obtain ⟨-, b0, st, -, -, G⟩ := h.facts.plan
  have B := batch_of G b0
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 lk
  have fl := h.facts.link
  cases hL : v.P.link with
  | none => simp [hL, hy] at fl
  | some L =>
  simp only [hL] at fl
  have LO := link_ok G hL
  have w := drawn_weights (fl.2.2.1.trans hy)
  have dl {d} (hd : d ∈ dealers v.P) (e : d.owner.val = j) := (tt.deals d hd e).truly L hL y hy
  have rep {d} (hd : d ∈ dealers v.P) (e : d.owner.val = j) (p) : replyAt v.P v.x p = replyAt v.P V p := by
    simp only [replyAt, (tt.deals d hd e).same.2]
  rw [gaps_on K G B LO (fun s w i => worth C v A x w i s) (members_lt st.2.2.2.1 (h.most.1 hj)) fun d hd e u hu => by
      rw [rep hd e, ((dl hd e).sums u hu).2.2, noteOf, Joined.residues_of fun z hz => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hz; exact Joined.noteE_lt u a]; simp,
    List.map_congr_left (g := fun d => ∑ t ∈ range (sumCount m), (sumZ v.P y.1 V d m t : R) * C.basis ^ t) fun d hd => ?_,
    sums_total K φ LO B.search.plain.1 hy w]
  swap
  · obtain ⟨hd, e⟩ := List.mem_filter.1 hd
    replace e := of_decide_eq_true e
    have D := tt.deals d hd e
    rw [← list_sum_mul]
    refine sum_congr rfl fun t ht => congrArg (· * _) ?_
    have := congrArg φ (Joined.noted_sum (y := y.1) (v := V) (LO.dealers d hd) (mem_range.1 ht)
      (fun u hu => ⟨by rw [D.same.1], ((dl hd e).sums u hu).2.2⟩) K.whole.2)
    rw [map_add, map_natCast, map_natCast, map_natCast, ← Joined.cast_under] at this
    rw [← this]
    refine congrArg _ (List.map_congr_left fun u hu => ?_)
    have em := (List.mem_filter.1 hu).2
    replace hu := List.mem_of_mem_filter hu
    obtain rfl : u.modulus.val = m := of_decide_eq_true em
    have S := ((LO.dealers d hd).sums u hu).1
    have nu : u.nu.val ∈ nuWires d := List.mem_map_of_mem hu
    have := (D.known _ (List.mem_append_left _ nu)).2 (by
      rw [S.2.1, Dead.cls, K.whole.1]; unfold tieRing gapRing; split <;> rfl) t (S.2.2 ▸ mem_range.1 ht)
    rw [(hs.link.2.2 d hd).2 _ (List.mem_append_left _ nu), S.2.1, K.lane] at this
    rw [this, D.same.1, noteAt, noteAt, rep hd e]
  obtain ⟨nd, -, ok, -⟩ := B.search.sums
  let own (i : ℕ) : R := ∑ n ∈ range (tied v.P i), tieWeight C v i n * ownSum v.P V j i n
  have zero {i} (k : ¬ OwnsTie v.P i j) : own i = 0 := sum_eq_zero fun n _ => by rw [own_zero B LO k, Nat.cast_zero, mul_zero]
  have sub : ∑ i ∈ range v.P.ties.val.length with Direct v.P i C.whole ∧ owners v.P i = 2 ^ j, ∑ k ∈ range (sides v.P i).length,
      sideOn C v (fun w l => worth C v A x w l (node v.P (sides v.P i)[k]!).slot.val) i k =
      ∑ i ∈ range v.P.ties.val.length with modOf v.P i = m ∧ ¬ ∃ a ∈ summed v.P, a.tie.val = i, own i := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun i hi => ?_
    have dir : (modOf v.P i = m ∧ ¬ ∃ a ∈ summed v.P, a.tie.val = i) ↔ Direct v.P i C.whole := by
      simp [Direct, K.ring (modOf_le v.P i)]
    by_cases D : Direct v.P i C.whole
    swap
    · rw [if_neg (mt dir.1 D), if_neg fun c => D c.1]
    rw [if_pos (dir.2 D)]
    split
    · next c =>
      simp only [own, tied, pieces_sum, sideOn]
      refine sum_congr rfl fun k hk => sum_congr rfl fun l hl => ?_
      rw [tt.ties i (mem_range.1 hi) D c.2 (_, k) (List.mem_zipIdx_iff_getElem?.2 (by
        rw [getElem!_pos (sides v.P i) k (mem_range.1 hk)]; exact List.getElem?_eq_getElem _)) l (mem_range.1 hl)]
      rfl
    · next c =>
      refine (zero fun k => c ⟨D, ?_⟩).symm
      obtain ⟨a, -, e⟩ := (h.facts.ties i (mem_range.1 hi)).2 _ D
      have := owners_bit k
      rw [e, Nat.testBit_two_pow, decide_eq_true_eq] at this
      rw [e, this]
  rw [sub, ← sum_filter_add_sum_filter_not _ fun i => ∃ a ∈ summed v.P, a.tie.val = i, filter_filter, filter_filter, add_sub_cancel_right]
  split
  swap
  · next f =>
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨e, a, ha, rfl⟩ := (mem_filter.1 hi).2
    exact absurd ((K.ring (k := 0) (by omega)).2 ((summed_mod (ok a ha)).symm.trans e)).symm f
  next f =>
  obtain rfl : 0 = m := (K.ring (by omega)).1 f.symm
  have nd' : ((summed v.P).map (·.tie.val)).Nodup := by
    rw [show (summed v.P).map (·.tie.val) = ((summed v.P).map (·.tie)).map (·.val) by rw [List.map_map]; rfl]
    exact nd.map fun _ _ => UScalar.eq_of_val_eq
  rw [show filter _ _ = ((summed v.P).map (·.tie.val)).toFinset from Finset.ext fun i => by
    simp only [mem_filter, mem_range, List.mem_toFinset, List.mem_map]
    exact ⟨fun h => h.2.2, fun ⟨a, ha, e⟩ => ⟨e ▸ (ok a ha).1, e ▸ summed_mod (ok a ha), a, ha, e⟩⟩, List.sum_toFinset _ nd', List.map_map,
    ← List.zipIdx_map_fst 0 (summed v.P), List.map_map, List.zipIdx_map_fst, filter_sum]
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  obtain ⟨lt, ea⟩ := List.mem_zipIdx' (x := a.1) (i := a.2) ha
  obtain ⟨-, -, sd, -, -, -, u, e, k, -⟩ := ok _ (List.fst_mem_of_mem_zipIdx ha)
  simp only [decide_eq_true_eq]
  split
  · simp only [Function.comp_def, tied, e, List.map_singleton, List.sum_singleton, k.2.2, laneWeight, getElem!_pos (summed v.P) a.2 lt, ← ea]
  · exact zero (mt (sd j) ‹_›)

end Refine.SeedEngineFirm.Dispute.Owner
