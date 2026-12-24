import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardEntry
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardLoop
import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardOut
import Refine.MoulinMajorityFull.Proof.Program
import Refine.MoulinMajorityFull.Proof.ProgramPackedForms
open Common Moulin MoulinMajority
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem flatCov_eq (sh : List Reveal) : flatCov sh = (flat sh).map (·.2) := by
  simp [flatCov, flat, List.map_flatMap, Function.comp_def]
theorem Keeps.rfl' (m : Prog) : Keeps m m := ⟨rfl, rfl, le_rfl, fun _ _ _ => rfl, List.prefix_rfl⟩

theorem boarding_board (m : Prog) (ys : ℕ → Fp) :
    m.boarding ys = ((m.board ys).drop m.landed).map fun e => (e.1.map fun p => p.1 * p.2).sum + e.2 := by
  simp [Prog.boarding, Prog.board, List.map_drop, Function.comp_def]
theorem boarding_shows (hb : Boardable c t seat V γ n mw) (ys : ℕ → Fp) :
    mw.boarding (mw.path ys) = (Packed.showsAt t (γ 3) n).map fun x => onPoints (MoulinMajority.read V) (x.pairs, x.l) := by
  rw [boarding_board, hb.claims ys, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  simp [evalP, onPoints, Function.comp_def]

theorem board_run (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11) :
    c.schedule ⦃ r => flat r.1.1.val = opensIn t (γ 3) n ∧ (∀ s ∈ r.1.1.val, 0 < s.covers.val.length) ∧
      r.1.1.val.length = c.wide.claims.val.length - c.wide.received.val ∧
      wordsP r.1.2 = (if seat then entryOf t V cov (γ 3) n else []) ∧ OkP r.1.2 ∧
      r.2 = { c with next := r.2.next, zeros := r.2.zeros, in_transit := r.2.in_transit } ∧
      r.2.in_transit.val.map (·.1.val) = (placed (placesTo t n) r.1.1.val).map (·.1) ∧ r.2.in_transit.val.map (·.2.1) = r.1.1.val ∧
      (∀ p ∈ placed (placesTo t n) r.1.1.val, p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] →
        ∃ e ∈ c.named.val.drop c.next.val, e.1.val = p.1 ∧ e.2.1 = p.2) ∧
      (∀ x ∈ r.2.in_transit.val, EndsOk x.2.1.kind x.2.2) ∧
      r.2.next.val ≤ c.named.val.length ∧
      (∀ i, c.next.val ≤ i → i < r.2.next.val → ∀ e, c.named.val[i]? = some e → e.1.val < placesTo t n + Packed.openedIn t n) ∧
      (∀ i, r.2.next.val ≤ i → ∀ e, c.named.val[i]? = some e → placesTo t n + Packed.openedIn t n ≤ e.1.val) ∧
      r.2.zeros.val = Packed.start t (max (n + 1) 4) ∧
      (c.named.val.take r.2.next.val).drop c.next.val =
        r.2.in_transit.val.filter (fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) ∧
      r.1.1.val.map (·.covers.val.length) = (waitRecs c.wide).map (·.len.val) ⦄ := by
  have ub31 : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  obtain ⟨hI, hok⟩ := fold_inv h hb hn (waitRecs c.wide).length le_rfl
  have hR := room_of_ok h.okT
  have hL := h.layout
  have hW := waitRecs c.wide
  have hFl := formsOf_length c.wide
  have hcl : ¬ c.closed = true := by rw [h.closed]; simp
  have hw0 : 0 < c.layout.width.val := by
    rw [hL.width]
    obtain ⟨⟨-, hk2, -, hd, -, -⟩, -⟩ := Packed.sized h.okT
    unfold Packed.width; unfold Packed.deg at hd; omega
  have hFsum : ((formsOf c.wide).map (·.1)).sum = Packed.openedIn t n := by
    rw [formsOf_eq, List.map_map, ← recP_all h hb]
    simp [recP, Function.comp_def]
  have hpl12 : placesTo t n + Packed.openedIn t n ≤ placesTo t 12 := by
    unfold placesTo
    rw [← Finset.sum_Ico_succ_top (by have := h.round.1; omega)]
    exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl (by omega))
  have hroom : c.layout.covers.val < 2 ^ 31 ∧ c.places.val + ((formsOf c.wide).map (·.1)).sum < 2 ^ 31 ∧
      c.zeros.val + ((formsOf c.wide).map (·.1)).sum < 2 ^ 31 := by
    have h1 := hR.1
    have hz := h.zeros
    have hs := start_mono t (a := max n 4) (b := 12) (by omega)
    unfold coverCount at h1
    rw [hL.covers, hFsum, h.places.1]
    refine ⟨by omega, by omega, by omega⟩
  have hok' : ∀ j < (formsOf c.wide).length, StepOk c (formsOf c.wide) j := fun j hj => hok j (by omega)
  unfold packed.program.Packed.schedule
  step
  step with Prog.forms_waiting_spec h.wide.1 (fs := c.wide.claims.val.map fun r => (r.len.val, r.per.val))
    (nl := c.wide.received.val) ⟨rfl, rfl⟩ as ⟨forms, hforms⟩
  obtain ⟨res, e0, hres⟩ := spec_imp_exists (board_loop0_spec c forms (formsOf c.wide) hforms h.flying hw0 hroom hok'
    (alloc.vec.Vec.with_capacity Reveal forms.len) (by simp [alloc.vec.Vec.with_capacity]))
  obtain ⟨cc, sh, rfl, pl, hrel⟩ := hres
  simp only [e0, bind_tc_ok, outOf]
  have hsame := hrel.same
  have hwide : cc.wide = c.wide := by rw [hsame]
  have hcov : cc.covers = c.covers := by rw [hsame]
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩ := fold_out h hb hn hI hrel
  have hcc : cc = { c with next := cc.next, zeros := cc.zeros, in_transit := cc.in_transit } := by
    conv_lhs => rw [hsame]
    simp [h.closed]
  have hflat := o1
  step with Prog.boarding_spec (hwide ▸ h.wide.1) as ⟨claims, hcl, hcl'⟩
  have hfol := h.wide.2.2
  have hslen : (Packed.showsAt t (γ 3) n).length = Packed.openedIn t n :=
    Packed.shows_len h.okT.facts Packed.coins_prof (γ 3) (by have := h.round.1; simp; omega)
  have hseatc : seat = true → (∀ x ∈ (claims : alloc.vec.Vec field.Fp).val, FpOk x) ∧
      (claims : alloc.vec.Vec field.Fp).val.map fpOf =
        (Packed.showsAt t (γ 3) n).map fun x => onPoints (MoulinMajority.read V) (x.pairs, x.l) := by
    intro hs
    have := hcl (by rw [hfol, hs]; rfl)
    exact ⟨this.1, (this.2 fun _ => 0).trans (boarding_shows hb _)⟩
  have hlenC : seat = true → (claims : alloc.vec.Vec field.Fp).val.length = Packed.openedIn t n := fun hs => by
    have := congrArg List.length (hseatc hs).2; simpa [hslen] using this
  have hcovs : seat = true → wordsP c.covers = (List.range (coverCount t)).map cov := fun hs => by
    have := h.covers.1; simpa [hs] using this
  have hflatCov : flatCov sh.val = (List.range (Packed.openedIn t n)).map (Packed.coverOf t (γ 3) n) := by
    rw [flatCov_eq, o1, opensIn, List.map_map]; rfl
  have hentry : ∀ (e : alloc.vec.Vec field.Fp), seat = true →
      e.val.map fpOf = (List.range (flatCov sh.val).length).map (entAt (claims : alloc.vec.Vec field.Fp).val
        (c.covers : alloc.vec.Vec field.Fp).val (flatCov sh.val)) → wordsP e = entryOf t V cov (γ 3) n := by
    intro e hs he
    unfold wordsP entryOf
    rw [he, hflatCov, List.length_map, List.length_range]
    refine List.map_congr_left fun j hj => ?_
    have hj' := List.mem_range.1 hj
    unfold entAt
    have hc1 : fpOf ((claims : alloc.vec.Vec field.Fp).val.getD j 0#u64) =
        ((Packed.showsAt t (γ 3) n)[j]?.elim 0 fun x => onPoints (MoulinMajority.read V) (x.pairs, x.l)) := by
      have h1 : j < (claims : alloc.vec.Vec field.Fp).val.length := by rw [hlenC hs]; exact hj'
      have h2 : j < (Packed.showsAt t (γ 3) n).length := by rw [hslen]; exact hj'
      have := List.getElem_of_eq (hseatc hs).2 (by simpa using h1)
      simp only [List.getElem_map] at this
      rw [List.getD_eq_getElem _ _ h1, this, List.getElem?_eq_getElem h2]; rfl
    have hcv := coverOf_lt_count h.okT (γ 3) (n := n) (by have := h.round.1; simp; omega) hj'
    have hc2 : fpOf ((c.covers : alloc.vec.Vec field.Fp).val.getD
        (((List.range (Packed.openedIn t n)).map (Packed.coverOf t (γ 3) n)).getD j 0) 0#u64) = cov (Packed.coverOf t (γ 3) n j) := by
      have hin : ((List.range (Packed.openedIn t n)).map (Packed.coverOf t (γ 3) n)).getD j 0 = Packed.coverOf t (γ 3) n j := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj')]; simp
      rw [hin]
      have := congrArg (·[Packed.coverOf t (γ 3) n j]?) (hcovs hs)
      unfold wordsP at this
      simp only [List.getElem?_map, List.getElem?_range hcv, Option.map_some] at this
      have hlc : Packed.coverOf t (γ 3) n j < (c.covers : alloc.vec.Vec field.Fp).val.length := by
        have := congrArg List.length (hcovs hs); unfold wordsP at this; simp at this; omega
      rw [List.getElem?_eq_getElem hlc, Option.map_some, Option.some.injEq] at this
      rw [List.getD_eq_getElem _ _ hlc, this]
    rw [hc1, hc2]
  step*
  ·
    rename_i hb1t
    have hwe : wordsP entry = [] := by rw [entry_post]; simp [wordsP, alloc.vec.Vec.with_capacity]
    refine ⟨o1, o2, o3, ?_, by rw [entry_post]; simp [OkP, alloc.vec.Vec.with_capacity], hcc, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩
    rw [hwe]
    by_cases hs : seat = true
    · rw [if_pos hs]
      have hc0 : (claims : alloc.vec.Vec field.Fp).val = [] := by
        have := hb1t; rw [b1_post, v10_post] at this; simpa using this
      have := hlenC hs; rw [hc0] at this
      simp [entryOf, ← this]
    · simp [hs]
  ·
    rename_i hb1f
    have hne : (claims : alloc.vec.Vec field.Fp).val ≠ [] := by
      have := hb1f; rw [b1_post, v10_post] at this; simpa using this
    have hs : seat = true := by
      by_contra hs
      have : mw.follows = true := by rw [hfol]; simp at hs; simp [hs]
      exact hne (hcl' this)
    have hcvl : (cc.covers : alloc.vec.Vec field.Fp).val.length = coverCount t := by
      have := congrArg List.length (hcovs hs); unfold wordsP at this; simp at this; rw [hcov]; omega
    have hcv : ∀ x ∈ flatCov sh.val, x < (cc.covers : alloc.vec.Vec field.Fp).val.length := by
      intro x hx
      rw [hflatCov] at hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      rw [hcvl]
      exact coverOf_lt_count h.okT (γ 3) (by have := h.round.1; simp; omega) (List.mem_range.1 hj)
    have hmax : (flatCov sh.val).length < Usize.max := by
      have := hR.1
      rw [hflatCov, List.length_map, List.length_range]
      omega
    have hokc : (∀ x ∈ (claims : alloc.vec.Vec field.Fp).val, FpOk x) ∧
        ∀ x ∈ (cc.covers : alloc.vec.Vec field.Fp).val, FpOk x := ⟨(hseatc hs).1, by rw [hcov]; exact h.covers.2⟩
    step with entry_outer cc.covers claims sh entry (by rw [entry_post]; simp [alloc.vec.Vec.with_capacity])
      (by rw [hflatCov, List.length_map, List.length_range, hlenC hs]) hcv hokc hmax as ⟨e1, he1, hok1⟩
    refine ⟨o1, o2, o3, ?_, hok1, hcc, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13⟩
    rw [if_pos hs]
    rw [hcov] at he1
    exact hentry e1 hs he1

theorem board_spec' (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11) :
    c.schedule ⦃ r => flat r.1.1.val = opensIn t (γ 3) n ∧ (∀ s ∈ r.1.1.val, 0 < s.covers.val.length) ∧
      r.1.1.val.length = c.wide.claims.val.length - c.wide.received.val ∧
      wordsP r.1.2 = (if seat then entryOf t V cov (γ 3) n else []) ∧ OkP r.1.2 ∧
      Aloft r.2 t seat keeps V vq cov γ n mw ms ∧
      r.2.summed = c.summed ∧ r.2.layout = c.layout ∧ r.2.named = c.named ∧ r.2.reads = c.reads ∧ r.2.wide = c.wide ∧
      r.2.in_transit.val.map (·.1.val) = (placed (placesTo t n) r.1.1.val).map (·.1) ∧ r.2.in_transit.val.map (·.2.1) = r.1.1.val ∧
      ∀ p ∈ placed (placesTo t n) r.1.1.val, p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] →
        ∃ e ∈ c.named.val.drop c.next.val, e.1.val = p.1 ∧ e.2.1 = p.2 ⦄ := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := spec_imp_exists (board_run h hb hn)
  rw [e]
  simp only [spec_ok]
  have hs : r.2.summed = c.summed := by rw [h6]
  refine ⟨h1, h2, h3, h4, h5, ⟨c, r.1, r.2, ms, h, hb, hn, by rw [e], rfl, by rw [hs]; exact h.summed.1, h.summed.2.1,
    Keeps.rfl' ms⟩, hs, by rw [h6], by rw [h6], by rw [h6], by rw [h6], h7, h8, h9⟩

end Refine.MoulinMajorityFull.Packed
