import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
open Common Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Fp}

structure NewParts (c : packed.program.Packed) (t : MoulinMajority.Task G) (seat keeps : Bool) (V : Dealt) (vq : ℕ → Fq)
    (cov : ℕ → Fp) (mw ms : Prog) : Prop where
  wide : Prog.Is c.wide mw ∧ (∀ r ∈ c.wide.claims.val, 0 < r.len.val) ∧ c.wide.claims.val.map (·.len.val) = [roots t] ∧
    c.wide.claims.val.map (·.per.val) = [1]
  summed : Prog.Is c.summed ms
  layout : LayoutIs c.layout t
  covers : wordsP c.covers = (if seat then (List.range (coverCount t)).map cov else []) ∧ OkP c.covers
  keptQ : wordsQ c.kept_q = (if keeps then (List.range (count t true).2).map vq else []) ∧ OkQ c.kept_q
  kept : (c.kept : alloc.vec.Vec field.Fp).val = []
  zeros : c.zeros.val = roots t
  ties : c.ties.val = 0
  served : c.served.val = List.replicate ((Packed.width t * (mixing t + tied t) + 63) / 64) 0#u64
  named : ∃ cv : alloc.vec.Vec U32, c.named.val = [(0#usize, ⟨.Square, cv⟩, .Roots)] ∧
    cv.val.map (·.val) = (List.range (roots t)).map (Packed.width t * (mixing t + tied t) + ·)
  next : c.next.val = 0
  flying : c.in_transit.val = []
  places : c.places.val = 0
  shows : c.reveals.val = []
  given : (c.given : alloc.vec.Vec field.Fp).val = [] ∧ (c.given_kept : alloc.vec.Vec field.Fp).val = []
  delta : wv c.delta = Wv.run 0 0
  clear : c.clear.val = []
  outs : c.outs.val = []
  reads : c.reads.val = []
  outputs : c.outputs.val = []
  closed : c.closed = false

theorem start_is (γ : ℕ → Broadcast G) (ht : Ok t) (hs : keeps = true → seat = true) (hz : seat = false → V = 0)
    (hz' : keeps = false → V true = 0) {c : packed.program.Packed}
    (h : NewParts c t seat keeps V vq cov
      (Prog.start (!seat) (ptsW t V) (roots t) fun b => if b then 0 else (count t false).1)
      (Prog.start (!keeps) (ptsS t V) 0 fun b => if b then (count t true).1 else 0)) :
    let mw := Prog.start (!seat) (ptsW t V) (roots t) fun b => if b then 0 else (count t false).1
    let ms := Prog.start (!keeps) (ptsS t V) 0 fun b => if b then (count t true).1 else 0
    Is c t seat keeps V vq cov γ 3 mw ms ∧ Boardable c t seat V γ 3 mw := by
  intro mw ms
  have hz0 := sized ht
  have hroots : 0 < roots t := by have := hz0.units.2.2.1; unfold roots; omega
  have hrootsF : roots t ≤ (count t false).1 := by
    have : zeroed t 3 ≤ start t 11 :=
      Finset.single_le_sum (f := zeroed t) (fun _ _ => Nat.zero_le _) (by simp)
    have h3 : zeroed t 3 = roots t := by simp [zeroed]
    rw [h3] at this
    simp only [count, Bool.false_eq_true, if_false]; omega
  have hrestF : rest t false ≤ (count t false).1 := by simp only [count, Bool.false_eq_true, if_false]; omega
  obtain ⟨cv, hnamed, hcv⟩ := h.named
  have hcvl : cv.val.length = roots t := by simpa using congrArg List.length hcv
  have hmwl : mw.landed = 0 := rfl
  have hmwv : mw.values = [] := rfl
  have hmwc : mw.count = roots t := by simp [mw, Prog.start, Prog.count]
  have hwl : c.wide.received.val = 0 := by
    have h1 := h.wide.1.landed
    rw [hmwl] at h1
    by_contra hne
    have hpos : 0 < c.wide.received.val := Nat.pos_of_ne_zero hne
    have hlen := h1.1
    obtain ⟨r, hr⟩ : ∃ r, c.wide.claims.val.head? = some r := by
      cases hh : c.wide.claims.val with
      | nil => rw [hh] at hlen; simp at hlen; omega
      | cons r l => exact ⟨r, rfl⟩
    have := h1.2
    cases hh : c.wide.claims.val with
    | nil => rw [hh] at hlen; simp at hlen; omega
    | cons r' l =>
      rw [hh, List.take_cons (by omega), List.flatMap_cons, List.length_append] at this
      have hp := h.wide.2.1 r' (by rw [hh]; exact List.mem_cons_self)
      simp [cw] at this; omega
  have hplaced : placed 0 c.reveals.val = [] := by rw [h.shows]; rfl
  have hsq : (c.named.val.head?.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.length)) = some (0, .Square, roots t) := by
    rw [hnamed]; simp [hcvl]
  have hcovx : ∀ x ∈ cv.val, Packed.width t * (mixing t + tied t) ≤ x.val := by
    intro x hx
    have : x.val ∈ cv.val.map (·.val) := List.mem_map.2 ⟨x, hx, rfl⟩
    rw [hcv] at this
    obtain ⟨j, -, hj⟩ := List.mem_map.1 this
    omega
  refine ⟨{
    round := ⟨le_rfl, by omega, ht.packed⟩
    okT := ht
    layout := h.layout
    wide := ⟨h.wide.1, Prog.fine_start _ _ (by simp; omega), by simp [mw, Prog.start]⟩
    summed := ⟨h.summed, Prog.fine_start _ _ (by simp), by simp [ms, Prog.start]⟩
    dealt := by simp [mw, ms, Prog.start]
    zero := ⟨hz', hz⟩
    indexed := hs
    covers := h.covers
    keptQ := h.keptQ
    kept := h.kept
    zeros := by rw [h.zeros]; simp [start, zeroed]
    ties := by rw [h.ties, hnamed]; simp
    served := ⟨by rw [h.served]; simp, fun x hx => ?_⟩
    named := ⟨by rw [h.next]; omega, by rw [hnamed]; simp, fun e he => by rw [hnamed] at he; simp at he; rw [he]; trivial,
      fun e he => by rw [h.next] at he; simp at he,
      fun e he => by rw [h.places]; exact Nat.zero_le _,
      by rw [hnamed, h.outs]; simp [outNumber]⟩
    flying := h.flying
    places := ⟨by rw [h.places]; simp [placesTo], by rw [hmwl]; simp [placesTo], by rw [hmwv]; simp [landedTo]⟩
    shows := by rw [h.shows]; simp [flat, roundsTo]
    given := by rw [wordsP, wordsP, h.given.1, h.given.2]; simp
    delta := by simp only [if_true]; have := congrArg Wv.len h.delta; simpa [wv, Wv.run] using this
    clear := by rw [h.clear, hplaced]; simp
    outs := fun e he q hq => by rw [hnamed] at he; simp at he; rw [he] at hq; simp [outNumber] at hq
    reads := ⟨fun _ => h.reads, by rw [h.reads]; simp⟩
    masks := fun e he m hm => by rw [hnamed] at he; simp at he; rw [he] at hm; cases hm
    outputs := ⟨by rw [h.outputs, h.shows]; rfl, fun i hi => by rw [h.shows] at hi; simp at hi⟩
    closed := h.closed
    ok := ⟨by simp [OkP, h.given.1], by simp [OkP, h.given.2], by rw [h.outputs]; simp⟩
    tieCovers := fun e he x hx h1 h2 => by
      rw [hnamed] at he; simp at he; rw [he] at hx
      have := hcovx x hx; omega
    okClear := by rw [h.clear]; simp
    within := by rw [hplaced]; simp
    plain := ⟨by rw [h.delta]; rfl, fun q => by simp [outW, h.outs, wv]⟩
    squares := ⟨hsq, by rw [hnamed]; simp⟩
    inWide := fun e he => by rw [hnamed] at he; simp at he; rw [he]; simp [hcvl, hmwc, hroots]
    boarded := by rw [h.next, hplaced]; simp
    landedClaims := fun ys => by rw [hmwl]; simp
    records := ⟨h.wide.2.1, by rw [hwl, h.shows]; rfl, by rw [hwl, h.shows]; simp⟩
    headPer := by
      have hp := h.wide.2.2.2
      cases hc : c.wide.claims.val with
      | nil => rw [hc] at hp; simp at hp
      | cons a l => rw [hc] at hp; simp at hp ⊢; exact hp.1 }, ?_⟩
  · rw [servedBit, h.served]
    have hnot : x ∉ c.named.val.flatMap fun e => e.2.1.covers.val.map (·.val) := by
      rw [hnamed]; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map, not_exists, not_and]
      intro y hy hyx; have := hcovx y hy; omega
    simp [hnot]
  · have hsh3 : openedIn t 3 = roots t := by simp [openedIn, Packed.ahead, zeroed]
    have hpl3 : placesTo t 3 = 0 := by simp [placesTo]
    refine ⟨fun ys => ?_, by rw [hmwc, hmwl, hsh3, Nat.zero_add], fun e he => ?_, fun j hj _ => ?_⟩
    · simp only [hmwl, List.drop_zero]
      have hcr : roots t ≤ (count t false).1 - rest t false := by
        have : zeroed t 3 ≤ start t 11 :=
          Finset.single_le_sum (f := zeroed t) (fun _ _ => Nat.zero_le _) (by simp)
        have h3 : zeroed t 3 = roots t := by simp [zeroed]
        rw [h3] at this
        simp only [count, Bool.false_eq_true, if_false]; omega
      simp only [Prog.board, mw, Prog.start, showsAt, if_true, List.map_map]
      refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.1 hk
      have hv : Prog.dealtVal (fun b => if b = true then 0 else (count t false).1) (ptsW t V) k =
          V false (rest t false + k) := by
        simp only [Prog.dealtVal, Bool.false_eq_true, if_false, ptsW, lastFirst]
        rw [if_pos (by omega), if_pos (by omega)]
      simp [evalP, Prog.added, hv, MoulinMajority.read, plainValue, cell]
    · rw [h.next] at he; simp only [List.drop_zero] at he; rw [hnamed] at he; simp at he; rw [he]
      refine ⟨0, by simp [hpl3], fun x hx => ⟨.inl rfl, by simp [kindAt], ?_⟩, 0, by rw [hwl], by simp [recStart], ?_⟩
      · have hx' : x < roots t := by simpa [hcvl] using hx
        have e1 := congrArg (fun l => l.getD x 0) hcv
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hx'] at e1
        simp [coverOf, Packed.ahead, start, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by omega)] at e1 ⊢
        simpa using e1
      · have := h.wide.2.2
        cases hh : c.wide.claims.val with
        | nil => rw [hh] at this; simp at this
        | cons r l => rw [hh] at this; simp at this; simp [this.1, hcvl]
    · rw [h.next]; simp only [List.drop_zero]; rw [hnamed]
      refine ⟨_, List.mem_singleton_self _, by simp [hpl3], by simp [hpl3, hcvl]; omega⟩
end Refine.MoulinMajorityFull.Packed
