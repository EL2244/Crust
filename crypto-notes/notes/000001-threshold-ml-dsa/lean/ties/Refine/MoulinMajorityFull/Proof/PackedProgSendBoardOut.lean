import Refine.MoulinMajorityFull.Proof.PackedProgSendBoardShows
open Common MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G} {seat keeps : Bool} {V : Dealt} {vq : ℕ → Fq} {cov : ℕ → Moulin.Fp}
  {γ : ℕ → Broadcast G} {n : ℕ} {mw ms : Prog} {c : packed.program.Packed}

theorem absS_inj {s s' : Reveal} (h : absS s = absS s') : s = s' := by
  obtain ⟨k, cv⟩ := s
  obtain ⟨k', cv'⟩ := s'
  simp only [absS, Prod.mk.injEq] at h
  obtain ⟨rfl, hc⟩ := h
  have : cv.val = cv'.val := List.map_injective_iff.2 (fun a b e => UScalar.eq_of_val_eq e) hc
  have : cv = cv' := (alloc.vec.Vec.eq_iff cv cv').mpr this
  subst this; rfl
theorem placed_fst (a : ℕ) (l : List Reveal) :
    (placed a l).map (·.1) = (List.range l.length).map fun i => a + ((l.take i).map (·.covers.val.length)).sum := by
  induction l generalizing a with
  | nil => simp [placed]
  | cons s l ih =>
    simp only [placed, List.map_cons, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    rw [ih]
    simp [Function.comp_def, Nat.add_assoc]
theorem placed_snd_w (a : ℕ) (l : List Reveal) : (placed a l).map (·.2) = l := by
  induction l generalizing a with
  | nil => simp [placed]
  | cons s l ih => simp [placed, ih]

theorem pairs_ext {α β : Type} : ∀ {l1 l2 : List (α × β)}, l1.map (·.1) = l2.map (·.1) → l1.map (·.2) = l2.map (·.2) → l1 = l2
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l1, b :: l2, h1, h2 => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    rw [Prod.ext h1.1 h2.1, pairs_ext h1.2 h2.2]

theorem fold_out (h : Is c t seat keeps V vq cov γ n mw ms) (hb : Boardable c t seat V γ n mw) (hn : n ≤ 11)
    (hI : Inv c t (γ 3) n (waitRecs c.wide).length (bfold c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
      (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) (waitRecs c.wide).length))
    {cc : packed.program.Packed} {sh : alloc.vec.Vec Reveal} {pl : ℕ}
    (hrel : Rel c (formsOf c.wide) (formsOf c.wide).length cc sh pl) :
    flat sh.val = opensIn t (γ 3) n ∧ (∀ s ∈ sh.val, 0 < s.covers.val.length) ∧
      sh.val.length = c.wide.claims.val.length - c.wide.received.val ∧
      cc.in_transit.val.map (·.1.val) = (placed (placesTo t n) sh.val).map (·.1) ∧ cc.in_transit.val.map (·.2.1) = sh.val ∧
      (∀ p ∈ placed (placesTo t n) sh.val, p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie] →
        ∃ e ∈ c.named.val.drop c.next.val, e.1.val = p.1 ∧ e.2.1 = p.2) ∧
      (∀ x ∈ cc.in_transit.val, EndsOk x.2.1.kind x.2.2) ∧
      cc.next.val ≤ c.named.val.length ∧
      (∀ i, c.next.val ≤ i → i < cc.next.val → ∀ e, c.named.val[i]? = some e → e.1.val < placesTo t n + openedIn t n) ∧
      (∀ i, cc.next.val ≤ i → ∀ e, c.named.val[i]? = some e → placesTo t n + openedIn t n ≤ e.1.val) ∧
      cc.zeros.val = start t (max (n + 1) 4) ∧
      (c.named.val.take cc.next.val).drop c.next.val =
        cc.in_transit.val.filter (fun x => x.2.1.kind ∈ [.Square, .Mixed, .Nx, .Tie]) ∧
      sh.val.map (·.covers.val.length) = (waitRecs c.wide).map (·.len.val) := by
  rw [formsOf_length] at hrel
  have hS := hI.shows
  have hsh : sh.val.map absS = (List.range (waitRecs c.wide).length).map (expShow t c.wide (γ 3) n) := by
    rw [hrel.shows]
    have := congrArg (List.map Prod.snd) hS
    simpa [List.map_map, Function.comp_def] using this
  have hlen : sh.val.length = (waitRecs c.wide).length := by simpa using congrArg List.length hsh
  have hcl : ∀ i (hi : i < sh.val.length), (sh.val[i]).covers.val.length = recLen c.wide i := by
    intro i hi
    have h1 := List.getElem_of_eq hsh (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at h1
    have := congrArg (fun a => a.2.length) h1
    simpa [absS, expShow] using this
  have hlens : sh.val.map (·.covers.val.length) = (waitRecs c.wide).map (·.len.val) := by
    apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.getElem_map]
    rw [hcl i (by simpa using h1)]
    simp [recLen, List.getElem?_eq_getElem (by simpa using h2)]
  have hsum : ∀ i, ((sh.val.take i).map (·.covers.val.length)).sum = recP c.wide i := by
    intro i
    have := congrArg (fun l => (l.take i).sum) hlens
    try simp only at this
    unfold recP
    simpa [List.map_take] using this
  have hfly : cc.in_transit.val.map (·.1.val) = (List.range (waitRecs c.wide).length).map (placesTo t n + recP c.wide ·) := by
    have h1 := congrArg (List.map Prod.fst) hS
    have h2 := hrel.flying
    simp only [List.map_map, Function.comp_def] at h1
    rw [← h2] at h1
    simpa [List.map_map, Function.comp_def, absF] using h1
  have hflyS : cc.in_transit.val.map (·.2.1) = sh.val := by
    apply List.map_injective_iff.2 (fun a b e => absS_inj e)
    rw [hrel.shows, ← hrel.flying, List.map_map, List.map_map]
    rfl
  have hplf : (placed (placesTo t n) sh.val).map (·.1) = (List.range (waitRecs c.wide).length).map (placesTo t n + recP c.wide ·) := by
    rw [placed_fst, hlen]
    refine List.map_congr_left fun i _ => ?_
    rw [hsum]
  have hpe : (placed (placesTo t n) sh.val).map (fun p => (p.1, absS p.2)) =
      (bfold c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
        (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) (waitRecs c.wide).length).2.2.1.map
        (fun x => (x.1, x.2.1)) := by
    rw [hS]
    apply pairs_ext
    · rw [List.map_map, List.map_map]; exact hplf
    · rw [List.map_map, List.map_map]
      have := congrArg (List.map absS) (placed_snd_w (placesTo t n) sh.val)
      rw [List.map_map] at this
      have e1 : ((placed (placesTo t n) sh.val).map fun p => absS p.2) = sh.val.map absS := by
        simpa [Function.comp_def] using this
      simp only [Function.comp_def]
      rw [e1, hsh]
  refine ⟨flat_fold h hb hn sh.val hsh, ?_, ?_, by rw [hfly, hplf], hflyS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hlens⟩
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
    rw [hcl i hi]
    have := wait_pos h (k := i) (by omega)
    simp [recLen, List.getElem?_eq_getElem (by omega : i < (waitRecs c.wide).length)]; omega
  · rw [hlen]; simp [waitRecs]
  ·
    intro p hp hk
    have hm : (p.1, absS p.2) ∈ (bfold c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
        (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) (waitRecs c.wide).length).2.2.1.map
          (fun x => (x.1, x.2.1)) := by rw [← hpe]; exact List.mem_map_of_mem hp
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at hxe
    rcases hI.kinds x hx with hm' | hg | ⟨e, hem, he1, he2⟩
    · rw [hxe.2] at hm'; simp [absS] at hm'; rw [hm'] at hk; simp at hk
    · rw [hxe.2] at hg; simp [absS] at hg; rw [hg] at hk; simp at hk
    · exact ⟨e, hem, by rw [he1, hxe.1], absS_inj (he2.trans hxe.2)⟩
  · intro x hx
    have hm : absF x ∈ (bfold c.named.val (c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val))
        (c.next.val, c.zeros.val, [], c.places.val) (formsOf c.wide) (waitRecs c.wide).length).2.2.1 := by
      rw [← hrel.flying]; exact List.mem_map_of_mem hx
    exact hI.ends _ hm
  · rw [hrel.next]; exact hI.next.2
  · intro i hi hi' e he; have := hI.before i hi (by rw [← hrel.next]; exact hi') e he; rw [recP_all h hb] at this; exact this
  · intro i hi e he; have := hI.after i (by rw [← hrel.next]; exact hi) e he; rw [recP_all h hb] at this; exact this
  · rw [hrel.zeros, hI.zeros, recP_all h hb, unnamed_all h.okT ⟨h.round.1, hn⟩, h.zeros]
    by_cases h3 : n = 3
    · subst h3; simp
    · rw [if_neg h3, Nat.max_eq_left (by have := h.round.1; omega), Nat.max_eq_left (by have := h.round.1; omega),
        start_succ t (by have := h.round.1; omega)]
  · have hinj : Function.Injective absF := fun a b e => by
      obtain ⟨a1, a2, a3⟩ := a
      obtain ⟨b1, b2, b3⟩ := b
      simp only [absF, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3⟩ := e
      rw [UScalar.eq_of_val_eq e1, absS_inj e2, e3]
    apply List.map_injective_iff.2 hinj
    have hc := hI.consumed
    rw [← hrel.next] at hc
    have e1 : ((c.named.val.take cc.next.val).drop c.next.val).map absF =
        ((c.named.val.take cc.next.val).drop c.next.val).map (fun e => (e.1.val, absS e.2.1, e.2.2)) := rfl
    rw [e1, hc, ← hrel.flying, List.filter_map]
    rfl
end Refine.MoulinMajorityFull.Packed
