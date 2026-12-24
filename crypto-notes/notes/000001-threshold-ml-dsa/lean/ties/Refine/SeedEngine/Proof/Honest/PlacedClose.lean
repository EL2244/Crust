import Refine.SeedEngine.Proof.Honest.PlacedCalls
import Refine.SeedEngine.Proof.Honest.LinkBuilt
/-! # The link and the check keep these rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n k : ℕ}

theorem after_listed (h : Room c (k + 4)) (j ring count round) : After c (listed' j ring count round c).2 k ∧
    wires (listed' j ring count round c).2 = wires c + 2 :=
  let a := after_masked h (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j) rfl nofun
  ⟨a.1, a.2.1⟩
theorem after_input (h : Room c (k + 4)) (j ring count round) : After c (input j ring count round c).2 k :=
  let a := After.need h (ring = .Bit ∨ ring = .Residue)
  a.trans (after_listed a.room ..).1
theorem after_nu (j) (h : Room c (k + 5)) : After c (nuOf j c).2 k := by
  have a := (after_source (k := k + 4) h (.Known (word j) 0#u32) .Residue 9#usize).1
  simp only [nuOf, run_bind, run_pure]
  exact a.trans (after_input a.room ..)
theorem after_sums (r x) (h : Room c (k + 6)) : After c (sumsOf r x c).2 k := by
  have a := after_told (k := k + 4) h (bare (word (r + 2)) (.Note (word x.1)) .Residue 9#usize (one (word x.1))) ⟨rfl, rfl, rfl⟩
  exact a.trans (after_input a.room ..)
theorem after_coin (r) (h : Room c (k + 4)) : After c (coin r c).2 k := by
  obtain ⟨a, a1, -, a3⟩ := after_source (k := k + 3) h .All .K 1#usize
  refine after_opened a ⟨vec [], some (source .All .K 1#usize c).1, none⟩ c.plan.parties.narrow (word r) 8 fun _ p w hw => ?_
  obtain rfl : w = (source .All .K 1#usize c).1.val := by simpa [formWires] using hw
  change (source ..).1.val < wires (source ..).2 ∧ _
  refine ⟨by omega, fun s => ?_⟩
  have := (p.spread _ s).1
  change (source ..).1.val < wires c at this
  omega
theorem after_dealer (r j s) (h : Room c (k + 10)) (h0 : c.slot.val = 0) : After c (dealer r j s c).2 k := by
  rw [dealer_eq]
  dsimp only
  have a0 := After.need h (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
  obtain ⟨a1, w1⟩ := after_listed (k := k + 6) a0.room (word j) .K (word (depthOf c.plan j * (depthOf c.plan j + 1))) (word (r + 4))
  have l1 : (listed' (word j) .K (word (depthOf c.plan j * (depthOf c.plan j + 1))) (word (r + 4)) (need c
    (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20))).2.plan.lines = c.plan.lines := rfl
  have a1 := a0.trans a1
  change _ = wires c + 2 at w1
  generalize (listed' _ _ _ _ _).2 = c2 at *
  obtain ⟨a2, w2, s2, -, v2⟩ := after_given (k := k + 5) a1.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  have l2 := (given_lines (c := c2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32).trans l1
  generalize given _ _ _ _ c2 = x at *
  obtain ⟨a3, w3, s3, -, v3⟩ := after_given (k := k + 4) a2.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  have l3 := (given_lines (c := x.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32).trans l2
  generalize given _ _ _ _ x.2 = y at *
  obtain ⟨a4, w4, s4, -, v4⟩ := after_given (k := k + 3) a3.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  have l4 := (given_lines (c := y.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32).trans l3
  generalize given _ _ _ _ y.2 = e at *
  obtain ⟨a5, w5, -, o5, v5⟩ := after_given (k := k + 2) a4.room .K c.plan.terms.slots (word (r + 4)) 0#u32
  have l5 := (given_lines (c := e.2) .K c.plan.terms.slots (word (r + 4)) 0#u32).trans l4
  generalize given _ _ _ _ e.2 = z at *
  have zero : c.slot = 0#usize := UScalar.eq_of_val_eq h0
  have all := (((a1.trans a2).trans a3).trans a4).trans a5
  have fw : formWires ⟨vec [(x.1, y.1)], none, none⟩ ++ (some e.1).toList.map (·.val) = [x.1.val, y.1.val, e.1.val] := by
    simp [formWires, vec_val (l := [(x.1, y.1)]) (by simp)]
  refine after_line (after_line (k := k + 1) all _ _ _ _ _ _ _ ?_) _ _ _ _ _ _ _ ?_
  · refine fun _ p => ⟨?_, nofun⟩
    rintro _ ⟨⟩ w hw
    rw [fw] at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    refine ⟨by omega, ?_, fun s => ?_⟩
    · rcases hw with rfl | rfl | rfl
      · rw [a5.old _ (by omega), a4.old _ (by omega), a3.old _ (by omega), v2, s2, slotOf_k, a1.slot, zero]
      · rw [a5.old _ (by omega), a4.old _ (by omega), v3, s3, slotOf_k, a2.slot, a1.slot, zero]
      · rw [a5.old _ (by omega), v4, s4, slotOf_k, a3.slot, a2.slot, a1.slot, zero]
    · have := (p.spread w (by rw [Spread, ← l5]; exact s)).1
      change w < wires c at this
      omega
  · refine fun _ p => ⟨nofun, fun _ => ?_⟩
    rintro _ ⟨⟩
    refine ⟨by change _ < wires z.2; omega, by rw [v5]; exact o5, fun L hL hs m => ?_⟩
    rw [addLine_lines, snoc_val _ (by have := all.room.2.2.2.1; omega), l5] at hL
    rcases List.mem_append.1 hL with hL | hL
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hs
      have := (p.lines L hL t ht _ m).1
      change _ < wires c at this
      omega
    · obtain rfl := List.mem_singleton.1 hL
      change _ ∈ formWires _ ++ _ at m
      erw [fw] at m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      omega
theorem After.linked {d : Program} (f : After c d k) (l) : After c { d with plan.link := l } k :=
  ⟨f.room, f.le, f.old, f.slot, f.fixed, f.ok, fun o p => let q := f.put o p; ⟨q.1, q.2, q.3, q.4, q.5, q.6, q.7, q.8⟩⟩
theorem after_link (h : Room c (k + 2 ^ 10)) (h0 : c.slot.val = 0) : After c (link c).2 k := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after
  have a := (after_loop (k := k + 800) nuOf 5 (fun _ => True) (fun j c k _ r => ⟨after_nu j r, trivial⟩) (ownersOf c.plan) trivial
    (h.mono (by omega))).1
  have a2 := (loop_lines (c := c) nuOf (fun j _ => nu_lines j) (ownersOf c.plan)).2
  generalize (ownersOf c.plan).mapM nuOf c = x at *
  have b := after_coin (k := k + 700) after (a.room.mono (by omega))
  generalize coin after x.2 = y at *
  have s := (after_loop (k := k + 500) (sumsOf after) 6 (fun _ => True) (fun j c k _ r => ⟨after_sums after j r, trivial⟩) x.1 trivial
    (b.room.mono (by omega))).1
  have s2 := (loop_lines (c := y.2) (sumsOf after) (fun x _ => sums_lines after x) x.1).2
  generalize x.1.mapM (sumsOf after) y.2 = z at *
  have e := after_coin (k := k + 400) (after + 2) (s.room.mono (by omega))
  generalize coin (after + 2) z.2 = u at *
  have all := ((a.trans b).trans s).trans e
  have u0 : u.2.slot.val = 0 := by rw [all.slot]; exact h0
  have one : ∀ (j : ℕ × Sums) (c : Program) k, c.slot.val = 0 → Room c (k + 10) →
      After c (dealer after j.1 j.2 c).2 k ∧ (dealer after j.1 j.2 c).2.slot.val = 0 := fun j c k i r => by
    have t := after_dealer after j.1 j.2 r i
    exact ⟨t, by rw [t.slot]; exact i⟩
  have d := (after_loop (k := k) (fun x : ℕ × Sums => dealer after x.1 x.2) 10 (fun c => c.slot.val = 0) one z.1 u0 (e.room.mono (by omega))).1
  have f := all.trans d
  exact f.linked _

theorem after_blinded (h : Room c (k + 17)) (h0 : c.slot.val = 0) (whole count) {slots : ℕ} (hs : slots ≤ 16) : let b := blinded whole count slots c
    After c b.2 k ∧ b.1.2.length = slots ∧ ∀ s < 1 + slots, (nats (b.1.1 :: b.1.2))[s]! < wires b.2 ∧
      (node b.2.plan (nats (b.1.1 :: b.1.2))[s]!).slot.val = s := by
  obtain ⟨a, a1, a2, a3⟩ := after_drawn (k := k + 16) h .Blind .All whole count false
  unfold blinded
  dsimp only
  generalize drawn .Blind .All whole count false c = x at *
  generalize word (x.2.plan.regions.val.length - 1) = copy
  obtain ⟨⟨b1, b2⟩, b3⟩ := mapM_inv (fun s => apart .Blind whole count (word s) (some copy)) (List.range' 1 slots)
    (fun i l d => After x.2 d (k + 16 - i) ∧ ∀ s < i, (nats l)[s]! < wires d ∧ (node d.plan (nats l)[s]!).slot.val = s + 1) x.2
    ⟨.refl a.room, nofun⟩ fun i hi l d hl ⟨k1, k2⟩ => by
      have hi : i < slots := by simpa using hi
      obtain ⟨m, m1, m2, m3⟩ := after_apart (k := k + 16 - (i + 1)) (k1.room.mono (by omega)) .Blind whole count (word (List.range' 1 slots)[i])
        (some copy)
      refine ⟨k1.trans m, fun s hs => ?_⟩
      by_cases o : s < i
      · have e : (nats (l ++ [(apart .Blind whole count (word (List.range' 1 slots)[i]) (some copy) d).1]))[s]! = (nats l)[s]! := by
          simp [nats, List.getElem!_eq_getElem?_getD, List.getElem?_append_left, hl, o]
        rw [e, m.old _ (k2 s o).1]
        exact ⟨(k2 s o).1.trans_le m.le, (k2 s o).2⟩
      · obtain rfl : s = i := by omega
        have e : (nats (l ++ [(apart .Blind whole count (word (List.range' 1 slots)[s]) (some copy) d).1]))[s]! = wires d := by
          rw [← m3]; simp [nats, ← hl]
        rw [e, m2, word_val (by simp; omega)]
        exact ⟨by omega, by simp; omega⟩
  rw [List.length_range'] at b1 b2 b3
  generalize (List.range' 1 slots).mapM (fun s => apart .Blind whole count (word s) (some copy)) x.2 = y at *
  refine ⟨(a.trans b1).mono (by omega), b3, fun s hs => ?_⟩
  cases s with
  | zero =>
    have e : (nats (x.1 :: y.1))[0]! = wires c := by rw [← a3]; simp [nats]
    rw [e, b1.old _ (by omega), a2]
    refine ⟨by have := b1.le; omega, ?_⟩
    unfold slotOf; split
    · rfl
    · exact h0
  | succ s =>
    have e : (nats (x.1 :: y.1))[s + 1]! = (nats y.1)[s]! := by simp [nats]
    rw [e]
    exact b2 s (by omega)
theorem after_check (h : Room c (k + 2 ^ 10)) (h0 : c.slot.val = 0) (hv : Valid c.plan.terms) (small whole pack levels) :
    After c (check small whole pack levels c) k := by
  have hl := blocksIn_le c.plan small whole pack (if Binary small then levels else 0)
  have a := (after_loop (k := k + 100) (fun b : ℕ × ℕ => level whole b.1 b.2) 4 (fun c => c.slot.val = 0)
    (fun b c k i r => let t := (after_masked r (bare (word (c.plan.weighed.val + 1 + b.2)) .Kept whole (word (2 * b.1 - 2)) c.plan.parties.wide)
      .All 0#u32 rfl fun _ _ => ⟨i, rfl⟩).1; ⟨t, t.slot ▸ i⟩) (blocksIn c.plan small whole pack (if Binary small then levels else 0)).zipIdx h0 (h.mono (by simp; omega))).1
  simp only [check, checkWith]
  generalize blocksIn c.plan small whole pack (if Binary small then levels else 0) = blocks at hl a ⊢
  generalize blocks.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at a ⊢
  obtain ⟨last, e, b⟩ : ∃ last : Option (Wire × Place) × Program, (if blocks = [] then (none, places.2) else
      (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)) = last ∧ After c last.2 (k + 50) := by
    refine ⟨_, rfl, ?_⟩
    split
    · exact a.mono (by omega)
    · have d := (after_drawn (k := k + 52) (a.room.mono (by omega)) .Mask .All whole 1#usize false).1
      exact (a.trans d).trans (after_told d.room _ ⟨rfl, rfl, rfl⟩)
  rw [e]
  generalize (if blocks ≠ [] then 2 else if linesIn c.plan small ++ linesIn c.plan whole = [] then 0 else 1) = rows
  generalize (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  split
  · exact b.mono (by omega)
  generalize hS : (if rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val
    then c.plan.terms.slots.val - 1 else 0) = slots
  have s2 : slots ≤ 16 := by unfold Valid at hv; rw [← hS]; split <;> omega
  obtain ⟨d, d1, d2⟩ := after_blinded (k := k + 1) (b.room.mono (by omega)) (b.slot ▸ h0) whole (word (tested * (allTargets c.plan).length)) s2
  generalize blinded whole (word (tested * (allTargets c.plan).length)) slots last.2 = x at *
  have f := b.trans d
  have r := f.room
  refine ⟨?_, f.le, f.old, f.slot, f.fixed, f.ok, fun o p => ?_⟩
  · unfold Room wires at *
    dsimp only
    rw [snoc_val _ (by omega), List.length_append, List.length_singleton]
    omega
  · have q := f.put o p
    refine ⟨q.1, q.2, q.3, q.4, q.5, q.6, q.7, fun g hg => ?_⟩
    dsimp only at hg
    rw [snoc_val _ (by have := r.2.2.2.2.2; omega)] at hg
    rcases List.mem_append.1 hg with hg | hg
    · exact q.8 g hg
    · obtain rfl := List.mem_singleton.1 hg
      unfold BlindRule
      dsimp only
      rw [vec_val (by omega), d1]
      exact d2

theorem closed_put (h : Built c n) (ok : (closed c).refused = false) (ok' : c.refused = false) : Put (closed c).plan := by
  have R := h.sound.room
  have p := (h.put.2 ok').1
  have a : After (opening c) (linked (opening c)) (2 ^ 19) := by
    unfold linked
    split
    · exact after_link (c := opening c) (R.mono (by omega)) rfl
    · exact .refl (R.mono (by omega))
  have p0 : Put (opening c).plan := ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7, p.8⟩
  have s0 : (linked (opening c)).slot.val = 0 := by rw [a.slot]; rfl
  have v0 : Valid (linked (opening c)).plan.terms := by rw [a.fixed]; exact h.sound.terms
  unfold closed checked at *
  generalize linked (opening c) = d at *
  have b := after_check (c := weigh d) (k := 2 ^ 18) (a.room.mono (by omega)) s0 v0 .Bit .K 256 (levelsOf (weigh d))
  have b := b.trans (after_check (k := 2 ^ 17) (b.room.mono (by omega)) (b.slot ▸ s0) (b.fixed ▸ v0) .Residue .F 11 (levelsOf (weigh d)))
  have b := b.trans (after_check (k := 2 ^ 16) (b.room.mono (by omega)) (b.slot ▸ s0) (b.fixed ▸ v0) (.Z (bitsOf (weigh d)))
    (.L (bitsOf (weigh d))) 256 (levelsOf (weigh d)))
  have b := b.trans (after_check (k := 2 ^ 15) (b.room.mono (by omega)) (b.slot ▸ s0) (b.fixed ▸ v0) .P .Six 6 (levelsOf (weigh d)))
  have e := after_check (k := 0) (b.room.mono (by omega)) (b.slot ▸ s0) (b.fixed ▸ v0) .Large .Large6 1 (levelsOf (weigh d))
  have o1 := (settle_ok ok).1
  have o2 := weigh_ok (b.ok (e.ok o1))
  have p1 := a.put o2 p0
  have q := (b.trans e).put o1 ⟨p1.1, p1.2, p1.3, p1.4, p1.5, p1.6, p1.7, p1.8⟩
  exact ⟨q.1, q.2, q.3, q.4, q.5, q.6, q.7, q.8⟩

end Refine.SeedEngine.Batch.Build
