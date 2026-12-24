import LargeTables.Proof.Join.Blank.Pass.First.Bits

/-! # The outputs of a first batch, from their values -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {X : F.Rules}

theorem fill_mul {H σ : Type} (k : Ring H σ) (U : Finset σ) (B : Finset H) (c : k.P) (m : σ → k.P) (y : H → k.P) (j : H) :
    c * k.fill U B m y j = k.fill U B (fun s => c * m s) (fun l => c * y l) j := by
  simp only [Ring.fill, lagrange, mul_sum]
  exact sum_congr rfl fun u _ => by cases u <;> simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc]
/-- The element with 1 in the lane of D_i. -/
def laneOf (F : Frame p) (i : Bool) : F.long.P := F.long.inn (Pi.single (F.lane (F.maskLane i) .long) 1)
/-- The value of the wire of D₁ and D₂. -/
def summed (W : F.setting.Vals) : F.long.P :=
  W.1 .long .masks F.base + laneOf F false * W.1 .long (.gram 0) F.base + laneOf F true * W.1 .long .squares F.base

section
variable (ok : Setup F X C C') {L : F.Layout} {f : F.setting.Func} {g : F.Dg} {W : F.setting.Vals} {y : F.setting.Vectors}
  (h : f.made g = some ((F.firstBatch.program L).outs C' W y))
include ok h
theorem list_e (j t) : (firstList (f.outs j g)).e t = F.long.fill univ C' (W.1 .long (.packed t) + W.1 .long (.r t)) (y .long (.packed t) + y .long (.r t)) j := by
  have u : (F.shape .long .laned).used = univ := (ok.frame.shapes .long .laned).1
  have a := point_outs h (ρ := .long) (x := .packed t) ⟨_, rfl, rfl⟩ j
  have b := point_outs h (ρ := .long) (x := .r t) ⟨_, rfl, rfl⟩ j
  rw [show ((F.firstBatch.program L).shape .long (.packed t)).used = univ from u] at a
  rw [show ((F.firstBatch.program L).shape .long (.r t)).used = univ from u] at b
  rw [firstList]; dsimp only; rw [a, b]
  exact (Ring.fill_add (k := F.long.toRing) ..).symm
theorem list_d (j) : (firstList (f.outs j g)).d = F.long.fill {F.base} C' (fun _ => summed W)
    (fun l => y .long .masks l + laneOf F false * y .long (.gram 0) l + laneOf F true * y .long .squares l) j := by
  have a := point_outs h (ρ := .long) (x := .masks) ⟨_, rfl, rfl⟩ j
  have b := point_outs h (ρ := .long) (x := .gram 0) ⟨_, rfl, rfl⟩ j
  have c := point_outs h (ρ := .long) (x := .squares) ⟨_, rfl, rfl⟩ j
  rw [show ((F.firstBatch.program L).shape .long .masks).used = {F.base} from (ok.frame.shapes .long .lanes).1] at a
  rw [show ((F.firstBatch.program L).shape .long (.gram 0)).used = {F.base} from (ok.frame.shapes .long .one).1] at b
  rw [show ((F.firstBatch.program L).shape .long .squares).used = {F.base} from (ok.frame.shapes .long .one).1] at c
  rw [firstList]; dsimp only; rw [a, b, c]
  erw [fill_mul F.long.toRing, fill_mul F.long.toRing, ← Ring.fill_add, ← Ring.fill_add]
  exact congrFun (Ring.fill_congr (fun s hs => by rw [mem_singleton.1 hs]; rfl) fun _ _ => rfl) j
theorem opened_number (i : Bool) : (trueOpened f g).number i = (F.long.out (summed W) (F.lane (F.maskLane i) .long)).val := by
  obtain ⟨m, e, hm⟩ := Ring.has_fill (k := F.long.toRing) {F.base} C' (fun _ => summed W)
    (fun l => y .long .masks l + laneOf F false * y .long (.gram 0) l + laneOf F true * y .long .squares l) univ
  have c : #(F.shown p.f) = p.f + 1 := ok.frame.engine.shown.1
  have := hm.extend (subset_univ (F.shown p.f)) (by rw [c, ok.sets.2, card_singleton]; omega) F.base
  rw [e _ (mem_singleton_self _)] at this
  simp only [trueOpened, opened, Opened.number, Entries.at, list_d ok h, Sum.elim_inr]
  exact congrArg (fun z => (F.long.out z _).val) this
theorem list_seed (j t) : (thirdList (f.outs j g)).seed t = F.bits.fill {F.base} C' (W.1 .bit (.seed t)) (y .bit (.seed t)) j := by
  have a := point_outs h (ρ := .bit) (x := .seed t) ⟨_, rfl, rfl⟩ j
  rwa [show ((F.firstBatch.program L).shape .bit (.seed t)).used = {F.base} from (ok.frame.shapes .bit .whole).1] at a
theorem slots_laned {ρ x} (ho : (F.firstBatch.program L).output ρ x) {hs} (e : (F.firstBatch.program L).shape ρ x = F.shape ρ hs) (hh : hs = .laned ∨ hs = .plain) (a) :
    slotsAt f g ρ x a = W.1 ρ x a :=
  slotsAt_outs ok h ho (by rw [e, (ok.frame.shapes ρ hs).1]; rcases hh with rfl | rfl <;> exact mem_univ _)
theorem maskIn_eq {t : Bits F} (hb : ∀ k a, W.1 .bit (.maskBit k) a = F.bits.inn (t .long (.mask k) a)) (a) : maskIn f g a = numberAt t a := by
  simp only [maskIn, numberAt, slots_laned ok h (ρ := .bit) (x := .maskBit _) ⟨_, rfl, rfl⟩ rfl (.inl rfl), hb, Ring.out_inn]
end

/-- Firsts and Rows from values. -/
theorem firsts_of (ok : Setup F X C C') {L : F.Layout} {f f' : F.setting.Func} {g : F.Dg} {W W' : F.setting.Vals} {y} {s : Pair} {μ b : Sums} {t t' : Bits F}
    (h : f.made g = some ((F.firstBatch.program L).outs C' W y)) (h' : f'.made g = some ((F.firstBatch.program L).outs C' W' y))
    (e : ∀ k, W.1 .long (.packed k) + W.1 .long (.r k) = W'.1 .long (.packed k) + W'.1 .long (.r k)) (d : summed W = summed W')
    (seed : ∀ k, W.1 .bit (.seed k) = W'.1 .bit (.seed k))
    (r : ∀ k l a, F.toQ (W'.1 .res (.r k l) a) = F.toQ (W.1 .res (.r k l) a) + lifted s (k, a, l))
    (hb : ∀ k a, W.1 .bit (.maskBit k) a = F.bits.inn (t .long (.mask k) a)) (hb' : ∀ k a, W'.1 .bit (.maskBit k) a = F.bits.inn (t' .long (.mask k) a))
    (n : ∀ i, (F.long.out (summed W') (F.lane (F.maskLane i) .long)).val = numberAt t' (F.maskAt i))
    (n' : ∀ i, (numberAt t' (F.maskAt i) : ℤ) = (numberAt t (F.maskAt i) + tested s i) % 2 ^ 64)
    (q : ∀ k a, W.1 .long (.equal k) a = (coefficient s k + 4 : ℤ) ∧ W'.1 .long (.equal k) a = 0)
    (m : ∀ k a, W.1 .long (.m k) a - μ k = W'.1 .long (.m k) a - b k ∧ F.toQ (W.1 .res (.m k) a) - μ k = F.toQ (W'.1 .res (.m k) a) - b k) :
    Firsts s f f' g ∧ Rows μ b f f' g := by
  refine ⟨⟨fun j => ?_, fun j => ?_, fun k l a => ?_, fun k a => ?_, fun i => ?_, fun k a => ?_⟩, fun k a => ?_⟩
  · have a : (firstList (f.outs j g)).e = (firstList (f'.outs j g)).e := funext fun k => by rw [list_e ok h, list_e ok h', e]
    have c : (firstList (f.outs j g)).d = (firstList (f'.outs j g)).d := by rw [list_d ok h, list_d ok h', d]
    simp only [firstList] at a c ⊢
    rw [a, c]
  · have a : (thirdList (f.outs j g)).seed = (thirdList (f'.outs j g)).seed := funext fun k => by rw [list_seed ok h, list_seed ok h', seed]
    simp only [thirdList] at a ⊢
    rw [a]
  · rw [slots_laned ok h ⟨_, rfl, rfl⟩ rfl (.inl rfl), slots_laned ok h' ⟨_, rfl, rfl⟩ rfl (.inl rfl), r]
  · rw [slots_laned ok h ⟨_, rfl, rfl⟩ rfl (.inl rfl), slots_laned ok h' ⟨_, rfl, rfl⟩ rfl (.inl rfl)]
    exact ⟨⟨_, hb k a⟩, _, hb' k a⟩
  · rw [maskIn_eq ok h hb, maskIn_eq ok h' hb', opened_number ok h, d, n]
    exact ⟨rfl, (n' i).symm⟩
  · rw [slots_laned ok h ⟨_, rfl, rfl⟩ rfl (.inr rfl), slots_laned ok h' ⟨_, rfl, rfl⟩ rfl (.inr rfl)]
    exact q k a
  · rw [slots_laned ok h (ρ := .long) ⟨_, rfl, rfl⟩ rfl (.inr rfl), slots_laned ok h' (ρ := .long) ⟨_, rfl, rfl⟩ rfl (.inr rfl),
      slots_laned ok h (ρ := .res) ⟨_, rfl, rfl⟩ rfl (.inr rfl), slots_laned ok h' (ρ := .res) ⟨_, rfl, rfl⟩ rfl (.inr rfl)]
    exact m k a

end LargeTables.Run.Blank
