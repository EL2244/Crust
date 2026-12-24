import Refine.Yedoma.Proof.Deal.BuiltLines
import Refine.Yedoma.Proof.Deal.BuiltOpen
import Refine.Yedoma.Proof.Builder.Clear
/-! # The words of lines, and the claim on the steps that build -/
namespace Refine.Yedoma.Deal
open Aeneas Aeneas.Std Rust yedoma Builder
open _root_.seed_engine.program (Wire)

theorem Dealt.fits {D : Dealing} {n : Net} (h : Dealt D n) {i j b a} (hi : i < D.entries.length) (e : D.entries[i]!.owner = .dealer j b a) :
    b < D.bins.length ∧ a + D.entries[i]!.count ≤ D.bins[b]!.count ∧ D.entries[i]!.long = D.bins[b]!.long ∧
      D.entries[i]!.late = D.bins[b]!.late := by
  obtain ⟨hb, k, e1, rfl⟩ := (h.entries i hi).2.2.2.2.2 j b a e
  obtain ⟨-, -, a3, -, a5⟩ := h.bins b hb
  obtain ⟨hk, e2⟩ := List.getElem?_eq_some_iff.1 e1
  refine ⟨hb, ?_, (a5 i (List.mem_of_getElem? e1)).2.1, (a5 i (List.mem_of_getElem? e1)).2.2.1⟩
  have : D.before D.bins[b]! (k + 1) ≤ D.before D.bins[b]! D.bins[b]!.entries.length :=
    ((List.take_sublist_take_left hk).map _).sum_le_sum (by simp)
  rw [a3]
  simpa only [Dealing.before, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, e2, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] using this

/-- A digit on a run lies in a vector of bits that stands. -/
theorem part_some {D : Dealing} {n : Net} (h : Dealt D n) {x : Lanes} {d r} (hx : x.1 < D.entries.length)
    (hc : x.2.1 + x.2.2 ≤ D.entries[x.1]!.count) (hd : d < width D.entries[x.1]!.long) (o : Opened D n D.entries[x.1]!.late r) :
    ∃ y, D.part d x = some y ∧ y.2.2 = x.2.2 ∧ ∃ c, n.Bits y.1 c ∧ y.2.1 + y.2.2 ≤ c := by
  have small := h.small.2.2.1
  have e := o.2.1 _ (get_mem hx) rfl
  have e0 : D.entries[x.1]? = some D.entries[x.1]! := by simp [hx]
  cases c : D.entries[x.1]!.owner with
  | outside U =>
    simp only [c] at e
    have hd : d < D.entries[x.1]!.bits.length := e.2.1 ▸ hd
    obtain ⟨⟨y, hy, b1, b2, b3, -⟩, b4⟩ := e.2.2 _ (List.getElem_mem hd)
    refine ⟨(D.entries[x.1]!.bits[d], x.2), ?_, rfl, _, ⟨y, hy, b1, b2, (Dealt.entry_le D hx).trans_lt small, b3 ▸ b4⟩, hc⟩
    simp only [Dealing.part, e0, Option.bind_eq_bind, Option.bind_some, c, List.getElem?_eq_getElem hd]
    rfl
  | dealer j b a =>
    obtain ⟨a1, a2, a3, a4⟩ := h.fits hx c
    obtain ⟨b1, b2, b3⟩ := o.2.2 _ (get_mem a1) a4.symm
    have hd : d < D.bins[b]!.inputs.length := by rw [b1, ← a3]; exact hd
    obtain ⟨y, hy, c1, c2, c3, -⟩ := b3 _ (List.getElem_mem hd)
    have := h.bin_le a1
    have e1 : D.bins[b]? = some D.bins[b]! := by simp [a1]
    refine ⟨(D.bins[b]!.inputs[d], a + x.2.1, x.2.2), ?_, rfl, _, ⟨y, hy, c1, c2, by omega, c3 ▸ b2⟩, by simp only; omega⟩
    simp only [Dealing.part, e0, Option.bind_eq_bind, Option.bind_some, c, if_pos (show a + x.2.1 < lanes by omega), e1,
      List.getElem?_eq_getElem hd]
    rfl

theorem mapM_some {α β : Type} {f : α → Option β} {R : α → β → Prop} {l : List α} (h : ∀ x ∈ l, ∃ y, f x = some y ∧ R x y) :
    l.mapM f = some (l.filterMap f) ∧ List.Forall₂ R l (l.filterMap f) := by
  induction l with
  | nil => exact ⟨rfl, .nil⟩
  | cons x l ih =>
    obtain ⟨y, e, r⟩ := h x (by simp)
    obtain ⟨a, b⟩ := ih fun z hz => h z (by simp [hz])
    simp only [List.mapM_cons, e, a, List.filterMap_cons]
    exact ⟨rfl, .cons r b⟩

variable [X : Engine] {E : Sight} {V : Values} {u : Built} {D : Dealing} (B : Builds E) (C : Clear Builder.gates (reading E V))
include B C
theorem gives_digit {w : List Lanes} {d c} (h : Dealt D u.net) (hw : w.length < lanes ∧ (w.map (·.2.2)).sum = c ∧ c < lanes)
    (hx : ∀ x ∈ w, x.1 < D.entries.length ∧ x.2.1 + x.2.2 ≤ D.entries[x.1]!.count ∧ d < width D.entries[x.1]!.long ∧
      ∃ r, Opened D u.net D.entries[x.1]!.late r) :
    (reading E V).Gives 64 u (D.digit w d) fun a u' => (reading E V).Is u' a c (joined V.bit (w.filterMap (D.part d))) := by
  obtain ⟨e, all⟩ := mapM_some fun x m => have ⟨a, b, c, _, o⟩ := hx x m; part_some h a b c o
  have sum : ((w.filterMap (D.part d)).map (·.2.2)).sum = c := by
    rw [← hw.2.1]
    clear e hx hw
    generalize w.filterMap (D.part d) = m at all
    induction all with
    | nil => rfl
    | cons a _ ih => simp [a.1, ih]
  have each : ∀ y ∈ w.filterMap (D.part d), ∃ n, (reading E V).Has u y.1 n ∧ y.2.1 + y.2.2 ≤ n := fun y hy =>
    have ⟨_, _, a⟩ := pairs_mem all hy; a.2
  have long := all.length_eq
  have whole := sum ▸ C.concat u _ (long ▸ hw.1) (sum ▸ hw.2.2) each
  unfold Dealing.digit
  rw [e]
  generalize w.filterMap (D.part d) = parts at *
  show (reading E V).Gives 64 u (match parts with
    | [x] => do if x.2.2 = (← on (Build.count x.1)) then pure x.1 else on (Build.concat [x])
    | _ => on (Build.concat parts)) _
  split
  · next x =>
    obtain ⟨n, ⟨y, hy, a1, a2, a3, a4⟩, le⟩ := each x (by simp)
    refine C.bind (k₁ := 0) (gives_count B hy (a2 ▸ a3)) (by omega) fun k u' _ ⟨k1, k2⟩ => ?_
    subst k2
    split
    · next c' =>
      have : x.2.2 = c := by simpa using sum
      exact C.pure ⟨⟨y, hy, a1, by omega, hw.2.2, a4⟩, fun _ l hl => by simp [joined, show l < x.2.2 by omega, show x.2.1 = 0 by omega]; rfl⟩
    · exact whole
  · exact whole

theorem gives_words {L : Lines} (h : Dealt D u.net) (hL : Covers D L)
    (ho : ∀ w ∈ L.words, ∀ x ∈ w, ∃ r, Opened D u.net D.entries[x.1]!.late r) :
    (reading E V).Gives (2 ^ 13) u (D.words L) fun words u' => (reading E V).Words u' D.code L.count (width L.long) words ∧
      ∀ w < words.length, ∀ d < width L.long, (reading E V).Each u' L.count fun l =>
        (reading E V).row words[w]! l d = joined V.bit (L.words[w]!.filterMap (D.part d)) l := by
  have f := known_facts h.sets.1
  have wl := built_width_le L.long
  refine (C.mapM (k := 23 * 64) (fun i (m : List Wire) u' => m.length = width L.long ∧ ∀ d (hd : d < m.length),
      (reading E V).Is u' m[d] L.count (joined V.bit (L.words[i]!.filterMap (D.part d))))
    (fun _ _ _ _ _ l a => ⟨a.1, fun d hd => l.is (a.2 d hd)⟩) fun i hi u1 l1 => ?_).mono (by rw [hL.2.1]; omega) ?_
  · obtain ⟨a1, a2, a3⟩ := hL.2.2.2 _ (List.getElem_mem hi)
    rw [getElem!_pos L.words i hi]
    refine (C.mapM (k := 64) (fun d a u' => (reading E V).Is u' a L.count (joined V.bit (L.words[i].filterMap (D.part d))))
      (fun _ _ _ _ _ l a => l.is a) fun d hd u2 l2 => ?_).mono (by simp; omega) fun m _ _ a => ⟨by simpa using a, rfl⟩
    rw [List.getElem_range]
    refine gives_digit B C ((h.later l1).later l2) ⟨a1, a2, hL.2.2.1⟩ fun x hx => ⟨(a3 x hx).1, (a3 x hx).2.2, ?_, ?_⟩
    · rw [(a3 x hx).2.1]; simpa using hd
    · obtain ⟨r, o⟩ := ho _ (List.getElem_mem hi) x hx
      exact ⟨r, o.within ((later_within l1).trans (later_within l2))⟩
  · rintro words u' - ⟨a1, a2⟩
    refine ⟨⟨⟨h.sets.1, hL.1 ▸ Nat.dvd_mul_left .., a1.trans hL.2.1, fun x hx => ?_⟩, fun w hw d hd g l hl => ?_⟩, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      refine ⟨(a2 i hi).1, fun v hv => ?_⟩
      obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem hv
      exact ((a2 i hi).2 d hd).1
    · have hd' : d < words[w].length := (a2 w hw).1 ▸ hd
      rw [getElem!_pos words w hw]
      simp only [Reading.row, List.getElem?_eq_getElem hd']
      exact ((a2 w hw).2 d hd').2 g l hl
end Refine.Yedoma.Deal

open Refine.Yedoma.Deal in
theorem Refine.Yedoma.Proof.dealBuilt : DealBuilt := fun _ _ B _ =>
  ⟨fun _ k s n => ⟨⟨k, s.sets.1, s.sets.2.1, n⟩, ⟨le_rfl, Nat.zero_le _, by show 0 < lanes; decide, fun _ => Nat.zero_le _⟩, nofun, nofun⟩,
    fun _ h => ⟨fun _ _ _ _ a b c d e => gives_lines B (builderClear' B) h (fun l => by cases l <;> assumption) c d e,
      fun _ _ a b c d => Deal.gives_open B (builderClear' B) h a b c d, fun _ a b => gives_words B (builderClear' B) h a b⟩⟩
