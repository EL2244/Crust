import Refine.GyreHelpedBatch.Witness.KeyEnd
import Refine.GyreHelpedBatch.Witness.KeyStreams
import Refine.GyreHelpedBatch.Main.IsPlan
/-! # A helper of setting B reaches its last message -/
noncomputable section
namespace Refine.GyreHelpedBatch.Witness.KeyEnd
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open Polynomial hiding ofFn
open gyre_helped hiding Ext
open List (ofFn)
open gyre_helped.wire (Abort)
open KeyJoin
set_option maxRecDepth 100000

section
variable [Wide] [Streams] {w : Member} {j : Fin w.c.M} {y : Party w.c}
variable (hj : j.val = w.me) (h0 : j.val = 0) (hh : w.c.h = 1) (hl : w.c.l = 1) (hN : w.c.N ≤ 64)
include hj h0 hh hl hN in
theorem ends_start6 (raw) (hn : w.c.parties = 6) (ht : GyreHelped.Small w.task) : Finishes w (w.start flat1 raw) := by
  have hm : w.me < w.c.M := hj ▸ j.2
  have m0 : w.me = 0 := hj ▸ h0
  obtain ⟨o₁, l₁, e₁, n₁, m₁⟩ : ∃ o l, (w.start flat1 raw).link.first flat1 flat = .ok (o, l) ∧ l.n = 6 ∧ l.me = 0 :=
    ⟨_, _, if_pos fun _ _ => rfl, hn, m0⟩
  obtain ⟨o₂, l₂, e₂, n₂, m₂⟩ : ∃ o l, l₁.second flat1 flat (List.replicate 15680 0) = .ok (o, l) ∧ l.n = 6 ∧ l.me = 0 :=
    ⟨_, _, if_pos ⟨by rw [n₁, List.length_replicate], fun _ _ => ⟨rfl, rfl⟩⟩, n₁, m₁⟩
  obtain ⟨k, e₃⟩ : ∃ k, l₂.third flat1 flat (List.replicate 8000 0) = .ok k := by
    have pe : l₂.peers = [1, 2, 3, 4, 5] := by rw [Linking.peers, n₂, m₂]; decide
    unfold Linking.third
    simp only []
    rw [if_neg (by rw [n₂, List.length_replicate]; decide), if_neg (not_not.2 ?_)]
    · exact ⟨_, if_pos fun _ _ => rfl⟩
    · intro p hp
      have lt : l₂.peers.idxOf p < 5 := by have := List.idxOf_lt_length_of_mem hp; rw [pe] at this ⊢; exact this
      rw [Linking.part, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
      show List.replicate 32 (0 : Fin 256) = ofFn (0 : Fin 32 → Fin 256)
      decide
  have s (n) (h : n < 2 ^ 20) : GyreHelped.Small (List.replicate n (0 : Fin 256)) := by unfold GyreHelped.Small; rw [List.length_replicate]; omega
  generalize List.replicate 15680 (0 : Fin 256) = b₂, s 15680 (by norm_num) = s₂ at e₂
  generalize List.replicate 8000 (0 : Fin 256) = b₃, s 8000 (by norm_num) = s₃ at e₃
  refine .of ht ?_
  rw [show (Party.round flat1 flat w (w.start flat1 raw) w.task).2 = { w.start flat1 raw with phase := .keys, link := l₁ } by
    unfold Party.round; simp only [show (w.start flat1 raw).phase = .start from rfl, if_true, e₁, Except.map]]
  refine .of s₂ ?_
  rw [show (Party.round flat1 flat w { w.start flat1 raw with phase := .keys, link := l₁ } b₂).2 =
    { w.start flat1 raw with phase := .ciphers, link := l₂ } by unfold Party.round; simp only [e₂, Except.map]]
  refine .of s₃ ?_
  rw [show (Party.round flat1 flat w { w.start flat1 raw with phase := .ciphers, link := l₂ } b₃).2 =
    { w.start flat1 raw with phase := .deals, link := l₂, lasting := k.1, runKey := k.2 } by
      unfold Party.round; simp only [e₃, Except.map, if_pos hm]]
  exact ends_deals hj h0 hh hl hN rfl rfl
end

theorem step_done {O K} {w : Member} {j : Fin w.c.M} (hj : j.val = w.me) (y : Party w.c) (b : Bytes)
    (h : (y.round O K w b).2.phase = .done) : y.phase = .done ∨ y.phase = .final := by
  have t := KeyJoin.turn (O := O) hj K y b
  generalize y.round O K w b = z at t h
  cases t with
  | same e hp => exact .inl h
  | fails e => cases h
  | early _ ph _ _ _ _ hph => rcases hph with rfl | rfl | rfl <;> cases h
  | deals => cases h
  | one r hp => exact absurd (hp.symm.trans h) (fun e => by cases e)
  | drawn r r₁ y' hp _ _ s => rcases spoken s with e | e <;> rw [e] at h <;> cases h
  | middle r y₁ y' hp e s =>
    rcases spoken s with e' | e'
    · rw [e'] at h
      exact absurd ((((toss_still (O := O) (j := j) y₁).1.1.trans ((hear_still e).1.trans hp))).symm.trans h) (fun e => by cases e)
    · rw [e'] at h; cases h
  | two r hp => exact absurd (hp.symm.trans h) (fun e => by cases e)
  | finish => cases h
  | ends hp => exact .inr hp
theorem via_final {O K} {w : Member} {j : Fin w.c.M} (hj : j.val = w.me) (bs : List Bytes) (y : Party w.c) (hy : y.phase ≠ .done)
    (h : (bs.foldl (fun y b => (y.round O K w b).2) y).phase = .done) :
    ∃ l : List Bytes, (l.foldl (fun y b => (y.round O K w b).2) y).phase = .final := by
  induction bs generalizing y with
  | nil => exact absurd h hy
  | cons b bs ih =>
    by_cases c : (y.round O K w b).2.phase = .done
    · exact ⟨[], (step_done hj y b c).resolve_left hy⟩
    · obtain ⟨l, hl⟩ := ih _ c h
      exact ⟨b :: l, hl⟩

def six : Member := ⟨⟨3, 2, 3, 1, 1, 1, false⟩, by simp [Committee.Valid], 0, by decide, List.replicate 32 0, keyOf, List.replicate 64 0, List.replicate 32 0⟩
/-- **The last message.** Its premises hold together, at 2 of 3 with three helpers in setting B, under oracles whose streams give 1. -/
theorem last_met [wd : Wide] : ∃ (l : List Bytes) (ω : Table (six.c.setup ∅ ∅ 1 1 0 (2 ^ 60)) lock) (x : Proc (six.c.setup ∅ ∅ 1 1 0 (2 ^ 60)) 1)
    (j : Fin six.c.M) (o : Key.Held Fq six.c.N 284 11), let y := six.after flat1 flat 0 l
    j.val = six.me ∧ x.party = .inl j ∧ six.c.shared = false ∧ y.phase = .final ∧ y.Planned flat1 six j o ∧
    (∀ i : Fin six.c.N, ∀ u ∈ [Deal.Use.mask, .maskPad], ∀ v < six.c.handed,
      x.maskStreams ω i (Deal.place u v) = weigh six.c.N (fun n => y.stream flat1 six six.me (six.c.M + i) (Deal.place u n)) v) ∧
    ∀ a b n, y.stream flat1 six a b n = 1 := by
  obtain ⟨X, hX⟩ := any_outside wd flat1 flat 0
  let j : Fin six.c.M := ⟨0, by decide⟩
  obtain ⟨bs, -, h2⟩ := ends_start6 (w := six) (j := j) rfl rfl rfl rfl (by decide) 0 rfl (by simp [six, GyreHelped.Small])
  obtain ⟨l, hl⟩ := via_final (j := j) rfl bs _ (fun e => by cases e) h2
  obtain ⟨o, ho, -⟩ := isPlan flat1 flat 0 six l j rfl (.inl hl)
  obtain ⟨ω, x, a, -, -, d⟩ := streams_met flat1 six (six.after flat1 flat 0 l) j
  exact ⟨l, ω, x, j, o, rfl, a, rfl, hl, ho, d, fun _ _ _ => rfl⟩
end Refine.GyreHelpedBatch.Witness.KeyEnd
