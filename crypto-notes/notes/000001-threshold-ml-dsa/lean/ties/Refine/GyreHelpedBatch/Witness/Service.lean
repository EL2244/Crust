import Refine.GyreHelpedBatch.Proof.ServicePair
import GyreHelped.Links.Statement.Real
/-! # The premises on the link service can be met -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Rust Classical Finset Common Common.Channels Refine.GyreHelped _root_.GyreHelped.Links
open gyre_helped.wire (Abort)
open List (ofFn)
namespace Witness
open Service

/-- For any oracles, KEM and numbered net, a party whose private seed has 32 bytes stands in some scene, with the true keys of all. -/
theorem some_scene (O : Oracles) (K : Kem) (N : Net) (S : ℕ) (num : N.P → ℕ) (r : N.R) (σ : Fin S) (a : N.P) (y : Linking)
    (order : StrictMonoOn num N.members ∧ N.members.image num = range y.n) (me : a ∈ N.members ∧ num a = y.me)
    (seed : (y.lasting y.me).length = 32) :
    ∃ w : Scene K.capsule N S, w.num = num ∧ w.Reads O ∧ w.Is O r σ a y ∧ ∀ p, w.pub (none, p) = y.keys (num p) := by
  let ora : (x : Net.Raw N K.capsule) → x.Out
    | .pair fresh _ a b s t => keyOf (ofFn (O.short (label (if fresh then "run" else "pair"))
        [y.run, le 4 (num a), le 4 (num b), keyBytes s, keyBytes t]))
    | .link k _ a b e e' c => keyOf (ofFn (O.short (label "link") [keyBytes k, y.run, le 4 (num a), le 4 (num b), e, e', c]))
    | .use .. => default
    | .tag .. => 0
    | .nonce .. => 0
  let keys : N.Pair S → Bytes × Bytes
    | (none, p) => (y.keys (num p), y.own)
    | (some _, _) => (K.key y.fresh, y.fresh)
  exact ⟨⟨num, fun _ => y.run, ora, ⟨keys, fun _ => ([], 0), 0⟩, fun _ _ =>
      (keyOf (y.lasting y.me), keyOf (ofFn (O.short (label "run-self") [y.run, y.own])))⟩, rfl,
    ⟨fun _ _ _ _ _ _ => keyBytes_keyOf List.length_ofFn, fun _ _ _ _ _ _ _ => keyBytes_keyOf List.length_ofFn⟩,
    ⟨order, ⟨me.1, me.2, rfl⟩, ⟨rfl, rfl⟩, keyBytes_keyOf seed, keyBytes_keyOf List.length_ofFn⟩, fun _ => rfl⟩

open _root_.GyreHelped in
/-- The members of the engine's net are numbered as the crate numbers its parties: `N` of them in setting A, and else `M + N`. -/
theorem engine_numbered (p : Engine.Setup) (L : Layer.LockField) (hp : p.Ok) : let num : (net p L).P → ℕ := Fin.val
    StrictMonoOn num (net p L).members ∧ (net p L).members.image num = range (if p.settingA then p.N else p.M + p.N) := by
  refine ⟨fun _ _ _ _ h => h, ?_⟩
  have same := fun h => (hp.2.2.2.2.2.2.2.2.1 h).1
  have helper (a : Fin p.M) : (party (.inl a : Engine.Role p)).val = a := rfl
  have holder (j : Fin p.N) : (party (.inr j : Engine.Role p)).val = if p.settingA then j.val else p.M + j := by
    show (finSumFinEquiv (Engine.keyDealer j)).val = _
    unfold Engine.keyDealer
    split_ifs with g h h
    · rfl
    · exact absurd g.1 h
    · exact absurd ⟨h, by rw [same h]; exact j.2⟩ g
    · rfl
  show Finset.image Fin.val (univ.image (party (p := p))) = _
  rw [image_image]
  ext i
  rw [mem_image, mem_range]
  constructor
  · rintro ⟨a | j, -, rfl⟩
    · have := a.2
      rw [Function.comp, helper]
      split_ifs with h
      · exact same h ▸ a.2
      · omega
    · have := j.2
      rw [Function.comp, holder]
      split_ifs <;> omega
  · intro hi
    by_cases lt : i < p.M
    · exact ⟨.inl ⟨i, lt⟩, mem_univ _, rfl⟩
    · split_ifs at hi with h
      · exact absurd (same h ▸ hi) lt
      · refine ⟨.inr ⟨i - p.M, by omega⟩, mem_univ _, ?_⟩
        rw [Function.comp, holder, if_neg h]
        simp only
        omega

/-- A correct KEM with one ciphertext and one secret. -/
def flat : Kem := ⟨fun _ => List.replicate 1568 0, fun _ _ => some (List.replicate 1568 0, List.replicate 32 0),
  fun _ _ => some (List.replicate 32 0), fun _ => List.length_replicate, fun _ _ _ h => by cases h; exact List.length_replicate,
  fun _ _ _ h => by cases h; exact List.length_replicate, fun _ _ _ h => by cases h; exact List.length_replicate⟩
theorem flat_correct : flat.Correct := fun _ _ _ h => by cases h; rfl
/-- Party `me` of two, and oracles of zeros. -/
def partyOf (me : ℕ) : Linking :=
  ⟨2, me, [], fun _ => List.replicate 1568 0, [], [], [], fun _ => [], fun _ => [], fun _ => [], fun _ => List.replicate 32 0⟩
def blank : Oracles := ⟨0, 0, 0⟩
theorem part_same {y : Linking} {p : ℕ} (h : y.peers = [p]) (c : Fin 256) (w a n : ℕ) (le : a + n ≤ w) :
    y.part (List.replicate w c) w a n p = List.replicate n c := by
  rw [Linking.part, h, List.idxOf_cons_self, List.drop_replicate, List.take_replicate, min_eq_left (by omega)]
theorem zero_linked {me p : ℕ} (h : (partyOf me).peers = [p]) : ∃ u : Linkage blank flat (partyOf me), u.m₂ = List.replicate 3136 0 ∧
    u.m₃ = List.replicate 1600 0 ∧ u.y₂.third blank flat (List.replicate 1600 1) = .error .Echo := by
  have one (y : Linking) : ∃ o y', y.first blank flat = .ok (o, y') ∧ y'.n = y.n ∧ y'.peers = y.peers := by
    unfold Linking.first
    simp only []
    rw [if_pos]
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact fun _ _ => rfl
  have two (y : Linking) (m : Bytes) (h : m.length = (y.n - 1) * 3136) :
      ∃ o y', y.second blank flat m = .ok (o, y') ∧ y'.n = y.n ∧ y'.peers = y.peers := by
    unfold Linking.second
    simp only []
    rw [if_pos]
    · exact ⟨_, _, rfl, rfl, rfl⟩
    · exact ⟨h, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨o₁, y₁, e₁, n₁, p₁⟩ := one (partyOf me)
  obtain ⟨o₂, y₂, e₂, n₂, p₂⟩ := two y₁ (List.replicate 3136 0) (List.length_replicate.trans (by rw [n₁, show (partyOf me).n = 2 from rfl]))
  have n : y₂.n = 2 := n₂.trans n₁
  have peers : y₂.peers = [p] := p₂.trans (p₁.trans h)
  have tag (c : Fin 256) : (∀ p ∈ y₂.peers, y₂.part (List.replicate 1600 c) 1600 1568 32 p = y₂.mac blank (y₂.lasting p) p y₂.me
      (y₂.freshKey p) (y₂.freshKey y₂.me) (y₂.part (List.replicate 1600 c) 1600 0 1568 p)) ↔
      List.replicate 32 c = ofFn (0 : Fin 32 → Fin 256) := by
    rw [peers, List.forall_mem_singleton, part_same peers c 1600 1568 32 le_rfl]
    rfl
  have len (c : Fin 256) : ¬ (List.replicate 1600 c).length ≠ (y₂.n - 1) * 1600 := by rw [n, List.length_replicate]; decide
  have three : ∃ keys, y₂.third blank flat (List.replicate 1600 0) = .ok keys := by
    unfold Linking.third
    simp only []
    rw [if_neg (len 0), if_neg (not_not.2 ((tag 0).2 (by decide))), if_pos]
    · exact ⟨_, rfl⟩
    · exact fun _ _ => rfl
  obtain ⟨keys, e₃⟩ := three
  refine ⟨⟨o₁, o₂, _, _, y₁, y₂, keys, e₁, e₂, e₃⟩, rfl, rfl, ?_⟩
  unfold Linking.third
  simp only []
  rw [if_neg (len 1), if_pos (mt (tag 1).1 (by decide))]
/-- Under a correct KEM, two parties answer all three steps and hear each other, and one refuses step 3 on a false MAC. -/
theorem links_pass : ∃ (O : Oracles) (K : Kem) (y y' : Linking) (u : Linkage O K y) (u' : Linkage O K y'), K.Correct ∧ u.Heard O u' ∧
    u'.Heard O u ∧ (y.lasting y.me).length = 32 ∧ ∃ m, u.y₂.third O K m = .error .Echo := by
  have heard {a b : ℕ} (h : (partyOf a).peers = [b]) (h' : (partyOf b).peers = [a]) (u : Linkage blank flat (partyOf a))
      (u' : Linkage blank flat (partyOf b)) (e₂ : u.m₂ = List.replicate 3136 0) (e₃ : u.m₃ = List.replicate 1600 0) : u.Heard blank u' := by
    obtain ⟨-, -, k, c, c', -⟩ := linked u' (p := a) (by rw [h']; exact List.mem_singleton.2 rfl)
    refine ⟨⟨by rw [h]; exact List.mem_singleton.2 rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
    · rw [e₂, k]; exact part_same h _ _ _ _ (by decide)
    · rw [e₂]; exact (part_same h _ _ _ _ (by decide)).trans c.symm
    · rw [e₃]; exact (part_same h _ _ _ _ (by decide)).trans c'.symm
  obtain ⟨u, a₂, a₃, bad⟩ := zero_linked (me := 0) (p := 1) rfl
  obtain ⟨u', b₂, b₃, -⟩ := zero_linked (me := 1) (p := 0) rfl
  exact ⟨_, _, _, _, u, u', flat_correct, heard rfl rfl u u' a₂ a₃, heard rfl rfl u' u b₂ b₃, List.length_replicate, _, bad⟩
end Witness
end Refine.GyreHelpedBatch
