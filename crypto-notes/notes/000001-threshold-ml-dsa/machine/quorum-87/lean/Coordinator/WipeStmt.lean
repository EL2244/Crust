import Moulin.Fits
/-! Erasure in phases, on the bytes of a ready store whose process lives. -/
namespace Threshold.Moulin.Out
open Lang Spec E2E
/-- The entry of phase number q: if it is open, its turn, items, nonces and kits. -/
def entryOn (y : Store) (q : Nat) : Option (Nat × List Nat × Bytes × Bytes) :=
  let b := (y.1.getD · 0); let e := 18432 + 256 * b (18560 + q); let n := b (e + 2)
  if b (18560 + q) = 0 ∨ b (e + 1) = 1 then none else some (b e, codesOf (cut y.1 (e + 8) (2 * n + 2)), cut y.1 (e + 24) n, cut y.1 (e + 28) n)
/-- Zeros in shares, nonces, kits and late coins stay at all calls of phases. e is the entry of the phase in the call, with n nonces. An answered
reply 2 erases late coin and kits. free changes nothing (then no phase ends in the specification), or erases all, as it does if the process ends,
or ends the phase: then it erases late coin and kits unless reply 2 was answered, and u and the first part of y of each nonce but those after the
challenge whose next item is unused. Without an open entry, phase and free change and answer nothing, and first, step, close and handed never do.
An answered request opens its entry at turn 1. While the process lives, the store stays ready, nothing else opens an entry, and an open one
keeps its values, reaches turn 3 by an answered reply 2 only, and is closed by its free only, at least by an answered one. -/
def Wipes (code : Entry → Lang.Proc) : Prop := ∃ Rep, Refines code fits Rep ∧ ∀ W h O o Q (s : Store) inp msg, Tied O o → let U := setup W h
  Rep W U o (some Q) s → s.1.head? = some 4 → Q.dead = false → IsBytes inp → IsBytes msg →
  let b := (s.1.getD · 0); let p := inp.headD 0; let g := inp.getD 1 0; let e := 18432 + 256 * b (18560 + p); let n := b (e + 2)
  let run := fun a : Entry => marks O (code a) [s.1, s.2, inp, msg, [], []]; let now := fun a => (stored (run a)).getD s; let z := now .free
  let nil := fun (z : Store) x l => Zero z.2 x (x + l); let said := fun a => replies (run a) ≠ [([], [])]; let I := codesOf (inp.drop 32)
  let burnt := fun z => nil z (1922472 + 80 * p) 80 ∧ ∀ k, k < n → nil z (1765032 + 1968 * b (e + 28 + k)) 1968
  ((∀ a ∈ [Entry.begin, .assist, .phase, .free], ∀ x, x < 1924392 → nil s x 1 → nil (now a) x 1) ∧
  (g = 2 → said .phase → burnt (now .phase)) ∧ ((call o U Q .free inp msg).2.1.dead = true → nil z 0 z.2.length) ∧
  (z = s ∨ nil z 0 z.2.length ∨ z.1[e + 1]? = some 1 ∧ (burnt z ∨ b e = 3) ∧ ∀ k, k < n →
    nil z (155304 + 35904 * b (e + 24 + k)) 2048 ∧ nil z (1273512 + 15360 * b (e + 24 + k)) 7168 ∨
      let c := b (e + 8 + 2 * k) + 256 * b (e + 9 + 2 * k); g / 2 < k ∧ c < 992 ∧ z.1[17440 + c]? = some 1) ∧
  (entryOn s p = none → ∀ a ∈ [Entry.phase, .free], now a = s ∧ ¬ said a) ∧ ∀ a ∈ [Entry.first, .step, .close, .handed], now a = s ∧ ¬ said a) ∧
  (z = s → (call o U Q .free inp msg).2.1.phases = Q.phases) ∧
  (∀ a ∈ [Entry.begin, .assist], said a → entryOn (now a) (phNo I) = some (1, I, nonces I, cut s.1 (18464 + 3 * phNo I) (nonces I).length)) ∧
  ∀ a ∈ [Entry.begin, .assist, .phase, .free], (call o U Q a inp msg).2.1.dead = false → (now a).1.head? = some 4 ∧
    (a = .free → said a → entryOn z p = none) ∧ ∀ q, q < 24 → (entryOn (now a) q = none → entryOn s q = none ∨ a = .free ∧ q = p) ∧
    ∀ r v, entryOn (now a) q = some (r, v) →
    a ∈ [Entry.begin, .assist] ∧ said a ∧ q = phNo I ∨ ∃ r', entryOn s q = some (r', v) ∧ (r = 3 → r' = 3 ∨ a = .phase ∧ q = p ∧ g = 2 ∧ said a)
end Threshold.Moulin.Out
