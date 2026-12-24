import Sylvanite.TCB.Traces.Final.Dict
/-! What the calls of `Hasher.oracle` show: any traces that depend on lengths only. -/
open Aeneas Aeneas.Std sylvanite_core
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sylvanite.Leak
open Impl Cost Final Hash

abbrev Strings : HashState := ⟨List Byte, List Byte⟩

/-- No event is a hash call. -/
def Unhashed (d : HashTr Strings) : Prop := Hd d.1 d.1 ∧
  (∀ h x, Hd (d.2.1 h x) (d.2.1 h x)) ∧ (∀ h x, Hd (d.2.2.1 h x) (d.2.2.1 h x)) ∧
  (∀ h, Hd (d.2.2.2.1 h) (d.2.2.2.1 h)) ∧ (∀ h, Hd (d.2.2.2.2.1 h) (d.2.2.2.2.1 h)) ∧
  (∀ h x, Hd (d.2.2.2.2.2.1 h x) (d.2.2.2.2.2.1 h x)) ∧
  (∀ g a b, Hd (d.2.2.2.2.2.2.1 g a b) (d.2.2.2.2.2.2.1 g a b)) ∧
  (∀ g a, Hd (d.2.2.2.2.2.2.2.1 g a) (d.2.2.2.2.2.2.2.1 g a)) ∧
  (∀ g s a b, Hd (d.2.2.2.2.2.2.2.2.1 g s a b) (d.2.2.2.2.2.2.2.2.1 g s a b)) ∧ True

class Dict where
  d : HashTr Strings
  quiet : LeakCode.Quiet d
  unhashed : Unhashed d
  absorb : ∀ h h' x x', h.length = h'.length → x.length = x'.length → d.2.1 h x = d.2.1 h' x'
  absorb_word : ∀ h h' x x', h.length = h'.length → d.2.2.1 h x = d.2.2.1 h' x'
  finish : ∀ h h', h.length = h'.length → d.2.2.2.1 h = d.2.2.2.1 h'
  block : ∀ h h', h.length = h'.length → d.2.2.2.2.1 h = d.2.2.2.2.1 h'
  squeeze : ∀ h h' x x', h.length = h'.length → x.length = x'.length →
    d.2.2.2.2.2.1 h x = d.2.2.2.2.2.1 h' x'
  hash_block : ∀ t t' a a' b b', a.length = a'.length → b.length = b'.length →
    d.2.2.2.2.2.2.1 t a b = d.2.2.2.2.2.2.1 t' a' b'
  hash4 : ∀ t t' a a', a.length = a'.length → d.2.2.2.2.2.2.2.1 t a = d.2.2.2.2.2.2.2.1 t' a'
  block4 : ∀ t t' s s' a a' b b', d.2.2.2.2.2.2.2.2.1 t s a b = d.2.2.2.2.2.2.2.2.1 t' s' a' b'

open Of.sylvanite_core in
@[reducible] noncomputable def Dict.sponge : Dict where
  d := spongeTr
  quiet := by
    have q := LeakCode.quiet_shake
    unfold spongeTr
    generalize Of.shake.tr = d at q ⊢
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := q
    exact ⟨q1, fun _ _ => q2 .., fun _ _ => q3 .., fun _ => q4 _, fun _ => q5 _, fun _ _ => q6 ..,
      fun _ _ _ => q7 .., fun _ _ => q8 .., fun _ _ _ _ => q9 .., trivial⟩
  unhashed :=
    letI := Perm.keccak_rs
    ⟨sponge.Shake256.new.hide.call, fun _ _ => (sponge.Shake256.absorb.hide _ _ _ _ keccak_unhashed).call,
      fun _ _ => (sponge.Shake256.absorb_word.hide _ _ _ _ keccak_unhashed).call,
      fun _ => (sponge.Shake256.finish.hide _ _ _ keccak_unhashed).call,
      fun _ => (sponge.Shake256.block.hide _ _ _ keccak_unhashed).call,
      fun _ _ => (sponge.Shake256Reader.squeeze.hide _ _ _ _ keccak_unhashed).call,
      fun _ _ _ => (sponge.hash_block.hide _ _ _ _ _ keccak_unhashed).call,
      fun _ _ => (sponge.hash4.hide _ _ _ _ keccak_unhashed).call,
      fun _ _ _ _ => (sponge.block4.hide _ _ _ _ _ _ keccak_unhashed).call, trivial⟩
  absorb _ _ _ _ e e' := by simp only [spongeTr, absorbing, e, noughts_eq _ e']
  absorb_word _ _ _ _ e := by simp only [spongeTr, absorbing, e]
  finish _ _ e := by simp only [spongeTr, absorbing, e]
  block _ _ e := by simp only [spongeTr, absorbing, e]
  squeeze _ _ _ _ e e' := by simp only [spongeTr, squeezing, e, noughts_eq _ e']
  hash_block _ _ _ _ _ _ e e' := by simp only [spongeTr, noughts_eq _ e, noughts_eq _ e']
  hash4 _ _ _ _ e := by simp only [spongeTr, noughts_eq _ e]
  block4 _ _ _ _ _ _ _ _ := rfl

variable [δ : Dict]

/-- Two oracles under these traces. -/
noncomputable def Dict.pair (O O' : Bytes → Block) : PairF :=
  have q := δ.quiet
  { PairF.oracles O O' with
    d := δ.d
    d' := δ.d
    new := J.ok rfl rfl
    absorb h h' x x' r e := ((PairF.oracles O O').absorb h h' x x' r e).retrace (pubs_ops _)
      (δ.absorb _ _ _ _ r e.length_eq)
    absorb_word h h' x x' r := ((PairF.oracles O O').absorb_word h h' x x' r).retrace (pubs_ops _)
      (δ.absorb_word _ _ _ _ r)
    finish h h' r := ((PairF.oracles O O').finish h h' r).retrace (pubs_asks ..) (δ.finish _ _ r)
    block h h' r := ((PairF.oracles O O').block h h' r).retrace (pubs_asks ..) (δ.block _ _ r)
    squeeze h h' x x' r e := ((PairF.oracles O O').squeeze h h' x x' r e).retrace (pubs_ops _)
      (δ.squeeze _ _ _ _ r e.length_eq)
    hash_block _ _ _ _ _ _ e e' := J.top _ _ (δ.hash_block _ _ _ _ _ _ e.length_eq e'.length_eq)
    hash4 _ _ _ _ e := J.top _ _ (δ.hash4 _ _ _ _ e.length_eq)
    block4 _ _ _ _ _ _ _ _ := J.top _ _ (δ.block4 ..)
    q_new := q.1.quiet
    q_absorb _ _ := (q.2.1 ..).quiet
    q_absorb_word _ _ := (q.2.2.1 ..).quiet
    q_finish _ := (q.2.2.2.1 _).quiet
    q_block _ := (q.2.2.2.2.1 _).quiet
    q_squeeze _ _ := (q.2.2.2.2.2.1 ..).quiet
    q_hash_block _ _ _ := (q.2.2.2.2.2.2.1 ..).quiet
    q_hash4 _ _ := (q.2.2.2.2.2.2.2.1 ..).quiet
    q_block4 _ _ _ _ := (q.2.2.2.2.2.2.2.2.1 ..).quiet }

end Sylvanite.Leak
