import Refine.Frazil.Proof.Batch.Reads
import Refine.Frazil.Proof.Batch.Words
import Refine.Frazil.Proof.Draw.Modulus
/-! # Second forms plus scaled replies -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
variable {p : Profile}

theorem sized_of {ty : UScalarTy} {l : List (UScalar ty)} {m n : ℕ} {x : ℕ → ZMod m} (hm : 0 < m) (h : nats l = residues n x) :
    Sized n m l := by
  haveI : NeZero m := ⟨hm.ne'⟩
  refine ⟨by simpa [residues] using congrArg List.length h, fun a ha => ?_⟩
  have : a.val ∈ residues n x := h ▸ List.mem_map_of_mem ha
  obtain ⟨i, -, e⟩ := List.mem_map.1 this
  exact e ▸ ZMod.val_lt _
/-- Item y is number y / κ of slot y mod κ. -/
theorem slot_of (h : Loose p) {y count : ℕ} (hy : y < count) :
    y % p.slots.val < p.slots.val ∧ y % p.slots.val < count ∧ y / p.slots.val < inSlot p count (y % p.slots.val) := by
  have := h.sizes
  have a : y % p.slots.val < p.slots.val := Nat.mod_lt _ (by omega)
  exact ⟨a, (Nat.mod_le _ _).trans_lt hy, (lt_inSlot a).2 (by rw [Nat.div_add_mod']; exact hy)⟩
theorem at_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    v.index_usize i ⦃ y => y = x ⦄ := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  step as ⟨y, hy⟩
  exact hy
theorem at_mut {T : Type} (v : alloc.vec.Vec T) (i : Usize) {x : T} (h : v.val[i.val]? = some x) :
    v.index_mut_usize i ⦃ y back => y = x ∧ back = v.set i ⦄ := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  step as ⟨y, back, hy, hb⟩
  exact ⟨hy, hb⟩
theorem modulus_new (W : Words64) (x : U64) (h : x.val = m₀ p) : draw.Modulus.new x ⦃ r => IsModulus r (m₀ p) ⦄ := by
  have := m₀_le p
  rw [P_eq] at this
  exact h ▸ Draw.new_spec W x (by omega) (by omega)
theorem pow_spec (n : Usize) (h : n.val < 64) : (1#u64 <<< n : Result U64) ⦃ r => r.val = 2 ^ n.val ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
  exact (Nat.pow_lt_pow_right (by norm_num) h).trans_eq (by simp [U64.size, U64.numBits])

theorem plusScaled_length (m b n : ℕ) (a e : List U64) : (plusScaled m b n a e).length = n := by simp [plusScaled, residues]
theorem set_whole {T : Type} {l s : List T} (h : s.length = l.length) : l.setSlice! 0 s = s := by
  simp [List.setSlice!, h.le, h.ge]
theorem mut_eq {T : Type} (v : alloc.vec.Vec T) : Std.lift (alloc.vec.Vec.deref_mut v) = ok (v.slice, fun s => (⟨s⟩ : alloc.vec.Vec T)) := rfl

variable [X : Ext]
theorem scale_spec (W : Words64) (B : batch.Batch) (y : Usize) (h : Loose p) (hy : y.val < B.order.attempts.val)
    (S : Shaped p B.order B.layout) (R : Passed p B.order B.layout B.run) {d : draw.OfAttempt} (hd : B.drawn.attempts.val[y.val]? = some d)
    (hu : Sized 256 (m₀ p) d.u.val) (hg : Sized (ifTwo p 128) (M₀ p) d.scaled.val) :
    batch.Batch.scale B p y ⦃ B' => ∃ u g : alloc.vec.Vec U64,
      B' = { B with drawn.attempts := B.drawn.attempts.set y { d with u := u, scaled := g } } ∧
      (∀ l ∈ B.layout.nonces.val[y.val % p.slots.val]?, nats u.val = plusScaled (m₀ p) (2 ^ ringBits p 0) 256 d.u.val
        ((numbers B.run.store.publics l.shown).drop (256 * (y.val / p.slots.val)))) ∧
      nats g.val = B.layout.gammas.val[y.val]?.elim [] fun g => plusScaled (M₀ p) P 128 d.scaled.val (numbers B.run.store.publics g.2) ⦄ := by
  obtain ⟨s1, s2, s3⟩ := slot_of h hy
  have sz := h.sizes
  have rb := ringBits_le p
  obtain ⟨l, hl⟩ : ∃ l, B.layout.nonces.val[y.val % p.slots.val]? = some l :=
    ⟨_, List.getElem?_eq_getElem (by rw [S.slots.1]; omega)⟩
  have hs := R.nonces _ (List.mk_mem_zipIdx_iff_getElem?.2 hl)
  dsimp only [tries] at hs
  have ne : numbers B.run.store.publics l.shown ≠ [] := fun e => by
    have := hs.1; rw [e, List.length_nil] at this; have := Nat.zero_lt_of_lt s3; omega
  unfold batch.Batch.scale
  step with modulus_on h.toTabled as ⟨i, hi⟩
  step with modulus_new W i hi as ⟨M, hM⟩
  step as ⟨slot, hslot⟩
  step as ⟨t, ht⟩
  step with at_eq _ slot (hslot ▸ hl) as ⟨n, hn⟩
  subst n
  step with public_wide_spec _ _ (numbers_lt ne) as ⟨s, es⟩
  have sl : s.val.length = 256 * inSlot p B.order.attempts.val (y.val % p.slots.val) := es ▸ hs.1
  have sm := s.property
  step as ⟨i1, hi1⟩
  step as ⟨shown, e1, e2⟩
  step with at_mut _ y hd as ⟨oa, back, ho, hb⟩
  subst oa back
  have ul := hu.1
  step as ⟨s1, back1, a1, a2, a3⟩
  step as ⟨i2, hi2⟩
  step with pow_spec i2 (by omega) as ⟨i3, hi3⟩
  have e3 : s1.val = d.u.val := by rw [a1, List.slice, List.drop_zero, List.take_of_length_le (by omega)]
  have e4 : shown.val = (numbers B.run.store.publics l.shown).drop (256 * (y.val / p.slots.val)) := by rw [e1, es, hi1, ht]
  have e5 : i3.val = 2 ^ ringBits p 0 := by rw [hi3, hi2]
  step with add_scaled_spec hM s1 shown i3 (by rw [e5]; positivity) (e3 ▸ hu.2)
    ⟨by rw [e3, e4, List.length_drop, hs.1]; omega, fun e he => e5 ▸ hs.2 e (List.mem_of_mem_drop (e4 ▸ he))⟩ as ⟨s2, h2⟩
  rw [e3, e4, e5, ul] at h2
  have l2 : s2.val.length = d.u.val.length := by rw [← nats_length, h2, plusScaled_length, ul]
  have u2 : ∀ l' ∈ B.layout.nonces.val[y.val % p.slots.val]?, nats (back1 s2).val = plusScaled (m₀ p) (2 ^ ringBits p 0) 256 d.u.val
      ((numbers B.run.store.publics l'.shown).drop (256 * (y.val / p.slots.val))) := by
    intro l' hl'
    obtain rfl : l = l' := Option.some.inj (hl.symm.trans hl')
    rw [a3, set_whole l2, h2]
  step with two_spec p as ⟨b, hb⟩
  split
  · have two : ¬ Three p := hb.1 ‹_›
    obtain ⟨g, hgy⟩ : ∃ g, B.layout.gammas.val[y.val]? = some g :=
      ⟨_, List.getElem?_eq_getElem (by rw [S.slots.2.2, ifTwo, if_neg two]; exact hy)⟩
    have gs := R.gammas g (List.mem_of_getElem? hgy)
    have ne : numbers B.run.store.publics g.2 ≠ [] := fun e => by have := gs.1; rw [e, List.length_nil] at this; omega
    rw [ifTwo, if_neg two] at hg
    have em : m₀ p = M₀ p := if_neg two
    step with at_eq _ y hgy as ⟨g1, g2, eg⟩
    subst g
    step with public_wide_spec _ _ (numbers_lt ne) as ⟨shown1, es1⟩
    have yl := (List.getElem?_eq_some_iff.1 hd).1
    step with at_mut (B.drawn.attempts.set y { d with u := back1 s2 }) y (x := { d with u := back1 s2 })
      (by simp [yl]) as ⟨oa, back, ho, hb⟩
    subst oa back
    rw [mut_eq, bind_tc_ok]
    step with largeP_spec as ⟨i4, hi4⟩
    step with add_scaled_spec (em ▸ hM) d.scaled.slice shown1 i4 (by rw [hi4]; decide) hg.2
      ⟨by rw [es1, gs.1]; exact hg.1.le, fun e he => hi4 ▸ gs.2 e (es1 ▸ he)⟩ as ⟨s4, h4⟩
    refine ⟨back1 s2, ⟨s4⟩, ?_, u2, ?_⟩
    · congr 2
      exact alloc.vec.Vec.ext _ _ (by simp)
    · rw [hgy, Option.elim_some, ← es1, ← hi4, ← hg.1]
      exact h4
  · have three : Three p := by_contra fun c => ‹¬ _› (hb.2 c)
    rw [spec_ok]
    refine ⟨back1 s2, d.scaled, rfl, u2, ?_⟩
    rw [ifTwo, if_pos three] at hg
    rw [List.getElem?_eq_none (by rw [S.slots.2.2, ifTwo, if_pos three]; omega), List.length_eq_zero_iff.1 hg.1]
    rfl

end Refine.Frazil.Batch
