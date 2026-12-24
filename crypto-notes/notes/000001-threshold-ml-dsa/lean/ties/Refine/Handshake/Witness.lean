import Refine.Handshake.Main
import Refine.Mldsa.Witness
/-! The premises can be met, and the translated steps make a run. -/
noncomputable section
namespace Refine.Handshake.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Common Consensus Channels chain_handshake

@[irreducible] def zeros (N : Usize) : Array U8 N := Array.repeat N 0#u8
def parts : Parts where
  inner := ⟨_, _, 1568, 1568, fun _ => bytes (zeros 1568#usize).val, fun _ => True, fun _ => True,
    fun _ _ => (bytes (zeros 1568#usize).val, key (zeros _)), fun _ _ => key (zeros _),
    fun _ => (bytes_length _).trans (zeros 1568#usize).property, fun _ _ => (bytes_length _).trans (zeros 1568#usize).property⟩
  point p := p = bytes (zeros 133#usize).val
  dh _ _ := coordinate (zeros _)
  base _ := encoded (zeros _)
  combine k x := ⟨Fips204.Keccak.sha3 32 (k.1 ++ x), by simp [Fips204.Keccak.sha3]⟩
  seeds := rfl
  coins := rfl
@[reducible] def calls : Ext where
  ext_mlkem_public _ := ok (zeros _)
  ext_mlkem_encaps _ _ := ok (some (zeros _, zeros _))
  ext_mlkem_decaps _ _ := ok (zeros _)
  ext_p521_valid a := ok (decide (bytes a.val = bytes (zeros 133#usize).val))
  ext_p521 _ _ := ok (some (zeros _))
  ext_p521_base _ := ok (zeros _)
  ext_equal a b := ok (decide (a.val = b.val))
theorem outside : Outside calls parts :=
  ⟨rfl, rfl, fun _ => (spec_ok (zeros 1568#usize)).2 rfl, fun _ _ => (spec_ok _).2 ⟨trivial, rfl⟩,
    fun _ _ => (spec_ok _).2 rfl, fun _ => (spec_ok _).2 decide_eq_true_iff, fun _ _ _ => (spec_ok _).2 rfl,
    fun _ => (spec_ok _).2 rfl, fun _ _ => (spec_ok _).2 decide_eq_true_iff, fun _ _ => rfl⟩
theorem toy_valid (s : Bytes) : (composite parts).valid ((composite parts).pub s) :=
  ((Channels.compositePasses parts fun _ => rfl).2 s).2 trivial
theorem toy_opens (e c : Bytes) : (composite parts).opens ((composite parts).enc e c).1 :=
  (Channels.compositePasses parts fun _ => rfl).1 e c
theorem right (s c : Bytes) :
    (composite parts).dec s ((composite parts).enc ((composite parts).pub s) c).1 = ((composite parts).enc ((composite parts).pub s) c).2 := by
  simp only [composite, parts]
  congr
  · exact List.drop_left' ((bytes_length _).trans (zeros 1568#usize).property)
  · exact (List.drop_left' ((bytes_length _).trans (zeros 1568#usize).property)).symm

def plain : steps.Identity Unit :=
  ⟨fun _ => ok (alloc.vec.Vec.new U8), fun _ => ok 0#usize, fun _ _ _ => ok (alloc.vec.Vec.new U8), fun _ _ _ _ _ => ok true⟩
def open' : Identity := ⟨[], 0, fun _ _ => [], fun _ _ _ _ => True⟩
theorem answers : Answers plain () open' fun _ _ => True :=
  ⟨Nat.zero_le _, Nat.zero_le _, (spec_ok _).2 rfl, (spec_ok _).2 rfl, fun _ _ _ _ _ => (spec_ok _).2 ⟨rfl, Nat.zero_le _⟩,
    fun _ _ _ _ _ _ => (spec_ok _).2 (by simp [open'])⟩

theorem same_ok {α β : Type} {rel : α → β → Prop} {r : core.result.Result α steps.Refusal} {b : β}
    (h : Same rel r (.ok b)) : ∃ a, r = .Ok a ∧ rel a b := by
  cases r with
  | Ok a => exact ⟨a, rfl, h⟩
  | Err e => exact h.elim
/-- On all draws the four translated steps run one after another and end with one key. -/
theorem run (e : Slice U8) (he : e.val = []) (d1 d2 : steps.Draw) : letI := calls
    ∃ sD syn sL synAck ack k k', steps.dial_start e e d1 = ok (sD, syn) ∧
      steps.listen_start plain () e e syn.deref d2 = ok (.Ok (sL, synAck)) ∧
      steps.dial_end plain () sD synAck.deref = ok (.Ok (ack, k)) ∧
      steps.listen_end plain () sL ack.deref = ok (.Ok k') ∧ key k = key k' := by
  obtain ⟨a1, a2, a3, a4, -⟩ := refines calls parts _ plain () _ _ outside answers
  have l : e.val.length ≤ cap := by simp [he]
  obtain ⟨⟨sD, syn⟩, r1, hs, hsyn⟩ := spec_imp_exists (a1 e e d1 l l)
  obtain ⟨r, r2, h2⟩ := spec_imp_exists (a2 e e syn.deref d2 l fun _ _ => trivial)
  simp only [deref_val, he, bytes_nil] at hs hsyn h2
  rw [hsyn] at h2
  obtain ⟨k, synAck, ack, c1, c2, c3⟩ := Channels.honestRun (composite parts) derive open' open' [] _ _ _ rfl (toy_valid _) (toy_opens _ _)
    (right _ _) rfl ⟨rfl, trivial⟩ ⟨rfl, trivial⟩
  obtain ⟨⟨sL, sa⟩, rfl, hL, hsa⟩ := same_ok (c1 ▸ h2 :)
  obtain ⟨r, r3, h3⟩ := spec_imp_exists (a3 sD _ _ _ sa.deref hs fun _ _ => trivial)
  rw [deref_val, hsa] at h3
  obtain ⟨⟨ak, kk⟩, rfl, hak, hk⟩ := same_ok (c2 ▸ h3 :)
  obtain ⟨r, r4, h4⟩ := spec_imp_exists (a4 sL _ _ _ _ ak.deref hL)
  rw [deref_val, hak] at h4
  obtain ⟨k', rfl, hk'⟩ := same_ok (c3 ▸ h4 :)
  exact ⟨sD, syn, sL, sa, ak, kk, k', r1, r2, r3, r4, hk.trans hk'.symm⟩

open Fips204 Refine.Mldsa in
/-- Stock::new gives an identity whenever key generation stays within its bounds. -/
theorem new_gives (seed : Array U8 32#usize) (d : Bool) (h : (keyGen ml65 Fips204.real used (bytes seed.val)).isSome) :
    forms.Stock.new .MlDsa65 seed d ⦃ r => r.isSome ⦄ := by
  unfold forms.Stock.new
  step as ⟨a, ha⟩
  step as ⟨u, hu⟩
  step as ⟨b, hb⟩
  step as ⟨v, hv⟩
  obtain ⟨⟨made, pk, sk⟩, run, w⟩ := spec_imp_exists (claim_holds.2.1 .MlDsa65 seed u.slice v.slice)
  obtain rfl : made = true := w.1.2 ⟨⟨by simp [show u.slice.val = u.val from rfl, hu, ha],
    by simp [show v.slice.val = v.val from rfl, hv, hb]⟩, h⟩
  obtain ⟨vk, key, e1, e2, -⟩ := Refine.Mldsa.Witness.expands ⟨_, _, run⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, Std.uncurry_apply_pair, run,
    show ∀ s : Slice U8, alloc.vec.Vec.deref ⟨s⟩ = s from fun _ => Slice.ext _ _ (by simp), e1, e2]
  step*
/-- A value of Stock exists in each form, by Stock::new on a published seed. -/
theorem stock_exists (d : Bool) : ∃ seed me pk sk, forms.Stock.new .MlDsa65 seed d = ok (some me) ∧ IsStock me d pk sk := by
  obtain ⟨seed, pk, sk, -, ⟨pk0, sk0, run⟩, -⟩ := Refine.Mldsa.Witness.published_keys .MlDsa65
  have c := Refine.Mldsa.claim_holds.2.1 .MlDsa65 seed pk0 sk0
  rw [run] at c
  obtain ⟨r, e, h⟩ := spec_imp_exists (new_gives seed d (((spec_ok _).1 c).1.1 rfl).2)
  obtain ⟨me, rfl⟩ := Option.isSome_iff_exists.1 h
  have s := stockRefines.1 seed d
  rw [e, spec_ok] at s
  obtain ⟨pk, sk, -, s⟩ := s me rfl
  exact ⟨seed, me, pk, sk, e, s⟩

end Refine.Handshake.Witness
