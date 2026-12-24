import Refine.Nilas.Proof.Combine
/-! # Combine with no premise on the challenge: the key state, and a signature as FIPS 204's Assemble gives it -/
noncomputable section
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nilas Refine.Flurry Finset Classical

variable {O : Oracles} {set : ℕ} {P : Nilas.Params} {L : Nilas.Committee Bytes}

theorem combine_output (grp : list.Group) (x : coordinator.Key) (k : Nilas.KeyState) (y : coordinator.Asked)
    (a : Nilas.Asked P.b) (zs : Slice (alloc.vec.Vec U8)) (hG : GroupIs O grp P L set) (hK : HoldsKey O set P L x k)
    (hA : HoldsAsked O P y a) (hkid : y.kid = x.kid) :
    coordinator.Key.combine x grp y zs ⦃ out => (∃ l, HoldsKey O set P L out.2 { k with ledger := l }) ∧
      ∀ σ, out.1 = .Ok (some σ) → ∃ Z, Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used (bytes x.pk.val) a.ct Z
        (Refine.Mldsa.vi y.challenge.w1.val 6) = some (bytes σ.val) ⦄ := by
  have hG' := hG; have hK' := hK; have hA' := hA; have same := hK.same hG
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, gB, -, -, ⟨-, -, z1, z2, bB, -⟩, -⟩ := hG'
  obtain ⟨k1, k2, k3, kS, k5, k6, k7, k8, k9, k10, kp, kx, kl, kb, home⟩ := hK'
  obtain ⟨-, -, ac, -, -, -, aκ, w16, aw, act, -, cv⟩ := hA'
  have sg : signs y.challenge.c = a.c := by rw [ac] at cv ⊢; exact signs_ball cv
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold coordinator.Key.combine
  rw [same, bind_tc_ok, if_neg Bool.false_ne_true, array_ne, hkid]
  simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  have kept (z) : ∃ l, (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a z).1 = { k with ledger := l } := by
    unfold Nilas.KeyState.combine; dsimp only; split_ifs <;> exact ⟨_, rfl⟩
  have next {x' z} (h : HoldsKey O set P L x' (Nilas.KeyState.combine P (aOf O) (boundsOf grp.row) k a z).1) :
      ∃ l, HoldsKey O set P L x' { k with ledger := l } := by
    obtain ⟨l, e⟩ := kept z; exact ⟨l, e ▸ h⟩
  refine after_charge zs hG hK hA _ _ _ (fun _ held => ?_) (fun b1 l e g _ _ held => ?_) fun b1 l n _ hn hl fit' hK2 => ?_
  · simp only [own_eq, bind_tc_ok, spec_ok]
    exact ⟨next held, fun σ e => by cases e⟩
  · simp only [residual_eq, bind_tc_ok, spec_ok]
    exact ⟨next held, fun σ e => by cases e⟩
  dsimp only
  split
  case isFalse c =>
    simp only [own_eq, bind_tc_ok, spec_ok]
    exact ⟨next hK2, fun σ e => by cases e⟩
  case isTrue c =>
  rw [combine_on (aOf O) (boundsOf grp.row) k a _ (by simp [hn]) (fit'.1 c) rfl rfl rfl] at hK2
  step with combine_loop_spec _ zs z1 z2 hl as ⟨z, zw, zv⟩
  step as ⟨κ, eκ⟩
  have vκ : κ.val = a.kappa.val := by rw [eκ, ← aκ]; simp
  have lκ := a.kappa.isLt
  step with read_spec as ⟨p, ep⟩
  step with read_spec p κ (by simp; omega) as ⟨u, eu⟩
  have pw := within_one.1 (within_iff.1 zw 0 (by decide))
  step with Refine.Mldsa.add_spec u 1#u32 (by rw [eu, ep]; exact pw _ (by omega)) (by decide) as ⟨v, v1, v2⟩
  step as ⟨p2, back, ep2, eb⟩
  have ep2' : p2 = z.val[0]! := by rw [ep2, getElem!_pos]
  step as ⟨p3, ep3⟩
  apply spec_bind (alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 suite.SIG_LEN rfl)
  rintro sig ⟨-, hsig⟩
  have hS : suite.SIG_LEN.val = 3309 := by simp [suite.SIG_LEN]
  have ls : sig.slice.val.length = 3309 := by rw [← hS, ← hsig]; rfl
  obtain ⟨uw, uv⟩ := add_unit z a.kappa κ vκ v zw v1 (by rw [v2, eu, ep]; simp)
  have ez : back p3 = z.set 0#usize ((z.val[0]!).set κ v) := by rw [eb, ep3, ep2']
  rw [← ez] at uw uv
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have s65 := set_65 kx (by rw [kp, encode_length])
  have spec := Refine.Mldsa.assemble_spec x.expanded y.challenge.c_tilde.to_slice (back p3).to_slice y.challenge.w1.to_slice
    sig.slice kx (by rw [s65]; exact allRed_of_within (n := 5) (by simp) (by simpa using uw))
    (by rw [s65]; simp [Refine.Mldsa.par])
  rw [s65] at spec
  have lct : y.challenge.c_tilde.val.length = 48 := y.challenge.c_tilde.property
  have tk : (bytes y.challenge.c_tilde.to_slice.val).take ((Refine.Mldsa.par .MlDsa65).lambda / 4) = a.ct := by
    rw [← act, List.take_of_length_le (by simp [Refine.Mldsa.par, lct])]; simp
  refine spec_bind spec ?_
  rintro ⟨b2, s5⟩ ⟨h1, -, h3⟩
  have t1 : (back p3).to_slice.val = (back p3).val := by simp
  have t2 : y.challenge.w1.to_slice.val = y.challenge.w1.val := by simp
  rw [tk, t1, t2] at h3
  show (if b2 = true then _ else _) ⦃ _ ⦄
  split
  · next t =>
    refine (spec_ok _).2 ⟨⟨_, hK2⟩, fun σ e => ?_⟩
    cases e
    exact ⟨_, h3 t⟩
  · refine spec_bind (culprit_spec grp _ _ y a zs hG hK2 hA hn hl) fun o _ => ?_
    rcases o with _ | party
    · exact (spec_ok _).2 ⟨⟨_, hK2⟩, fun σ e => by cases e⟩
    · simp only [blame_eq, bind_tc_ok, spec_ok]
      exact ⟨⟨_, hK2⟩, fun σ e => by cases e⟩

end Refine.Nilas
