import FaestRefine.Proof.Gives
import FaestRefine.Proof.Signature
import FaestRefine.Proof.Tree
import FaestRefine.Proof.Vole
import FaestRefine.Proof.Quicksilver
/-! verify.rs -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env)

theorem verify_loop_spec (u v : Std.Array K 4#usize) (Δ : K) :
    verify.PublicKey.verify_loop ⟨0#usize, 4#usize⟩ u Δ v ⦃ r => ∀ j < 4, r.val[j]! = v.val[j]! + Δ * u.val[j]! ⦄ := by
  refine spec_mono (fill_loop _ (fun j x => x = v.val[j]! + Δ * u.val[j]!) _ _ v (by simp) (by simp) ?_ ?_) fun r h j hj =>
    h.1 j (by simp) (by simpa)
  · intro i it it' x _ hi e _ h
    simp only [verify.PublicKey.verify_loop.body, e, bind_tc_ok]
    step*
    have := h i.val (.inr le_rfl)
    have hi : i.val < 4 := hi
    simp_all [GF.mul_comm]
  · intro it it' x e; simp [verify.PublicKey.verify_loop.body, e]

theorem bytes_eq_spec {N : Usize} (a b : Bytes N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r = decide (a.val = b.val) ⦄ := by
  have h : a.val.length = b.val.length := by simp
  simp only [core.array.equality.PartialEqArray.eq, Array.length, h, if_true]
  generalize a.val = x, b.val = y at h
  induction x generalizing y with
  | nil => cases y <;> simp_all [pure]
  | cons u x ih =>
    obtain _ | ⟨v, y⟩ := y
    · simp at h
    by_cases e : u = v
    · simpa [List.allM, e, core.cmp.impls.PartialEqU8.ne] using ih y (by simpa using h)
    · simp [e, core.cmp.impls.PartialEqU8.ne, pure, mt UScalar.eq_of_val_eq e]

theorem verify_spec {k : keys.PublicKey} {pk : PK E.P} (h : KeyOf E k pk) (msg sig : Slice U8) :
    verify.PublicKey.verify k msg sig ⦃ b => b = verdict E pk (bits msg.val) (bits sig.val) k.scheme.variant ⦄ := by
  have deref {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  unfold verify.PublicKey.verify verdict recomputed
  step with mu_spec E h msg as ⟨mu, hmu⟩
  generalize xof .H20 _ _ = μ at hmu ⊢
  step with parse_spec E h mu _ hmu sig as ⟨o, ho⟩
  generalize Signature.parse E.P (bits sig.val) = parsed at ho
  obtain _ | s := o <;> obtain _ | σ := parsed <;> simp only [] at ho ⊢
  · simp
  · rcases ho with ho | ho <;> simp [ho]
  obtain ⟨h1, h2, hs⟩ := ho
  rw [h.params, h1, h2]
  step with label_for_spec E h mu _ hmu as ⟨lbl, hlbl⟩
  generalize labelFor .. = l at hlbl ⊢
  step with iv_spec E _ _ _ _ hs.iv_pre hlbl as ⟨iv, hiv⟩
  generalize xof .H4 _ _ = v at hiv ⊢
  step with tree_reconstruct_spec E hs.opening hs.chall3 _ _ hiv as ⟨t, ht1, ht2⟩
  step with vole_reconstruct_spec E t hs.chall3 _ _ _ _ hiv ht1 hs.c hs.c_mult as ⟨ks, hks⟩
  step with commitment_spec E _ _ (shaped_openedComs ..) (deref _ ▸ ht2) as ⟨com, hcom⟩
  replace hcom : Enc com.val (recon E v σ).com := by simpa only [recon] using hcom
  replace hks : KeysOf E ks (E.C.delta (σ.ch3.setWidth _)) (recon E v σ).Q (recon E v σ).qbar := by simpa only [recon] using hks
  clear ht1 ht2
  generalize recon E v σ = rc at hcom hks ⊢
  step with chall1_spec E _ _ _ _ _ _ _ _ _ _ hlbl hcom hs.c hs.c_mult hs.iv_pre as ⟨c1, hc1⟩
  generalize xof .H21 _ _ = ch1 at hc1 ⊢
  step with vole_hash_spec E _ _ hc1 _ _ ((deref _).trans hks.q) _ _ hks.q_bar as ⟨q, hq⟩
  step with verify_loop_spec as ⟨vt, hvt⟩
  have hvt : vt.val = (E.C.dTilde ch1 rc (E.C.delta (σ.ch3.setWidth _)) σ.ut).toList :=
    List.ext_getElem (by simp) fun j _ hj => by
      have hj : j < 4 := by simpa using hj
      simpa [hq, hs.u_tilde, hks.delta, dTilde, hj] using hvt j hj
  step with chall2_spec E _ ⟨_, vt⟩ _ _ _ _ _ hc1 hs.u_tilde hvt hs.d as ⟨c2, hc2⟩
  generalize xof .H22 _ _ = ch2 at hc2 ⊢
  step with expected_a0_spec E h _ _ hc2 hks hs.d _ _ hs.a as ⟨a0, ha0⟩
  step as ⟨s2, back, _, _, hback⟩
  step as ⟨s3, hs3⟩
  step as ⟨s4, hs4⟩
  step with last_hash_spec E _ _ _ _ _ _ hc2 hmu as ⟨lh, hlh⟩
  step with hlh as ⟨out, hout⟩
  step with chall3_to_bytes_spec E hs.chall3 as ⟨c3, hc3⟩
  have e : (back s4).val = a0 :: s.a.val := by
    have : s.a.val.length = 6 := by simp
    simp [hback, hs4, hs3, List.setSlice!, List.take_of_length_le, this]
  rw [e, ha0, hs.a, hs.ctr] at hout
  rw [← eq_setWidth_of_grindOk E.ok h1] at hc3
  refine spec_mono (bytes_eq_spec ..) fun r hr => hr.trans (Bool.eq_iff_iff.2 ?_)
  simp only [decide_eq_true_eq, Bool.true_and, beq_iff_eq]
  exact ⟨fun h => toBits_injective (by rw [← hout, h, hc3]), fun h => bits_injective (by rw [hout, h, hc3])⟩

end FaestRefine
