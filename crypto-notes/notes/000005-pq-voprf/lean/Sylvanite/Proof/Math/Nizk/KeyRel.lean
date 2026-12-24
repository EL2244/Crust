import Sylvanite.Spec.Lemmas.Math.Nizk.KeyRel
import Sylvanite.Proof.Math.Nizk.Defs
import Sylvanite.Proof.Math.PkCert.Key
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ntt
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.Nizk.KeyFlat
/-!
Soundness of the key proof's table: the constraints give the certificate relation, and with the guard bound a
key witness. The converse for the honest table is `holds_table`.
-/
open Finset
namespace Sylvanite.Nizk.KeyLayout
open Math.PkCert Sylvanite.Neg
variable {P : Params} {L : KeyLayout P}

section Group
variable {ι : Type} [Fintype ι] {G : Math.PkCert.Grp} {idx : ι → Elem P} {go bo : ℕ}
  {w w₂ : ℕ → ZMod P.q}

theorem isBits_bitsAt {o n : ℕ} (h : ∀ u < n, w (o + u) * w (o + u) = w (o + u)) :
    IsBits n (bitsAt o n w) := ⟨fun u => w (o + u), h, bitsAt_apply ..⟩

theorem grp_sound {E : ι → P.Rq}
    (hE : ∀ a, ∀ c < P.N / 2, w₂ (posE P (eIx P (idx a)) c)
      = L.hat c (E a) * L.hat (P.N - 1 - c) (E a))
    (hb : ∀ p < bl P G, w (bo + p) * w (bo + p) = w (bo + p))
    (H : ∀ x ∈ L.grpCons G idx go bo, x.Holds w w₂) :
    G.Rel L.hψ L.C.logN (P.N / 2) L.C.κ L.C.T E := by
  rw [grpCons_iff hE] at H
  have h0 : IsBits G.fb (bitsAt bo G.fb w) :=
    isBits_bitsAt fun u hu => hb u (by rw [bl]; omega)
  unfold Grp.Rel
  split_ifs at H ⊢ with hs
  · refine ⟨fun j => w (go + j), H.1, by rwa [← H.2.1] at h0, fun i hi => ?_⟩
    rw [H.2.2 i hi]
    exact isBits_bitsAt fun u hu => by simpa [add_assoc] using hb _ (bit_lt hs hi hu)
  · rwa [H]

end Group

variable {St : Type} {key : St → P.FullKey} {st : St}

/-- A table that satisfies the constraints holds ring elements in the certificate relation. -/
theorem rel_of_holds (ok : L.Ok) {W : L.Tab} (H : (L.quad key).Holds st W) :
    L.C.Rel L.hψ (key st) (L.witQ W) := by
  simp only [holds_iff, cons, List.forall_mem_append, consSub_iff, consU_iff ok, consV_iff ok,
    consBit_iff] at H
  obtain ⟨⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h₀⟩, h₁⟩, h₂⟩, hb⟩ := H
  have l := L.bits_le
  have e₁ : L.bo₁ = L.bo₀ + bl P L.C.g₀ := rfl
  have e₂ : L.bo₂ = L.bo₁ + bl P L.C.g₁ := rfl
  refine ⟨h2, h3, h4, grp_sound (fun a => ?_) (fun p _ => hb _ (by omega) (by omega)) h₀,
    grp_sound (fun a => prod_eltOf ok W _) (fun p _ => hb _ (by omega) (by omega)) h₁,
    grp_sound (fun a => prod_eltOf ok W _) (fun p _ => hb _ (by omega) (by omega)) h₂⟩
  cases a <;> exact prod_eltOf ok W _

/-- The guard's vector is the coefficient vector of all elements. -/
theorem guard_s (W : L.Tab) (a : Elem P) (j : Fin P.N) :
    (L.guard).s st W (finProdFinEquiv (eIx P a, j)) = coeff (L.eltOf W a) j := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne P.N)
  simp only [Proj.s, guard, coeff_eltOf, add_zero, LinearMap.comp_apply, LinearMap.pi_apply,
    finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ hN, Nat.add_mul_mod_self_left,
    Nat.div_eq_of_lt j.2, Nat.mod_eq_of_lt j.2, zero_add]

theorem normSq_guard (W : L.Tab) :
    Math.Projection.normSq ((L.guard).s st W) = (L.witQ W).normSq := by
  rw [Math.Projection.normSq, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← (eIx P).sum_comp]
  simp only [guard_s, Fintype.sum_sum_type, WitQ.normSq, nsqV, nsq, lift, coeff_ofCoeff, add_assoc]
  rfl

section Honest
variable (w : P.PkWit) (y : Fin L.J → ℤ)

/-- The mask entries of the honest table. -/
theorem table_mask (i : Fin L.J) :
    L.table w y ((L.guard (St := St)).mask i).1 ((L.guard (St := St)).mask i).2 = y i := by
  have := L.le_bo₀
  have hi := i.2
  have e : L.yo + i = L.go₀ + (gl P L.C.g₀ + (gl P L.C.g₁ + (gl P L.C.g₂ + i))) := by
    simp only [yo, go₂, go₁, add_assoc]
  rw [← unroll_row (L.table w y)]
  simp only [guard, Nat.div_add_mod']
  rw [e, unroll_mid w y (by omega), glue_right, glue_right, glue_right, dif_pos hi]

end Honest

/-- A table that satisfies the constraints and the guard bound holds a key witness. -/
theorem wit_sound (ok : L.Ok) (hC : L.C.Fits P) {W : L.Tab} (H : (L.quad key).Holds st W)
    (hB : Math.Projection.normSq ((L.guard).s st W) ≤ L.C.B2) :
    (L.wit W).Encrypts (key st) ∧ L.C.K1star (L.wit W) :=
  (rel_of_holds ok H).sound hC (normSq_guard W ▸ hB)

end Sylvanite.Nizk.KeyLayout
