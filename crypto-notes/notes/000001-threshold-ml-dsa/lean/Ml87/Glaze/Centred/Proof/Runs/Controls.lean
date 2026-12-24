import Ml87.Glaze.Centred.Proof.Runs.Ends
import Ml87.Glaze.Common.Tools.Norm
-- A copy of `Glaze.Centred.Proof.Runs.Controls` at the constants of ML-DSA-87.
/-! # Key generation: the controls -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Named Keys
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {test : ℕ → Pair → Prop} {own binds : Prop} {u α β γ : Type} {L : PMF γ}
namespace Runs
variable {R₀ Qa Qs Qr R : ℕ} {K : Crew Γ π} {st : Held₅ π D test own binds} {z : Conf π D test own binds} {g : Fn Γ π} {M : Model (scheme₅ π D test own binds)} {m : Bytes}

/-! ## The response 0 under `t = 0` -/
/-- The signature with the response 0, under the hash of `g`. -/
def zeroSig (g : Fn Γ π) (k : PK) (m : Bytes) : Sig := let H (b : Bytes) : Out := g (.inl (.inl (.inl b)))
  ⟨take 64 (H (take 64 (H (take 64 (H k.encode) ++ m)) ++ w1Encode 0)), 0, fun _ => false⟩
theorem gives_zeroSigned {x A w} : Gives (net (fix g) M) (zeroSigned x A m) w (zeroSig g (Public.pk ((x.rho, A), x.t)) m) := by
  simp only [zeroSigned, digest, challengeOf, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact sat_bind.2 (gives_oracle.sat (sat_bind.2 (gives_oracle.sat (sat_bind.2 (gives_oracle.sat (sat_bind.2 (gives_oracle.sat (sat_pure.2 ⟨rfl, rfl⟩))))))))
theorem sat_accepts {k : PK} (t : k.t1 = 0) :
    Sat (fix g) (accepts (fun b => call (R := Hashes₅ Γ π) (.inl (.inl (.inl b)))) 75 k m (zeroSig g k m)) () fun ok _ => ok := by
  have w (c : Fin 256 → ℤ) : (fun i => useHint false ((k.A.app 0 - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)) = (0 : Common.Vec 8 (ZMod 16)) := by
    rw [t, app_zero, show (fun i => (((0 : Common.Vec 8 (Fin 1024)) i).val * 2 ^ 13 : Fq)) = 0 from funext fun _ => by simp, scale_zero, sub_zero]
    exact funext fun _ => (by decide : useHint false 0 = 0)
  simp only [accepts, verify, recompute, digest, zeroSig, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, w]
  exact sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat
    (sat_pure.2 ⟨⟨by simp [centred_zero, size_zero], rfl⟩, by simp [Common.weight]⟩))))))))
/-- A certified record with `t = 0` wins. -/
theorem sat_forged {x : Record} {sigs} (t : x.t = 0) (valid : ∀ l, π.checks (z.shared.keys l).1 (text (val g (.id x)) l) (sigs l)) (few : #(numbered z.log) ≤ R)
    (quiet : ∀ i run r, ¬ z.log.Started i run (.sign r)) : Sat (fix g) (forgedOn (fun _ vk m s => pure (π.checks vk m s)) R
      (x, sigs, m, zeroSig g (Public.pk ((x.rho, val g (.matrix x.rho)), x.t)) m) z) () fun ok _ => ok := by
  refine sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_fix _ _).sat (sat_bind.2 ((gives_each fun _ => sat_pure.2 ⟨rfl, rfl⟩).sat (sat_bind.2
    ((sat_accepts ?_).mono fun _ _ ok => sat_pure.2 ⟨ok, valid, few, fun i run r c => (quiet i run r c).elim⟩)))))))
  rw [Public.pk, PK.of, t]
  funext i; simp [high_form, modpm]
theorem Logged.few {v} {w : Log (scheme₅ π D test own binds)} (h : Logged v w) : #(numbered w) ≤ 1 := by
  refine (card_le_card (t := {v}) fun a m => mem_singleton.2 ?_).trans_eq (card_singleton v)
  obtain ⟨p, m', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (mem_filter.1 m).1)
  obtain ⟨e, me, c⟩ := List.mem_filterMap.1 m'
  split at c <;> cases c
  exact (h _ _ _ _ _ me).2
variable [Inhabited π.sig.Sig]
/-- The end of both controls: openings that are zero, the record and the signature. -/
def zeroEnd (cms coins coms : Party Γ.ρ → Dig) (m : Bytes) (st : Held₅ π D test own binds) : Net π D test own binds (Claimed π Γ) :=
  everyone (fun _ => .inr (.five 0)) st >>= fun a => recorded cms coins coms 0 >>= fun x => zeroSigned x.1 x.2.2 m >>= fun σ => pure (x.1, certificate a.1, m, σ)
/-- The adversary wins from here on. -/
abbrev Wins (g : Fn Γ π) (M : Model (scheme₅ π D test own binds)) (p : Net π D test own binds (Claimed π Γ)) (z : Conf π D test own binds) : Prop :=
  Sat (net (fix g) M) p (z, ()) fun a w => Sat (fix g) (forgedOn (fun _ vk m s => pure (π.checks vk m s)) 1 a w.1) () fun ok _ => ok
theorem wins_zeroEnd {b ops coms} (s : Sizes Γ.ρ) (sure : K.Sure) (h : Waits g K b ops 5 coms st z) (opens : binds → b.com g 0 = coms) :
    Wins g (model₅ π D test own binds R₀ Qa Qs Qr) (zeroEnd b.cms b.coins coms m st) z := by
  refine (fifth_round sure h opens (outcome_zero s _)).bind fun a w ⟨calm, p⟩ => sat_bind.2 (gives_recorded.sat (sat_bind.2 (gives_zeroSigned.sat (sat_pure.2
    (sat_forged ?_ (fun l => ?_) calm.logged.few fun i run r ⟨_, _, c⟩ => (calm.logged _ _ _ _ _ c).2)))))
  · exact congrArg (fun y => (y.getD 0).2) (outcome_zero s _)
  · obtain ⟨σ, e, c⟩ := (p l).1
    rwa [calm.keys, certificate, e]
omit [Inhabited π.sig.Sig]
variable [Inhabited π.kem.CT]
/-- A network that wins whenever the keys differ and all rests pass. -/
theorem rate_le {n : Numbers} (s : Sizes Γ.ρ) (un : Unweighted Γ.Δ) (pos : 0 < R₀) (sure : Sure π) (tail : Hist π D test own binds → Net π D test own binds (Claimed π Γ))
    (h : ∀ g (K : Crew Γ π) b ψ r z, K.Sure → Three g K b ψ r z → (∀ i, Clear Γ.Δ test (b.made g).d i) → Wins g (model₅ π D test own binds R₀ n.Qa n.Qs Qr) (tail r) z) :
    apartRate π Γ.ρ.N * passRate Γ test ≤ generated ∅ n Qr 1 R₀ fun x => relayed x.2 2 >>= tail := by
  have e : (mean ((apart π Γ.ρ.N).bind fun ok => (drawing (summed Γ.ρ Γ.ρ.N)).map (ok, ·)) fun a => ind (a.1 ∧ ∀ i, Clear Γ.Δ test a.2.2.1 i)).toReal =
      apartRate π Γ.ρ.N * passRate Γ test := by
    rw [apartRate, passRate, ← mean_ind, ← mean_ind_true, ← ENNReal.toReal_mul, ← mean_mul_const, mean_bind]
    simp only [mean_map, ind_and, mean_mul, mean_summed, clear_widen un, mean_const]
  rw [← e, generated, Env.Pr, ← mean_ind_true]
  refine ENNReal.toReal_mono (mean_ind_ne_top _ id) (le_of_not (E := id) ?_)
  rw [mean_bind]
  simp only [mean_map]
  refine whole s un pos sure tail _ _ (fun ok y => ind ¬ (ok ∧ ∀ i, Clear Γ.Δ test y.2.1 i)) (fun K y r z T sure ready => mean_le _ fun c hc => ind_mono (mt fun o => ?_))
    fun _ _ _ _ _ _ => mean_le _ fun _ _ => ind_mono fun _ c => c.1
  obtain ⟨_, -, e⟩ := (sat_ever (S := fun _ ok => ok) ready (fun g ⟨b, ψ, t, _, e, _⟩ => sat_bind.2 (sat_serve.2
    (h g K b ψ r z sure t fun i => (clear_widen un).1 (e ▸ o.2 i)))) c hc).2.some laws₅
  exact e
end Runs
open Runs

theorem needsBinding : NeedsBinding := fun Γ π _ _ D test n Qr R₀ m row _ un pos sure => by
  have e : rush (π := π) (D := D) (test := test) (own := True) (binds := False) m = fun x => relayed x.2 2 >>= fun r => next 2 r >>= fun r =>
      zeroEnd (firsts (r.1 0)) (firsts (r.1 1)) (firsts (r.1 2)) m r.2 := funext fun x => by rw [rush, relayed_succ, LawfulMonad.bind_assoc]; rfl
  rw [e]
  refine rate_le (sizes row) un pos sure _ fun g K b ψ r z sure h clear => ?_
  obtain ⟨y, ag, wait, said, agree⟩ := h.waits clear
  rw [next_eq (x := fun i => .four (b.com g _) (ag · i)) said fun _ => rfl]
  refine sat_bind.2 (sat_map.2 ((fourth_round wait agree fun _ => rfl).mono fun a w c => ?_))
  change Wins _ _ (zeroEnd (firsts (r.1 0)) (firsts (r.1 1)) (firsts (r.1 2)) m a.2) _
  rw [h.first, h.second, said]
  exact wins_zeroEnd (sizes row) sure c.1 False.elim
theorem needsOwnPlace : NeedsOwnPlace := fun Γ π _ _ D test n Qr R₀ m row _ un pos sure => by
  refine rate_le (sizes row) un pos sure _ fun g K b ψ r z sure h clear => ?_
  obtain ⟨y, ag, wait, said, agree⟩ := h.waits clear
  obtain ⟨y, st⟩ := r
  dsimp only at said ⊢
  rw [show firsts (y 0) = _ from h.first, show firsts (y 1) = _ from h.second, said]
  exact sat_bind.2 (gives_oracle.sat (sat_bind.2 ((gives_each (v := b.com g 0) fun _ => gives_oracle).sat
    ((fourth_round wait agree False.elim).bind fun _ _ c => wins_zeroEnd (sizes row) sure c.1 fun _ => rfl))))
theorem needsSignatures : NeedsSignatures := fun Γ π _ _ D test n Qr R R₀ m all => by
  rw [generated, Env.Pr, ← mean_ind_true, Model.game, mean_play]
  refine (congrArg _ (le_antisymm (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _)
    (le_mean _ fun id _ => le_mean _ fun kem _ => le_mean _ fun c hc => (ind_pos ?_).ge))).trans ENNReal.toReal_one
  obtain ⟨_, -, e⟩ := (sat_ever (P := fun _ => True) (S := fun _ ok => ok) (fun _ _ => trivial) (fun g _ => sat_bind.2 (sat_serve.2 (sat_bind.2 (gives_recorded.sat (by
    refine sat_bind.2 (gives_zeroSigned.sat (sat_pure.2 ?_))
    exact sat_forged rfl (fun _ => all ..) (by simp [numbered, Crew.start]) fun _ _ _ ⟨_, _, c⟩ => quiet_start _ _ _ _ _ c))))) c hc).2.some laws₅
  exact e

end Glaze.Game.Generated
