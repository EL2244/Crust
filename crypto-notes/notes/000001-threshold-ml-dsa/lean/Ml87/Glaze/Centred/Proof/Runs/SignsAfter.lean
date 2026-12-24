import Ml87.Glaze.Centred.Proof.Runs.SignsFrom
import Ml87.Glaze.Centred.Proof.Runs.SignsRelay
import Ml87.Glaze.Centred.Proof.Runs.Ends
-- A copy of `Glaze.Centred.Proof.Runs.SignsAfter` at the constants of ML-DSA-87.
/-! # A generated key signs -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked only_sample
open Finset hiding image pi
open Gyre.Links (Primitives closed)
namespace Signing

/-- A result that can come under random oracles can come under a table of possible answers. -/
theorem table_of_lazy {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : (z : Z) → Option (V z))
    (hT : ∀ z v, T z = some v → v ∈ (ν z).support) {a : α} (h : a ∈ (lazy ν p T).support) :
    ∃ g : (z : Z) → V z, (∀ z, g z ∈ (ν z).support) ∧ (∀ z v, T z = some v → g z = v) ∧ a ∈ (fixed g p).support := by
  induction p generalizing T with
  | ret b =>
    refine ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z => ?_, fun z v e => by simp [e], h⟩
    dsimp only
    cases e : T z
    exacts [(ν z).support_nonempty.some_mem, hT _ _ e]
  | draw l k ih =>
    obtain ⟨b, hb, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    exact (ih b T hT h).imp fun g e => ⟨e.1, e.2.1, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, e.2.2⟩⟩
  | ask x k ih =>
    rw [lazy] at h
    split at h
    · next v c => exact (ih v T hT h).imp fun g e => ⟨e.1, e.2.1, by rw [fixed, e.2.1 x v c]; exact e.2.2⟩
    · next c =>
      obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      refine (ih v _ (fun z w m => ?_) h).imp fun g e => ⟨e.1, fun z w m => e.2.1 z w ?_, by rw [fixed, e.2.1 x v (update_self ..)]; exact e.2.2⟩
      · by_cases i : z = x
        · subst i; cases (update_self ..).symm.trans m; exact hv
        · exact hT z w (by rwa [update_of_ne i] at m)
      · rwa [update_of_ne]
        rintro rfl
        cases c.symm.trans m
theorem zero_summed (ρ : Row) (h : ℕ) : (⟨0, 0⟩ : Deal ρ) ∈ (summed ρ h).support := by
  have own : (0 : Pair) ∈ (ownNoise ρ).support := by
    rw [ownNoise]
    cases ρ.α₀
    · exact (PMF.mem_support_pure_iff ..).2 rfl
    · rw [Option.elim_some, PMF.mem_support_iff]; exact Centred.wide_zero ρ _
  refine (PMF.mem_support_bind_iff ..).2 ⟨_, Centred.zero_deal ρ, (PMF.mem_support_bind_iff ..).2 ⟨fun _ => 0, mem_each fun _ => own, ?_⟩⟩
  exact (PMF.mem_support_pure_iff ..).2 (by simp)
variable {Γ : Setting} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.sig.Sig] {test : ℕ → Pair → Prop} {C : Finset (Party Γ.ρ)}
theorem given_play {D : Draws Γ.Δ Γ.R} (g : Answers₅ Γ π) (M : Model (scheme₅ π D test)) : Given (·.isRight) (fun x v => v = g x)
    (fun r => Fresh C r.1.2.2 r.2 ∧ ∀ i, Fair₅ (fun k u => k = ((r.1.1.1.rho, r.1.1.2.2), r.1.1.1.t) ∧ u = r.1.1.1.u) (fun _ => True) (held r.1.2.2 r.2 i))
    (M.play C relay) := by
  have shut {α : Type} (p : Prog Empty Gyre.Links.Nil α) : Given (·.isRight) (fun x v => v = g x) (fun _ => True) (closed p) := by
    induction p with
    | ret a => trivial
    | draw l k ih => exact fun b _ => ih b
    | ask x => exact x.elim
  simp only [Model.play, LawfulMonad.bind_assoc, pure_bind]
  refine Given.next (.loop fun _ => shut _) fun _ => Given.next (.loop fun _ => shut _) fun _ => given_relay M
    ⟨fun i => by simp, rfl, fun i => by simp [Log.Corrupt], fun _ _ _ _ _ m => by simp at m⟩ fun i => ?_
  simp only [held]
  split_ifs <;> exact ⟨nofun, rfl, nofun⟩
/-- **A deal whose rests pass gives a key that signs.** -/
theorem signs_after {R₀ Qa Qs Qr kept} {J : Job Γ} {last} (row : Γ.ρ ∈ rows) (lt : Γ.ρ.T < Γ.ρ.N) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec)
    (rules : Γ.rules = Γ.Δ.steering) (un : Unweighted Γ.Δ) (checks : Checks Γ.Δ test) (clear : ∀ i, Clear Γ.Δ test ⟨0, 0⟩ i) (sure : Sure π)
    (keys : 0 < apartRate π Γ.ρ.N) (runs : 0 < R₀) (centred : (Γ.row J.B.row).Centred) (file : Passable kept J.B.file) (fits : J.Fits Qa Qs)
    (B : 0 < J.B.blocks) (cap : #J.S ≤ Qr) (hl : last ∈ J.S) (good : last ∉ C) :
    0 < (model₅ π (exact Γ) test R₀ Qa Qs Qr).adv (.random laws₅) C (fun y _ => y.2.2.elim (pure False)
      (accepts (fun b => call (R := Hashes₅ Γ π) (.inl (.inl (.inl b)))) 75 (Public.pk ((y.1.rho, y.2.1), y.1.t)) J.M)) (signingAfter (π := π) kept J last) := by
  obtain ⟨A, even⟩ := Game.Path.exists_even
  let k : Public := ((0, A), image A (⟨0, 0⟩ : Deal Γ.ρ).secret)
  obtain ⟨G₇, sup₇, σ, valid, mem⟩ := signs_from (k := k) (d := ⟨0, 0⟩) row sized spec rules centred file fits B cap hl good even
    (fun i hi => checks _ _ (clear i _ _ fits.1 fits.2.2.2.2 hi)) 0
  have all {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) := PMF.mem_support_uniformOfFintype x
  have ends := (congrArg (some (start C k ⟨0, 0⟩ 0).state ∈ ·.support) (completes Γ π (exact Γ) test C R₀ Qa Qs Qr row lt un runs sure)).mpr (by
    refine (PMF.mem_support_bind_iff ..).2 ⟨True, fun z => by simp [apartRate, z] at keys, (PMF.mem_support_map_iff ..).2 ⟨((0, A), ⟨0, 0⟩, 0), ?_, ?_⟩⟩
    · exact (PMF.mem_support_bind_iff ..).2 ⟨_, all _, (PMF.mem_support_bind_iff ..).2 ⟨_, zero_summed _ _, (PMF.mem_support_bind_iff ..).2
        ⟨_, all _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
    have u : centredPair (modPair 0) = 0 := Prod.ext (funext fun _ => by simp [centredPair, modPair, modq, Common.centred])
      (funext fun _ => by simp [centredPair, modPair, modq, Common.centred])
    have s : shift (⟨0, 0⟩ : Deal Γ.ρ) 0 = ⟨0, 0⟩ := by simp [shift]
    dsimp only
    rw [if_pos ⟨trivial, clear, fun _ => by simp [modq, Common.centred], fun _ => by simp [modq, Common.centred]⟩, Pi.zero_apply, u, sub_zero]
    simp only [Keyed.begun, begun₃, begun, s]
    rfl)
  rw [Env.law_random] at ends
  obtain ⟨g, sup, -, ends⟩ := table_of_lazy laws₅ _ _ (fun _ _ e => by cases e) ends
  let G : Answers₅ Γ π := fun | .inl z => G₇ z | .inr z => g (.inr z)
  rw [Witness.fixed_map, ← (given_play g _).table (g' := G) fun | .inr _, _ => rfl] at ends
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 ends
  obtain ⟨fresh, fair⟩ := (given_play G _).results r hr
  have has (i) : r.1.1.2.1 ∈ (held r.1.2.2 r.2 i).2.2.1.loaded ∧ (held r.1.2.2 r.2 i).2.2.2 r.1.1.2.1 = some ((start C k ⟨0, 0⟩ 0).state i) := by
    simp only [anyOf] at e
    split_ifs at e with c
    exact Option.some.inj e ▸ c.choose_spec i
  obtain ⟨_, ⟨key, rfl⟩, u⟩ := (fair last).2.2 _ _ (has last).2
  have pub : (((r.1.1.1.rho, r.1.1.2.2), r.1.1.1.t), centredPair r.1.1.1.u) = (k, (⟨0, 0⟩ : Deal Γ.ρ).estimate ∅) :=
    Prod.ext key.symm (u.symm.trans (by simp [start, dealt, Deal.heldBy]))
  have bad (i) : (start C k ⟨0, 0⟩ 0).log.Corrupt i ↔ i ∈ C := by simp [start, Log.Corrupt]
  obtain ⟨c, mem⟩ := mem (fun i => (r.1.2.2 i).bind (·.2.2.2 r.1.1.2.1)) fun i => ⟨fun hi => by
    have := (has i).2
    rcases e : r.1.2.2 i with _ | s
    exacts [((fresh.kept i).1 e hi).elim, by simpa only [held, e, Option.getD_some, Option.bind_some] using this], fun hi => by rw [(fresh.kept i).2 hi]; rfl⟩
  obtain ⟨c', mem⟩ := inside_mem (R₀ := R₀) G (only_installing ..) (c := r.2) (kid := r.1.1.2.1) ⟨fun i hi => by
      have := has i
      rw [held, (fresh.kept i).2 (mt (bad i).2 hi)] at this
      exact ⟨this.1, this.2.trans (by simp only [start, dealt, later₇, later₃, later₂, later_empty])⟩,
    congrFun fresh.coins _, funext fun i => propext ((fresh.corrupt i).trans (bad i).symm), by
      have : (under r.1.1.2.1 r.2.log).events = [] := List.filterMap_eq_nil_iff.2 fun e he => by
        split
        exacts [((fresh.log _ _ _ _ _ he).2 _ _ rfl).elim, rfl]
      rw [inputs, this]
      simp [inputs, start],
    fun i => ⟨fun ⟨_, _, _, m⟩ => (nomatch (fresh.log _ _ _ _ _ m).1), fun ⟨_, _, _, m⟩ => by simp [start] at m⟩⟩ mem
  refine ENNReal.toReal_pos (pos_of_fixed_random (g := G) (fun | .inl z => sup₇ z | .inr z => sup (.inr z)) _ True ?_) (PMF.apply_ne_top _ _)
  have play (M : Model (scheme₅ π (exact Γ) test)) : M.play C (signingAfter kept J last) = M.play C relay >>= fun r => ((r.1.1.1, r.1.1.2.2, ·) <$>
      (installing kept J last ((((r.1.1.1.rho, r.1.1.2.2), r.1.1.1.t), centredPair r.1.1.1.u), fun i => (r.1.2.2 i).bind (·.2.2.2 r.1.1.2.1))).via
        (inside r.1.1.2.1)).serve M.answer r.2 := by
    simp only [Model.play, signingAfter, serve_seq, LawfulMonad.bind_assoc]
  rw [Model.game, play, fixed_seq, fixed_seq]
  refine (PMF.mem_support_bind_iff ..).2 ⟨((r.1.1.1, r.1.1.2.2, some σ), c'), (PMF.mem_support_bind_iff ..).2 ⟨r, hr, ?_⟩, ?_⟩
  · rw [pub, Run.fixed_serve, lawWith_map]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩
  · dsimp only
    rw [Option.elim_some, (reads_fixed G).accepts (H := fun x => G₇ (.inl (.inl x))) (fun _ => rfl), show (_, r.1.1.1.t) = k from key.symm]
    exact (PMF.mem_support_pure_iff ..).2 (eq_true valid).symm
end Signing

theorem signsAfter : SignsAfter := fun ρ row fixed L _ _ _ _ _ _ _ _ _ _ _ sure =>
  Signing.signs_after (Γ := L.setting ρ.cut) row ((by decide +kernel : ∀ ρ ∈ rows, ρ.fixed → ρ.T < ρ.N) ρ row fixed) (Centred.listSound ρ row L _).1 rfl rfl
    ((Centred.weightsServe ρ row).2.1 L) (Centred.listSound ρ row L _).2.1
    (fun i S r _ _ _ => (congrArg (ρ.passes r) (Centred.rest_zero (Centred.weightsServe ρ row).2.2 S i)).mpr (Centred.passes_zero row r)) sure

end Glaze.Game.Generated
