import Ml87.Glaze.Game.Proof.Engine.SignsGlaze
import Ml87.Glaze.Game.Witness.ForgedWhole
-- A copy of `Glaze.Game.Proof.Generated.SignsAfterKey` at the constants of ML-DSA-87.
/-! # The honest network signs from the start state of one given deal -/
noncomputable section
namespace Glaze.Game.Generated.After
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map
open Common.Threshold Common.Threshold.Witness Common.Subgaussian Function Classical JointTest Game.Run Prem Game.Path
open Finset hiding image pi
variable {Γ : Setting} {J : Job Γ} {last : Party Γ.ρ}

/-- The state of the game over ideal coins after the deal `d`. -/
def start (C : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : Config (scheme₃ Γ) :=
  ⟨⟨(k, d.estimate ∅), C.toList.map .corrupt⟩, fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {}⟩
/-- If the matrix has even cosets and the rests of the members pass, some table lets the network return a valid signature. -/
theorem signs_from {Qa Qs Qr} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (fits : J.Fits Qa Qs) (cap : #J.S ≤ Qr) (B : 0 < J.B) (hl : last ∈ J.S)
    {C : Finset (Party Γ.ρ)} (good : last ∉ C) {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ}
    (ok : ∀ i ∈ J.S, let x := Γ.Δ.rest d J.S i; Short (Γ.Δ.shape #J.S x) ∧ ((Γ.row #J.S).checked x (Γ.Δ.shape #J.S x)).Passes 60 54.9 0.0159925) (K) :
    ∃ G : Table₄ Γ, (∀ y, G y ∈ (laws₃ y).support) ∧ ∃ σ, fixed G (accepts (world₃ Γ).hash 75 k.pk J.M σ) = pure True ∧
      some σ ∈ ((lawWith (game G (model₃ Γ Qa Qs Qr)) (J.network₃ last ((k, d.estimate ∅),
        fun i => if i ∈ C then some ((start C k d K).state i) else none)) (start C k d K)).map (·.1)).support := by
  obtain ⟨o, fit⟩ := exists_fit_out
  let g : Table Γ := fun | .inl _ => o | .inr z => z.law.support_nonempty.some
  obtain ⟨σ, hσ⟩ := trial_mem (sized _) fits.1 (k := k) even fit (fun i hi => (ok i hi).2)
    (fun i hi => possible_of_fail (sized _) (signer (sized _) even (ok i hi).2 fit).honest.1.2.2.1 (spec ▸
      ((Qty.figured .spec Pingo.Scores.specNearHaar _ (sized #J.S)).fail _ _ (ok i hi).1 fit (room (sized _) (ok i hi).2 fit)).trans
        (ENNReal.ofReal_le_ofReal (by norm_num)))) (g := g) fun _ => rfl
  obtain ⟨G, sup, works, x, hx, m⟩ := OnEngine.Stored.signed_any (Witness.rows_block _ row).1 B
    (fun | .inl _ => PMF.mem_support_uniformOfFintype (α := Out) _ | .inr z => z.law.support_nonempty.some_mem) hσ
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((lead₃_cpl (J := J) (k := k) (d := d) (K := K) (bad := (· ∈ C)) honestChecks row sized
    (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) sup fits.1 fits.2.1 fits.2.2.2.2 hl good).imp fun _ _ e => e.resolve_left fun f => f.2 works)
  rw [PMF.map_id] at run
  let pub := (k, d.estimate ∅)
  let lead := Prod.fst <$> (J.lead₂ (step := step₂) pub last).run.serve opened fun _ => none
  obtain ⟨w, hw⟩ : ∃ w, (some σ, w) ∈ (lawWith (direct G (· ∈ C) ((scheme₃ Γ).step · 0) J.S) lead ((start C k d K).state, {})).support := by
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (run ▸ (show some σ ∈ (poolAt₃ G J k d K last).support from
      (PMF.mem_support_bind_iff ..).2 ⟨x, hx, m (coinsAt G J K last x)⟩))
    refine ⟨r.2.2, ?_⟩
    simp only [lead]
    rw [← marked_opened _ (fun _ => none, False), Functor.map_map, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, Prod.ext e rfl⟩
  refine ⟨G, sup, σ, (anyReplies Γ J last).2.2 G pub _ _ _ (fun _ _ => rfl) _ hw σ rfl, ?_⟩
  have tie := Cpl.map_eq (f := (·.1)) (f' := (·.1)) ((fine_cpl G (bad := (· ∈ C)) (pub := pub)
    (code := ((scheme₃ Γ).step · 0)) (fun _ => (ite_self _).symm) lead ((fine_map _).2 (fine_lead₃ fits cap pub last).1)
    (u := (fun i => if i ∈ C then some ((start C k d K).state i) else none, start C k d K)) (w := ((start C k d K).state, {}))
    ⟨fun _ => by dsimp only; split_ifs <;> rfl, rfl, fun _ => by simp, funext fun _ => by simp [Log.Corrupt, start], rfl⟩
    fun _ _ _ _ _ m => by simp [start] at m).imp fun _ _ e => e.1)
  rw [Job.network₃, carrying, lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp]
  exact tie ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hw, rfl⟩
/-- Each command is a request to sign. -/
def Asks {τ : Types} {β : Type} (x : Command τ ⊕ β) : Prop := ∀ t, x = .inl t → ∃ r, t = .sign r
/-- The moves of the honest network. -/
def Sent : Move (scheme₃ Γ) → Prop | .step _ run x => run = 0 ∧ Asks x | .corrupt _ => False | _ => True
theorem only_state {Q σ β : Type} {R : Q → Type} {ok : Q → Prop} {n : ℕ} {f : Fin n → StateT σ (Prog Q R) β} (h : ∀ i s, Only ok (f i s)) (s) :
    Only ok (each n f s) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih => exact only_bind (p := f 0 s) (h 0 s) fun r => only_bind (p := each n (fun i => f i.succ) r.2) (ih (fun _ => h _) _) fun _ => trivial
theorem only_obey {α : Type} (i) (p : Calls₃ Γ α) : Only Sent (Rounds.obey (S := scheme₃ Γ) i p) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨trivial, ih⟩
    | inr x => rw [Rounds.obey]; exact ⟨trivial, fun r => by cases r; exacts [trivial, ih _]⟩
theorem only_network (x) : Only Sent (J.network₃ last x) := by
  obtain ⟨done, later, -, e, only⟩ := Witness.lead₂_shape (J := J) x.1 last
  have lead : Only (fun y => ∀ x, y = .round x → Asks x) (J.lead₂ (step := step₂) x.1 last).run := by
    rw [e]
    refine only_seq (only_round ?_) fun _ => via_self later.run ▸ only_via only fun y h => only_call ?_
    · rintro _ ⟨⟩ _ ⟨⟩; exact ⟨_, rfl⟩
    · rintro _ rfl _ rfl; cases h.1
  refine only_map (only_serve (P := fun y => ∀ x, y = .round x → Asks x) (only_map (only_serve lead ?_ _)) ?_ _)
  · rintro ((y | y) | y | y) m h
    iterate 2 exact only_map (only_call nofun)
    · cases y <;> first | exact only_map (only_call nofun) | trivial
    · refine only_map (only_call ?_)
      rintro _ ⟨⟩ t e
      cases y <;> cases e
      exact h _ rfl _ rfl
  · rintro (y | y | y) st h
    iterate 2 exact only_map (only_call trivial)
    refine only_state (fun i st => ?_) st
    split_ifs
    · unfold deliver
      cases st i
      exacts [only_map (only_call ⟨rfl, h _ rfl⟩), only_bind only_sample fun _ => only_bind (only_obey ..) fun _ => trivial]
    · trivial

end Glaze.Game.Generated.After
