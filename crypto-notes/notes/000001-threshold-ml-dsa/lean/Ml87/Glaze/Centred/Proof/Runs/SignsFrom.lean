import Ml87.Glaze.Centred.Proof.Runs.SignsInstall
import Ml87.Glaze.Centred.Game.Proof.Honest.Whole
import Ml87.Glaze.Centred.Proof.Check.Listing
-- A copy of `Glaze.Centred.Proof.Runs.SignsFrom` at the constants of ML-DSA-87.
/-! # The honest network installs a file and signs, from the start state of one deal -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Run Fixed.Copy
open Named hiding only_map only_bind only_call only_serve only_via leaves_served marked
open Finset hiding image pi
namespace Signing
variable {Γ : Setting} {J : Job Γ} {last : Party Γ.ρ}

/-- The state of the game after the deal `d`. -/
def start (C : Finset (Party Γ.ρ)) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) : Config (scheme₇ (exact Γ)) :=
  ⟨⟨(k, d.estimate ∅), C.toList.map .corrupt⟩, fun i => (signing (exact Γ)).load ((dealt k d K i, fun _ => none), 0, fun _ => none), {}⟩
/-- The job under the name zero. -/
abbrev nameless (J : Job Γ) : Job Γ := { J with B := { J.B with name := some 0 } }
/-- Some table with a constant hash lets the direct run below give a valid signature. -/
theorem direct_signs {Qa Qs} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (fits : J.Fits Qa Qs) (B : 0 < J.B.blocks) (hl : last ∈ J.S)
    {bad : Party Γ.ρ → Prop} (good : ¬ bad last) {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ}
    (ok : ∀ i ∈ J.S, (Γ.row J.B.row).Passes (Γ.Δ.rest d J.S i) (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))) (K) :
    ∃ G : Answers₇ Γ, (∀ y, G y ∈ (laws₇ y).support) ∧ Blank G ∧ (∃ o, Fit (sampleInBall o) ∧ ∀ x, G.pub (.inl x) = o) ∧ (∀ z, G.pub (.inr z) = names z) ∧
      ∃ σ w, Run.accAt (fun x => G (.inl (.inl x))) k.pk J.M σ ∧ (some σ, w) ∈ (lawWith (direct G.low bad ((scheme₃ Γ).step · 0) J.S)
        (Prod.fst <$> (J.lead₂ (step := step₂) (k, d.estimate ∅) last).run.serve opened fun _ => none)
        (fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {})).support := by
  obtain ⟨o, σ, fit, G, sup, works, low, m⟩ := pool_signs (k := k) (sized _) spec fits.1 B even ok
  have run := Cpl.map_eq (f := Prod.fst) (f' := id) ((lead₃_cpl (J := J) (k := k) (d := d) (K := K) (bad := bad) honestChecks row sized
    (spec ▸ nearHaarTame _ Pingo.Scores.specNearHaar) sup fits.1 fits.2.1 fits.2.2.2.2 hl good).imp fun _ _ e => e.resolve_left fun f => f.2 works)
  rw [PMF.map_id] at run
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 (run ▸ m K last)
  have mem : (some σ, r.2.2) ∈ (lawWith (direct G bad ((scheme₃ Γ).step · 0) J.S) (Prod.fst <$> (J.lead₂ (step := step₂) (k, d.estimate ∅) last).run.serve opened
      fun _ => none) (fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {})).support := by
    rw [← marked_opened _ (fun _ => none, False), Functor.map_map, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, Prod.ext e rfl⟩
  have valid := (anyReplies Γ J last).2.2 G _ _ _ _ (fun _ _ => rfl) _ mem σ rfl
  refine ⟨fun | .inl z => G z | .inr z => names z, ?_, ⟨fun _ _ _ _ _ _ => congrFun low (.inr (.content ..)), fun _ _ => rfl⟩,
    ⟨o, fit, fun x => congrFun low (.inl x)⟩, fun _ => rfl, σ, _, ?_, mem⟩
  · rintro ((x | (x | x) | x) | x)
    exacts [sup (.inl x), sup (.inr (.inl (.inl x))), sup (.inr (.inl (.inr x))), sup (.inr (.inr x)), names_mem x]
  · have := valid.symm.trans ((reads_fixed G).accepts (H := fun x => G (.inl x)) (hash := (world₃ Γ).hash) (fun _ => rfl) k.pk J.M σ)
    exact of_eq_true ((PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_pure_iff ..).2 rfl)).symm
/-- If the matrix has even cosets, the rests of the members pass and the file is installed, some table lets the network return a valid signature. -/
theorem signs_from {Qa Qs Qr} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (spec : Γ.R = .spec) (rules : Γ.rules = Γ.Δ.steering)
    (centred : (Γ.row J.B.row).Centred) {kept} (file : Passable kept J.B.file) (fits : J.Fits Qa Qs) (B : 0 < J.B.blocks) (cap : #J.S ≤ Qr) (hl : last ∈ J.S)
    {C : Finset (Party Γ.ρ)} (good : last ∉ C) {k : Public} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2) {d : Deal Γ.ρ}
    (ok : ∀ i ∈ J.S, (Γ.row J.B.row).Passes (Γ.Δ.rest d J.S i) (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))) (K) :
    ∃ G : Answers₇ Γ, (∀ y, G y ∈ (laws₇ y).support) ∧ ∃ σ, Run.accAt (fun x => G (.inl (.inl x))) k.pk J.M σ ∧
      ∀ st, (∀ i, (i ∈ C → st i = some ((start C k d K).state i)) ∧ (i ∉ C → st i = none)) → ∃ c, (some σ, c) ∈
        (lawWith (Run.game G (model₇ (exact Γ) Qa Qs Qr)) (installing kept J last ((k, d.estimate ∅), st)) (start C k d K)).support := by
  obtain ⟨G, sup, blank, ⟨o, fit, hash⟩, rest, σ, w, valid, mem⟩ := direct_signs (J := nameless J) (bad := (· ∈ C)) row sized spec fits B hl good even ok K
  refine ⟨G, sup, σ, valid, fun st hst => ?_⟩
  have one := (opens_cpl G (bad := (· ∈ C)) (M := model₇ (exact Γ) Qa Qs Qr) (S := J.S) (x := .inr (.install J.B.row J.B.file kept)) (I := Installed) (I' := Installed)
    (code := ((scheme₇ (exact Γ)).step · 0)) (code' := ((scheme₇ (exact Γ)).step · 0)) (fun _ => (ite_self _).symm)
    ⟨fun _ => Installed, fun _ => id, fun _ => id, fun _ _ h => h, fun i _ w h => ⟨⟨trivial, nofun⟩, fun _ _ _ _ _ _ _ m =>
      (List.mem_cons.1 m).elim (fun e => by cases e; exact ⟨_, _, _, rfl⟩) (h _ _ _ _ _)⟩⟩ (pub := (k, d.estimate ∅))
    (u := (st, start C k d K)) (w := ((start C k d K).state, {}))
    ⟨fun i => by by_cases c : i ∈ C <;> simp [hst i, c], rfl, fun i => by by_cases c : i ∈ C <;> simp [hst i, c], funext fun _ => by simp [Log.Corrupt, start], rfl⟩
    fun _ _ _ _ _ m => by simp [start] at m).right (install_round (sn := (J.B.row, 0)) fun i _ =>
      install_passes hash rest fit (sized _) rules centred fits.2.2.2.2 file _)
  obtain ⟨r, hr⟩ := PMF.support_nonempty _
  obtain ⟨r', ⟨said, tied, logged⟩, shared, each⟩ := one.support hr
  have low := ((given_lead (J := nameless J) (sn := (J.B.row, 0)) rfl (k, d.estimate ∅) last fun _ => none).map (f := Prod.fst) (T := fun _ => True)).cpl
    (naming_cpl (bad := (· ∈ C)) (S := J.S) blank) (s := r'.2) (t := (fun i => ((dealt k d K i, fun _ => none), 0, fun _ => none), {}))
    ⟨fun i hi => by rw [(each i hi).2]; exact ⟨rfl, ⟨update_self .., nofun⟩, nofun⟩, fun _ => by rw [shared]; exact ⟨rfl, nofun⟩⟩
  rw [← lawWith_via] at low
  have two := Cpl.map_eq (f := Prod.fst) (f' := Prod.fst) (((fine_cpl G (fun _ => (ite_self _).symm) _
    (fine_naming (J := nameless J) (sn := (J.B.row, 0)) rfl fits cap (k, d.estimate ∅) last) tied logged).trans low).imp fun _ _ ⟨_, e, e'⟩ => e.1.trans e'.1)
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 (two ▸ (PMF.mem_support_map_iff ..).2 ⟨_, mem, rfl⟩)
  refine ⟨y.2.2, ?_⟩
  rw [installing, carrying, lawWith_map, lawWith_serve', PMF.map_comp]
  refine (PMF.mem_support_map_iff ..).2 ⟨y, (PMF.mem_support_bind_iff ..).2 ⟨r, hr, ?_⟩, Prod.ext e rfl⟩
  change y ∈ (lawWith _ (pure r.1 >>= _) r.2).support
  rw [pure_bind, said, (each last hl).1]
  exact hy
end Signing
open Signing

theorem signsDealt : SignsDealt := by
  intro ρ row L cut zero Γ D Qa Qs Qr C kept J last centred file fits B cap hl good
  obtain ⟨sized, -, sound⟩ := Centred.listSound ρ row L cut
  obtain ⟨R, sound⟩ := sound zero
  obtain ⟨A, even⟩ := Game.Path.exists_even
  obtain ⟨d, hd⟩ := (given (deal ρ) Γ.Δ.pass).support_nonempty
  obtain ⟨G, sup, σ, valid, mem⟩ := signs_from (Γ := Γ) (k := ((0, A), image A d.secret)) (d := d) row sized rfl rfl centred file fits B cap hl good even
    (sound.check d (given_passes (fun z => by simpa [z] using sound.rate) hd) J.S _ fits.1 fits.2.2.2.2) 0
  obtain ⟨c, mem⟩ := mem (fun i => @ite _ (i ∈ C) (@decidableMem _ (fun _ _ => propDecidable _) i C) (some _) none) fun _ => ⟨fun h => if_pos h, fun h => if_neg h⟩
  have pub : c.log.pub.1 = ((0, A), image A d.secret) := congrArg Prod.fst (lawWith_inv (h := Run.game G (model₇ D Qa Qs Qr))
    (Inv := fun c => c.log.pub = (((0, A), image A d.secret), d.estimate ∅))
    (fun x c e r m => (game_pub G _ x c r m).trans e) _ rfl _ mem)
  refine ENNReal.toReal_pos (pos_of_fixed_random sup _ True ?_) (PMF.apply_ne_top _ _)
  have all {γ : Type} [Fintype γ] [Nonempty γ] (x : γ) := PMF.mem_support_uniformOfFintype x
  rw [Model.game, fixed_seq]
  refine (PMF.mem_support_bind_iff ..).2 ⟨(some σ, c), (PMF.mem_support_bind_iff ..).2 ⟨(0, A), all _, (PMF.mem_support_bind_iff ..).2 ⟨d, hd,
    (PMF.mem_support_bind_iff ..).2 ⟨0, all _, (Run.fixed_serve ..).symm ▸ mem⟩⟩⟩, ?_⟩
  have lift {α : Type} (p : Run.Code₄ Γ α) : fixed G (onOracles p) = fixed G.low p := by
    induction p with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask x k ih => exact ih _
  refine (lift _).symm ▸ ((reads_fixed G.low).accepts (H := fun x => G (.inl (.inl x))) (hash := (world₃ Γ).hash) (fun _ => rfl) ..).symm ▸ ?_
  exact (PMF.mem_support_pure_iff ..).2 (eq_true (pub ▸ valid)).symm

end Glaze.Game.Generated
