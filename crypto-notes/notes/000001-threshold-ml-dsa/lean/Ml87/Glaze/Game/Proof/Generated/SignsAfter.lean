import Ml87.Glaze.Game.Proof.Generated.SignsAfterInside
import Ml87.Glaze.Game.Proof.Generated.SignsAfterRelay
import Ml87.Glaze.Game.Proof.Generated.ShiftTop
import Ml87.Glaze.Game.Proof.Generated.Top
import Ml87.Glaze.Game.Proof.Generated.Runs
-- A copy of `Glaze.Game.Proof.Generated.SignsAfter` at the constants of ML-DSA-87.
/-! # A generated key signs -/
noncomputable section
namespace Glaze.Game.Generated
open Common hiding Vec
open Common.KeyOnly hiding fixed_bind fixed_map game
open Common.Threshold Common.Threshold.Witness Function Classical JointTest Game.Run
open Finset hiding image pi
namespace After
variable {Γ : Setting} {test : ℕ → Pair → Prop} {binds : Prop} {α : Type} (G : Table₄ Γ) (M : Model (scheme₅ Γ test binds))

theorem world_law (p : Run.Code₄ Γ α) : (world₃ Γ).env.law p = lazy laws₃ p fun _ => none := by
  have e : (world₃ Γ).env = .random laws₃ :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  rw [e]; exact Env.law_random laws₃ p
/-- What the network holds at the start, and the state of the game. -/
def first (C : Finset (Party Γ.ρ)) : Held₅ Γ test binds × Config (scheme₅ Γ test binds) :=
  (fun i => if i ∈ C then some (fun _ => (none, {}), fun _ => none) else none,
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => (fun _ => (none, {}), fun _ => none), {}⟩)
theorem play_eq (C) (A : Adversary (scheme₅ Γ test binds) α) : M.play C A = (A ((), (first C).1)).serve M.answer (first C).2 := by
  simp only [Model.play, first, pure_bind]
/-- A table for the oracles of sessions, beside random oracles for key generation. -/
def host (y : _ ⊕ Ora₅ Γ.ρ) (T : (z : Ora₅ Γ.ρ) → Option z.Ans) : PMF (Hashes₅ Γ y × ((z : Ora₅ Γ.ρ) → Option z.Ans)) :=
  fixed G (Common.keeps Ora₅.law y T)
theorem fixed_host (p : Prog _ (Hashes₅ Γ) α) : fixed G (aside Ora₅.law p) = (lawWith (host G) p fun _ => none).map (·.1) := by
  rw [aside, fixed_map, Run.fixed_serve]; rfl
theorem host_oracles (p : Run.Code₄ Γ α) (T) : lawWith (host G) (onOracles p) T = (fixed G p).map (·, T) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, T) a).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _)
/-- The states that an honest key generation can end in under random oracles come under each table, in a game that mirrors the dealt start. -/
theorem relay_mem {C k d K last} (good : last ∉ C) (h : some (start C k d K).state ∈
    (lazy laws₃ (aside Ora₅.law ((fun r => ended r.1 r.2) <$> M.play C relay)) fun _ => none).support) :
    ∃ r ∈ (lawWith (host G) ((relaying (first C).1).serve M.answer (first C).2) fun _ => none).support, ∃ y, r.1.1.1 last = .loaded y ∧
      (y.k, centredPair y.u) = (k, d.estimate ∅) ∧ (fun i => (r.1.1.2 i).bind (·.2 y)) = (fun i => if i ∈ C then some ((start C k d K).state i) else none) ∧
      Mirrors y r.1.2 (start C k d K) := by
  have e (st) : relay ((), st) = (·.2) <$> relaying (Γ := Γ) (test := test) (binds := binds) st := by rw [relaying, _root_.map_bind]; rfl
  have quiet (y : _ ⊕ Ora₅ Γ.ρ) (T) (h : y.isRight) (_ : True) :
      Goes (R := Hashes₃ Γ) (fun _ => False) (fun _ => True) (Common.keeps Ora₅.law y T) := by
    rcases y with _ | z
    · cases h
    rw [Common.keeps]
    cases T z
    exacts [(Goes.sample _).all fun _ => trivial, trivial]
  have blank (i) : held (first C).1 (first (test := test) (binds := binds) C).2 i = (fun _ => (none, {}), fun _ => none) := by
    simp only [held, first]; split_ifs <;> rfl
  have run := goes_relaying M (C := C) (st := (first C).1) (c := (first C).2) ⟨fun i => blank i ▸ fun _ => rfl, fun i => by simp [first], rfl,
    fun i => by simp [first, Log.Corrupt], fun _ _ _ _ _ m => by simp [first] at m⟩ fun i => by rw [blank]
  rw [play_eq, e, serve_map, Functor.map_map, aside, Goes.closed (P := fun _ => True) (g := G)
    (((Goes.map (T := fun _ => True) run fun _ _ => trivial).serve quiet trivial).map fun _ _ => trivial), ← aside,
    fixed_host, lawWith_map, PMF.map_comp] at h
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨fresh, said⟩ := run.support _ _ r hr
  obtain ⟨y, sure, has⟩ : ∃ y, r.1.2.shared.Certified y ∧ ∀ i, (held r.1.1.2 r.1.2 i).2 y = some ((start C k d K).state i) := by
    simp only [Function.comp, ended, anyOf] at e
    split_ifs at e with c
    exact Option.some.inj e ▸ c.choose_spec
  obtain ⟨out, key, u⟩ := said last _ _ (has last)
  have bad (i) : (start C k d K).log.Corrupt i ↔ i ∈ C := by simp [start, Log.Corrupt]
  refine ⟨r, hr, y, out, Prod.ext key.symm (u.symm.trans (by simp [start, dealt, Deal.heldBy])), funext fun i => ?_, fun i hi => ?_,
    ⟨congrFun fresh.coins y, sure⟩, funext fun i => propext ((fresh.corrupt i).trans (bad i).symm), ?_,
    fun i => ⟨fun ⟨_, _, _, m⟩ => (nomatch (fresh.log _ _ _ _ _ m).1), fun ⟨_, _, _, m⟩ => by simp [start] at m⟩⟩
  · have := has i
    have kept := fresh.kept i
    rcases e : r.1.1.2 i with _ | s <;> simp only [held, e] at this kept
    · rw [if_neg (kept.1 trivial)]; rfl
    · rw [if_pos (by simpa using kept)]; exact this
  · have := has i
    rw [held, (fresh.kept i).2 (mt (bad i).2 hi)] at this
    refine this.trans ?_
    simp only [start, dealt, later₃, later₂, later_empty]
  · have : (under y r.1.2.log).events = [] := List.filterMap_eq_nil_iff.2 fun e he => by
      split
      exacts [((fresh.log _ _ _ _ _ he).2 _ _ rfl).elim, rfl]
    rw [inputs, this]
    simp [inputs, start]
/-- Each deal can come with `N` noises in `u₀`. -/
theorem mem_summed {ρ : Row} (row : ρ ∈ rows) {d} (hd : d ∈ (deal ρ).support) : d ∈ (summed ρ ρ.N).support := by
  obtain ⟨N, w₁, w₂, pos⟩ := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.N ∧ ρ.width.1 ≠ 0 ∧ ρ.width.2 ≠ 0 ∧ ∀ a ∈ ρ.α₀, 0 < a) ρ row
  suffices ∃ ψ : Fin ρ.N → Pair, (∀ l, ψ l ∈ (ownNoise ρ).support) ∧ (if ρ.α₀ = none then 0 else ∑ U, d.piece U + ∑ l, ψ l) = d.estimate ∅ by
    obtain ⟨ψ, hψ, e⟩ := this
    exact (PMF.mem_support_bind_iff ..).2 ⟨d, hd, (PMF.mem_support_bind_iff ..).2 ⟨ψ, mem_each hψ,
      (PMF.mem_support_pure_iff ..).2 (by rw [e, update_eq_self])⟩⟩
  rcases e : ρ.α₀ with _ | a
  · obtain ⟨s, -, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
    obtain ⟨v, hv, hd⟩ := (PMF.mem_support_bind_iff ..).1 hd
    cases (PMF.mem_support_pure_iff ..).1 hd
    rw [indep_eq_pi] at hv
    have := mem_pi.1 hv ∅
    simp only [Row.noise, if_true, e, Option.elim_none] at this
    exact ⟨0, fun _ => by rw [ownNoise, e]; exact (PMF.mem_support_pure_iff ..).2 rfl, ((PMF.mem_support_pure_iff ..).1 this).symm⟩
  · have root : √((a : ℝ) / ρ.m) ≠ 0 := Real.sqrt_ne_zero'.2 (div_pos (by exact_mod_cast pos a e) (by exact_mod_cast Nat.succ_pos _))
    refine ⟨Pi.single ⟨0, N⟩ (d.estimate ∅ - ∑ U, d.piece U), fun l => ?_, by simp⟩
    rw [ownNoise, e]
    exact (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => (Gauss.gauss_pos (mul_ne_zero root (Rat.cast_ne_zero.2 w₁)) ..).ne',
      (PMF.mem_support_bind_iff ..).2 ⟨_, mem_each fun _ => (Gauss.gauss_pos (mul_ne_zero root (Rat.cast_ne_zero.2 w₂)) ..).ne',
        (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
/-- **A deal whose rests pass gives a key that signs**, in each setting with the printed rotation. -/
theorem signs_deal (law : Completes) {R₀ Qa Qs Qr C} {J : Job Γ} {last} (row : Γ.ρ ∈ rows) (sized : Γ.Δ.OnRows) (lt : Γ.ρ.T < Γ.ρ.N) (spec : Γ.R = .spec)
    (un : Unweighted Γ.Δ) (checks : Checks Γ.Δ test) (runs : 0 < R₀) (fits : J.Fits Qa Qs) (B : 0 < J.B) (cap : #J.S ≤ Qr) (hl : last ∈ J.S)
    (good : last ∉ C) {a : Rho × Mat} (even : Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 a.2) {d} (hd : d ∈ (deal Γ.ρ).support)
    (clear : ∀ i, Clear Γ.Δ test d i) :
    0 < (world₃ Γ).Pr (aside Ora₅.law ((model₅ Γ test True R₀ Qa Qs Qr).game C (fun y g => y.elim (pure False) fun y => do
      pure ((← onOracles (accepts (world₃ Γ).hash 75 y.1.k.pk J.M y.2)) ∧ g.shared.Certified y.1 ∧ y.1.k = (a, image a.2 d.secret)))
      (signingAfter J last))) := by
  have hx : (a, d, 0) ∈ (drawing (summed Γ.ρ Γ.ρ.N)).support := (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_bind_iff ..).2 ⟨_, mem_summed row hd,
      (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩⟩
  let d' := shift d (centredPair (modPair (d.estimate ∅)) - d.estimate ∅)
  have key : image a.2 d'.secret = image a.2 d.secret := by
    rw [Join.secret_shift, image_sub, image_sub, sub_eq_self, sub_eq_zero]
    simp only [image, centredPair, modPair, modq_centred]
  obtain ⟨G, sup, σ, valid, mem⟩ := signs_from (k := (a, image a.2 d'.secret)) (d := d') row sized spec fits cap B hl good even
    (fun i hi => checks _ _ ((Join.rest_shift un ..).symm ▸ clear i J.S fits.1 fits.2.2.2.2 hi)) 0
  obtain ⟨r, hr, y, out, pub, bad, m⟩ := relay_mem G (model₅ Γ test True R₀ Qa Qs Qr) (k := (a, image a.2 d'.secret)) (d := d') (K := 0) good
    (((world_law _).symm.trans (law.1 Γ test C R₀ Qa Qs Qr row lt un runs)) ▸ (PMF.mem_support_map_iff ..).2 ⟨_, hx, if_pos clear⟩)
  obtain ⟨u, hu, sure⟩ := inside_mem (R₀ := R₀) G (h := host G) (fun _ _ => rfl) (only_network _) (u := (r.1.2, r.2)) m mem
  refine ENNReal.toReal_pos (fun z => pos_of_fixed sup _ True ?_ ((congrFun (congrArg DFunLike.coe (world_law _)) True).symm.trans z))
    (PMF.apply_ne_top _ _)
  refine (fixed_host G _).symm ▸ ?_
  rw [Model.game, play_eq]
  refine (PMF.mem_support_map_iff ..).2 ⟨(True, u.2), mem_lawWith_seq.2 ⟨((some (y, σ), u.1), u.2), ?_, ?_⟩, rfl⟩
  · rw [signingAfter, ← LawfulMonad.bind_assoc, serve_seq]
    refine mem_lawWith_seq.2 ⟨r, hr, ?_⟩
    simp only [out, pub, bad]
    rw [serve_map, lawWith_map, lawWith_serve', PMF.map_comp]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, hu, rfl⟩
  · simp only [Option.elim_some]
    rw [lawWith_seq, host_oracles, show y.k = _ from congrArg Prod.fst pub, valid]
    erw [PMF.pure_map, PMF.pure_bind]
    exact mem_lawWith_pure.2 (by simp [sure, key])
end After

theorem signsAfter_of : Completes → SignsAfter := by
  intro law ρ row lt L R₀ Qa Qs Qr C J last runs fits B cap hl good a even d hd
  have same : {d | ∀ i, Clear (ρ.familyDealer L) (tried ρ) d i} = {d | (ρ.familyDealer L).pass d} :=
    Set.ext fun d => ⟨fun h S c l i hi => h i S c l hi, fun h i S c l hi => h S c l i hi⟩
  have rate : 1 / 1.1 ≤ ((deal ρ).toOuterMeasure {d | ∀ i, Clear (ρ.familyDealer L) (tried ρ) d i}).toReal := law.2 ρ row L
  have pass : (ρ.familyDealer L).pass d := given_passes (fun z => by rw [same, z] at rate; norm_num at rate) hd
  exact After.signs_deal (Γ := ρ.written L) law row (familySizes.2.1 ρ row L) lt rfl (unweighted_cut ρ L) (checks_tried row L) runs fits B cap hl good even
    (support_given_subset hd) fun i S c l hi => pass S c l i hi
theorem signsAfter : SignsAfter := signsAfter_of completes

end Glaze.Game.Generated
