import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.EngineWitness.Calm
import MoulinUnaided.Proof.EngineWitness.Copy
import MoulinUnaided.Proof.EngineWitness.Decl
import MoulinUnaided.Proof.EngineWitness.Own
import MoulinUnaided.Proof.EngineWitness.Sum
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset MoulinUnaided.Engine.Witness.Calm
open scoped ENNReal
variable {G : Setup} {α β σ : Type} {exact : Bool}

theorem padOf_onto (y : O) : ∃ v, padOf v = pos QK y := by
  let N (c : Cell) : ℕ := (co y c % QK).toNat
  refine ⟨fun k c => if k = 0 then (N c : Moulin.Fp) else if k = 1 then (N c / Moulin.P : ℕ) else (N c / Moulin.P / Moulin.P : ℕ), ?_⟩
  unfold padOf pos onCo poly
  refine sum_congr rfl fun i hi => congrArg (· • _) ?_
  have hi' : i < 16384 := by simpa using hi
  have h0 : (0 : ℤ) < QK := by norm_num [QK, π0, π1, π2]
  have h1 := Int.emod_nonneg (co y i) h0.ne'
  have h2 := Int.emod_lt_of_pos (co y i) h0
  have e : (N ⟨i, hi'⟩ : ℤ) = co y i % QK := Int.toNat_of_nonneg h1
  beta_reduce
  rw [dif_pos hi', ← e]
  rw [← e] at h2
  generalize N ⟨i, hi'⟩ = n at h2 ⊢
  rw [if_pos rfl, if_neg (by decide), if_pos rfl, if_neg (by decide), if_neg (by decide), ZMod.val_natCast, ZMod.val_natCast,
    ZMod.val_natCast]
  norm_num [QK, π0, π1, π2, Moulin.P] at h2 ⊢
  omega

variable (v : Body G → Fin 192 → Cell → Fq)
def namer (h : Network G σ) : Network G (Bool × σ) := fun m w =>
  (h m w.2).map fun r => (if w.1 then { r.1 with held := v r.1.body } else r.1, false, r.2)
theorem flows_namer (h : Network G σ) (p : PartyProg G α) : ∀ s,
    (flows exact (namer v h) p (false, s)).map (fun r => (r.1, r.2.2)) = flows exact h p s := by
  induction p with
  | ret a => exact fun s => PMF.pure_map _ _
  | coin n k ih => exact fun s => (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun i => ih i s))
  | ask x k ih =>
    cases x with
    | draw l => exact fun s => (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext fun i => ih i s))
    | send m =>
      intro s
      refine (PMF.map_bind _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
      exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
theorem flows_naming (h : Network G σ) (p : PartyProg G α) (s : σ) :
    (flows exact (namer v h) p (true, s)).map (fun r => (r.1, r.2.2)) = flows exact h (naming v p) s := by
  induction p with
  | ret a => exact PMF.pure_map _ _
  | coin n k ih => exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext ih))
  | ask x k ih =>
    cases x with
    | draw l => exact (PMF.map_bind _ _ _).trans (congrArg (PMF.bind _) (funext ih))
    | send m =>
      refine (PMF.map_bind _ _ _).trans ((PMF.bind_map _ _ _).trans ?_)
      exact congrArg (PMF.bind _) (funext fun r => flows_namer v h _ r.2)
theorem same_naming {p p' : PartyProg G α} (h : Same exact p p') : Same exact (naming v p) (naming v p') := fun σ H s => by
  rw [← flows_naming, ← flows_naming, h]
theorem naming_quiet_bind {q : PartyProg G β} (hq : Quiet q) (f : β → PartyProg G α) :
    naming v (q >>= f) = q >>= fun b => naming v (f b) := by
  induction q with
  | ret b => rfl
  | coin n k ih => exact congrArg (Prog.coin n) (funext fun i => ih i (hq i))
  | ask x k ih =>
    cases x with
    | draw l => exact congrArg (Prog.ask (Port.draw l)) (funext fun z => ih z (hq.2 z))
    | send m => exact absurd hq.1 (by simp)
attribute [local irreducible] unif taped drawn family in
theorem lifts_named (D : Scene G) (g : Coin) (v : Party G → Body G → Fin 192 → Cell → Fq) :
    honestRun D g (fun j => .mk (naming (v j) (do D.party j (← drawn j) : Steps G _).run)) =
      (lawD false (family taped)).bind fun τ => (PMF.uniformOfFintype (Party G → Fin 3 → Coins G)).bind fun c =>
        honestRun D g fun j => .mk (naming (v j) ((τ j).replay D j ∅ (c j)).run) := by
  let q (j : Party G) : PartyProg G (Tape G × (Fin 3 → Coins G)) := taped j >>= fun τ => (τ, ·) <$> unif (Fin 3 → Coins G)
  have hq (j) : Quiet (q j) := (quiet_taped j).bind fun _ => (Quiet.unif _).map _
  let f (j : Party G) (x : Tape G × (Fin 3 → Coins G)) : PartyProg G (Option (Kept G)) :=
    (if j ∈ D.t.old then (.mk (naming (v j) (x.1.replay D j ∅ x.2).run) : Steps G _) else newcomer j (D.t.to.getD 0)).run
  have h1 (j) : Same false (if j ∈ D.t.old then (.mk (naming (v j) (do D.party j (← drawn j) : Steps G _).run) : Steps G _)
      else newcomer j (D.t.to.getD 0)).run (q j >>= f j) := by
    by_cases hj : j ∈ D.t.old
    · simp only [f, if_pos hj]
      show Same false (naming _ _) (q j >>= fun x => naming (v j) (x.1.replay D j ∅ x.2).run)
      rw [← naming_quiet_bind _ (hq j), ← run_pair (taped j) (unif (Fin 3 → Coins G)) fun τ c => τ.replay D j ∅ c]
      exact same_naming _ fun σ h u => (copied G D j false σ h u).symm
    · simp only [f, if_neg hj]
      exact (Same.drop (hq j) _).symm
  refine (lawD_together_same _ _ _ h1).trans ((lawD_together_quiet _ _ 31 q hq f).trans ?_)
  rw [lawD_family_pair, PMF.bind_bind]
  exact congrArg _ (funext fun τ => PMF.bind_map _ _ _)

section
variable (τ : Tape G) (D : Scene G) (j : Party G) (p : O)
theorem binds_pad (γ : O) (z : Moulin.Engine.Part G → O) :
    D.Binds {j} 1 γ (({ τ with pad := p } : Tape G).sent D j γ) z ↔ D.Binds {j} 1 γ (τ.sent D j γ) z :=
  binds_of_fields D γ _ _ z fun l _ hk => ⟨sent_pad τ j D γ p (by
    rcases l with _ | _ | _ | _ | r | _
    case ko => exact absurd rfl (hk r)
    all_goals simp [Field.step]), sent_pad τ j D γ p (by simp [Field.step])⟩
theorem goes_pad (γ : O) : ({ τ with pad := p } : Tape G).Goes D j γ ↔ τ.Goes D j γ :=
  and_congr .rfl (and_congr .rfl (and_congr .rfl (binds_pad τ D j p γ _)))
theorem step_pad (γ : O) {n : ℕ} (hn : n ≠ 2) :
    (fun f : Moulin.Engine.Field G => if f.step = n then ({ τ with pad := p } : Tape G).sent D j γ f else 0) =
      fun f => if f.step = n then τ.sent D j γ f else 0 := funext fun f => by
  split_ifs with h
  exacts [sent_pad τ j D γ p (h ▸ hn), rfl]
attribute [local irreducible] cell uncell cen pos near cut E2 Scene.proj Scene.J Scene.third Scene.shows program
  Scene.exchange Scene.back Scene.weigh Scene.Ξ Scene.map Scene.Binds Scene.answer Scene.err Scene.E6 Scene.E7 size challenge
  opening Moulin.Engine.Inner co tau six Scene.first Tape.sent in
theorem replay_pad (skip : Set Test) (c : Fin 3 → Coins G) :
    ({ τ with pad := p } : Tape G).replay D j skip c = τ.replay D j skip c := by
  unfold Tape.replay
  simp only [step_pad τ _ j p _ (show 1 ≠ 2 by omega), step_pad τ _ j p _ (show 3 ≠ 2 by omega),
    step_pad τ _ j p _ (show 6 ≠ 2 by omega), step_pad τ _ j p _ (show 8 ≠ 2 by omega), binds_pad]
  rfl
end

def evened (S : Finset (Party G)) (a : Party G → O) (j : Party G) : O := a j - if ∀ i ∈ S, j ≤ i then ∑ i ∈ S, a i else 0
theorem sum_evened {S : Finset (Party G)} (hS : S.Nonempty) (a : Party G → O) : ∑ j ∈ S, evened S a j = 0 := by
  unfold evened
  rw [sum_sub_distrib, sum_eq_single_of_mem (s := S) (f := fun j => if ∀ i ∈ S, j ≤ i then ∑ i ∈ S, a i else 0) _
    (min'_mem S hS) fun j hj ne => if_neg fun h => ne (le_antisymm (h _ (min'_mem S hS)) (min'_le S j hj)),
    if_pos fun i hi => min'_le S i hi, sub_self]
theorem cong_evened {S : Finset (Party G)} {a : Party G → O} (h : pos QK (∑ i ∈ S, a i) = 0) (j : Party G) :
    Cong QK (a j) (evened S a j) := by
  have h0 : Cong QK 0 (∑ i ∈ S, a i) := h ▸ cong_pos QK _
  unfold evened
  split_ifs
  · simpa only [sub_zero] using (Cong.refl QK (a j)).sub h0
  · rw [sub_zero]; exact Cong.refl _ _
theorem padded : Padded := by
  refine ⟨padOf_onto, fun G t L n g v hG ht hF hP hv => ?_⟩
  let D (s : Crs G) : Scene G := ⟨s, t, L, 0, 0, 0, 0⟩
  obtain ⟨P, h0, hc⟩ : ∃ P : Body G → Party G → O, (∀ b, ∑ j ∈ t.old, P b j = 0) ∧ ∀ b j, Cong QK (padOf (v j b)) (P b j) :=
    ⟨fun b => evened t.old fun i => padOf (v i b), fun _ => sum_evened (old_nonempty hG ht) _, fun b => cong_evened (hv b)⟩
  obtain ⟨B, hB⟩ : ∃ B : Crs G → (Party G → FirstDraws G) → Body G, ∀ s x, opened (D s) x = B s x := ⟨_, fun _ _ => rfl⟩
  let W (s : Crs G) (τ : Party G → Tape G) (j : Party G) : Tape G := { τ j with pad := P (B s fun i => (τ i).x) j }
  refine completes_of W (fun _ _ _ => rfl) (fun s τ j D γ => goes_pad _ _ _ _ _) declines g hG ht hF _ _
    (fun s => lifts_named (D s) g v) fun s hs τ hτ c out ho hall => ?_
  have h : Witness.Calm.Even ⟨W s τ, c, g⟩ (D s) := ⟨ownR, sums_hold, ⟨hG, ht, ⟨hF, n, hP⟩, rfl, rings_string hs⟩,
    fun j _ => (ranged_family rangedOf hτ j).toSized.padded _, h0 _⟩
  have e := h.named_eq (skip := ∅) (v := v) (fun j _ => by rw [hB]; exact hc _ j) (by simp) (by simp)
  rw [outcome, show (Crew.ran ⟨W s τ, c, g⟩ (D s)).1 = some out from ho, Option.elim_some,
    if_pos fun j hj => pass_of_goes (hall j hj)] at e
  refine ⟨_, Eq.trans ?_ e, h.settled out⟩
  simp only [W, replay_pad]
end MoulinUnaided.Engine.Witness
