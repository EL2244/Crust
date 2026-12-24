import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CopyDelay
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.CopyRound
-- A copy of `MoulinUnaided.Proof.EngineWitness.CopyMember`, cut to what is used here, with no constant changed.
open Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness
open Classical Finset
open scoped ENNReal
variable {G : Setup} {exact : Bool}

section
variable (τ : Tape G) (D : Scene G) (j : Party G) (γ : O)
theorem step_one : (fun f : Moulin.Engine.Field G => if f.step = 1 then τ.sent D j γ f else 0) = D.first τ.x := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem step_three : (fun f : Moulin.Engine.Field G => if f.step = 3 then τ.sent D j γ f else 0) = fun
    | .x p => D.third j (fun p => D.J (τ.w .sk) (fun r => τ.w (.lk r)) p - τ.ow D p + near (τ.pm p) (τ.ow D p + τ.hm D p)) p
    | _ => 0 := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem step_six : (fun f : Moulin.Engine.Field G => if f.step = 6 then τ.sent D j γ f else 0) = fun
    | .line (.cl c) => pos (Relation.cl (G := G) c).mod (D.Ξ c (six τ.x.ym) (τ.v D) (τ.w .sk) (fun r => τ.w (.lk r)) + τ.x.gm c)
    | .tau l => tau (D.map τ.mask + τ.noise) l | _ => 0 := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem step_eight : (fun f : Moulin.Engine.Field G => if f.step = 8 then τ.sent D j γ f else 0) =
    fun | .z (.rk i e) => τ.z γ (.rk i e) | .z .ck => τ.z γ .ck | _ => 0 := by
  funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _) <;>
    first | exact if_pos rfl | exact if_neg (by simp [Field.step])
theorem binds_of_fields (P : Finset (Party G)) (T : ℕ) {B B' : Moulin.Engine.Field G → O} (z : Moulin.Engine.Part G → O)
    (h : ∀ l : Relation G, (∀ c, l ≠ .cl c) → (∀ r, l ≠ .ko r) → B (.line l) = B' (.line l) ∧ B (.tau l) = B' (.tau l)) :
    D.Binds P T γ B z ↔ D.Binds P T γ B' z := by
  have e : ∀ l : Relation G, (∀ c, l ≠ .cl c) → (∀ r, l ≠ .ko r) → D.err γ B z l = D.err γ B' z l := by
    intro l hc hk
    have := h l hc hk
    rcases l with _ | _ | _ | _ | r | c
    any_goals simp only [Scene.err, Scene.b, this.1, this.2]
    exact absurd rfl (hc c)
  simp only [Scene.Binds, fun i n => e (.ua i n) nofun nofun, e .ca nofun nofun, fun g => e (.ub g) nofun nofun,
    fun g => e (.cb g) nofun nofun]
theorem tau_congr {y y' : Relation G → O} {l : Relation G} (h : y l = y' l) : tau y l = tau y' l := by
  cases l
  case ko r => exact congrArg (cut 47) h
  all_goals exact congrArg (pos _) h
attribute [local irreducible] pos low strand tau in
theorem binds_sent {D₀ D₁ : Scene G} (h₀ : D₀.s = D.s ∧ D₀.t = D.t) (h₁ : D₁.s = D.s ∧ D₁.t = D.t) {m : Moulin.Engine.Field G → O}
    (z : Moulin.Engine.Part G → O) (hl : ∀ l, (∀ c, l ≠ .cl c) → m (.line l) = 0) (ht : ∀ l, m (.tau l) = tau (D₁.map τ.mask + τ.noise) l) :
    D.Binds {j} 1 γ (τ.sent D j γ) z ↔ D.Binds {j} 1 γ (D₀.first τ.x + m) z := by
  refine binds_of_fields D γ _ _ z fun l hc hk => ?_
  rw [Pi.add_apply, Pi.add_apply, hl l hc, ht]
  obtain ⟨s, t, _⟩ := D; obtain ⟨s₀, t₀, _⟩ := D₀; obtain ⟨s₁, t₁, _⟩ := D₁
  obtain ⟨rfl, rfl⟩ := h₀; obtain ⟨rfl, rfl⟩ := h₁
  rcases l with _ | _ | _ | _ | r | c
  iterate 4
    refine ⟨?_, ?_⟩
    · rw [add_zero]; rfl
    · rw [show Scene.first _ τ.x 0 (.tau _) = 0 from rfl, zero_add]
      exact tau_congr (congrArg (· + τ.noise _) rfl)
  · exact absurd rfl (hk r)
  · exact absurd rfl (hc c)
end
theorem guards_five {α : Type} {a b c d e x : Prop} {ia : Decidable a} {ib : Decidable b} {ic : Decidable c}
    {id : Decidable d} {ie : Decidable e} {ix : Decidable x} (h : x ↔ a ∧ b ∧ c ∧ d ∧ e) (p : Steps G α) :
    (@guard _ _ a ia >>= fun _ => @guard _ _ b ib >>= fun _ => @guard _ _ c ic >>= fun _ => @guard _ _ d id >>= fun _ =>
      @guard _ _ e ie >>= fun _ => p) = (@guard _ _ x ix >>= fun _ => p) := by
  by_cases a <;> by_cases b <;> by_cases c <;> by_cases d <;> by_cases e <;> simp [guard, *]

abbrev Six := Fin 2 → Fin 1 → O
abbrev Later (G : Setup) := Six × (Fin 192 → Cell → Fq) × (Fin 192 → O) × ((Moulin.Engine.Part G → O) × (Relation G → O)) × Six × Six × Unit
def joined (x : FirstDraws G) (a : Later G) : Tape G :=
  ⟨x, a.1, a.2.1, a.2.2.1, a.2.2.2.1.1, a.2.2.2.1.2, a.2.2.2.2.1, a.2.2.2.2.2.1, 0⟩
def sixOf (p : PartyProg G ℤ) : PartyProg G Six := family fun _ => family fun _ => elt 1 p
theorem quiet_sixOf {p : PartyProg G ℤ} (hp : Quiet p) : Quiet (sixOf p) := .family fun _ => .family fun _ => .elt _ hp
def later (exact : Bool) (j : Party G) : PMF (Later G) :=
  beside (lawD exact (sixOf (G := G) (draw (.wide 13 28143753123)))) (beside (lawD (G := G) exact (unif _))
    (beside (lawD (G := G) exact (family fun _ => elt 1 (draw (.wide 45 0)))) (beside (lawD exact (secrets j (.wide 3 0)))
      (beside (lawD exact (sixOf (G := G) (interval (3 * 2 ^ 47)))) (beside (lawD exact (sixOf (G := G) (draw (.wide 15 881438214802))))
        (.pure ()))))))
theorem lawD_taped (j : Party G) :
    lawD exact (taped j) = (lawD exact (drawn j)).bind fun x => (later exact j).map (joined x) := by
  simp only [taped, later, beside, lawD_bind, lawD_pure, PMF.map_bind, PMF.pure_map]
  rfl
def tosses (G : Setup) (exact : Bool) : PMF (Coins G × Coins G × Coins G × Unit) :=
  beside (lawD (G := G) exact (unif _)) (beside (lawD (G := G) exact (unif _)) (beside (lawD (G := G) exact (unif _)) (.pure ())))
attribute [local irreducible] cell uncell cen pos near E2 Scene.proj Scene.J Scene.third Scene.shows program
  Scene.exchange Scene.back Scene.weigh Scene.Ξ Scene.map Scene.Binds Scene.answer Scene.err Scene.E6 Scene.E7 size challenge
  opening Moulin.Engine.Inner family elt unif secrets drawn interval draw co tau six Scene.first Quiet
theorem quiet_taped (j : Party G) : Quiet (taped j) := by
  unfold taped
  refine .bind (.drawn j) fun _ => .bind (quiet_sixOf (.draw _)) fun _ => .bind (.unif _) fun _ => ?_
  refine .bind (.family fun _ => .elt _ (.draw _)) fun _ => .bind (.secrets _ _) fun ⟨_, _⟩ => ?_
  refine .bind (quiet_sixOf (.cube _)) fun _ => ?_
  exact .bind (quiet_sixOf (.draw _)) fun _ => .pure _
theorem member_delay (D : Scene G) (j : Party G) (x : FirstDraws G) : Delay exact (later exact j) (tosses G exact)
    (fun a c => (joined x a).replay D j ∅ ![c.1, c.2.1, c.2.2.1]) (D.party j x) := by
  unfold Tape.replay Scene.party Scene.front later tosses
  refine .assoc (.fly (fun a c => congrArg (fun m => ({ body.ring := m } : Sent G)) (step_one _ _ _ _)) fun r1 V1 => ?_)
  refine .assoc (.left (quiet_sixOf (.draw _)) fun ga => ?_)
  refine .assoc (.right (.unif _) fun c0 => ?_)
  refine .assoc (.fly (fun a c => ?_) fun r2 V2 => ?_)
  · rfl
  refine .assoc (.test (fun a c => by simp) ?_)
  refine .assoc (.left (.unif _) fun u => ?_)
  refine .assoc (.left (.family fun _ => .elt _ (.draw _)) fun pm => ?_)
  unfold Scene.products
  refine .assoc (.assoc (.test (fun a c => (or_iff_right id).trans .rfl) ?_))
  refine .assoc (.fly (fun a c => ?_) fun r3 V3 => ?_)
  · exact congrArg (fun m => ({ body := { ring := m, pr := _ }, echo := _ } : Sent G)) (step_three _ _ _ _)
  refine .assoc (.test (fun a c => (or_iff_right id).trans .rfl) (.pure ?_))
  unfold Scene.middle
  refine .assoc (.assoc (.bind (fun a c => rfl) fun ⟨out, h, seen⟩ => ?_))
  rcases out with _ | out
  · exact .done fun a c => by simp
  refine .assoc (.right (.unif _) fun c1 => ?_)
  refine .assoc (.bind (fun a c => rfl) fun c2 => .pure (.pure ?_))
  refine .left (.secrets _ _) fun ⟨mw, me⟩ => ?_
  unfold Front.back
  refine .test (fun a c => (or_iff_right id).trans .rfl) ?_
  refine .left (quiet_sixOf (.cube _)) fun cu => .left (quiet_sixOf (.draw _)) fun gb => ?_
  refine .fly (fun a c => congrArg (fun m => ({ body.ring := m } : Sent G)) (step_six _ _ _ _)) fun r6 V6 => ?_
  refine .right (.unif _) fun c3 => .bind (fun a c => rfl) fun g => ?_
  refine .test (fun a c => (or_iff_right id).trans .rfl) ?_
  unfold Scene.finish
  refine .assoc (.test (fun a c => (or_iff_right id).trans ?_) ?_)
  · refine binds_sent _ _ _ _ (D₀ := D) (D₁ := ?D) ?_ ?_ _ (fun l hc => ?_) fun l => ?b
    case b => rfl
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    rcases l with _ | _ | _ | _ | _ | c
    any_goals rfl
    exact absurd rfl (hc c)
  refine .assoc (.fly (fun a c => congrArg (fun m => ({ body.ring := m } : Sent G)) (step_eight _ _ _ _)) fun r8 V8 => ?_)
  refine .done fun a c => guards_five ?_ _
  simp only [Scene.E5, Set.mem_empty_iff_false, false_or, and_assoc]
theorem copied : Copied := by
  intro G D j exact σ h u
  have hc : lawD (G := G) exact (unif (Fin 3 → Coins G)) = (tosses G exact).map fun c => ![c.1, c.2.1, c.2.2.1] := by
    simp only [tosses, lawD_unif]; exact uniform_three
  have hq := quiet_taped j
  have h1 : flows exact h (copy ∅ D j).run u = (lawD exact (taped j)).bind fun τ =>
      (lawD (G := G) exact (unif (Fin 3 → Coins G))).bind fun c => flows exact h (τ.replay D j ∅ c).run u := by
    unfold copy
    rw [liftM_eq, run_lift_bind, flows_quiet_bind h hq]
    refine congrArg _ (funext fun τ => ?_)
    rw [liftM_eq, run_lift_bind, flows_quiet_bind h (Quiet.unif _)]
  rw [h1, lawD_taped, hc, PMF.bind_bind]
  rw [liftM_eq, run_lift_bind, flows_quiet_bind h (Quiet.drawn j)]
  refine congrArg _ (funext fun x => ?_)
  rw [PMF.bind_map, ← member_delay D j x σ h u]
  exact congrArg _ (funext fun a => PMF.bind_map _ _ _)
end MoulinUnaided.Engine.Witness
