import ExactSeeds.SlotSpecified.Statement.Played
import ExactSeeds.SlotSpecified.Witness.WinsSetup
import ExactSeeds.SlotSpecified.Witness.Met
import ExactSeeds.Specified.Witness.Wins
/-! # The game on the engine as specified can be won -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Specified.Witness (dealOut dealOut_calls via_none)
open SeedEngine.Setup.Witness (toy toy_failure)
open SeedEngine.Setup.Witness.Passing (sending sending_calls)
open SlotBatch.Witness SlotBatch.Witness.Join
open ExactSeeds.Joined.Specified.Witness (read_onto card_room leftOut batchCut batch_holds)
open Prep.Key.Design (program)
open GyreHelped.Links (Key Digest)
open scoped ENNReal

section Any
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G}
theorem filled_wraps {K : Kit S} (h : K.Good) {p : S.E.Plan} (hp : ∀ n, p.write n = K.write₀) (none' : ∀ x, p.prog.target x = none) :
    SeedEngine.Specified.Witness.Wraps p (leftOut p.prog K.write₀) (filling (K.paging true).fill₀) :=
  ExactSeeds.Joined.Specified.Witness.wraps_in h.read₀ hp none'
/-- In the form with AES some function gives any chosen streams under seeds. -/
theorem exists_steady {K : Kit S} (h : K.Good) (D : Type) (Q : S.E.Program) (t : S.E.Sets → S.E.Stream) :
    ∃ F : D → (K.paging true).top.short.Fn, Steady F Q t := by
  have one (rid : S.E.Dg) (U : S.E.Sets) : ∃ b : (K.paging true).top.long.Raw (.seed rid U),
      ((K.paging true).top.read Q (.seed rid U) b).1 = t U := by
    have le := Nat.card_eq_fintype_card (α := SeedEngine.Setting.Use.Ans S.E (.seed rid U)) ▸ (h.short₀ rid U).le
    obtain ⟨b, e⟩ := read_onto (α := SeedEngine.Setting.Use.Ans S.E (.seed rid U))
      (β := (batchCut.reach true true).Pages SeedEngine.Specified.Witness.Size.Page × batchCut.Plain (SeedEngine.Setting.Use.Ans S.E (.seed rid U)) true true)
      (le.trans (by
        exact card_room batchCut _ batch_holds))
      (t U, Classical.arbitrary _)
    exact ⟨b, congrArg Prod.fst e⟩
  choose b e using one
  refine ⟨fun _ _ => fun
    | .inl (.seed rid U) => (Fin.elim0, (b rid U).2)
    | _ => Classical.arbitrary _, fun n κ rid U τ => ?_⟩
  rw [← e rid U]
  exact congrArg (fun x => ((K.paging true).top.read Q (.seed rid U) x).1) (Prod.ext (funext fun k => k.elim0) rfl)
theorem keeps_small {Z : Paging S} {P B} {RB : B → Type} {A : Attacker Z P RB} {n : ℕ} (le : n ≤ 2 ^ 64)
    (h : Keeps A ⟨n, n, n, n, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩ 0) : Keeps A (small 1) smallUnder 0 :=
  ⟨h.1.mono le, h.2.mono le, h.3.mono le, h.4.mono le, h.5, h.6.mono (Nat.zero_le _), h.7.mono (Nat.zero_le _), h.8.mono (Nat.zero_le _),
    h.9.mono (Nat.zero_le _), h.10.mono Subset.rfl (Nat.zero_le _), h.11.mono (Nat.zero_le _), h.12.mono (Nat.zero_le _),
    h.13.mono (Nat.zero_le _), h.14.mono (Nat.zero_le _), h.15⟩
/-- The forger wins on each set-up with one name of a run for each holder. -/
theorem won_of {Z : Paging S} {P : SeedEngine.Setup.Setting} (ok : P.Ok) (ids : Fintype.card P.Id = Γ.N) (all : Fintype.card P.H = Γ.N)
    (T : SeedEngine.Setup.Setting.Serves S.E Z.top.short P) {τ} {run : P.H → P.Id} (fit : T.fits τ) (inj : Injective run) {p : S.E.Plan} {wrap t η}
    (r : Ready Z p wrap t η) {F : P.Dg → Z.top.short.Fn} (steady : Steady F p.prog t) (z : S.E.H → P.Dg → Z.Y₀.Beside) {b : ℕ}
    (pages : ∑ k, Z.Y₀.first.count k ≤ b) (few : (1 + b) * p.calls ≤ 2 ^ 64)
    (small : (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) ≤ .ofReal (1 / 2 ^ 190)) : Z.Won P := by
  obtain ⟨_, -, good⟩ := r.order
  have shape := good.shape
  refine ⟨T, F, fun H cap strong => ⟨fun D => ?_, fun W D => ?_⟩⟩
  · have won := dealer_wins T F z H cap strong r steady fit (by positivity) small D inj.injOn
    refine ⟨forger z H p wrap (dealOut D τ run) fun j => run (T.same j), keeps_small few (forger_keeps shape pages le_rfl), ?_, ?_, won⟩
    · refine forger_setup z H shape (o := SeedEngine.Specified.Dealing.Post.deals) ?_ (fun _ => rfl) ?_
      · exact dealOut_calls D τ run (fun _ _ _ => rfl) (fun _ => rfl) le_rfl
      · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
    · refine forger_setup z H shape (o := SeedEngine.Specified.Dealing.Post.hashes) ?_ (fun _ => rfl) ?_
      · exact dealOut_calls D τ run (fun _ _ _ => rfl) (fun _ => rfl) le_rfl
      · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
  obtain ⟨k₀, -⟩ := W.κ.keygen.support_nonempty
  obtain ⟨c₀, -⟩ := (W.κ.encaps k₀.1).support_nonempty
  have won := kem_wins T F z H cap strong r steady fit (by positivity) small ok D c₀.1 inj.injOn
  refine ⟨forger z H p wrap ((sending τ run c₀.1).via fun c => .ask (.inl c) .ret) fun j => run (T.same j),
    keeps_small few (forger_keeps shape pages le_rfl), ?_, ?_, le_trans ?_ won⟩
  · refine forger_setup z H shape (o := fun | .inl (.hash _) => true | _ => false) ?_ (by rintro ((_ | _) | _) <;> rfl) ?_
    · refine (Prog.Calls.via (k := 1) (fun c => ?_) sending_calls).mono (by simp)
      cases c <;> exact ⟨le_rfl, fun _ => trivial⟩
    · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
  · refine forger_setup z H shape (o := Sum.isRight) ?_ (by rintro (_ | _) <;> rfl) ?_
    · exact via_none (fun c => by exact ⟨Nat.zero_le _, fun _ => trivial⟩) _
    · intro c k; cases c <;> first | exact ⟨_, rfl⟩ | cases k
  · have f : 0 ≤ W.κ.failure := ENNReal.toReal_nonneg
    have n : Fintype.card P.Slot ≤ Γ.N * Γ.N := by
      rw [Fintype.card_prod]
      exact Nat.mul_le_mul ids.le ((Fintype.card_subtype_le _).trans_eq all)
    have n' : (Fintype.card P.Slot : ℝ) ≤ Γ.N * Γ.N := by exact_mod_cast n
    have := mul_le_mul_of_nonneg_right n' f
    rw [← ids] at this ⊢
    linarith
open SeedEngine.Setup.Witness in
/-- It wins on the set-up of the instance. -/
theorem setUp_won {K : Kit S} (good : K.Good) (room : S.E.f + 2 ≤ Γ.N) (sets : ∀ B ∈ S.E.family, 2 ≤ #B)
    {p : S.E.Plan} {wrap t η} (r : Ready (K.paging true) p wrap t η) (few : p.calls ≤ 2 ^ 25)
    (small : (2 * p.calls : ℕ) * (p.prog.nodeChance + .ofReal η) ≤ .ofReal (1 / 2 ^ 190)) (j : S.E.H) (h₁ h₂ h₃) :
    (K.paging true).Won { setUp K true j with hashName := h₁, hashKey := h₂, hashList := h₃ } := by
  have all : Fintype.card S.E.H = Γ.N := (Fintype.card_congr S.holder.symm).trans (Fintype.card_fin _)
  let T := (K.paging true).top.short
  have ok := Serving.under_ok (E := S.E) (K := T) (j₀ := j) (K' := Key) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (all ▸ room) sets
  obtain ⟨F, steady⟩ := exists_steady good Digest p.prog t
  exact won_of ok all all (Serving.serves (E := S.E) (K := T) (h₁ := h₁) (h₂ := h₂) (h₃ := h₃) (.refl _)) (τ := ()) trivial injective_id r steady
    (fun j n => (0, 0, j)) (b := 2 ^ 36) (by norm_num : ∑ _ : Fin 2, 2 ^ 35 ≤ 2 ^ 36) ((Nat.mul_le_mul_left _ few).trans (by norm_num)) small
end Any

variable (lever brief again : Bool) (e : Rho → Mat)
/-- No corrupt holder, and the suite among honest holders. -/
abbrev nobody : Eight := ⟨∅, ⟨Iio 8, by decide⟩, empty_subset _⟩
@[inherit_doc nobody] abbrev calm := both nobody lever brief again e
/-- The plan of the honest coordinator. -/
def keyPlan (κ : Eight) (holds : ExactSeeds.Prep.Ring → Fin 2816 → Fin 9 → Prop) : (Keygen.design κ e again).setting.Plan where
  prog := program (Keygen.order κ e again holds)
  known := Classical.arbitrary _
  lasting := fun _ _ => none
  priv := fun _ => ()
  salt := Classical.arbitrary _
  name := id
  source := fun _ c => c.elim
  first := fun _ _ => ()
  entry := fun _ _ _ => ()
  rule := fun _ _ _ => 0
  write := fun _ => (Prep.Key.Wide.coding (Keygen.design κ e again).setting.Msg).1.2
  lead := (0 : Fin 25)
  back := (Keygen.lanes κ e again).value (Prep.Key.Framed.first (Keygen.roomy κ e again) (fun d => d.2) (Keygen.slots κ e again holds))
theorem reread_back {D : Prep.Key.Design} {L : Lanes D.setting} (R : Prep.Key.Framed.Roomy D L)
    (K : ExactSeeds.Joined.Specified.Witness.Codes D.setting) (dealer σ) {Q : D.setting.Program}
    (e : Q = K.reread (program (Prep.Key.Framed.framed R dealer σ))) {p b} (h : Q.bundle p = some b) (τ : D.setting.Replies) :
    L.value (Prep.Key.Framed.first R dealer σ) p b (Q.joined b (fun x => (D.setting.kind _).up (τ x)) (Q.maskSlot p)) = τ p := by
  subst e
  exact Prep.Key.Framed.framed_back R _ _ h τ
theorem keyPlan_fits (κ : Eight) (holds : ExactSeeds.Prep.Ring → Fin 2816 → Fin 9 → Prop) : (keyPlan again e κ holds).Fits (Keygen.profile κ e again holds) :=
  ⟨fun _ _ => rfl, fun _ c => c.elim, fun _ _ => trivial, fun _ l => l.elim, fun _ l => l.elim,
    fun _ m _ _ _ => (Prep.Key.Wide.coding (Keygen.design κ e again).setting.Msg).2 m,
    fun _ _ h τ => reread_back (Keygen.roomy κ e again) _ _ _ (Keygen.program_order κ e again holds) h τ⟩
@[inherit_doc keyPlan] def plan : (calm lever brief again e).E.Plan := keyPlan again e nobody (given lever)
theorem plan_fits : (plan lever brief again e).Fits (calm lever brief again e).X := keyPlan_fits again e nobody (given lever)
theorem plan_calls : (plan lever brief again e).calls ≤ 2 ^ 25 := by
  have a : @Fintype.card _ (calm lever brief again e).E.places ≤ 654520 := Keygen.places_le _ e again
  have b : (plan lever brief again e).prog.last ≤ 70 := Keygen.last_le _ e again _
  have c : Fintype.card ((s : (calm lever brief again e).E.S) × (calm lever brief again e).E.Las s) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
  have d : Fintype.card (calm lever brief again e).E.H = 25 := Fintype.card_fin 25
  have f : SeedEngine.parts (calm lever brief again e).E.deep = 190 := (by decide : SeedEngine.parts 19 = 190)
  show 2 + Fintype.card ((s : (calm lever brief again e).E.S) × (calm lever brief again e).E.Las s) +
    Fintype.card (calm lever brief again e).E.H * (4 + @Fintype.card _ (calm lever brief again e).E.places) +
    ((plan lever brief again e).prog.last + 1) * ((Fintype.card (calm lever brief again e).E.H + 1) *
      (2 + Fintype.card (calm lever brief again e).E.H * SeedEngine.parts (calm lever brief again e).E.deep)) ≤ _
  rw [c, d, f]
  omega
theorem plan_node : (plan lever brief again e).prog.nodeChance = 0 :=
  sum_eq_zero fun c _ => by rw [show ((plan lever brief again e).prog.blocks c).length = 0 from rfl]; simp
set_option exponentiation.threshold 300 in
theorem plan_small : (2 * (plan lever brief again e).calls : ℕ) * ((plan lever brief again e).prog.nodeChance + .ofReal (1 / 2 ^ 260)) ≤
    .ofReal (1 / 2 ^ 190) := by
  rw [plan_node, zero_add]
  refine (mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left 2 (plan_calls lever brief again e))) _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem plan_target (x) : (plan lever brief again e).prog.target x = none := by
  have := Prep.Key.Honest.roles (Keygen.order nobody e again (given lever)) x
  show (program (Keygen.order nobody e again (given lever))).target x = none
  unfold SeedEngine.Setting.Program.target
  generalize (program (Keygen.order nobody e again (given lever))).role x = y at this ⊢
  cases y <;> first | rfl | exact this.elim

/-- **Control: the game can be won.** -/
theorem wins : Wins := fun lever brief again => ⟨profile lever, Join.wide lever, fun e => by
  have good := kit_good nobody lever brief again e
  have fits := paging_fits nobody lever brief again e true
  have sizes : (calm lever brief again e).K.c = 6308 ∧ (calm lever brief again e).K.g = 630 := ⟨by simp only [both], by simp only [both]⟩
  have wraps := filled_wraps good (p := plan lever brief again e) (fun _ => rfl) (plan_target lever brief again e)
  obtain ⟨t, r⟩ := exists_ready (p := plan lever brief again e) fits.keys.1 rfl (fun _ _ h => by cases h; rfl) (plan_fits lever brief again e)
    (fun _ _ => rfl) sizes wraps fits.keys.2.1.2.2.1 (by decide : 0 < 9)
  exact ⟨_, _, _, _, _, _, instance_met nobody lever brief again e true, setUp_won good (by decide : 8 + 2 ≤ 25)
    (fun B h => ((mem_covers B).1 h).1.ge.trans' (by decide)) r (plan_calls lever brief again e) (plan_small lever brief again e) _⟩⟩
end ExactSeeds.SlotBatch.Joined.Specified.Witness
