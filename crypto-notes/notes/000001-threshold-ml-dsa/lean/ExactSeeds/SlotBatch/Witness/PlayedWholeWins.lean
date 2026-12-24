import ExactSeeds.SlotBatch.Witness.PlayedWhole
import ExactSeeds.SlotBatch.Witness.JoinControls
/-! # The game with many keys and the whole game can be won -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open SeedEngine.Setup.Setting (Serves)
open SlotBatch.Witness SlotBatch.Witness.Join

variable {Γ : Profile} {G : Engine Γ}
theorem retell_same {S : Suite Γ G} {α : Type} {B : S.Caller α} (κ) (h : B.Calls (onKeys fun _ => true) 0) :
    B.via (retell κ) = B := by
  induction B with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask c k ih =>
    have e := funext fun r => ih r ((h.2 r).mono (Nat.sub_le ..))
    rcases c with z | c
    · exact congrArg (Prog.ask _) e
    · cases c <;> first | exact congrArg (Prog.ask _) e | exact absurd h.1 (by simp [onKeys])
/-- The forger finds a short key and signs on the nonce 0. -/
def solve {S : Suite Γ G} (H : Bytes → Out) (y : S.Kid × (G.H → G.Wires)) : S.Kid × Bytes × Sig :=
  (y.1, [], ExactSeeds.Witness.zeroSig H y.1.pk.1 (ExactSeeds.Witness.someKey y.1.pk) [])
theorem solve_le {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} (few : #C < Γ.approvers) {i : G.H} (hi : i ∉ C) (cap strong)
    {B : S.Caller (S.Kid × (G.H → G.Wires))} {ε : ℝ} (pos : 0 ≤ ε) (bad : Keygen.fails H C B ≤ .ofReal ε) :
    1 - ε ≤ keysChance H C (solve H <$> B) fun a m st => Wins H C cap strong m a.1 (st a.1) a.2.1 a.2.2 := by
  unfold Keygen.fails at bad
  rw [keysChance, Env.Pr, ← mean_ind_true, serve_map, bind_map_left, bind_pure_comp, Env.law_map, mean_map, sub_le_iff_le_add,
    ← ENNReal.toReal_one]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) pos ?_
  rw [← mean_const ((SeedEngine.Setting.real S.X).law (B.serve (host call C (apart H C))
    (⟨0, fun _ => [], fun _ _ => none⟩, fun _ => none))) 1]
  refine (mean_le_add_bad _ (B := fun r => ¬ Keygen.Gave C r.1 r.2.1 r.2.2) (fun _ => le_rfl) fun r _ good => (ind_pos ?_).ge).trans
    (add_le_add le_rfl bad)
  obtain ⟨hw, s, named, s₁, s₂, t, keys, -⟩ := not_not.1 good
  have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image r.1.1.pk.1.2 s' = r.1.1.pk.2 := ⟨s, ⟨s₁, s₂⟩, t.symm⟩
  simp only [hw, Option.elim, solve]
  refine ⟨⟨i, hi, (keys _ hi).trans_ne nofun⟩, ?_, (start_attempts C _).trans_le (Nat.zero_le _), ?_⟩
  · have := ExactSeeds.Witness.zeroSig_accepts H r.1.1.pk.1 [] h.choose_spec.1.1 h.choose_spec.1.2
    rwa [h.choose_spec.2, ← show ExactSeeds.Witness.someKey r.1.1.pk = h.choose from dif_pos h] at this
  · split_ifs
    · rintro ⟨_, -, _, k, -⟩
      exact List.not_mem_nil k
    · exact start_unsigned C _ few _
theorem make_begins {S : Suite Γ G} (p : S.E.Plan) (none₁ : ∀ s l, p.lasting s l = none) (i : G.H) {o : S.Calls → Bool}
    (ho : ∀ c, o c = match c with | .inr (.start j _) => decide (j = i) | _ => false) : (Keygen.make p).Calls o 1 := by
  rw [funext ho]
  refine .map (Prog.Calls.serve (k := 1) (fun c μ => ?_) (Keygen.upTo_begins p i none₁) _)
  cases c <;> simp only [Keygen.mirror]
  case start j x _ => exact .map ((Prog.Calls.call _).mono (by simp [Keygen.begins, Equiv.symm_apply_eq]))
  case hash | fix | draw => exact .map (.call_zero rfl _)
  case join | reply | verdict => split <;> first | trivial | exact .map (.call_zero rfl _)
  all_goals trivial
theorem keeps_few {S : Suite Γ G} {α β : Type} {B : S.Caller α} (g : α → β)
    (c : Suite.Keeps B ⟨2 ^ 26, 2 ^ 26, 2 ^ 26, 2 ^ 26, 1⟩ ⟨⟨0, 0, 0, 0, 0⟩, 0, 0, 0, 0⟩) : Suite.Keeps (g <$> B) fewKeys fewUnder :=
  ⟨(c.1.mono (by decide)).map, (c.2.mono (by decide)).map, (c.3.mono (by decide)).map, (c.4.mono (by decide)).map, Proof.few_map c.5,
    (c.6.mono (Nat.zero_le _)).map, (c.7.mono (Nat.zero_le _)).map, (c.8.mono (Nat.zero_le _)).map, (c.9.mono (Nat.zero_le _)).map,
    Proof.few_map (c.10.mono Subset.rfl (Nat.zero_le _)), (c.11.mono (Nat.zero_le _)).map, (c.12.mono (Nat.zero_le _)).map,
    (c.13.mono (Nat.zero_le _)).map, (c.14.mono (Nat.zero_le _)).map⟩
theorem game_eq {S : Suite Γ G} (Y : S.Keyring) {P} (T : Serves S.E Y.keying P) (F W H C cap strong) (B : S.Attacker W) :
    wholeGame Y T F W H C cap strong B =
      wholeChance H C Y T F W B fun a m st => Wins H C cap strong m a.1 (st a.1) a.2.1 a.2.2 := rfl
/-- The test of a win. -/
def won {S : Suite Γ G} (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (strong : Bool) : S.Test (S.Kid × Bytes × Sig) :=
  fun a m st => Wins H C cap strong m a.1 (st a.1) a.2.1 a.2.2
theorem won_blind {S : Suite Γ G} (H C cap strong) : (won H C cap strong : S.Test _).Blind :=
  blind_of (kid := Prod.fst) (ψ := fun (a : S.Kid × Bytes × Sig) m u => Wins H C cap strong m a.1 u a.2.1 a.2.2) fun _ _ _ _ _ => id
theorem solve_any {S : Suite Γ G} (H) (pos : 0 < Γ.approvers) (i : G.H) (cap strong) {B : S.Caller (S.Kid × (G.H → G.Wires))}
    (apart : B.Calls (onKeys fun _ => true) 0)
    (bad : ∀ κ₀, Keygen.fails H ∅ (call (R := S.Answers) (.inr (.fix fun _ => κ₀)) >>= fun _ => B) ≤ 1 / 2 ^ 68) (κ₀ κ) :
    1 - 1 / 2 ^ 68 ≤ keysChance H ∅ (onKnown κ₀ κ (solve H <$> B)) (won H ∅ cap strong) := by
  rw [onKnown, retell_same κ apart.map, ← _root_.map_bind]
  exact solve_le (C := ∅) pos (notMem_empty i) cap strong (by positivity) ((bad κ₀).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp))
theorem keysWin : KeysWin := fun lever brief again => by
  let z : Choice := ⟨lever, brief, again⟩
  refine ⟨profile lever, Join.wide lever, fun e => ⟨_, calm z e, calm_full z e, fun H C U cap strong within => ?_⟩⟩
  obtain ⟨lead, out⟩ := exists_lead within
  refine ⟨moved_of (calm_full z e) within, solve H <$> maker z e C U lead, keeps_few _ (maker_keeps z e lead within), fun i =>
    (make_begins (S := (calm z e).under C U) (movedPlan z e C U lead) (fun _ _ => rfl) i fun c => ?_).map,
    solve_le (S := (calm z e).under C U) (((card_le_card within).trans_eq U.2).trans_lt (by decide : 8 < 9)) out cap strong (by positivity)
      ((maker_fails z e lead within H).trans_eq (by rw [ENNReal.ofReal_div_of_pos (by positivity)]; simp))⟩
  rcases c with _ | c
  · rfl
  · cases c <;> first | exact decide_eq_decide.2 .rfl | rfl
theorem meanGame_eq (I : Installation Γ) (U H τ run c₀ cap strong) (B : (I.under ∅ U).S.Forger) :
    I.meanChance U H τ run c₀ B (won H ∅ cap strong) = I.meanGame U H τ run c₀ cap strong B :=
  (congrArg (fun C => I.meanChance U H τ run c₀ B (won (S := (I.under ∅ U).S) H C cap strong)) (holders_empty I).symm).trans
    (expect_congr rfl fun F _ => expect_congr rfl fun F' _ => (game_eq (S := (I.honest U F F').S) (I.honest U F F').Y
      (I.honest U F F').T (I.honest U F F').F (I.honest U F F').W H (I.holders ∅) cap strong _).symm)
theorem wholeWins_of (tr : Transfers) : WholeWins := onWide fun z e h₁ h₂ h₃ F W H U cap strong =>
  let I := installed z e h₁ h₂ h₃ F W
  have none := holders_empty I
  ⟨solve H <$> maker z e (I.holders ∅) U 0, keeps_few _ (maker_keeps z e 0 (none.le.trans (empty_subset U.1))), fun c₀ => ⟨afterSetUp_keeps (keeps_few _ (maker_keeps z e 0 (none.le.trans (empty_subset U.1)))),
    fun i => afterSetUp_calls (make_begins (S := (calm z e).under (I.holders ∅) U) (movedPlan z e _ U 0) (fun _ _ => rfl) i fun c => by
      rcases c with _ | c
      · rfl
      · cases c <;> first | exact decide_eq_decide.2 .rfl | rfl).map,
    (after_le I U tr (installed_fits ..) ⟨Fintype.card_fin 25, Fintype.card_fin 25⟩ H trivial injective_id _ (won_blind H ∅ cap strong)
      (solve_any (S := (calm z e).under (I.holders ∅) U) H (by decide : 0 < 9) (0 : Fin 25) cap strong (maker_apart z e 0)
        (maker_any z e 0 none H)) c₀).trans_eq (meanGame_eq ..)⟩⟩
end ExactSeeds.SlotBatch.Joined.Witness
