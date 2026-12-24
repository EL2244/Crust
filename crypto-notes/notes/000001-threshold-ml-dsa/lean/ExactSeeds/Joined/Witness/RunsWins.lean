import ExactSeeds.Joined.Witness.SuiteWins
import ExactSeeds.Joined.Proof.RunsCap
/-! # The game with a cap on started names can be won -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash inTurn)

namespace Keygen
theorem each_sum {Q α : Type} {R : Q → Type} {o : Q → Bool} {n : ℕ} {f : Fin n → Prog Q R α} {a : Fin n → ℕ}
    (hf : ∀ i, (f i).Calls o (a i)) : (each n f).Calls o (∑ i, a i) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind (b := 0) fun _ => trivial
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (p : S.E.Plan) (i : G.H)
/-- A start at the holder `i`. -/
def begins : S.E.Call → Bool
  | .start j .. => j = S.holder i
  | _ => false
theorem upTo_begins (none₁ : ∀ s l, p.lasting s l = none) : (upTo S.X p).Calls (begins i) 1 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog S.E.Call (Call.Ans S.E) γ} (h : ∀ j, (f j).Calls (begins i) 0) :
      (inTurn f).Calls (begins i) 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ j, (f j).Calls (begins i) 0) : (p.ask z f).Calls (begins i) 0 :=
    turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog S.E.Hash (Hash.Ans S.E) γ) : (SeedEngine.Setting.hashing q).Calls (begins i) 0 :=
    (Prog.Calls.via (o := fun _ => false) (o' := begins i) (k := 0) (m := 0) (g := fun z => call (Call.hash z))
      (fun _ => .call_zero rfl _) (.none q 0)).mono le_rfl
  have sends {ν v f y} (h : ∀ j, (f j).Calls (begins i) 0) : (p.sends S.X ν v f y).Calls (begins i) 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have rounds (ν n v o a) : (p.rounds S.X ν n v o a).Calls (begins i) 0 := by
    induction n generalizing v o a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero rfl _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog S.E.Call (Call.Ans S.E) α} {f : α → Prog S.E.Call (Call.Ans S.E) β} {n}
      (h : q.Calls (begins i) 0) (k : ∀ x, (f x).Calls (begins i) n) : (q >>= f).Calls (begins i) n := (h.bind k).mono (Nat.zero_add n).le
  have one (c : S.E.Call) (h : begins i c = false) : (call (R := Call.Ans S.E) c).Calls (begins i) 0 := .call_zero h _
  have starts (x) : (p.ask none fun j => call (R := Call.Ans S.E) (Call.start j x (p.priv j))).Calls (begins i) 1 := by
    refine .map ((each_sum (a := fun n => if n = Fintype.equivFin _ (S.holder i) then 1 else 0) fun n => .ite ?_ (Prog.Calls.pure _ _)).mono (by simp))
    refine (Prog.Calls.call _).mono ?_
    split_ifs with c
    · exact Bool.toNat_le _
    · simp [begins, Equiv.symm_apply_eq, c]
  unfold upTo
  refine seq (one _ rfl) fun _ => seq (turn fun l => by rw [none₁]; trivial) fun _ => ?_
  refine seq (ask fun j => one (.draw j) rfl) fun d => seq (one _ rfl) fun rid => ?_
  refine (starts _).bind (b := 0) fun b => ?_
  refine seq (sends fun j => one (.join j _ _ _) rfl) fun o => seq (rounds ..) fun y => ?_
  split
  · trivial
  · exact seq (ask fun _ => turn fun x => .ite (one _ rfl) trivial) fun _ =>
      seq (ask fun j => one (.verdict j _ _) rfl) fun _ => trivial
theorem maker_begins (none₁ : ∀ s l, p.lasting s l = none) :
    (maker H p).Calls (fun | .inr (.start j _) => j = i | _ => false) 1 := by
  refine .map (Prog.Calls.serve (k := 1) (fun c μ => ?_) (upTo_begins p i none₁) _)
  cases c <;> simp only [mirror]
  case start j x _ => exact .map ((Prog.Calls.call _).mono (by simp [begins, Equiv.symm_apply_eq]))
  case hash | fix | draw => exact .map (.call_zero rfl _)
  case join | reply | verdict => split <;> first | trivial | exact .map (.call_zero rfl _)
  all_goals trivial
theorem maker_once {C : Finset G.H} (hi : i ∉ C) (none₁ : ∀ s l, p.lasting s l = none) (cap : ℕ) (strong : Bool) :
    gameRuns H C 1 cap strong (maker H p) = S.game H C cap strong (maker H p) := by
  unfold gameRuns Suite.game
  rw [(Proof.oneCap H Γ G S C 1 cap strong i hi).1 _ (maker_begins H p i none₁)]
end Keygen

/-- **Control: the game on ideal streams with a cap of one name can be won.** Among nine holders with up to four corrupt, on engines and
set-ups that fit, some forger wins it with a positive chance. It is the forger of `maker_wins`, which has no bound on its work. No count
or figure is stated. -/
theorem maker_wins_once (b : Bool) (C : Finset (Fin 9)) (few : #C ≤ 4) (H : Bytes → Out) (expandA : Rho → Mat) (cap : ℕ)
    (strong : Bool) : ∃ (G : Engine (nine b)) (S : Suite (nine b) G) (B : S.Forger), G.Fits C (q ^ 11) ∧ S.Fits expandA C (q ^ 11) ∧
      (∀ A, (S.J A).Fits A C (q ^ 11)) ∧ 0 < gameRuns H C 1 cap strong B := by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  obtain ⟨lead, -, out⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (few.trans_lt (by decide))
  have node := (key_node_le C ⟨U, card⟩ sub expandA).trans_lt (ENNReal.ofReal_lt_one.2 (by norm_num))
  have wins := Keygen.maker_wins
    (S := suite b C ⟨U, card⟩ sub expandA) H (p := keyPlan (key C ⟨U, card⟩ sub 0) expandA lead)
    (y := Keygen.order (key C ⟨U, card⟩ sub 0) expandA) (few.trans_lt (by decide : 4 < 5)) (Keygen.design_ok _ _) rfl
    ((Keygen.picker_get _ _).trans_ne (Option.some_ne_none _)) (Keygen.shape _ _)
    (Keygen.flat _ _) (Keygen.separates _ _) (keyPlan_fits _ _ _) node
    ⟨rfl, rfl⟩ (fun _ _ => rfl) ⟨⟨mem_univ _, out⟩, out⟩ cap strong
  exact ⟨_, suite b C ⟨U, card⟩ sub expandA, _, runs_fits .., suite_fits .., setup_fits b C _ sub, wins.trans_eq
    (Keygen.maker_once (S := suite b C ⟨U, card⟩ sub expandA) H _ lead out (fun _ _ => rfl) cap strong).symm⟩
end ExactSeeds.Joined.Witness
