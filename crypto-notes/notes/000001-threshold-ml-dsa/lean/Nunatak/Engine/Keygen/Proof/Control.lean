import Nunatak.Engine.Keygen.Proof.Control.Host
/-! # The control wins the real game

The control draws the corrupt party's fresh string and coins, and the host draws those of the honest parties. With the
corrupt party's entries taken from the control, the coins are uniform. If decapsulation gives the encapsulated secret on each
of the three links, then on all answers of the oracles the rounds of the control follow the honest run, and the three shares
agree. A union bound over the three links gives the claim. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

namespace Control
open Honest
variable {G : FieldQ} {κ : Kem} {Yb X : Type} {RX : X → Type} [Fintype Yb] [Nonempty Yb]

/-- The control after its draws and the start of the run. -/
def rest (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat) (roles : Roles) (fresh : Str32)
    (coins : Party → κ.Coins) : Prog (Call G κ ⊕ Ask G κ Yb) (Two Call.Reply Ask.Reply) Prop := do
  let fin ← (List.range 10).foldlM (fun s _ => controlRound F c expandA coins s)
    ((PState.init c roles fresh : PState G κ), fun _ => none, fun _ => none)
  let s₁ ← call (R := Two Call.Reply Ask.Reply) (.inr (.share 0 (c + 1)))
  let s₂ ← call (R := Two Call.Reply Ask.Reply) (.inr (.share 0 (c + 2)))
  pure (AgreeShares expandA fun i => if i = c then fin.1.kept else if i = c + 1 then s₁ else s₂)

/-- The run that the host starts from its draws. -/
def started (roles : Roles) (fresh : Party → Str32) (coins : Party → Party → κ.Coins) (key : Str32) : Run G κ Yb :=
  ⟨roles, coins, fun i => .init i roles (fresh i), key, fun _ _ _ => none, (fun _ => none, fun _ _ => none)⟩

/-- On fixed answers, with decapsulation correct on each link, the control's guess holds. -/
theorem rest_wins {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat} {roles : Roles}
    (g : (x : Call G κ ⊕ X) → Two Call.Reply RX x) (fr : Str32) (co : Party → κ.Coins) (fresh : Party → Str32)
    (coins : Party → Party → κ.Coins) (key : Str32)
    (hg : Setup.Good ⟨F, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩) :
    ∃ (P : Prop) (s : List (Run G κ Yb)), result g ((rest F c expandA roles fr co).serve
      (host F c expandA fun _ => (.real : Mode G κ Yb X RX)) [started roles fresh coins key]) = some (P, s) ∧ P := by
  set w : Setup G κ Yb := ⟨F, expandA, fun x => g (.inl x), update coins c co, update fresh c fr, roles⟩ with hw
  have h : At w c 0 (start w) (started roles fresh coins key) (PState.init c roles fr, fun _ => none, fun _ => none) :=
    ⟨fun i hi => (update_of_ne hi _ _).symm, fun i hi => congrArg (PState.init i roles) (update_of_ne hi _ _).symm,
      fun _ _ _ => rfl, congrArg (PState.init c roles) (update_self c fr fresh).symm, rfl,
      funext fun j => (ite_self _).symm⟩
  obtain ⟨r, cs, s, e, h', ha⟩ := rounds (w := w) (g := g) (fun _ => rfl) (List.range 10) rfl h fine_start (leads hg)
  obtain ⟨h1, h2, h21, -, -, all⟩ := parties c
  rw [show w.coins c = co from update_self ..] at e
  have share (i : Party) (hi : i ≠ c) : result g (host F c expandA (fun _ => (.real : Mode G κ Yb X RX))
      (.inr (.share 0 i)) [r]) = some ((s.1 i).kept, [r]) := by
    simp only [host, hi, if_false, List.getElem?_cons_zero, Option.bind_some, h'.party i hi]; rfl
  refine ⟨_, [r], ?_, ha⟩
  simp only [rest, serve_seq, serve_call, result_seq]
  refine (congrArg (Option.bind · _) e).trans ?_
  simp only [Option.bind_some, share _ h1, share _ h2, serve_pure, h'.own]
  refine congrArg (fun o => some (AgreeShares expandA o, [r])) (funext fun i => ?_)
  rcases all i with rfl | rfl | rfl <;> simp [*]

/-- A uniform function with one entry drawn afresh is uniform. -/
theorem mean_update {I C : Type} [Fintype I] [DecidableEq I] [Fintype C] [Nonempty C] (i : I) (f : (I → C) → ℝ≥0∞) :
    mean (unif C) (fun a => mean (unif (I → C)) fun v => f (update v i a)) = mean (unif (I → C)) f := by
  rw [mean_split i f]
  refine congrArg _ (funext fun a => ?_)
  rw [mean_split i]
  have e (b : C) (r : {j // j ≠ i} → C) :
      update ((Equiv.funSplitAt i C).symm (b, r)) i a = (Equiv.funSplitAt i C).symm (a, r) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  simp only [e, mean_const]

end Control
open Honest Control

/-- **Completion in the real game**: the control wins but for the failures of ML-KEM on the three links. -/
theorem controlWins : ControlWins := by
  intro G κ Yb _ _ F expandA c roles
  have bad : (Env.random Call.law).law (Not <$> realGame F c expandA (control (κ := κ) F c expandA roles)) True ≤
      3 * mean (unif (κ.Coins × κ.Coins)) fun c => ind (Fails κ c) := by
    refine le_trans ?_ (mean_bad κ)
    rw [← mean_update c, ← mean_ind_true, Env.law_map, mean_map, realGame, playWith]
    generalize hk : (fun x : Call G κ ⊕ Empty => _) = k
    have ek (g : (x : Call G κ) → x.Reply) (x : Call G κ ⊕ Empty) :
        fixed g (k x) = .pure (match x with | .inl x => g x | .inr e => e.elim) := by
      subst hk; rcases x with x | ⟨⟨⟩⟩; rfl
    have e : (Prod.fst <$> (control (κ := κ) F c expandA roles).serve
          (host (X := Empty) (RX := fun e => e.elim) F c expandA fun _ => .real) []).via k =
        sample (unif Str32) >>= fun fr => sample (unif (Party → κ.Coins)) >>= fun co =>
          sample (unif (Party → Str32)) >>= fun fresh => sample (unif (Party → Party → κ.Coins)) >>= fun coins =>
            sample (unif Str32) >>= fun key => (Prod.fst <$> (rest F c expandA roles fr co).serve
              (host (X := Empty) (RX := fun e => e.elim) F c expandA fun _ => .real)
                [started roles fresh coins key]).via k := rfl
    rw [e, Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fr _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun co _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun fresh _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_mono _ fun coins _ => ?_
    rw [Env.law_sample_seq, mean_bind]
    refine mean_le _ fun key _ => mean_le _ fun P hP => ind_mono fun hn => ?_
    by_contra hg
    rw [Env.law_random] at hP
    obtain ⟨g, -, hP⟩ := lazy_support _ _ _ hP
    rw [fixed_via g _ k (ek g)] at hP
    obtain ⟨P', s, e, h⟩ := rest_wins (F := F) (c := c) (expandA := expandA) (roles := roles) (RX := fun e : Empty => e.elim)
      (fun x => match x with | .inl x => g x | .inr e => e.elim) fr co fresh coins key fun i j hij =>
        not_not.1 fun hne => hg ⟨i, j, hij, hne⟩
    rw [fixed_of_result _ _ (a := P') (by rw [result_map, e]; rfl)] at hP
    exact hn (((PMF.mem_support_pure_iff _ _).1 hP).symm ▸ h)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (mean_ind_ne_top _ _)) bad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  have h' := (Env.random Call.law).pr_not (realGame F c expandA (control (κ := κ) F c expandA roles))
  have : (Env.random Call.law).Pr (Not <$> realGame F c expandA (control (κ := κ) F c expandA roles)) ≤ 3 * κ.fails := h
  rw [realPr]
  linarith

end Nunatak.Engine.Keygen
