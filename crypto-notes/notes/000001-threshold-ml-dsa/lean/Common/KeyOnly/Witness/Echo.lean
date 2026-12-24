import Common.KeyOnly.Proof.Top
import Common.KeyOnly.Proof.Recover
/-! # The premises can be met

A signer that shows its key, opens attempts on a uniform commitment and shows the value of the hash there. Its simulator
draws the value and writes it. -/
noncomputable section
namespace Common.KeyOnly.Witness
open Classical Function
abbrev Reply : Option Bytes → Type | none => Public | some _ => Option Opened
def one : PMF (List High × Unit) := (unif High).map fun w => ([w], ())
@[reducible] def echo (C : Caps) : Signer where
  Call := Option Bytes
  State := Unit
  Side := Unit
  Sim := Unit × ℕ
  Reply := Reply
  key := ideal Stock.key
  start := ()
  step k
    | none, s => .ret (k.pub, s)
    | some m, s => .ask (.attempt m one) fun r => .ret (r.map Prod.fst, s)
  valid _ := True
  simStart := ((), 0)
  sim k
    | none, s => .ret ((k, []), s)
    | some m, s => if C.Allow s.2 one then .draw (unif High) fun w => .draw (unif (Fin 1 → Out)) fun y =>
        .ret ((some [(w, y 0)], [(m, [(w, y 0)])]), (), s.2 + 1) else .ret ((none, []), s)
/-- The simulator is exact, each step is light, and attempts are allowed at `ε = 16^(-1536)`. -/
theorem premises_met (C : Caps) : Close (echo C) C (fun _ => True) (chain []) ∧ Light (echo C) 1 ∧
    RatioLe (.ofReal 1) (echo C).key (ideal Stock.key) ∧
    ∀ n < C.Q, 1 ≤ C.m → (Fintype.card High : ℝ)⁻¹ ≤ C.ε → C.Allow n one := by
  refine ⟨fun ball k D _ => le_of_eq ?_, ⟨?_, ?_⟩, fun _ => by simp [echo], fun n hn hm hε => ⟨hn, fun z hz => ?_, fun w => ?_⟩⟩
  · have : detached (echo C) C ball k = fun x s => fixed ball ((echo C).sim k.pub x s) := by
      funext x s
      rcases x with _ | m
      · exact PMF.pure_map ..
      · show PMF.map _ (PMF.bind (detach C ball (.attempt m one) (s.2, [])) fun r => PMF.pure _) =
          fixed ball (if C.Allow s.2 one then _ else _)
        rw [detach]
        by_cases h : C.Allow s.2 one
        · rw [if_pos h, if_pos h]
          show PMF.map _ (PMF.bind (PMF.bind one fun z => PMF.bind _ fun y => PMF.pure _) _) = _
          simp only [one, PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.pure_bind, PMF.pure_map, comp_def]; rfl
        · rw [if_neg h, if_neg h]
          exact (congrArg _ (PMF.pure_bind (none, s.2, []) _)).trans (PMF.pure_map ..)
    rw [this]; simp only [echo, and_true]; rfl
  · rintro k (_ | m) s
    · trivial
    · exact ⟨le_rfl, fun _ => trivial⟩
  · rintro k (_ | m) s
    · exact ⟨trivial, Nat.zero_le _⟩
    · show Prog.Calls _ (if C.Allow s.2 one then _ else _) 1 ∧ Leaves _ (if C.Allow s.2 one then _ else _)
      by_cases h : C.Allow s.2 one
      · rw [if_pos h]; exact ⟨fun _ _ => trivial, fun _ _ => le_rfl⟩
      · rw [if_neg h]; exact ⟨trivial, Nat.zero_le _⟩
  · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ⟨List.nodup_singleton w, hm⟩
  · rw [one, PMF.map_comp]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hε)
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast, ← unif_apply w, ← mean_ind_true,
      KeyOnly.mean_map', ← mean_ind_eq]
    exact mean_congr _ fun a _ => ind_congr (List.mem_singleton.trans eq_comm)

/-! ## The game can be won -/
/-- A signer that shows its secret. -/
@[reducible] def leak : Signer where
  Call := Unit
  State := Unit
  Side := Unit
  Sim := Unit
  Reply _ := Key
  key := ideal Stock.key
  start := ()
  step k _ s := .ret (k, s)
  valid _ := True
  simStart := ()
  sim k _ s := .ret (((k.1, 0), []), s)
/-- The adversary that signs a random message with it. -/
def thief (L : ℕ) : Forger leak := .ask (.inr ()) fun k => Prog.via (fun x => call (R := Two (fun _ => Out) leak.Reply) (.inl x))
  (do let m ← sample (LowBits.message [])
      pure (m, (← Stock.sign call 55 L k.1 k.2 m).getD ⟨[], 0, fun _ => false⟩) : P (Bytes × Sig))
theorem leak_loses (C : Caps) (L : ℕ) : 1 ≤ Pr (game leak C (thief L)) + LowBits.fail .rom [] Stock.key L := by
  have pass {α} (k : Key) (p : P α) (s) :
      (p.via fun x => call (R := Two (fun _ => Out) leak.Reply) (.inl x)).serve (host leak C k) s = (·, s) <$> p := by
    induction p with
    | ret a => rfl
    | draw p f ih => exact congrArg _ (funext ih)
    | ask x f ih => exact congrArg _ (funext ih)
  have := Whole.lift (fun _ : Bytes => unif Out) (pure True) (game leak C (thief L))
    (do let a ← sample (unif _); let s ← sample Stock.key; let m ← sample (LowBits.message [])
        (← Stock.sign call 55 L a s m).elim (pure True) fun σ => do pure (sampleInBall (← call σ.ct) = 0)) (pure False) 1 0 fun g => by
    have run (k : Key) : (thief L).serve (host leak C k) ((), []) = (do
        let m ← sample (LowBits.message [])
        pure ((m, (← Stock.sign call 55 L k.1 k.2 m).getD ⟨[], 0, fun _ => false⟩), (), [])) := by
      have := pass k (do
        let m ← sample (LowBits.message [])
        pure (m, (← Stock.sign call 55 L k.1 k.2 m).getD ⟨[], 0, fun _ => false⟩)) ((), [])
      refine this.trans ?_
      exact (Law.bind_assoc ..).trans (congrArg _ (funext fun m => Law.bind_assoc ..))
    rw [fixed_false, one_mul, add_zero, add_zero, fixed_pure, pure_true, ind_pos trivial]
    simp only [game, leak, ideal] at run ⊢
    simp only [run, fixed_bind, fixed_sample, fixed_pure, fixed_accepts (fixed_call g), bind_true, pure_true, PMF.pure_bind,
      mean_bind, List.not_mem_nil, not_false_eq_true, and_true]
    show 1 ≤ mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ + _
    simp only [mean_bind, mean_pure, ← mean_add]
    refine le_mean _ fun a _ => le_mean _ fun s hs => le_mean _ fun m _ => ?_
    rw [mean_add]
    refine (signs (fixed_call g) L a (Stock.key_short hs) (Stock.key_short hs) rfl m ⟨[], 0, fun _ => false⟩).trans ?_
    refine add_le_add (mean_mono _ fun r _ => ind_mono fun h => ⟨h, trivial, List.not_mem_nil⟩) (mean_mono _ fun r _ => ?_)
    cases r with
    | none => exact (ind_le_one _).trans (le_of_eq ((pure_true True).trans (ind_pos trivial)).symm)
    | some σ => rw [ind_neg (Option.some_ne_none σ)]; exact zero_le
  rw [one_mul, add_zero, show lazy _ (pure False) _ True = 0 from (pure_true False).trans (ind_neg not_false), add_zero,
    show lazy _ (pure True) _ True = 1 from (pure_true True).trans (ind_pos trivial)] at this
  simp only [← Ladder.law_eq_lazy] at this
  have := toReal_le_add (law_top _) (law_top _) this
  exact this.trans (le_of_eq (congrArg _ (Ladder.rom_pr _).symm))
end Common.KeyOnly.Witness
