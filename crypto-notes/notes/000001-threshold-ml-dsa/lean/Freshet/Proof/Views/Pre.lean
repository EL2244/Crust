import Freshet.Proof.Views.Joint
import Freshet.Proof.Views.Until
/-! # Two locks: the target key's share drawn before the run

The core draws its share before the run, and the game draws each key's share at the move that fixes the key. For the
target key `κ` the two agree: the game may find the share drawn before the run (`hostPre`), since no move before the key's
reads it and every move after it reads it from the state (`Tools.lawWith_early`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

section Leaves
variable {Q α β : Type} {R : Q → Type}
/-- A property of every result of the continuation holds of every result of the program. -/
theorem leaves_bind_all {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h a
  | draw l f ih => exact fun b => ih b
  | ask x f ih => exact fun v => ih v
theorem leaves_pure {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
/-- A property of every result of the continuation, on the results of the program, holds of every result. -/
theorem leaves_bind {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Leaves (fun a => Leaves P (k a)) p) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun v => ih v (h v)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun v => ih v (h v)
theorem leaves_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := by
  rw [← bind_pure_comp]; exact leaves_bind_all p fun a => h a
end Leaves

variable (St)
/-- The fixing of key `κ` with the share `b` drawn before. -/
def keyWith (a : Rho × Mat) (κ : ℕ) (b : Pair) (r : ZMod 512) (o : Vec 6 Fq) (s : State St) :
    O St (Option (Vec 6 Fq × (St.C → Share St)) × State St) :=
  if κ < St.U ∧ s.keys κ = none then do
    let coins ← sample (unif (St.C → Share St))
    let t := image a.2 (rotP r b) + o
    pure (some (t, coins), { s with keys := update s.keys κ (some ⟨b, r, t, coins⟩) })
  else pure (none, s)
/-- The game's step with the share of key `κ` drawn before. -/
def stepPre (a : Rho × Mat) (κ : ℕ) (b : Pair) : (m : Move St) → State St → O St (m.Reply × State St)
  | .key κ' r o, s => if κ' = κ then keyWith St a κ b r o s else step St a (.key κ' r o) s
  | m, s => step St a m s
/-- With the early reads. -/
def step1Pre (a : Rho × Mat) (κ : ℕ) (b : Pair) (m : Move St) (s : State St) : O St (m.Reply × State St) := do
  let r ← stepPre St a κ b m s
  extra a m r
  pure r
/-- **The flagged host with the share of key `κ` drawn before.** -/
def hostPre (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) : PMF (x.Reply × J1 St) :=
  (lawWith (ro Point.law) (step1Pre St a κ b x j.1) j.2.1).map fun r =>
    (r.1.1, r.1.2, r.2, j.2.2 ∨ badStep x j.1 j.2.1 r.1.2 r.2)
variable {St}

theorem step_key_eq (a : Rho × Mat) (κ : ℕ) (r : ZMod 512) (o : Vec 6 Fq) (s : State St)
    (h : κ < St.U ∧ s.keys κ = none) :
    step St a (.key κ r o) s = sample St.S.share >>= fun b => keyWith St a κ b r o s := by
  simp only [step, keyWith, h, and_self, if_true]

/-- A key that is fixed stays fixed, with the same value. -/
theorem step_keys (a : Rho × Mat) (x : Move St) (s : State St) (κ : ℕ) (h : s.keys κ ≠ none) :
    Leaves (fun r => r.2.keys κ = s.keys κ) (step St a x s) := by
  cases x with
  | hash x => exact leaves_map _ fun _ => rfl
  | oracle z => exact leaves_map _ fun _ => rfl
  | key κ' r o =>
    simp only [step]
    split_ifs with hc
    · refine leaves_bind_all _ fun sh => leaves_bind_all _ fun coins => leaves_pure ?_
      show update s.keys κ' _ κ = s.keys κ
      by_cases e : κ = κ'
      · subst e; exact absurd hc.2 h
      · exact update_of_ne e _ _
    · exact leaves_pure rfl
  | table κ' g =>
    simp only [step]; split_ifs
    · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_pure rfl
    · exact leaves_pure rfl
  | entry i κ' e w =>
    simp only [step]; split_ifs
    · exact leaves_bind_all _ fun _ => leaves_pure rfl
    · exact leaves_pure rfl
  | deal v ψ =>
    simp only [step]; split_ifs
    · exact leaves_bind_all _ fun _ => leaves_pure rfl
    · exact leaves_pure rfl
  | notarize i v M =>
    simp only [step]
    split
    · split_ifs
      · exact leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
          leaves_bind_all _ fun _ => leaves_pure rfl
      · exact leaves_pure rfl
    · exact leaves_pure rfl
  | finalize i v M φ listed chks =>
    simp only [step]
    repeat (first | exact leaves_pure rfl | (refine leaves_bind_all _ fun _ => ?_) | split)

theorem step1_keys (a : Rho × Mat) (x : Move St) (s : State St) (κ : ℕ) (h : s.keys κ ≠ none) :
    Leaves (fun r => r.2.keys κ = s.keys κ) (step1 St a x s) :=
  leaves_bind (leaves_mono (step_keys a x s κ h) fun r hr => leaves_bind_all _ fun _ => leaves_pure hr)

theorem stepPre_eq (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (s : State St)
    (h : ¬ ∃ r o, x = .key κ r o ∧ κ < St.U ∧ s.keys κ = none) : stepPre St a κ b x s = step St a x s := by
  cases x with
  | key κ' r o =>
    simp only [stepPre]
    split_ifs with e
    · subst e
      have hc : ¬ (κ' < St.U ∧ s.keys κ' = none) := fun hc => h ⟨r, o, rfl, hc⟩
      simp only [keyWith, step, hc, if_false]
    · rfl
  | _ => rfl

/-- **The target's share may be drawn before the run.** -/
theorem hostJ1_early {α : Type} (a : Rho × Mat) (κ : ℕ) (p : Prog (Move St) Move.Reply α) (j : J1 St)
    (hj : j.1.keys κ = none) :
    lawWith (hostJ1 St a) p j = St.S.share.bind fun b => lawWith (hostPre St a κ b) p j := by
  refine Tools.lawWith_early St.S.share (fun j : J1 St => j.1.keys κ = none) (fun x j hf => ?_) (fun b x j hf => ?_)
    (fun x j hf r hr => ?_) p j hj
  · by_cases hd : ∃ r o, x = .key κ r o ∧ κ < St.U ∧ j.1.keys κ = none
    · obtain ⟨r, o, rfl, hc⟩ := hd
      refine Or.inr ⟨?_, fun b y hy => ?_⟩
      · simp only [hostJ1, hostPre, step1, step1Pre, stepPre, if_true, step_key_eq a κ r o j.1 hc,
          LawfulMonad.bind_assoc, lawWith_sample_seq, PMF.map_bind]
      · simp only [hostPre, PMF.mem_support_map_iff] at hy
        obtain ⟨y', hy', rfl⟩ := hy
        have := lawWith_leaves (h := ro Point.law) (P := fun r => r.2.keys κ ≠ none) (s := j.2.1) (p := step1Pre St a κ b
          (.key κ r o) j.1) (by
            simp only [step1Pre, stepPre, if_true, keyWith, hc, and_self, if_true]
            exact leaves_bind (leaves_bind_all _ fun _ => leaves_pure (leaves_bind_all _ fun _ => leaves_pure (by simp)))) y' hy'
        exact this
    · exact Or.inl fun b => by simp only [hostPre, hostJ1, step1Pre, step1, stepPre_eq a κ b x j.1 hd]
  · have hd : ¬ ∃ r o, x = .key κ r o ∧ κ < St.U ∧ j.1.keys κ = none := fun ⟨_, _, _, hc⟩ => hf hc.2
    simp only [hostPre, hostJ1, step1Pre, step1, stepPre_eq a κ b x j.1 hd]
  · simp only [hostJ1, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have := lawWith_leaves (step1_keys a x j.1 κ hf) j.2.1 y hy
    exact fun e => hf (this.symm.trans e)
end Freshet.Views
