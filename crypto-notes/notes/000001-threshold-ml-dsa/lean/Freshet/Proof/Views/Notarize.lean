import Freshet.Proof.Views.PlainMoves
/-! # Two locks: the steps of notarize votes

In a view of another key the reduction runs the game's step with the early reads through its oracles
(`obl_notarize_other`). In a view of the target key it runs the game's step, and when the vote makes its digest full,
it binds the core's slot where the game reads the salt (`obl_notarize_target`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}
variable (St)
/-- The reduction's host on a move that it answers by a program of the game through its oracles. -/
theorem hostC_prog (a : Rho × Mat) (κ : ℕ) (x : Move St) (t : RAll St) (q : O St (x.Reply × State St))
    (hx : redStep St a κ x t.1.1.1 = (fun r => (r.1, (r.2, t.1.1.1.2))) <$> q.via ofPoint) :
    hostC St a κ x t = (lawWith hostP q (t.1.1.2, t.2)).map
      (fun r => (r.1.1, ((((r.1.2, t.1.1.1.2), r.2.1), t.1.2), r.2.2))) := by
  obtain ⟨⟨⟨⟨sR, e⟩, TG⟩, cs⟩, TH⟩ := t
  simp only [hostC, under, redCore, redTab, hx, serve_map, lawWith_map, PMF.map_comp]
  rw [plumb a q TG cs TH, PMF.map_comp]
  rfl
variable {St}


section Calls0
variable {Q β γ : Type} {R : Q → Type} {o : Q → Bool}
theorem calls0_bind {p : Prog Q R β} {f : β → Prog Q R γ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
    (p >>= f).Calls o 0 := by simpa using Prog.Calls.bind hp hf
theorem calls0_each {n : ℕ} {f : Fin n → Prog Q R β} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each hf
theorem calls0_map {p : Prog Q R β} {f : β → γ} (hp : p.Calls o 0) : (f <$> p).Calls o 0 := Prog.Calls.map hp
theorem calls0_pure (b : β) : (pure b : Prog Q R β).Calls o 0 := Prog.Calls.pure _ _
theorem calls0_call {x : Q} (h : o x = false) : (call x : Prog Q R (R x)).Calls o 0 := Prog.Calls.call_zero h 0
theorem calls0_sample (p : PMF β) : (sample p : Prog Q R β).Calls o 0 := Prog.Calls.sample _ _
theorem calls0_ite {c : Prop} [Decidable c] {p p' : Prog Q R β} (h : p.Calls o 0) (h' : p'.Calls o 0) :
    (if c then p else p').Calls o 0 := Prog.Calls.ite h h'
end Calls0

theorem protCall_h {κ : ℕ} {s : State St} {T : PTab St} (x : Bytes) :
    protCall {z | TargetPending St κ s T z} (.h x) = false := by simp [protCall]

theorem redStep_notarize_other (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (hv : v / St.L ≠ κ)
    (s : State St) (e : Extra St) :
    redStep St a κ (.notarize i v M) (eraseK κ s, e) =
      (fun r => (r.1, (r.2, e))) <$> ((fun r => (r.1, eraseK κ r.2)) <$> step1 St a (.notarize i v M) s).via ofPoint := by
  simp only [redStep, lift, step_erase a κ (.notarize i v M) trivial s, step1, via_map, via_bind, via_pure,
    bind_map_left, Functor.map_map]
  simp only [← bind_pure_comp, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, Function.comp_def]
  congr 1; funext r
  obtain ⟨rep, s'⟩ := r
  have hk : (eraseK κ s').keys (v / St.L) = s'.keys (v / St.L) := eraseK_keys κ s' _ hv
  have hn : notarizers (eraseK κ s') v = notarizers s' v := rfl
  simp only [hk, eraseK_v1, eraseK_locks, eraseK_tabs, extra, touch, hn]
  rcases rep with _ | vote
  · simp
  rcases h1 : s'.v1 i v with _ | ⟨M', dig, c⟩
  · simp
  by_cases hf : (notarizers s' v dig).card = St.D
  · rcases hl : s'.locks v with _ | P
    · simp
    rcases hkk : s'.keys (v / St.L) with _ | k
    · simp
    rcases ht : s'.tabs i (v / St.L) with _ | ⟨tab, ent⟩
    · simp
    rcases he : entAt ent v with _ | ⟨n, w1⟩
    · simp [he, hf]
    simp only [hf, if_true, hv, if_false, Option.bind_some, he, via_bind, via_pure]
    simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    rfl
  · simp only [hf, if_false, via_pure, LawfulMonad.pure_bind]
    rcases s'.locks v <;> rcases s'.keys (v / St.L) <;> rcases s'.tabs i (v / St.L) with _ | ⟨_, ent⟩ <;> simp [hf]
    all_goals (rcases entAt ent v with _ | ⟨_, _⟩ <;> simp [hf])

theorem step1_notarize_calls0 (a : Rho × Mat) (κ : ℕ) (i : Fin St.N) (v : ℕ) (M : Bytes) (s T : _) :
    (step1 St a (.notarize i v M) s).Calls (protCall {z | TargetPending St κ s T z}) 0 := by
  simp only [step1, step, extra, touch, hashG, hashH, digest, challengeOf]
  repeat (first
    | exact calls0_pure _ | exact calls0_sample _
    | exact calls0_call (protCall_h _) | exact calls0_call (protCall_g_nonpad fun _ _ _ => by simp)
    | refine calls0_bind ?_ fun _ => ?_ | refine calls0_each fun _ => ?_ | refine calls0_map ?_
    | refine calls0_ite ?_ ?_ | split)

theorem parts_of_agree (a : Rho × Mat) (κ : ℕ) (b : Pair) {s s' : State St} {T T' : PTab St} (hS : Settled a κ s T)
    (hA : AgreeK κ s s') (hE : Extends T T') :
    extraOf St a κ b s' T' = extraOf St a κ b s T ∧ coreOf St a κ b s' T' = coreOf St a κ b s T ∧
      ∀ z, TargetPending St κ s' T' z ↔ TargetPending St κ s T z := by
  obtain ⟨he, hc, hp⟩ := absParts_stable a κ b hS hE
  obtain ⟨he', hc', -⟩ := absParts_congr a b hA T'
  exact ⟨he'.symm.trans he, hc'.symm.trans hc, fun z => (targetPending_congr hA T' z).symm.trans (hp z)⟩

theorem agree_notarize_other (κ : ℕ) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (hv : v / St.L ≠ κ)
    (s : State St) : Leaves (fun r => AgreeK κ s r.2) (step1 St a (.notarize i v M) s) := by
  refine leaves_bind (leaves_mono (P := fun r => AgreeK κ s r.2) ?_ fun r hr => leaves_bind_all _ fun _ => leaves_pure hr)
  simp only [step]
  split
  · split_ifs
    · refine leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ => leaves_bind_all _ fun _ =>
        leaves_pure ⟨rfl, rfl, fun j w hw => ?_, fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
      have hne : w ≠ v := fun e => hv (e ▸ hw)
      by_cases hj : j = i
      · subst hj; simp [update_of_ne hne]
      · simp [update_of_ne hj]
    · exact leaves_pure (AgreeK.refl κ s)
  · exact leaves_pure (AgreeK.refl κ s)

/-- **The step of a notarize vote in a view of another key.** -/
theorem obl_notarize_other (a : Rho × Mat) (κ : ℕ) (b : Pair) (i : Fin St.N) (v : ℕ) (M : Bytes) (hv : v / St.L ≠ κ)
    (j : J1 St) (hb : ¬ j.2.2) (hS : Settled a κ j.1 j.2.1)
    (F : (Move.notarize (St := St) i v M).Reply × RAll St → ℝ≥0∞) :
    mean (hostPre St a κ b (.notarize i v M) j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ (.notarize i v M) (absR St a κ b j)) F := by
  refine obl_gen a κ b _ j hb (step1 St a (.notarize i v M) j.1) rfl ?_ (fun r hr _ => ?_)
    (noflag_of_calls (step1_notarize_calls0 a κ i v M j.1 j.2.1) _) F
  · rw [hostC_prog St a κ _ _ ((fun r => (r.1, eraseK κ r.2)) <$> step1 St a (.notarize i v M) j.1)
      (redStep_notarize_other a κ i v M hv j.1 _), lawWith_map, PMF.map_comp]
    rfl
  · exact parts_of_agree a κ b hS (lawWith_leaves (agree_notarize_other κ a i v M hv j.1) _ r hr)
      (ro_extends Point.law _ _ r hr)
end Freshet.Views
