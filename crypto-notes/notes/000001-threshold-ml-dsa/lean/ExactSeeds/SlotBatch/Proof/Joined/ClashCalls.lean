import ExactSeeds.SlotBatch.Proof.Joined.Plan
import SeedEngine.Proof.HonestStraight
import Common.Tools.Coupled
/-! # The calls of the preparation that can give a new name, digest or salt -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Clash
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SeedEngine SeedEngine.Setting

section General
variable {Q α σ : Type} {R : Q → Type}
/-- Three counts give a count with the weights 2, 1 and 1. -/
theorem spent_three {o₁ o₂ o₃ : Q → Bool} {p : Prog Q R α} {a b c n : ℕ} (h₁ : p.Calls o₁ a) (h₂ : p.Calls o₂ b)
    (h₃ : p.Calls o₃ c) (l : 2 * a + b + c ≤ n) :
    p.Spent (fun x => 2 * (o₁ x).toNat + (o₂ x).toNat + (o₃ x).toNat) n := by
  induction p generalizing a b c n with
  | ret x => trivial
  | draw q k ih => exact fun x => ih x (h₁ x) (h₂ x) (h₃ x) l
  | ask x k ih =>
    have e₁ := h₁.1; have e₂ := h₂.1; have e₃ := h₃.1
    exact ⟨by dsimp only; omega, fun r => ih r (h₁.2 r) (h₂.2 r) (h₃.2 r) (by dsimp only; omega)⟩
/-- A value with a budget that no answer raises in the mean. -/
theorem mean_budget {h : (x : Q) → σ → PMF (R x × σ)} {c : Q → ℕ} {V : σ → ℕ → ENNReal}
    (mono : ∀ s m m', m' ≤ m → V s m' ≤ V s m)
    (hh : ∀ x s m, c x ≤ m → mean (h x s) (fun r => V r.2 (m - c x)) ≤ V s m) {p : Prog Q R α} {n m : ℕ}
    (hp : p.Spent c n) (l : n ≤ m) (s : σ) : mean (lawWith h p s) (fun r => V r.2 (m - n)) ≤ V s m := by
  induction p generalizing s n m with
  | ret a => exact (mean_pure _ _).le.trans (mono _ _ _ (Nat.sub_le _ _))
  | draw q k ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b (hp b) l s)
  | ask x k ih =>
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun r _ => ?_).trans (hh x s m (hp.1.trans l)))
    have := ih r.1 (m := m - c x) (hp.2 r.1) (Nat.sub_le_sub_right l _) r.2
    rwa [show m - c x - (n - c x) = m - n by have := hp.1; omega] at this
end General

section Engine
variable {G : Setting} [G.Chosen]
/-- Calls for a name or a step of the chain. -/
def nc : G.Hash → Bool
  | .name _ | .chain .. => true
  | _ => false
def ncAdv : G.Adv → Bool
  | .hash z => nc z
  | _ => false
theorem quiet {α : Type} {p : G.Acts α} (h : p.Calls SeedEngine.Proof.hashes 0) : p.Calls ncAdv 0 :=
  h.of_le fun x => by cases x <;> simp [ncAdv, SeedEngine.Proof.hashes]

theorem grow_calls (g : G.Dg) (j : G.H) {part : ℕ → (ℕ → G.K.Λ) → G.Acts (G.K.Λ × G.K.Λ)}
    (hp : ∀ i z, (part i z).Calls ncAdv 0) : ∀ n, (grow (fun c => call (Adv.hash c)) g j part n).Calls ncAdv 0
  | 0 => trivial
  | n + 1 => .bind (b := 0) (grow_calls g j hp n) fun _ => .bind (b := 0) (hp _ _) fun _ =>
      .bind (b := 0) (.call_zero rfl 0) fun _ => trivial
theorem trees_calls (P : G.Program) (g : G.Dg) (m : G.Msg) :
    ∀ l : List G.H, (trees (fun c => (call (Adv.hash c) : G.Acts _)) P g m l).Calls ncAdv 0
  | [] => trivial
  | j :: l => .bind (b := 0) (grow_calls g j (fun _ _ => .pure _ _) _) fun _ => .bind (b := 0) (trees_calls P g m l) fun _ => trivial
theorem advance_calls (X : G.Profile) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg) (e : G.Str) :
    (advance (fun c => (call (Adv.hash c) : G.Acts _)) X P j v sent e).Calls ncAdv 1 := by
  unfold advance
  dsimp only
  split
  · trivial
  refine .ite trivial (.bind (b := 0) (.call_one _) fun a => ?_)
  simp only [SeedEngine.Proof.ite_seq]
  refine .bind (b := 0) (.ite (.call_zero rfl 0) (.ite (.call_zero rfl 0) trivial)) fun _ => ?_
  exact .bind (b := 0) (.ite (trees_calls ..) trivial) fun _ => trivial
theorem sends_calls (X : G.Profile) (M : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track) :
    (sends X M s j n L T).Calls ncAdv 0 := by
  unfold sends
  dsimp only
  split_ifs
  · refine .bind (b := 0) ?_ fun _ => trivial
    unfold sendsRound
    refine .bind (b := 0) (.call_zero rfl 0) fun las => .bind (b := 0) (.call_zero rfl 0) fun a =>
      .sample_bind fun u => .sample_bind fun u' => .bind (b := 0) (.call_zero rfl 0) fun b => ?_
    exact .bind (b := 0) (grow_calls _ _ (fun _ _ => .ite (.pure _ _) (.sample _ _)) _) fun _ => trivial
  · trivial
  all_goals exact .bind (b := 0) (.call_zero rfl 0) fun _ => .bind (b := 0) (.call_zero rfl 0) fun _ => .sample_bind fun _ => trivial
theorem spoils_calls (D : G.Draw) (P : G.Program) (t : G.Table) (rid : G.Dg) (T : G.Track) :
    (SeedEngine.Setting.spoilsBy D P t rid T).Calls ncAdv 0 := by
  unfold SeedEngine.Setting.spoilsBy
  refine .ite (.bind (b := 0) (.call_zero rfl 0) fun a => ?_) trivial
  rcases a with _ | ⟨rest, car, priv⟩
  · trivial
  · dsimp only
    split_ifs
    exacts [.map (.sample _ _), trivial]
theorem simulator_calls (X : G.Profile) (M : G.Program → G.Matching) (D : G.Draw) (c : G.Bare) (s : G.Sim) :
    (SeedEngine.Setting.simulatorBy X M D c s).Calls ncAdv (match c with | .reply .. => 1 | _ => 0) := by
  have stop (i k) {β : Type} (f : G.Sim → β) : (f <$> fails s i k).Calls ncAdv 0 := .map (quiet (SeedEngine.Proof.fails_calls ..))
  cases c with
  | fix k => exact .map (.call_zero rfl 0)
  | started i n x rid =>
    simp only [SeedEngine.Setting.simulatorBy, simulator]
    split
    exacts [trivial, fun _ => trivial]
  | join i n y =>
    simp only [SeedEngine.Setting.simulatorBy, simulator]
    split
    · split
      · exact .ite (.bind (b := 0) (.call_zero rfl 0) fun _ => sends_calls ..) (stop ..)
      · trivial
    · trivial
  | reply i n e =>
    simp only [SeedEngine.Setting.simulatorBy, simulator]
    split
    · split
      · refine .ite (.bind (b := 0) (advance_calls ..) fun a => ?_) ((stop ..).mono zero_le_one)
        cases a with
        | none => exact stop ..
        | some v =>
          dsimp only
          split_ifs
          · exact .bind (b := 0) (.bind (b := 0) (quiet (SeedEngine.Proof.follows_calls ..)) fun _ =>
              spoils_calls ..) fun _ => sends_calls ..
          · exact sends_calls ..
      · trivial
    · trivial
  | aside i n p y =>
    simp only [SeedEngine.Setting.simulatorBy, simulator]
    split
    exacts [.ite trivial (stop ..), trivial]
  | verdict i n y =>
    simp only [SeedEngine.Setting.simulatorBy, simulator]
    split
    · split
      · exact .bind (b := 0) (.call_zero rfl 0) fun _ => .ite (.bind (b := 0) (.call_zero rfl 0) fun _ => trivial) (stop ..)
      · trivial
    · trivial

def midStart : G.Both → Bool | .inl (.start ..) => true | _ => false
def midDraw : G.Both → Bool | .inl (.draw _) => true | _ => false
def midHash : G.Both → Bool | .inr c => ncAdv c | _ => false
theorem front_hash (X : G.Profile) (M : G.Program → G.Matching) (D : G.Draw) (c : G.Call) (s : G.Sim) :
    (SeedEngine.Setting.frontBy X M D c s).Calls midHash (match c with | .hash _ | .reply .. => 1 | _ => 0) := by
  have side {α : Type} {p : G.Acts α} {n : ℕ} (h : p.Calls ncAdv n) :
      (SeedEngine.Setting.acts p).Calls midHash n := by
    simpa [SeedEngine.Setting.acts] using Prog.Calls.via (o' := midHash) (k := 1) (g := fun c => (call (Sum.inr c) : Prog G.Both (Both.Ans G) _))
      (fun c => (Prog.Calls.call _).mono (by simp [midHash])) h
  cases c with
  | hash z => exact .map (.call_one _)
  | start i x priv =>
    refine Prog.Calls.bind (b := 0) (.call_zero rfl 0) fun a => ?_
    rcases a with _ | ⟨rid, k⟩
    exacts [trivial, .map (side (simulator_calls X M D (.started ..) s))]
  | join i k y entry => exact .bind (a := 0) (b := 0) (.call_zero rfl 0) fun _ => side (simulator_calls X M D (.join ..) s)
  | reply i k e entry => exact .bind (a := 0) (b := 1) (.call_zero rfl 0) fun _ => side (simulator_calls X M D (.reply ..) s)
  | fix k => exact side (simulator_calls X M D (.fix _) s)
  | aside i k p y => exact side (simulator_calls X M D (.aside ..) s)
  | verdict i k y => exact side (simulator_calls X M D (.verdict ..) s)
  | _ => exact .map (.call_zero rfl 0)
theorem frontBy_other {X : G.Profile} {M : G.Program → G.Matching} {D : G.Draw} {c : G.Call} {s : G.Sim}
    (r : ¬ ∃ i n e y, c = .reply i n e y) : SeedEngine.Setting.frontBy X M D c s = front X M c s := by
  cases c <;> first | rfl | exact (r ⟨_, _, _, _, rfl⟩).elim
theorem front_start (X : G.Profile) (M : G.Program → G.Matching) (D : G.Draw) (c : G.Call) (s : G.Sim) :
    (SeedEngine.Setting.frontBy X M D c s).Calls midStart (match c with | .start .. => 1 | _ => 0) := by
  by_cases r : ∃ i n e y, c = .reply i n e y
  · obtain ⟨i, n, e, y, rfl⟩ := r
    exact .bind (a := 0) (b := 0) (.call_zero rfl 0) fun _ =>
      Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (.none _ _)
  rw [frontBy_other r]
  have k := (SeedEngine.Proof.oneSide G).2 X M c s
  split
  · exact k.1.of_le fun x => by rcases x with x | x <;> simp [midStart]
  · rename_i ne
    refine k.2.of_le fun x => ?_
    rcases x with (_ | _ | _ | _ | _ | _) | x <;> simp [midStart]
    cases c <;> simp_all [Call.user]
theorem front_draw (X : G.Profile) (M : G.Program → G.Matching) (D : G.Draw) (c : G.Call) (s : G.Sim) :
    (SeedEngine.Setting.frontBy X M D c s).Calls midDraw (match c with | .draw _ => 1 | _ => 0) := by
  by_cases r : ∃ i n e y, c = .reply i n e y
  · obtain ⟨i, n, e, y, rfl⟩ := r
    exact .bind (a := 0) (b := 0) (.call_zero rfl 0) fun _ =>
      Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun _ => .call_zero rfl _) (.none _ _)
  rw [frontBy_other r]
  have k := (SeedEngine.Proof.oneSide G).2 X M c s
  split
  · exact k.1.of_le fun x => by rcases x with x | x <;> simp [midDraw]
  · rename_i ne
    refine k.2.of_le fun x => ?_
    rcases x with (_ | _ | _ | _ | _ | _) | x <;> simp [midDraw]
    cases c <;> simp_all [Call.user]
end Engine

section Layers
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound}
def ncAsk : Prep.Ask J.E (J.ρ h) → Bool | .hash z => nc z | _ => false
def lowStart : J.E.User ⊕ Prep.Ask J.E (J.ρ h) → Bool | .inl (.start ..) => true | _ => false
def lowDraw : J.E.User ⊕ Prep.Ask J.E (J.ρ h) → Bool | .inl (.draw _) => true | _ => false
def lowHash : J.E.User ⊕ Prep.Ask J.E (J.ρ h) → Bool | .inr c => ncAsk c | _ => false
/-- The cost of a call of the preparation. -/
def lowCost (x : J.E.User ⊕ Prep.Ask J.E (J.ρ h)) : ℕ := 2 * (lowStart x).toNat + (lowDraw x).toNat + (lowHash x).toNat

theorem mends_calls (s : J.E.Func) (rid : J.E.Dg) (y : Prep.Page (J.link h)) :
    (Prep.mends (J.link h) J.π.reading J.D.A s rid y).Calls ncAsk 0 := by
  unfold Prep.mends
  refine .bind (b := 0) (.call_zero rfl 0) fun _ => .bind (b := 0) (.call_zero rfl 0) fun a => ?_
  split <;> trivial
theorem prep_calls (c : J.E.Adv) (pages : J.Pages h) :
    (Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).Calls ncAsk (ncAdv c).toNat := by
  have play (c : J.E.Adv) (hc : ∀ z, c ≠ .hash z) (s : J.E.Func) : ((adversary J.matching c s).via fun z =>
      (call (R := Prep.Ask.Ans) (Prep.Ask.hash z) : Prep.Acts (G := J.E) (Prep.Design.dealing h) _)).Calls ncAsk 0 := by
    have k := (SeedEngine.Proof.functionalityCalls J.E J.X J.matching s).2 c
    have z : (adversary J.matching c s).Calls (fun _ => true) 0 := by cases c <;> first | exact k | exact absurd rfl (hc _)
    simpa using Prog.Calls.via (o' := ncAsk (h := h)) (k := 1) (fun z => by simpa using Prog.Calls.call_one _) z
  cases c with
  | hash z => exact .map (.call _)
  | fix k => exact .map (.call_zero rfl 0)
  | points => exact .map (.call_zero rfl 0)
  | go i n => exact .map (.call_zero rfl 0)
  | _ =>
    refine .bind (a := 0) (b := 0) (.call_zero rfl 0) fun s => ?_
    have opt {α : Type} (o : Option α) (q : PMF α) :
        (o.elim (sample q) pure : Prep.Acts (G := J.E) (Prep.Design.dealing h) α).Calls ncAsk 0 := by
      cases o; exacts [.sample _ _, trivial]
    dsimp only
    repeat' first
      | exact .pure _ _ | exact mends_calls .. | exact opt .. | exact .call_zero (by rfl) 0 | refine .ite ?_ ?_
      | (refine .bind (a := 0) (b := 0) (play _ (by intro z k; cases k) _) fun ⟨_, _⟩ => ?_; dsimp only)
      | refine .bind (a := 0) (b := 0) ?_ fun _ => ?_ | split
theorem layers_spent (c : J.E.Call) (w : J.Inner h) : (layers c w).Spent lowCost
    (2 * (match c with | .start .. | .join .. | .reply .. => true | _ => false : Bool).toNat +
      (match c with | .draw _ => true | _ => false : Bool).toNat + (match c with | .hash _ => true | _ => false : Bool).toNat) := by
  have through {o : J.E.Both → Bool} {o' : J.E.User ⊕ Prep.Ask J.E (J.ρ h) → Bool} {n : ℕ}
      (h₁ : ∀ c, o' (.inl c) = o (.inl c))
      (h₂ : ∀ c pages, ((Prep.simulator (J.link h) J.π.reading J.D.A J.matching c pages).via fun y =>
        call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)).Calls o' (o (.inr c)).toNat)
      (k : (SeedEngine.Setting.frontBy J.X J.matching J.sampled c w.sim).Calls o n) : (layers c w).Calls o' n := by
    unfold layers
    rw [← one_mul n]
    refine Prog.Calls.serve (fun x s => ?_) k _
    rw [one_mul]
    cases x with
    | inl c => exact .map (h₁ c ▸ .call _)
    | inr c => exact h₂ c s
  have none {o' : J.E.User ⊕ Prep.Ask J.E (J.ρ h) → Bool} (ho : ∀ y, o' (.inr y) = false) {α : Type}
      (p : Prep.Acts (G := J.E) (Prep.Design.dealing h) α) :
      (p.via fun y => call (R := Two (User.Ans J.E) (Prep.Ask.Ans (ρ := J.ρ h))) (.inr y)).Calls o' 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (m := 0) (fun c => .call_zero (ho c) _) (.none p 0)
  refine spent_three (through (o := midStart) (fun c => by cases c <;> rfl) (fun _ _ => none (fun _ => rfl) _) (front_start ..))
    (through (o := midDraw) (fun c => by cases c <;> rfl) (fun _ _ => none (fun _ => rfl) _) (front_draw ..))
    (through (o := midHash) (fun c => rfl) (fun c pages => ?_) (front_hash ..)) (by cases c <;> simp)
  simpa [midHash] using Prog.Calls.via (o' := lowHash (h := h)) (k := 1)
    (fun y => (Prog.Calls.call (Sum.inr y)).mono (by simp [lowHash])) (prep_calls c pages)
end Layers
end ExactSeeds.SlotBatch.Joined.Proof.Clash
