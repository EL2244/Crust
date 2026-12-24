import Rime.Proof.Shake.MarkRel
open Common Common.Hop Rime.Model Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.Shake.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Control Rime.Model.Key
open Shared.Games.Roster.Core.Sim (lawWith_bind lawWith_map lawWith_call lawWith_via)
open scoped ENNReal
section
variable {ρ : Row} {W : World ρ.n} {α β ι : Type} (g : (z : Ora (signer ρ W)) → z.Ans)
def Gives (u : Y (signer ρ W) α) (P : α → Prop) : Prop := ∀ o ∈ (fixed g u.run).support, ∃ y, o = some y ∧ P y
variable {g}
theorem Gives.pure {a : α} {P : α → Prop} (h : P a) : Gives g (Pure.pure a) P := fun _ ho => ⟨a, (PMF.mem_support_pure_iff _ _).1 ho, h⟩
theorem Gives.bind {u : Y (signer ρ W) α} {f : α → Y (signer ρ W) β} {P : β → Prop} (h : Gives g u fun _ => True) (h' : ∀ a, Gives g (f a) P) :
    Gives g (u >>= f) P := fun o ho => by
  have e : fixed g (u >>= f).run = _ := Hop.fixed_bind g u.run _
  rw [e, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, ha, ho⟩ := ho
  obtain ⟨y, rfl, -⟩ := h a ha
  exact h' y o ho
theorem Gives.lift (p : X (signer ρ W) α) : Gives g (OptionT.lift p) fun _ => True := fun o ho => by
  have e : fixed g (OptionT.lift p : Y (signer ρ W) α).run = _ := Hop.fixed_bind g p _
  rw [e, PMF.mem_support_bind_iff] at ho
  obtain ⟨a, -, ho⟩ := ho
  exact ⟨a, (PMF.mem_support_pure_iff _ _).1 ho, trivial⟩
theorem Gives.mapM (l : List ι) {f : ι → Y (signer ρ W) α} (h : ∀ a, Gives g (f a) fun _ => True) : Gives g (l.mapM f) fun _ => True := by
  induction l with
  | nil => exact .pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .pure trivial
theorem gives_round1 (p seed i) : Gives g (Model.round1 p seed i) fun y => ∃ run rs e, y = (.one e, .one run rs e) :=
  .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.lift _) fun _ =>
    .bind (.lift _) fun _ => .bind (.lift _) fun _ => .bind (.mapM _ fun _ => .bind (.mapM _ fun _ => .lift _) fun _ => .lift _)
    fun _ => .pure ⟨_, _, _, rfl⟩
def strip (t : Model.State ρ W) : Model.State ρ W := { t with runs := t.runs.map fun y => (y.1, none) }
theorem within_strip (k least) (t : Model.State ρ W) : Within k least (strip t) ↔ Within k least t := by
  simp only [Within, strip, List.length_map, List.countP_map, comp_def]
theorem request_strip (x m y) (t : Model.State ρ W) :
    Model.answer x (.request m y) (strip t) = (fun r => (r.1, strip r.2)) <$> Model.answer x (.request m y) t := by
  simp only [Model.answer, strip]
  cases t.processes[m]? with
  | none => rfl
  | some a => simp only [Functor.map_map]
theorem request_keeps (x m y) (t : Model.State ρ W) : ∀ r ∈ (fixed g (Model.answer x (.request m y) t)).support,
    r.2.vk = t.vk ∧ r.2.description = t.description ∧ r.2.runs = t.runs := fun r hr => by
  simp only [Model.answer] at hr
  split at hr
  · rw [fixed_map, PMF.mem_support_map_iff] at hr
    obtain ⟨_, -, rfl⟩ := hr; exact ⟨rfl, rfl, rfl⟩
  · cases (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, rfl, rfl⟩
variable {σ : Type} (C : Whole.Coding (signer ρ W)) (G : (z : Hash) → Ans C.L z)
theorem fixed_pointOf (k m y) : fixed G (pointOf (fun y => text C (.f y)) k m y) = fixed (tab C G) (pointOf (fun y => call (Ora.f y)) k m y) := by
  rw [← fixed_text]
  congr 1
  unfold pointOf
  cases Strong.sigDecode y with
  | none => rfl
  | some s => simp only [Option.elim_some, verify, recompute, Common.digest, Common.via_bind, Common.via_pure, via_call]
theorem fixed_round1 (p seed i) : fixed G (round1 (σ := σ) C p seed i).run = (fixed (tab C G) (Model.round1 p seed i).run).map
    fun o => o.bind fun y => (bare y.1).map (·, .other y.2) := by
  refine (Hop.fixed_bind G ((Model.round1 p seed i).run.via (text C)) _).trans ?_
  rw [fixed_text]
  refine congrArg _ (funext fun o => ?_)
  rcases o with _ | y
  · rfl
  · change fixed G (up C (need (bare y.1)) >>= fun m => pure (m, Run.other y.2) : Step C _).run = PMF.pure ((bare y.1).map _)
    cases bare (σ := σ) y.1 <;> rfl
end

variable {ρ : Row} {σ α β VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK} (x : Tests) (C : Whole.Coding (signer ρ (marked W₀ lab σ)))
  (G : (z : Hash) → Ans C.L z) (S : Coded C.L VK σ)
def mid : (c : (Hash ⊕ Model.Move ρ (marked W₀ lab σ)) ⊕ Want ρ.n) → Model.State ρ (marked W₀ lab σ) →
    Code C.L (Mid ρ (marked W₀ lab σ) σ C.L c × Model.State ρ (marked W₀ lab σ))
  | .inl (.inl z), s => (·, s) <$> call z
  | .inl (.inr y), s => (Model.answer x y s).via (text C)
  | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else
      text C (.h (.identity (s.seed j))) >>= fun xi => S.sign xi y.1 y.2 rnd
def lw (p : Under ρ (marked W₀ lab σ) σ C.L α) (t : Model.State ρ (marked W₀ lab σ)) :=
  lawWith (Sim.bare fun c t => fixed G (mid x C S c t)) p t
theorem lw_pure (a : α) (t) : lw x C G S (pure a) t = .pure (a, t) := rfl
theorem lw_bind (p : Under ρ (marked W₀ lab σ) σ C.L α) (f : α → Under ρ (marked W₀ lab σ) σ C.L β) (t) :
    lw x C G S (p >>= f) t = (lw x C G S p t).bind fun r => lw x C G S (f r.1) r.2 := Roster.Core.Sim.lawWith_bind ..
theorem lw_map (p : Under ρ (marked W₀ lab σ) σ C.L α) (f : α → β) (t) :
    lw x C G S (f <$> p) t = (lw x C G S p t).map fun r => (f r.1, r.2) := Roster.Core.Sim.lawWith_map ..
theorem lw_hashed {p : Code C.L α} (h : NoDraw p) (t) : lw x C G S (hashed p) t = .pure (ev G p, t) := by
  refine (lawWith_via (Sim.bare fun c t => fixed G (mid x C S c t)) (a := fun z => .ask (.inl (.inl (.inl z))) .ret) (g := G)
    (t := t) (fun z => PMF.pure_bind (G z, t) _) p).trans ?_
  rw [fixed_of_noDraw G h]; exact PMF.pure_map ..
theorem lw_moved (y t) : lw (α := no_index (Model.Move.Reply y)) x C G S (moved y) t = fixed (tab C G) (Model.answer x y t) :=
  (PMF.bind_pure _).trans (fixed_text C G _)
variable {S} (h : S.Each Drawless)
include h
theorem lw_wanted {j} (hj : j ∉ W₀.C) (mr t) : lw x C G S (wanted j mr) t =
    .pure (sg (W := marked W₀ lab σ) C G S (t.seed j) mr.1.1.1 mr.1.1.2 mr.1.2, t) := by
  refine (PMF.bind_pure _).trans ?_
  change fixed G ((·, t) <$> if j ∈ W₀.C then pure none else
      text C (.h (.identity (t.seed j))) >>= fun xi => S.sign xi mr.1.1.1 mr.1.1.2 mr.1.2) = _
  rw [if_neg hj, fixed_of_noDraw G (_root_.Rime.Live.noDraw_map _ (_root_.Rime.Live.noDraw_bind (noDraw_text C _) fun _ => noDraw_of (h.2.1 ..))), ev_map, ev_bind]
  rfl
theorem lw_settle {j} (hj : j ∉ W₀.C) (r o t) : lw x C G S (settle C j r o) t = .pure (settled C G S (t.seed j) r o, t) := by
  rcases o with _ | (_ | ⟨_, _⟩ | _ | _ | ⟨_, _, _, _⟩) <;> first
    | rfl
    | exact (lw_map ..).trans (by rw [lw_wanted x C G h hj, PMF.pure_map]; rfl)
omit h
structure Rel (s : State ρ (marked W₀ lab σ) σ) (n : Notes ρ (marked W₀ lab σ) σ) (t : Model.State ρ (marked W₀ lab σ)) : Prop where
  base : s.base = strip t
  vk : n.vk = t.vk
  params : n.params = t.description
  seats : n.runs.map (·.1) = t.runs.map (·.1)
  honest : ∀ y ∈ t.runs, y.1 ∉ W₀.C
  empty : t.description = none → t.runs = []
  runs : ∀ p ∈ t.description, ∀ m j st, n.runs[m]? = some (j, st) → Runs C G p j st (s.live m) (t.runs[m]?.bind (·.2))
def Couples (P : PMF (α × State ρ (marked W₀ lab σ) σ)) (P' : PMF ((α × Notes ρ (marked W₀ lab σ) σ) × Model.State ρ (marked W₀ lab σ))) :
    Prop := ∀ F F' : _ → ℝ≥0∞, (∀ r s n t, Rel C G s n t → F (r, s) ≤ F' ((r, n), t)) → avg P F ≤ avg P' F'
variable {C G}
theorem Couples.pure {r : α} {s n t} (h : Rel C G s n t) : Couples C G (.pure (r, s)) (.pure ((r, n), t)) := fun F F' le => by
  rw [avg_pure, avg_pure]; exact le _ _ _ _ h
theorem Couples.bind {γ : Type} {μ : PMF γ} {f : γ → PMF (α × _)} {f'} (h : ∀ u ∈ μ.support, Couples C G (f u) (f' u)) :
    Couples C G (μ.bind f) (μ.bind f') := fun F F' le => by
  rw [avg_bind, avg_bind]; exact avg_le_avg fun u hu => h u hu F F' le
end Rime.Shake.Mk
