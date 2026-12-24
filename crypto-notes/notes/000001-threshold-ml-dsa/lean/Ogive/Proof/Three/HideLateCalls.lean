import Ogive.Proof.Three.HideLateVals
/-! # The late vault on the box: each call of Sec -/
noncomputable section
namespace Ogive.Three.Proof.Hide.Late
open Classical Finset Common Common.Hop Terms Three.Front
open Function hiding eval
variable {Γ : Setting} {α β : Type} {late : Bool} (G : (box Γ).Table) {s : (box Γ).State} {w : Written Γ} (A : Mat)

/-! ## junk is never made -/
variable (late) in
def Clean (p : X Γ α) : Prop := ∀ s : (box Γ).State, Hd.junk ∉ s.made → Hd.junk ∉ (runs late G p s).2.made
variable {G}
theorem Clean.pure (a : α) : Clean late G (pure a) := fun _ => id
theorem Clean.bind {p : X Γ α} {f : α → X Γ β} (h : Clean late G p) (k : ∀ a, Clean late G (f a)) : Clean late G (p >>= f) := fun s m => by
  rw [runs_bind]; exact k _ _ (h s m)
theorem Clean.each {n : ℕ} {f : Fin n → X Γ α} (h : ∀ i, Clean late G (f i)) : Clean late G (each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => .pure _
theorem Clean.ite {c : Prop} [Decidable c] {p q : X Γ α} (h : Clean late G p) (k : Clean late G q) : Clean late G (if c then p else q) := by
  split_ifs; exacts [h, k]
theorem clean_put {x : (box Γ).Call} (h : ¬ x.isNew) : Clean late G (put' x) := fun s m => by
  rw [runs_put]; cases x <;> first | exact m | exact (h rfl).elim
theorem clean_enter {l : List (Hd Γ)} (h : Hd.junk ∉ l) : Clean late G (enter l) := fun _ m k => ((mem_made_enter G l _).1 k).elim h m
theorem clean_opens {l : List (Hd Γ)} (h : Hd.junk ∉ l) : Clean late G (opens l) := fun _ m k => ((mem_made_opens G l _).1 k).elim h m
theorem clean_stop : Clean late G (stop : X Γ Unit) := (clean_put (x := .get .junk) nofun).bind fun _ => .pure _
theorem clean_tr (c : Sec Γ) : Clean late G (tr c) := by
  have g (h : Hd Γ) : Clean late G (fetch h) := clean_put (x := .get h) nofun
  have a (z : Cell Γ) : Clean late G (ask z) := clean_put (x := .ask z) nofun
  cases c with
  | look z =>
    show Clean late G (lookX z)
    unfold lookX; split
    · exact .ite (a _) ((clean_enter (by simp)).bind fun _ => g _)
    · exact .ite (a _) (.pure _)
    · exact (clean_enter (by simp)).bind fun _ => g _
    · exact a _
  | pub z => exact a _
  | toss => exact (clean_enter (by simp [groupKeys])).bind fun _ => (clean_opens (by simp [drawnAt])).bind fun _ => g _
  | cmt => exact (clean_enter (by simp)).bind fun _ => g _
  | gated i P pid a K ct =>
    exact (clean_enter (by simp)).bind fun _ => (clean_put (x := .look _) nofun).bind fun _ =>
      (Clean.each fun l => .ite (.pure _) (g (.gate i (P.S l) ct))).bind fun _ => .pure _
  | reveal => exact (clean_enter (by simp)).bind fun _ => clean_opens (by simp)
  | opening => exact (clean_enter (by simp [groupKeys, Hd.halves])).bind fun _ => clean_opens (by simp)
  | coin => exact (clean_enter (by simp [groupKeys, Hd.halves])).bind fun _ => clean_put (x := .test _) nofun
  | mask => exact (clean_enter (by simp [Hd.keys])).bind fun _ => g _
  | unmask => exact (clean_enter (by simp [Hd.keys])).bind fun _ => (clean_opens (by simp)).bind fun _ => .each fun _ => (g _).bind fun _ => (g _).bind fun _ => .pure _
  | blind => exact (clean_enter (by simp)).bind fun _ => g _
  | guess => exact (clean_enter (by simp [Hd.keys])).bind fun _ => clean_put (x := .test _) nofun
  | note => exact clean_put (x := .note _) nofun
  | cell => exact clean_stop.bind fun _ => a _
  | write => exact clean_stop
theorem stop_stops (m : Hd.junk ∉ s.made) : (runs late G stop s).2.Stop := by
  have : (runs late G stop s).2 = s.next (val late G) (.get .junk) (val late G .junk) := by
    show (runs late G ((fun _ => ()) <$> fetch .junk) s).2 = _
    rw [runs_map, runs_fetch]; rfl
  rw [this]
  by_cases h : s.hit
  · exact .inl (.inl h)
  · exact .inr (by simp [State.next_charge h, State.cost, State.prices, State.fee, m])

/-! ## Written values -/
theorem Shows.congr {s' : (box Γ).State} (W : Shows G w s) (e : s'.written = s.written) : Shows G w s' := fun x =>
  (W x).trans (State.now_congr (by rw [e])).symm
theorem Shows.enter (W : Shows G w s) (l : List (Hd Γ)) : Shows G w (runs true G (enter l) s).2 := W.congr (written_enter G l)
variable (G) in
/-- The entry holds the point and the value of the handle. -/
def Fit (h : Hd Γ) (y : (x : Point .three Γ) × x.Ans) : Prop :=
  (⟨h.point (val true G), Terms.shows (val true G) h⟩ : (z : Cell Γ) × z.Ans) = ⟨atH y.1, y.2⟩
theorem Shows.opens (W : Shows G w s) (c : s.Calm true G) {l : List (Hd Γ)} (n : ¬ (runs true G (opens l) s).2.Stop) {E : Entries Γ}
    (h₁ : ∀ y ∈ E, ∃ h ∈ l, Fit G h y) (h₂ : ∀ h ∈ l, ∃ y ∈ E, Fit G h y) : Shows G (Front.put w E) (runs true G (Hide.opens l) s).2 := fun x => by
  obtain ⟨k₁, k₂⟩ := now_opens c n
  rw [put_spec w E (fun x => (runs true G (Hide.opens l) s).2.now true G (atH x)) fun y m => ?_]
  · split_ifs with m
    · rfl
    · refine (W x).trans (k₂ _ fun h r e => m ?_).symm
      obtain ⟨y, u, f⟩ := h₂ h r
      have := (congrArg Sigma.fst f).symm.trans e
      exact ⟨y, u, by cases this; rfl⟩
  · obtain ⟨h, r, f⟩ := h₁ y m
    have key (z : Cell Γ) (u : z.Ans) (e : (⟨z, u⟩ : (z : Cell Γ) × z.Ans) = ⟨atH y.1, y.2⟩) (k : (runs true G (Hide.opens l) s).2.now true G z = u) :
        y.2 = (runs true G (Hide.opens l) s).2.now true G (atH y.1) := by cases e; exact k.symm
    exact key _ _ f (k₁ h r)
theorem eval_writes (g : Table Γ) (l : L Γ (Entries Γ)) : eval g (writes .late w l) = Front.put w (eval g l) := by
  rw [writes, if_neg nofun, eval_map]
theorem mem_gather (g : Table Γ) {n : ℕ} (l : Fin n → L Γ (Entries Γ)) (y) : y ∈ eval g (gather l) ↔ ∃ i, y ∈ eval g (l i) := by
  simp only [gather, eval_map, eval_each, List.mem_flatten, List.mem_ofFn]
  exact ⟨fun ⟨_, ⟨i, e⟩, m⟩ => ⟨i, e ▸ m⟩, fun ⟨i, m⟩ => ⟨_, ⟨i, rfl⟩, m⟩⟩
theorem eval_cell' (g : Table Γ) (z : Cell Γ) : eval g (Proof.cell z) = g z := rfl
theorem not_stop_of_runs {p : X Γ α} (n : ¬ (runs late G p s).2.Stop) : ¬ s.Stop := fun k => n (stop_runs G p k)
theorem written_gets {n : ℕ} {f : Fin n → X Γ α} {y : Fin n → α} (h : ∀ i (s : (box Γ).State), (runs late G (f i) s).1 = y i ∧ (runs late G (f i) s).2.written = s.written) :
    (runs late G (each n f) s).1 = y ∧ (runs late G (each n f) s).2.written = s.written :=
  runs_each G (Inv := fun t => t.written = s.written) (fun i t k => ⟨(h i t).1, (h i t).2.trans k⟩) rfl
end Ogive.Three.Proof.Hide.Late
