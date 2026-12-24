import Sylvanite.Spec.Lemmas.Math.Final.Basic
import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Proof.Math.Oracle.Split
/-! Calculus for the programs of the final games. -/
open ENNReal
namespace Sylvanite.Final.Model
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {M : Model Q R} {G G' G'' σ σ' τ α β γ : Type}
  {RG : G → Type} {RG' : G' → Type} {RG'' : G'' → Type}

@[simp] theorem hon_bind (c : Comp Q R α) (f : α → Comp Q R β) :
    (hon (c >>= f) : M.Prog β) = hon c >>= fun a => hon (f a) := subst_bind ..
@[simp] theorem hon_map (f : α → β) (c : Comp Q R α) : (hon (f <$> c) : M.Prog β) = f <$> hon c :=
  subst_map ..
theorem hon_ask (q : Q) :
    (hon (ask q) : M.Prog (R q)) = ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inr q) := rfl

@[simp] theorem alone_bind (c : M.Prog α) (f : α → M.Prog β) :
    (alone (c >>= f) : M.Adv G RG β) = alone c >>= fun a => alone (f a) := subst_bind ..
@[simp] theorem alone_map (f : α → β) (c : M.Prog α) :
    (alone (f <$> c) : M.Adv G RG β) = f <$> alone c := subst_map ..
section drive
variable (g : ∀ q, σ → M.Prog (RG q × σ))
@[simp] theorem drive_bind (c : M.Adv G RG α) (f : α → M.Adv G RG β) (s : σ) :
    drive g (c >>= f) s = drive g c s >>= fun o => drive g (f o.1) o.2 := sim_bind ..
@[simp] theorem drive_map (f : α → β) (c : M.Adv G RG α) (s : σ) :
    drive g (f <$> c) s = (fun o => (f o.1, o.2)) <$> drive g c s := sim_map ..
@[simp] theorem drive_call (q : G) (s : σ) : drive g (call q) s = g q s := sim_ask ..
end drive

/-- The handler of `wrap`. -/
def wrapH (k : ∀ q, σ → M.Adv G' RG' (RG q × σ)) :
    ∀ q : (M.E ⊕ Q) ⊕ G, σ → M.Adv G' RG' (SumR (SumR M.RE R) RG q × σ)
  | .inl q, s => (·, s) <$> alone (ask q)
  | .inr q, s => k q s

section wrap
variable (k : ∀ q, σ → M.Adv G' RG' (RG q × σ))
theorem wrap_eq (A : M.Adv G RG α) (s : σ) : wrap k A s = A.sim (wrapH k) s := by
  unfold wrap; congr 1
@[simp] theorem wrap_bind (c : M.Adv G RG α) (f : α → M.Adv G RG β) (s : σ) :
    wrap k (c >>= f) s = wrap k c s >>= fun o => wrap k (f o.1) o.2 := sim_bind ..
@[simp] theorem wrap_map (f : α → β) (c : M.Adv G RG α) (s : σ) :
    wrap k (f <$> c) s = (fun o => (f o.1, o.2)) <$> wrap k c s := sim_map ..
@[simp] theorem wrap_call (q : G) (s : σ) : wrap k (call q) s = k q s := sim_ask ..
@[simp] theorem wrap_alone (c : M.Prog α) (s : σ) : wrap k (alone c) s = (·, s) <$> alone c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    exact congrArg (Comp.query (R := SumR (SumR M.RE R) RG') (.inl q)) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

/-- The oracles of the outer game, as answered by `k` over `g`. -/
def through (g : ∀ q, σ' → M.Prog (RG' q × σ')) (q : G) (s : σ × σ') : M.Prog (RG q × σ × σ') :=
  (fun o => (o.1.1, o.1.2, o.2)) <$> drive g (k q s.1) s.2

theorem drive_wrap (g : ∀ q, σ' → M.Prog (RG' q × σ')) (A : M.Adv G RG α) (s : σ) (s' : σ') :
    drive g (wrap k A s) s' = (fun o => ((o.1, o.2.1), o.2.2)) <$> drive (through k g) A (s, s') := by
  rw [wrap_eq, drive, sim_sim, drive]; congr 2; funext q s; cases q <;> rfl

theorem serve_wrap (h : ∀ q, σ' → Comp Q R (RG' q × σ')) (A : M.Adv G RG α) (s : σ) (s' : σ') :
    serve h (wrap k A s) s' = (fun o => ((o.1, o.2.1), o.2.2)) <$>
      drive (through k fun q s => hon (h q s)) A (s, s') := by
  rw [serve_eq_drive, drive_wrap]

theorem through_serve (h : ∀ q, σ' → Comp Q R (RG' q × σ')) (q : G) (s : σ × σ') :
    through k (fun q s => hon (h q s)) q s =
      (fun o => (o.1.1, o.1.2, o.2)) <$> serve h (k q s.1) s.2 := by
  rw [serve_eq_drive]; rfl

/-- When each call of `k` over `h` is the honest program `h'`. -/
theorem serve_wrap_of (h : ∀ q, σ' → Comp Q R (RG' q × σ'))
    (h' : ∀ q, σ × σ' → Comp Q R (RG q × σ × σ'))
    (e : ∀ q s, (fun o => (o.1.1, o.1.2, o.2)) <$> serve h (k q s.1) s.2 = hon (h' q s))
    (A : M.Adv G RG α) (s : σ) (s' : σ') :
    serve h (wrap k A s) s' = (fun o => ((o.1, o.2.1), o.2.2)) <$> serve h' A (s, s') := by
  rw [serve_wrap, serve_eq_drive]; congr 2; funext q s; rw [through_serve, e]

theorem wrap_wrap (k' : ∀ q, σ' → M.Adv G'' RG'' (RG' q × σ')) (A : M.Adv G RG α) (s : σ) (s' : σ') :
    wrap k' (wrap k A s) s' = (fun o => ((o.1, o.2.1), o.2.2)) <$> wrap
      (fun q (s : σ × σ') => (fun o => (o.1.1, o.1.2, o.2)) <$> wrap k' (k q s.1) s.2) A (s, s') := by
  rw [wrap_eq k, wrap_eq k', sim_sim, wrap_eq]; congr 2; funext q s
  cases q with
  | inl q => rfl
  | inr q => simp only [wrapH, wrap_eq]
end wrap

@[simp] theorem run_pure' (a : α) : M.run (.pure a) = PMF.pure a := by
  simp [run_def, PMF.pure_map]
theorem run_coin_bind (p : PMF α) (f : α → M.Prog β) :
    M.run (coin p >>= f) = p.bind fun a => M.run (f a) := by
  simp only [run_def, coin_bind, run_sample, PMF.map_bind]; exact PMF.bind_comm ..

theorem run_hon (c : Comp Q R α) (t : M.σ) :
    (hon c : M.Prog α).run M.step t = c.run (fun q => M.step (.inr q)) t :=
  run_subst_ask (R := SumR M.RE R) Sum.inr _ c _

/-- The oracle that an adversary faces: the model, and `g` run in it. -/
noncomputable def exec (g : ∀ q, σ → M.Prog (RG q × σ)) :
    ∀ q : (M.E ⊕ Q) ⊕ G, σ × M.σ → PMF (SumR (SumR M.RE R) RG q × σ × M.σ)
  | .inl q, s => (M.step q s.2).map fun o => (o.1, s.1, o.2)
  | .inr q, s => ((g q s.1).run M.step s.2).map fun o => (o.1.1, o.1.2, o.2)

theorem run_drive (g : ∀ q, σ → M.Prog (RG q × σ)) (A : M.Adv G RG α) (s : σ) (t : M.σ) :
    (drive g A s).run M.step t =
      (A.run (exec g) (s, t)).map fun o => ((o.1, o.2.1), o.2.2) := by
  rw [drive, run_sim]; congr 2; funext q s
  cases q with
  | inl q => simp [compose, driveH, exec, PMF.map_comp, Function.comp_def]
  | inr q => rfl

/-- Related handlers give related runs, in any model. -/
theorem drive_until_bad {g : ∀ q, σ → M.Prog (RG q × σ)} {g' : ∀ q, σ' → M.Prog (RG q × σ')}
    (Φ : σ → σ' → Prop) (bad : σ → Prop) (bad' : σ' → Prop)
    (hb : ∀ q s t, bad s → ∀ o ∈ ((g q s).run M.step t).support, bad o.1.2)
    (hb' : ∀ q s t, bad' s → ∀ o ∈ ((g' q s).run M.step t).support, bad' o.1.2)
    (step : ∀ q s s' t, Φ s s' → ¬ bad s → ¬ bad' s' → Lift
      (fun o o' => bad o.1.2 ∨ bad' o'.1.2 ∨ (o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2)) 0
      ((g q s).run M.step t) ((g' q s').run M.step t))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') (t : M.σ) :
    Lift (fun o o' => bad o.1.2 ∨ bad' o'.1.2 ∨ (o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2)) 0
      ((drive g A s).run M.step t) ((drive g' A s').run M.step t) := by
  rw [run_drive, run_drive]
  refine Lift.map_iff <| run_until_bad (h := exec g) (h' := exec g') (fun x y => Φ x.1 y.1 ∧ x.2 = y.2)
    (fun x => bad x.1) (fun x => bad' x.1) ?_ ?_ ?_ A ⟨hs, rfl⟩
  · rintro (q | q) s h o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exacts [h, hb _ _ _ h o ho']
  · rintro (q | q) s h o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exacts [h, hb' _ _ _ h o ho']
  · rintro (q | q) ⟨s, t⟩ ⟨s', _⟩ ⟨h, rfl⟩ h1 h2
    · exact Lift.of_map _ _ _ fun c _ => .inr (.inr ⟨rfl, h, rfl⟩)
    · exact Lift.map_iff (step q s s' t h h1 h2)

theorem drive_lift {g : ∀ q, σ → M.Prog (RG q × σ)} {g' : ∀ q, σ' → M.Prog (RG q × σ')}
    (Φ : σ → σ' → Prop)
    (step : ∀ q s s' t, Φ s s' → Lift (fun o o' => o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((g q s).run M.step t) ((g' q s').run M.step t))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') (t : M.σ) :
    Lift (fun o o' => o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2) 0
      ((drive g A s).run M.step t) ((drive g' A s').run M.step t) := by
  simpa using drive_until_bad Φ (fun _ => False) (fun _ => False) (by simp) (by simp)
    (fun q s s' t h _ _ => by simpa using step q s s' t h) A hs t

/-- From runs at each state of the model to `M.run`. -/
theorem run_lift_of {Ψ : α → β → Prop} {ε} {c : M.Prog α} {c' : M.Prog β}
    (h : ∀ t, Lift (fun o o' => Ψ o.1 o'.1) ε (c.run M.step t) (c'.run M.step t)) :
    Lift Ψ ε (M.run c) (M.run c') :=
  Lift.bind_same _ fun t _ => Lift.map_iff (h t)

/-- An invariant of the game's state. -/
theorem drive_inv {g : ∀ q, σ → M.Prog (RG q × σ)} (I : σ → Prop)
    (hI : ∀ q s t, I s → ∀ o ∈ ((g q s).run M.step t).support, I o.1.2) (A : M.Adv G RG α) {s}
    (hs : I s) (t : M.σ) : ∀ o ∈ ((drive g A s).run M.step t).support, I o.1.2 := by
  rw [run_drive]
  intro o ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  refine run_inv (exec g) (fun x => I x.1) ?_ A (s, t) hs o ho'
  rintro (q | q) s h o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exacts [h, hI _ _ _ h o ho']

/-! ### Under a fixed function -/
section fixed
variable (H : ∀ q, R q) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t₀ : τ)

theorem at_run (c : M.Prog α) :
    (M.at H e t₀).run c = (c.run (M.at H e t₀).step t₀).map Prod.fst := PMF.pure_bind ..

/-- An honest program leaves the adversary's state alone. -/
theorem at_hon (c : Comp Q R α) (t : τ) :
    (hon c : M.Prog α).run (M.at H e t₀).step t = (c.eval H).map (·, t) :=
  (run_hon (M := M.at H e t₀) c t).trans (eval_eq_run H c t)

theorem at_hon' (c : Comp Q R α) (t : τ) :
    (hon (M := M.at H e t₀) c).run (M.at H e t₀).step t = (c.eval H).map (·, t) := at_hon H e t₀ c t

theorem at_run_hon (c : Comp Q R α) : (M.at H e t₀).run (hon c : M.Prog α) = c.eval H := by
  rw [at_run, at_hon, PMF.map_comp]; exact PMF.map_id _

/-- A game followed by an honest judge. -/
theorem at_run_bind_hon (c : M.Prog α) (f : α → Comp Q R β) :
    (M.at H e t₀).run (c >>= fun a => (hon (f a) : M.Prog β)) =
      ((M.at H e t₀).run c).bind fun a => (f a).eval H := by
  rw [at_run, at_run]
  refine (congrArg _ (run_bind (M.at H e t₀).step c _ t₀)).trans ?_
  rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext o
  exact (congrArg _ (at_hon H e t₀ _ _)).trans ((PMF.map_comp ..).trans (PMF.map_id _))

/-- An honest program that runs first is evaluated under `H`, before the rest of the game. -/
theorem at_run_hon_bind (c : Comp Q R α) (f : α → M.Prog β) :
    (M.at H e t₀).run ((hon c : M.Prog α) >>= f) = (c.eval H).bind fun a => (M.at H e t₀).run (f a) := by
  simp only [at_run]
  refine (congrArg _ (run_bind (M.at H e t₀).step (hon c : M.Prog α) f t₀)).trans ?_
  rw [at_hon, PMF.bind_map, PMF.map_bind]; rfl

variable {H} {h : ∀ q, σ → Comp Q R (RG q × σ)} {h' : ∀ q, σ' → Comp Q R (RG q × σ')}

/-- Honest parties that are related until bad under `H`. -/
theorem serve_until_bad (Φ : σ → σ' → Prop) (bad : σ → Prop) (bad' : σ' → Prop)
    (hb : ∀ q s, bad s → ∀ o ∈ ((h q s).eval H).support, bad o.2)
    (hb' : ∀ q s, bad' s → ∀ o ∈ ((h' q s).eval H).support, bad' o.2)
    (step : ∀ q s s', Φ s s' → ¬ bad s → ¬ bad' s' → Lift
      (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0
      ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') :
    Lift (fun o o' => bad o.2 ∨ bad' o'.2 ∨ (o.1 = o'.1 ∧ Φ o.2 o'.2)) 0
      ((M.at H e t₀).run (serve h A s)) ((M.at H e t₀).run (serve h' A s')) := by
  rw [serve_eq_drive, serve_eq_drive]
  refine run_lift_of (M := M.at H e t₀) fun t => (drive_until_bad (M := M.at H e t₀) Φ bad bad'
    ?_ ?_ ?_ A hs t).mono (fun _ _ x => x.imp_right (·.imp_right fun y => ⟨y.1, y.2.1⟩)) le_rfl
  · intro q s t b o ho
    rw [at_hon'] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact hb _ _ b o ho'
  · intro q s t b o ho
    rw [at_hon'] at ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
    exact hb' _ _ b o ho'
  · intro q s s' t a b c
    have := Lift.map_iff (u := (·, t)) (v := (·, t)) (Φ := fun (o : (RG q × σ) × τ)
      (o' : (RG q × σ') × τ) => bad o.1.2 ∨ bad' o'.1.2 ∨
        (o.1.1 = o'.1.1 ∧ Φ o.1.2 o'.1.2 ∧ o.2 = o'.2)) ((step q s s' a b c).mono
      (fun _ _ x => x.imp_right (·.imp_right fun y => ⟨y.1, y.2, rfl⟩)) le_rfl)
    rwa [← at_hon H e t₀, ← at_hon H e t₀] at this

theorem serve_lift (Φ : σ → σ' → Prop)
    (step : ∀ q s s', Φ s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') :
    Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0
      ((M.at H e t₀).run (serve h A s)) ((M.at H e t₀).run (serve h' A s')) := by
  simpa using serve_until_bad e t₀ Φ (fun _ => False) (fun _ => False) (by simp) (by simp)
    (fun q s s' h _ _ => by simpa using step q s s' h) A hs

theorem serve_fst_eq (Φ : σ → σ' → Prop)
    (step : ∀ q s s', Φ s s' →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 ((h q s).eval H) ((h' q s').eval H))
    (A : M.Adv G RG α) {s s'} (hs : Φ s s') :
    (M.at H e t₀).run (Prod.fst <$> serve h A s) = (M.at H e t₀).run (Prod.fst <$> serve h' A s') :=
  (run_map' (M := M.at H e t₀) ..).trans <| (close_zero
    ((serve_lift e t₀ Φ step A hs).close fun _ _ x => x.1)).trans (run_map' (M := M.at H e t₀) ..).symm

theorem serve_inv (I : σ → Prop) (hI : ∀ q s, I s → ∀ o ∈ ((h q s).eval H).support, I o.2)
    (A : M.Adv G RG α) {s} (hs : I s) :
    ∀ o ∈ ((M.at H e t₀).run (serve h A s)).support, I o.2 := by
  intro o ho
  rw [serve_eq_drive, at_run] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  refine drive_inv (M := M.at H e t₀) I (fun q s t b o ho => ?_) A hs t₀ o ho'
  rw [at_hon'] at ho
  obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  exact hI _ _ b o ho'
end fixed

/-! ### Costs -/

/-- The weight of `Hashes`. -/
abbrev wHash (M : Model Q R) (G : Type) : (M.E ⊕ Q) ⊕ G → ℕ :=
  Sum.elim (Sum.elim M.cost fun _ => 1) fun _ => 0
section cost
variable {A : M.Adv G RG α} {n m : ℕ} {w v : G → ℕ}

theorem Hashes.mono (h : Hashes A n) (hn : n ≤ m) : Hashes A m := Cost.mono h hn
theorem Calls.mono (h : Calls A w n) (hn : n ≤ m) : Calls A w m := Cost.mono h hn
theorem Calls.mono_weight (h : Calls A w n) (hv : ∀ q, v q ≤ w q) : Calls A v n :=
  Cost.mono_weight (by rintro (q | q); exacts [le_rfl, hv q]) h
theorem Calls.add (h : Calls A w n) (h' : Calls A v m) : Calls A (fun q => w q + v q) (n + m) :=
  (Cost.add h h').mono_weight (by rintro (q | q) <;> simp)
theorem Calls.smul (a : ℕ) (h : Calls A w n) : Calls A (fun q => a * w q) (a * n) :=
  (Cost.smul a h).mono_weight (by rintro (q | q) <;> simp)
theorem Calls.zero (A : M.Adv G RG α) : Calls A (fun _ => 0) 0 :=
  (Cost.zero A).mono_weight (by rintro (q | q) <;> simp)

theorem Hashes.pure (a : α) (n) : Hashes (.pure a : M.Adv G RG α) n := Cost.pure ..
theorem Calls.pure (a : α) (w n) : Calls (.pure a : M.Adv G RG α) w n := Cost.pure ..
theorem Hashes.coin (p : PMF α) (n) : Hashes (coin p : M.Adv G RG α) n := Cost.coin ..
theorem Calls.coin (p : PMF α) (w n) : Calls (coin p : M.Adv G RG α) w n := Cost.coin ..
theorem Hashes.bind {f : α → M.Adv G RG β} (h : Hashes A n) (hf : ∀ a, Hashes (f a) m) :
    Hashes (A >>= f) (n + m) := Cost.bind h hf
theorem Calls.bind {f : α → M.Adv G RG β} (h : Calls A w n) (hf : ∀ a, Calls (f a) w m) :
    Calls (A >>= f) w (n + m) := Cost.bind h hf
theorem cost_hon {c : Comp Q R α} (h : c.QBound n) :
    (Model.hon c : M.Prog α).Cost (Sum.elim M.cost fun _ => 1) n := Cost.subst (fun _ => Cost.ask ..) h
theorem Hashes.hon {c : Comp Q R α} (h : c.QBound n) :
    Hashes (Model.alone (hon c) : M.Adv G RG α) n := .alone (cost_hon h)

/-- Hash queries of a wrapped adversary: its own, and `w q` for each call `q`. -/
theorem Hashes.wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} (hk : ∀ q s, Hashes (k q s) (w q))
    (h : Hashes A n) (h' : Calls A w m) (s : σ) : Hashes (wrap k A s) (n + m) := by
  rw [wrap_eq]
  refine Cost.sim ?_ (Cost.add h h') s
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact Cost.mono (hk q s) (by simp)

theorem Calls.wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} {w' : G' → ℕ}
    (hk : ∀ q s, Calls (k q s) w' (w q)) (h : Calls A w n) (s : σ) : Calls (wrap k A s) w' n := by
  rw [wrap_eq]
  refine Cost.sim ?_ h s
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · exact hk q s

/-- Hash queries of a whole game. -/
theorem cost_serve {h : ∀ q, σ → Comp Q R (RG q × σ)} (hk : ∀ q s, (h q s).QBound (w q))
    (h₁ : Hashes A n) (h₂ : Calls A w m) (s : σ) :
    (serve h A s).Cost (Sum.elim M.cost fun _ => 1) (n + m) := by
  refine Cost.sim ?_ (Cost.add h₁ h₂) s
  rintro (q | q) s
  · exact Cost.map (Cost.ask ..) _
  · simpa using cost_hon (hk q s)
end cost

end Sylvanite.Final.Model

namespace Sylvanite.Final
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type}

theorem every_cons (c : Comp Q R Bool) (cs) :
    every (c :: cs) = c >>= fun b => every cs >>= fun r => .pure (b && r) := rfl

theorem every_subst (g : ∀ q, Comp Q' R' (R q)) (l : List (Comp Q R Bool)) :
    (every l).subst g = every (l.map (·.subst g)) := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp [every_cons, ih]

theorem cost_every {w : Q → ℕ} {n : ℕ} {l : List (Comp Q R Bool)} (h : ∀ c ∈ l, c.Cost w n) :
    (every l).Cost w (l.length * n) := by
  induction l with
  | nil => exact .pure ..
  | cons c cs ih =>
    exact (h c (by simp)).bind' (fun _ => (ih fun c hc => h c (by simp [hc])).bind (m := 0)
      fun _ => .pure ..) (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- On programs with known results, `every` gives their conjunction. -/
theorem eval_every {ι : Type} {H : ∀ q, R q} {l : List ι} {c : ι → Comp Q R Bool} {v : ι → Bool}
    (h : ∀ i ∈ l, Gives H (c i) (v i)) : Gives H (every (l.map c)) (l.all v) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : (c a).eval H = _ := h a (by simp)
    have h2 : (every (l.map c)).eval H = _ := ih fun i hi => h i (by simp [hi])
    simp [Gives, every_cons, h1, h2]

theorem eval_every_congr {ι : Type} {H : ∀ q, R q} {H' : ∀ q, R' q} {l : List ι}
    {c : ι → Comp Q R Bool} {c' : ι → Comp Q' R' Bool} (h : ∀ i ∈ l, (c i).eval H = (c' i).eval H') :
    (every (l.map c)).eval H = (every (l.map c')).eval H' := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [every_cons, h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem Coupled.lift {α β : Type} {r : α → β → Prop} {p p'} (h : Coupled r p p') : Lift r 0 p p' := by
  obtain ⟨c, rfl, rfl, hc⟩ := h
  exact Lift.of_map c _ _ hc

end Sylvanite.Final
