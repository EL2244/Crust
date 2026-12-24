import SeedEngine.Setup.Proof.Goals
import Common.Channels.Proof.Joint
/-! General tools for two levels: joint runs, code that leaves a state as it is, two tables as one, and changed links. -/
noncomputable section
namespace SeedEngine.Setup.Proof.Stored
open Finset Classical Common Common.Hop Setting
open Function hiding eval
open Common.Channels (Joint)
open GyreHelped.Links (eachOf)
open scoped ENNReal

section Tools
variable {Q Q' Z Y σ τ α β ι : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Y → Type}

theorem run_joint {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (step : ∀ x s t, Inv s t → Joint Inv (h x s) (h' x t)) (p : Prog Q R α) (φ : α → ℝ≥0∞) {s : σ} {t : τ} (hs : Inv s t) :
    mean (lawWith h p s) (fun r => φ r.1) = mean (lawWith h' p t) fun r => φ r.1 := by
  induction p generalizing s t with
  | ret a => simp only [lawWith, mean_pure]
  | draw p k ih => simp only [lawWith, mean_bind]; exact mean_congr p fun b _ => ih b hs
  | ask x k ih => simp only [lawWith, mean_bind]; exact step x s t hs _ _ fun a _ _ i => ih a i

/-- The program gives `a` and leaves the state as it is. -/
def Still (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (p : Prog Q R α) (a : α) : Prop := lawWith h p s = .pure (a, s)
variable {h : (x : Q) → σ → PMF (R x × σ)} {s : σ}
theorem Still.pure (a : α) : Still h s (pure a) a := rfl
theorem Still.seq {p : Prog Q R α} {a} (e : Still h s p a) (f : α → Prog Q R β) : lawWith h (p >>= f) s = lawWith h (f a) s := by
  rw [lawWith_seq, e, PMF.pure_bind]
theorem Still.each {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (e : ∀ i, Still h s (f i) (v i)) : Still h s (each n f) v := by
  induction n with
  | zero => exact congrArg (fun x => PMF.pure (x, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    unfold Still
    rw [Common.each, (e 0).seq, (ih fun i => e i.succ).seq]
    exact congrArg (fun x => PMF.pure (x, s)) (Fin.cons_self_tail v)
theorem Still.eachOf [Fintype ι] {f : ι → Prog Q R α} {v : ι → α} (e : ∀ i, Still h s (f i) (v i)) : Still h s (eachOf f) v := by
  unfold Still GyreHelped.Links.eachOf
  rw [lawWith_map, Still.each (v := fun k => v ((Fintype.equivFin ι).symm k)) fun k => e _, PMF.pure_map]
  simp
theorem Still.ask {x : Q} {a : R x} (e : h x s = .pure (a, s)) (f : R x → α) : Still h s (.ask x fun r => .ret (f r)) (f a) := by
  unfold Still; rw [lawWith, e, PMF.pure_bind]; rfl
/-- Code whose calls all leave the state as it is runs on a fixed function. -/
theorem lawWith_via_still {k : (z : Z) → Prog Q R (V z)} {g : (z : Z) → V z} (e : ∀ z, Still h s (k z) (g z)) (p : Prog Z V α) :
    lawWith h (p.via k) s = (fixed g p).map (·, s) := by
  induction p with
  | ret a => simp only [Prog.via, lawWith, fixed, PMF.pure_map]
  | draw l f ih => simp only [Prog.via, lawWith, fixed, PMF.map_bind, ih]
  | ask z f ih => exact ((e z).seq _).trans (ih _)
theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (k : α → Prog Z V β) :
    fixed g (p >>= k) = (fixed g p).bind fun a => fixed g (k a) := by
  show fixed g (p.bind k) = _
  induction p with
  | ret a => simp only [Prog.bind, fixed, PMF.pure_bind]
  | draw μ k ih => simp only [Prog.bind, fixed, ih, PMF.bind_bind]
  | ask c k ih => exact ih _
theorem fixed_map (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_seq g p _
theorem fixed_via (g : (z : Z) → V z) {k : (y : Y) → Prog Z V (V' y)} {g' : (y : Y) → V' y}
    (e : ∀ y, fixed g (k y) = .pure (g' y)) (p : Prog Y V' α) : fixed g (p.via k) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw l f ih => simp only [Prog.via, fixed, ih]
  | ask y f ih => exact (fixed_seq g (k y) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem eval_congr {g g' : (z : Z) → V z} (p : Prog Z V α) (e : ∀ z ∈ asked g p, g z = g' z) : eval g p = eval g' p := by
  induction p with
  | ret a => rfl
  | draw l f ih => exact ih _ e
  | ask z f ih =>
    have := e z (by simp [asked])
    rw [eval_ask, eval_ask, ← this]
    exact ih _ fun y hy => e y (by simp [asked, hy])
theorem via_eachOf [Fintype ι] (k : (x : Q) → Prog Q' R' (R x)) (f : ι → Prog Q R α) :
    (eachOf f).via k = eachOf fun i => (f i).via k := by
  simp only [GyreHelped.Links.eachOf, via_map, via_each]

/-! ## Two tables as one -/
variable (ι : Y → Z) (e : ∀ y, V' y ≃ V (ι y))
/-- The table `u`, with the entries of `w` at the points in the range of `ι`. -/
def join (u : (z : Z) → V z) (w : (y : Y) → V' y) : (z : Z) → V z := fun z =>
  if h : ∃ y, ι y = z then h.choose_spec ▸ e h.choose (w h.choose) else u z
theorem join_off (u : (z : Z) → V z) (w) {z} (h : ¬ ∃ y, ι y = z) : join ι e u w z = u z := dif_neg h
theorem join_on (hι : Injective ι) (u : (z : Z) → V z) (w) (y) : join ι e u w (ι y) = e y (w y) := by
  have h : ∃ x, ι x = ι y := ⟨y, rfl⟩
  have k (x) (hx : ι x = ι y) : (hx ▸ e x (w x) : V (ι y)) = e y (w y) := by obtain rfl := hι hx; rfl
  rw [join, dif_pos h]; exact k _ _
theorem mean_join [Fintype Z] [Fintype Y] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [∀ y, Fintype (V' y)] [∀ y, Nonempty (V' y)]
    (hι : Injective ι) (φ : ((z : Z) → V z) → ℝ≥0∞) : mean (unif ((z : Z) → V z)) φ =
      mean (unif ((y : Y) → V' y)) fun w => mean (unif ((z : Z) → V z)) fun u => φ (join ι e u w) := by
  let f (x : ((y : Y) → V' y) × ((z : Z) → V z)) : ((y : Y) → V' y) × ((z : Z) → V z) :=
    (fun y => (e y).symm (x.2 (ι y)), join ι e x.2 x.1)
  have inv : Involutive f := fun x => Prod.ext (funext fun y => by simp [f, join_on ι e hι]) (funext fun z => by
    by_cases c : ∃ y, ι y = z
    · obtain ⟨y, rfl⟩ := c; simp [f, join_on ι e hι]
    · simp [f, join_off ι e _ _ c])
  have h := mean_unif_equiv inv.toPerm fun x => φ x.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm
end Tools

/-! ## Other links -/
variable {G : Setting} {L L' : Type} (f : L → L')

/-- A run with other links. -/
def liveMap (r : G.Live L) : G.Live L' := ⟨r.party, r.named, fun l => f (r.links l), r.keys⟩
/-- The same for all states of a run. -/
def runMap : G.Run L → G.Run L'
  | .unused => .unused
  | .salted i τ a => .salted i τ a
  | .named i x => .named i x
  | .dealt r => .dealt (liveMap f r)
  | .echoed r => .echoed (liveMap f r)
  | .stored r => .stored (liveMap f r)
  | .failed r => .failed (liveMap f r)
/-- The same for all runs. -/
def stateMap (s : G.State L) : G.State L' := fun m => runMap f (s m)
/-- A call with other links. -/
def callMap : G.Call L → G.Call L'
  | .inl (.start m i τ) => .inl (.start m i τ)
  | .inl (.name m x) => .inl (.name m x)
  | .inl (.deal m x) => .inl (.deal m fun l => f (x l))
  | .inl (.echo m x) => .inl (.echo m x)
  | .inl (.finish m x) => .inl (.finish m x)
  | .inr c => .inr c
/-- The answer, as an answer to the other call. -/
def ansMap : (c : G.Call L) → c.Ans → (callMap f c).Ans
  | .inl (.start ..), a | .inl (.name ..), a | .inl (.deal ..), a | .inl (.echo ..), a | .inl (.finish ..), a | .inr _, a => a

theorem stateMap_update (s : G.State L) (m r) : stateMap f (update s m r) = update (stateMap f s) m (runMap f r) :=
  comp_update (runMap f) s m r

theorem honest_map (c : G.Call L) (s : G.State L) : honest (callMap f c) (stateMap f s) =
    (fun r : c.Ans × G.State L => (ansMap f c r.1, stateMap f r.2)) <$>
      (honest c s).via fun y : L × G.Plain => .ask (f y.1, y.2) .ret := by
  have a (r : G.Live L) (l w) : (r.ask l w).via (fun y : L × G.Plain => (.ask (f y.1, y.2) .ret : G.Code L' y.2.Ans)) = (liveMap f r).ask l w := rfl
  have b (r : G.Live L) (l y) : (r.read l y).via (fun y : L × G.Plain => (.ask (f y.1, y.2) .ret : G.Code L' y.2.Ans)) = (liveMap f r).read l y := rfl
  rcases c with (⟨m, i, τ⟩ | ⟨m, salts⟩ | ⟨m, links⟩ | ⟨m, got⟩ | ⟨m, macs⟩) | (m | ⟨m, l, y⟩) <;> cases e : s m <;>
    simp only [honest, steps, looks, callMap, ansMap, stateMap, e, runMap, via_pure, map_pure, via_bind, via_map, via_eachOf,
      via_ite, via_sample, a, b, apply_ite (Functor.map _), Functor.map_map]
  all_goals first
    | rfl
    | (simp only [stateMap_update]; rfl)
    | (simp only [_root_.map_bind, map_pure, stateMap_update, apply_ite (runMap f)]; rfl)
    | (split_ifs; exacts [by rw [stateMap_update]; rfl, rfl])

end SeedEngine.Setup.Proof.Stored
