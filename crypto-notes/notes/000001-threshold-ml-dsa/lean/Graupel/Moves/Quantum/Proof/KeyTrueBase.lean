import Common.Hops.Proof.Table
import Graupel.Moves.Proof.RareKeyLow
import Graupel.Moves.Quantum.Proof.KeyTwin
/-! # World true of a host: names that are drawn at the start, and runs on fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Named
open Classical Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {α β Z Z' H K : Type} {V : Z → Type} {V' : Z' → Type}

/-- Passes on the calls of the first family, and answers those of the second from f. -/
def filled (f : H → K) : (z : Z ⊕ H) → Prog Z V (Two V (fun _ => K) z) | .inl z => call z | .inr η => pure (f η)
/-- A finite table of uniform values may be drawn at the start. -/
theorem mean_filled [Fintype H] [Fintype K] [Nonempty K] (ν : (z : Z) → PMF (V z)) (p : Prog (Z ⊕ H) (Two V fun _ => K) β) (φ : β → ℝ≥0∞)
    (T : Tab (Two V fun _ : H => K)) : mean (lazy (laws ν fun _ => unif K) p T) φ = mean (unif (H → K)) fun f =>
      mean (lazy ν (p.via (filled fun η => (T (.inr η)).getD (f η))) fun z => T (.inl z)) φ := by
  induction p generalizing T with
  | ret a => exact (mean_const ..).symm
  | draw q k ih =>
    refine (mean_bind ..).trans ((congrArg _ (funext fun b => ih b T)).trans ((mean_comm ..).trans (congrArg _ (funext fun f => (mean_bind ..).symm))))
  | ask z k ih =>
    rcases z with z | η
    · have e (f : H → K) : (Prog.ask (.inl z) k).via (filled f) = .ask z fun y => (k y).via (filled f) := rfl
      simp only [e]
      cases h : T (.inl z) with
      | some y => rw [lazy_ask_some _ h, ih]; exact congrArg _ (funext fun f => by rw [lazy_ask_some (T := fun z => T (.inl z)) _ h])
      | none =>
        rw [lazy_ask_none _ h, mean_bind]
        simp only [ih, lazy_ask_none (T := fun z => T (.inl z)) _ h, mean_bind]
        refine (mean_comm ..).trans (congrArg _ (funext fun f => congrArg _ (funext fun y => ?_)))
        congr 2
        · congr 2; funext η; rw [Moment.upd_ne (by simp)]
        · funext z'
          by_cases c : z' = z
          · subst c; rw [Moment.upd_self, Moment.upd_self]
          · rw [Moment.upd_ne c, Moment.upd_ne (by simpa using c)]
    · have e (f : H → K) : (Prog.ask (.inr η) k).via (filled (V := V) f) = (k (f η)).via (filled f) := rfl
      simp only [e]
      cases h : T (.inr η) with
      | some y => rw [lazy_ask_some _ h, ih]; rfl
      | none =>
        rw [lazy_ask_none _ h, mean_bind, mean_redraw η, mean_comm]
        refine congrArg _ (funext fun y => (ih _ _).trans (congrArg _ (funext fun f => ?_)))
        simp only [Option.getD_none, update_self]
        congr 2
        · congr 2; funext η'
          by_cases c : η' = η
          · subst c; rw [Moment.upd_self, Moment.upd_self, h]; rfl
          · rw [Moment.upd_ne c, Moment.upd_ne (by simpa using c)]
        · funext z; rw [Moment.upd_ne (by simp)]
theorem mem_asked_via {g : (z : Z') → V' z} {r : (z : Z) → Prog Z' V' (V z)} {p : Prog Z V α} {c} (m : c ∈ asked g (p.via r)) :
    ∃ z ∈ asked (fun z => eval g (r z)) p, c ∈ asked g (r z) := by
  induction p with
  | ret a => cases m
  | draw q k ih => exact ih _ m
  | ask z k ih =>
    rcases List.mem_append.1 ((asked_bind g (r z) _).subst (motive := (c ∈ ·)) m) with m | m
    · obtain ⟨z', i, j⟩ := ih _ m; exact ⟨z', List.mem_append_left _ i, j⟩
    · exact ⟨z, List.mem_append_right _ List.mem_cons_self, m⟩

variable (F : Prims E L kem.CT) (i w : ℕ) {N : Naming L kem}
/-- A world in which rd answers all reads, and the same as a function of their values. -/
def plainly (rd : State N → (c : Sight N) → Prog Z V c.Ans) : (c : Visit L kem) → State N → Prog Z V (c.Ans × State N)
  | .send (.inl _), s => pure (s.v.keys, s)
  | .send (.inr x), s => (code F i x s).via (rd s)
  | .ask p, s | .look p, s => (·, s) <$> rd s (s.γ, s.v.shown p.1 p.2, p)
def goes (G : State N → (c : Sight N) → c.Ans) : (c : Visit L kem) → State N → c.Ans × State N
  | .send (.inl _), s => (s.v.keys, s)
  | .send (.inr x), s => pass F i (G s) x s
  | .ask p, s | .look p, s => (G s (s.γ, s.v.shown p.1 p.2, p), s)
theorem ev_plainly (g : (z : Z) → V z) (rd : State N → (c : Sight N) → Prog Z V c.Ans) :
    ev g (plainly F i rd) = goes F i fun s c => eval g (rd s c) := by
  funext c s
  rcases c with (_ | x) | p | p
  exacts [rfl, (eval_via ..).trans (eval_code ..), eval_map .., eval_map ..]
theorem noDraw_plainly {rd : State N → (c : Sight N) → Prog Z V c.Ans} (n : ∀ s c, NoDraw (rd s c)) (c s) : NoDraw (plainly F i rd c s) := by
  rcases c with (_ | x) | p | p
  exacts [trivial, noDraw_via (noDraw_code ..) (n s), noDraw_map _ (n ..), noDraw_map _ (n ..)]
theorem plainly_via (rd : State N → (c : Sight N) → Prog Z V c.Ans) (r : (z : Z) → Prog Z' V' (V z)) :
    (fun c s => (plainly F i rd c s).via r) = plainly F i fun s c => (rd s c).via r := by
  funext c s
  rcases c with (_ | x) | p | p
  exacts [rfl, via_via .., Common.via_map .., Common.via_map ..]
theorem hosted_true : hosted (N := N) F i w true = plainly F i (reader i (point w open')) := by
  have : looked (N := N) i w true = point w open' := by funext s ρ; simp [looked]
  funext c s
  rcases c with (_ | x) | p | p <;> simp only [hosted, world, plainly, this]
/-- Two runs whose reads give the same values end with the same ledger. -/
theorem goes_le {G G' : State N → (c : Sight N) → c.Ans} (P : Ghost L kem N.H → Prop) (f f' : N.H → Key)
    (keep : ∀ x v γ c, P γ → P (N.plant x v γ c)) (same : ∀ s s' γ ρ, s.v = s'.v → s.f = f → s'.f = f' → P γ → G s (γ, ρ) = G' s' (γ, ρ))
    (φ : α → List (Mark L kem.CT) → ℝ≥0∞) (p : Guest L kem α) {s s' : State N} (r : s.v = s'.v ∧ s.l = s'.l ∧ s.γ = s'.γ ∧ s.f = f ∧ s'.f = f' ∧ P s.γ) :
    walks (goes F i G) (fun a s => φ a s.l) p s ≤ walks (goes F i G') (fun a s => φ a s.l) p s' := by
  refine walks_sim (fun s s' => s.v = s'.v ∧ s.l = s'.l ∧ s.γ = s'.γ ∧ s.f = f ∧ s'.f = f' ∧ P s.γ) (fun a s s' r => by rw [r.2.1]) ?_ p r
  rintro c s s' ⟨a, b, d, e, e', o⟩
  have look (ρ) : G s (s.γ, ρ) = G' s' (s'.γ, ρ) := d ▸ same s s' _ ρ a e e' o
  refine .inl ?_
  rcases c with (_ | x) | p | p
  · exact ⟨by simp only [goes, a], a, b, d, e, e', o⟩
  · have u : planted (G s) x s = planted (G' s') x s' := by simp only [planted, look, a, d]
    have o' : P (planted (G s) x s) := keep _ _ _ _ o
    have y : (fun ρ => G s (planted (G s) x s, ρ)) = fun ρ => G' s' (planted (G' s') x s', ρ) := funext fun ρ => u ▸ same s s' _ ρ a e e' o'
    simp only [goes, pass, State.after, y, a, b]
    exact ⟨trivial, trivial, trivial, u, e, e', o'⟩
  all_goals exact ⟨(look _).trans (by simp only [goes]; rw [a]), a, b, d, e, e', o⟩

/-! ## The levels -/
/-- The point of a read at level w. -/
def site (v : Vault L kem) (ρ : Raw L kem) : At L ρ.2.2 := spot v.Inner ρ.2.1 ρ.2.2 (within w ρ.1)
/-- The host of level w. -/
def storey (x : Steady.Hatch L kem) (s : St L kem) : Prog (Spot L kem.CT) Spot.Ans (x.Reply × St L kem) := match x with
  | .inl x => (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> stores F (Steady.upTo (Steady.Shut w) call) x s.1
  | .inr z => (·, s) <$> s.1.peek (Steady.upTo (Steady.Shut w) call) z.1 z.2
theorem secret_site (v v' : Vault L kem) (e : v'.inner = v.inner) (h k x) :
    (Steady.upTo (Steady.Shut w) call).secret v' h k x = (site w v (some h, k, x)).read := by
  have : v'.Inner = v.Inner := by funext o; simp only [Vault.Inner, e]
  by_cases o : Steady.Shut w h
  · simp only [Steady.upTo, o, if_true, secret_eq, this, site, within, Option.filter, decide_true]; rfl
  · simp only [Steady.upTo, o, if_false, site, within, Option.filter, decide_false]; rfl
theorem storey_eq (x s) : storey F w x s = match x with
    | .inl x => (fun r => (r.1, r.2, ledger F s.2 s.1 r.2 x r.1)) <$> (stores F raw x s.1).via fun ρ => (site w s.1 ρ).read
    | .inr z => (·, s) <$> (site w s.1 (s.1.shown z.1 z.2, z)).read := by
  rcases x with x | z
  · simp only [storey]
    rw [stores_via F s.1 (fun ρ => (site w s.1 ρ).read) x _ ⟨rfl, rfl, fun _ _ => rfl, fun v' h k x e => secret_site w _ _ e h k x⟩]
  · refine congrArg ((·, s) <$> ·) ?_
    unfold Vault.peek; cases s.1.shown z.1 z.2; exacts [rfl, secret_site w _ _ rfl ..]
theorem noDraw_storey (x s) : NoDraw (storey F w x s) := by
  rw [storey_eq]
  rcases x with x | z
  exacts [noDraw_map _ (noDraw_via (noDraw_stores ..) fun _ => noDraw_map _ (noDraw_call _)), noDraw_map _ (noDraw_map _ (noDraw_call _))]
theorem level_eq (fin) (B : Steady.Opener' L kem) : ENNReal.ofReal ((Steady.level F w fin).chance B) =
    mean (pairsLaw L kem) fun κ => mean (unif (Early L → Key)) fun e =>
      runs Spot.law (storey F w) (B (publics κ)) (start κ e, []) fun b s => ind (fin b s.2) := by
  rw [Steady.level, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← avg_true, play, bind_map_left, Hop.avg_eq_mean, mean_rings]
  refine congrArg _ (funext fun κ => congrArg _ (funext fun f => ?_))
  rw [bind_pure_comp, lazy_map, mean_map]
  exact congrArg _ (funext fun r => by simp [indB, ind])
theorem walks_storey (g : Rare.Table L kem) (φ : α → List (Mark L kem.CT) → ℝ≥0∞) (p : Prog (Steady.Hatch L kem) Steady.Hatch.Reply α) (s : State N) :
    walks (ev g (storey F w)) (fun a s => φ a s.2) p (s.v, s.l) =
      walks (goes F i fun s c => eval g (site w s.v c.2).read) (fun a s => φ a s.l) (p.via visit) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with x | z
    · refine Eq.trans ?_ (ih _ (pass F i (fun c => eval g (site w s.v c.2).read) x s).2)
      simp only [walks, ev, storey_eq, eval_map, eval_via, eval_stores]; rfl
    · refine Eq.trans ?_ (ih _ s)
      simp only [walks, ev, storey_eq, eval_map]; rfl
/-- A level with a ghost beside it. -/
theorem runs_storey (φ : Bool → List (Mark L kem.CT) → ℝ≥0∞) (B : Steady.Opener' L kem) (s : State N) :
    runs Spot.law (storey F w) (B s.v.keys) (s.v, s.l) (fun a s => φ a s.2) =
      runs Spot.law (plainly F i fun s c => (site w s.v c.2).read) (guest B) s fun a s => φ a s.l := by
  have n := noDraw_plainly F i (N := N) (rd := fun s c => (site w s.v c.2).read) fun _ _ => noDraw_map _ (noDraw_call _)
  exact le_antisymm (runs_le (noDraw_storey F w) n fun g => by rw [ev_plainly, walks_storey F i]; rfl)
    (runs_le n (noDraw_storey F w) fun g => by rw [ev_plainly, walks_storey F i]; rfl)
end Graupel.Reshare.Moves.Named
