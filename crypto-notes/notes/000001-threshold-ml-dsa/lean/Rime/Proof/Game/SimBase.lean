import Common.Hops.Proof.LawVal
import Rime.Proof.Claims
import Rime.Proof.Core.Sim.Wp
open Common.Hop Shared.Games.Roster.Core.Sim
noncomputable section
namespace Rime.Model.Sim
open Classical Function Shared.Games Shared.GamesRime Common
open Common.Hop (fixed_bind fixed_map fixed_pure avg_map avg_le_avg val_ret val_draw val_ask)
open Shared.Games.Roster.Core.Sim (avg_bind' avg_mono avg_zero lawWith_bind lawWith_map lawWith_call live)
open scoped ENNReal
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

theorem fixed_via {a : (x : Q') → Prog Q R (R' x)} {g : (x : Q) → R x} {g' : (x : Q') → R' x}
    (e : ∀ x, fixed g (a x) = .pure (g' x)) (p : Prog Q' R' α) : fixed g (p.via a) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (a x) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem Drawless.pure (g : (x : Q) → R x) {p : Prog Q R α} (h : Drawless p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem lazy_mono [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) {p p' : Prog Q R Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true :=
  (lazy_le ν p p' (.ret false) 1 0 fun g => by rw [one_mul, add_zero]; exact le_add_right (h g)).trans_eq (by simp [lazy])

variable (h : (x : Q) → τ → PMF (R x × τ))
def bare : (x : Q ⊕ _root_.Empty) → τ → PMF (Two R Nothing x × τ)
  | .inl x, t => h x t
  | .inr e, _ => e.elim
theorem lawWith_keeps (ν : (e : _root_.Empty) → PMF (Nothing e)) (p : Prog (Q ⊕ _root_.Empty) (Two R Nothing) α) (T) (t : τ) :
    lawWith h (Prod.fst <$> p.serve (keeps ν) T) t = lawWith (bare h) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b t)
  | ask x k ih =>
    rcases x with x | e
    · exact congrArg (h x t).bind (funext fun r => ih r.1 r.2)
    · exact e.elim
theorem val_aside (ν : (e : _root_.Empty) → PMF (Nothing e)) (fin : α → τ → ℝ≥0∞) (p : Prog (Q ⊕ _root_.Empty) (Two R Nothing) α) (t : τ) :
    val h fin (aside ν p) t = val (bare h) fin p t := by rw [val, aside, lawWith_keeps]; rfl
theorem val_bind (fin : α → τ → ℝ≥0∞) (p : Prog Q R β) (f : β → Prog Q R α) (t : τ) :
    val h fin (p >>= f) t = avg (lawWith h p t) fun r => val h fin (f r.1) r.2 := by
  rw [val, Roster.Core.Sim.lawWith_bind, avg_bind']; rfl
theorem val_map (fin : α → τ → ℝ≥0∞) (p : Prog Q R β) (f : β → α) (t : τ) :
    val h fin (f <$> p) t = val h (fun b => fin (f b)) p t := by
  rw [val, Roster.Core.Sim.lawWith_map, avg_map]; rfl
def nested (k : (x : Q') → σ → Prog Q R (R' x × σ)) (x : Q') (u : σ × τ) : PMF (R' x × σ × τ) :=
  (lawWith h (k x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2)
theorem val_serve (k : (x : Q') → σ → Prog Q R (R' x × σ)) (l : β → σ → Prog Q R α) (fin : α → τ → ℝ≥0∞) (p : Prog Q' R' β)
    (s : σ) (t : τ) : val h fin (p.serve k s >>= fun r => l r.1 r.2) t =
      val (nested h k) (fun b u => val h fin (l b u.1) u.2) p (s, t) := by
  induction p generalizing s t with
  | ret a => rw [val_ret]; rfl
  | draw q f ih => rw [val_draw]; exact (val_draw ..).trans (congrArg _ (funext fun b => ih b s t))
  | ask x f ih =>
    rw [val_ask, nested, avg_map]
    refine (congrArg (val h fin · t) (Law.bind_assoc (k x s) _ _)).trans ((val_bind h fin (k x s) _ t).trans ?_)
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem val_zero {fin : α → τ → ℝ≥0∞} {D : τ → Prop} (dead : ∀ a s, D s → fin a s = 0)
    (stays : ∀ x s, D s → ∀ r ∈ (h x s).support, D r.2) (p : Prog Q R α) : ∀ s, D s → val h fin p s = 0 := by
  induction p with
  | ret a => exact fun s d => (val_ret ..).trans (dead a s d)
  | draw p k ih => exact fun s d => (val_draw ..).trans (le_antisymm ((avg_mono fun b => (ih b s d).le).trans (avg_zero _).le) zero_le)
  | ask x k ih =>
    exact fun s d => (val_ask ..).trans
      (le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stays x s d r hr)).le).trans (avg_zero _).le) zero_le)
theorem fixed_play {I : Type} {G : (x : Q') → R' x} {f : Prog Q' R' (I × σ)} {k : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {l : α → σ → Prog Q' R' Bool} {A : I → Prog Q R α} {F H L} (ef : fixed G f = F) (eh : ∀ x s, fixed G (k x s) = H x s)
    (el : ∀ a s, fixed G (l a s) true = L a s) : fixed G (play f k l A) true = avg F fun y => val H L (A y.1) y.2 := by
  rw [play, fixed_bind, bind_true, ef]
  refine congrArg _ (funext fun y => (fixed_run ..).trans ?_)
  rw [funext₂ eh, funext₂ el]

variable {ρ : Row} {W : World ρ.n} {O : Type} {Rep : O → Type}
abbrev Table (ρ : Row) (W : World ρ.n) := (z : Ora (signer ρ W)) → z.Ans
abbrev Held (ρ : Row) (W : World ρ.n) := Rime.State (signer ρ W)
variable (g : Table ρ W) (a : (o : O) → Rep o)
def upper (x : Tests) : (y : O ⊕ Move ρ W) → State ρ W → PMF (Upper ρ W Rep y × State ρ W)
  | .inl o, s => .pure (a o, s)
  | .inr y, s => fixed g (answer x y s)
def lower : (y : O ⊕ Send ρ W) → Held ρ W → PMF (Lower ρ W Rep y × Held ρ W)
  | .inl o, t => .pure (a o, t)
  | .inr y, t => fixed g (Rime.answer y.call t)
def start : Links := ⟨0, fun _ => none, fun _ => none, fun _ => none⟩
def forgery (f : Output ρ W) : Forgery (setting ρ W) := ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩
theorem val_down (fin : Forgery (setting ρ W) → Held ρ W → ℝ≥0∞) (A : Keys ρ W → Prog (O ⊕ Move ρ W) (Upper ρ W Rep) (Output ρ W))
    (vk) (t : Held ρ W) : val (lower g a) fin ((down ρ W Rep).run A vk) t =
      val (nested (bare (lower g a)) (down ρ W Rep).host) (fun f u => fin (forgery f) u.2) (A vk) (start, t) := by
  refine (val_aside _ _ fin _ t).trans ((val_serve _ (down ρ W Rep).host (down ρ W Rep).last fin (A vk) start t).trans ?_)
  exact congrArg (val _ · _ _) (funext₂ fun f u => val_ret ..)

theorem same_of_tables {Φ : Face (signer ρ W)} (st : Φ.Steady) (x : Tests) (k : Counts) (least : Prop) (weak : Bool) (c : Win)
    (A : Player Φ (Output ρ W))
    (h : ∀ (g : Table ρ W) (a : (o : Φ.O) → Φ.Rep o),
      (avg (fixed g setup) fun y => val (upper g a x) (fun f s => fixed g (final k least weak (f, 0) s) true) (A y.1) y.2) ≤
      avg (fixed g (raise ((Rime.game (signer ρ W) c).first ()))) fun y =>
        val (nested (bare (lower g a)) (down ρ W Φ.Rep).host)
          (fun f u => fixed g (raise ((Rime.game (signer ρ W) c).last (forgery f) u.2)) true) (A y.1) (start, y.2)) :
    chance x Φ k least weak A ≤ (below Φ c).chance ((down ρ W Φ.Rep).run A) := by
  have := st.1
  rw [chance, game, below, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun G => ?_)
  choose g hg using fun z => Drawless.pure G (st.2.2 z)
  choose a ha using fun o => Drawless.pure G (st.2.1 o)
  have e {σ : Type} (o) (s : σ) : fixed G ((·, s) <$> Φ.shown o) = .pure (a o, s) :=
    (fixed_map ..).trans (by rw [ha]; exact PMF.pure_map ..)
  refine (fixed_play (H := upper g a x) (L := fun f s => fixed g (final k least weak f s) true) (fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => fixed_via hg _) fun _ _ => congrArg (· true) (fixed_via hg _)).trans_le ?_
  refine le_of_le_of_eq ?_ (fixed_play (H := lower g a)
    (L := fun f t => fixed g (raise ((Rime.game (signer ρ W) c).last f t)) true) (fixed_via hg _)
    (fun | .inl o, s => e o s | .inr _, _ => fixed_via hg _) fun _ _ => congrArg (· true) (fixed_via hg _)).symm
  simp only [val_map, val_down]
  exact h g a
end Rime.Model.Sim
