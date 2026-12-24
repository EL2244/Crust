import Common.Hops.Proof.LawVal
import Shared.Members.Live.Sign
import Shared.Shell.Join.LiveBase
open Common.Hop Shared.Games.Lifted.OneH.Live
noncomputable section
namespace Shared.Games.Roster.Core.Wit
open Classical Finset Function Common
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Six.Live (path_each path_via)
open Common (serve_map serve_call via_bind via_map via_call via_via)

section
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z} {ν : (z : Z) → PMF (V z)}
theorem path_bind_iff {p : Prog Z V α} {f : α → Prog Z V β} {b} : Games.Lifted.OneH.Live.Path g (p >>= f) b ↔ ∃ a, Games.Lifted.OneH.Live.Path g p a ∧ Games.Lifted.OneH.Live.Path g (f a) b := by
  refine ⟨fun h => ?_, fun ⟨_, h, h'⟩ => path_bind h h'⟩
  induction p with
  | ret a => exact ⟨a, rfl, h⟩
  | draw q k ih => obtain ⟨x, hx, h⟩ := h; obtain ⟨a, h1, h2⟩ := ih x h; exact ⟨a, ⟨x, hx, h1⟩, h2⟩
  | ask z k ih => exact ih _ h
theorem path_map_iff {p : Prog Z V α} {f : α → β} {b} : Games.Lifted.OneH.Live.Path g (f <$> p) b ↔ ∃ a, Games.Lifted.OneH.Live.Path g p a ∧ f a = b := by
  rw [map_eq_pure_bind, path_bind_iff]; rfl
theorem path_iff {p : Prog Z V α} {a} : Games.Lifted.OneH.Live.Path g p a ↔ a ∈ (fixed g p).support := by
  refine ⟨fun h => ?_, Roster.Wit.path_of_fixed⟩
  induction p with
  | ret b => cases h; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw q k ih => obtain ⟨x, hx, h⟩ := h; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, ih x h⟩
  | ask z k ih => exact ih _ h
theorem path_each_iff : ∀ {n : ℕ} {f : Fin n → Prog Z V α} {a : Fin n → α}, Games.Lifted.OneH.Live.Path g (each n f) a ↔ ∀ i, Games.Lifted.OneH.Live.Path g (f i) (a i)
  | 0, _, _ => ⟨fun _ i => i.elim0, path_each⟩
  | n + 1, f, a => ⟨fun h => by
      obtain ⟨x, h0, h⟩ := path_bind_iff.1 h
      obtain ⟨y, h1, rfl⟩ := path_bind_iff.1 h
      exact Fin.cases h0 (path_each_iff.1 h1), path_each⟩
theorem path_via_iff {Z' : Type} {V' : Z' → Type} {g' : (z : Z') → V' z} {ρ : (z : Z) → Prog Z' V' (V z)}
    (hρ : ∀ z v, Games.Lifted.OneH.Live.Path g' (ρ z) v ↔ g z = v) {p : Prog Z V α} {a} : Games.Lifted.OneH.Live.Path g' (p.via ρ) a ↔ Games.Lifted.OneH.Live.Path g p a := by
  refine ⟨fun h => ?_, path_via fun z => (hρ z _).2 rfl⟩
  induction p with
  | ret b => exact h
  | draw q k ih => obtain ⟨x, hx, h⟩ := h; exact ⟨x, hx, ih x h⟩
  | ask z k ih => obtain ⟨v, h1, h2⟩ := path_bind_iff.1 h; obtain rfl := (hρ z v).1 h1; exact ih _ h2
theorem lazy_of_path (hg : ∀ z, g z ∈ (ν z).support) {p : Prog Z V α} {a} (h : Games.Lifted.OneH.Live.Path g p a) {T : (z : Z) → Option (V z)}
    (hT : ∀ z v, T z = some v → v = g z) : a ∈ (lazy ν p T).support := by
  induction p generalizing T with
  | ret b => cases h; exact (PMF.mem_support_pure_iff _ _).2 rfl
  | draw q k ih => obtain ⟨x, hx, h⟩ := h; exact (PMF.mem_support_bind_iff _ _ _).2 ⟨x, hx, ih x h hT⟩
  | ask x k ih =>
    rw [lazy]
    rcases e : T x with _ | o
    · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨g x, hg x, ih _ h fun y o hy => ?_⟩
      by_cases c : y = x
      · subst c; rw [update_self] at hy; exact (Option.some.inj hy).symm
      · rw [update_of_ne c] at hy; exact hT _ _ hy
    · obtain rfl := hT _ _ e; exact ih _ h hT
theorem path_of_lazy {p : Prog Z V α} {a} {T : (z : Z) → Option (V z)} (h : a ∈ (lazy ν p T).support) :
    ∃ g : (z : Z) → V z, (∀ z v, T z = some v → g z = v) ∧ Games.Lifted.OneH.Live.Path g p a := by
  induction p generalizing T with
  | ret b => exact ⟨fun z => (T z).getD (ν z).support_nonempty.some, fun z v e => by simp [e],
      ((PMF.mem_support_pure_iff _ _).1 h).symm⟩
  | draw q k ih =>
    obtain ⟨x, hx, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
    obtain ⟨g, e, h⟩ := ih x h; exact ⟨g, e, x, hx, h⟩
  | ask x k ih =>
    rw [lazy] at h
    rcases e : T x with _ | o <;> rw [e] at h
    · obtain ⟨v, -, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h
      obtain ⟨g, e', h⟩ := ih v h
      refine ⟨g, fun z v' c => e' z v' (by rwa [update_of_ne fun n => by subst n; simp [e] at c]), ?_⟩
      show Games.Lifted.OneH.Live.Path g (k (g x)) a
      rwa [e' x v (update_self ..)]
    · obtain ⟨g, e', h⟩ := ih o h
      refine ⟨g, e', ?_⟩
      show Games.Lifted.OneH.Live.Path g (k (g x)) a
      rwa [e' x o e]
variable {f : Prog Z V (I × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool} {A : I → Prog Q R α}
def Ending (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (A : I → Prog Q R α) (b : Bool) : Prop := ∃ y r, Games.Lifted.OneH.Live.Path g f y ∧ Games.Lifted.OneH.Live.Path g ((A y.1).serve h y.2) r ∧ Games.Lifted.OneH.Live.Path g (l r.1 r.2) b
theorem ending_iff {b} : Games.Lifted.OneH.Live.Path g (play f h l A) b ↔ Ending g f h l A b := by
  simp only [play, path_bind_iff, Ending, exists_and_left]
theorem chance_pos (hg : ∀ z, g z ∈ (ν z).support) (e : Ending g f h l A true) : 0 < (Game.on ν f h l).chance A := by
  rw [chance_on]
  exact ENNReal.toReal_pos (lazy_of_path hg (ending_iff.2 e) fun _ _ => nofun) (PMF.apply_ne_top _ _)
theorem chance_zero (e : ∀ g, ¬ Ending g f h l A true) : (Game.on ν f h l).chance A = 0 := by
  rw [chance_on, (PMF.apply_eq_zero_iff _ _).2 fun m => ?_, ENNReal.toReal_zero]
  obtain ⟨g, -, c⟩ := path_of_lazy m
  exact e g (ending_iff.1 c)
theorem chance_one (e : ∀ g, ¬ Ending g f h l A false) : (Game.on ν f h l).chance A = 1 := by
  rw [chance_on, (PMF.apply_eq_one_iff _ _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2
    ⟨PMF.support_nonempty _, fun b m => ?_⟩), ENNReal.toReal_one]
  obtain ⟨g, -, c⟩ := path_of_lazy m
  cases b; exacts [(e g (ending_iff.1 c)).elim, rfl]
theorem tally_out {c : Q → Bool} {p : Prog Q R α} {s a n m s'} :
    Games.Lifted.OneH.Live.Path g ((p.serve (fun x n => (·, n + (c x).toNat) <$> call x) n).serve h s) ((a, m), s') →
    Games.Lifted.OneH.Live.Path g (p.serve h s) (a, s') ∧ ∀ N, p.Calls c N → m ≤ n + N := by
  induction p generalizing n s with
  | ret b => rintro ⟨⟩; exact ⟨rfl, fun _ _ => Nat.le_add_right ..⟩
  | draw q k ih => rintro ⟨x, hx, h⟩; exact ⟨⟨x, hx, (ih x h).1⟩, fun N c => (ih x h).2 N (c x)⟩
  | ask z k ih =>
    intro e
    obtain ⟨r, h1, h2⟩ := path_bind_iff.1 e
    refine ⟨path_bind h1 (ih _ h2).1, fun N c => ?_⟩
    have := (ih _ h2).2 _ (c.2 _); have := c.1; dsimp only at *; omega
theorem tally_in {c : Q → Bool} {p : Prog Q R α} {s a s'} (e : Games.Lifted.OneH.Live.Path g (p.serve h s) (a, s')) (n) :
    ∃ m, Games.Lifted.OneH.Live.Path g ((p.serve (fun x n => (·, n + (c x).toNat) <$> call x) n).serve h s) ((a, m), s') := by
  induction p generalizing n s with
  | ret b => cases e; exact ⟨n, rfl⟩
  | draw q k ih => obtain ⟨x, hx, h⟩ := e; obtain ⟨m, h⟩ := ih x h n; exact ⟨m, x, hx, h⟩
  | ask z k ih =>
    obtain ⟨r, h1, h2⟩ := path_bind_iff.1 e
    obtain ⟨m, h3⟩ := ih _ h2 _
    exact ⟨m, path_bind h1 h3⟩
end

end Shared.Games.Roster.Core.Wit
