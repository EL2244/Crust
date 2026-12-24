import Nunatak.Engine.Statement.Carried
import Nunatak.Engine.Witness.Reaches.Batch
import Nunatak.Engine.Proof.Wire.Natural
/-! # The byte game under fixed functions

With fixed functions for the link's oracles, the hidden seeds and the pads, the host of the byte game makes the calls of the
engine alone. Apart from its slips on keys, it is then the same host over the real hook of `Statement.Real`. -/
noncomputable section
namespace Nunatak.Engine.Wire.Carried
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Delivery
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Aside
variable {Z Z' Y α : Type} {V : Z → Type} {V' : Z' → Type} {U : Y → Type} (o : (z : Z') → V' z)
/-- Answers a third family of calls by the function `u`, and passes the others on. -/
def fill (u : (y : Y) → U y) : (x : (Z ⊕ Z') ⊕ Y) → Prog (Z ⊕ Z') (Two V V') (Two (Two V V') U x)
  | .inl x => call x
  | .inr y => pure (u y)
theorem on_keeps (ν : (y : Y) → PMF (U y)) {P : α → Prop} (p : Prog ((Z ⊕ Z') ⊕ Y) (Two (Two V V') U) α)
    (T : (y : Y) → Option (U y)) (h : ∀ u : (y : Y) → U y, (∀ y v, T y = some v → u y = v) → On o P (p.via (fill u))) :
    On o (fun r => P r.1) (p.serve (keeps ν) T) := by
  induction p generalizing T with
  | ret a => exact h (fun z => (T z).getD (ν z).support_nonempty.choose) fun z v e => by simp [e]
  | draw l k ih => exact fun b => ih b T fun u hu => h u hu b
  | ask x k ih =>
    show On o _ (keeps ν x T >>= fun r => (k r.1).serve (keeps ν) r.2)
    rw [on_bind]
    rcases x with z | y
    · exact fun v fit => ih v T fun u hu => h u hu v fit
    · cases e : T y with
      | some v =>
        simp only [keeps, e]
        exact ih v T fun u hu => hu y v e ▸ h u hu
      | none =>
        simp only [keeps, e]
        intro v
        refine ih v (update T y (some v)) fun u hu => hu y v (by simp) ▸ h u fun y' v' e' => hu y' v' ?_
        rw [update_of_ne (by rintro rfl; simp [e] at e')]
        exact e'
theorem on_aside (ν : (y : Y) → PMF (U y)) {P : α → Prop} {p : Prog ((Z ⊕ Z') ⊕ Y) (Two (Two V V') U) α}
    (h : ∀ u, On o P (p.via (fill u))) : On o P (aside ν p) := (on_map o).2 (on_keeps o ν p _ fun u _ => h u)
end Aside

variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} {Q Q₁ σ α : Type} {R : Q → Type} {R₁ : Q₁ → Type} (C : Code F M L)

section Keys
variable {h : Hook F M W Q R σ} (hS : ∀ sP rq sd z s, h.settle sP rq sd z s = h.settle sP rq sd z.keyless s)
  (hash : (y : Hash) → Prog Q R y.Reply) (pad : Party → Sid → Signer → Fin 1025 → Prog Q R (Fin L → Fin 256))
theorem keyless_answer (i y) (z : RState F M) (s : σ) :
    (fun r => (r.1, r.2.1.keyless, r.2.2)) <$> answer C h hash pad i y (z, s) = answer C h.noKeys hash pad i y (z.keyless, s) := by
  unfold answer
  simp only [keyless_runs]
  split
  · simp only [map_bind, map_pure]; rfl
  · rfl
include hS in
theorem keyless_host (A : Mat) (c : Corruption) (piece : Party → ModPair) (x) (z : RState F M) (s : σ) (f : Prop) :
    (fun r => (r.1, (r.2.1.1.keyless, r.2.1.2), r.2.2)) <$> host C h hash pad A c piece x ((z, s), f) =
      host C h.noKeys hash pad A c piece x ((z.keyless, s), f) := by
  have an (i) (f : Prop) (r : Option (Option (Body F) × Bool) × RState F M × σ) :
      (fun r => (r.1, (r.2.1.1.keyless, r.2.1.2), r.2.2)) <$> (fun r => (r.1, (r.2, f))) <$> answer C h hash pad i r.1 r.2 =
        (fun r => (r.1, (r.2, f))) <$> answer C h.noKeys hash pad i r.1 (r.2.1.keyless, r.2.2) := by
    rw [← keyless_answer, Functor.map_map, Functor.map_map]
  rcases x with y | (_ | ⟨k, i, x⟩) | ⟨y, hy⟩ | ⟨i, x, mac⟩ | ⟨i, x⟩
  · simp only [host]; rw [← keyless_step hS, Functor.map_map, Functor.map_map]
  · simp only [host, map_bind, map_pure]
  · simp only [host, map_bind, map_pure, noKeys_hiddenKeys, keyCheck_nil]
    refine bind_congr' _ fun t => ?_
    simp [RState.keyCheck, RState.slip_eq, RState.keyless, filter_ite]
  · simp only [host]; rw [← keyless_step hS, Functor.map_map, Functor.map_map]
  · simp only [host]; rw [← keyless_step hS, map_bind, bind_map_left]; exact bind_congr' _ (an i f)
  simp only [host, keyless_runs]
  split
  swap; · rfl
  split
  swap; · rfl
  rw [map_bind]
  refine bind_congr' _ fun r => ?_
  rw [map_bind]
  refine bind_congr' _ ?_
  rintro (_ | b)
  · simp only [map_pure, keyless_failRun]
  · dsimp only
    rw [← keyless_takeBody hS, map_bind, bind_map_left]; exact bind_congr' _ (an i _)
end Keys

variable [EarlyRule] (c : Corruption) (Fw : PairKey → Sid → Record F M L) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
  (keys : Party → PairKey)
/-- A host with no state below the byte game's host answers the calls of its parts. -/
theorem host_via (G : (x : Q₁) → Prog Q R (R₁ x)) (lift hash seed pad) (N : ByteNet W F M α) (u) :
    (N.serve (host C (hook W c Fw lift seed a s piece keys) hash pad a.2 c piece) u).via G =
      N.serve (host C (hook W c Fw (fun y => (lift y).via G) (fun p sd => (seed p sd).via G) a s piece keys)
        (fun y => (hash y).via G) (fun p nm i j => (pad p nm i j).via G) a.2 c piece) u := by
  rw [via_serve]
  congr 1
  funext x ⟨⟨z, st⟩, f⟩
  rw [via_eq_serve, host_serve C (fun _ _ => serve_still ..) (fun _ _ _ _ _ => serve_still ..) (hook_via c Fw G lift seed a s piece keys)
    a.2 c piece x z st f, Functor.map_map]
  exact id_map _

variable (W) (sv : Party → Sid → Seed F M) (H : (y : Hash) → y.Reply) (Pd : Party → Sid → Pads L)
/-- The hook of the byte game with the hidden seeds from the function `sv`. -/
abbrev fixedHook : Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) :=
  hook W c Fw call (fun p sd => pure (sv p sd)) a s piece keys
/-- The host of the byte game under fixed functions. -/
abbrev fixedHost := host C (fixedHook W c Fw a s piece keys sv) (fun y => pure (H y)) (fun p nm i j => pure (Pd p nm i j)) a.2 c piece
/-- The same host over the real hook. -/
abbrev realHost (G : Ctx F M) := host C (G.hk W) (fun y => pure (H y)) (fun p nm i j => pure (Pd p nm i j)) G.a.2 G.c G.piece
omit [EarlyRule] in
theorem note_proto (st : RandState F M) (p rq sd v) : (note st p rq sd v).proto = st.proto := by
  unfold note
  dsimp only
  repeat' split
  all_goals rfl
variable {c Fw keys sv} {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey}
  (e : ∀ p sd, Fpr (key p) sd = if hiddenKey c p then sv p sd else seeds Fw (keys p) sd)
include e
theorem follows_fixed : Follows (Hook.real W c a s piece Fpr key) (fixedHook W c Fw a s piece keys sv).noKeys
    (fun x (u : Unit) => (·, u) <$> call x) fun st => (st.proto, ()) where
  ora y st := by simp only [Hook.real, Hook.noKeys, hook, serve_map, serve_call, Functor.map_map, up]
  hiddenKeys _ := rfl
  src p rq sd st := by
    simp only [Hook.real, Hook.noKeys, hook, e]
    split <;> simp only [serve_pure, map_pure, up, note_proto]
  sign x st := by simp only [Hook.real, Hook.noKeys, hook, serve_still, via_self, Functor.map_map, up]
  settle _ _ _ _ _ := rfl
/-- **Apart from slips on keys, the byte game under fixed functions runs over the real hook.** -/
theorem serve_fixed (N : ByteNet W F M α) (z : RState F M) (st : RandState F M) (f : Prop) :
    (fun r => (r.1, (r.2.1.1.keyless, r.2.1.2.proto), r.2.2)) <$> N.serve (fixedHost W C c Fw a s piece keys sv H Pd) ((z, st), f) =
      N.serve (realHost W C H Pd ⟨c, a, s, piece, Fpr, key⟩) ((z.keyless, st.proto), f) := by
  refine serve_abs (fun u : (RState F M × RandState F M) × Prop => ((u.1.1.keyless, u.1.2.proto), u.2)) ?_ N ((z, st), f)
  rintro x ⟨⟨z, st⟩, f⟩
  have e₁ := host_serve C (hash₁ := fun y => pure (H y)) (hash := fun y => pure (H y)) (fun _ _ => rfl)
    (pad₁ := fun p nm i j => pure (Pd p nm i j)) (pad := fun p nm i j => pure (Pd p nm i j)) (fun _ _ _ _ _ => rfl)
    (follows_fixed W a s piece e) a.2 c piece x z.keyless st f
  rw [serve_still, via_self, ← keyless_host C (fun _ _ _ _ _ => rfl), Functor.map_map] at e₁
  have e₂ := congrArg (Prod.fst <$> ·) e₁
  simp only [Functor.map_map, id_map'] at e₂
  exact e₂.symm
end Nunatak.Engine.Wire.Carried
