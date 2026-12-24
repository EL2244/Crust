import Graupel.Flat.Proof.Plan.Lower
import Graupel.Flat.Proof.Keys.Defer
import Graupel.LockHides.Proof.Each
/-! # The rules of the signer's games at a fixed table, under a change of blocks and data -/
noncomputable section
namespace Graupel.Flat.Signer.Ahead
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps)
open scoped ENNReal
variable {Q' Z α β β' γ ρ δ δ' σ σ' κ : Type} {R : Q' → Type} {V : Z → Type} (g : (q : Q') → R q)

theorem fixed_sample (p : PMF α) : fixed g (sample p) = p := PMF.bind_pure p
theorem fixed_call (z : Q') : fixed g (call z) = .pure (g z) := rfl
theorem fixed_each : ∀ {n : ℕ} (f : Fin n → Prog Q' R α), fixed g (each n f) = each n fun i => fixed g (f i)
  | 0, _ => rfl
  | n + 1, f => by
    show fixed g (f 0 >>= fun a => (each n fun i => f i.succ) >>= fun v => pure (Fin.cons (α := fun _ => α) a v)) = _
    simp only [fixed_bind, fixed_each]; rfl
variable {g}
theorem mem_map {p : Prog Q' R α} {f : α → β} {r} (h : r ∈ (fixed g (f <$> p)).support) : ∃ a ∈ (fixed g p).support, f a = r := by
  rwa [fixed_map, PMF.mem_support_map_iff] at h
theorem mem_bind {p : Prog Q' R α} {f : α → Prog Q' R β} {r} (h : r ∈ (fixed g (p >>= f)).support) :
    ∃ a ∈ (fixed g p).support, r ∈ (fixed g (f a)).support := by
  rwa [fixed_bind, PMF.mem_support_bind_iff] at h
theorem mem_pure {a r : α} (h : r ∈ (fixed g (pure a : Prog Q' R α)).support) : r = a := (PMF.mem_support_pure_iff ..).1 h

/-! ## Two programs for H with one distribution -/
section
variable {H H' : Bytes → Prog Q' R Out} (h : ∀ y, fixed g (H y) = fixed g (H' y))
include h
theorem digest_congr (pub m) : fixed g (digest H pub m) = fixed g (digest H' pub m) := by
  simp only [digest, fixed_bind, h]
theorem forges_congr (pub l o) : fixed g (forges pub H l o) = fixed g (forges pub H' l o) := by
  cases o with
  | none => rfl
  | some f => simp only [forges, Option.elim, verify, recompute, fixed_bind, digest_congr h, h]
theorem picked_congr (k d o) : fixed g (picked k H d o) = fixed g (picked k H' d o) := by
  simp only [picked, firstPick, fixed_map, fixed_bind, fixed_each, h]
theorem repicked_congr (k d) : fixed g (repicked k H d) = fixed g (repicked k H' d) := by
  simp only [repicked, fixed_bind, fixed_each, h, picked_congr h]
end

/-! ## How a call moves the attempts -/
/-- The attempt is under way. -/
def Live : Stage δ → Prop | .new => _root_.False | .over => _root_.False | _ => True
/-- The call fix is answered, on the block b. -/
def Ready (C : Caps) (x : Fix) (t : Tries β δ) (b : β) : Prop :=
  t.blocks[x.no]? = some b ∧ t.stage x.τ = .new ∧ (x.no, x.k) ∉ t.used ∧ t.used.length < C.tries
def took (t : Tries β δ) (x : Fix) (d : δ) : Tries β δ := { t.put x.τ (.fixed d) with used := (x.no, x.k) :: t.used }
def grown (t : Tries β δ) (l : List β) : Tries β δ := { t with blocks := t.blocks ++ l }
variable (c : Code R V β γ ρ δ σ) (C : Caps) (pub : PK) {t : Tries β δ}
theorem serve_ready {x : Fix} {b : β} (h : Ready C x t b) (s : σ) :
    c.serve C pub (.use (.fix x)) (t, s) = (fun r => (some r.1, took t x r.2, s)) <$> c.fixes x b s := by
  simp only [Code.serve, h.1, h.2.1, if_pos h.2.2]; rfl
theorem serve_unready {x : Fix} (h : ∀ b, ¬ Ready C x t b) (s : σ) :
    c.serve C pub (.use (.fix x)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
  split
  · exact if_neg fun a => h _ ⟨‹_›, ‹_›, a⟩
  · rfl
theorem serve_told {x : Close} {μ d} (h : t.stage x.τ = .told μ d) (s : σ) : c.serve C pub (.use (.close x)) (t, s) =
    (fun r => (some r.1, { t.put x.τ .over with freed := if c.frees x d then μ :: t.freed else t.freed }, r.2)) <$>
      c.closes x d s := by
  simp only [Code.serve, h]
theorem serve_untold {x : Close} (h : ∀ μ d, t.stage x.τ ≠ .told μ d) (s : σ) :
    c.serve C pub (.use (.close x)) (t, s) = pure (none, t, s) := by
  simp only [Code.serve]
def Moves (t t' : Tries β δ) : Call Z γ → Prop
  | .ora _ => t' = t
  | .more _ => ∃ l, t' = grown t l
  | .use (.fix x) => t' = t ∨ ∃ d, t' = took t x d
  | .use _ => t'.blocks = t.blocks ∧ t'.used = t.used ∧ ∀ τ, Live (t'.stage τ) → Live (t.stage τ)
theorem live_put {τ : Name} (y : Stage δ) (h : Live (t.stage τ)) (τ') (a : Live ((t.put τ y).stage τ')) : Live (t.stage τ') := by
  by_cases e : τ' = τ
  · rwa [e]
  · simpa only [Tries.put, update_of_ne e] using a
theorem moves (x : Call Z γ) (s : σ) : ∀ r ∈ (fixed g (c.serve C pub x (t, s))).support, Moves t r.2.1 x := by
  intro r m
  rcases x with z | x | x | ⟨τ, msg, W⟩ | ⟨τ, y⟩ | x
  · obtain ⟨a, -, rfl⟩ := mem_map m; rfl
  · obtain ⟨_ | a, -, rfl⟩ := mem_map m
    exacts [⟨[], by simp [grown]⟩, ⟨_, rfl⟩]
  · by_cases h : ∃ b, Ready C x t b
    · obtain ⟨b, h⟩ := h
      rw [serve_ready c C pub h] at m
      obtain ⟨a, -, rfl⟩ := mem_map m
      exact .inr ⟨_, rfl⟩
    · rw [serve_unready c C pub (not_exists.1 h)] at m
      rw [mem_pure m]; exact .inl rfl
  · simp only [Code.serve] at m
    split at m
    · obtain ⟨μ, -, m⟩ := mem_bind m
      obtain ⟨a, -, rfl⟩ := mem_map m
      exact ⟨rfl, rfl, live_put _ (by rw [‹t.stage τ = _›]; trivial)⟩
    · rw [mem_pure m]; exact ⟨rfl, rfl, fun _ => id⟩
  · simp only [Code.serve] at m
    split at m
    · split_ifs at m
      · obtain ⟨a, -, rfl⟩ := mem_map m
        exact ⟨rfl, rfl, live_put _ (by rw [‹t.stage τ = _›]; trivial)⟩
      · rw [mem_pure m]; exact ⟨rfl, rfl, fun _ => id⟩
    · rw [mem_pure m]; exact ⟨rfl, rfl, fun _ => id⟩
  · simp only [Code.serve] at m
    split at m
    · obtain ⟨a, -, rfl⟩ := mem_map m
      exact ⟨rfl, rfl, live_put .over (by rw [‹t.stage x.τ = _›]; trivial)⟩
    · rw [mem_pure m]; exact ⟨rfl, rfl, fun _ => id⟩

/-! ## A change of blocks and data -/
def restage (e : δ' → δ) : Stage δ' → Stage δ
  | .new => .new | .fixed d => .fixed (e d) | .opened μ d => .opened μ (e d) | .told μ d => .told μ (e d) | .over => .over
/-- Block number n changes by f n, and the data of attempt τ by e τ. -/
def dress (f : ℕ → β' → β) (e : Name → δ' → δ) (t : Tries β' δ') : Tries β δ :=
  ⟨t.blocks.mapIdx f, t.used, fun τ => restage (e τ) (t.stage τ), t.freed⟩
variable {f : ℕ → β' → β} {e e' : Name → δ' → δ} {t : Tries β' δ'}
theorem dress_stage {τ : Name} (h : ∀ τ', τ' ≠ τ → e' τ' = e τ') (y : Stage δ') :
    (fun τ' => restage (e' τ') (update t.stage τ y τ')) = update (dress f e t).stage τ (restage (e' τ) y) := by
  funext τ'
  by_cases a : τ' = τ
  · subst a; simp only [update_self]
  · simp only [update_of_ne a, h τ' a, dress]
theorem dress_put (τ : Name) (y : Stage δ') : dress f e (t.put τ y) = (dress f e t).put τ (restage (e τ) y) :=
  congrArg (Tries.mk _ _ · _) (dress_stage (fun _ _ => rfl) y)
theorem dress_took {x : Fix} (h : ∀ τ', τ' ≠ x.τ → e' τ' = e τ') (d : δ') :
    dress f e' (took t x d) = took (dress f e t) x (e' x.τ d) := congrArg (Tries.mk _ _ · _) (dress_stage h _)
theorem dress_grown (l : List β') : dress f e (grown t l) = grown (dress f e t) (l.mapIdx fun i => f (i + t.blocks.length)) :=
  congrArg (Tries.mk · _ _ _) List.mapIdx_append
theorem ready_dress {x : Fix} {b} (h : Ready C x t b) : Ready C x (dress f e t) (f x.no b) :=
  ⟨by simp [dress, h.1], by simp [dress, h.2.1, restage], h.2.2⟩
theorem unready_dress {x : Fix} (h : ∀ b, ¬ Ready C x t b) (b) : ¬ Ready C x (dress f e t) b := fun ⟨a, n, u⟩ => by
  simp only [dress, List.getElem?_mapIdx, Option.map_eq_some_iff] at a n
  obtain ⟨b', a, -⟩ := a
  refine h b' ⟨a, ?_, u⟩
  cases z : t.stage x.τ <;> simp_all [restage]
variable {c C pub} {c' : Code R V β' γ ρ δ' σ'} {p : σ' → σ} {s : σ'}
/-- The call is answered on the changed state as on the first one. -/
def Follows (g : (q : Q') → R q) (c : Code R V β γ ρ δ σ) (c' : Code R V β' γ ρ δ' σ') (C : Caps) (pub : PK) (f : ℕ → β' → β)
    (e : Name → δ' → δ) (p : σ' → σ) (t : Tries β' δ') (s : σ') (x : Call Z γ) : Prop :=
  fixed g (c.serve C pub x (dress f e t, p s)) =
    (fixed g (c'.serve C pub x (t, s))).map fun r => (r.1, dress f e r.2.1, p r.2.2)
theorem follows_ora {z} (h : fixed g (c.ora z (p s)) = (fixed g (c'.ora z s)).map fun r => (r.1, p r.2)) :
    Follows g c c' C pub f e p t s (.ora z) := by
  simp only [Follows, Code.serve, fixed_map, h, PMF.map_comp]; rfl
theorem follows_more {x} (h : fixed g (c.more x t.blocks.length (p s)) = (fixed g (c'.more x t.blocks.length s)).map
      (Option.map fun r => (r.1, r.2.1.mapIdx fun i => f (i + t.blocks.length), p r.2.2))) :
    Follows g c c' C pub f e p t s (.more x) := by
  have n : (dress f e t).blocks.length = t.blocks.length := List.length_mapIdx
  simp only [Follows, Code.serve, fixed_map, n, h, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun | none => rfl | some r => ?_)
  exact congrArg (fun y => (some r.1, y, p r.2.2)) (dress_grown r.2.1).symm
theorem follows_fix {x} (h : ∀ b, fixed g (c.fixes x (f x.no b) (p s)) = (fixed g (c'.fixes x b s)).map fun r => (r.1, e x.τ r.2)) :
    Follows g c c' C pub f e p t s (.use (.fix x)) := by
  by_cases a : ∃ b, Ready C x t b
  · obtain ⟨b, a⟩ := a
    simp only [Follows, serve_ready _ C pub a, serve_ready _ C pub (ready_dress C a), fixed_map, h, PMF.map_comp, comp_def,
      dress_took fun _ _ => rfl]
  · simp only [Follows, serve_unready _ C pub (not_exists.1 a), serve_unready _ C pub (unready_dress C (not_exists.1 a)),
      fixed_pure, PMF.pure_map]
theorem follows_opens {τ msg W} (hash : ∀ y, fixed g (c.hash (p s) y) = fixed g (c'.hash s y))
    (h : ∀ d μ, fixed g (c.opens (e τ d) μ W (p s)) = (fixed g (c'.opens d μ W s)).map fun r => (r.1, e τ r.2.1, p r.2.2)) :
    Follows g c c' C pub f e p t s (.use (.opens τ msg W)) := by
  have a : (dress f e t).stage τ = restage (e τ) (t.stage τ) := rfl
  cases z : t.stage τ <;> simp only [Follows, Code.serve, a, z, restage, fixed_pure, PMF.pure_map]
  simp only [fixed_bind, fixed_map, digest_congr hash, h, PMF.map_comp, PMF.map_bind, comp_def, dress_put, restage]
theorem follows_tell {τ r} (h : ∀ d, fixed g (c.tells (e τ d) r (p s)) =
      (fixed g (c'.tells d r s)).map (Option.map fun y => (y.1, e τ y.2))) :
    Follows g c c' C pub f e p t s (.use (.tell τ r)) := by
  have a : (dress f e t).stage τ = restage (e τ) (t.stage τ) := rfl
  cases z : t.stage τ <;> simp only [Follows, Code.serve, a, z, restage, fixed_pure, PMF.pure_map]
  split_ifs
  · simp only [fixed_map, h, PMF.map_comp, comp_def, dress_put]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some r => rfl)
  · simp only [fixed_pure, PMF.pure_map]
theorem follows_close {x} (frees : ∀ d, c.frees x (e x.τ d) ↔ c'.frees x d)
    (h : ∀ d, fixed g (c.closes x (e x.τ d) (p s)) = (fixed g (c'.closes x d s)).map fun r => (r.1, p r.2)) :
    Follows g c c' C pub f e p t s (.use (.close x)) := by
  have a : (dress f e t).stage x.τ = restage (e x.τ) (t.stage x.τ) := rfl
  cases z : t.stage x.τ <;> simp only [Follows, Code.serve, a, z, restage, fixed_pure, PMF.pure_map]
  simp only [fixed_map, h, PMF.map_comp, comp_def, frees]
  exact congrArg (PMF.map · _) (funext fun r => congrArg (fun y => (some r.1, Tries.mk _ _ y _, p r.2))
    (dress_stage (f := f) (fun _ _ => rfl) .over).symm)

/-! ## The value of a game at a fixed table -/
/-- The chance of a forgery from the state s. -/
def value (g : (q : Q') → R q) (c : Code R V β γ ρ δ σ) (C : Caps) (pub : PK) (B : Prog (Call Z γ) (Call.Reply V ρ) Output)
    (s : Tries β δ × σ) : ℝ≥0∞ :=
  val (fun x s => fixed g (c.serve C pub x s)) (fun o s => fixed g (c.forges pub o s) true) B s
theorem lazy_mono [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  have := lazy_le ν p p' (pure false) 1 0 fun g => by rw [one_mul, add_zero]; exact (h g).trans le_self_add
  simpa [lazy_pure] using this
theorem tried_le {C : Caps} {code : Holder → InCode β σ} {code' : Holder → InCode β' σ'} {s : σ} {s' : σ'}
    (h : ∀ g k B, value g (code k) C k.pk B (.start, s) ≤ value g (code' k) C k.pk B (.start, s')) (B) :
    (tried C code s).chance B ≤ (tried C code' s').chance B := by
  have : ∀ z : Inner, Countable z.Ans := by rintro ((_ | _) | _) <;> infer_instance
  have e {β σ : Type} (code : Holder → InCode β σ) (s : σ) (g) : fixed g (play ((fun k => (k.toGiven, k, Tries.start, s)) <$> sample holders)
      (hosting C code (·.pk)) (fun o s => (code s.1).forges s.1.pk o s.2) B) true =
      avg holders fun k => value g (code k) C k.pk (B k.toGiven) (.start, s) := by
    rw [play, fixed_bind, bind_true, fixed_map, fixed_sample, avg_map]
    refine congrArg _ (funext fun k => (fixed_run g _ (fun o (s : Holder × _) => (code s.1).forges s.1.pk o s.2) _ (k, .start, s)).trans ?_)
    exact Lock.val_proj (Prod.mk k) (fun _ _ => rfl) (fun _ _ => fixed_map ..) _ _
  rw [tried, tried, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine lazy_mono Inner.dist fun g => ?_
  rw [e code s g, e code' s' g]
  exact avg_le_avg fun k _ => h g k _
end Graupel.Flat.Signer.Ahead
