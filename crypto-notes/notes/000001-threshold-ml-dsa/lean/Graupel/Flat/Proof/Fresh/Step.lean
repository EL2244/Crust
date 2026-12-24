import Graupel.Flat.Proof.Fresh.Layer
/-! # Flat Graupel: the layer over the game that redraws values plays the games with late draws -/
noncomputable section
namespace Graupel.Flat.Signer.Anew
open Classical Function Common Common.Hop
open Graupel.Proof.Sign (Caps Cover Held values Yields Smooth Apart yields_digest)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
open scoped ENNReal
attribute [local irreducible] bestOffset offsetPoint firstGood Proof.Sign.Cover.put

section
variable {Q α ι σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞}
  {h' : (x : Q) → τ → PMF (R x × τ)} {fin' : α → τ → ℝ≥0∞} (proj : τ → σ) (Inv : τ → Prop)
/-- The left distribution is the image of the right one, whose states meet the invariant. -/
def Match (p : PMF (α × σ)) (p' : PMF (α × τ)) : Prop := p = p'.map (fun r => (r.1, proj r.2)) ∧ ∀ r ∈ p'.support, Inv r.2
variable {proj Inv}
theorem Match.of {p : PMF (α × σ)} {p' : PMF (α × τ)} (q : PMF ι) (f : ι → α × τ) (e' : p' = q.map f)
    (e : p = q.map fun i => ((f i).1, proj (f i).2)) (inv : ∀ i ∈ q.support, Inv (f i).2) : Match proj Inv p p' := by
  refine ⟨by rw [e, e', PMF.map_comp]; rfl, fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := (PMF.mem_support_map_iff ..).1 (e' ▸ hr); exact inv i hi
theorem Match.pure (a : α) {t : τ} {s : σ} (e : s = proj t) (inv : Inv t) : Match proj Inv (.pure (a, s)) (.pure (a, t)) :=
  .of (.pure ()) (fun _ => (a, t)) (by rw [PMF.pure_map]) (by rw [PMF.pure_map, e]) fun _ _ => inv
theorem val_match (step : ∀ x t, Inv t → Match proj Inv (h x (proj t)) (h' x t))
    (last : ∀ a t, Inv t → fin a (proj t) = fin' a t) (p : Prog Q R α) : ∀ t, Inv t → val h fin p (proj t) = val h' fin' p t := by
  induction p with
  | ret a => intro t i; rw [val_ret, val_ret, last a t i]
  | draw q k ih => intro t i; rw [val_draw, val_draw]; exact congrArg _ (funext fun b => ih b t i)
  | ask x k ih =>
    intro t i; rw [val_ask, val_ask, (step x t i).1, avg_map]
    exact mean_congr _ fun r hr => ih r.1 r.2 ((step x t i).2 r hr)
end

/-- The holder's matrices are smooth, keep the offsets apart and keep the keys apart. -/
def Good (k : Holder) : Prop := Smooth k.A ∧ Apart k.A ∧ Parting k.wMatrix
variable (C : Caps) (k : Holder) (g : Tables) (new : Bool)
abbrev lateCode := defer (code C k new) (ahead k.toGiven)
def boxed : Bool → Cover → Cover | true, T => T | false, _ => fun _ => none
def waits : Stage (Slot Try) → ℕ | .fixed _ => 1 | _ => 0
abbrev Slots := Tries PlainBlock (Slot Try)
/-- The number of attempts that have opened. -/
def opened (t : Slots) : ℕ := t.used.length - load waits t
def proj (s : Slots × Cover × Unit) : (Slots × Unit) × ℕ × Cover := ((s.1, ()), opened s.1, boxed new s.2.1)
structure Inv (s : Slots × Cover × Unit) : Prop where
  few : load waits s.1 ≤ s.1.used.length ∧ s.1.used.length ≤ C.tries
  room : ∀ τ d, s.1.stage τ = .fixed d → Roomy k.toGiven d.2
  same : seen (merged g) (boxed new s.2.1) = seen (merged g) s.2.1
variable {C k g new}
theorem Inv.put {t : Slots} {T T' : Cover} (i : Inv C k g new (t, T, ())) (τ) {y : Stage (Slot Try)} (w : waits y = 0)
    (same : seen (merged g) (boxed new T') = seen (merged g) T') (l) :
    Inv C k g new ({ t.put τ y with freed := l }, T', ()) := by
  have := load_put waits t τ y
  refine ⟨⟨le_trans (show load waits (t.put τ y) ≤ load waits t by omega) i.few.1, i.few.2⟩, fun τ' d e => ?_, same⟩
  by_cases n : τ' = τ
  · subst n; cases (put_stage t τ' y).symm.trans e; cases w
  · exact i.room τ' d ((put_other t n y).symm.trans e)
theorem opened_put (t : Slots) {τ y} (w : waits y = 0) (w' : waits (t.stage τ) = 0) (l) :
    opened { t.put τ y with freed := l } = opened t := by
  have := load_put waits t τ y
  exact congrArg (t.used.length - ·) (show load waits (t.put τ y) = load waits t by omega)
variable (sp : Spread) (good : Good k)
include sp good
theorem serve_match (x) (s : Slots × Cover × Unit) (i : Inv C k g new s) : Match (proj new) (Inv C k g new)
    ((down C g new (proj new s).2 ((boxing C k).serve C k.pk x (proj new s).1)).map fun r => (r.1.1, r.1.2, r.2))
    (fixed (merged g) ((lateCode C k new).serve C k.pk x s)) := by
  obtain ⟨t, T, ⟨⟩⟩ := s
  have still {ρ : Type} (a : ρ) : Match (proj new) (Inv C k g new)
      ((down C g new (opened t, boxed new T) (pure (a, t, ()))).map fun r => (r.1.1, r.1.2, r.2))
      (fixed (merged g) (pure (a, t, T, ()))) := (PMF.pure_map ..).symm ▸ .pure a rfl i
  have hash {δ : Type} (y) : Yields (down (α := δ) C g new (opened t, boxed new T)) (askH y) (seen (merged g) T y) :=
    i.same ▸ yields_hash C g new _ y
  have hash' {δ : Type} (y) := yields_read (δ := δ) (merged g) T y
  simp only [proj]
  rcases x with z | nb | x | ⟨τ, m, W⟩ | ⟨τ, r⟩ | x
  · have e : look (merged g) (boxed new T) z = look (merged g) T z := by
      rcases z with (y | _) | _; exacts [congrFun i.same y, rfl, rfl]
    simp only [Code.serve, defer, code_ora, boxing]
    rw [(((yields_reading _ T z).map _).map _).fixed, down_of C g new (((yields_ask C g new _ z).map _).map _), PMF.pure_map, e]
    exact .pure _ rfl i
  · simp only [Code.serve, defer, code_more, boxing]
    unfold fresh; split_ifs; swap; · exact still _
    refine .of ((unif (Fin 8 → Seed)).bind fun ids => (each (nb + 1) fun _ => Rejection.idealBlock).map (ids, ·))
      (fun y => (some y.1, { t with blocks := t.blocks ++ List.ofFn y.2 }, T, ())) ?_ ?_ fun _ _ => ⟨i.few, i.room, i.same⟩
    · simp only [fixed_map, fixed_bind, fixed_sample, PMF.map_bind, PMF.map_comp]; rfl
    · simp only [with_map, with_bind, with_sample, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]; rfl
  · by_cases r : ∃ b, Ready C x t b
    swap; · rw [serve_unready _ C _ (not_exists.1 r), serve_unready _ C _ (not_exists.1 r)]; exact still _
    obtain ⟨b, r⟩ := r
    have l (y) : load waits (t.put x.τ (.fixed y)) + 0 = load waits t + 1 := by
      have := load_put waits t x.τ (.fixed y); rwa [r.2.1] at this
    have few : load waits t ≤ t.used.length := i.few.1
    have room := r.2.2.2
    rw [serve_fix _ C _ r, serve_fix _ C _ r]
    refine .of (ahead k.toGiven x b) _ ((fixed_map ..).trans (congrArg _ (fixed_sample ..))) ?_ fun y hy => ⟨?_, fun τ d e => ?_, i.same⟩
    · simp only [boxing, with_map, with_sample, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun y => congrArg (fun n => (some y.1, (fixedAt t x y.2, ()), n, boxed new T)) ?_)
      have := l y.2
      show t.used.length - load waits t = t.used.length + 1 - load waits (t.put x.τ (.fixed y.2))
      omega
    · have := l y.2
      show load waits (t.put x.τ (.fixed y.2)) ≤ t.used.length + 1 ∧ t.used.length + 1 ≤ C.tries
      omega
    · by_cases n : τ = x.τ
      · subst n; cases (put_stage t x.τ _).symm.trans e; exact roomy_ahead x b sp good.1 good.2.2 y hy
      · exact i.room τ d ((put_other t n _).symm.trans e)
  · cases e : t.stage τ <;> simp only [Code.serve, e] <;> try exact still _
    next d =>
    have l : 1 ≤ load waits t := by have := le_load waits t τ; rwa [e] at this
    have l' (μ y) : load waits (t.put τ (.opened μ y)) + 1 = load waits t + 0 := by
      have := load_put waits t τ (.opened μ y); rwa [e] at this
    have few : load waits t ≤ t.used.length ∧ t.used.length ≤ C.tries := i.few
    simp only [defer, code_hash]
    rw [yields_digest hash', show down C g new _ (digest ((boxing C k).hash ()) _ _ >>= _) = _ from yields_digest hash _ _ _]
    generalize Proof.Hops.Core.muOf _ _ _ = μ
    have same (d : Try) (o) : seen (merged g) (boxed new (wrote (merged g) T new (points k.toGiven μ W d.gk) o)) =
        seen (merged g) (wrote (merged g) T new (points k.toGiven μ W d.gk) o) := by
      cases new; exacts [i.same.trans (seen_back _ T μ W _ good.2.1).symm, rfl]
    refine .of (d.2.bind fun d => values.map (d, ·)) (fun y =>
      let T' := wrote (merged g) T new (points k.toGiven μ W y.1.gk) y.2
      (some y.1.gk, t.put τ (.opened μ (sure (openedOf k μ W (seen (merged g) T') y.1))), T', ())) ?_ ?_
      fun y _ => i.put τ rfl (same ..) t.freed
    · simp only [fixed_map, fixed_bind, fixed_sample, code_opens C k _ T μ W new good.2.1, PMF.map_bind, PMF.map_comp]; rfl
    · have lt : opened t < C.tries := by unfold opened; omega
      simp only [boxing, with_map, with_bind, down_set C g new (i.room τ d e) μ W d.1 lt, PMF.bind_bind, PMF.bind_map,
        PMF.map_bind, PMF.map_comp, comp_def, down_after, PMF.pure_map]
      refine congrArg _ (funext fun d => congrArg values.bind (funext fun o => congrArg PMF.pure ?_))
      have b : (if new then (boxed new T).put (points k.toGiven μ W d.gk) o else boxed new T) =
          boxed new (wrote (merged g) T new (points k.toGiven μ W d.gk) o) := by cases new <;> rfl
      have n (y) : opened t + 1 = opened (t.put τ (.opened μ y)) := by
        have := l' μ y
        show t.used.length - load waits t + 1 = t.used.length - load waits (t.put τ (.opened μ y))
        omega
      simp only [b, same, proj, ← n]
  · cases e : t.stage τ <;> simp only [Code.serve, e] <;> try exact still _
    split_ifs; swap; · exact still _
    next μ d _ =>
    simp only [defer, code_tells, boxing]
    rw [(((yields_told k hash' d.1 r).map _).map _).fixed, down_of C g new (((yields_told k hash d.1 r).map _).map _), PMF.pure_map]
    have w (y : Option (Fin P4 × Slot Try)) : waits (y.elim .over fun y => .told μ y.2) = 0 := by cases y <;> rfl
    exact .pure _ (congrArg (fun n => (_, n, _)) (opened_put t (w _) (e ▸ rfl) t.freed).symm) (i.put τ (w _) i.same t.freed)
  · cases e : t.stage x.τ <;> simp only [Code.serve, e] <;> try exact still _
    next μ d =>
    simp only [defer, code_closes, code_frees]
    refine .of (fixed (merged g) (digits C k x d.1 ())) _ (by simp only [fixed_map, PMF.map_comp]; rfl) ?_
      fun y _ => i.put x.τ rfl i.same _
    simp only [boxing, with_map, down_quiet C g new _ (calls_digits C k x d.1 ()), PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun y => congrArg (fun n => (_, _, n, _)) (opened_put t rfl (e ▸ rfl) _).symm)
end Graupel.Flat.Signer.Anew
