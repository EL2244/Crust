import RobustTools.Proof.BatchPlan
/-! Programs that make the same draws and calls, with related results, and the order of acts over two related cores. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting)
open Extra
open scoped ENNReal

/-- Both programs draw and call alike, and their results are related. -/
inductive Par {Q α β : Type} {R : Q → Type} (Rel : α → β → Prop) : Prog Q R α → Prog Q R β → Prop
  | ret {a b} : Rel a b → Par Rel (.ret a) (.ret b)
  | draw {γ : Type} (p : PMF γ) {k k'} : (∀ x, Par Rel (k x) (k' x)) → Par Rel (.draw p k) (.draw p k')
  | ask (x : Q) {k k'} : (∀ r, Par Rel (k r) (k' r)) → Par Rel (.ask x k) (.ask x k')

namespace Par
variable {Q Q' α β α' β' σ : Type} {R : Q → Type} {R' : Q' → Type} {Rel : α → β → Prop} {Rel' : α' → β' → Prop}
theorem pure {a b} (h : Rel a b) : Par (R := R) Rel (Pure.pure a) (Pure.pure b) := .ret h
theorem bind {p : Prog Q R α} {q : Prog Q R β} (h : Par Rel p q) {f : α → Prog Q R α'} {g : β → Prog Q R β'}
    (k : ∀ a b, Rel a b → Par Rel' (f a) (g b)) : Par Rel' (p >>= f) (q >>= g) := by
  induction h with
  | ret h => exact k _ _ h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem map {p : Prog Q R α} {q : Prog Q R β} (h : Par Rel p q) {f : α → α'} {g : β → β'} (k : ∀ a b, Rel a b → Rel' (f a) (g b)) :
    Par Rel' (f <$> p) (g <$> q) := h.bind fun a b e => .ret (k a b e)
theorem left {p : Prog Q R α} {q : Prog Q R β} (h : Par Rel p q) {f : α → Prog Q R α'} {Rel' : α' → β → Prop}
    (k : ∀ a b, Rel a b → Par Rel' (f a) (Pure.pure b)) : Par Rel' (p >>= f) q := by
  rw [← bind_pure q]; exact h.bind k
theorem mono {p : Prog Q R α} {q : Prog Q R β} (h : Par Rel p q) {Rel' : α → β → Prop} (k : ∀ a b, Rel a b → Rel' a b) : Par Rel' p q := by
  induction h with
  | ret h => exact .ret (k _ _ h)
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem leaves {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) : Par (fun a b => a = b ∧ P a) p p := by
  induction p with
  | ret a => exact .ret ⟨rfl, h⟩
  | draw l k ih => exact .draw l fun b => ih b (h b)
  | ask x k ih => exact .ask x fun r => ih r (h r)
theorem same (p : Prog Q R α) {f : α → Prog Q R α'} {g : α → Prog Q R β'} (k : ∀ a, Par Rel' (f a) (g a)) : Par Rel' (p >>= f) (p >>= g) :=
  (leaves (SeedEngine.Proof.Game.Ends.triv p)).bind fun a _ e => e.1 ▸ k a
theorem ite {c : Prop} [Decidable c] {p p' : Prog Q R α} {q q' : Prog Q R β} (h : c → Par Rel p q) (h' : ¬ c → Par Rel p' q') :
    Par Rel (if c then p else p') (if c then q else q') := by
  split_ifs with e; exacts [h e, h' e]
theorem mean_eq {p : Prog Q R α} {q : Prog Q R β} (h : Par Rel p q) (host : (x : Q) → σ → PMF (R x × σ)) {φ : α × σ → ℝ≥0∞}
    {ψ : β × σ → ℝ≥0∞} (e : ∀ a b s, Rel a b → φ (a, s) = ψ (b, s)) (s : σ) : mean (lawWith host p s) φ = mean (lawWith host q s) ψ := by
  induction h generalizing s with
  | ret h => simp only [lawWith, mean_pure]; exact e _ _ _ h
  | draw p _ ih => simp only [lawWith, mean_bind, ih]
  | ask x _ ih => simp only [lawWith, mean_bind, ih]
/-- A caller under two hosts, of which the first runs over a further host. -/
theorem serve {Q₀ τ τ' : Type} {R₀ : Q₀ → Type} {K : (x : Q') → σ → Prog Q R (R' x × σ)} {h : (x : Q₀) → τ → Prog Q' R' (R₀ x × τ)}
    {h' : (x : Q₀) → τ' → Prog Q R (R₀ x × τ')} {Rel : τ → σ → τ' → Prop}
    (step : ∀ x t s t', Rel t s t' → Par (fun a b => a.1.1 = b.1 ∧ Rel a.1.2 a.2 b.2) ((h x t).serve K s) (h' x t'))
    (A : Prog Q₀ R₀ α) {t s t'} (e : Rel t s t') : Par (fun a b => a.1.1 = b.1 ∧ Rel a.1.2 a.2 b.2) ((A.serve h t).serve K s) (A.serve h' t') := by
  induction A generalizing t s t' with
  | ret a => exact .ret ⟨rfl, e⟩
  | draw l k ih => exact .draw l fun b => ih b e
  | ask x k ih =>
    show Par _ (((h x t) >>= fun r => (k r.1).serve h r.2).serve K s) (h' x t' >>= fun r => (k r.1).serve h' r.2)
    rw [serve_seq]
    exact (step x t s t' e).bind fun a b e => by rw [← e.1]; exact ih _ e.2
end Par

variable {G : Setting} [G.Chosen] {E : Extra G} {Q Q' σ τ τ' : Type} {R : Q → Type} {R' : Q' → Type}
  {K : (x : Q') → σ → Prog Q R (R' x × σ)} {Rel : τ → σ → τ' → Prop}
/-- A step of a core with a result. -/
abbrev Both₂ (K : (x : Q') → σ → Prog Q R (R' x × σ)) (Rel : τ → σ → τ' → Prop) {α : Type} (p : Prog Q' R' (α × τ)) (s : σ)
    (q : Prog Q R (α × τ')) : Prop := Par (fun a b => a.1.1 = b.1 ∧ Rel a.1.2 a.2 b.2) (p.serve K s) q
/-- Two cores act alike. -/
structure Alike₂ (K : (x : Q') → σ → Prog Q R (R' x × σ)) (Rel : τ → σ → τ' → Prop) (c : E.Core Q' R' τ) (c' : E.Core Q R τ') : Prop where
  fix : ∀ k k' t s t', Rel t s t' → Par (fun a b => Rel a.1 a.2 b) ((c.fix k k' t).serve K s) (c'.fix k k' t')
  draw : ∀ i t s t', Rel t s t' → Both₂ K Rel (c.draw i t) s (c'.draw i t')
  start : ∀ i x y t s t', Rel t s t' → Both₂ K Rel (c.start i x y t) s (c'.start i x y t')
  go : ∀ i n t s t', Rel t s t' → Both₂ K Rel (c.go i n t) s (c'.go i n t')
  reply : ∀ i n e t s t', Rel t s t' → Both₂ K Rel (c.reply i n e t) s (c'.reply i n e t')
  entry : ∀ m i n b u t s t', Rel t s t' → Both₂ K Rel (c.entry m i n b u t) s (c'.entry m i n b u t')
  finish : ∀ i n t s t', Rel t s t' → Par (fun a b => Rel a.1 a.2 b) ((c.finish i n t).serve K s) (c'.finish i n t')
  result : ∀ i n t s t', (c.result i n t).serve K s = (·, s) <$> c'.result i n t'
  shows : ∀ m i n u t s t', Rel t s t' → Both₂ K Rel (c.shows m i n u t) s (c'.shows m i n u t')
  pads : ∀ i r g u t s t', Rel t s t' → c.pads i r g u t = c'.pads i r g u t'

theorem serve_passes {Z α : Type} {V : Z → Type} {h : (z : Z) → Prog Q' R' (V z)} {h' : (z : Z) → Prog Q R (V z)}
    (e : ∀ z s, (h z).serve K s = (·, s) <$> h' z) (p : Prog Z V α) (s : σ) : (p.via h).serve K s = (·, s) <$> p.via h' := by
  rw [serve_via, ← serve_still]
  exact congrArg (fun g => p.serve g s) (funext fun z => funext fun s => e z s)

section Front
variable {X : G.Profile} {hash : (z : G.Hash) → Prog Q' R' (Setting.Hash.Ans G z)} {hash' : E.Hash → Prog Q' R' G.Dg}
  {ask : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)} {ask' : E.Hash → Prog Q R G.Dg} {c : E.Core Q' R' τ} {c' : E.Core Q R τ'}
  (e : ∀ z s, (hash z).serve K s = (·, s) <$> ask z) (e' : ∀ z s, (hash' z).serve K s = (·, s) <$> ask' z) (h : Alike₂ K Rel c c')
/-- Equal memories and related cores. -/
abbrev Over (Rel : τ → σ → τ' → Prop) (a : E.Mem × τ) (s : σ) (b : E.Mem × τ') : Prop := a.1 = b.1 ∧ Rel a.2 s b.2
include e' h

theorem par_commits (m : E.Mem) (i n b u) {t s t'} (r : Rel t s t') :
    Both₂ K (Over Rel) (commits' X hash' c m i n b u t) s (commits' X ask' c' m i n b u t') := by
  unfold commits' Both₂
  rw [serve_ite]
  refine .ite (fun _ => ?_) fun _ => .pure ⟨rfl, rfl, r⟩
  rw [serve_seq]
  refine (h.entry m i n b u t s t' r).bind fun a b k => ?_
  rw [serve_seq, serve_passes fun z s => e' (.inl z) s, bind_map_left, k.1]
  exact .same _ fun _ => .pure ⟨rfl, rfl, k.2⟩

omit h in
theorem serve_latches (strict : Prop) (m : E.Mem) (a) (s : σ) : (latches hash' strict m a).serve K s = (·, s) <$> latches ask' strict m a := by
  simp only [latches, serve_map, serve_passes fun z s => e' (.inr z) s, Functor.map_map]

include e in
theorem par_front (strict : Prop) (x : E.Call) (a : E.Mem × τ) (s : σ) (b : E.Mem × τ') (r : Over Rel a s b) :
    Both₂ K (Over Rel) (front X hash hash' c strict x a) s (front X ask ask' c' strict x b) := by
  obtain ⟨m, t⟩ := a
  obtain ⟨m', t'⟩ := b
  obtain ⟨rfl, r⟩ : m = m' ∧ Rel t s t' := r
  have no : Both₂ K (Over Rel) (pure (Answer.refused, m, t) : Prog Q' R' (E.Answer × E.Mem × τ)) s (pure (.refused, m, t')) :=
    .pure ⟨rfl, rfl, r⟩
  have run (i n) {k : Course G → Prog Q' R' (E.Answer × E.Mem × τ)} {k' : Course G → Prog Q R (E.Answer × E.Mem × τ')}
      (hk : ∀ u, Both₂ K (Over Rel) (k u) s (k' u)) :
      Both₂ K (Over Rel) ((m.runs i n).elim (pure (.refused, m, t)) k) s ((m.runs i n).elim (pure (.refused, m, t')) k') := by
    cases m.runs i n; exacts [no, hk _]
  have cond {p : Prop} [Decidable p] {a a' : Prog Q' R' (E.Answer × E.Mem × τ)} {b b' : Prog Q R (E.Answer × E.Mem × τ')}
      {s : σ} (h₁ : Both₂ K (Over Rel) a s b) (h₂ : Both₂ K (Over Rel) a' s b') :
      Both₂ K (Over Rel) (if p then a else a') s (if p then b else b') := by split_ifs; exacts [h₁, h₂]
  rcases x with (z | z) | x
  · simp only [front, Both₂, serve_map, e, Functor.map_map]
    exact (Par.leaves (SeedEngine.Proof.Game.Ends.triv _)).map fun a b k => ⟨k.1, rfl, r⟩
  · simp only [front, Both₂, serve_map, e', Functor.map_map]
    exact (Par.leaves (SeedEngine.Proof.Game.Ends.triv _)).map fun a b k => ⟨k.1, rfl, r⟩
  cases x with
  | fix k k' => simp only [front, Both₂, serve_map]; exact (h.fix k k' t s t' r).map fun a b k => ⟨rfl, rfl, k⟩
  | draw i => simp only [front, Both₂, serve_map]; exact (h.draw i t s t' r).map fun a b k => ⟨by rw [k.1], rfl, k.2⟩
  | start i x y =>
    simp only [front, Both₂, serve_seq]
    refine (h.start i x y t s t' r).bind fun ⟨⟨o, t₁⟩, s₁⟩ ⟨o', t₁'⟩ ⟨k, k'⟩ => ?_
    obtain rfl : o = o' := k
    rcases o with _ | ⟨n, y, rid⟩
    · exact .pure ⟨rfl, rfl, k'⟩
    · simp only [serve_map]
      exact (par_commits e' h m i n false _ k').map fun a b k => ⟨by rw [k.1], k.2⟩
  | root i n ρ => exact run i n fun u => cond (.pure ⟨rfl, rfl, r⟩) no
  | list i n l =>
    refine run i n fun u => cond ?_ no
    simp only [Both₂, serve_seq, serve_passes fun z s => e' (.inl z) s, bind_map_left]
    refine .same _ fun o => cond (.pure ⟨rfl, rfl, r⟩) (cond (.pure ⟨rfl, rfl, r⟩) (cond ?_ ?_))
    · simp only [Both₂, serve_map, serve_latches e', Functor.map_map]
      exact (Par.leaves (SeedEngine.Proof.Game.Ends.triv _)).map fun a b k => by rw [k.1]; exact ⟨rfl, rfl, r⟩
    · simp only [Both₂, serve_seq, serve_latches e', bind_map_left]
      exact .same _ fun _ => (h.go i n t s t' r).bind fun a b k => .pure ⟨by rw [k.1], rfl, k.2⟩
  | reply i n y =>
    refine run i n fun u => cond (cond (.pure ⟨rfl, rfl, r⟩) ?_) no
    simp only [Both₂, serve_seq]
    refine (h.reply i n y t s t' r).bind fun ⟨⟨o, t₁⟩, s₁⟩ ⟨o', t₁'⟩ ⟨k, k'⟩ => ?_
    obtain rfl : o = o' := k
    rcases o with _ | ⟨v, _ | y⟩
    · exact .pure ⟨rfl, rfl, k'⟩
    · simp only [serve_map]
      exact (par_commits e' h m i n true _ k').map fun a b k => ⟨by rw [k.1], k.2⟩
    · exact .pure ⟨rfl, rfl, k'⟩
  | ready i n pre =>
    refine run i n fun u => cond ?_ no
    simp only [Both₂, serve_seq, serve_latches e', bind_map_left]
    refine .same _ fun o => cond ?_ (.pure ⟨rfl, rfl, r⟩)
    simp only [Both₂, serve_map]
    exact (h.finish i n t s t' r).map fun a b k => ⟨rfl, rfl, k⟩
  | «open» i n =>
    refine run i n fun u => cond ?_ no
    simp only [Both₂, serve_map]
    exact (h.shows m i n u t s t' r).map fun a b k => ⟨by rw [k.1], rfl, k.2⟩
  | pads i n k => exact run i n fun u => cond (.pure ⟨by rw [h.pads _ _ _ _ t s t' r], rfl, r⟩) no
  | entry i n => exact run i n fun u => cond (.pure ⟨rfl, rfl, r⟩) no
  | result i n =>
    simp only [front, Both₂, serve_map, h.result i n t s t', Functor.map_map]
    exact (Par.leaves (SeedEngine.Proof.Game.Ends.triv _)).map fun a b k => ⟨by rw [k.1], rfl, r⟩
end Front

end RobustTools.Proof.Batch
