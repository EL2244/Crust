import Rime.Proof.Recorded.Base
open Common.Hop Rime.Recorded
noncomputable section
namespace Rime.Mldsa87.Streamed
open Classical Function Common
open scoped ENNReal
variable {I Q Q' Z Z' α β γ δ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
theorem avg_plus (p : PMF β) (f f' : β → ℝ≥0∞) : avg p (fun b => f b + f' b) = avg p f + avg p f' := by
  unfold avg; simp only [mul_add]; exact ENNReal.tsum_add
theorem avg_then (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_at_most (p : PMF β) {f : β → ℝ≥0∞} (h : ∀ b, f b ≤ 1) : avg p f ≤ 1 :=
  (avg_le_avg fun b _ => h b).trans (avg_const ..).le
theorem avg_at_least {p : PMF β} {f : β → ℝ≥0∞} (h : ∀ b ∈ p.support, 1 ≤ f b) : 1 ≤ avg p f :=
  (avg_const p 1).ge.trans (avg_le_avg h)
variable (watch : Z → Bool) (rare : (z : Z) → Set (V z)) (g : (z : Z) → V z)
def Hit (l : Seen V) : Prop := ∃ a ∈ l, a.2 ∈ rare a.1
theorem log_keeps (p : Prog Z V α) (l : Seen V) : ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, l ⊆ r.2 := by
  induction p generalizing l with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact fun _ h => h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b l a hb
  | ask x k ih =>
    intro r hr y hy
    refine ih (g x) (if watch x then ⟨x, g x⟩ :: l else l) r hr ?_
    split_ifs
    · exact List.mem_cons_of_mem _ hy
    · exact hy
theorem log_drops (p : Prog Z V α) (l : Seen V) (F : α → ℝ≥0∞) :
    avg (fixed g (p.serve (logger watch) l)) (fun r => F r.1) = avg (fixed g p) F := by
  induction p generalizing l with
  | ret a => exact (avg_pure ..).trans (avg_pure ..).symm
  | draw q k ih => exact (avg_then ..).trans ((congrArg _ (funext fun b => ih b l)).trans (avg_then ..).symm)
  | ask x k ih => exact ih _ _
def Tracks (p : Prog Z V α) (q : PMF β) (m : α → β) : Prop := ∀ (F : α → ℝ≥0∞) (F₁ : β → ℝ≥0∞) (F₂ : α × Seen V → ℝ≥0∞) l,
  (∀ a, F a ≤ 1) → (∀ a l, F a ≤ F₁ (m a) + F₂ (a, l)) → (∀ a l, Hit rare l → 1 ≤ F₂ (a, l)) →
  avg (fixed g p) F ≤ avg q F₁ + avg (fixed g (p.serve (logger watch) l)) F₂
variable {watch rare g}
theorem tracks_same {p : Prog Z V α} {q : PMF β} {m : α → β} (e : (fixed g p).map m = q) : Tracks watch rare g p q m := by
  intro F F₁ F₂ l _ keep _
  rw [← e, avg_map, ← log_drops watch g p l, ← log_drops watch g p l, ← avg_plus]
  exact avg_le_avg fun r _ => keep r.1 r.2
theorem tracks_hit {p : Prog Z V α} {q : PMF β} {m : α → β}
    (h : ∀ l, ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, Hit rare r.2) : Tracks watch rare g p q m :=
  fun _ _ _ l one _ hit => (avg_at_most _ one).trans ((avg_at_least fun r hr => hit r.1 r.2 (h l r hr)).trans le_add_self)
theorem tracks_bind {p : Prog Z V α} {q : PMF β} {m : α → β} {f : α → Prog Z V γ} {q' : β → PMF δ} {m' : γ → δ}
    (h : Tracks watch rare g p q m) (h' : ∀ a, Tracks watch rare g (f a) (q' (m a)) m') :
    Tracks watch rare g (p >>= f) (q.bind q') m' := by
  intro F F₁ F₂ l one keep hit
  have sb : (p >>= f).serve (logger watch) l = p.serve (logger watch) l >>= fun r => (f r.1).serve (logger watch) r.2 :=
    Law.serve_bind ..
  rw [sb, fixed_bind, fixed_bind, avg_then, avg_then, avg_then]
  exact h _ _ (fun r => avg (fixed g ((f r.1).serve (logger watch) r.2)) F₂) l (fun a => avg_at_most _ one)
    (fun a l => h' a F F₁ F₂ l one keep hit) fun a l ⟨y, hy, e⟩ =>
      avg_at_least fun r hr => hit r.1 r.2 ⟨y, log_keeps watch g _ l r hr hy, e⟩
theorem tracks_map {p : Prog Z V α} {q : PMF β} {m : α → β} {f : α → γ} {f' : β → δ} {m' : γ → δ}
    (h : Tracks watch rare g p q m) (e : ∀ a, m' (f a) = f' (m a)) : Tracks watch rare g (f <$> p) (q.map f') m' :=
  tracks_bind (f := fun a => pure (f a)) (q' := fun b => .pure (f' b)) h fun a =>
    tracks_same ((PMF.pure_map ..).trans (congrArg _ (e a)))
theorem tracks_via {r : (x : Q') → Prog Z V (R' x)} {t : (x : Q') → R' x}
    (h : ∀ x, Tracks watch rare g (r x) (.pure (t x)) id) (p : Prog Q' R' α) : Tracks watch rare g (p.via r) (fixed t p) id := by
  induction p with
  | ret a => exact tracks_same (PMF.map_id _)
  | draw q k ih =>
    intro F F₁ F₂ l one keep hit
    show avg (q.bind _) F ≤ avg (q.bind _) F₁ + avg (q.bind _) F₂
    simp only [avg_then, ← avg_plus]
    exact avg_le_avg fun b _ => ih b F F₁ F₂ l one keep hit
  | ask x k ih =>
    have := tracks_bind (q' := fun a => fixed t (k a)) (h x) ih
    rwa [PMF.pure_bind] at this

variable (o : Q → Bool) (watch rare)
def noting (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ × Seen V) : Prog Z V (R x × σ × Seen V) :=
  if o x then (fun r => (r.1, r.2, s.2)) <$> h x s.1 else (fun r => (r.1.1, r.1.2, r.2)) <$> (h x s.1).serve (logger watch) s.2
def rareEnd (l : α → σ → Prog Z V Bool) (a : α) (s : σ × Seen V) : Prog Z V Bool :=
  (fun r => decide (Hit rare r.2)) <$> (l a s.1).serve (logger watch) s.2
theorem logged_on (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) : (Game.on ν f h l).logged o watch (fun _ _ m => Hit rare m) =
      Game.on ν ((fun r => (r.1.1, r.1.2, r.2)) <$> f.serve (logger watch) []) (noting watch o h) (rareEnd watch rare l) := by
  unfold Game.logged noting rareEnd
  simp only [Game.on, raise_lower]
  rfl
variable {o watch rare} {h : (x : Q) → σ → Prog Z V (R x × σ)} {l : α → σ → Prog Z V Bool}
theorem hit_val (p : Prog Q R α) : ∀ s : σ × Seen V, Hit rare s.2 →
    1 ≤ val (fun x s => fixed g (noting watch o h x s)) (fun a s => fixed g (rareEnd watch rare l a s) true) p s := by
  induction p with
  | ret a =>
    rintro s ⟨y, hy, e⟩
    rw [val_ret, rareEnd, fixed_map, map_true]
    exact avg_at_least fun r hr => by simp [indB, show Hit rare r.2 from ⟨y, log_keeps watch g _ _ r hr hy, e⟩]
  | draw q k ih => intro s d; rw [val_draw]; exact avg_at_least fun b _ => ih b s d
  | ask x k ih =>
    rintro s ⟨y, hy, e⟩
    rw [val_ask]
    refine avg_at_least fun r hr => ih r.1 r.2 ?_
    unfold noting at hr
    split_ifs at hr <;> rw [fixed_map] at hr <;> obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · exact ⟨y, hy, e⟩
    · exact ⟨y, log_keeps watch g _ _ u hu hy, e⟩
theorem val_tracks {h' : (x : Q) → τ → PMF (R x × τ)} {l' : α → τ → PMF Bool} (φ : σ → τ)
    (ora : ∀ x s, o x → (fixed g (h x s)).map (fun r => (r.1, φ r.2)) = h' x (φ s))
    (host : ∀ x s, ¬ o x → Tracks watch rare g (h x s) (h' x (φ s)) fun r => (r.1, φ r.2))
    (last : ∀ a s, Tracks watch rare g (l a s) (l' a (φ s)) id) (p : Prog Q R α) : ∀ s m,
    val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) p s ≤ val h' (fun a t => l' a t true) p (φ s) +
      val (fun x s => fixed g (noting watch o h x s)) (fun a s => fixed g (rareEnd watch rare l a s) true) p (s, m) := by
  induction p with
  | ret a =>
    intro s m
    have := last a s indB indB (fun r => indB (decide (Hit rare r.2))) m (fun b => by cases b <;> simp [indB])
      (fun _ _ => le_self_add) fun _ m d => by simp [indB, d]
    rw [avg_true, avg_true] at this
    rw [val_ret, val_ret, val_ret, rareEnd, fixed_map, map_true]
    exact this
  | draw q k ih => intro s m; simp only [val_draw, ← avg_plus]; exact avg_le_avg fun b _ => ih b s m
  | ask x k ih =>
    intro s m
    simp only [val_ask]
    by_cases c : o x
    · rw [← ora x s c, noting, if_pos c, fixed_map, avg_map, avg_map, ← avg_plus]
      exact avg_le_avg fun r _ => ih r.1 r.2 m
    · rw [noting, if_neg c, fixed_map, avg_map]
      exact host x s c _ _ _ m (fun _ => avg_at_most _ fun _ => PMF.coe_le_one ..) (fun r m => ih r.1 r.2 m)
        fun r m d => hit_val _ (r.2, m) d
theorem play_at (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (l : α → σ → Prog Z V Bool)
    (A : I → Prog Q R α) : fixed g (play f h l A) true =
      avg (fixed g f) fun y => val (fun x s => fixed g (h x s)) (fun a s => fixed g (l a s) true) (A y.1) y.2 := by
  rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
theorem until_le [∀ z, Countable (V' z)] {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} (r : (z : Z) → Prog Z' V' (V z))
    (still : ∀ z, NoDraw (r z)) (keep : ∀ p : Prog Z V Bool, lazy ν' (p.via r) (fun _ => none) = lazy ν p fun _ => none)
    {f : Prog Z V (I × σ)} {f' : Prog Z' V' (I × τ)} {h' : (x : Q) → τ → Prog Z' V' (R x × τ)} {l' : α → τ → Prog Z' V' Bool}
    (φ : σ → τ) (first : ∀ t, (fixed (fun z => Hop.eval t (r z)) f).map (fun y => (y.1, φ y.2)) = fixed t f')
    (ora : ∀ t x s, o x → (fixed (fun z => Hop.eval t (r z)) (h x s)).map (fun r => (r.1, φ r.2)) = fixed t (h' x (φ s)))
    (host : ∀ t x s, ¬ o x → Tracks watch rare (fun z => Hop.eval t (r z)) (h x s) (fixed t (h' x (φ s))) fun r => (r.1, φ r.2))
    (last : ∀ t a s, fixed (fun z => Hop.eval t (r z)) (l a s) = fixed t (l' a (φ s))) (A : I → Prog Q R α) :
    (Game.on ν f h l).chance A ≤ (Game.on ν' f' h' l').chance A +
      ((Game.on ν f h l).logged o watch fun _ _ m => Hit rare m).chance A := by
  rw [logged_on, chance_on, chance_on, chance_on, ← keep, ← keep,
    ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le ν' _ _ _ 1 0 fun t => ?_).trans (by rw [one_mul, add_zero])
  rw [one_mul, add_zero, fixed_via still, fixed_via still, play_at, play_at, play_at, fixed_map, avg_map]
  exact tracks_same (first t) _ _ _ [] (fun _ => avg_at_most _ fun _ => PMF.coe_le_one ..)
    (fun y m => val_tracks φ (ora t) (host t) (fun a s => tracks_same ((PMF.map_id _).trans (last t a s))) _ y.2 m)
    fun y m d => hit_val _ (y.2, m) d
end Rime.Mldsa87.Streamed
