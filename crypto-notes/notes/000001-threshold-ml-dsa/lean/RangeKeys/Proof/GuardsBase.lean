import Common.Hops.Main
import Common.Tools.Law
import Common.Tools.Calls
import Common.Tools.Coupled
/-! # Two games that take the same steps until two logged calls clash -/
noncomputable section
namespace RangeKeys.Clash
open Common Common.Hop Classical Function
open scoped ENNReal
variable {I Q α β Z σ τ D : Type} {R : Q → Type} {V : Z → Type}

theorem avg_add (p : PMF α) (F F' : α → ℝ≥0∞) : avg p (fun a => F a + F' a) = avg p F + avg p F' := mean_add p F F'
theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} (h1 : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) :
    val h fin p s ≤ 1 := (avg_le_avg fun r _ => h1 r.1 r.2).trans (avg_const _ _).le
theorem one_le_val {h : (x : Q) → σ → PMF (R x × σ)} {fin : α → σ → ℝ≥0∞} {Bad : σ → Prop}
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (h1 : ∀ a s, Bad s → 1 ≤ fin a s) (p : Prog Q R α) {s : σ}
    (hs : Bad s) : 1 ≤ val h fin p s :=
  (avg_const (lawWith h p s) 1).ge.trans (avg_le_avg fun r hr => h1 r.1 r.2 (lawWith_inv stay p hs r hr))
/-- The left host is below the middle one, but for runs in which a third host, which extends the left one, turns bad. -/
theorem val_three {h h' : (x : Q) → σ → PMF (R x × σ)} {k : (x : Q) → σ × τ → PMF (R x × σ × τ)}
    {fin fin' : α → σ → ℝ≥0∞} {fink : α → σ × τ → ℝ≥0∞} (Good : σ → Prop) (Bad : τ → Prop)
    (marg : ∀ x s l, (k x (s, l)).map (fun r => (r.1, r.2.1)) = h x s)
    (good : ∀ x s, Good s → ∀ r ∈ (h x s).support, Good r.2)
    (stay : ∀ x (u : σ × τ), Bad u.2 → ∀ r ∈ (k x u).support, Bad r.2.2)
    (step : ∀ x s l, Good s → h x s = h' x s ∨ ∀ r ∈ (k x (s, l)).support, Bad r.2.2)
    (one : ∀ a s, fin a s ≤ 1) (bad : ∀ a (u : σ × τ), Bad u.2 → 1 ≤ fink a u)
    (last : ∀ a s l, Good s → fin a s ≤ fin' a s + fink a (s, l)) (p : Prog Q R α) :
    ∀ s l, Good s → val h fin p s ≤ val h' fin' p s + val k fink p (s, l) := by
  induction p with
  | ret a => intro s l e; simp only [val_ret]; exact last a s l e
  | draw q c ih => intro s l e; simp only [val_draw]; rw [← avg_add]; exact avg_le_avg fun b _ => ih b s l e
  | ask x c ih =>
    intro s l e
    simp only [val_ask]
    rcases step x s l e with e' | e'
    · rw [← e', ← marg x s l, avg_map, avg_map, ← avg_add]
      refine avg_le_avg fun r hr => ih r.1 r.2.1 r.2.2 (good x s e (r.1, r.2.1) ?_)
      rw [← marg x s l]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩
    · refine le_add_left (((avg_le_avg fun r _ => val_le_one one (c r.1) r.2).trans (avg_const _ _).le).trans ?_)
      exact (avg_const (k x (s, l)) 1).ge.trans
        (avg_le_avg fun r hr => one_le_val (Bad := fun u : σ × τ => Bad u.2) stay bad (c r.1) (e' r hr))

variable (g : (z : Z) → V z) (watch : Z → Bool) (mark : (z : Z) → V z → D)
theorem logged_fst (p : Prog Z V α) (l : Seen V) : (fixed g (p.serve (logger watch) l)).map Prod.fst = fixed g p := by
  induction p generalizing l with
  | ret a => exact PMF.pure_map ..
  | draw q k ih => exact (PMF.map_bind ..).trans (congrArg q.bind (funext fun b => ih b l))
  | ask z k ih => exact ih _ _
theorem logged_grows (p : Prog Z V α) (l : Seen V) : ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, l ⊆ r.2 := by
  induction p generalizing l with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b l r hb
  | ask z k ih =>
    intro r hr
    refine List.Subset.trans ?_ (ih (g z) _ r hr)
    split
    · exact List.subset_cons_self ..
    · exact List.Subset.refl _
variable {mark} in
theorem not_apart_mono {l l' : Seen V} (h : l ⊆ l') (b : ¬ Apart mark l) : ¬ Apart mark l' :=
  fun c => b fun x hx y hy => c x (h hx) y (h hy)
/-- Each run of the program on the table `g` logs two points with one mark. -/
def Hits (p : Prog Z V α) : Prop := ∀ l, ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, ¬ Apart mark r.2
variable {g watch mark}
theorem Hits.map {p : Prog Z V α} (h : Hits g watch mark p) (f : α → β) : Hits g watch mark (f <$> p) := fun l r hr => by
  rw [serve_map, fixed_map] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h l y hy
theorem Hits.seq {p : Prog Z V α} (h : Hits g watch mark p) (f : α → Prog Z V β) : Hits g watch mark (p >>= f) := fun l r hr => by
  rw [serve_seq, fixed_bind] at hr
  obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact not_apart_mono (logged_grows g watch _ _ r hr) (h l y hy)
theorem Hits.of_asked {p : Prog Z V α} (hp : NoDraw p) {z z' : Z} (hz : z ∈ asked g p) (hz' : z' ∈ asked g p) (w : watch z)
    (w' : watch z') (ne : z ≠ z') (e : mark z (g z) = mark z' (g z')) : Hits g watch mark p := fun l r hr => by
  rw [fixed_eval g (noDraw_serve (r := logger watch) hp (fun _ _ _ => trivial) l), PMF.mem_support_pure_iff, eval_logger] at hr
  subst hr
  refine fun c => ne (c ⟨z, g z⟩ ?_ ⟨z', g z'⟩ ?_ e) <;>
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.2 ⟨‹_›, ‹_›⟩))
theorem asked_each {n : ℕ} {f : Fin n → Prog Z V α} {z : Z} (i : Fin n) (h : z ∈ asked g (f i)) : z ∈ asked g (each n f) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [each_succ, asked_bind, asked_bind]
    refine Fin.cases (fun h => List.mem_append_right _ h) (fun j h => ?_) i h
    exact List.mem_append_left _ (List.mem_append_right _ (ih j h))

/-- The game with host `h` is below the game with host `h'`, up to the chance of a clash in the log of `Γ`, which takes the
steps of `h`. -/
theorem until_clash (Γ : Game I R α) [∀ z, Countable (Γ.V z)] (o : Q → Bool) (watch : Γ.Z → Bool) (mark : (z : Γ.Z) → Γ.V z → D)
    (h h' : (x : Q) → Γ.σ → Prog Γ.Z Γ.V (R x × Γ.σ)) (l l' : α → Γ.σ → Prog Γ.Z Γ.V Bool)
    (Good : ((z : Γ.Z) → Γ.V z) → Γ.σ → Prop)
    (first : ∀ g, ∀ y ∈ (fixed g (raise (Γ.first ()))).support, Good g y.2)
    (same : ∀ g x s, fixed g (raise (Γ.host x s)) = fixed g (h x s))
    (good : ∀ g x s, Good g s → ∀ r ∈ (fixed g (h x s)).support, Good g r.2)
    (step : ∀ g x s, Good g s → fixed g (h x s) = fixed g (h' x s) ∨ ¬ o x ∧ Hits g watch mark (raise (Γ.host x s)))
    (last : ∀ g a s, Good g s → fixed g (l a s) true ≤ fixed g (l' a s) true ∨ Hits g watch mark (raise (Γ.last a s)))
    (A : I → Prog Q R α) :
    (lazy Γ.ν (play (raise (Γ.first ())) h l A) (fun _ => none) true).toReal ≤
      (lazy Γ.ν (play (raise (Γ.first ())) h' l' A) (fun _ => none) true).toReal +
        (Γ.logged o watch fun _ _ L => ¬ Apart mark L).chance A := by
  unfold Game.logged
  rw [(fixes _ _ _ _ _ _ _ Γ.ν _ _ _ A).2.1]
  have lift (p p' p'' : Prog Γ.Z Γ.V Bool) (e : ∀ g, fixed g p true ≤ fixed g p' true + fixed g p'' true) :
      (lazy Γ.ν p (fun _ => none) true).toReal ≤
        (lazy Γ.ν p' (fun _ => none) true).toReal + (lazy Γ.ν p'' (fun _ => none) true).toReal := by
    simpa using (fixes _ _ _ _ _ _ _ Γ.ν (raise (Γ.first ())) h l A).2.2 p p' p'' 1 0 (by simp) (by simp) (by simpa using e)
  refine lift _ _ _ fun g => ?_
  rw [(fixes _ _ _ _ _ _ _ Γ.ν _ _ _ A).1, (fixes _ _ _ _ _ _ _ Γ.ν _ _ _ A).1,
    (fixes _ _ _ _ _ _ _ Γ.ν _ _ _ A).1, fixed_map, avg_map, ← logged_fst g watch _ [], avg_map, avg_map, ← avg_add]
  have sure (a : α) (u : Γ.σ × Seen Γ.V) (H : ∀ r ∈ (fixed g ((raise (Γ.last a u.1)).serve (logger watch) u.2)).support,
      ¬ Apart mark r.2) : 1 ≤ fixed g ((fun r => @decide (¬ Apart mark r.2) (propDecidable _)) <$>
        (raise (Γ.last a u.1)).serve (logger watch) u.2) true := by
    rw [fixed_map, map_true]
    exact (avg_const _ 1).ge.trans (avg_le_avg fun r hr => by simp [indB, H r hr])
  refine avg_le_avg fun y hy => ?_
  simp only [Function.comp_apply]
  refine val_three (fin := fun a s => fixed g (l a s) true) (Good g) (fun L => ¬ Apart mark L) (fun x s L => ?_) (good g) (fun x u b r hr => ?_)
    (fun x s L e => ?_) (fun a s => PMF.coe_le_one _ _) (fun a u b => sure a u fun r hr => ?_) (fun a s L e => ?_) _ _ _ ?_
  · rw [← same]; dsimp only; split
    · rw [fixed_map, PMF.map_comp]; exact PMF.map_id _
    · rw [fixed_map, PMF.map_comp]; exact logged_fst g watch _ L
  · split at hr
    · rw [fixed_map] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact b
    · rw [fixed_map] at hr; obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact not_apart_mono (logged_grows g watch _ _ y hy) b
  · refine (step g x s e).imp_right fun c r hr => ?_
    dsimp only at hr; rw [if_neg c.1, fixed_map] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact c.2 L y hy
  · exact not_apart_mono (logged_grows g watch _ _ r hr) b
  · exact (last g a s e).elim (fun c => c.trans le_self_add) fun c =>
      le_add_left ((PMF.coe_le_one _ _).trans (sure a (s, L) (c L)))
  · exact first g y.1 (by rw [← logged_fst g watch _ []]; exact (PMF.mem_support_map_iff ..).2 ⟨y, hy, rfl⟩)

/-! ## Programs served on a fixed table -/
variable {Q' : Type} {R' : Q' → Type}
theorem fixed_serve_congr {k k' : (x : Q) → σ → Prog Z V (R x × σ)} (e : ∀ x s, fixed g (k x s) = fixed g (k' x s))
    (p : Prog Q R α) (s : σ) : fixed g (p.serve k s) = fixed g (p.serve k' s) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, fixed_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, fixed_bind, ih, e]
theorem serve_unmarked {c : Q → Bool} {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (e : ∀ x, c x = false → k x = k' x)
    {p : Prog Q R α} (hp : p.Calls c 0) (s : σ) : p.serve k s = p.serve k' s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hp b) s)
  | ask x f ih =>
    have c0 : c x = false := by have := hp.1; cases h : c x <;> simp_all
    rw [Prog.serve, Prog.serve, e x c0]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using hp.2 r.1) r.2)
theorem serve_each_still {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {n : ℕ} {f : Fin n → Prog Q R α} {t : Fin n → Prog Q' R' α}
    {s : σ} (e : ∀ i, (f i).serve k s = (·, s) <$> t i) : (each n f).serve k s = (·, s) <$> each n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [each_succ, serve_seq, e, bind_map_left, ih (f := fun i => f i.succ) (t := fun i => t i.succ) fun i => e _,
      serve_pure, _root_.map_bind]
    rfl
/-- Each result meets `P` on the paths whose answers meet `ok`. -/
def On (ok : (x : Q) → R x → Prop) (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, On ok P (k b)
  | .ask x k => ∀ r, ok x r → On ok P (k r)
variable {ok : (x : Q) → R x → Prop}
theorem On.seq {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : On ok P p)
    (hf : ∀ a, P a → On ok P' (f a)) : On ok P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask _ k ih => exact fun b c => ih b (hp b c)
theorem On.of_leaves {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) : On ok P p := by
  induction p with
  | ret a => exact hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask _ k ih => exact fun b _ => ih b (hp b)
theorem On.any {P' : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (hf : ∀ a, On ok P' (f a)) : On ok P' (p >>= f) :=
  (On.of_leaves (leaves_true p)).seq fun a _ => hf a
theorem On.call (x : Q) : On ok (ok x) (call x : Prog Q R (R x)) := fun _ c => c
theorem On.each {n : ℕ} {f : Fin n → Prog Q R α} {P : Fin n → α → Prop} (h : ∀ i, On ok (P i) (f i)) :
    On ok (fun v => ∀ i, P i (v i)) (each n f) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih => exact (h 0).seq fun a ha => (ih fun i => h i.succ).seq fun v hv => fun i => Fin.cases ha hv i
theorem On.via {ok' : (y : Q') → R' y → Prop} {P : α → Prop} {p : Prog Q R α} (hp : On ok P p) {k : (x : Q) → Prog Q' R' (R x)}
    (hk : ∀ x, On ok' (ok x) (k x)) : On ok' P (p.via k) := by
  induction p with
  | ret a => exact hp
  | draw _ f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact (hk x).seq fun r c => ih r (hp r c)
theorem On.and {P P' : α → Prop} {p : Prog Q R α} (h : On ok P p) (h' : On ok P' p) : On ok (fun a => P a ∧ P' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw _ k ih => exact fun b => ih b (h b) (h' b)
  | ask _ k ih => exact fun b c => ih b (h b c) (h' b c)
theorem On.fixed {P : α → Prop} {p : Prog Q R α} (hp : On ok P p) {k : (x : Q) → σ → Prog Z V (R x × σ)}
    (hk : ∀ x s, ∀ r ∈ (fixed g (k x s)).support, ok x r.1) (s : σ) : ∀ r ∈ (fixed g (p.serve k s)).support, P r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact hp
  | draw l f ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hp b) s r hb
  | ask x f ih =>
    intro r hr
    rw [Prog.serve, ← bind_eq, fixed_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih y.1 (hp y.1 (hk x s y hy)) y.2 r hr
/-- A count with a cost for each call passes through a host. -/
theorem calls_of_spent {c : Q → ℕ} {o' : Q' → Bool} {k : (x : Q) → σ → Prog Q' R' (R x × σ)} (hk : ∀ x s, (k x s).Calls o' (c x))
    {p : Prog Q R α} {n : ℕ} (hp : p.Spent c n) (s : σ) : (p.serve k s).Calls o' n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw l f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Prog.Calls.bind_le (hk x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
end RangeKeys.Clash
