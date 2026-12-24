import Refine.GyreHelpedBatch.Proof.Play.Hashed.Plan
/-! # Paths of the game between -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α β σ : Type} {u : (s : Spot c) → s.V} {τ : Bool} {t t' t'' : Trace c}

theorem runs_bind {p : Reads c α} {f : α → Reads c β} {b} : Runs u τ (p >>= f) b ↔ ∃ a, Runs u τ p a ∧ Runs u τ (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩
  | draw l k ih => exact ⟨fun ⟨v, h⟩ => let ⟨a, h1, h2⟩ := (ih v).1 h; ⟨a, ⟨v, h1⟩, h2⟩, fun ⟨a, ⟨v, h1⟩, h2⟩ => ⟨v, (ih v).2 ⟨a, h1, h2⟩⟩⟩
  | ask x k ih => exact ⟨fun ⟨v, e, h⟩ => let ⟨a, h1, h2⟩ := (ih v).1 h; ⟨a, ⟨v, e, h1⟩, h2⟩,
      fun ⟨a, ⟨v, e, h1⟩, h2⟩ => ⟨v, e, (ih v).2 ⟨a, h1, h2⟩⟩⟩
theorem Runs.loose {p : Reads c α} {a} (h : Runs u τ p a) : Runs u false p a := by
  induction p with
  | ret b => exact h
  | draw l k ih => exact let ⟨v, h⟩ := h; ⟨v, ih v h⟩
  | ask x k ih => exact let ⟨v, e, h⟩ := h; ⟨v, fun g => e (g.imp_right nofun), ih v h⟩
/-- The program can lead from the trace `t` to `t'` and give `a`. -/
def Go (u : (s : Spot c) → s.V) (τ : Bool) (p : Traced c α) (t : Trace c) (a : α) (t' : Trace c) : Prop := Runs u τ (p t) (a, t')
theorem go_pure {a b : α} : Go u τ (pure a) t b t' ↔ a = b ∧ t = t' := by show (a, t) = (b, t') ↔ _; simp
theorem go_bind {p : Traced c α} {f : α → Traced c β} {b} : Go u τ (p >>= f) t b t'' ↔ ∃ a t', Go u τ p t a t' ∧ Go u τ (f a) t' b t'' :=
  (runs_bind (p := p t) (f := fun y => f y.1 y.2)).trans ⟨fun ⟨⟨a, s⟩, h⟩ => ⟨a, s, h⟩, fun ⟨a, s, h⟩ => ⟨(a, s), h⟩⟩
theorem go_map {p : Traced c α} {f : α → β} {b} : Go u τ (f <$> p) t b t' ↔ ∃ a, Go u τ p t a t' ∧ f a = b :=
  (runs_bind (p := p t) (f := fun y => pure (f y.1, y.2))).trans
    ⟨fun ⟨⟨a, s⟩, h, e⟩ => by cases e; exact ⟨a, h, rfl⟩, fun ⟨a, h, e⟩ => ⟨(a, t'), h, e ▸ rfl⟩⟩
/-- The trace after a read and after a fresh value. -/
def Trace.used (u : (s : Spot c) → s.V) (t : Trace c) (s : Spot c) : Trace c :=
  { t with read := s :: t.read, named := t.named ++ s.parts ++ (s.value (u s)).toList, twice := t.twice ∨ s ∈ t.fresh ∨ t.astray s,
           bad := t.bad ∨ (s ∉ t.read ∧ ∃ d ∈ s.value (u s), d ∈ t.named ++ s.parts) }
def Trace.taken (t : Trace c) (s : Spot c) : Trace c :=
  { t with fresh := s :: t.fresh, twice := t.twice ∨ s ∈ t.fresh ∨ s ∈ t.read ∨ t.astray s }
theorem go_use {s : Spot c} {v} : Go u τ (use s) t v t' ↔ v = u s ∧ t' = t.used u s :=
  ⟨fun ⟨_, e, h⟩ => by obtain rfl := e (.inl rfl); cases h; exact ⟨rfl, rfl⟩, fun ⟨e, e'⟩ => ⟨u s, fun _ => rfl, by subst e e'; rfl⟩⟩
theorem go_fresh {s : Spot c} {v} : Go u τ (fresh s) t v t' ↔ (τ → v = u s) ∧ t' = t.taken s :=
  ⟨fun ⟨_, e, h⟩ => by cases h; exact ⟨fun g => e (.inr g), rfl⟩, fun ⟨e, e'⟩ => ⟨v, fun g => e (g.resolve_left nofun), by subst e'; rfl⟩⟩
theorem go_draw {l : PMF α} {v} : Go u τ (draw l) t v t' ↔ t = t' :=
  ⟨fun ⟨_, h⟩ => by cases h; rfl, fun e => ⟨v, by subst e; rfl⟩⟩
theorem go_flag {P : Trace c → Prop} {v} : Go u τ (flag P) t v t' ↔ t' = { t with bad := t.bad ∨ P t } :=
  ⟨fun h => by cases h; rfl, fun e => by subst e; rfl⟩
theorem go_note {l : List Bytes} {v} : Go u τ (note l : Traced c Unit) t v t' ↔ t' = { t with named := t.named ++ l } :=
  ⟨fun h => by cases h; rfl, fun e => by subst e; rfl⟩
theorem go_ite {P : Prop} [Decidable P] {p q : Traced c α} {a} : Go u τ (if P then p else q) t a t' ↔
    (P ∧ Go u τ p t a t') ∨ (¬ P ∧ Go u τ q t a t') := by split_ifs with h <;> simp [h]

/-! ## A host in `Traced` -/
section Serve
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Traced c (R x × σ)} {s s' : σ}
theorem serveT_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    serveT h (p >>= f) s = serveT h p s >>= fun r => serveT h (f r.1) r.2 := by
  induction p generalizing s with
  | ret a => exact (pure_bind (m := StateT (Trace c) (Reads c)) (a, s) fun r => serveT h (f r.1) r.2).symm
  | draw l k ih =>
    exact (congrArg (draw l >>= ·) (funext fun b => ih b s)).trans (bind_assoc (m := StateT (Trace c) (Reads c)) (draw l) _ _).symm
  | ask x k ih =>
    exact (congrArg (h x s >>= ·) (funext fun r => ih r.1 r.2)).trans (bind_assoc (m := StateT (Trace c) (Reads c)) (h x s) _ _).symm
theorem serves_pure {a b : α} : Go u τ (serveT h (pure a) s) t (b, s') t' ↔ a = b ∧ s = s' ∧ t = t' :=
  go_pure.trans (by simp [and_assoc])
theorem serves_bind {p : Prog Q R α} {f : α → Prog Q R β} {b} : Go u τ (serveT h (p >>= f) s) t (b, s') t'' ↔
    ∃ a s₁ t', Go u τ (serveT h p s) t (a, s₁) t' ∧ Go u τ (serveT h (f a) s₁) t' (b, s') t'' := by
  rw [serveT_bind, go_bind]; exact ⟨fun ⟨⟨a, s₁⟩, h⟩ => ⟨a, s₁, h⟩, fun ⟨a, s₁, h⟩ => ⟨(a, s₁), h⟩⟩
theorem serves_map {p : Prog Q R α} {f : α → β} {b} : Go u τ (serveT h (f <$> p) s) t (b, s') t' ↔
    ∃ a, Go u τ (serveT h p s) t (a, s') t' ∧ f a = b :=
  (serves_bind (f := fun a => pure (f a))).trans ⟨fun ⟨a, _, _, g, e⟩ => by obtain ⟨e', rfl, rfl⟩ := serves_pure.1 e; exact ⟨a, g, e'⟩,
    fun ⟨a, g, e⟩ => ⟨a, _, _, g, serves_pure.2 ⟨e, rfl, rfl⟩⟩⟩
theorem serves_call {x : Q} {v} : Go u τ (serveT h (call x) s) t (v, s') t' ↔ Go u τ (h x s) t (v, s') t' :=
  go_bind.trans ⟨fun ⟨⟨a, s₁⟩, _, g, e⟩ => by obtain ⟨rfl, rfl, rfl⟩ := serves_pure.1 e; exact g,
    fun g => ⟨_, _, g, serves_pure.2 ⟨rfl, rfl, rfl⟩⟩⟩
theorem serves_ask {x : Q} {k : R x → Prog Q R α} {a} : Go u τ (serveT h (.ask x k) s) t (a, s') t'' ↔
    ∃ v s₁ t', Go u τ (h x s) t (v, s₁) t' ∧ Go u τ (serveT h (k v) s₁) t' (a, s') t'' :=
  go_bind.trans ⟨fun ⟨⟨a, s₁⟩, h⟩ => ⟨a, s₁, h⟩, fun ⟨a, s₁, h⟩ => ⟨(a, s₁), h⟩⟩
theorem serves_draw {γ : Type} {l : PMF γ} {k : γ → Prog Q R α} {a} : Go u τ (serveT h (.draw l k) s) t (a, s') t' ↔
    ∃ v, Go u τ (serveT h (k v) s) t (a, s') t' :=
  go_bind.trans ⟨fun ⟨v, _, g, e⟩ => ⟨v, go_draw.1 g ▸ e⟩, fun ⟨v, e⟩ => ⟨v, t, go_draw.2 rfl, e⟩⟩
theorem serveT_via (g : (x : Q') → Prog Q R (R' x)) (p : Prog Q' R' α) (s : σ) :
    serveT h (p.via g) s = serveT (fun x s => serveT h (g x) s) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (draw l >>= ·) (funext fun b => ih b s)
  | ask x k ih => exact (serveT_bind (g x) _ s).trans (congrArg (serveT h (g x) s >>= ·) (funext fun r => ih r.1 r.2))
/-- What each answer keeps, a run keeps. -/
theorem serves_keep (I : σ → Trace c → Prop) (keep : ∀ x s t v s' t', I s t → Go u τ (h x s) t (v, s') t' → I s' t')
    {p : Prog Q R α} {a} (i : I s t) (g : Go u τ (serveT h p s) t (a, s') t') : I s' t' := by
  induction p generalizing s t with
  | ret b => obtain ⟨-, rfl, rfl⟩ := serves_pure.1 g; exact i
  | draw l k ih => obtain ⟨v, g⟩ := serves_draw.1 g; exact ih v i g
  | ask x k ih => obtain ⟨v, s₁, t₁, g1, g2⟩ := serves_ask.1 g; exact ih v (keep _ _ _ _ _ _ i g1) g2
end Serve

/-! ## Traces grow -/
structure Grows (t t' : Trace c) : Prop where
  read : t.read <:+ t'.read
  fresh : t.fresh <:+ t'.fresh
  named : t.named <+: t'.named
  bad : t.bad → t'.bad
  twice : t.twice → t'.twice
theorem Grows.refl (t : Trace c) : Grows t t := ⟨List.suffix_rfl, List.suffix_rfl, List.prefix_rfl, id, id⟩
theorem Grows.trans (h : Grows t t') (h' : Grows t' t'') : Grows t t'' :=
  ⟨h.read.trans h'.read, h.fresh.trans h'.fresh, h.named.trans h'.named, h'.bad ∘ h.bad, h'.twice ∘ h.twice⟩
theorem grows_used (s) : Grows t (t.used u s) :=
  ⟨List.suffix_cons _ _, List.suffix_rfl, by simp [Trace.used, List.append_assoc], .inl, .inl⟩
theorem grows_taken (s) : Grows t (t.taken s) := ⟨List.suffix_rfl, List.suffix_cons _ _, List.prefix_rfl, id, .inl⟩
/-- A relation between traces that each primitive step keeps holds along each path of the program. -/
def Keeps (u : (s : Spot c) → s.V) (τ : Bool) (K : Trace c → Trace c → Prop) (p : Traced c α) : Prop := ∀ t a t', Go u τ p t a t' → K t t'
/-- Relations that reads, fresh values, flags and notes keep. -/
structure Steady (u : (s : Spot c) → s.V) (K : Trace c → Trace c → Prop) : Prop where
  refl : ∀ t, K t t
  trans : ∀ {a b d}, K a b → K b d → K a d
  used : ∀ t s, K t (t.used u s)
  taken : ∀ t s, K t (t.taken s)
  bad : ∀ (t : Trace c) P, K t { t with bad := t.bad ∨ P }
  named : ∀ (t : Trace c) l, K t { t with named := t.named ++ l }
  twice : ∀ t : Trace c, K t { t with twice := True }
theorem steady_grows : Steady u Grows := ⟨.refl, .trans, fun _ _ => grows_used _, fun _ _ => grows_taken _,
  fun _ _ => ⟨List.suffix_rfl, List.suffix_rfl, List.prefix_rfl, .inl, id⟩,
  fun _ _ => ⟨List.suffix_rfl, List.suffix_rfl, List.prefix_append _ _, id, id⟩,
  fun _ => ⟨List.suffix_rfl, List.suffix_rfl, List.prefix_rfl, id, fun _ => trivial⟩⟩
namespace Steady
variable {K : Trace c → Trace c → Prop} (S : Steady u K)
include S
theorem pure (a : α) : Keeps u τ K (Pure.pure a) := fun _ _ _ g => (go_pure.1 g).2 ▸ S.refl _
theorem bind {p : Traced c α} {f : α → Traced c β} (h : Keeps u τ K p) (h' : ∀ a, Keeps u τ K (f a)) : Keeps u τ K (p >>= f) :=
  fun _ _ _ g => let ⟨a, _, g1, g2⟩ := go_bind.1 g; S.trans (h _ _ _ g1) (h' a _ _ _ g2)
omit S in
theorem map {p : Traced c α} {f : α → β} (h : Keeps u τ K p) : Keeps u τ K (f <$> p) := fun _ _ _ g => let ⟨_, g, _⟩ := go_map.1 g; h _ _ _ g
theorem use (s) : Keeps u τ K (use s) := fun _ _ _ g => (go_use.1 g).2 ▸ S.used _ _
theorem fresh (s) : Keeps u τ K (fresh s) := fun _ _ _ g => (go_fresh.1 g).2 ▸ S.taken _ _
theorem draw (l : PMF α) : Keeps u τ K (draw l) := fun _ _ _ g => go_draw.1 g ▸ S.refl _
theorem flag (P) : Keeps u τ K (flag P) := fun _ _ _ g => go_flag.1 g ▸ S.bad _ _
theorem note (l) : Keeps u τ K (note l) := fun _ _ _ g => go_note.1 g ▸ S.named _ _
omit S in
theorem ite {P : Prop} [Decidable P] {p q : Traced c α} (h : Keeps u τ K p) (h' : Keeps u τ K q) : Keeps u τ K (if P then p else q) := by
  split_ifs <;> assumption
theorem serve {Q : Type} {R : Q → Type} {h : (x : Q) → σ → Traced c (R x × σ)} (hh : ∀ x s, Keeps u τ K (h x s)) (p : Prog Q R α) (s : σ) :
    Keeps u τ K (serveT h p s) := fun t a t' g =>
  serves_keep (a := a.1) (s' := a.2) (fun _ x => K t x) (fun x s _ _ _ _ i g => S.trans i (hh x s _ _ _ g)) (S.refl t) g
theorem each {n : ℕ} {f : Fin n → Traced c α} (h : ∀ i, Keeps u τ K (f i)) : Keeps u τ K (each n f) := by
  induction n with
  | zero => exact S.pure _
  | succ n ih => exact S.bind (h 0) fun _ => S.bind (ih fun i => h _) fun _ => S.pure _
theorem foldlM {ι : Type} {f : σ → ι → Traced c σ} (h : ∀ s i, Keeps u τ K (f s i)) (l : List ι) (s : σ) : Keeps u τ K (l.foldlM f s) := by
  induction l generalizing s with
  | nil => exact S.pure _
  | cons i l ih => exact S.bind (h s i) fun s' => ih s'
theorem mapM {ι : Type} {f : ι → Traced c α} (h : ∀ i, Keeps u τ K (f i)) (l : List ι) : Keeps u τ K (l.mapM f) := by
  induction l with
  | nil => exact S.pure _
  | cons i l ih => rw [List.mapM_cons (m := StateT (Trace c) (Reads c))]; exact S.bind (h i) fun _ => S.bind ih fun _ => S.pure _
theorem own (x) : Keeps u τ K (own x) := by
  rcases x with (z | z | z) | x
  · exact S.use _
  · exact S.use _
  · exact S.bind (S.use _) fun _ => map (S.use _)
  · exact S.use _
theorem hidden (r z) : Keeps u τ K (hidden r z) := by cases r; exacts [S.draw _, S.fresh _]
theorem frontAt (n z) : Keeps u τ K (frontAt n z) := by unfold Hashed.frontAt; split_ifs; exacts [map (S.fresh _), S.draw _]
theorem pairsAt {Γ : Type} [Fintype Γ] [Nonempty Γ] (r P d) (f : Stream → Γ) : Keeps u τ K (pairsAt r P d f) :=
  S.each fun _ => S.each fun _ => ite (map (S.hidden _ _)) (S.draw _)
theorem digAt (z) : Keeps u τ K (digAt z) := map (S.use _)
theorem linkAt (n msg l) : Keeps u τ K (linkAt n msg l) := by
  induction l with
  | nil => exact S.digAt _
  | cons x l ih => exact S.bind ih fun _ => S.digAt _
theorem probe (r z v) : Keeps u τ K (probe r z v) := fun t a t' g => by
  unfold Go Hashed.probe at g
  split_ifs at g
  · cases g; exact S.twice _
  · exact S.bind (S.use _) (fun _ => S.flag _) t a t' g
theorem macOf (r x) : Keeps u τ K (macOf r x) := by
  unfold Hashed.macOf; split; exacts [map (S.use _), map (S.use _), S.pure _]
/-- The places of a request are read by such programs. -/
def Places (u : (s : Spot c) → s.V) (τ : Bool) (K : Trace c → Trace c → Prop) (w : Where c) : Prop :=
  (∀ V t, Keeps u τ K (w.coinIn V t)) ∧ (∀ y, Keeps u τ K (w.lockIn y)) ∧ Keeps u τ K w.labelIn ∧ Keeps u τ K w.link ∧ Keeps u τ K w.rid
theorem whereOf (key k q) : Places u τ K (whereOf key k q) := by
  have none : Places u τ K .none := ⟨fun _ _ => S.pure _, fun _ => S.pure _, S.pure _, S.pure _, S.pure _⟩
  unfold Hashed.whereOf
  split <;> (try split) <;> (try split) <;> first
    | exact none
    | exact ⟨fun _ _ => S.pure _, fun _ => S.pure _, S.pure _, S.pure _, S.pure _⟩
    | exact ⟨fun _ _ => by
        dsimp only
        split <;> first | exact S.bind (S.digAt _) fun _ => S.pure _ | exact S.bind (S.pure _) fun _ => S.pure _,
        fun _ => S.pure _, S.pure _, S.pure _, S.digAt _⟩
    | exact ⟨fun _ _ => S.pure _, fun _ => S.pure _, map (S.use _), S.pure _, S.pure _⟩
    | exact ⟨fun _ _ => S.pure _, fun _ => S.pure _, S.pure _, S.linkAt _ _ _, S.pure _⟩
    | exact ⟨fun _ _ => S.pure _, fun _ => map (S.linkAt _ _ _), S.pure _, S.linkAt _ _ _, S.pure _⟩
variable {w : Where c} (W : Places u τ K w)
include W
theorem raw (x) : Keeps u τ K (w.raw x) := by
  rcases x with ⟨y | y, t⟩ | y | _ | d | d | d
  · exact S.bind (W.1 _ _) fun _ => S.frontAt _ _
  · exact S.draw _
  · exact S.bind (W.2.1 _) fun _ => S.frontAt _ _
  · exact S.bind W.2.2.1 fun l => by cases l; exacts [S.draw _, map (S.hidden _ _)]
  all_goals exact S.bind W.2.2.2.1 fun _ => S.pairsAt _ _ _ _
theorem cached (x T) : Keeps u τ K (cached w x T) := by
  rcases x with y | x
  · exact y.elim
  · simp only [Hashed.cached]; split; exacts [S.pure _, map (S.raw W _)]
omit W in
theorem takeCells (r ρ j rid C) : Keeps u τ K (takeCells r ρ j rid C) := S.foldlM (fun _ _ => ite (S.pure _) (map (S.hidden _ _))) _ _
theorem back (ω mv B) : Keeps u τ K (back ω w mv B) := by
  have run {γ} (p : Host c γ) (T) : Keeps u τ K (serveT (Hashed.cached w) p T) := S.serve (S.cached W) p T
  unfold Hashed.back
  split
  · refine S.bind (run _ _) fun y => ?_
    split
    · exact S.bind W.2.2.2.2 fun _ => S.bind (S.takeCells _ _ _ _ _) fun _ => S.pure _
    · exact S.pure _
  · dsimp only
    split_ifs
    · exact S.bind W.2.2.2.1 fun _ => S.bind (S.hidden _ _) fun _ => S.bind (S.flag _) fun _ => S.bind (S.pure _) fun _ =>
        S.bind (run _ _) fun _ => S.pure _
    · exact S.bind (S.pure _) fun _ => S.bind (run _ _) fun _ => S.pure _
  · exact S.bind (run _ _) fun _ => S.pure _
theorem serve' (ω x B) : Keeps u τ K (Hashed.serve ω w x B) := by
  rcases x with mv | x
  · exact S.back W ω mv B
  · exact map (S.own x)
omit W in
theorem probes (key k q) : Keeps u τ K (probes key k q) := by
  unfold Hashed.probes
  split <;> (try split) <;> (try dsimp only) <;> (try split_ifs) <;> (try split) <;> (try split) <;> first
    | exact S.pure _
    | exact S.probe _ _ _
    | exact S.bind (S.use _) fun _ => S.bind (S.mapM (fun _ => S.macOf _ _) _) fun _ => S.probe _ _ _
omit W in
theorem served (ω key k q B) : Keeps u τ K (served ω key k q B) := by
  unfold Hashed.served
  split
  · unfold streamAt
    dsimp only
    split
    · exact S.bind (S.back (S.whereOf _ _ _) _ _ _) fun _ => S.bind (S.use _) fun _ => S.pure _
    · refine S.bind (S.serve (S.serve' (S.whereOf _ _ _) ω) _ _) fun _ => S.bind (S.use _) fun _ => ?_
      split
      exacts [S.pure _, map (S.use _)]
  · exact S.serve (S.serve' (S.whereOf _ _ _) ω) _ _
omit W in
theorem step (ω key q st) : Keeps u τ K (step ω key q st) :=
  S.bind (S.probes _ _ _) fun _ => S.bind (S.served _ _ _ _ _) fun _ => S.bind (S.note _) fun _ => S.bind (S.flag _) fun _ => S.pure _
end Steady
end Refine.GyreHelpedBatch.Play.Hashed
