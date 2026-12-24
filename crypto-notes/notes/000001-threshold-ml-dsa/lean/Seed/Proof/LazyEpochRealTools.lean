import Seed.Proof.LazyReads
import Seed.Proof.EpochRealTermsCount
/-! # Programs that read few cells and pay a weight for each call -/
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.EpochReal Seed.EpochReal.World
variable {D Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {cells : Cells D} {v : Q → ℕ} {v' : Q' → ℕ} {a b : ℕ}

/-- One program with no draw gives g d on the cells of d. A call y costs v y and a cell one, and a path n at most. -/
def Pays (cells : Cells D) (v : Q → ℕ) (n : ℕ) (g : D → Prog Q R β) : Prop := ∃ t : Reader cells Q R β,
  NoDraw t ∧ Costs (Sum.elim v fun _ => 1) t n ∧ ∀ d, g d = onTable cells d t
theorem Pays.mono {g : D → Prog Q R β} (h : Pays cells v a g) (l : a ≤ b) : Pays cells v b g :=
  let ⟨t, h1, h2, e⟩ := h; ⟨t, h1, h2.mono l, e⟩
theorem pays_pure (x : β) : Pays cells v a fun _ => (pure x : Prog Q R β) := ⟨pure x, trivial, trivial, fun _ => rfl⟩
theorem pays_call {y : Q} (h : v y ≤ a) : Pays cells v a fun _ => (call y : Prog Q R (R y)) :=
  ⟨.ask (Sum.inl y) .ret, fun _ => trivial, ⟨h, fun _ => trivial⟩, fun _ => rfl⟩
theorem pays_cell (z : cells.Z) : Pays cells v 1 fun d => (pure (cells.get d z) : Prog Q R _) :=
  ⟨.ask (Sum.inr z) .ret, fun _ => trivial, ⟨le_rfl, fun _ => trivial⟩, fun _ => rfl⟩
theorem Pays.bind {g : D → Prog Q R α} {f : D → α → Prog Q R β} (hg : Pays cells v a g)
    (hf : ∀ x, Pays cells v b (f · x)) : Pays cells v (a + b) fun d => g d >>= f d := by
  obtain ⟨t, h1, h2, e⟩ := hg
  choose u k1 k2 eu using hf
  exact ⟨t >>= u, noDraw_bind h1 k1, h2.bind k2, fun d => by
    rw [onTable_bind, ← e]; exact congrArg _ (funext fun x => eu x d)⟩
theorem Pays.map {g : D → Prog Q R α} (hg : Pays cells v a g) (f : α → β) : Pays cells v a fun d => f <$> g d :=
  Pays.bind (b := 0) (f := fun _ x => pure (f x)) hg fun _ => pays_pure _
theorem pays_ite (A : Prop) [Decidable A] {g g' : D → Prog Q R β} (h : Pays cells v a g) (h' : Pays cells v a g') :
    Pays cells v a fun d => if A then g d else g' d := by split <;> assumption
theorem Knows.pays {g : D → β} (h : Knows cells a g) : Pays cells v a fun d => (pure (g d) : Prog Q R β) := by
  obtain ⟨t, ht, e⟩ := h Empty fun _ => Unit
  clear h
  induction t generalizing a g with
  | ret x =>
    obtain rfl : g = fun _ => x := funext fun d => Prog.ret.inj (e d)
    exact pays_pure x
  | draw l k ih => exact ht.1.elim
  | ask x k ih =>
    rcases x with y | z
    · exact y.elim
    have val : ∀ (t : Reader cells Empty (fun _ => Unit) β), NoDraw t → ∀ d, ∃ y, onTable cells d t = pure y := by
      intro t
      induction t with
      | ret x => exact fun _ _ => ⟨x, rfl⟩
      | draw => exact nofun
      | ask x k ih => rcases x with y | z; exacts [y.elim, fun h d => ih _ (h _) d]
    choose u hu using fun r => val (k r) (ht.1 r)
    have := Pays.bind (v := v) (R := R) (f := fun d r => pure (u r d)) (pays_cell z) fun r =>
      ih r (g := u r) ⟨ht.1 r, ht.2.2 r⟩ fun d => (hu r d).symm
    have e' : ∀ d, g d = u (cells.get d z) d := fun d => Prog.ret.inj ((e d).trans (hu _ d))
    simp only [e']
    exact this.mono (by have := ht.2.1; simp at this ⊢; omega)
theorem Knows.spend {g : D → α} {f : α → D → Prog Q R β} (hg : Knows cells a g) (hf : ∀ x, Pays cells v b (f x)) :
    Pays cells v (a + b) fun d => f (g d) d := Pays.bind (f := fun d x => f x d) hg.pays hf
theorem Pays.mapKnows {g : D → Prog Q R α} {f : D → α → β} (hg : Pays cells v a g)
    (hf : ∀ x, Knows cells b (f · x)) : Pays cells v (a + b) fun d => f d <$> g d :=
  Pays.bind (f := fun d x => pure (f d x)) hg fun x => (hf x).pays
theorem pays_const {t : Prog Q R β} (h1 : NoDraw t) (h2 : Costs v t a) : Pays cells v a fun _ => t := by
  induction t generalizing a with
  | ret x => exact pays_pure x
  | draw l k ih => exact h1.elim
  | ask y k ih =>
    exact Pays.mono (Pays.bind (f := fun _ => k) (pays_call le_rfl) fun r => ih r (h1 r) (h2.2 r))
      (by have := h2.1; omega)
/-- A host that answers each call within its weight. -/
theorem Pays.serve {g : D → Prog Q R α} {h : D → (x : Q) → σ → Prog Q' R' (R x × σ)} (hg : Pays cells v a g)
    (hh : ∀ x s, Pays cells v' (v x) (h · x s)) (s : σ) : Pays cells v' a fun d => (g d).serve (h d) s := by
  obtain ⟨t, h1, h2, e⟩ := hg
  simp only [e]
  clear e
  induction t generalizing a s with
  | ret x => exact pays_pure (x, s)
  | draw l k ih => exact h1.elim
  | ask x k ih =>
    rcases x with y | z
    · exact Pays.mono (Pays.bind (f := fun d r => (onTable cells d (k r.1)).serve (h d) r.2) (hh y s)
        fun r => ih r.1 r.2 (h1 _) (h2.2 _)) (by have : v y ≤ a := h2.1; change _ + (a - v y) ≤ _; omega)
    · exact Pays.mono (Pays.bind (f := fun d r => (onTable cells d (k r)).serve (h d) s) (pays_cell z)
        fun r => ih r s (h1 _) (h2.2 _)) (by have : 1 ≤ a := h2.1; change _ + (a - 1) ≤ _; omega)
theorem Pays.reads {g : D → Prog Q R β} (h : Pays cells (fun _ => 1) a g) : Reads cells a g :=
  let ⟨t, h1, h2, e⟩ := h
  ⟨t, ⟨h1, Costs.calls (by convert h2 using 2; rename_i x; cases x <;> rfl)⟩, e⟩
/-- From one way to read cells to another. -/
theorem Pays.lift {D' : Type} {cells' : Cells D'} {φ : D → D'} (hφ : ∀ z, Knows cells 1 fun d => cells'.get (φ d) z)
    {g : D' → Prog Q R β} (hg : Pays cells' v a g) : Pays cells v a fun d => g (φ d) := by
  obtain ⟨t, h1, h2, e⟩ := hg
  simp only [e]
  clear e
  induction t generalizing a with
  | ret x => exact pays_pure x
  | draw l k ih => exact h1.elim
  | ask x k ih =>
    rcases x with y | z
    · exact Pays.mono (Pays.bind (f := fun d r => onTable cells' (φ d) (k r)) (pays_call le_rfl)
        fun r => ih r (h1 _) (h2.2 _)) (by have : v y ≤ a := h2.1; change _ + (a - v y) ≤ _; omega)
    · exact Pays.mono ((hφ z).spend (f := fun r d => onTable cells' (φ d) (k r)) fun r => ih r (h1 _) (h2.2 _))
        (by have : 1 ≤ a := h2.1; change _ + (a - 1) ≤ _; omega)
theorem costs_add {t : Prog Q R α} {u : Q → ℕ} (h : Costs v t a) (h' : Costs u t b) :
    Costs (fun x => v x + u x) t (a + b) := by
  induction t generalizing a b with
  | ret x => trivial
  | draw l k ih => exact fun r => ih r (h r) (h' r)
  | ask x k ih =>
    exact ⟨add_le_add h.1 h'.1, fun r => (ih r (h.2 r) (h'.2 r)).mono (by
      have := h.1; have := h'.1; change _ ≤ a + b - (v x + u x); omega)⟩

/-! ## The outer layer -/
variable {w : EpochReal.World}
theorem noDraw_map {t : Prog Q R α} (h : NoDraw t) (f : α → β) : NoDraw (f <$> t) := noDraw_bind h fun _ => trivial
theorem noDraw_call (x : Q) : NoDraw (call x : Prog Q R (R x)) := fun _ => trivial
theorem noDraw_mapM {ι : Type} {g : ι → Prog Q R α} (h : ∀ i, NoDraw (g i)) (l : List ι) : NoDraw (l.mapM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => rw [List.mapM_cons]; exact noDraw_bind (h i) fun _ => noDraw_bind ih fun _ => trivial
theorem noDraw_forM {ι : Type} {g : ι → Prog Q R Unit} (h : ∀ i, NoDraw (g i)) (l : List ι) : NoDraw (l.forM g) := by
  induction l with
  | nil => trivial
  | cons i l ih => exact noDraw_bind (h i) fun _ => ih
theorem noDraw_gather {g : Keys.Zp → Prog Q R β} (h : ∀ i, NoDraw (g i)) (T d) : NoDraw (gather T d g) :=
  noDraw_map (noDraw_mapM (fun i => noDraw_map (h i) _) _) _
theorem noDraw_ite {c : Prop} [Decidable c] {t t' : Prog Q R α} (h : NoDraw t) (h' : NoDraw t') :
    NoDraw (if c then t else t') := by split <;> assumption
theorem noDraw_front (x : w.Call) (s) : NoDraw (front x s) := by
  have st : ∀ r : w.Run, NoDraw (standing r) := fun r => noDraw_gather (fun _ => noDraw_map (noDraw_call _) _) _ _
  have f : ∀ r : w.Run, NoDraw (follow r) := fun r =>
    noDraw_bind (st r) fun _ => noDraw_forM (fun _ => noDraw_map (noDraw_call _) _) _
  rcases x with x | ⟨r, u⟩ | ⟨j, x, sg, g⟩ | ⟨t, sg⟩ | x | π | x
  · refine noDraw_ite trivial (noDraw_bind (noDraw_call _) fun _ => noDraw_bind ?_ fun _ => trivial)
    rcases s with ⟨_ | r, _⟩
    exacts [trivial, f r]
  · exact noDraw_ite trivial (noDraw_bind (st r) fun _ => noDraw_ite trivial (noDraw_bind (noDraw_call _) fun _ =>
      noDraw_ite trivial (noDraw_bind (noDraw_forM (fun _ => noDraw_map (noDraw_call _) _) _) fun _ =>
        noDraw_bind (noDraw_call _) fun _ => noDraw_bind (f r) fun _ => trivial)))
  · rcases s with ⟨_ | r, n⟩
    · trivial
    refine noDraw_bind (noDraw_gather (fun i => ?_) _ _) fun _ => noDraw_bind (noDraw_call _) fun o =>
      noDraw_bind ?_ fun _ => trivial
    · split
      · exact noDraw_map (noDraw_call _) _
      all_goals trivial
    · rcases o.join.join with _ | y
      · trivial
      · change NoDraw (signPost r j y g)
        unfold signPost
        split
        exacts [noDraw_call _, noDraw_map (noDraw_call _) _, trivial]
  · rcases s with ⟨_ | r, n⟩
    · trivial
    refine noDraw_bind (noDraw_gather (fun _ => by exact noDraw_call _) _ _) fun _ =>
      noDraw_bind (noDraw_gather (fun _ => by exact noDraw_call _) _ _) fun _ => ?_
    dsimp only
    split
    · exact noDraw_bind (noDraw_map (noDraw_call _) _) fun _ => trivial
    · trivial
  · exact noDraw_ite trivial (noDraw_map (noDraw_call _) _)
  · exact noDraw_bind (noDraw_call _) fun _ => noDraw_ite (noDraw_map (noDraw_call _) _) trivial
  · exact noDraw_map (noDraw_call _) _
/-- The host h behind the outer layer, as a host for the adversary's own calls. -/
def behind (h : (u : w.Inner) → σ → Prog Q R (u.Reply × σ)) (x : w.Call) (s : (Option w.Run × Bool) × σ) :
    Prog Q R (x.Reply × (Option w.Run × Bool) × σ) := (fun a => (a.1.1, a.1.2, a.2)) <$> (front x s.1).serve h s.2
theorem inner_serve (h : (u : w.Inner) → σ → Prog Q R (u.Reply × σ)) (𝒜 : w.Adversary) (t : σ) :
    (inner 𝒜).serve h t = (fun o => ((o.1, o.2.1.2), o.2.2)) <$> 𝒜.serve (behind h) ((none, false), t) := by
  rw [EpochReal.World.inner, serve_map, serve_serve_pair, Functor.map_map]
  rfl
theorem pays_behind {h : D → (u : w.Inner) → σ → Prog Q R (u.Reply × σ)} {u : w.Inner → ℕ} {x : w.Call} {n : ℕ}
    (hh : ∀ y t, Pays cells v (u y) (h · y t)) (hx : ∀ s, Costs u (front x s) n) (s) :
    Pays cells v n fun d => behind (h d) x s := ((pays_const (noDraw_front x s.1) (hx s.1)).serve hh s.2).map _
end Seed.Lz
