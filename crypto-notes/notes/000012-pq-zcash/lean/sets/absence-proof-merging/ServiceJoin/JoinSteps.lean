import ServiceJoin.JoinRelations
/-! Join: the steps hv, up, dv in the shape of the relations (a slot, a lane, a port); each is a step of Der. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.Jn
open Safe PrunedWindows CachedHistory
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (cv : Bool) (d dp : Nat) (D : List (Call W))
def At (t v : W) : Prop := ∃ p : Path W Bool, p.length = 3 + dp ∧ Up o D v p t
/-- slot of up: tree t of new, old leaf u -/
inductive Sl (t u : W) : W → Prop
  | drop : Sl t u (zero o)
  | keep : Sl t u u
  | take {v} : At o dp D t v → Sl t u v
  | ap {l m l' e k} : l' ≤ m → (un l m k).c o ∈ D → (un l' e k).c o ∈ D → (un l e k).c o ∈ D → hc o ((un l m k).c o) = u → At o dp D t (hc o ((un l' e k).c o)) → Sl t u (hc o ((un l e k).c o))
  | mg {l m l' e a b y} : l' ≤ m → (Ft.im l m a (sg l' e b)).cs o ⊆ D → y = hc o (pp o (sg l m a) (sg l' e b)) → (sg l e y).c o ∈ D → hc o ((sg l m a).c o) = u → At o dp D t (hc o ((sg l' e b).c o)) → Sl t u (hc o ((sg l e y).c o))
  | ex {q} : pr u q ∈ D → At o dp D t (hc o (pr u q)) → Sl t u q
  | bn {v q} : pr v q ∈ D → hc o (pr v q) = u → At o dp D t v → Sl t u q
structure Rg (W : Type) where
  (lo x t : U)
  (ka L : W)
def Rg.f (b : Rg W) : Ft W := .im b.x b.t b.L (un b.lo b.t b.ka)
def Rg.c (b : Rg W) : Call W := dj b.L (finOf (val o) P cv b.ka b.t)
def Rg.nx (b : Rg W) : Rg W := { b with t := b.t + 1, L := hc o (b.c o P cv) }
def Rg.fo (a b : Rg W) : Rg W := { b with lo := if a.t < b.lo then b.lo else a.lo, x := a.x, L := hc o (pp o (sg a.x a.t a.L) (sg b.x b.t b.L)) }
/-- at most n values -/
inductive Walk (b : Rg W) : Nat → Rg W → Prop
  | nil : Walk b 0 b
  | off {n e} : Walk b n e → Walk b (n+1) e
  | on {n e} : Walk b n e → e.c o P cv ∈ D → Walk b (n+1) (e.nx o P cv)
def Load (t : W) (b : Rg W) : Prop := (b.f.cs o ⊆ D ∧ At o dp D t (b.f.h o)) ∨ b.x ≤ b.t ∧ (((un b.lo b.t b.ka).c o ∈ D ∧ At o dp D t (hc o ((un b.lo b.t b.ka).c o))) ∨ b.lo = b.t)
def Fold (a : Option (Rg W)) (b e : Rg W) : Prop := e = b ∨ ∃ y, a = some y ∧ y.ka = b.ka ∧ y.x ≤ y.t ∧ (Ft.im y.x y.t y.L (sg b.x b.t b.L)).cs o ⊆ D ∧ e = y.fo o b
/-- s i = registers A, B after lane i of dv -/
def Lanes (t : W) (n : Nat) (s : Nat → Option (Rg W) × Rg W) : Nat → Prop
  | 0 => (s 0).1 = none ∧ ∃ b, Load o dp D t b ∧ Walk o P cv D b n (s 0).2
  | i+1 => ∃ b w, ((s (i+1)).1 = (s i).1 ∧ b = (s i).2 ∨ (s (i+1)).1 = some (s i).2 ∧ Load o dp D t b) ∧ Walk o P cv D b n w ∧ Fold o D (s (i+1)).1 w (s (i+1)).2
/-- leaf of hv; R lo i x = a run of the child -/
def HvL (R : U → W → W → Prop) (e : U) (v : W) : Prop := v = zero o ∨ ∃ l lo i x, R lo i x ∧ (Ft.im l lo i (sg l e x)).cs o ⊆ D ∧ (v = (Ft.im l lo i (sg l e x)).h o ∨ l = lo ∧ v = hc o ((sg l e x).c o))
/-- a page is rewritten: leaves u in t, leaves v in t' -/
def Pg (u v : Nat → W) (t t' : W) : Prop := Full o D u 3 0 ∧ Full o D v 3 0 ∧ ∃ p : Path W Bool, p.length = dp ∧ Up o D (full o u 3 0) p t ∧ Up o D (full o v 3 0) p t'
variable {o P cv d dp D} {S : W → Prop} {G : Ft W → Prop} {t : W}
local notation "FR" => Fr o P cv dp D S G
theorem one {u : Un W} (m : u.c o ∈ D) : (Ft.lf u).cs o ⊆ D := List.cons_subset.2 ⟨m, nofun⟩
theorem Walk.fr {b n e} (w : Walk o P cv D b n e) (h : FR (.inl b.f)) : FR (.inl e.f) := by
  induction w with | nil => exact h | off _ i => exact i | on _ m i => exact .by1 (.stp m) i
variable (h : Fr o P cv dp D S G (.inr (3 + dp, t)))
include h
theorem At.fr {v} : At o dp D t v → FR (.inr (0, v)) := fun ⟨p, l, e⟩ => (Fr.up p e (by rwa [Nat.zero_add, l])).1
theorem Pg.fr {u v t'} : Pg o dp D u v t t' → (∀ i < 8, FR (.inr (0, u i)) → FR (.inr (0, v i))) → FR (.inr (3 + dp, t')) := fun ⟨a, b, _, l, x, y⟩ s => .swap a b l x y h fun z i q => s i q (z i q)
theorem Sl.fr {u v} (s : Sl o dp D t u v) (x : FR (.inr (0, u))) : FR (.inr (0, v)) := by
  cases s with
  | drop => exact .nil
  | keep => exact x
  | take a => exact a.fr h
  | ap l a b c e f => exact .put (one c) (.by2 (.ap l) (.get (one a) (e ▸ x :)) (.get (one b) (f.fr h)))
  | mg l a y c e f => subst y; exact .put (one c) (.by2 (.mg l a) (.get (one (a (.tail _ (.head _)))) (e ▸ x :)) (.get (one (a (.tail _ (.tail _ (.head _))))) (f.fr h)))
  | ex m a => exact .mp m (a.fr h) x
  | bn m e a => exact .mp m (e ▸ x) (a.fr h)
theorem Load.fr {b} (l : Load o dp D t b) : FR (.inl b.f) := by
  obtain ⟨a, c⟩ | ⟨x, ⟨a, c⟩ | e⟩ := l
  · exact .get a (c.fr h)
  · exact .by1 (.lu x) (.get (one a) (c.fr h))
  · rw [Rg.f, e]; exact .by (.new x) nofun
theorem Lanes.fr {n s} : ∀ i, (∀ j ≤ i, Lanes o P cv dp D t n s j) → FR (.inl (s i).2.f) ∧ ∀ y, (s i).1 = some y → FR (.inl y.f)
  | 0, l => let ⟨a, _, b, w⟩ := l 0 (Nat.le_refl _); ⟨w.fr (b.fr h), a ▸ nofun⟩
  | i+1, l => by
    have ⟨p, q⟩ := Lanes.fr i fun j z => l j (by omega)
    obtain ⟨b, w, a, x, f⟩ := l _ (Nat.le_refl _)
    have ⟨r, z⟩ : FR (.inl b.f) ∧ ∀ y, (s (i+1)).1 = some y → FR (.inl y.f) := a.elim (fun a => ⟨a.2 ▸ p, a.1 ▸ q⟩) fun a => ⟨a.2.fr h, fun y e => Option.some.inj (a.1.symm.trans e) ▸ p⟩
    refine ⟨?_, z⟩
    obtain e | ⟨y, e, k, u, m, e'⟩ := f
    · exact e ▸ x.fr r
    · have := z y e; rw [Rg.f, k] at this; rw [e']; exact .by2 (.fo u m) this (x.fr r)
omit h
local notation "DR" => Der o P cv d dp D
theorem Der.upS {n0 n1 tn o0 o1 t' u v} {start : Bool} (x : DR (hc o (cr n0 n1 tn))) (y : DR (hc o (cr o0 o1 t))) (a : cr n0 n1 tn ∈ D) (b : cr o0 o1 t ∈ D) (e : o1 = n1 ∨ o1 = n0 ∨ o1 = zero o)
    (s : ∀ i < 8, Sl o dp D tn (u i) (v i)) (g : Pg o dp D u v (if start then emp o (3 + dp) else t) t') (m : cr (if start then n1 else o0) n1 t' ∈ D) : DR (hc o (cr (if start then n1 else o0) n1 t')) :=
  .up x y a b e (by cases start; exact .inr rfl; exact .inl rfl) (g.fr (by cases start; exact .src (.inr rfl); exact .em (Nat.le_refl _)) fun i z => (s i z).fr (.src (.inl rfl))) m
theorem Der.dvS {a0 a t' u v n s} (x : DR (hc o (cr a0 a t)) ∧ cr a0 a t ∈ D ∨ a0 = zero o ∧ a = zero o ∧ t = emp o (3 + dp)) (l : ∀ i < 8, Lanes o P cv dp D t n s i)
    (w : ∀ i < 8, v i = u i ∨ (s i).2.f.cs o ⊆ D ∧ v i = (s i).2.f.h o) (g : Pg o dp D u v t t') (m : cr a0 a t' ∈ D) : DR (hc o (cr a0 a t')) := by
  have z : ∀ {S}, Fr o P cv dp D S (fun _ => False) (.inr (3 + dp, t)) → Fr o P cv dp D S (fun _ => False) (.inr (3 + dp, t')) := fun h =>
    g.fr h fun i q y => (w i q).elim (· ▸ y) fun e => e.2 ▸ .put e.1 (Lanes.fr h i fun j r => l j (by omega)).1
  obtain ⟨x, c⟩ | ⟨rfl, rfl, rfl⟩ := x
  · exact .up x x c c (.inl rfl) (.inr rfl) (z (.src (.inl rfl))) m
  · exact .st (z (.em (Nat.le_refl _))) m
theorem Der.hvS {e rt hr sp a0 f} (c : ChainCircuits.ancC o e rt hr sp ∈ D) (l : Lifts o P D a0 (ancOf (val o) P e rt hr sp)) (s : ∀ j < 8, HvL o D (Srv o d D · · hr) e (f j)) (p : Page o dp D f)
    (m : cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp) ∈ D) : DR (hc o (cr a0 (ancOf (val o) P e rt hr sp) (pad o (full o f 3 0) dp))) :=
  .hs c l (.page p (fun j z => by
    obtain e | ⟨_, _, _, _, r, a, e | ⟨rfl, e⟩⟩ := s j z <;> rw [e]
    · exact .nil
    · exact .put a (.own ⟨_, rfl, r⟩)
    · exact .put (one (a (.tail _ (.tail _ (.head _))))) (.own ⟨rfl, _, r⟩)) _ (Nat.le_refl _)) m
end LedgerRules.ChainCircuits.Jn
