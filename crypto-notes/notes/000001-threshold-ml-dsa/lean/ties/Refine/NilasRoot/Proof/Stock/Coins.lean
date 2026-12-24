import Refine.NilasRoot.Statement.Stock
import Refine.Nilas.Proof.Game.Coins
import Refine.NilasRoot.Proof.Game.Rules
/-! # Under a root, the forger for a party never shows the coins of that party -/
noncomputable section
namespace Refine.NilasRoot.Code
open Common Refine.Nilas Refine.Nilas.Code
open _root_.NilasRoot (Root sharedH asNilas toLeaf)

section General
abbrev Tab (Z₀ : _root_.NilasRoot.Oracles) := (z : Z₀.Z) → Option (Z₀.V z)
variable {Q Q' Q'' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type} {τ : Type}
/-- Private tables, a map of calls and a host below them, as one host. -/
def lowered (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → τ → Prog Q'' R'' (R' x × τ))
    (c : Q ⊕ Z) (u : ((z : Z) → Option (V z)) × τ) : Prog Q'' R'' (Two R V c × ((z : Z) → Option (V z)) × τ) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps ν c u.1).serve (fun x s => (g x).serve h s) u.2
theorem aside_serve (ν : (z : Z) → PMF (V z)) (g : (x : Q) → Prog Q' R' (R x)) (h : (x : Q') → τ → Prog Q'' R'' (R' x × τ))
    (q : Prog (Q ⊕ Z) (Two R V) α) (m : τ) :
    ((aside ν q).via g).serve h m = (fun r => (r.1, r.2.2)) <$> q.serve (lowered ν g h) (fun _ => none, m) := by
  rw [aside, via_map, serve_map, serve_via, serve_serve_pair, Functor.map_map]
  rfl
/-- A program that never makes a call that `bad` marks. -/
def Avoids {Q α : Type} {R : Q → Type} (bad : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Avoids bad (k b)
  | .ask x k => ¬ bad x ∧ ∀ r, Avoids bad (k r)
section Avoids
variable {bad : Q → Prop} {bad' : Q' → Prop}
theorem avoids_bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Avoids bad p) (k : ∀ a, Avoids bad (f a)) :
    Avoids bad (p >>= f) := by
  induction p with
  | ret a => exact k a
  | draw l g ih => exact fun b => ih b (h b)
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem avoids_map {p : Prog Q R α} (f : α → β) (h : Avoids bad p) : Avoids bad (f <$> p) := avoids_bind h fun _ => trivial
theorem avoids_call {x : Q} (h : ¬ bad x) : Avoids bad (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem avoids_via (p : Prog Q R α) {g : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Avoids bad' (g x)) : Avoids bad' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b
  | ask x k ih => exact avoids_bind (h x) ih
theorem avoids_serve {p : Prog Q R α} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hp : Avoids bad p)
    (hh : ∀ x s, ¬ bad x → Avoids bad' (h x s)) (s : σ) : Avoids bad' (p.serve h s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact avoids_bind (hh x s hp.1) fun r => ih r.1 (hp.2 r.1) r.2
end Avoids
end General

variable {Y : Setting} {Z₀ : _root_.NilasRoot.Oracles} {root : Root (sharedH.sum Z₀)} (F : Face Y root) {C : Outside Y}
  (W : Tester C) (mat : Rho × Mat → Rho → Mat) (n p : ℕ) (a : Rho × Mat) (A : Adversary F)
/-- The calls of the layer below the root's reduction, as moves of Nilas's game. -/
def asCalls : (x : ((join F n).S.sum (join F n).Z₁).Z ⊕ (join F n).leaf.Q) →
    Prog (Nilas.Move Y.P Y.I) Nilas.Move.Reply (Two ((join F n).S.sum (join F n).Z₁).V (join F n).leaf.R x)
  | .inl (.inl y) => call (R := Nilas.Move.Reply (P := Y.P) (I := Y.I)) (.point (.h y))
  | .inl (.inr x) => call (R := Nilas.Move.Reply (P := Y.P) (I := Y.I)) (.point x.1)
  | .inr x => call (R := Nilas.Move.Reply (P := Y.P) (I := Y.I)) x.1
abbrev lay (F : Face Y root) (n : ℕ) := toLeaf (join F n) Prod.fst fun o _ => o.2
abbrev Low (F : Face Y root) (n : ℕ) := (((join F n).S.sum (join F n).Z₁).Z ⊕ (join F n).leaf.Q) ⊕ Z₀.Z
theorem asNilas_eq (i) : toNilas F W mat n A i = (fun (c, s) => (⟨c.L, ⟨c.S, c.rho, s.A, c.t1, c.terms, c.vouches⟩, s.now, s.ctx,
    s.M, s.sigs⟩ : Nilas.Output Y.I)) <$> ((lay F n).run (toJoin F W mat A) i).via (asCalls F n) := by
  unfold toNilas asNilas
  refine congrArg _ (congrArg (Prog.via · _) (funext fun x => ?_))
  rcases x with (y | x) | x <;> rfl
abbrev lowH := lowered Z₀.ν (asCalls F n) (Nilas.Layers.eufHost Y.P Y.I p a)
/-- The root's layer and the layers below it, as one host. -/
def pairH (x : (join F n).all.Z ⊕ (join F n).game.Q) (v : (lay F n).σ × Tab Z₀ × Nilas.State Y.P Y.I) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((lay F n).host x v.1).serve (lowH F n p a) v.2
theorem step_pair (y : Nilas.Move Y.P Y.I) (ds T m) :
    (step F y).serve (pairH F n p a) (ds, T, m) = (fun r => (r.1, ds, T, r.2)) <$> Nilas.Layers.eufHost Y.P Y.I p a y m := by
  by_cases h : y.isOracle
  · cases y with
    | point z => cases z <;> rfl
    | _ => cases h
  · rw [step, dif_neg h]
    simp only [send, serve_call, pairH, serve_map, Functor.map_map]
    show _ <$> Prog.serve _ (Prog.serve _ ((·, ds.1) <$> call (Sum.inr (Sum.inr _))) ds.2) _ = _
    simp only [serve_map, serve_call, Functor.map_map]
    show _ <$> Prog.serve _ ((fun r => (r, ds.2)) <$> call (Sum.inl (Sum.inr _))) _ = _
    simp only [serve_map, serve_call, Functor.map_map, lowered]
    show _ <$> Prog.serve _ ((·, T) <$> call (Sum.inr _)) _ = _
    simp only [serve_map, serve_call, Functor.map_map, asCalls]
theorem via_step_pair {β : Type} (q : Prog (Nilas.Move Y.P Y.I) Nilas.Move.Reply β) (ds T m) :
    (q.via (step F)).serve (pairH F n p a) (ds, T, m) =
      (fun r => (r.1, ds, T, r.2)) <$> q.serve (Nilas.Layers.eufHost Y.P Y.I p a) m := by
  induction q generalizing m with
  | ret b => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b m)
  | ask y k ih =>
    show Prog.serve _ (Prog.bind (step F y) _) _ = _
    rw [Prog.serve_bind, step_pair]
    show Prog.bind (Prog.bind _ _) _ = Prog.bind (Prog.bind _ _) _
    rw [bind_bind, bind_bind]
    exact congrArg _ (funext fun (r : y.Reply × Nilas.State Y.P Y.I) => ih r.1 r.2)

/-! ## Calls that reach no step of a party -/
def LeafLow (c : Low F n) : Prop := ∃ x, c = .inl (.inr x)
def LeafJ (x : (join F n).all.Z ⊕ (join F n).game.Q) : Prop := ∃ y, x = .inr (.leaf y)
theorem twin_point (z : Nilas.Point Bytes Y.row.b) (m : Nilas.State Y.P Y.I) :
    Twin (Below.ans (Y := Y) p) (fun r r' => r = r' ∧ r.2 = m) (Nilas.Layers.eufHost Y.P Y.I p a (.point z) m)
      (Nilas.Layers.eufHost Y.P Y.I p a (.point z) m) :=
  (Twin.one (A := Below.ans (Y := Y) p) (.inl z)).bind fun _ _ e => .ret ⟨by rw [show _ = _ from e], rfl⟩
theorem twin_low_call (c : Low F n) (hc : ¬ LeafLow F n c) (T : Tab Z₀) (m : Nilas.State Y.P Y.I) :
    Twin (Below.ans (Y := Y) p) (fun r r' => r = r' ∧ r.2.2 = m) (lowH F n p a c (T, m)) (lowH F n p a c (T, m)) := by
  rcases c with (z | x) | z
  · simp only [lowH, lowered, keeps, serve_map, serve_call, Functor.map_map]
    rcases z with y | x
    · exact (twin_point p a (.h y) m).map fun _ _ e => ⟨by rw [e.1], e.2⟩
    · exact (twin_point p a x.1 m).map fun _ _ e => ⟨by rw [e.1], e.2⟩
  · exact absurd ⟨x, rfl⟩ hc
  · simp only [lowH, lowered, keeps]
    split
    · exact .ret ⟨rfl, rfl⟩
    · exact .draw _ fun _ => .ret ⟨rfl, rfl⟩
theorem twin_low {β : Type} (q : Prog (Low F n) (Two (Two ((join F n).S.sum (join F n).Z₁).V (join F n).leaf.R) Z₀.V) β)
    (hq : Avoids (LeafLow F n) q) (T : Tab Z₀) (m : Nilas.State Y.P Y.I) :
    Twin (Below.ans (Y := Y) p) (fun r r' => r = r' ∧ r.2.2 = m) (q.serve (lowH F n p a) (T, m)) (q.serve (lowH F n p a) (T, m)) := by
  induction q generalizing T with
  | ret b => exact .ret ⟨rfl, rfl⟩
  | draw l k ih => exact .draw l fun b => ih b (hq b) T
  | ask c k ih =>
    refine (twin_low_call F n p a c hq.1 T m).bind fun r r' e => ?_
    obtain ⟨rfl, hm⟩ := e
    obtain ⟨v, T', m'⟩ := r
    dsimp only at hm
    subst hm
    exact ih v (hq.2 v) T'

def LeafB (y : ((join F n).S.sum (join F n).Z₁).Z ⊕ (join F n).root.Q ⊕ (join F n).leaf.Q) : Prop := ∃ x, y = .inr (.inr x)
theorem play_avoids (y) (hy : ¬ LeafB F n y) (t : root.σ) : Avoids (LeafLow F n) (_root_.NilasRoot.playRoot (Y := join F n) y t) := by
  rcases y with z | x | x
  · exact ⟨(by rintro ⟨_, h⟩; cases h), fun _ => trivial⟩
  · exact avoids_via _ fun c => by rcases c with z | z <;> exact avoids_call (by rintro ⟨_, h⟩; cases h)
  · exact absurd ⟨x, rfl⟩ hy
theorem host_avoids (x : (join F n).all.Z ⊕ (join F n).game.Q) (hx : ¬ LeafJ F n x) (s : (lay F n).σ) :
    Avoids (LeafLow F n) ((lay F n).host x s) := by
  rcases x with (z | z | z) | x
  · exact ⟨(by rintro ⟨_, h⟩; cases h), fun _ => trivial⟩
  · exact ⟨(by rintro ⟨_, h⟩; cases h), fun _ => trivial⟩
  · exact ⟨(by rintro ⟨_, h⟩; cases h), fun _ => trivial⟩
  · refine avoids_map _ (avoids_serve (bad := LeafB F n) ?_ (fun y t hy => play_avoids F n y hy t) _)
    rcases x with x | x | ⟨x, c⟩
    · simp only [_root_.NilasRoot.desk]
      split
      · exact avoids_map _ (avoids_call (by rintro ⟨_, h⟩; cases h))
      · trivial
    · exact absurd ⟨x, rfl⟩ hx
    · simp only [_root_.NilasRoot.desk]
      rcases (join F n).root.names x with _ | y
      · trivial
      · refine avoids_bind (avoids_via _ fun z => avoids_call (by rintro ⟨_, h⟩; cases h)) fun f => ?_
        rcases f with _ | f
        · trivial
        · exact avoids_map _ (avoids_call (by rintro ⟨_, h⟩; cases h))
theorem twin_pair {β : Type} (q : Prog ((join F n).all.Z ⊕ (join F n).game.Q) (Two (join F n).all.V (join F n).game.R) β)
    (hq : Avoids (LeafJ F n) q) (ds : (lay F n).σ) (T : Tab Z₀) (m : Nilas.State Y.P Y.I) :
    Twin (Below.ans (Y := Y) p) (fun r r' => r = r' ∧ r.2.2.2 = m) (q.serve (pairH F n p a) (ds, T, m))
      (q.serve (pairH F n p a) (ds, T, m)) := by
  induction q generalizing ds T with
  | ret b => exact .ret ⟨rfl, rfl⟩
  | draw l k ih => exact .draw l fun b => ih b (hq b) ds T
  | ask c k ih =>
    refine ((twin_low F n p a _ (host_avoids F n c hq.1 ds) T m).map (E' := fun r r' => r = r' ∧ r.2.2.2 = m)
      (f := fun r => (r.1.1, r.1.2, r.2)) (f' := fun r => (r.1.1, r.1.2, r.2)) fun _ _ e => ⟨by rw [e.1], e.2⟩).bind
        fun r r' e => ?_
    obtain ⟨rfl, hm⟩ := e
    obtain ⟨v, ds', T', m'⟩ := r
    dsimp only at hm
    subst hm
    exact ih v (hq.2 v) ds' T'

variable {F W} in
theorem relay_avoids (i : Input root) (x : Move Y root) (hx : ∀ y, x ≠ .leaf y) (t : Notes) :
    Avoids (LeafJ F n) (relay (n := n) F W i x t) := by
  have o : ∀ {α : Type} (q : Nilas.Code Bytes Y.row.b α), Avoids (LeafJ F n) (oracles (n := n) F q) := fun q =>
    avoids_via _ fun z => avoids_call (by rintro ⟨_, h⟩; cases h)
  cases x with
  | own z => exact avoids_map _ (avoids_call (by rintro ⟨_, h⟩; cases h))
  | leaf y => exact absurd rfl (hx y)
  | root x ctx M =>
    simp only [relay]; split
    · exact avoids_map _ (avoids_call (by rintro ⟨_, h⟩; cases h))
    · trivial
  | approve x list pol cert now anchor =>
    simp only [relay]; split
    · rcases certOf W i.2.1 list cert with _ | c
      · trivial
      · refine avoids_bind (o _) fun f => ?_
        split
        · exact avoids_map _ (avoids_call (by rintro ⟨_, h⟩; cases h))
        · trivial
    · trivial
variable {F W} in
theorem relay_notes (i : Input root) (x : Move Y root) (hx : ∀ y, x ≠ .leaf y) (t t' : Notes) :
    relay (n := n) F W i x t' = (fun r => (r.1, t')) <$> relay (n := n) F W i x t := by
  cases x with
  | own z => simp only [relay, Functor.map_map]
  | leaf y => exact absurd rfl (hx y)
  | root x ctx M =>
    simp only [relay]; split
    · simp only [Functor.map_map]
    · rfl
  | approve x list pol cert now anchor =>
    simp only [relay]; split
    · rcases certOf W i.2.1 list cert with _ | c
      · rfl
      · show Prog.bind _ _ = Prog.bind (Prog.bind _ _) _
        rw [bind_bind]
        refine congrArg _ (funext fun f => ?_)
        split
        · show _ = Prog.bind (Prog.bind _ _) _
          rw [bind_bind]; rfl
        · rfl
    · rfl

/-- A move of the adversary, served by the relay and all layers below. -/
def comb (i : Input root) (x : Move Y root) (u : Notes × (lay F n).σ × Tab Z₀ × Nilas.State Y.P Y.I) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (relay (n := n) F W i x u.1).serve (pairH F n p a) u.2
/-- The notes differ at most in the coins of `p`, as `Near` says, and the layers below hold the same. -/
def Rel (u u' : Notes × (lay F n).σ × Tab Z₀ × Nilas.State Y.P Y.I) : Prop :=
  Near (Y := Y) p (u.1, u.2.2.2) (u'.1, u'.2.2.2) ∧ u.2.1 = u'.2.1 ∧ u.2.2.1 = u'.2.2.1
theorem twin_comb (i : Input root) (x : Move Y root) (u u' : Notes × (lay F n).σ × Tab Z₀ × Nilas.State Y.P Y.I)
    (h : Rel F n p u u') : Twin (Below.ans (Y := Y) p) (fun r r' => r.1 = r'.1 ∧ Rel F n p r.2 r'.2)
      (comb F W n p a i x u) (comb F W n p a i x u') := by
  obtain ⟨t, ds, T, m⟩ := u
  obtain ⟨t', ds', T', m'⟩ := u'
  obtain ⟨⟨⟨c, e1, e2⟩, e3, e4, e5⟩, e6, e7⟩ := h
  dsimp only at e1 e2 e3 e4 e5 e6 e7
  obtain rfl : m = m' := e3.symm
  obtain rfl : ds = ds' := e6
  obtain rfl : T = T' := e7
  subst e1
  have hN : Near (Y := Y) p (t, m) ({ t with coins := c }, m) := ⟨⟨c, rfl, e2⟩, rfl, e4, e5⟩
  by_cases hx : ∃ y, x = .leaf y
  · obtain ⟨y, rfl⟩ := hx
    show Twin _ _ (_ <$> Prog.serve _ (Prog.via _ (Refine.Nilas.Code.relay y t)) _)
      (_ <$> Prog.serve _ (Prog.via _ (Refine.Nilas.Code.relay y { t with coins := c })) _)
    rw [via_step_pair, via_step_pair, Functor.map_map, Functor.map_map]
    exact (served_relay (p := p) (a := a) y hN).map fun r r' e => ⟨e.1, e.2, rfl, rfl⟩
  · simp only [not_exists] at hx
    simp only [comb]
    rw [relay_notes n i x hx t t, relay_notes n i x hx t { t with coins := c }, serve_map, serve_map, Functor.map_map,
      Functor.map_map]
    refine Twin.map (E' := fun (r r' : _ × Notes × (lay F n).σ × Tab Z₀ × Nilas.State Y.P Y.I) => r.1 = r'.1 ∧ Rel F n p r.2 r'.2) (twin_pair F n p a _ (relay_avoids n i x hx t) ds T m) ?_
    rintro r r' ⟨rfl, hm⟩
    refine ⟨rfl, ?_, rfl, rfl⟩
    show Near p (t, r.2.2.2) ({ t with coins := c }, r.2.2.2)
    rw [hm]
    exact hN

theorem serve_at_start (i : (Rho × Mat) × List Bytes) (m : Nilas.State Y.P Y.I) (h0 : m.next = 0) (h1 : ∀ j, m.runs j = none) :
    Twin (Below.ans (Y := Y) p) (fun r r' => r.1 = r'.1) ((toNilas F W mat n A i).serve (Nilas.Layers.eufHost Y.P Y.I p a) m)
      ((toNilas F W mat n A i).serve (Nilas.Layers.eufHost Y.P Y.I p a) m) := by
  rw [asNilas_eq, serve_map]
  refine Twin.map (E := fun r r' => r.1 = r'.1) ?_ ?_
  swap
  · rintro ⟨⟨c, s⟩, v⟩ ⟨⟨c', s'⟩, v'⟩ e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    rfl
  show Twin _ _ (Prog.serve _ (Prog.via _ (aside _ _)) _) (Prog.serve _ (Prog.via _ (aside _ _)) _)
  rw [aside_serve]
  refine Twin.map (E := fun r r' => r.1 = r'.1) ?_ fun _ _ e => e
  rw [Common.serve_seq]
  refine Twin.bind (E := fun r r' => r = r' ∧ r.2.2 = m) ?_ fun r r' e => ?_
  · rw [show (lay F n).first i = _ <$> _root_.NilasRoot.above root.first from rfl, serve_map]
    exact (twin_low F n p a _ (avoids_via _ fun c => by rcases c with z | z <;> exact avoids_call (by rintro ⟨_, h⟩; cases h))
      _ m).map fun _ _ e => ⟨by rw [e.1], e.2⟩
  obtain ⟨rfl, hm⟩ := e
  obtain ⟨⟨j, ds⟩, T, m'⟩ := r
  dsimp only at hm
  subst hm
  rw [Common.serve_seq, serve_serve_pair]
  refine Twin.bind (E := fun r r' => r.1.1 = r'.1.1) ?_ ?_
  · rw [show toJoin F W mat A j = _ <$> (A j).serve (relay F W j) ⟨[], fun _ => none, 0, []⟩ from rfl, serve_map, serve_serve_pair]
    refine Twin.map (E := fun r r' => r.1 = r'.1) ?_ fun _ _ e => e
    refine Twin.map (E := fun r r' => r.1.1 = r'.1.1) ?_ fun r r' e => by dsimp only; rw [e]
    refine Twin.map (E := fun r r' => r.1 = r'.1 ∧ Rel F n p r.2 r'.2) ?_ fun _ _ e => e.1
    refine Twin.serve (Twin.refl _) (J := Rel F n p) (fun x u u' h => twin_comb F W n p a j x u u' h) _ _ ?_
    exact ⟨⟨⟨[], rfl, rfl⟩, rfl, h0.symm, fun k => by rw [h1 k]; rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨o, s⟩, v⟩ ⟨⟨o', s'⟩, v'⟩ e
    dsimp only at e
    subst e
    exact .ret rfl

theorem coinsUnseen : CoinsUnseen := fun _ _ _ F _ W mat n p A E =>
  coinsUnseen_of n p _ (fun a i m h0 h1 => serve_at_start F W mat n p a A i m h0 h1) E
end Refine.NilasRoot.Code
