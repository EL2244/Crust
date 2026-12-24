import Glaze.Game.Quantum.Proof.Pool.Secrets
/-! # Points under seeds: what the lists keep while no flag is up -/
noncomputable section
namespace Glaze.Game.Quantum.Pool.Seeds.Apart
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Common.Hop (Keyed.Call Keyed.Cell Keyed.Call.Reply Keyed.Cell.Ans Keyed.Cell.law)
open Finset hiding image
open Hybrid (PadOp Rest)
open Sides (Hosts boxed)
open scoped ENNReal
variable {Γ : Setting} {α Z : Type} {V : Z → Type} {C : Finset (Party Γ.ρ)} {Qa Qs Qr m : ℕ}

/-- The seed of a known point is written, with the views under it. -/
def Done (b : Lists Γ) (k : Bool) (p : Sheet Γ) (z : {z : Ora₂ Γ // z.Ans = Dig}) : Prop :=
  ∃ v, b.written z.1 = some v ∧ ∀ y ∈ p.views k (cast z.2 v), b.written y ≠ none
/-- The points of seeds that are written. -/
def roots (b : Lists Γ) : Set (Ora₂ Γ) := {z | seedOf z = none ∧ b.written z ≠ none}
/-- Each written seed belongs to a list of the scene. -/
def Owned (w : Scene Γ) (b : Lists Γ) : Prop := ∀ z ∈ roots b, ∃ k id i p z', w.sheet k id i = some p ∧ target b k id p = some z' ∧ z'.1 = z
structure Sound (top n c : ℕ) (w : Scene Γ) (b : Bureau Γ) : Prop where
  knows : Knows w b
  found : ∀ x, b.found x ≠ none → x ∈ b.listed
  done : ∀ k id i p z, w.sheet k id i = some p → target b.toLists k id p = some z → Done b.toLists k p z
  owned : Owned w b.toLists
  count : c ≤ (roots b.toLists).encard
  listed : b.listed.encard + n ≤ top
variable {top n n' c : ℕ} {w w' : Scene Γ} {b b' : Bureau Γ} {k : Bool} {id : B32} {i : Party Γ.ρ} {p : Sheet Γ} {h : Label Γ}
theorem sound_start (K bad) : Sound top top 0 (scene {}) ({ K := K, bad := bad } : Bureau Γ) :=
  ⟨knows_start K bad, fun _ e => (e rfl).elim, fun k _ _ _ _ e => (by cases k <;> cases e), fun _ e => (e.2 rfl).elim, by simp, by simp⟩
theorem Sound.down (s : Sound top n c w b) (l : n' ≤ n) : Sound top n' c w b :=
  { s with listed := le_trans (by gcongr) s.listed }
theorem Sound.same (s : Sound top n c w b) (e : b'.toLists = b.toLists) (e' : b'.salts = b.salts) (e'' : b'.listed = b.listed) : Sound top n c w b' :=
  ⟨⟨e ▸ s.knows.made, e' ▸ s.knows.salts, e ▸ s.knows.opened, e ▸ s.knows.held⟩, e ▸ e'' ▸ s.found, e ▸ s.done, e ▸ s.owned, e ▸ s.count, e'' ▸ s.listed⟩
/-- A step that keeps what is written and the points of the lists. -/
theorem Sound.moved (s : Sound top n c w b) (u : Knows w' b') (sheet : w'.sheet = w.sheet) (written : b'.written = b.written)
    (same : ∀ k id i p, w.sheet k id i = some p → target b'.toLists k id p = target b.toLists k id p) (found : ∀ x, b'.found x ≠ none → x ∈ b'.listed)
    (listed : b'.listed.encard + n' ≤ top) : Sound top n' c w' b' := by
  refine ⟨u, found, fun k id i p z e t => ?_, fun z m => ?_, by simpa only [roots, written] using s.count, listed⟩
  · rw [sheet] at e
    simpa only [Done, written] using s.done k id i p z e (same k id i p e ▸ t)
  · obtain ⟨k, id, i, p, z', e, t, r⟩ := s.owned z (by simpa only [roots, written] using m)
    exact ⟨k, id, i, p, z', sheet ▸ e, (same k id i p e).trans t, r⟩
theorem Sound.took (s : Sound top (n + n') c w b) {l f} (t : Took b.made l b.found f) (short : l.length ≤ n') : Sound top n c w (took b l f) := by
  refine s.moved (s.knows.took t) rfl rfl (fun _ _ _ _ e => s.knows.target_took t e) (fun x u => ?_) (le_trans ?_ s.listed)
  · by_cases m : x ∈ l
    exacts [.inl m, .inr (s.found x (t.new x m ▸ u))]
  · have : ({x | x ∈ l} : Set _).encard ≤ n' := by
      rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le l).trans short
    refine (add_le_add (Set.encard_union_le ..) le_rfl).trans ?_
    push_cast
    calc _ ≤ (n' : ℕ∞) + b.listed.encard + n := by gcongr
      _ = _ := by ring
theorem Sound.fixing (s : Sound top n c w b) (m : w.made h = none) (o : h ∉ w.shown) {x v} (new : (h, v) ∉ b.listed) :
    Sound top n c { w with made := update w.made h (some v) } (fixing 6 b h x v) := by
  refine s.moved (s.knows.fixing m x v) rfl rfl (fun k id i p e => target_congr fun l u => ?_) s.found s.listed
  refine (secret_fixing (s.knows.made ▸ m) (s.knows.opened h o) x v).resolve_right fun ⟨a, d, _⟩ => ?_
  have := s.knows.held k id i p e k l u
  rw [a, d] at this
  exact this.elim (fun u => by simp [s.knows.made, m] at u) fun u => new (s.found _ u)
theorem Sound.showing (s : Sound top n c w b) (two : h.1 = 2) (r) : Sound top n c { w with shown := insert h w.shown } (showing 6 b h r) :=
  s.moved (s.knows.showing r) rfl rfl (fun k _ _ _ _ => target_showing_other fun l e => by subst e; cases k <;> cases two) s.found s.listed
theorem seedOf_point (p : Sheet Γ) (k id x) : seedOf (p.point k id x).1 = none := by cases k <;> rfl
theorem seedOf_target {s : Lists Γ} {z} (e : target s k id p = some z) : seedOf z.1 = none := by
  obtain ⟨x, -, rfl⟩ := target_some.1 e; exact seedOf_point ..
theorem point_inj {p' : Sheet Γ} {k' id' x x'} (e : (p.point k id x).1 = (p'.point k' id' x').1) :
    k = k' ∧ id = id' ∧ ∀ l ∈ p.set, l ∈ p'.set ∧ p.cms k l = p'.cms k l := by
  cases k <;> cases k' <;> simp only [Sheet.point, Ora₂.toss.injEq, Ora₂.checkSeed.injEq, reduceCtorEq] at e
  · refine ⟨rfl, e.2.1, fun l m => ?_⟩
    have := congrFun e.2.2 l
    simp only [onSet, if_pos m] at this
    split_ifs at this with u
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨u, this.2.1⟩
  · refine ⟨rfl, e.1, fun l m => ?_⟩
    have := congrFun e.2.2 l
    simp only [onSet, if_pos m] at this
    split_ifs at this with u
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    exact ⟨u, this.1⟩
/-- The point of a list with an unknown secret is not written. -/
theorem Owned.unwritten {s : Lists Γ} (o : Owned w s) (m : i ∈ p.set) (u : s.secret (kind k, id, i) (p.cms k i) = none) (x) :
    s.written (p.point k id x).1 = none := by
  by_contra e
  obtain ⟨k', id', i', p', z, -, t, r⟩ := o _ ⟨seedOf_point .., e⟩
  obtain ⟨x', a, rfl⟩ := target_some.1 t
  obtain ⟨rfl, rfl, d⟩ := point_inj r.symm
  have := a i (d i m).1
  rw [← (d i m).2, u] at this; cases this
/-- After a secret has opened, the point of a list is done or not written. -/
theorem Sound.opened (s : Sound top n c w b) (o : w.Opens Qr w' k id i p) {r k' id' i' p' z} (e : w'.sheet k' id' i' = some p')
    (t : target (Seeds.showing 6 b (kind k, id, i) r).toLists k' id' p' = some z) :
    Done b.toLists k' p' z ∨ (k', id') = (k, id) ∧ b.written z.1 = none := by
  have m : b.made (kind k, id, i) = some (p.cms k i) := s.knows.made ▸ o.own.2
  have op := s.knows.opened _ o.fresh
  rcases o.sheet e with e | ⟨d, rfl⟩
  · by_cases d : (k', id') = (k, id)
    · cases d
      rcases target_showing (by simp [m]) op t with t | ⟨a, u, x, -, rfl, -⟩
      exacts [.inl (s.done _ _ _ _ _ e t), .inr ⟨rfl, s.owned.unwritten a u x⟩]
    · refine .inl (s.done _ _ _ _ _ e ((target_showing_other fun l u => d ?_).symm.trans t))
      obtain ⟨a, rfl, -⟩ : kind k = kind k' ∧ id = id' ∧ i = l := by simpa using u
      cases k <;> cases k' <;> first | rfl | cases a
  · cases d
    obtain ⟨x, -, rfl⟩ := target_some.1 t
    exact .inr ⟨rfl, s.owned.unwritten o.own.1 (secret_own (level := 6) m op r).1 x⟩
theorem Sound.owned_opened (s : Sound top n c w b) (o : w.Opens Qr w' k id i p) (r) : Owned w' (Seeds.showing 6 b (kind k, id, i) r).toLists := fun z m =>
  let ⟨k', id', i', p', z', e, t, u⟩ := s.owned z m
  ⟨k', id', i', p', z', o.keep e, target_showing_keep (by simp [s.knows.made, o.own.2]) (s.knows.opened _ o.fresh) t, u⟩
theorem Owned.few {s : Lists Γ} (o : Owned w s) (f : w.Fine Qr) : (roots s).encard ≤ (2 * Qr : ℕ) := by
  let g (x : Bool × B32 × Party Γ.ρ) : Ora₂ Γ := ((w.sheet x.1 x.2.1 x.2.2).bind (target s x.1 x.2.1)).elim (.link 0) (·.1)
  have : roots s ⊆ g '' sheets w := fun z m =>
    let ⟨k, id, i, p, z', e, t, u⟩ := o z m
    ⟨(k, id, i), by simp [sheets, e], by simp [g, e, t, u]⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le ..).trans ?_)
  rw [← (Set.toFinite _).cast_ncard_eq]; exact_mod_cast f.sheets

end Glaze.Game.Quantum.Pool.Seeds.Apart
