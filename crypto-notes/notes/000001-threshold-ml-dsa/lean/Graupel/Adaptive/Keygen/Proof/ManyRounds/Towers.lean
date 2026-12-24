import Graupel.Adaptive.Keygen.Proof.ManyRounds.Static
/-! # Many key generations on real messages: the hosts below the two sides, and calls that both answer alike -/
noncomputable section
namespace Graupel.Adaptive.Keygen.ManyRounds
open Classical Finset Function Common Common.Threshold MoulinUnaided.EngineWire
open Moulin.Engine (Crs Echo)
open Graupel.Keygen.Whole.Start (merge merge_right law_left)
open Graupel.Keygen.Whole.Mirror (bind_same map_same)
open Net (Seat Base Far string named)
open Rounds (Joint Table' Tags Pot Tag Toss tossed cells tags tested law_cells)
set_option exponentiation.threshold 512
variable (T : ℕ) {N : ℕ} (J : Joint N) (loads : Table → Prop) {E : Evaluator} (F : Primitives E) (c : Count) (n Q : ℕ) (h : Seat N)

/-- The hosts below the parties' own code and below the layer. -/
abbrev lower := under (Keygen.Links.both (Rounds.ground J) (tossed J h false)) (within T J loads F c Q h)
abbrev upper := under (under (remote T J loads F c n Q h) (keeps fun _ : Tag J => unif Key)) (tossing T J loads F c Q h)
abbrev Left := Halls (N := N) (Stage T J F) × Tab (Two (Wire.Cell.Ans J.late) fun _ : Tag J => Key) × Pot J h
abbrev Right := Pot J h × Tags J × Stat T J loads F c Q h × Table' J
variable {T J F h} (s : Crs (Far N h)) (W : Moulin.Engine.World (Far N h)) (b : Bool) (z : Pot J h)
/-- The later rounds, the oracles, the tags and the tosses z are the same below both sides. -/
def Link (u : Left T J F h) (u' : Right T J loads F c Q h) : Prop :=
  ∃ v t g, u = (v, merge t g, z) ∧ u' = (z, g, state loads c n Q s W b v t)
/-- From states that meet P, the two programs end in results and states that meet P'. -/
def Both {α β : Type} (P : Left T J F h → Right T J loads F c Q h → Prop) (P' : α → β → Left T J F h → Right T J loads F c Q h → Prop)
    (p : Prog _ (Two (Among.Ans T J F) (Rounds.Below.Ans J)) α) (p' : Under T J loads F c Q h β) : Prop := ∀ u u', P u u' →
  Coupled (fun r r' => P' r.1 r'.1 r.2 r'.2) 1 0 (lawWith (lower T J loads F c Q h) p u) (lawWith (upper T J loads F c n Q h) p' u')
variable {loads c n Q s W b z} {α β α' β' : Type} {P P₂ : Left T J F h → Right T J loads F c Q h → Prop}
  {P' : α → β → Left T J F h → Right T J loads F c Q h → Prop} {P'' : α' → β' → Left T J F h → Right T J loads F c Q h → Prop}
theorem Both.pure {a b} (e : ∀ u u', P u u' → P' a b u u') : Both loads c n Q P P' (pure a) (pure b) := fun u u' r => Coupled.pure (e u u' r)
theorem Both.bind {p p' f f'} (e : Both loads c n Q P P' p p') (k : ∀ a b, Both loads c n Q (P' a b) P'' (f a) (f' b)) :
    Both loads c n Q P P'' (p >>= f) (p' >>= f') := fun u u' r => by
  rw [lawWith_seq, lawWith_seq]
  simpa using (e u u' r).bind fun x y q => k x.1 y.1 x.2 y.2 q
theorem Both.map {p p'} {f : α → α'} {f' : β → β'} (e : Both loads c n Q P (fun a b => P'' (f a) (f' b)) p p') :
    Both loads c n Q P P'' (f <$> p) (f' <$> p') := fun u u' r => by
  rw [lawWith_map, lawWith_map]; exact Coupled.map (e u u' r)
theorem Both.mono {P₃ : α → β → Left T J F h → Right T J loads F c Q h → Prop} {p p'} (e : Both loads c n Q P P' p p')
    (i : ∀ u u', P₂ u u' → P u u') (i' : ∀ a b u u', P' a b u u' → P₃ a b u u') : Both loads c n Q P₂ P₃ p p' :=
  fun u u' r => (e u u' (i _ _ r)).mono (fun _ _ => i' _ _ _ _) le_rfl le_rfl
theorem Both.cases {X : Prop} {p p'} (e : X → Both loads c n Q P P' p p') : Both loads c n Q (fun u u' => X ∧ P u u') P' p p' :=
  fun u u' r => e r.1 u u' r.2
theorem Both.some {X : Type} {P : X → _} {p p'} (e : ∀ x, Both loads c n Q (P x) P' p p') : Both loads c n Q (fun u u' => ∃ x, P x u u') P' p p' :=
  fun u u' ⟨x, r⟩ => e x u u' r
/-- Equal results, and the relation P again. -/
abbrev Keeps (P : Left T J F h → Right T J loads F c Q h → Prop) (p) (p' : Under T J loads F c Q h α) := Both loads c n Q P (fun a b u u' => a = b ∧ P u u') p p'
theorem keeps_each {m : ℕ} {f f'} (e : ∀ i : Fin m, Keeps (n := n) (Q := Q) (α := α) P (f i) (f' i)) : Keeps (n := n) (Q := Q) P (each m f) (each m f') := by
  induction m with
  | zero => exact .pure fun _ _ r => ⟨rfl, r⟩
  | succ m ih =>
    refine (e 0).bind fun _ _ => .cases fun q => (ih fun i => e i.succ).bind fun _ _ => .cases fun q' => ?_
    exact .pure fun _ _ r => ⟨q ▸ q' ▸ rfl, r⟩
theorem both_sample (μ : PMF α) : Both loads c n Q P (fun a b u u' => (a = b ∧ a ∈ μ.support) ∧ P u u') (sample μ) (sample μ) :=
  fun u u' r => map_same μ fun _ m => ⟨⟨rfl, m⟩, r⟩

/-! ## Calls -/
theorem law_static (x : Static T J loads F c Q h) (g : Tags J) (y) : lawWith (upper T J loads F c n Q h) (static T J loads F c Q h x) (z, g, y) =
    (remote T J loads F c n Q h x y).map fun r => (r.1, z, g, r.2) := by
  rw [static, lawWith_call]
  simp only [under, tossing, keeps, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem keeps_tag (x : Tag J) : Keeps (n := n) (Q := Q) (Link loads c n Q s W b z) ((own T J F (string s)).tag x) ((far T J loads F c Q h (string s)).tag x) := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  simp only [own, far, lawWith_call, under, within, tossing, keeps, lawWith_map, Keygen.Links.both, PMF.map_comp]
  rcases e : g x with _ | y
  · rw [show Rounds.ground J (.inr x) (merge t g) = _ from ro_none _ (z := Sum.inr x) (T := merge t g) e]
    simp only [lawWith_map, lawWith_sample, PMF.map_comp]
    exact map_same _ fun y _ => ⟨rfl, v, t, _, congrArg (v, ·, z) (merge_right (i := fun _ _ => propDecidable _) t g x (some y)).symm, rfl⟩
  · rw [show Rounds.ground J (.inr x) (merge t g) = _ from ro_some _ (z := Sum.inr x) (T := merge t g) e]
    simp only [lawWith, PMF.pure_map, Pure.pure]
    exact Coupled.pure ⟨rfl, v, t, g, rfl, rfl⟩
/-- A call of the later rounds that does not seat h. -/
theorem keeps_later (x : Among T J F) (ne : ∀ a y, x ≠ .seat a h.party y) :
    Keeps (n := n) (Q := Q) (Link loads c n Q s W b z) (call (Sum.inl x)) (onward T J loads F c Q h x) := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have e : within T J loads F c Q h (.inl x) v = cells J (halls T J loads F Q h.party x v) := by
    cases x <;> first | rfl | exact if_neg fun q => ne _ _ (congrArg (Among.seat _ · _) q)
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((lawWith_call ..).trans ((congrArg (PMF.map _) ((congrArg (lawWith _ · _) e).trans
    (law_cells ..))).trans (PMF.map_comp ..))) ((lawWith_map ..).trans ((congrArg (PMF.map _) ((law_static ..).trans
      ((congrArg (PMF.map _) (remote_base ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))) ?_
  exact map_same _ fun r _ => ⟨rfl, _, _, _, rfl, rfl⟩
/-- A call of the tosses other than a late opening. -/
theorem both_toss (x : Toss J) (plain : ∀ s j d y, x = .reveal s j d → z.vowed (s, j) ≠ some (y, none)) :
    Both loads c n Q (Link loads c n Q s W b z) (fun a a' u u' => a = a' ∧ ∃ z', (a, z') ∈ (tossed J h false x z).support ∧ Link loads c n Q s W b z' u u')
      ((own T J F (string s)).toss x) ((far T J loads F c Q h (string s)).toss x) := by
  rintro _ _ ⟨v, t, g, rfl, rfl⟩
  have e : tossing T J loads F c Q h (.inr x) z = sample (tossed J h false x z) := by
    cases x <;> try rfl
    rename_i s j d
    rw [tossing]
    split
    · exact absurd ‹_› (plain _ _ _ _ rfl)
    · rfl
  simp only [own, far, lawWith_call, under, within, e, lawWith_map, lawWith_sample, Keygen.Links.both, PMF.map_comp]
  exact map_same _ fun r m => ⟨rfl, r.2, m, v, t, g, rfl, rfl⟩
theorem keeps_tags (l i e d x) : Keeps (n := n) (Q := Q) (Link loads c n Q s W b z) (tags (own T J F (string s)).tag l i e d x)
    (tags (far T J loads F c Q h (string s)).tag l i e d x) := keeps_each fun j => by
  split_ifs; exacts [keeps_tag _, .pure fun _ _ r => ⟨rfl, r⟩]
theorem keeps_tested (C l i e d x y) : Keeps (n := n) (Q := Q) (Link loads c n Q s W b z) (tested (own T J F (string s)).tag C l i e d x y)
    (tested (far T J loads F c Q h (string s)).tag C l i e d x y) := .map <| (keeps_each fun j => by
  split_ifs
  exacts [.map ((keeps_tag _).mono (fun _ _ => id) fun _ _ _ _ r => ⟨r.1 ▸ rfl, r.2⟩), .pure fun _ _ r => ⟨rfl, r⟩]).mono (fun _ _ => id)
    fun _ _ _ _ r => ⟨r.1 ▸ rfl, r.2⟩
theorem law_watch (hN : N ≤ 128) (i d) (w' : Net.World N) (m) (s W b v t) (z : Pot J h) (g : Tags J) :
    lawWith (upper T J loads F c n Q h) (watch T J loads F c Q h i d w' m) (z, g, state loads c n Q s W b v t) =
      .pure (Rounds.watched h w' i d m W, z, g, state loads c n Q s W b v t) := by
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((law_static ..).trans ((congrArg (PMF.map _) (remote_look ..)).trans
    (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_))
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((law_static ..).trans ((congrArg (PMF.map _)
    (remote_coin hN s W b v t (e := .final) (fun e => nomatch e) d)).trans (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_))
  refine congrArg (fun x => PMF.pure (x, z, g, state loads c n Q s W b v t)) ?_
  rcases m with _ | m
  · rfl
  simp only [Rounds.watched, Option.elim_some, List.getElem?_map, Option.bind_map, comp_def]
  split_ifs with a b <;> first | rfl | simp_all
end Graupel.Adaptive.Keygen.ManyRounds
