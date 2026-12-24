import Graupel.Adaptive.Keygen.Proof.RoundsBack.Natives.Far
import Graupel.Adaptive.Keygen.Proof.Rounds.Couples
/-! # Part (b) on real messages: the hosts below the parties' own code and below the cell, and calls that both answer alike -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Native
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor Echo FirstDraws)
open Graupel.Keygen.Links (Hosting)
open Graupel.Keygen.Whole.Mirror (bind_same map_same of_left)
open Net (Seat Base Far World string named)
open Net.Exact (Stat state)
open Rounds (Tags Pot Toss Tag tossed tossing tags)
set_option exponentiation.threshold 512
variable {T N : ℕ} {J : Rounds.Joint N} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (c : Count) {h : Seat N} {σ : Type}
  (lo : Hosting (Asked.Ans (Λ := J.late) (T := T) (N := N) (F := F)) σ) (s : Crs (Far N h)) (π : Trapdoor (Far N h)) (C : Finset Party)

abbrev lower := under lo (porch T J F h false (string s) π C)
variable (h) in
abbrev upper := under (under (remote loads c 1 h lo) (keeps fun _ : Tag J => unif Key)) (tossing T J loads F c h)
abbrev Firsts (N : ℕ) := Seat N → List (Option (FirstDraws (Base N)))
variable (J h σ) in
abbrev Left := Porch J h × σ
variable (J h σ) in
abbrev Right := Pot J h × Tags J × Stat h σ
/-- The later rounds, the tags and the tosses z are the same below both sides. -/
def Link (W : Moulin.Engine.World (Far N h)) (z : Pot J h) (f : Firsts N) (u : Left J h σ) (u' : Right J h σ) : Prop :=
  ∃ g v t, u = ((z, g, f, v), t) ∧ u' = (z, g, state s π W t)
/-- From states that meet P, the two programs end in results and states that meet P'. -/
def Both {α β : Type} (P : Left J h σ → Right J h σ → Prop) (P' : α → β → Left J h σ → Right J h σ → Prop)
    (p : Prog (Calls T F J) (Calls.Ans T F J) α) (p' : Rounds.Under T J loads F c h β) : Prop := ∀ u u', P u u' →
  Coupled (fun r r' => P' r.1 r'.1 r.2 r'.2) 1 0 (lawWith (lower lo s π C) p u) (lawWith (upper loads c h lo) p' u')
variable {loads c lo s π C} {W : Moulin.Engine.World (Far N h)} {z : Pot J h} {f : Firsts N} {w : World N} {α β α' β' : Type}
  {P P₂ : Left J h σ → Right J h σ → Prop} {P' : α → β → Left J h σ → Right J h σ → Prop} {P'' : α' → β' → Left J h σ → Right J h σ → Prop}
theorem Both.pure {a b} (e : ∀ u u', P u u' → P' a b u u') : Both loads c lo s π C P P' (pure a) (pure b) := fun u u' r => Coupled.pure (e u u' r)
theorem Both.bind {p p' f f'} (e : Both loads c lo s π C P P' p p') (k : ∀ a b, Both loads c lo s π C (P' a b) P'' (f a) (f' b)) :
    Both loads c lo s π C P P'' (p >>= f) (p' >>= f') := fun u u' r => by
  rw [lawWith_seq, lawWith_seq]
  simpa using (e u u' r).bind fun x y q => k x.1 y.1 x.2 y.2 q
theorem Both.map {p p'} {f : α → α'} {f' : β → β'} (e : Both loads c lo s π C P (fun a b => P'' (f a) (f' b)) p p') :
    Both loads c lo s π C P P'' (f <$> p) (f' <$> p') := fun u u' r => by
  rw [lawWith_map, lawWith_map]; exact Coupled.map (e u u' r)
theorem Both.mono {P₃ : α → β → Left J h σ → Right J h σ → Prop} {p p'} (e : Both loads c lo s π C P P' p p')
    (i : ∀ u u', P₂ u u' → P u u') (i' : ∀ a b u u', P' a b u u' → P₃ a b u u') : Both loads c lo s π C P₂ P₃ p p' :=
  fun u u' r => (e u u' (i _ _ r)).mono (fun _ _ => i' _ _ _ _) le_rfl le_rfl
theorem Both.cases {X : Prop} {p p'} (e : X → Both loads c lo s π C P P' p p') : Both loads c lo s π C (fun u u' => X ∧ P u u') P' p p' :=
  fun u u' r => e r.1 u u' r.2
theorem Both.some {X : Type} {P : X → _} {p p'} (e : ∀ x, Both loads c lo s π C (P x) P' p p') :
    Both loads c lo s π C (fun u u' => ∃ x, P x u u') P' p p' := fun u u' ⟨x, r⟩ => e x u u' r
/-- Equal results, and the relation P again. -/
abbrev Keeps (P : Left J h σ → Right J h σ → Prop) (p) (p' : Rounds.Under T J loads F c h α) :=
  Both loads c lo s π C P (fun a b u u' => a = b ∧ P u u') p p'
theorem keeps_each {m : ℕ} {f f'} (e : ∀ i : Fin m, Keeps (lo := lo) (s := s) (π := π) (C := C) (loads := loads) (c := c) (α := α) P (f i) (f' i)) :
    Keeps (lo := lo) (s := s) (π := π) (C := C) P (each m f) (each m f') := by
  induction m with
  | zero => exact .pure fun _ _ r => ⟨rfl, r⟩
  | succ m ih =>
    refine (e 0).bind fun _ _ => .cases fun q => (ih fun i => e i.succ).bind fun _ _ => .cases fun q' => ?_
    exact .pure fun _ _ r => ⟨q ▸ q' ▸ rfl, r⟩
theorem of_right {α β : Type} {Rel : α → β → Prop} (p : PMF α) {q : PMF β} (e : ∀ b ∈ q.support, ∀ a, Rel a b) : Coupled Rel 1 0 p q :=
  NetBack.flip (of_left _ e)

/-! ## Calls -/
theorem law_static (x : Rounds.Static T J loads F c h) (g : Tags J) (y) : lawWith (upper loads c h lo) (Rounds.static T J loads F c h x) (z, g, y) =
    (remote loads c 1 h lo x y).map fun r => (r.1, z, g, r.2) := by
  rw [Rounds.static, lawWith_call]
  simp only [under, tossing, keeps, lawWith_map, lawWith_call, PMF.map_comp]
  rfl
theorem keeps_tag (x : Tag J) : Keeps (lo := lo) (s := s) (π := π) (C := C) (Link s π W z f) ((near T F J (string s) w).tag x)
    ((far T loads F c J h (string s)).tag x) := by
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  simp only [near, far, Rounds.far, lawWith_call, under, porch, tossing, keeps, lawWith_map, PMF.map_comp]
  rcases e : g x with _ | y
  · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]
    exact map_same _ fun y _ => ⟨rfl, _, v, t, rfl, by simp only [comp_apply]⟩
  · simp only [Option.elim_some, lawWith, PMF.pure_map, Pure.pure]
    exact Coupled.pure ⟨rfl, g, v, t, rfl, rfl⟩
/-- A call of the later rounds that does not seat h. -/
theorem keeps_later (x : Wire.Call J.late T N F) (ne : ∀ y, x ≠ .seat h.party y) :
    Both loads c lo s π C (Link s π W z f) (fun a a' u u' => (a = a' ∧ ∃ t, ∃ r ∈ (lo (.inl x) t).support, r.1 = a) ∧ Link s π W z f u u')
      (call (Sum.inl x)) (Rounds.onward T J loads F c h x) := by
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  have e : porch T J F h false (string s) π C (.inl x) (z, g, f, v) = (·, z, g, f, v) <$> call (R := Asked.Ans) (.inl x) := by
    cases x <;> first | rfl | exact congrArg (_ <$> ·) (if_neg fun q => ne _ (congrArg (Wire.Call.seat · _) q))
  refine Eq.mpr (congrArg₂ (Coupled _ 1 0) ((lawWith_call ..).trans ((congrArg (PMF.map _) ((congrArg (lawWith _ · _) e).trans
    ((lawWith_map ..).trans (congrArg (PMF.map _) (lawWith_call ..))))).trans (PMF.map_comp ..)))
    ((lawWith_map ..).trans ((congrArg (PMF.map _) ((law_static ..).trans
      ((congrArg (PMF.map _) (far_base ..)).trans (PMF.map_comp ..)))).trans (PMF.map_comp ..)))) ?_
  exact map_same _ fun r m => ⟨⟨rfl, t, r, m, rfl⟩, _, _, _, rfl, rfl⟩
/-- A call of the tosses other than a late opening. -/
theorem both_toss (x : Toss J) (plain : ∀ s j d y, x = .reveal s j d → z.vowed (s, j) ≠ some (y, none)) :
    Both loads c lo s π C (Link s π W z f) (fun a a' u u' => a = a' ∧ ∃ z', (a, z') ∈ (tossed J h false x z).support ∧ Link s π W z' f u u')
      ((near T F J (string s) w).toss x) ((far T loads F c J h (string s)).toss x) := by
  rintro _ _ ⟨g, v, t, rfl, rfl⟩
  have e : tossing T J loads F c h (.inr x) z = sample (tossed J h false x z) := by
    cases x <;> try rfl
    rename_i s j d
    rw [tossing]
    split
    · exact absurd ‹_› (plain _ _ _ _ rfl)
    · rfl
  simp only [near, far, Rounds.far, lawWith_call, under, porch, e, lawWith_map, lawWith_sample, PMF.map_comp]
  exact map_same _ fun r m => ⟨rfl, r.2, m, g, v, t, rfl, rfl⟩
theorem keeps_tags (l i e d x) : Keeps (lo := lo) (s := s) (π := π) (C := C) (Link s π W z f) (tags (near T F J (string s) w).tag l i e d x)
    (tags (far T loads F c J h (string s)).tag l i e d x) := keeps_each fun j => by
  split_ifs; exacts [keeps_tag _, .pure fun _ _ r => ⟨rfl, r⟩]
theorem keeps_tested (C' l i e d x y) : Keeps (lo := lo) (s := s) (π := π) (C := C) (Link s π W z f)
    (Rounds.tested (near T F J (string s) w).tag C' l i e d x y) (Rounds.tested (far T loads F c J h (string s)).tag C' l i e d x y) := .map <| (keeps_each fun j => by
  split_ifs
  exacts [.map ((keeps_tag _).mono (fun _ _ => id) fun _ _ _ _ r => ⟨r.1 ▸ rfl, r.2⟩), .pure fun _ _ r => ⟨rfl, r⟩]).mono (fun _ _ => id)
    fun _ _ _ _ r => ⟨r.1 ▸ rfl, r.2⟩
theorem law_watch (hN : N ≤ 128) (i d) (w' : World N) (m) (t : σ) (g : Tags J) :
    lawWith (upper loads c h lo) (Rounds.watch T J loads F c h i d w' m) (z, g, state s π W t) =
      .pure (Rounds.watched h w' i d m W, z, g, state s π W t) := by
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((law_static ..).trans ((congrArg (PMF.map _) (far_look ..)).trans
    (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_))
  refine (lawWith_seq ..).trans ((congrArg (PMF.bind · _) ((law_static ..).trans ((congrArg (PMF.map _)
    (far_coin hN s π W t (e := .final) (fun e => nomatch e) d)).trans (PMF.pure_map ..)))).trans ((PMF.pure_bind ..).trans ?_))
  refine congrArg (fun x => PMF.pure (x, z, g, state s π W t)) ?_
  rcases m with _ | m
  · rfl
  simp only [Rounds.watched, Option.elim_some, List.getElem?_map, Option.bind_map, comp_def]
  split_ifs with a b <;> first | rfl | simp_all
end Graupel.Adaptive.Keygen.RoundsBack.Native
