-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceCore`.
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceBase
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceSim
open MoulinMajority Moulin
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β : Type}

theorem fixed_sample {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) : fixed g (sample p : Prog Z V β) = p := PMF.bind_pure p
abbrev Shown (s : HiddenStore G) (x : Place) : Prop := x.1 = 2 ∧ x.2.1 ∈ s.disclosed.map (·.1) ∨ x.1 = 1 ∧ x.2.1 ∈ s.shownPairs.map (·.1)
/-- The labels at which a point may be fixed in another way than by its draws. -/
def Side (w : Bytes) : Prop := w ∈ ["dither", "draw", "pair", "run", "source"].map label
/-- A point whose first bytes a fall may fix. -/
def Head (x : Place) : Prop := x.1 ≠ 2 ∧ x.2.2.1 ∈ ["pair", "run", "source"].map label
/-- A point at which the two stores may differ. -/
def Inner (x : Place) : Prop := (x.1 = 1 ∨ x.1 = 2) ∧ x.2.2.1 ∉ ["key", "seed", "pair", "run", "source"].map label
theorem Inner.head {x} (a : Inner x) : ¬ Head x := fun h => a.2 (List.map_subset _ (by simp) h.2)
def At (x : Place) (h : Bool) : Prop := x.1 = 2 → ∃ sp w, StreamId.input sp = some w ∧ x.2.2 = (label w.1, encode w.2) ∧ sp.2.1 = h
def Has (s : HiddenStore G) (x : Place) (h : Bool) (v : Drawn) : Prop := s.fixed.lookup x = some (.draws (modulus h) v, 0) ∧ InRange h v
theorem At.eq {x h h'} (a : At x h) (b : At x h') (two : x.1 = 2) : h = h' := by
  obtain ⟨sp, w, i, e, rfl⟩ := a two; obtain ⟨sp', w', i', e', rfl⟩ := b two
  rw [e, Prod.mk.injEq] at e'; rw [Byte.inputs_apart _ _ _ _ i i' e'.1 e'.2]
def plus (h : Bool) (w u : Drawn) : Drawn := fun n => (w n + u n) % modulus h
theorem flat_plus (h : Bool) (u : Drawn) : (MoulinHelped.HiddenStore.flat h).map (plus h · u) = MoulinHelped.HiddenStore.flat h := by
  cases h
  · simp only [MoulinHelped.HiddenStore.flat, Bool.false_eq_true, if_false]
    conv_rhs => rw [← unif_equiv (Equiv.addRight fun n => (u n : Fp))]
    simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => funext fun n => by
      show _ = (v n + (u n : Fp)).val
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]; rfl)
  · simp only [MoulinHelped.HiddenStore.flat, if_true]
    conv_rhs => rw [← unif_equiv (Equiv.addRight fun n => (u n : Fq))]
    simp only [PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => funext fun n => by
      show _ = (v n + (u n : Fq)).val
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]; rfl)
theorem Has.eq {s : HiddenStore G} {x h h' v v'} (a : Has s x h v) (b : Has s x h' v') : h = h' ∧ v = v' := by
  have := a.1.symm.trans b.1
  simp only [Option.some.injEq, Prod.mk.injEq, Stated.draws.injEq, and_true] at this
  refine ⟨?_, this.2⟩
  have m := congrArg (le 8) this.1
  cases h <;> cases h'
  exacts [rfl, (Byte.le8_ne m.symm).elim, (Byte.le8_ne m).elim, rfl]
def Shifted (t : Tri G) (p q : Place) : Prop := t.1.fixed.lookup p = none ∧ t.2.1.fixed.lookup p = none ∨
  ∃ h w u, Has t.1 p h (plus h w u) ∧ Has t.2.1 p h w ∧ Has t.1 q h u
theorem Shifted.of {t t' : Tri G} {p q} (h : Shifted t p q) (a : t'.1.fixed.lookup p = t.1.fixed.lookup p)
    (b : t'.2.1.fixed.lookup p = t.2.1.fixed.lookup p) (g : ∀ x y, t.1.fixed.lookup x = some y → t'.1.fixed.lookup x = some y) : Shifted t' p q :=
  h.imp (fun u => ⟨a ▸ u.1, b ▸ u.2⟩) fun ⟨f, w, u, x, y, z⟩ => ⟨f, w, u, ⟨a ▸ x.1, x.2⟩, ⟨b ▸ y.1, y.2⟩, g _ _ z.1, z.2⟩
structure Core (S : Place → Place → Prop) (Fl : Finset (Party G)) (K : List (SessionId G)) (O : Place → Ent G → Prop) (U D : Place → Prop) (t : Tri G) : Prop where
  same : t.2.1 = { t.1 with fixed := t.2.1.fixed }
  look : ∀ x, (∀ q, ¬ S x q) → t.2.1.fixed.lookup x = t.1.fixed.lookup x ∨ t.2.1.fixed.lookup x = none ∧ ¬ Shown t.1 x ∧ ((∃ e, O x e) ∨ D x)
  held : ∀ x e y, O x e → t.1.fixed.lookup x = some y →
    ∃ v, y = (.draws (modulus e.2.2.2.2) v, 0) ∧ ∀ T ∈ t.2.2.support, valE T e = v
  keys : ∀ T ∈ t.2.2.support, ∀ J, (T.lookup J).isSome ↔ J ∈ K
  free : ∀ e, (∀ x, O x e → t.1.fixed.lookup x = none) → e.2.1 ∉ Fl → e.2.2.1 ∉ Fl → Free t.2.2 e
  used : ∀ x, (t.1.fixed.lookup x).isSome → U x ∨ Head x ∨ ∃ q, S x q
  good : ∀ x y, t.1.fixed.lookup x = some y → Side x.2.2.1 ∨ ∃ h v, y = (.draws (modulus h) v, 0) ∧ InRange h v ∧ At x h
  lab : ∀ x, (∃ e, O x e) ∨ D x → Inner x
  shift : ∀ p q, S p q → (p.1 = 1 ∧ p.2.2.1 = label "pad" ∧ ¬ Shown t.1 p ∧ ∀ e, ¬ O p e) ∧ Shifted t p q
def Grow (s s' : HiddenStore G) : Prop := s' = { s with fixed := s'.fixed } ∧ ∀ x y, s.fixed.lookup x = some y → s'.fixed.lookup x = some y
theorem Grow.refl (s : HiddenStore G) : Grow s s := ⟨rfl, fun _ _ h => h⟩
theorem Grow.trans {s s' s'' : HiddenStore G} (h : Grow s s') (h' : Grow s' s'') : Grow s s'' :=
  ⟨by rw [h'.1, h.1], fun x y e => h'.2 x y (h.2 x y e)⟩
theorem Has.grow {s s' : HiddenStore G} {x h v} (a : Has s x h v) (h' : Grow s s') : Has s' x h v := ⟨h'.2 _ _ a.1, a.2⟩
theorem lookup_snoc {A B : Type} [BEq A] [LawfulBEq A] (l : List (A × B)) (x y : A) (b : B) :
    (l ++ [(x, b)]).lookup y = (l.lookup y).or (if y = x then some b else none) := by
  rw [List.lookup_append]; congr 1
  by_cases c : y = x
  · simp [c]
  · have : (y == x) = false := by simpa using c
    simp [List.lookup_cons, this, c]
theorem grow_snoc (s : HiddenStore G) (l) : Grow s { s with fixed := s.fixed ++ l } :=
  ⟨rfl, fun x y e => by simp only [List.lookup_append, e, Option.some_or]⟩
variable {S S' : Place → Place → Prop} {Fl : Finset (Party G)} {K : List (SessionId G)} {O O' : Place → Ent G → Prop} {U D U' D' : Place → Prop} {t : Tri G} {g : Fixed} {x : Vault G}
theorem Core.shown (c : Core S Fl K O U D t) : t.2.1.disclosed = t.1.disclosed := by rw [c.same]
theorem Core.shown' (c : Core S Fl K O U D t) (p) : t.2.1.Shown p = t.1.Shown p := by rw [c.same]; rfl
theorem Core.free_of (c : Core S Fl K O U D t) {p : Place} (h : Shown t.1 p ∨ p.1 ≠ 1) (q) : ¬ S p q := fun u => by
  obtain ⟨⟨a, -, b, -⟩, -⟩ := c.shift p q u; exact h.elim b (· a)
theorem Core.own (c : Core S Fl K O U D t) {p : Place} (h : Shown t.1 p ∨ ¬ ((∃ e, O p e) ∨ D p)) (ns : ∀ q, ¬ S p q) : t.2.1.own p = t.1.own p := by
  unfold HiddenStore.own; rw [(c.look p ns).resolve_right fun u => h.elim u.2.1 (· u.2.2)]
theorem Core.outer (c : Core S Fl K O U D t) {p : Place} (h : p.1 = 0 ∨ p.1 = 3) : t.2.1.own p = t.1.own p :=
  c.own (.inr fun q => by have := (c.lab p q).1; omega) (c.free_of (.inr (by omega)))
theorem Core.ask (c : Core S Fl K O U D t) (f : Fun) : t.2.1.ask f = t.1.ask f := by
  have o : t.2.1.opened = t.1.opened := by rw [c.same]
  have sp : t.2.1.shownPairs = t.1.shownPairs := by rw [c.same]
  have ko : t.2.1.kemOf = t.1.kemOf := by rw [c.same]; rfl
  cases f with
  | g w y =>
    simp only [HiddenStore.ask, c.shown, o]
    split
    · exact c.outer (.inr rfl)
    · split
      · next p e => exact c.own (.inl (.inl ⟨rfl, List.mem_map_of_mem (List.mem_of_find?_eq_some e)⟩)) (c.free_of (.inr (show (2 : Fin 4) ≠ 1 by decide)))
      · rfl
  | prf key w y =>
    simp only [HiddenStore.ask, sp, ko]
    split
    · next p e =>
      split_ifs at e
      · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact c.outer (.inl rfl)
      · obtain ⟨a, e', rfl⟩ := Option.map_eq_some_iff.1 e
        have sh : Shown t.1 (1, a.1, w, y) := .inr ⟨rfl, List.mem_map_of_mem (List.mem_of_find?_eq_some e')⟩
        exact c.own (.inl sh) (c.free_of (.inl sh))
    · rfl
  | hash => rfl
theorem Core.mono (c : Core S Fl K O U D t) (o : ∀ x e, O x e → O' x e) (n : ∀ x e, O' x e → O x e ∨ t.1.fixed.lookup x = none)
    (u : ∀ x, U x → U' x) (d : ∀ x, D x → D' x) (lab : ∀ x, (∃ e, O' x e) ∨ D' x → Inner x) (a : ∀ p q e, S p q → ¬ O' p e) : Core S Fl K O' U' D' t where
  same := c.same
  look p n := (c.look p n).imp_right fun h => ⟨h.1, h.2.1, h.2.2.imp (fun ⟨e, h⟩ => ⟨e, o _ _ h⟩) (d p)⟩
  held p e y h l := c.held p e y ((n p e h).resolve_right (by simp [l])) l
  keys := c.keys
  free e h := c.free e fun p q => h p (o _ _ q)
  used p h := (c.used p h).imp_left (u p)
  good := c.good
  lab := lab
  shift p q w := ⟨⟨(c.shift p q w).1.1, (c.shift p q w).1.2.1, (c.shift p q w).1.2.2.1, fun e => a p q e w⟩, (c.shift p q w).2⟩
theorem Core.grown (c : Core S Fl K O U D t) {J} (new : J ∉ K) (off : ∀ p e, O p e → e.1 = J → t.1.fixed.lookup p = none) :
    Core S Fl (J :: K) O U D (t.1, t.2.1, Place.grown t.2.2 J) := by
  have sup {T} (m : T ∈ (Place.grown t.2.2 J).support) : ∃ T₀ ∈ t.2.2.support, ∃ a, T = (J, a) :: T₀ := by
    simp only [Place.grown, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at m
    obtain ⟨T₀, m, a, -, rfl⟩ := m; exact ⟨T₀, m, a, rfl⟩
  refine ⟨c.same, c.look, fun p e y o l => ?_, fun T m I => ?_, fun e h a b => ?_, c.used, c.good, c.lab, c.shift⟩
  · obtain ⟨v, rfl, hv⟩ := c.held p e y o l
    refine ⟨v, rfl, fun T m => ?_⟩
    obtain ⟨T₀, m₀, a, rfl⟩ := sup m
    have : (e.1 == J) = false := by simpa using fun q => by simp [off p e o q] at l
    rw [← hv T₀ m₀]; simp only [valE, tab, List.lookup_cons, this]
  · obtain ⟨T₀, m₀, a, rfl⟩ := sup m
    by_cases q : I = J
    · simp [q]
    · have : (I == J) = false := by simpa using q
      simp only [List.lookup_cons, this, c.keys T₀ m₀, List.mem_cons, q, false_or]
  · exact free_grown (fun T m => Option.not_isSome_iff_eq_none.1 fun h => new ((c.keys T m J).1 h)) fun _ => c.free e h a b

theorem draws_both (c : Core S Fl K O U D t) {p : Place} {h : Bool} (no : ¬ ((∃ e, O p e) ∨ D p)) (ns : ∀ q, ¬ S p q) (u : U p) (a : At p h)
    (lab : ¬ Side p.2.2.1) (F : Drawn × HiddenStore G → ℝ≥0∞) (F' : Drawn × HiddenStore G → Tabs G → ℝ≥0∞)
    (hF : ∀ v t₁, Core S Fl K O U D t₁ → Grow t.1 t₁.1 → (p.1 = 2 → ¬ Shown t.1 p → Has t₁.1 p h v) →
      F (v, t₁.1) ≤ avg t₁.2.2 (F' (v, t₁.2.1))) :
    avg (fixed (gc g) (t.1.draws p h)) F ≤ avg t.2.2 fun T => avg (fixed (gc g) (t.2.1.draws p h)) (F' · T) := by
  have same := (c.look p ns).resolve_right fun q => no q.2.2
  unfold HiddenStore.draws
  rw [same]
  cases l : t.1.fixed.lookup p with
  | some y =>
    obtain ⟨h', v, rfl, r, a'⟩ := (c.good p y l).resolve_left lab
    simp only [fixed_pure, avg_pure]
    exact hF v t c (.refl _) fun two _ => by obtain rfl := a.eq a' two; exact ⟨l, r⟩
  | none =>
    simp only
    by_cases sh : Shown t.1 p
    · rw [if_pos (show t.1.Shown p from sh), if_pos (c.shown' p ▸ show t.1.Shown p from sh)]
      simp only [HiddenStore.drawn, fixed_map, avg_map, c.own (.inl sh) ns]
      rw [avg_comm]; exact avg_mono _ fun s => hF _ t c (.refl _) fun _ n => (n sh).elim
    · rw [if_neg (show ¬ t.1.Shown p from sh), if_neg (c.shown' p ▸ show ¬ t.1.Shown p from sh)]
      simp only [fixed_map, fixed_sample, avg_map]
      rw [avg_comm]
      refine avg_le_avg fun v m => hF v ({ t.1 with fixed := t.1.fixed ++ [(p, .draws (modulus h) v, 0)] },
        { t.2.1 with fixed := t.2.1.fixed ++ [(p, .draws (modulus h) v, 0)] }, t.2.2) ?_ (grow_snoc ..) fun _ _ => ⟨by simp [lookup_snoc, l], flat_range m⟩
      have other {q} (ne : q ≠ p) (s : HiddenStore G) (b) : (s.fixed ++ [(p, b)]).lookup q = s.fixed.lookup q := by simp [lookup_snoc, ne]
      refine ⟨by rw [c.same], fun q n => ?_, fun q e y o => ?_, c.keys, fun e o => c.free e fun q o' => ?_, fun q => ?_, fun q y => ?_, c.lab,
        fun q q' o => ⟨(c.shift q q' o).1, (c.shift q q' o).2.of (other (fun e => ns q' (e ▸ o)) ..) (other (fun e => ns q' (e ▸ o)) ..) (grow_snoc ..).2⟩⟩
      · by_cases e : q = p
        · subst e; simp [lookup_snoc, same]
        · simpa only [other e] using c.look q n
      · rw [other fun e' => no (.inl ⟨e, e' ▸ o⟩)]; exact c.held q e y o
      · have := o q o'; rwa [other fun e' => no (.inl ⟨e, e' ▸ o'⟩)] at this
      · by_cases e : q = p
        · exact fun _ => .inl (e ▸ u)
        · simpa only [other e] using c.used q
      · by_cases e : q = p
        · subst e; simp only [lookup_snoc, l, Option.none_or, if_true, Option.some.injEq]
          rintro rfl; exact .inr ⟨h, v, rfl, flat_range m, a⟩
        · simpa only [other e] using c.good q y
theorem draws_left (c : Core S Fl K O U D t) {p : Place} {e : Ent G} (o : O p e) (key : e.1 ∈ K) (live : e.2.1 ∉ Fl ∧ e.2.2.1 ∉ Fl) (one : ∀ q, O q e → q = p)
    (one' : ∀ e', O p e' → e' = e) (u : U p) (a : At p e.2.2.2.2) (hid : t.1.fixed.lookup p = none → ¬ Shown t.1 p)
    (F : Drawn × HiddenStore G → ℝ≥0∞) (F' : HiddenStore G → Tabs G → ℝ≥0∞)
    (hF : ∀ v t₁, Core S Fl K O U D t₁ → Grow t.1 t₁.1 → Has t₁.1 p e.2.2.2.2 v → F (v, t₁.1) ≤ avg t₁.2.2 (F' t₁.2.1)) :
    avg (fixed (gc g) (t.1.draws p e.2.2.2.2)) F ≤ avg t.2.2 (F' t.2.1) := by
  unfold HiddenStore.draws
  cases l : t.1.fixed.lookup p with
  | some y =>
    obtain ⟨v, rfl, hv⟩ := c.held p e y o l
    obtain ⟨T, m⟩ := t.2.2.support_nonempty
    simp only [fixed_pure, avg_pure]
    exact hF v t c (.refl _) ⟨l, hv T m ▸ halfOf_range _ _⟩
  | none =>
    simp only
    rw [if_neg (show ¬ t.1.Shown p from hid l), (c.free e (fun q o' => one q o' ▸ l) live.1 live.2).avg]
    simp only [fixed_map, fixed_sample, avg_map t.2.2, avg_map (MoulinHelped.HiddenStore.flat _)]
    refine avg_le_avg fun v m => (hF v ({ t.1 with fixed := t.1.fixed ++ [(p, .draws (modulus e.2.2.2.2) v, 0)] }, t.2.1, t.2.2.map (putE e v)) ?_ (grow_snoc ..)
      ⟨by simp [lookup_snoc, l], flat_range m⟩).trans_eq (avg_map ..)
    have other {q} (ne : q ≠ p) (s : HiddenStore G) (b) : (s.fixed ++ [(p, b)]).lookup q = s.fixed.lookup q := by simp [lookup_snoc, ne]
    refine ⟨c.same, fun q n => ?_, fun q e' y o' => ?_, fun T m J => ?_, fun e' o' => ?_, fun q => ?_, fun q y => ?_, c.lab,
      fun q q' o' => ⟨(c.shift q q' o').1, (c.shift q q' o').2.of (other (fun (w : q = p) => (c.shift q q' o').1.2.2.2 e (w ▸ o)) ..) rfl (grow_snoc ..).2⟩⟩
    · by_cases e' : q = p
      · subst e'; exact .inr ⟨((c.look q n).imp_right (·.1)).elim (·.trans l) id, hid l, .inl ⟨e, o⟩⟩
      · simpa only [other e'] using c.look q n
    · by_cases e'' : q = p
      · subst e''; obtain rfl := one' e' o'
        simp only [lookup_snoc, l, Option.none_or, if_true, Option.some.injEq]
        rintro rfl
        refine ⟨v, rfl, fun T m' => ?_⟩
        obtain ⟨T₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
        exact valE_put ((c.keys T₀ m₀ _).2 key) (flat_range m)
      · rw [other e'']
        intro l'
        obtain ⟨w, rfl, hw⟩ := c.held q e' y o' l'
        refine ⟨w, rfl, fun T m' => ?_⟩
        obtain ⟨T₀, m₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 m'
        rw [valE_other (e := e) (e' := e') (fun h => e'' (one q (h ▸ o'))), hw T₀ m₀]
    · obtain ⟨T₀, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      rw [lookup_putE, Option.isSome_map]; exact c.keys T₀ m' J
    · have ne : e' ≠ e := fun h => by simpa [lookup_snoc] using o' p (h ▸ o)
      exact fun a b => (c.free e' (fun q o'' => by have := o' q o''; rwa [other fun h => ne (one' e' (h ▸ o''))] at this) a b).put ne v
    · by_cases e : q = p
      · exact fun _ => .inl (e ▸ u)
      · simpa only [other e] using c.used q
    · by_cases e : q = p
      · subst e; simp only [lookup_snoc, l, Option.none_or, if_true, Option.some.injEq]
        rintro rfl; exact .inr ⟨_, v, rfl, flat_range m, a⟩
      · simpa only [other e] using c.good q y
theorem draws_shift (c : Core S Fl K O U D t) {p q : Place} {h : Bool} {u : Drawn} (o : S p q) (one : ∀ q', S p q' → q' = q) (hq : Has t.1 q h u)
    (F : Drawn × HiddenStore G → ℝ≥0∞) (F' : Drawn × HiddenStore G → Tabs G → ℝ≥0∞)
    (hF : ∀ w t₁, Core S Fl K O U D t₁ → Grow t.1 t₁.1 → F (plus h w u, t₁.1) ≤ avg t₁.2.2 (F' (w, t₁.2.1))) :
    avg (fixed (gc g) (t.1.draws p h)) F ≤ avg t.2.2 fun T => avg (fixed (gc g) (t.2.1.draws p h)) (F' · T) := by
  obtain ⟨⟨p1, lab, nsh, no⟩, sh⟩ := c.shift p q o
  have two : p.1 ≠ 2 := by rw [p1]; decide
  unfold HiddenStore.draws
  rcases sh with ⟨l, l'⟩ | ⟨h', w, u', a, b, d⟩
  swap
  · obtain ⟨rfl, rfl⟩ := hq.eq d
    simp only [a.1, b.1, fixed_pure, avg_pure]
    exact hF w t c (.refl _)
  rw [l, l']
  simp only
  rw [if_neg (show ¬ t.1.Shown p from nsh), if_neg (c.shown' p ▸ show ¬ t.1.Shown p from nsh)]
  simp only [fixed_map, fixed_sample, avg_map]
  rw [avg_comm]
  conv_lhs => rw [← flat_plus h u, avg_map]
  refine avg_le_avg fun w m => hF w ({ t.1 with fixed := t.1.fixed ++ [(p, .draws (modulus h) (plus h w u), 0)] },
    { t.2.1 with fixed := t.2.1.fixed ++ [(p, .draws (modulus h) w, 0)] }, t.2.2) ?_ (grow_snoc ..)
  have r : InRange h (plus h w u) := fun n => Nat.mod_lt _ (Nat.zero_lt_of_lt (hq.2 n))
  have other {x} (ne : x ≠ p) (s : HiddenStore G) (b) : (s.fixed ++ [(p, b)]).lookup x = s.fixed.lookup x := by simp [lookup_snoc, ne]
  refine ⟨by rw [c.same], fun x n => ?_, fun x e y w => ?_, c.keys, fun e w => c.free e fun x w' => ?_, fun x => ?_, fun x y => ?_, c.lab,
    fun x x' w => ⟨(c.shift x x' w).1, ?_⟩⟩
  · simpa only [other fun (e : x = p) => n q (e ▸ o)] using c.look x n
  · rw [other fun e' => no e (e' ▸ w)]; exact c.held x e y w
  · have := w x w'; rwa [other fun e' => no e (e' ▸ w')] at this
  · by_cases e : x = p
    · exact fun _ => .inr (.inr ⟨q, e ▸ o⟩)
    · simpa only [other e] using c.used x
  · by_cases e : x = p
    · subst e; simp only [lookup_snoc, l, Option.none_or, if_true, Option.some.injEq]
      rintro rfl; exact .inr ⟨h, _, rfl, r, fun w => (two w).elim⟩
    · simpa only [other e] using c.good x y
  · by_cases e : x = p
    · subst e; obtain rfl := one x' w
      exact .inr ⟨h, _, u, ⟨by simp [lookup_snoc, l], r⟩, ⟨by simp [lookup_snoc, l'], flat_range m⟩, hq.grow (grow_snoc ..)⟩
    · exact (c.shift x x' w).2.of (other e ..) (other e ..) (grow_snoc ..).2
end MoulinHelped.Adaptive.OnBytes.Linking.Place
