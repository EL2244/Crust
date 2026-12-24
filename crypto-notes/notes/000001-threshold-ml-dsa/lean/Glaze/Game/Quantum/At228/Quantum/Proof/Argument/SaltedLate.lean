import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.SaltedEarly
import Glaze.Game.Quantum.Proof.Argument.SaltedLate
/-! # Salts as hidden names: the game with names drawn late is world one -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Tied fold lazy_le_of_support shown_fst)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Argument.Salted
export Glaze.Game.Argument.Salted (Costs fold_update tied_ro)
end Glaze.Game.At228.Argument.Salted
namespace Glaze.Game.At228.Argument.Tied
export Glaze.Game.Argument.Tied (bind draw fmap left maps ret run)
end Glaze.Game.At228.Argument.Tied
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Mine Short mine own plain)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Cells
export Glaze.Game.Quantum.Argument.Cells (Place brief brief_inj entryAt entryAt_inj fold_leaves lateLock late_eq leafAt leafAt_inj long long_brief long_inj poolOf short_long tied_each tied_fst)
end Glaze.Game.At228.Quantum.Argument.Cells
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Cells
open Common hiding Vec under
open Polynomial Function Classical
open _root_.Quantum.Extract (Call)
open At228.Argument hiding runOne one zero Costs
open At228.Argument.Salted (resalt entryOf poolTree Raw halfOf halfRaw madeOf Pays)
open scoped ENNReal
open At228.Argument.Salted (fold_update)
variable {Γ : Setting} {α β : Type}
attribute [local irreducible] fold each HashTree.grow rowOf through pointAt poly coeffs held work HashTree.path

/-! ## What has opened -/
def opened (g : Bench Γ) : Place Γ → Option (B32 × Filled Γ × Dig)
  | (a, .inl p) => (g.leaf (long a, p)).map fun y => (y.1, .inl (a, p, y.2.1), y.2.2)
  | (a, .inr k) => (g.entries (long a, k)).map fun y => (y.1, .inr (a, k, y.2.1), y.2.2)
theorem salted_map {X X' : Type} {f : X → X'} (inj : Injective f) (o : Option (B32 × X × Dig)) (x s) (c : Option B32 → Cell Γ) :
    salted (o.map fun y => (y.1, f y.2.1, y.2.2)) (f x) s c = salted o x s c := by
  rcases o with _ | y
  · rfl
  · by_cases e : y.1 = s <;> simp [salted, Option.filter, e, inj.eq_iff]
theorem read_leaf (g : Bench Γ) (a p v s) :
    g.read (.leaf (long a) p v s) = salted (opened g (a, .inl p)) (.inl (a, p, v)) s (cellAt (.inl (a, p, v))) := by
  rw [Bench.read, short_long]
  exact (salted_map (f := fun v => (.inl (a, p, v) : Filled Γ)) (fun _ _ h => by simpa using h) (g.leaf (long a, p)) v s
    (cellAt (.inl (a, p, v)))).symm
theorem read_entries (g : Bench Γ) (a) (k : Fin Γ.ρ.K) (v s) :
    g.read (.entries (long a) k v s) = salted (opened g (a, .inr k)) (.inr (a, k, v)) s (cellAt (.inr (a, k, v))) := by
  rw [Bench.read, dif_pos k.2, short_long]
  exact (salted_map (f := fun v => (.inr (a, k, v) : Filled Γ)) (fun _ _ h => by simpa using h) (g.entries (long a, k)) v s
    (cellAt (.inr (a, k, v)))).symm
theorem opened_leaf (g : Bench Γ) (a p v s d) :
    opened (put g ⟨.leaf (long a) p v s, d⟩) = update (opened g) (a, .inl p) (some (s, .inl (a, p, v), d)) := by
  funext ⟨a', c⟩
  by_cases e : (a', c) = (a, .inl p)
  · cases e; simp only [opened, put, update_self, Option.map_some]
  · rw [update_of_ne e]
    rcases c with p' | k
    · exact congrArg (Option.map _) (update_of_ne (fun h => e (by cases long_inj (Prod.mk.inj h).1; cases (Prod.mk.inj h).2; rfl)) ..)
    · rfl
theorem opened_entries (g : Bench Γ) (a) (k : Fin Γ.ρ.K) (v s d) :
    opened (put g ⟨.entries (long a) k v s, d⟩) = update (opened g) (a, .inr k) (some (s, .inr (a, k, v), d)) := by
  funext ⟨a', c⟩
  by_cases e : (a', c) = (a, .inr k)
  · cases e; simp only [opened, put, update_self, Option.map_some]
  · rw [update_of_ne e]
    rcases c with p | k'
    · rfl
    · exact congrArg (Option.map _) (update_of_ne (fun h => e (by cases long_inj (Prod.mk.inj h).1; cases Fin.ext (Prod.mk.inj h).2; rfl)) ..)

/-! ## The tables -/
abbrev Honest (Γ : Setting) := Place Γ → Option (Filled Γ × Dig)
/-- The cells of the box hold the digests of the honest values `hon`, and else the cells of world one. The list holds the opened salts. -/
structure Holds (hon : Honest Γ) (g : Bench Γ) (l : List (Place Γ × B32)) (T T' : Kept Γ) : Prop where
  path : g.path = fun _ _ => none
  toil : g.toil = fun _ => none
  same : ∀ h x, (∀ d, hon h ≠ some (x, d)) → T (.own h x) = T' (.own h x)
  kept : ∀ h x d, hon h = some (x, d) → ∃ y, T (.own h x) = some y ∧ narrow y = d
  new : ∀ h x, hon h = none → T (.own h x) = none
  shown : ∀ h y, opened g h = some y → hon h = some y.2
  list : ∀ h s, (h, s) ∈ l ↔ ∃ y, opened g h = some y ∧ y.1 = s
variable {G : (z : All Γ) → z.Ans} {hon : Honest Γ} {g : Bench Γ} {l : List (Place Γ × B32)} {T T' : Kept Γ}
theorem own_ne {h h' : Place Γ} {x x' : Filled Γ} (ne : h' = h → x' ≠ x) : (.own h' x' : Locked Γ) ≠ .own h x := fun e => by
  cases e; exact ne rfl rfl
theorem Holds.salted (f : Holds hon g l T T') (x : Filled Γ) (s : B32) :
    Tied (fun r r' => r.1 = r'.1 ∧ r.2.1 = l ∧ Holds hon g l r.2.2 r'.2) (lawWith (boxed G lateLock) (narrow <$> key (.ask s x)) (l, T))
      (lawWith (deep G) (salted (opened g (place x)) x s (cellAt x)) T') := by
  rw [lawWith_map, Quantum.salted]
  by_cases mem : (place x, s) ∈ l
  swap
  · have : (opened g (place x)).filter (·.1 = s) = none :=
      Option.filter_eq_none_iff.2 fun y hy c => mem ((f.list ..).2 ⟨y, hy, of_decide_eq_true c⟩)
    rw [late_shut G T mem, this, Option.elim_none, lawWith_map, deep_salted, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, f⟩
  obtain ⟨y, hy, rfl⟩ := (f.list ..).1 mem
  have hh := f.shown _ _ hy
  rw [late_open G T mem, hy, Option.filter_some, if_pos (decide_eq_true rfl), Option.elim_some]
  split_ifs with c
  · obtain ⟨d, hd, e⟩ := f.kept _ x y.2.2 (hh.trans (congrArg (fun u => some (u, y.2.2)) c))
    rw [ro_some _ hd, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨e, rfl, f⟩
  have off (d) : hon (place x) ≠ some (x, d) := fun e => c (congrArg Prod.fst (Option.some.inj (hh.symm.trans e)))
  rw [lawWith_map, deep_bare]
  refine Coupled.map (Tied.left ((Salted.tied_ro _ (f.same _ _ off)).mono ?_))
  rintro _ _ ⟨v, rfl, rfl, -⟩
  refine ⟨rfl, rfl, f.path, f.toil, fun h' x' a => ?_, fun h' x' d a => ?_, fun h' x' a => ?_, f.shown, f.list⟩ <;> dsimp only
  · by_cases e : (.own h' x' : Locked Γ) = .own (place x) x
    · cases e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e, f.same _ _ a]
  · rw [update_of_ne (own_ne fun e e' => off d (by rw [← e, ← e']; exact a))]; exact f.kept _ _ _ a
  · rw [update_of_ne (own_ne fun e _ => by rw [e, hh] at a; cases a)]; exact f.new _ _ a
theorem Holds.read (hG : ∀ z, G z ∈ z.law.support) (f : Holds hon g l T T') (z : Ora₃ Γ) :
    Tied (fun r r' => r.1 = r'.1 ∧ r.2.1 = l ∧ Holds hon g l r.2.2 r'.2) (lawWith (boxed G lateLock) (rd z) (l, T))
      (lawWith (deep G) (g.read z) T') := by
  induction z using call_cases with
  | leaf a p v s => rw [rd_leaf, read_leaf]; exact f.salted (.inl (a, p, v)) s
  | entries a k v s => rw [rd_entries, read_entries]; exact f.salted (.inr (a, k, v)) s
  | plain z h =>
    obtain ⟨y, m, e, -⟩ := h
    rw [rd_plain (e _ rfl rfl), e g f.path f.toil, lawWith_map, lawWith_map, boxed_near G hG, deep_inner, PMF.pure_map, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, f⟩
theorem Holds.reads (hG : ∀ z, G z ∈ z.law.support) (f : Holds hon g l T T') (p : Code₃ Γ α) :
    Tied (fun r r' => r.1 = r'.1 ∧ r.2.1 = l ∧ Holds hon g l r.2.2 r'.2) (lawWith (boxed G lateLock) (rds p) (l, T))
      (lawWith (deep G) (g.reads p) T') := by
  rw [rds, Bench.reads, lawWith_via, lawWith_via]
  refine Tied.run (Inv := fun (s : List (Place Γ × B32) × Kept Γ) T' => s.1 = l ∧ Holds hon g l s.2 T') (o := fun _ => false) ?_
    (Prog.Calls.none p 0) ⟨rfl, f⟩
  rintro z ⟨_, T⟩ T' - ⟨rfl, f⟩
  exact f.read hG z
/-- The host of programs that read and write, in world one. -/
def ink (G : (z : All Γ) → z.Ans) := Common.under (deep G) (quill (Γ := Γ))
theorem deep_pen (p : Pen Γ α) : lawWith (deep G) (g.pen false p) T = (lawWith (ink G) p (g, T)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [pen_false, lawWith_serve]; rfl
theorem ink_write (z : Ora₃ Γ) (v : z.Ans) (f : Unit → Pen Γ α) :
    lawWith (ink G) (writing z v >>= f) (g, T) = lawWith (ink G) (f ()) (put g ⟨z, v⟩, T) :=
  (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)
/-- The relation while nothing opens. -/
def Quiet (g : Bench Γ) (l : List (Place Γ × B32)) (hon : Honest Γ) (s : List (Place Γ × B32) × Kept Γ) (t : Bench Γ × Kept Γ) : Prop :=
  s.1 = l ∧ t.1 = g ∧ Holds hon g l s.2 t.2
theorem Quiet.reading (hG : ∀ z, G z ∈ z.law.support) {s t} (f : Quiet g l hon s t) (p : Code₃ Γ α) :
    Tied (fun r r' => r.1 = r'.1 ∧ Quiet g l hon r.2 r'.2) (lawWith (boxed G lateLock) (rds p) s) (lawWith (ink G) (reading p) t) := by
  obtain ⟨_, T⟩ := s; obtain ⟨_, T'⟩ := t; obtain ⟨rfl, rfl, f⟩ := f
  rw [lawWith_reading, ← lawWith_abs (h := fun z T => lawWith (deep G) (Bench.read _ z) T) (fun T => (_, T)) (fun z T => ?_), ← lawWith_via]
  · exact .right ((f.reads hG p).mono fun _ _ c => ⟨c.1, c.2.1, rfl, c.2.2⟩)
  · simp only [ink, Common.under, quill, lawWith_map, PMF.map_comp]; rfl
theorem Quiet.hide {s t} (f : Quiet g l hon s t) (x : Filled Γ) (new : hon (place x) = none) :
    Tied (fun r r' => r.1 = r'.1 ∧ Quiet g l (update hon (place x) (some (x, r.1))) r.2 r'.2) (lawWith (boxed G lateLock) (hide x) s)
      (lawWith (ink G) (sample (Common.unif Dig)) t) := by
  obtain ⟨_, T⟩ := s; obtain ⟨_, T'⟩ := t; obtain ⟨rfl, rfl, f⟩ := f
  rw [late_new G x _ (f.new _ _ new), lawWith_sample]
  nth_rewrite 2 [← unif_narrow]
  rw [PMF.map_comp]
  refine Tied.maps _ fun d => ⟨rfl, rfl, rfl, f.path, f.toil, fun h' x' a => ?_, fun h' x' d' a => ?_, fun h' x' a => ?_, fun h' y a => ?_, f.list⟩ <;>
    dsimp only at * <;> by_cases e : h' = place x
  · subst e
    rw [update_of_ne (own_ne fun _ e => a (narrow d) (by rw [e, update_self]))]
    exact f.same _ _ fun _ => new ▸ nofun
  · rw [update_of_ne e] at a; rw [update_of_ne (own_ne fun c => absurd c e)]; exact f.same _ _ a
  · subst e; rw [update_self] at a; cases a; exact ⟨d, update_self .., rfl⟩
  · rw [update_of_ne e] at a; rw [update_of_ne (own_ne fun c => absurd c e)]; exact f.kept _ _ _ a
  · subst e; rw [update_self] at a; cases a
  · rw [update_of_ne e] at a; rw [update_of_ne (own_ne fun c => absurd c e)]; exact f.new _ _ a
  · subst e; cases new.symm.trans (f.shown _ _ a)
  · rw [update_of_ne e]; exact f.shown _ _ a
theorem Holds.opens (f : Holds hon g l T T') {h x d s g'} (shut : opened g h = none) (hh : hon h = some (x, d))
    (e : opened g' = update (opened g) h (some (s, x, d))) (path : g'.path = g.path) (toil : g'.toil = g.toil) :
    Holds hon g' (l ++ [(h, s)]) T T' := by
  refine ⟨path.trans f.path, toil.trans f.toil, f.same, f.kept, f.new, fun h' y a => ?_, fun h' s' => ?_⟩ <;> by_cases c : h' = h
  · subst c; rw [e, update_self] at a; cases a; exact hh
  · rw [e, update_of_ne c] at a; exact f.shown _ _ a
  · subst c
    rw [e, update_self, List.mem_append, f.list, shut, List.mem_singleton]
    exact ⟨fun a => a.elim (fun ⟨_, a, _⟩ => nomatch a) fun a => ⟨_, rfl, (congrArg Prod.snd a).symm⟩,
      fun ⟨_, a, b⟩ => .inr (by cases a; cases b; rfl)⟩
  · rw [e, update_of_ne c, List.mem_append, f.list, List.mem_singleton]
    exact or_iff_left fun a => c (congrArg Prod.fst a)
theorem Holds.unlisted (f : Holds hon g l T T') {h} (shut : opened g h = none) (s) : (h, s) ∉ l := fun c => by
  obtain ⟨y, hy, -⟩ := (f.list ..).1 c; cases shut.symm.trans hy

/-! ## A commitment -/
section Pool
variable (id : B32) (i : Party Γ.ρ) (B : ℕ) (e : ℕ → Leaf)
/-- The honest values of a pool. -/
def Mine (hon : Honest Γ) (m : Half) : Prop := m.B * Γ.ρ.K < 2 ^ 16 ∧ ∀ (n : Fin (m.B * Γ.ρ.K)) z, m.block (n / Γ.ρ.K) = some z →
  (∀ p, hon (leafAt id i (n / Γ.ρ.K) p) = some (.inl (brief id i (n / Γ.ρ.K), p, valuesAt z.1 p), z.2.1 p)) ∧
    hon (entryAt id i n) = some (.inr (brief id i (n / Γ.ρ.K), n.modNat, fun c => (m.values n).entries c - held z.1.col c), m.leaf n)
theorem commit_late (hG : ∀ z, G z ∈ z.law.support) (hB : B * Γ.ρ.K < 2 ^ 16) (hK : 0 < Γ.ρ.K) {s t} (h : Quiet g l hon s t)
    (new : ∀ c, poolOf c = (id, i) → hon c = none) :
    Tied (fun r y => r.1 = y.1 ∧ ∃ hon', Quiet g l hon' r.2 y.2 ∧ Mine id i hon' (halfOf B e r.1) ∧ ∀ c, poolOf c ≠ (id, i) → hon' c = hon c)
      (lawWith (boxed G lateLock) (keyedRaw id i B e) s) (lawWith (ink G) (halfRaw id i B e) t) := by
  have hB' : B < 2 ^ 16 := (Nat.le_mul_of_pos_right B hK).trans_lt hB
  refine (tied_each (Inv := Quiet g l) (Rel := fun _ (r r' : Sealed × (Fin 8192 → Dig) × Front) => r = r')
    (Pre := fun b g => ∀ p, g (leafAt id i b p) = none)
    (u := fun b r => fold 8192 fun p g => update g (leafAt id i b p) (some (.inl (brief id i b, p, valuesAt r.1 p), r.2.1 p)))
    (fun b b' r g ne pre p => ((fold_update (leafAt_inj id i b) _ g).2 _ fun _ h =>
      ne (Fin.ext (brief_inj (b'.2.trans hB') (b.2.trans hB') (congrArg Prod.fst h))).symm).trans (pre p))
    (fun b g _ s pre t => Tied.draw _ fun x => ?_) (fun b p => new _ rfl) h).seq ?_
  · refine (tied_each (Inv := Quiet _ l) (Rel := fun _ (d d' : Dig) => d = d') (Pre := fun p g => g (leafAt id i b p) = none)
      (u := fun p d g => update g (leafAt id i b p) (some (.inl (brief id i b, p, valuesAt x p), d)))
      (fun p p' d g ne pre => (update_of_ne (fun h => ne (leafAt_inj id i b h).symm) ..).trans pre)
      (fun p g _ s pre t => t.hide (.inl (brief id i b, p, valuesAt x p)) pre) pre t).seq ?_
    rintro ⟨ds, _⟩ ⟨ds', s⟩ ⟨same, t⟩
    obtain rfl : ds = ds' := funext same
    exact Tied.fmap ((t.reading hG _).mono fun r r' c => ⟨by rw [c.1], c.2⟩)
  rintro ⟨bl, _⟩ ⟨bl', s⟩ ⟨same, t⟩
  obtain rfl : bl = bl' := funext same
  have lf := fold_leaves id i hB' (fun b p => some ((.inl (brief id i b, p, valuesAt (bl b).1 p) : Filled Γ), (bl b).2.1 p)) hon
  refine (tied_each (Inv := Quiet g l) (Rel := fun _ (d d' : Dig) => d = d') (Pre := fun n g => g (entryAt id i n) = none)
    (u := fun n d g => update g (entryAt id i n)
      (some (.inr (brief id i (n / Γ.ρ.K), n.modNat, entryOf (Γ := Γ) B e (Salted.lift B 0 bl) n), d)))
    (fun n n' d g ne pre => (update_of_ne (fun h => ne (entryAt_inj id i hB h).symm) ..).trans pre)
    (fun n g _ s pre t => t.hide (.inr (brief id i (n / Γ.ρ.K), n.modNat, _)) pre)
    (fun n => (lf.2 _ fun _ _ h => Sum.inr_ne_inl (congrArg Prod.snd h)).trans (new _ rfl)) t).seq ?_
  rintro ⟨ls, _⟩ ⟨ls', s⟩ ⟨same', t⟩
  obtain rfl : ls = ls' := funext same'
  have en := fold_update (entryAt_inj id i hB)
    (fun n => some ((.inr (brief id i (n / Γ.ρ.K), n.modNat, entryOf (Γ := Γ) B e (Salted.lift B 0 bl) n) : Filled Γ), ls n))
    (fold B (fun b => fold 8192 fun p g => update g (leafAt id i b p) (some (.inl (brief id i b, p, valuesAt (bl b).1 p), (bl b).2.1 p))) hon)
  refine Tied.fmap ((t.reading hG _).mono fun r r' c => ⟨by rw [c.1], _, c.2, ⟨hB, fun n z hz => ?_⟩, fun c hc =>
    (en.2 c fun _ a => hc (a ▸ rfl)).trans (lf.2 c fun _ _ a => hc (a ▸ rfl))⟩)
  have lt : n.val / Γ.ρ.K < B := (Fin.divNat (m := B) n).2
  obtain rfl : bl ⟨_, lt⟩ = z := Option.some.inj ((dif_pos lt).symm.trans hz)
  refine ⟨fun p => (en.2 _ fun _ h => Sum.inl_ne_inr (congrArg Prod.snd h)).trans (lf.1 ⟨_, lt⟩ p), (en.1 n).trans ?_⟩
  have : entryOf (Γ := Γ) B e (Salted.lift B 0 bl) n = fun c => (e n).entries c - held (bl ⟨_, lt⟩).1.col c := by
    unfold entryOf; rw [dif_pos lt]; rfl
  rw [this]
  exact congrArg (fun d => some (_, d)) (Eq.symm (dif_pos (show n.val < B * Γ.ρ.K from n.2)))
end Pool

/-! ## An opening -/
theorem open_late (hG : ∀ z, G z ∈ z.law.support) (f : Holds hon g l T T') (a : Short Γ) (k : Fin Γ.ρ.K) (z : Sealed) (ds fr d) {s : Shown} (x w)
    (hk : s.1 % Γ.ρ.K = k) (shut : ∀ c, opened g (a, c) = none) (lv : ∀ p, hon (a, .inl p) = some (.inl (a, p, valuesAt z p), ds p))
    (en : hon (a, .inr k) = some (.inr (a, k, fun c => x c - held z.col c), d)) :
    Tied (fun r r' => r.1 = r'.1 ∧ Holds hon r'.2.1 r.2.1 r.2.2 r'.2.2 ∧ ∀ c, opened r'.2.1 c ≠ none → opened g c ≠ none ∨ c.1 = a)
      (lawWith (boxed G lateLock) (keyedOpen a k z fr (long a) s x w) (l, T)) (lawWith (ink G) (halfOpen z ds fr d (long a) s x w) (g, T')) := by
  rw [keyedOpen, halfOpen, lawWith_seq, late_show G T (f.unlisted (shut _)), PMF.bind_map, lawWith_sample_seq, hk]
  refine Tied.bind (Coupled.refl _) ?_
  rintro salt _ rfl
  rw [ink_write]
  have e₁ := opened_entries g a k (fun c => x c - held z.col c) salt d
  refine (Quiet.reading hG ⟨rfl, rfl, f.opens (shut _) en e₁ rfl rfl⟩ _).seq ?_
  rintro ⟨π, _, T⟩ ⟨_, _, T'⟩ ⟨rfl, rfl, rfl, f₁⟩
  rw [← bind_pure_comp]
  refine (tied_each (Inv := fun (o : Place Γ → Prop) (s : List (Place Γ × B32) × Kept Γ) (t : Bench Γ × Kept Γ) =>
      Holds hon t.1 s.1 s.2 t.2 ∧ ∀ c, opened t.1 c ≠ none → o c) (Rel := fun _ (y y' : Option Column) => y = y')
    (Pre := fun p o => ¬ o (a, .inl p)) (u := fun p _ o => update o (a, .inl p) True)
    (fun p p' _ o ne pre => by rwa [update_of_ne fun h => ne (Sum.inl.inj (congrArg Prod.snd h)).symm]) ?_
    (g := fun c => opened g c ≠ none ∨ c = (a, .inr k)) (fun p c => c.elim (· (shut _)) nofun) ⟨f₁, fun c hc => ?_⟩).seq ?_
  · rintro p o ⟨l, T⟩ ⟨g, T'⟩ pre ⟨f, sub⟩
    have shut : opened g (a, .inl p) = none := by_contra fun c => pre (sub _ c)
    have more (c) (hc : o c) : update o (a, .inl p) True c := by
      by_cases q : c = (a, .inl p)
      · rw [q, update_self]; trivial
      · rwa [update_of_ne q]
    unfold showAt
    rcases π.shown p with _ | y
    · exact Tied.ret ⟨rfl, f, fun c hc => more c (sub c hc)⟩
    rw [Option.elim_some, Option.elim_some, lawWith_map, late_show G T (f.unlisted shut), PMF.map_comp, lawWith_sample_seq]
    simp only [ink_write, lawWith_pure]
    have e₂ (t) := opened_leaf g a p (valuesAt z p) t (ds p)
    refine Tied.maps (g := fun t => (some (y.1, t, y.2.2), put g ⟨.leaf (long a) p (valuesAt z p) t, ds p⟩, T')) _ fun t =>
      ⟨rfl, f.opens shut (lv p) (e₂ t) rfl rfl, fun c hc => ?_⟩
    by_cases q : c = (a, .inl p)
    · rw [q, update_self]; trivial
    · exact more c (sub c (by rwa [e₂, update_of_ne q] at hc))
  · by_cases q : c = (a, .inr k)
    · exact .inr q
    · exact .inl (by rwa [e₁, update_of_ne q] at hc)
  rintro ⟨v, s⟩ ⟨v', t⟩ ⟨same, f, sub⟩
  obtain rfl : v = v' := funext same
  refine Tied.ret ⟨rfl, f, fun c hc => ?_⟩
  by_cases q : c.1 = a
  · exact .inr q
  · have := sub c hc
    rw [(fold_update (l := fun p : Fin 8192 => ((a, .inl p) : Place Γ)) (fun _ _ h => Sum.inl.inj (congrArg Prod.snd h)) _ _).2 c
      fun _ h => q (congrArg Prod.fst h)] at this
    exact this.imp_right (congrArg Prod.fst)

/-! ## The run -/
def Late (s : (Noted Γ × Halves Γ) × List (Place Γ × B32) × Kept Γ) (t : (Noted Γ × Bench Γ × Halves Γ) × Kept Γ) : Prop :=
  s.1.1 = t.1.1 ∧ s.1.2 = t.1.2.2 ∧ ∃ hon, Holds hon t.1.2.1 s.2.1 s.2.2 t.2 ∧ (∀ x m, s.1.2 x = some m → Mine x.1 x.2 hon m) ∧
    (∀ c, poolOf c ∉ s.1.1.committed → hon c = none) ∧ ∀ c, opened t.1.2.1 c ≠ none → long c.1 ∈ s.1.1.proved
theorem late_use (hG : ∀ z, G z ∈ z.law.support) (hK : 0 < Γ.ρ.K) {C cap} {n : Noted Γ} {x} (ok : n.Allows C cap x) {m}
    (h : Late ((n, m), l, T) ((n, g, m), T')) :
    Tied (fun r r' => r.1.1 = r'.1.1 ∧ Late ((n.after x, r.1.2), r.2) ((n.after x, r'.1.2), r'.2))
      (lawWith (boxed G lateLock) (keyedUse n x m) (l, T)) (lawWith (deep G) (runOne n x (g, m)) T') := by
  obtain ⟨-, -, hon, f, mine, new, done⟩ := h
  cases x with
  | commit id i B e =>
    refine Tied.fmap ?_
    rw [deep_pen, Salted.half_same, lawWith_map]
    refine .right (.right ((commit_late id i B e hG ok.2.2.2.1 hK ⟨rfl, rfl, f⟩ fun c hc => new c (hc ▸ ok.2.1)).mono ?_))
    rintro ⟨y, _, T⟩ ⟨_, _, T'⟩ ⟨rfl, hon', ⟨rfl, rfl, f'⟩, own, off⟩
    refine ⟨rfl, rfl, rfl, hon', f', fun x m' hm => ?_, fun c hc => (off c fun a => hc (.inl a)).trans (new c fun a => hc (.inr a)), done⟩
    by_cases a : x = (id, i)
    · subst a; cases (update_self ..).symm.trans hm; exact own
    · have := mine x m' ((update_of_ne a ..).symm.trans hm)
      exact ⟨this.1, fun n z hz => ⟨fun p => (off (leafAt x.1 x.2 _ p) a).trans ((this.2 n z hz).1 p),
        (off (entryAt x.1 x.2 n) a).trans (this.2 n z hz).2⟩⟩
  | accept r B => exact Tied.ret ⟨rfl, rfl, rfl, hon, f, mine, new, done⟩
  | prove id i c r =>
    have still : Late ((n.after (.prove id i c r), m), l, T) ((n.after (.prove id i c r), g, m), T') :=
      ⟨rfl, rfl, hon, f, mine, new, fun c hc => .inr (done c hc)⟩
    simp only [keyedUse, runOne]
    rcases hm : m (id, i) with _ | m₁
    · exact Tied.ret ⟨rfl, still⟩
    refine Tied.fmap ?_
    rw [deep_pen]
    refine .right ?_
    simp only [Option.elim_some, keyedProve, Half.prove]
    by_cases able : Able m₁.B (m₁.values c.n) c r
    swap
    · rw [dif_neg able, dif_neg able]; exact Tied.ret ⟨rfl, still⟩
    rw [dif_pos able, dif_pos able]
    rcases hz : m₁.block (c.n / Γ.ρ.K) with _ | z
    · exact Tied.ret ⟨rfl, still⟩
    obtain ⟨small, own⟩ := mine _ _ hm
    obtain ⟨lv, en⟩ := own ⟨c.n, able.1⟩ z hz
    have e := long_brief id i ((Nat.div_le_self _ Γ.ρ.K).trans_lt (able.1.trans small))
    rw [Option.elim_some, Option.elim_some, bind_pure_comp, ← e]
    refine Tied.fmap ((open_late hG f _ _ z.1 z.2.1 z.2.2 _ _ _ (by rw [shown_fst]; rfl)
      (fun p => by_contra fun a => ok.2.1 (e ▸ done _ a)) lv en).mono fun y y' t => ⟨by rw [t.1], rfl, rfl, hon, t.2.1, mine, new, fun c hc => ?_⟩)
    exact (t.2.2 c hc).elim (fun a => .inr (done c a)) fun a => .inl (a ▸ e)
  | verify r c o => exact Tied.fmap ((f.reads hG _).mono fun _ _ t => ⟨by rw [t.1], rfl, rfl, hon, t.2.1 ▸ t.2.2, mine, new, done⟩)
theorem late_le_one (row : Γ.ρ ∈ rows) (C : Finset (Party Γ.ρ)) (cap : ℕ) (D : Plays Γ) :
    (Hop.Keyed.late (N := B32) lies fun _ => Common.unif Dig).chance ((saltLayer C cap).run fun _ => D) ≤ truly (one C cap) D id := by
  have hK : 0 < Γ.ρ.K := by
    have : ∀ ρ ∈ rows, 0 < ρ.K := by simp [rows]
    exact this _ row
  rw [truly_eq, late_eq, ← lazy_part]
  refine (chance_box C cap [] lateLock D).le.trans
    (ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) (lazy_le_of_support _ _ _ _ _ fun G hG => ?_))
  refine (mean_keyed ..).le.trans (le_trans ?_ (mean_part ..).ge)
  refine tied_fst (Tied.run (Inv := Late) (o := fun _ => false) ?_ (Prog.Calls.none D 0) ⟨rfl, rfl, fun _ => none,
    ⟨rfl, rfl, fun _ _ _ => rfl, nofun, fun _ _ _ => rfl, ?_, ?_⟩, nofun, fun _ _ => rfl, ?_⟩)
  · rintro x ⟨⟨n, m⟩, l, T⟩ ⟨⟨_, g, _⟩, T'⟩ - h
    obtain rfl : n = _ := h.1
    obtain rfl : m = _ := h.2.1
    refine Coupled.map ?_
    rcases x with z | x
    · obtain ⟨-, -, hon, f, rest⟩ := h
      exact Tied.fmap (Tied.fmap ((f.read hG z).mono fun _ _ t => ⟨t.1, rfl, rfl, hon, t.2.1 ▸ t.2.2, rest⟩))
    · simp only [keyedHost, serving]
      split_ifs with ok
      exacts [Tied.fmap (late_use hG hK ok h), Tied.ret ⟨rfl, h⟩]
  · rintro ⟨a, p | k⟩ y h <;> cases h
  · rintro ⟨a, p | k⟩ s <;> simp [opened]
  · rintro ⟨a, p | k⟩ h <;> exact absurd rfl h

end Glaze.Game.At228.Quantum.Argument.Cells
