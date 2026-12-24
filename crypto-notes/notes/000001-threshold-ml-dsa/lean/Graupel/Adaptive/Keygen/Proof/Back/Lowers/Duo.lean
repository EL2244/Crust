import Graupel.Adaptive.Keygen.Proof.Back.Floor
import Graupel.Adaptive.Keygen.Proof.IdealRun.Link
import Graupel.Keygen.Whole.Proof.IdealRun
import Graupel.Adaptive.Keygen.Proof.Step
/-! # The way back: the reduction and the run on stand-ins, over two hosts that act alike -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names View Halves Public Stream Made Others Kit Point handed)
open Graupel.Keygen.Whole.Bridge (coupled_until)
open Bridge (mask_insert step_lift step_last share_point)
open scoped ENNReal
variable {T N : ℕ} {E : Evaluator} {F : Primitives E} {α : Type}

/-- The answer a to the call z is the drawn one, if z expands a seed of P. -/
def Planted (P : Public) : (z : Query) → z.Ans → Prop
  | .inl (.expandA ρ), a => ρ = P.table.ρ → a = P.A
  | .inl (.halvesSk s), a => s = P.table.seed → a = P.halves.1
  | .inl (.halvesOk s), a => s = P.table.seed → a = P.halves.2
  | _, _ => True
abbrev Ground (F : Primitives E) (T N : ℕ) := Floor (After.Reply After.ideal F T N) (Forgery types)
/-- Two hosts after the choice. Before the change they differ in the shares that falls show, and fits relates the changes. -/
structure Duo (P : Public) (x : Party → RQ) (fits : Tamper.Change → Tamper.Change → Prop) (G G' : Ground F T N) where
  (Pre : G.σ → G'.σ → Prop) (Post : (Party → RQ) → G.σ → G'.σ → Prop)
  ora : ∀ z u u', Pre u u' → Coupled (fun r r' => (r.1 = r'.1 ∧ Planted P z r.1) ∧ Pre r.2 r'.2) 1 0
    (G.law (.inl (.inl (.oracle z))) u) (G'.law (.inl (.inl (.oracle z))) u')
  step : ∀ i n m u u', Pre u u' → Coupled (fun r r' => r.1 = r'.1 ∧ Pre r.2 r'.2) 1 0
    (G.law (.inl (.inl (.step i n m))) u) (G'.law (.inl (.inl (.step i n m))) u')
  fall : ∀ i u u', Pre u u' → Coupled (fun r r' => (r.1.isSome = r'.1.isSome ∧ ∀ w ∈ r.1, w.1.secrets.share = x i) ∧ Pre r.2 r'.2) 1 0
    (G.law (.inl (.inl (.corrupt i))) u) (G'.law (.inl (.inl (.corrupt i))) u')
  change : ∀ d d' u u', fits d d' → Pre u u' → Coupled (fun r r' => Post d.shares r.2 r'.2) 1 0
    (G.law (.inl (.inr d)) u) (G'.law (.inl (.inr d')) u')
  post : ∀ v, Keeps G.law G'.law (Post v)
  shows : ∀ v i u u', Post v u u' → ∀ r ∈ (G.law (.inl (.inl (.corrupt i))) u).support, ∀ w ∈ r.1, w.1.secrets.share = x i + v i
  fin : ∀ v f u u', Post v u u' → G.fin f u ≤ G'.fin f u'
  idle : ∀ f u u', Pre u u' → G.fin f u = 0
  spoilt : ∀ (f : Forgery types) u, G.fin { f with sig := ⟨[], 0, fun _ => false⟩ } u = 0
  le_one : ∀ f u, G.fin f u ≤ 1

/-! ## Calls beside the private streams -/
section
variable {G G' : Ground F T N} {S S' : G.σ → G'.σ → Prop}
/-- The states with the same table of streams. -/
def Beside (S : G.σ → G'.σ → Prop) (a : Tab Stream.Ans × G.σ) (b : Tab Stream.Ans × G'.σ) : Prop := a.1 = b.1 ∧ S a.2 b.2
theorem side_left (G : Ground F T N) (y t u) : G.side Stream.dist (.inl y) (t, u) = (G.law y u).map fun r => (r.1, t, r.2) := by
  simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem call_left {y y'} {U : After.Reply After.ideal F T N y → After.Reply After.ideal F T N y' → Prop} {a b : Tab Stream.Ans × _} (e : a.1 = b.1)
    (h : Coupled (fun r r' => U r.1 r'.1 ∧ S' r.2 r'.2) 1 0 (G.law y a.2) (G'.law y' b.2)) :
    Coupled (fun r r' => U r.1 r'.1 ∧ Beside S' r.2 r'.2) 1 0 (lawWith (G.side Stream.dist) (call (Sum.inl y)) a)
      (lawWith (G'.side Stream.dist) (call (Sum.inl y')) b) := by
  obtain ⟨t, u⟩ := a; obtain ⟨_, u'⟩ := b; cases e
  rw [lawWith_call, lawWith_call, side_left, side_left]
  exact Coupled.image h fun _ _ e => ⟨e.1, rfl, e.2⟩
theorem call_right (z) {a b} (e : Beside S a b) : Coupled (fun r r' => r.1 = r'.1 ∧ Beside S r.2 r'.2) 1 0
    (lawWith (G.side Stream.dist) (call (Sum.inr z)) a) (lawWith (G'.side Stream.dist) (call (Sum.inr z)) b) := by
  obtain ⟨t, u⟩ := a; obtain ⟨_, u'⟩ := b; obtain ⟨rfl, e⟩ := e
  rw [lawWith_call, lawWith_call]
  simp only [under, keeps]
  cases t z
  · simp only [lawWith_map, lawWith_sample, PMF.map_comp]
    exact Coupled.image (.refl _) fun _ _ c => c ▸ ⟨rfl, rfl, e⟩
  · simp only [lawWith_pure, PMF.pure_map]; exact Coupled.point ⟨rfl, rfl, e⟩
theorem stream_keeps (P : Public) (z) {a b} (e : Beside S a b) : Coupled (fun r r' => r.1 = r'.1 ∧ Beside S r.2 r'.2) 1 0
    (lawWith (G.side Stream.dist) (relay T N F P (.inr z)) a) (lawWith (G'.side Stream.dist) (relay T N F P (.inr z)) b) := by
  rcases z with ω | ω | ω <;> simp only [relay] <;> split_ifs <;> first | exact Coupled.point ⟨rfl, e⟩ | exact call_right _ e
end
/-- On each path whose answers are the drawn ones, the result meets L. -/
def Along {α : Type} (P : Public) (L : α → Prop) : Code α → Prop
  | .ret a => L a
  | .draw _ k => ∀ b, Along P L (k b)
  | .ask (.inl z) k => ∀ r, Planted P z r → Along P L (k r)
  | .ask (.inr _) k => ∀ r, Along P L (k r)
theorem Along.map {α β : Type} {P : Public} {L : β → Prop} {f : α → β} {p : Code α} (h : Along P (fun a => L (f a)) p) :
    Along P L (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask z k ih => cases z; exacts [fun r e => ih r (h r e), fun r => ih r (h r)]
theorem Along.of {α : Type} {P : Public} {L : α → Prop} {p : Code α} (h : Leaves L p) : Along P L p := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask z k ih => cases z; exacts [fun r _ => ih r (h r), fun r => ih r (h r)]
theorem Along.and {α : Type} {P : Public} {L L' : α → Prop} {p : Code α} (h : Along P L p) (h' : Along P L' p) :
    Along P (fun a => L a ∧ L' a) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw d k ih => exact fun b => ih b (h b) (h' b)
  | ask z k ih => cases z; exacts [fun r e => ih r (h r e) (h' r e), fun r => ih r (h r) (h' r)]
theorem Duo.code {P x fits} {G G' : Ground F T N} (D : Duo P x fits G G') {α : Type} {L : α → Prop} {p : Code α} (l : Along P L p) :
    ∀ a b, Beside D.Pre a b → Coupled (fun r r' => (r.1 = r'.1 ∧ L r.1) ∧ Beside D.Pre r.2 r'.2) 1 0
      (lawWith (G.side Stream.dist) (p.via (relay T N F P)) a) (lawWith (G'.side Stream.dist) (p.via (relay T N F P)) b) := by
  induction p with
  | ret a => exact fun _ _ e => Coupled.point ⟨⟨rfl, l⟩, e⟩
  | draw d k ih => exact fun a b e => Coupled.then (.refl d) fun y _ c => c ▸ ih y (l y) a b e
  | ask z k ih =>
    intro a b e
    refine (congrArg₂ _ (lawWith_seq ..) (lawWith_seq ..)).mpr ?_
    rcases z with z | z
    · exact Coupled.then (call_left (y := .inl (.inl (.oracle z))) (y' := .inl (.inl (.oracle z)))
        (U := fun r r' => r = r' ∧ Planted P z r) e.1 (D.ora z _ _ e.2))
        fun ⟨r, v⟩ ⟨_, v'⟩ ⟨⟨rfl, c⟩, e⟩ => ih r (l r c) v v' e
    · exact Coupled.then (stream_keeps P z e) fun ⟨r, v⟩ ⟨_, v'⟩ ⟨rfl, e⟩ => ih r (l r) v v' e

/-! ## The table of each view -/
/-- From round 24 on, a view with the first drawn coin has the drawn matrix and halves. -/
def Based (P : Public) (ι : ℕ) (v : View) : Prop :=
  24 ≤ ι → v.coin 0 = P.coin 0 → v.table.A = P.A ∧ (v.table.halvesSk, v.table.halvesOk) = P.halves
theorem take_based (P : Public) {ι r p} {v : View} (e : v.take ι r = some p) (b : Based P ι v) : Along P (Based P (ι + 1)) (onViews p) := by
  unfold View.take at e
  split at e <;> cases e
  · exact fun c => absurd c (by decide)
  · intro A a k b k' c _ e
    obtain rfl := (update_self 0 _ v.coin).symm.trans e
    exact ⟨a rfl, Prod.ext (b rfl) (c rfl)⟩
  all_goals first
    | exact fun _ e => b (by decide) e
    | exact fun _ _ e => b (by decide) e
theorem step_based (h : Party) (P : Public) (C) (s : Solo) (r) (b : Based P s.round s.view) :
    Along P (fun y => Based P y.2.round y.2.view) (s.step T N h C r) := by
  unfold Solo.step
  split_ifs
  · exact b
  cases e : s.view.take s.round r
  · exact b
  refine Along.map ?_
  have := take_based P e b
  revert this
  generalize onViews _ = p
  intro l
  induction p with
  | ret v =>
    show Based P (ite _ _ _ : Option _ × Solo).2.round (ite _ _ _ : Option _ × Solo).2.view
    split_ifs
    · show Based P (s.round + 1) (Option.getD (update (s.note T N h C r).sent (s.round + 1) (some v) (s.round + 1)) _)
      rw [update_self]; exact l
    · exact fun c => nomatch c
  | draw d k ih => exact fun y => ih y (l y)
  | ask z k ih => cases z; exacts [fun y c => ih y (l y c), fun y => ih y (l y)]

/-! ## The two runs -/
section
variable {h : Party} {κ : Made} {K : Kit} {b : Halves} {Γ : View → Gamma} {x : Party → RQ} {fits} {G G' : Ground F T N}
  (D : Duo K.pub x fits G G')
/-- The relation between the reduction and the run on stand-ins. -/
structure Tie (a : Bench × Tab Stream.Ans × G.σ) (c : Lone × Tab Stream.Ans × G'.σ) : Prop where
  bench : a.1 = ⟨K, c.1.1, { c.1.2.1 with lift := Bridge.mask c.1.2.2 c.1.2.1.lift }, c.1.2.2, a.1.added⟩
  lift : c.1.2.1.lift = unlisted K.pub ∘ x
  based : Based K.pub c.1.2.1.round c.1.2.1.view
  waits : c.1.1 = false → c.1.2.1.round = 21
  below : c.1.2.1.changed = false ∧ a.1.added = 0 ∧ Beside D.Pre a.2 c.2 ∨
    c.1.2.1.changed = true ∧ c.1.2.1.round = 31 ∧ Beside (D.Post a.1.added) a.2 c.2
/-- The change came on a view that is not sound. -/
def Lost (k : Bench) : Prop := k.named = true ∧ k.s.changed = true ∧ k.s.round = 31 ∧ ¬ k.Sound
theorem lost_stays (y) {k : Bench} (l : Lost k) : Leaves (fun r => Lost r.2) (answering T N h F y k) := by
  rcases y with ((z | ⟨i, run, m⟩ | i | ⟨_, y⟩) | z | r | i | i | d) | σ
  · exact Hop.leaves_map _ fun _ => l
  · exact Hop.leaves_map _ fun _ => l
  · simp only [answering]
    split_ifs
    · exact l
    all_goals exact Hop.leaves_map _ fun | none => l | some _ => l
  · exact y.elim
  · exact Hop.leaves_map _ fun _ => l
  · simp only [answering, step_last T N h _ _ r l.2.2.1]; exact l
  · exact l
  · exact l
  · simp only [answering]; rw [if_neg fun e => e.1 l.2.1]; exact l
  · simp only [answering]; rw [if_pos l.1]; exact l
variable (fit : ∀ (s s' : Solo) (d : Rest), s'.view = s.view → s'.given = s.given → s.lift = unlisted K.pub ∘ x →
    ∑ i, shift K s.view i ^ 2 ≤ 11650 ^ 2 → fits (Keygen.change K s' d) (settle κ b s.view (Γ s.view)
      (fun j => coefficientElement (s.point j).1 + d.shares j) d.keys (some d.handle)))
abbrev Joint (r : α × Bench × Tab Stream.Ans × G.σ) (r' : α × Lone × Tab Stream.Ans × G'.σ) : Prop := Lost r.2.1 ∨ r.1 = r'.1 ∧ Tie D r.2 r'.2
include fit in
theorem joint (y a c) (e : Tie D a c) : Coupled (Joint D) 1 0 (under (G.side Stream.dist) (answering T N h F) y a)
    (under (G'.side Stream.dist) (alone T N h F K.pub κ b (K.lead.whole K.pub.coin K.others) 0 Γ) y c) := by
  obtain ⟨⟨_, _, _, _, v⟩, u⟩ := a
  obtain ⟨⟨n, s, C⟩, u'⟩ := c
  obtain ⟨⟨⟩, lift, based, waits, below⟩ := e
  dsimp only at lift based waits below
  have same {u u'} (l : s.changed = false ∧ v = 0 ∧ Beside D.Pre u u' ∨ s.changed = true ∧ s.round = 31 ∧ Beside (D.Post v) u u') :
      Tie D (⟨K, n, { s with lift := Bridge.mask C s.lift }, C, v⟩, u) ((n, s, C), u') := ⟨rfl, lift, based, waits, l⟩
  have pass (m : Move (scheme F T N)) (pre : ∀ u u', D.Pre u u' → Coupled (fun r r' => r.1 = r'.1 ∧ D.Pre r.2 r'.2) 1 0
      (G.law (.inl (.inl m)) u) (G'.law (.inl (.inl m)) u')) : Coupled (Joint D) 1 0
      ((lawWith (G.side Stream.dist) ((·, (⟨K, n, { s with lift := Bridge.mask C s.lift }, C, v⟩ : Bench)) <$> pass T N F m) u).map
        fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (G'.side Stream.dist) ((·, n, s, C) <$> pass T N F m) u').map fun r => (r.1.1, r.1.2, r.2)) := by
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    rcases below with ⟨c, z, e⟩ | ⟨c, z, e⟩
    · exact Coupled.image (call_left (U := Eq) e.1 (pre _ _ e.2)) fun _ _ l => .inr ⟨l.1, same (.inl ⟨c, z, l.2⟩)⟩
    · exact Coupled.image (call_left (U := Eq) e.1 (D.post v (.inl (.inl m)) _ _ e.2)) fun _ _ l => .inr ⟨l.1, same (.inr ⟨c, z, l.2⟩)⟩
  have still {ρ : Type} (a : ρ) : Coupled (Joint D) 1 0
      ((lawWith (G.side Stream.dist) (pure (a, (⟨K, n, { s with lift := Bridge.mask C s.lift }, C, v⟩ : Bench))) u).map fun r => (r.1.1, r.1.2, r.2))
      ((lawWith (G'.side Stream.dist) (pure (a, n, s, C)) u').map fun r => (r.1.1, r.1.2, r.2)) :=
    Coupled.image (Coupled.point (U := fun r r' => r = (_, u) ∧ r' = (_, u')) ⟨rfl, rfl⟩) fun _ _ ⟨a, b⟩ => a ▸ b ▸ .inr ⟨rfl, same below⟩
  rcases y with ((z | ⟨i, run, m⟩ | i | ⟨_, y⟩) | z | r | i | i | d) | σ
  · exact pass _ fun u u' e => (D.ora z u u' e).mono (fun _ _ e => ⟨e.1.1, e.2⟩) le_rfl le_rfl
  · exact pass _ (D.step i run m)
  · simp only [under, answering, alone]
    by_cases c : i = h
    · rw [if_pos c, if_pos c]; exact still _
    rw [if_neg c, if_neg c, lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    have moved {y : RQ} (e : y - v i = x i) : update (Bridge.mask C s.lift) i (unlisted K.pub (y - v i)) = Bridge.mask (insert i C) s.lift := by
      rw [e, show unlisted K.pub (x i) = s.lift i by rw [lift]; rfl, mask_insert]
    rcases below with ⟨c, z, e⟩ | ⟨c, z, e⟩
    · refine Coupled.image (call_left (y := .inl (.inl (.corrupt i))) (y' := .inl (.inl (.corrupt i)))
        (U := fun r r' => r.isSome = r'.isSome ∧ ∀ w ∈ r, w.1.secrets.share = x i) e.1 (D.fall i _ _ e.2)) ?_
      rintro ⟨_ | w, _⟩ ⟨_ | w', _⟩ ⟨⟨a, l⟩, e⟩ <;> try cases a
      · exact .inr ⟨rfl, same (.inl ⟨c, z, e⟩)⟩
      · refine .inr ⟨by simp [c], ?_, lift, based, waits, .inl ⟨c, z, e⟩⟩
        show Bench.mk .. = _
        rw [moved (by rw [l w rfl, z]; exact sub_zero _)]
        rfl
    · have k := Keygen.Whole.Bridge.coupled_left (Q := fun r => ∀ w ∈ r.1, w.1.secrets.share = x i + v i)
        ((D.post v (.inl (.inl (.corrupt i))) _ _ e.2).mono (fun _ _ a _ => a) le_rfl le_rfl) (D.shows v i _ _ e.2)
      refine Coupled.image (call_left (U := fun r r' => (∀ w ∈ r, w.1.secrets.share = x i + v i) ∧ r = r') e.1
        (k.mono (fun _ _ a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩) le_rfl le_rfl)) ?_
      rintro ⟨_ | w, _⟩ ⟨_, _⟩ ⟨⟨l, ⟨⟩⟩, e⟩
      · exact .inr ⟨rfl, same (.inr ⟨c, z, e⟩)⟩
      · refine .inr ⟨rfl, ?_, lift, based, waits, .inr ⟨c, z, e⟩⟩
        show Bench.mk .. = _
        rw [moved (by rw [l w rfl]; exact add_sub_cancel_right ..)]
        rfl
  · exact y.elim
  · simp only [under, answering, alone]
    rw [lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    rcases below with ⟨c, z', e⟩ | ⟨c, z', e⟩
    · exact Coupled.image (stream_keeps _ z e) fun _ _ l => .inr ⟨l.1, same (.inl ⟨c, z', l.2⟩)⟩
    · exact Coupled.image (stream_keeps _ z e) fun _ _ l => .inr ⟨l.1, same (.inr ⟨c, z', l.2⟩)⟩
  · simp only [under, answering, alone]
    by_cases idle : s.round = 21 ∨ s.round = 31
    · have one (s' : Solo) (c : s'.round = s.round) : s'.step T N h C r = pure (none, s') :=
        idle.elim (fun d => Bridge.step_waits T N h _ s' r (c.trans d)) fun d => step_last T N h _ s' r (c.trans d)
      rw [one s rfl, one { s with lift := Bridge.mask C s.lift } rfl]
      exact still _
    obtain ⟨c, z, e⟩ := below.resolve_right fun e => idle (.inr e.2.1)
    rw [step_lift T N h C s r (y := Bridge.mask C s.lift) fun j m => if_pos m, via_map, Functor.map_map, lawWith_map, lawWith_map,
      PMF.map_comp, PMF.map_comp]
    refine Coupled.image (D.code ((step_based h K.pub C s r based).and (.of (Bridge.step_keeps T N h C s r))) _ _ e) ?_
    rintro ⟨⟨m, s'⟩, _⟩ ⟨_, _⟩ ⟨⟨⟨⟩, l, -, k₂, k₃⟩, e⟩
    refine .inr ⟨?_, ?_, k₂.trans lift, l, fun d => (idle (.inl (waits d))).elim, .inl ⟨k₃.trans c, z, e⟩⟩
    · cases m <;> simp
    · show Bench.mk .. = _
      rw [← k₂]; rfl
  · exact still _
  · have e : (if i ∈ C then some (Solo.point { s with lift := Bridge.mask C s.lift } i) else none) = if i ∈ C then some (s.point i) else none :=
      ite_congr rfl (fun m => congrArg (fun y => some (s.given i + y)) (if_pos m)) fun _ => rfl
    simp only [under, answering, alone, e]
    exact still _
  · simp only [under, answering, alone]
    by_cases c : s.Ready N h
    swap; · rw [if_neg c, if_neg (show ¬ Solo.Ready N h { s with lift := Bridge.mask C s.lift } from c)]; exact still _
    rw [if_pos c, if_pos (show Solo.Ready N h { s with lift := Bridge.mask C s.lift } from c), lawWith_map, lawWith_map, PMF.map_comp, PMF.map_comp]
    obtain ⟨-, z, e⟩ := below.resolve_right fun e => c.1 e.1
    have named : n = true := by_contra fun d => by cases (waits (Bool.not_eq_true _ ▸ d)).symm.trans c.2.1
    by_cases short : ∑ i, shift K s.view i ^ 2 ≤ 11650 ^ 2
    · refine Coupled.image (call_left (U := fun _ _ => True) e.1 ((D.change _ _ _ _ (fit s { s with lift := Bridge.mask C s.lift } d rfl rfl lift short)
        e.2).mono (fun _ _ a => ⟨trivial, a⟩) le_rfl le_rfl)) fun _ _ l => ?_
      exact .inr ⟨rfl, rfl, lift, based, waits, .inr ⟨rfl, c.2.1, l.2⟩⟩
    · exact Coupled.image (S := fun _ _ => True) (fun F F' one le => by
        refine (mean_le _ fun a _ => ?_).trans le_self_add
        rw [one_mul, ← mean_const _ (F a)]; exact mean_mono _ fun b _ => le a b trivial)
        fun _ _ _ => .inl ⟨named, rfl, c.2.1, fun e => short e.2.2⟩
  · simp only [under, answering, alone]
    cases n
    · refine Coupled.image (Coupled.point (U := fun r r' => r = (_, u) ∧ r' = (_, u')) ⟨rfl, rfl⟩) fun _ _ ⟨a, b⟩ => a ▸ b ▸ ?_
      exact .inr ⟨rfl, rfl, lift, fun c => absurd (show 24 ≤ 22 from c) (by decide), nofun,
        below.imp id fun e => absurd ((waits rfl).symm.trans e.2.1) (by decide)⟩
    · exact still _
include fit in
/-- The reduction after its choice, against the run on stand-ins after its own. -/
theorem Duo.runs {c : Count} (B : (solo T N h F c).Adversary) (f y) {W : Solo → Prop} (win : ∀ s : Solo, s.changed → s.view.coin = K.pub.coin →
      s.view.table.A = K.pub.A → (s.view.table.halvesSk, s.view.table.halvesOk) = K.pub.halves → ∑ i, shift K s.view i ^ 2 ≤ 11650 ^ 2 → W s)
    {t u u'} (e : D.Pre u u') :
    (mean (lawWith (G.side Stream.dist) ((B ()).serve (answering T N h F) ⟨K, false, .start f y 0, ∅, 0⟩ >>= fun r => pure (r.2.kept r.1)) (t, u))
      fun r => G.fin r.1 r.2.2) ≤ mean (lawWith (G'.side Stream.dist) ((fun r => if W r.2.2.1 then r.1 else
        { r.1 with sig := ⟨[], 0, fun _ => false⟩ }) <$> (B ()).serve (alone T N h F K.pub κ b (K.lead.whole K.pub.coin K.others) 0 Γ)
          (false, .start f y (unlisted K.pub ∘ x), ∅)) (t, u')) fun r => G'.fin r.1 r.2.2 := by
  rw [mean_lawWith_seq, mean_lawWith_map]
  refine (mean_lawWith_serve ..).trans_le (le_of_le_of_eq ?_ (mean_lawWith_serve ..).symm)
  refine Coupled.means (coupled_until (Lost := fun a => Lost a.1) (Inv := Tie D) (fun y a l r hr => ?_) (joint D fit) (B ())
    ⟨rfl, rfl, fun c => absurd (show 24 ≤ 21 from c) (by decide), fun _ => rfl, .inl ⟨rfl, rfl, rfl, e⟩⟩) (fun _ => (mean_pure ..).trans_le (D.le_one ..)) ?_
  · obtain ⟨q, hq, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact lawWith_leaves (lost_stays y l) _ q hq
  rintro ⟨g, k, v⟩ ⟨g', ⟨n, s, C⟩, v'⟩ l
  refine (mean_pure ..).trans_le ?_
  dsimp only [Bench.kept]
  by_cases sound : k.Sound
  swap; · rw [if_neg sound, D.spoilt]; exact zero_le
  rw [if_pos sound]
  obtain ⟨⟨⟩, bench, -, based, -, below⟩ := l.resolve_left fun l => l.2.2.2 sound
  rcases below with ⟨-, -, e⟩ | ⟨c, last, e⟩
  · rw [D.idle _ _ _ e.2]; exact zero_le
  dsimp only at bench based c last e
  rw [bench] at sound
  obtain ⟨a, a'⟩ := based (by omega) (congrFun sound.1 0)
  rw [if_pos (win s c sound.1 a a' sound.2.2)]
  exact D.fin _ _ _ _ e.2
end
end Graupel.Adaptive.Keygen.Back
