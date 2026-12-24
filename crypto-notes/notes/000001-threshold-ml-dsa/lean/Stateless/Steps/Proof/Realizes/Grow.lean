import Stateless.Steps.Proof.Realizes.Closed
import Nunatak.Engine.Proof.Tools.Replay
/-! # How the main table grows

While a run is not marked bad, each new point of the main table gives a value that the table neither gave nor named. So no two
points give one value, and a point whose value the table already named was in the table. It follows that a view fixes its history,
and that a history or an opened slot that the table holds now held since its last view was named. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Nunatak.Engine.Tools (Extends extends_refl extends_trans extends_ro)

variable {P : Setup} {T T' : Table P} {x y : Pt P} {h : B64}

/-! ## Names -/
theorem out_mem_names {v : Pt.Reply P x} (e : T x = some v) (o : x.out v = some h) : h ∈ Names T := ⟨x, v, e, .inl o⟩
theorem mem_names {v : Pt.Reply P x} (e : T x = some v) (o : h ∈ x.names) : h ∈ Names T := ⟨x, v, e, .inr o⟩
theorem names_mono (e : Extends T T') : Names T ⊆ Names T' := fun _ ⟨x, v, a, b⟩ => ⟨x, v, e x v a, b⟩
theorem names_update (T : Table P) (x : Pt P) (v : Pt.Reply P x) :
    Names (update T x (some v)) ⊆ Names T ∪ (x.names ∪ {h | x.out v = some h}) := by
  rintro h ⟨z, u, a, b⟩
  by_cases e : z = x
  · subst e
    rw [update_self, Option.some.injEq] at a
    subst a
    exact .inr (b.elim .inr .inl)
  · rw [update_of_ne e] at a
    exact .inl ⟨z, u, a, b⟩
theorem extends_update (e : T x = none) (v : Pt.Reply P x) : Extends T (update T x (some v)) := fun z u a => by
  rwa [update_of_ne fun c => by subst c; simp [e] at a]
theorem Inj.mono (e : Extends T T') (i : Inj T') : Inj T := fun x x' v v' h a a' => i x x' v v' h (e _ _ a) (e _ _ a')
theorem inj_empty : Inj (P := P) fun _ => none := fun _ _ _ _ _ a => nomatch a

/-! ## Fresh points -/
theorem Fresh.extends (f : Fresh T T') : Extends T T' := by
  obtain ⟨x, v, e, -, rfl⟩ := f
  exact extends_update e v
/-- A point whose value the table named was in the table. -/
theorem Fresh.back (f : Fresh T T') {v : Pt.Reply P x} (a : T' x = some v) (o : x.out v = some h) (n : h ∈ Names T) :
    T x = some v := by
  obtain ⟨z, u, e, d, rfl⟩ := f
  by_cases c : x = z
  · subst c
    rw [update_self, Option.some.injEq] at a
    subst a
    exact absurd ⟨e, h, o, .inl n⟩ d
  · rwa [update_of_ne c] at a
theorem Fresh.inj (f : Fresh T T') (i : Inj T) : Inj T' := by
  intro x x' v v' h a a' o o'
  obtain ⟨z, u, e, d, rfl⟩ := id f
  by_cases c : x = z <;> by_cases c' : x' = z
  · rw [c, c']
  · rw [update_of_ne c'] at a'
    exact i _ _ _ _ h (f.back a o (out_mem_names a' o')) a' o o'
  · rw [update_of_ne c] at a
    exact i _ _ _ _ h a (f.back a' o' (out_mem_names a o)) o o'
  · rw [update_of_ne c] at a; rw [update_of_ne c'] at a'
    exact i _ _ _ _ h a a' o o'
theorem Fresh.grow (f : Fresh T T') : Grow T T' := .single f
theorem Grow.rfl : Grow T T := Relation.ReflTransGen.refl
theorem Grow.trans {T'' : Table P} (g : Grow T T') (g' : Grow T' T'') : Grow T T'' := Relation.ReflTransGen.trans g g'
theorem Grow.extends (g : Grow T T') : Extends T T' := by
  induction g with
  | refl => exact extends_refl _
  | tail _ f ih => exact extends_trans ih f.extends
theorem Grow.names (g : Grow T T') : Names T ⊆ Names T' := names_mono g.extends
theorem Grow.inj (g : Grow T T') (i : Inj T) : Inj T' := by
  induction g with
  | refl => exact i
  | tail _ f ih => exact f.inj ih
/-- A point whose value the table named was in the table. -/
theorem Grow.back (g : Grow T T') {v : Pt.Reply P x} (a : T' x = some v) (o : x.out v = some h) (n : h ∈ Names T) :
    T x = some v := by
  induction g with
  | refl => exact a
  | tail g f ih => exact ih (f.back a o (Grow.names g n))
/-- A statement on a named view held before. -/
theorem Decodes.grow {Cl : Table P → B64 → Inst P → Prop} (D : Decodes Cl) (g : Grow T T') {z : Inst P} (n : h ∈ Names T)
    (c : Cl T' h z) : Cl T h z := by
  induction g with
  | refl => exact c
  | tail g f ih => exact ih (D.back _ _ _ _ f (Grow.names g n) c)

/-! ## Coins drawn along with a hash -/
/-- The point of the weights or of the coin that is drawn along with a hash. -/
def Pt.coin : (x : Pt P) → Pt.Reply P x → Option (Pt P)
  | .pub (.start _ VP), h => some (.pub (.weights VP h))
  | .pub (.chain ..), h => some (.pub (.point h))
  | .hs VP i, h => some (if i = 0 then .pub (.weights VP h) else .pub (.point h))
  | _, _ => none
theorem closed_iff : Closed T ↔ ∀ x v y, T x = some v → x.coin v = some y → ∃ u, T y = some u := by
  simp only [← Option.ne_none_iff_exists']
  refine ⟨fun c x v y a e => ?_, fun c => ⟨fun _ _ _ a => c _ _ _ a rfl, fun _ _ _ _ a => c _ _ _ a rfl,
    fun _ _ a => c _ _ _ a rfl, fun _ _ _ hi a => c _ _ _ a (by simp [Pt.coin, hi])⟩⟩
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | ⟨VP, i⟩ | _ | _ | _ | _ <;> simp only [Pt.coin, reduceCtorEq] at e
  · cases e; exact c.start _ _ _ a
  · cases e; exact c.chain _ _ _ _ a
  · split at e <;> cases e
    · next hi => subst hi; exact c.zero _ _ a
    · next hi => exact c.succ _ _ _ hi a
theorem Closed.coin (c : Closed T) {v : Pt.Reply P x} (a : T x = some v) (e : x.coin v = some y) : ∃ u, T y = some u :=
  closed_iff.1 c x v y a e
theorem closed_empty : Closed (P := P) fun _ => none := closed_iff.2 fun _ _ _ a => nomatch a
/-- The point of a coin names the hash, gives no value of 64 bytes and has no coin of its own. -/
theorem Pt.coin_spec {v : Pt.Reply P x} (e : x.coin v = some y) : ∃ h, x.out v = some h ∧ h ∈ y.names ∧
    y.names ⊆ insert h x.names ∧ (∀ u, y.out u = none ∧ y.coin u = none) ∧ y ≠ x ∧
    ((∃ VP, y = .pub (.weights VP h)) ∨ y = .pub (.point h)) := by
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | ⟨VP, i⟩ | _ | _ | _ | _ <;> simp only [Pt.coin, reduceCtorEq] at e
  · cases e; exact ⟨_, rfl, by simp [Pt.names], by simp [Pt.names, Set.pair_comm], fun _ => ⟨rfl, rfl⟩, by simp, .inl ⟨_, rfl⟩⟩
  · cases e; exact ⟨_, rfl, by simp [Pt.names], by simp [Pt.names], fun _ => ⟨rfl, rfl⟩, by simp, .inr rfl⟩
  · split at e <;> cases e
    · exact ⟨_, rfl, by simp [Pt.names], by simp [Pt.names, Set.pair_comm], fun _ => ⟨rfl, rfl⟩, by simp, .inl ⟨_, rfl⟩⟩
    · exact ⟨_, rfl, by simp [Pt.names], by simp [Pt.names], fun _ => ⟨rfl, rfl⟩, by simp, .inr rfl⟩
/-- The table after the coin of the hash `v` at `x` is read. -/
def Pt.after (x : Pt P) (v : Pt.Reply P x) (T : Table P) : PMF (Table P) :=
  (x.coin v).elim (.pure T) fun y => (ro (Pt.law P) y T).map Prod.snd
/-- A step reads its point, and then the coin of the value. -/
theorem law_step (x : Pt P) (T : Table P) : lawWith (ro (Pt.law P)) x.step T =
    (ro (Pt.law P) x T).bind fun r => (x.after r.1 r.2).map (r.1, ·) := by
  have one (x : Pt P) (n : ∀ v, x.coin v = none) : lawWith (ro (Pt.law P)) (call x) T =
      (ro (Pt.law P) x T).bind fun r => (x.after r.1 r.2).map (r.1, ·) := by
    simp only [lawWith_call, Pt.after, n, Option.elim, PMF.pure_map]
    exact (PMF.bind_pure _).symm
  have two (y : Pt P) {α : Type} (a : α) (T : Table P) : lawWith (ro (Pt.law P)) (call y >>= fun _ => pure a) T =
      ((ro (Pt.law P) y T).map Prod.snd).map (a, ·) := by
    rw [lawWith_call_seq, PMF.map_comp]; rfl
  rcases x with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | ⟨VP, i⟩ | _ | _ | _ | _
  case pub.start => exact (lawWith_call_seq ..).trans (congrArg _ (funext fun r => two ..))
  case pub.chain => exact (lawWith_call_seq ..).trans (congrArg _ (funext fun r => two ..))
  case hs =>
    refine (lawWith_call_seq ..).trans (congrArg _ (funext fun r => ?_))
    by_cases hi : i = 0
    · simp only [Pt.after, Pt.coin, if_pos hi, Option.elim]; exact two ..
    · simp only [Pt.after, Pt.coin, if_neg hi, Option.elim]; exact two ..
  all_goals exact one _ fun _ => rfl
theorem mem_after {v : Pt.Reply P x} (a : T' ∈ (x.after v T).support) :
    (x.coin v = none ∧ T' = T) ∨ ∃ y u, x.coin v = some y ∧ T' = update T y (some u) ∧ ∀ u', T y = some u' → u = u' := by
  unfold Pt.after at a
  rcases e : x.coin v with _ | y <;> rw [e] at a
  · exact .inl ⟨rfl, (PMF.mem_support_pure_iff _ _).1 a⟩
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
    exact .inr ⟨y, r.1, rfl, mem_ro _ hr⟩
theorem mem_step {r : Pt.Reply P x × Table P} (a : r ∈ (lawWith (ro (Pt.law P)) x.step T).support) :
    (∀ v, T x = some v → r.1 = v) ∧ r.2 ∈ (x.after r.1 (update T x (some r.1))).support := by
  rw [law_step, PMF.mem_support_bind_iff] at a
  obtain ⟨r₁, h₁, a⟩ := a
  obtain ⟨T₂, h₂, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  exact ⟨(mem_ro _ h₁).2, (mem_ro _ h₁).1 ▸ h₂⟩
theorem update_held {v : Pt.Reply P x} (a : T x = some v) : update T x (some v) = T := update_eq_self_iff.2 a.symm

section Step
variable {r : Pt.Reply P x × Table P} (a : r ∈ (lawWith (ro (Pt.law P)) x.step T).support)
include a
theorem step_extends : Extends T r.2 := Nunatak.Engine.Tools.replayGrows _ _ _ r a
/-- A step changes the table at its point and at the coin of its answer alone. -/
theorem step_frame (n : y ≠ x) (n' : x.coin r.1 ≠ some y) : r.2 y = T y := by
  rcases mem_after (mem_step a).2 with ⟨-, e⟩ | ⟨z, u, c, e, -⟩
  · rw [e, update_of_ne n]
  · rw [e, update_of_ne fun k => n' (by rw [c, k]), update_of_ne n]
theorem step_holds : r.2 x = some r.1 := by
  rcases mem_after (mem_step a).2 with ⟨-, e⟩ | ⟨z, u, c, e, -⟩
  · rw [e, update_self]
  · obtain ⟨-, -, -, -, -, n, -⟩ := Pt.coin_spec c
    rw [e, update_of_ne n.symm, update_self]
theorem step_closed (c : Closed T) : Closed r.2 := by
  refine closed_iff.2 fun z v y e k => ?_
  by_cases hz : z = x
  · subst hz
    obtain rfl : r.1 = v := Option.some.inj ((step_holds a).symm.trans e)
    rcases mem_after (mem_step a).2 with ⟨n, -⟩ | ⟨y', u, k', e', -⟩
    · rw [n] at k; cases k
    · obtain rfl : y' = y := Option.some.inj (k'.symm.trans k)
      exact ⟨u, by rw [e', update_self]⟩
  by_cases hc : x.coin r.1 = some z
  · obtain ⟨-, -, -, -, n, -⟩ := Pt.coin_spec hc
    rw [(n v).2] at k; cases k
  · rw [step_frame a hz hc] at e
    obtain ⟨u, hu⟩ := c.coin e k
    exact ⟨u, step_extends a _ _ hu⟩
theorem step_grow (d : ¬ Dup T x r.1) : Grow T r.2 := by
  have g : Grow T (update T x (some r.1)) := by
    rcases e : T x with _ | v
    · exact Fresh.grow ⟨x, r.1, e, d, rfl⟩
    · rw [(mem_step a).1 v e, update_held e]; exact .rfl
  rcases mem_after (mem_step a).2 with ⟨-, e⟩ | ⟨y, u, c, e, k⟩
  · exact e ▸ g
  · obtain ⟨-, -, -, -, n, -⟩ := Pt.coin_spec c
    rw [e]
    rcases e' : update T x (some r.1) y with _ | u'
    · exact g.trans (Fresh.grow ⟨y, u, e', fun ⟨_, _, o, _⟩ => by simp [(n u).1] at o, rfl⟩)
    · rw [k u' e', update_held e']; exact g
end Step
/-- A step on a point that a closed table holds gives its value and changes nothing. -/
theorem step_held (c : Closed T) {v : Pt.Reply P x} (e : T x = some v) : lawWith (ro (Pt.law P)) x.step T = .pure (v, T) := by
  rw [law_step, ro_some _ e, PMF.pure_bind, Pt.after]
  rcases k : x.coin v with _ | y
  · exact PMF.pure_map ..
  · obtain ⟨u, hu⟩ := c.coin e k
    simp only [Option.elim, ro_some _ hu, PMF.pure_map]

/-! ## Steps and runs of the host of the tables -/
section Base
variable {Cl : Table P → B64 → Inst P → Prop} {β : Tabs P}
theorem mem_base_pt {r : Pt.Reply P x × Tabs P} (a : r ∈ (base Cl (.inl x) β).support) :
    (r.1, r.2.T) ∈ (lawWith (ro (Pt.law P)) x.step β.T).support ∧ r.2.S = β.S ∧ r.2.C = β.C ∧
      (r.2.bad ↔ β.bad ∨ Dup β.T x r.1 ∨ ¬ Safe Cl r.2.T) := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  exact ⟨hu, rfl, rfl, Iff.rfl⟩
theorem mem_base_side {z : B64 ⊕ Cell P} {r : Base.Reply P (.inr z) × Tabs P} (a : r ∈ (base Cl (.inr z) β).support) :
    r.2.T = β.T ∧ r.2.bad = β.bad := by
  rcases z with V | z <;> obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a <;> exact ⟨rfl, rfl⟩
/-- A step on a point of the main table that ends not bad. -/
theorem base_pt {r : Pt.Reply P x × Tabs P} (a : r ∈ (base Cl (.inl x) β).support) (b : ¬ r.2.bad) :
    ¬ β.bad ∧ Grow β.T r.2.T ∧ Safe Cl r.2.T ∧ r.2.T x = some r.1 := by
  obtain ⟨s, -, -, e⟩ := mem_base_pt a
  rw [e, not_or, not_or, not_not] at b
  exact ⟨b.1, step_grow s b.2.1, b.2.2, step_holds s⟩
/-- A step on a point that the table holds. -/
theorem base_held (c : Closed β.T) (s : Safe Cl β.T) {v : Pt.Reply P x} (e : β.T x = some v) :
    base Cl (.inl x) β = .pure (v, β) := by
  have : (β.bad ∨ Dup β.T x v ∨ ¬ Safe Cl β.T) = β.bad := by simp [Dup, e, s]
  simp only [base, step_held c e, PMF.pure_map, this]
/-- The table is closed, and while the run is not bad no two points gave one value and each chain on a false statement is doomed. -/
def Tabs.Good (Cl : Table P → B64 → Inst P → Prop) (β : Tabs P) : Prop := Closed β.T ∧ (¬ β.bad → Inj β.T ∧ Safe Cl β.T)
theorem good_init : (St.init (P := P)).2.Good Cl := ⟨closed_empty, fun _ => ⟨inj_empty, fun _ _ _ _ _ _ _ _ _ _ c => nomatch c.1⟩⟩
/-- The table extends the table of `β`; a bad run stays bad; and while the run is not bad the table grew by fresh points. -/
def Tabs.Later (β β' : Tabs P) : Prop := Extends β.T β'.T ∧ (¬ β'.bad → ¬ β.bad ∧ Grow β.T β'.T)
theorem Tabs.Later.rfl : β.Later β := ⟨extends_refl _, fun b => ⟨b, .rfl⟩⟩
theorem Tabs.Later.trans {β' β'' : Tabs P} (l : β.Later β') (l' : β'.Later β'') : β.Later β'' :=
  ⟨extends_trans l.1 l'.1, fun b => ⟨(l.2 (l'.2 b).1).1, (l.2 (l'.2 b).1).2.trans (l'.2 b).2⟩⟩
theorem base_later {z : Base P} {r : Base.Reply P z × Tabs P} (a : r ∈ (base Cl z β).support) : β.Later r.2 := by
  rcases z with x | z
  · exact ⟨step_extends (mem_base_pt a).1, fun b => ⟨(base_pt a b).1, (base_pt a b).2.1⟩⟩
  · rw [Tabs.Later, (mem_base_side a).1, (mem_base_side a).2]; exact Tabs.Later.rfl
theorem base_good {z : Base P} {r : Base.Reply P z × Tabs P} (a : r ∈ (base Cl z β).support) (g : β.Good Cl) : r.2.Good Cl := by
  rcases z with x | z
  · refine ⟨step_closed (mem_base_pt a).1 g.1, fun b => ?_⟩
    obtain ⟨b₀, k, s, -⟩ := base_pt a b
    exact ⟨k.inj (g.2 b₀).1, s⟩
  · rwa [Tabs.Good, (mem_base_side a).1, (mem_base_side a).2]
variable {α : Type} {p : OnBase P α} {r : α × Tabs P}
theorem run_later (a : r ∈ (lawWith (base Cl) p β).support) : β.Later r.2 :=
  lawWith_inv (Inv := β.Later) (fun _ _ l _ k => l.trans (base_later k)) p .rfl r a
theorem run_good (a : r ∈ (lawWith (base Cl) p β).support) (g : β.Good Cl) : r.2.Good Cl :=
  lawWith_inv (Inv := Tabs.Good Cl) (fun _ _ l _ k => base_good k l) p g r a
end Base
section Ideal
variable {J : Party} {held : Held P} {Cl : Table P → B64 → Inst P → Prop} {z : Core P} {σ : St P} {r : Core.Reply P z × St P}
theorem ideal_later (a : r ∈ (ideal J held Cl z σ).support) : σ.2.Later r.2.2 := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  exact run_later (r := u) hu
theorem ideal_good (a : r ∈ (ideal J held Cl z σ).support) (g : σ.2.Good Cl) : r.2.2.Good Cl := by
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 a
  exact run_good (r := u) hu g
end Ideal

/-! ## Histories -/
section Hist
variable {s s' : Sess} {l l' : Dig} {views views' : ℕ → B64} {slots slots' : ℕ → Slots} {n n' m : ℕ}
theorem blank_eq_of_header (e : s.header = s'.header) : s.blank = s'.blank := by
  obtain ⟨k, p, _, D, E₁, E₂, it⟩ := s
  obtain ⟨k', p', _, D', E₁', E₂', it'⟩ := s'
  simp only [Sess.header, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rfl
theorem eq_of_header (b : s.blank = s) (b' : s'.blank = s') (e : s.header = s'.header) : s = s' :=
  b.symm.trans ((blank_eq_of_header e).trans b')
theorem Hist.mono (e : Extends T T') (H : Hist T s l views slots n) : Hist T' s l views slots n :=
  ⟨e _ _ H.1, fun m hm => e _ _ (H.2 m hm)⟩
theorem Hist.take (H : Hist T s l views slots n) (hm : m ≤ n) : Hist T s l views slots m := ⟨H.1, fun k hk => H.2 k (hk.trans_le hm)⟩
theorem Hist.view_mem (H : Hist T s l views slots n) (hm : m ≤ n) : views m ∈ Names T := by
  rcases m with _ | m
  · exact out_mem_names H.1 rfl
  · exact out_mem_names (H.2 m hm) rfl
theorem Hist.slot_mem (H : Hist T s l views slots n) (hm : m < n) {a b : Place} (ne : a ≠ b) (e : slots m a b = some h) :
    h ∈ Names T := mem_names (H.2 m hm) (.inr ⟨a, b, ne, e⟩)
/-- **A view fixes its history.** -/
theorem Hist.unique (i : Inj T) (H : Hist T s l views slots n) (H' : Hist T s' l' views' slots' n') (e : views n = views' n') :
    l = l' ∧ s.header = s'.header ∧ n = n' ∧ (∀ m ≤ n, views m = views' m) ∧ ∀ m < n, slots m = slots' m := by
  induction n generalizing n' with
  | zero =>
    rcases n' with _ | n'
    · have := i _ _ _ _ _ H.1 H'.1 rfl (congrArg some e.symm)
      simp only [Pt.pub.injEq, Call.first.injEq] at this
      exact ⟨this.1, this.2, rfl, fun m hm => by rwa [Nat.le_zero.1 hm], fun _ hm => nomatch hm⟩
    · cases i _ _ _ _ _ H.1 (H'.2 n' n'.lt_succ_self) rfl (congrArg some e.symm)
  | succ n ih =>
    rcases n' with _ | n'
    · cases i _ _ _ _ _ (H.2 n n.lt_succ_self) H'.1 rfl (congrArg some e.symm)
    · have := i _ _ _ _ _ (H.2 n n.lt_succ_self) (H'.2 n' n'.lt_succ_self) rfl (congrArg some e.symm)
      simp only [Pt.pub.injEq, Call.next.injEq] at this
      obtain ⟨a, b, rfl, c, d⟩ := ih (H.take n.le_succ) (H'.take n'.le_succ) this.1
      refine ⟨a, b, rfl, fun m hm => ?_, fun m hm => ?_⟩
      · exact (Nat.of_le_succ hm).elim (c m) fun k => k ▸ e
      · exact (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (d m) fun k => k ▸ this.2
/-- The same for sessions with no message. -/
theorem Hist.unique_blank (i : Inj T) (b : s.blank = s) (b' : s'.blank = s') (H : Hist T s l views slots n)
    (H' : Hist T s' l' views' slots' n') (e : views n = views' n') :
    s = s' ∧ l = l' ∧ n = n' ∧ (∀ m ≤ n, views m = views' m) ∧ ∀ m < n, slots m = slots' m :=
  have ⟨a, c, d⟩ := H.unique i H' e
  ⟨eq_of_header b b' c, a, d⟩
/-- The views of a history are distinct. -/
theorem Hist.views_inj (i : Inj T) (H : Hist T s l views slots n) {m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n) (e : views m = views m') :
    m = m' := ((H.take hm).unique i (H.take hm') e).2.2.1
/-- **A history that ends in a named view held before.** -/
theorem Hist.back (g : Grow T T') (H : Hist T' s l views slots n) (k : views n ∈ Names T) : Hist T s l views slots n := by
  induction n with
  | zero => exact ⟨g.back H.1 rfl k, fun _ hm => nomatch hm⟩
  | succ n ih =>
    have a := g.back (H.2 n n.lt_succ_self) rfl k
    have H₀ := ih (H.take n.le_succ) (mem_names a (.inl rfl))
    exact ⟨H₀.1, fun m hm => (Nat.lt_succ_iff_lt_or_eq.1 hm).elim (H₀.2 m) fun e => e ▸ a⟩
variable {held : Held P} {a b : Place} {c c' : Body P}
theorem Wired.mono (e : Extends T T') (w : Wired held T s views slots m a b c) : Wired held T' s views slots m a b c :=
  have ⟨ct, t, h, k₁, k₂, k₃⟩ := w
  ⟨ct, t, h, k₁, e _ _ k₂, k₃⟩
/-- **A slot fixes its message.** -/
theorem Wired.unique (i : Inj T) (w : Wired held T s views slots m a b c) (w' : Wired held T s views' slots' m a b c')
    (ev : views m = views' m) (es : slots m a b = slots' m a b) : c = c' := by
  obtain ⟨ct, t, h, k₁, k₂, rfl⟩ := w
  obtain ⟨ct', t', h', k₁', k₂', rfl⟩ := w'
  obtain rfl : h = h' := Option.some.inj (k₁.symm.trans (es.trans k₁'))
  have := i _ _ _ _ h k₂ k₂' rfl rfl
  simp only [Pt.pub.injEq, Call.slot.injEq, Prod.mk.injEq, Payload.sealed.injEq] at this
  rw [this.1, ev]
/-- **A message in a slot of a history held before.** -/
theorem Wired.back (g : Grow T T') (H : Hist T s' l views slots n) (hm : m < n) (ne : a ≠ b)
    (w : Wired held T' s views slots m a b c) : Wired held T s views slots m a b c :=
  have ⟨ct, t, h, k₁, k₂, k₃⟩ := w
  ⟨ct, t, h, k₁, g.back k₂ rfl (H.slot_mem hm ne k₁), k₃⟩
end Hist
end Stateless.Steps.Ops
