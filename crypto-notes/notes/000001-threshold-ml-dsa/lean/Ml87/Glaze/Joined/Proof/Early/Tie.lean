import Ml87.Glaze.Joined.Proof.Early.Local
-- A copy of `Glaze.Joined.Proof.Early.Tie` at the constants of ML-DSA-87.
/-! # The tie for one pool, and the calls of members -/
noncomputable section
namespace Glaze.Game.Joined.Delay
open Common hiding Vec
open Function Classical
open Finset hiding image
variable {Γ : Setting} (C : Finset (Party Γ.ρ))

/-- The links of the named shares. -/
def namedLinks (d : Drawn Γ) (lam : Columns) (g : ℕ) : Four := ∑ l ∈ d.set, linking lam (d.named g l)
def Done (d : Drawn Γ) : Prop := ∃ v ∈ d.vouched d.last, d.Passes C v
/-- The distribution of the values: before the links of `last` are read, after that, and after the pass. -/
def Phase (d : Drawn Γ) (l : Late Γ) (H : PMF (ℕ → Quartet)) : Prop :=
  d.links = none ∧ l.shares = none ∧ H = d.deal ∨ ∃ u lam, d.links = some u ∧ (l.opened d.last).map (·.2) = some lam ∧
    (l.shares = none ∧ ¬ Done C d ∧ H = givenLinks d.order lam (u + namedLinks d lam) ∨
      ∃ x, l.shares = some (d.share x) ∧ Done C d ∧ Fits d.order lam (u + namedLinks d lam) x ∧ H = .pure x)
structure Sane (id : Sid) (d : Drawn Γ) (l : Late Γ) (wait : Party Γ.ρ → List (Run Γ)) : Prop where
  set : l.set = d.set
  order : l.order = d.order
  last : l.last = d.last
  mem : d.last ∈ d.set
  good : d.last ∉ C
  admitted : l.admitted = d.set
  due : l.due = some fun g => d.named g d.last + ∑ j ∈ d.set ∩ C, d.named g j
  taken : ∀ i ∈ l.taken, i ∈ d.set ∧ i ∉ C
  took : ∀ i ∈ d.taken, i ∈ C
  sealed : ∀ i ∈ l.sealed, i ∈ l.taken
  opened : ∀ i, l.opened i ≠ none → i ∈ l.sealed
  vouched : ∀ i v, l.vouched i = some v → (l.opened i).map (·.2) = some v.lam
  plain : ∀ i, ∀ x ∈ wait i, Plain id x
  waits : ∀ i ∉ C, after (wait i) (d.vouched i) = l.vouched i
  idle : ∀ i ∈ C, wait i = []
  linked : d.vouched d.last ≠ none → d.links ≠ none
/-- The state on the left, for the values `x`. -/
def build (d : Drawn Γ) (l : Late Γ) (wait : Party Γ.ρ → List (Run Γ)) (x : ℕ → Quartet) : Left Γ :=
  (some ⟨d.set, d.order, d.last, d.named, d.taken ∪ l.taken, if (d.taken ∪ l.taken).Nonempty then some x else none, d.vouched⟩,
    fun i => ⟨if i ∈ l.taken then some (d.order.quartets, d.share x i) else none, i ∈ l.sealed, (l.opened i).map (·.2), l.vouched i ≠ none, wait i⟩)
def Tie (id : Sid) (y : Right Γ) (ν : PMF (Left Γ)) : Prop :=
  y = (none, none) ∧ ν = .pure (none, fun _ => {}) ∨ ∃ d l wait H, y = (some d, some l) ∧ Sane C id d l wait ∧ Phase C d l H ∧ ν = H.map (build d l wait)
variable {C} {id : Sid} {d d' : Drawn Γ} {l l' : Late Γ} {wait : Party Γ.ρ → List (Run Γ)} {H : PMF (ℕ → Quartet)} {i : Party Γ.ρ}

theorem Sane.prefix (s : Sane C id d l wait) (hi : i ∉ C) {v} (e : d.vouched i = some v) : l.vouched i = some v := by rw [← s.waits i hi, e, after_some]
theorem Sane.seated (s : Sane C id d l wait) {v} (e : l.vouched i = some v) : i ∈ l.taken := s.sealed i (s.opened i fun z => by simpa [z] using s.vouched i v e)
theorem Phase.keep (h : Phase C d l H) (e : d'.toCoins = { d.toCoins with taken := d'.taken, vouched := d'.vouched }) (links : d'.links = d.links) (done : Done C d' ↔ Done C d)
    (shares : l'.shares = l.shares) (opened : ∀ y, l.opened d.last = some y → l'.opened d.last = some y) : Phase C d' l' H := by
  obtain ⟨⟨set, order, last, named, taken, values, vouched⟩, links'⟩ := d'
  cases e; cases links
  obtain h | ⟨u, lam, h₁, h₂, h⟩ := h
  · exact .inl ⟨h.1, shares.trans h.2.1, h.2.2⟩
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h₂
  refine .inr ⟨u, _, h₁, by rw [opened y hy]; rfl, h.imp (fun h => ⟨shares.trans h.1, mt done.1 h.2.1, h.2.2⟩) fun ⟨x, h⟩ => ⟨x, shares.trans h.1, done.2 h.2.1, h.2.2⟩⟩
theorem Phase.fits (h : Phase C d l H) {x} (hx : x ∈ H.support) {u lam} (hu : d.links = some u) (hl : (l.opened d.last).map (·.2) = some lam) : Fits d.order lam (u + namedLinks d lam) x := by
  obtain h | ⟨u', lam', h₁, h₂, h⟩ := h
  · cases h.1.symm.trans hu
  cases h₁.symm.trans hu; cases h₂.symm.trans hl
  obtain ⟨-, -, rfl⟩ | ⟨x, -, -, f, rfl⟩ := h
  · exact fits_given hx
  · cases (PMF.mem_support_pure_iff ..).1 hx; exact f
theorem Phase.first (h : Phase C d l H) (s : Sane C id d l wait) (e : ¬ (d.taken ∪ l.taken).Nonempty) : H = d.deal := by
  obtain h | ⟨u', lam', -, h₂, -⟩ := h
  · exact h.2.2
  · exact absurd ⟨_, mem_union_right _ (s.sealed _ (s.opened d.last fun z => by simp [z] at h₂))⟩ e
/-- The test of the early session on the values is the test of the relay. -/
theorem passes_iff (s : Sane C id d l wait) (h : Phase C d l H) {x} (hx : x ∈ H.support) (v : Transcript Γ) :
    ((∀ j ∈ d.set, j ∉ C → d.vouched j = some v) ∧ v.links = (List.range d.order.quartets).map fun g => linkOf v.lam (x g).1 (x g).2) ↔ d.Passes C v := by
  refine and_congr_right fun all => ?_
  have e := all _ s.mem s.good
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 (s.linked (by rw [e]; nofun))
  have f := h.fits hx hu (s.vouched _ v (s.prefix s.good e))
  rw [show ((List.range d.order.quartets).map fun g => linkOf v.lam (x g).1 (x g).2) = _ from List.map_congr_left fun g hg => f g (List.mem_range.1 hg)]
  simp only [hu, Option.mem_def, Option.some.injEq, exists_eq_left']
  rfl
theorem early_passed (s : Sane C id d l wait) (h : Phase C d l H) {x} (hx : x ∈ H.support) (i id') : earlyAt C i (.passed id') (build d l wait x).1 =
    .pure ((d.vouched i).bind fun v => if d.Passes C v then some (d.share x i) else none, (build d l wait x).1) := by
  refine congrArg (fun a => PMF.pure (a, _)) ?_
  simp only [build, Option.bind_some, bind]
  cases d.vouched i with
  | none => rfl
  | some v =>
  simp only [Option.bind_some]
  by_cases ne : (d.taken ∪ l.taken).Nonempty
  · simp only [if_pos ne, Option.bind_some, passes_iff s h hx]; rfl
  · rw [if_neg ne, if_neg fun p : d.Passes C v => ne ⟨_, mem_union_right _ (s.seated (s.prefix s.good (p.1 _ s.mem s.good)))⟩]; rfl
theorem done_iff (s : Sane C id d l wait) (hi : i ∉ C) (m : i ∈ d.set) : Done C d ↔ ∃ v, d.vouched i = some v ∧ d.Passes C v :=
  ⟨fun ⟨v, _, p⟩ => ⟨v, p.1 i m hi, p⟩, fun ⟨v, _, p⟩ => ⟨v, p.1 _ s.mem s.good, p⟩⟩
theorem tied {α : Type} {a : α} {f : Left Γ → PMF (α × Left Γ)} {wait'} (s : Sane C id d' l' wait') (h : Phase C d' l' H)
    (e : ∀ x ∈ H.support, f (build d l wait x) = .pure (a, build d' l' wait' x)) : Mix (Tie C id) ((H.map (build d l wait)).bind f) (.pure (a, some d', some l')) := by
  refine .of_eq ?_ rfl (.pure (μ := H.map (build d' l' wait')) (.inr ⟨_, _, _, _, rfl, s, h, rfl⟩))
  rw [PMF.bind_map, PMF.map_comp]
  exact bind_congr_support H e
theorem empty {α : Type} {a : α} {f : Left Γ → PMF (α × Left Γ)} (e : f (none, fun _ => {}) = .pure (a, none, fun _ => {})) :
    Mix (Tie C id) ((PMF.pure (none, fun _ => {})).bind f) (.pure (a, none, none)) :=
  .of_eq (by rw [PMF.pure_bind, e, PMF.pure_map]) rfl (.pure (.inl ⟨rfl, rfl⟩))
/-- The draw at the first take. -/
theorem taking (s : Sane C id d l wait) (h : Phase C d l H) {α : Type} (f : Left Γ → (ℕ → Quartet) → α) :
    ((H.map (build d l wait)).bind fun a => ((a.1.bind (·.values)).elim d.deal pure).map (f a)) = H.map fun x => f (build d l wait x) x := by
  rw [PMF.bind_map]
  by_cases e : (d.taken ∪ l.taken).Nonempty
  · simp only [comp_def, build, if_pos e, Option.bind_some, Option.elim_some, pure, PMF.pure_map]; rfl
  · have same (x x') : build d l wait x = build d l wait x' := by
      have no (j) : j ∉ l.taken := fun m => e ⟨j, mem_union_right _ m⟩
      simp only [build, if_neg e, if_neg (no _)]
    rw [h.first s e]
    refine (congrArg _ (funext fun x => ?_)).trans (PMF.bind_const ..)
    rw [comp_apply, show (build d l wait x).1.bind (·.values) = none from if_neg e]
    exact congrArg (PMF.map · _) (funext fun x' => by rw [same x x'])

/-- **An honest member.** -/
theorem good_at (hi : i ∉ C) (x : Run Γ) {y ν} (k : Tie C (poolOf x) y ν) : Mix (Tie C (poolOf x)) (ν.bind (leftAt C i x)) (.pure ((lateAt i x y.2).1, y.1, (lateAt i x y.2).2)) := by
  obtain ⟨rfl, rfl⟩ | ⟨d, l, wait, H, rfl, s, h, rfl⟩ := k
  · cases x <;> refine empty ?_ <;> simp [leftAt, earlyAt, lateAt, pure, PMF.pure_map]
  have out : i ∉ d.taken := fun m => hi (s.took i m)
  have push (p : Plain (poolOf x) x) (j) : ∀ y ∈ update wait i (wait i ++ [x]) j, Plain (poolOf x) y := fun y hy => by
    by_cases e : j = i
    · subst e; rw [update_self] at hy; exact (List.mem_append.1 hy).elim (s.plain j y) fun m => List.mem_singleton.1 m ▸ p
    · rw [update_of_ne e] at hy; exact s.plain j y hy
  have idle : ∀ j ∈ C, update wait i (wait i ++ [x]) j = [] := fun j m => by rw [update_of_ne (by rintro rfl; exact hi m)]; exact s.idle j m
  have waits (e : ∀ o, after [x] o = o) : ∀ j ∉ C, after (update wait i (wait i ++ [x]) j) (d.vouched j) = l.vouched j := fun j m => by
    by_cases c : j = i
    · subst c; rw [update_self, after, List.foldl_append]; exact (e _).trans (s.waits j m)
    · rw [update_of_ne c]; exact s.waits j m
  cases x with
  | take id T B =>
    simp only [lateAt, Option.elim_some, s.set, s.order, s.admitted]
    by_cases c : d.set = T ∧ d.order = B ∧ i ∈ T ∧ i ∉ l.taken
    · obtain ⟨rfl, rfl, c₁, c₂⟩ := c
      rw [if_pos ⟨rfl, rfl, c₁, c₁, c₂⟩]
      refine .of_eq ?_ rfl (.pure (μ := H.map (build d _ wait)) (.inr ⟨_, _, _, _, rfl, { s with
        set := rfl, order := rfl, admitted := rfl, taken := fun j m => (mem_insert.1 m).elim (· ▸ ⟨c₁, hi⟩) (s.taken j), sealed := fun j m => mem_insert_of_mem (s.sealed j m) },
        h.keep rfl rfl .rfl rfl fun _ => _root_.id, rfl⟩))
      refine Eq.trans ?_ ((taking s h fun a x => ((some 0 : Option (ℕ → Quartet)), (build d { l with taken := insert i l.taken } wait x).1,
        update a.2 i { a.2 i with took := some (d.order.quartets, d.share x i) })).trans ?_)
      · rw [PMF.bind_map, PMF.bind_map]
        refine congrArg _ (funext fun x => ?_)
        simp only [comp_def, leftAt, earlyAt, build, Option.elim_some, true_and, c₁, mem_union, out, c₂, or_self, not_false_eq_true, if_true, PMF.map_comp, if_false, Option.none_or]
        refine congrArg (PMF.map · _) (funext fun x' => Prod.ext rfl (Prod.ext ?_ rfl))
        simp [insert_nonempty]
      · rw [PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun x' => Prod.ext rfl (Prod.ext rfl (update_eq_iff.2 ⟨by simp [build], fun j e => by simp [build, e]⟩)))
    · rw [if_neg fun q => c ⟨q.1, q.2.1, q.2.2.1, q.2.2.2.2⟩]
      refine tied s h fun x _ => ?_
      have c' : ¬ (d.set = T ∧ d.order = B ∧ i ∈ T ∧ i ∉ d.taken ∪ l.taken) := fun q => c ⟨q.1, q.2.1, q.2.2.1, fun m => q.2.2.2 (mem_union_right _ m)⟩
      simp only [leftAt, earlyAt, build, Option.elim_some, if_neg c', pure, PMF.pure_map, Option.map_none, Option.or_none, update_eq_self]
  | «seal» id lines =>
    simp only [lateAt, Option.map_some]
    by_cases c : i ∈ l.taken
    swap
    · rw [if_neg c]; exact tied s h fun x _ => by simp [leftAt, build, c, pure]
    rw [if_pos c]
    by_cases c' : i ∈ l.sealed
    · exact tied (wait' := wait) { s with sealed := fun j m => (mem_insert.1 m).elim (· ▸ c) (s.sealed j), opened := fun j m => mem_insert_of_mem (s.opened j m) }
        (h.keep rfl rfl .rfl rfl fun _ => _root_.id) fun x _ => by simp [leftAt, build, c', pure, insert_eq_of_mem c']
    refine tied { s with
      sealed := fun j m => (mem_insert.1 m).elim (· ▸ c) (s.sealed j), opened := fun j m => mem_insert_of_mem (s.opened j m), plain := push rfl, waits := waits fun _ => rfl, idle := idle }
      (h.keep rfl rfl .rfl rfl fun _ => _root_.id) fun x _ => ?_
    simp only [leftAt, build, c, c', pure, if_true, ne_eq, reduceCtorEq, not_false_eq_true, and_self]
    exact congrArg (fun m => PMF.pure ((), _, m)) (update_eq_iff.2 ⟨by simp [c], fun j e => by simp [e]⟩)
  | «open» id secrets lam =>
    simp only [lateAt, Option.map_some]
    by_cases c : i ∈ l.sealed
    swap
    · rw [if_neg c]; exact tied s h fun x _ => by simp [leftAt, build, c, pure]
    rw [if_pos c]
    cases c' : l.opened i with
    | some o => rw [Option.some_or, ← c', update_eq_self]; exact tied s h fun x _ => by simp [leftAt, build, c', pure]
    | none =>
    have keep (j y) (e : l.opened j = some y) : update l.opened i (some (secrets, lam)) j = some y := by rw [update_of_ne (by rintro rfl; cases c'.symm.trans e), e]
    refine tied { s with
      opened := fun j m => if e : j = i then e ▸ c else s.opened j (by simpa only [update_of_ne e] using m), plain := push rfl, waits := waits fun _ => rfl, idle := idle
      vouched := fun j v e => by obtain ⟨y, hy, q⟩ := Option.map_eq_some_iff.1 (s.vouched j v e); exact Option.map_eq_some_iff.2 ⟨y, keep j y hy, q⟩ }
      (h.keep rfl rfl .rfl rfl (keep _)) fun x _ => ?_
    simp only [leftAt, build, c, c', pure, if_true, Option.map_none, and_self]
    exact congrArg (fun m => PMF.pure ((), _, m)) (update_eq_iff.2 ⟨by simp [c], fun j e => by simp [e]⟩)
  | vouch id v =>
    simp only [lateAt, Option.map_some, s.order]
    by_cases c : (l.opened i).map (·.2) = some v.lam ∧ v.links.length = d.order.quartets
    swap
    · rw [if_neg c]
      refine tied s h fun x _ => ?_
      simp only [leftAt, pure]
      rw [if_neg fun q => c ⟨q.1, by have := q.2.1; simp only [build] at this; split at this <;> simp_all⟩]
    rw [if_pos c]
    have t : i ∈ l.taken := s.sealed i (s.opened i fun z => by simp [z] at c)
    cases c' : l.vouched i with
    | some o => rw [Option.some_or, ← c', update_eq_self, ← s.order]; exact tied s h fun x _ => by simp [leftAt, build, c', pure]
    | none =>
    refine tied (wait' := update wait i (wait i ++ [.vouch id v])) { s with
      order := rfl, plain := push rfl, idle := idle
      vouched := fun j w e => if q : j = i then by subst q; simp only [update_self, Option.none_or, Option.some.injEq] at e; exact e ▸ c.1 else s.vouched j w (by simpa only [update_of_ne q] using e)
      waits := fun j m => if q : j = i then by
          subst q; simp only [update_self, after, List.foldl_append]; exact congrArg (·.or (some v)) ((s.waits j m).trans c')
        else by simp only [update_of_ne q]; exact s.waits j m }
      (h.keep rfl rfl .rfl rfl fun _ => _root_.id) fun x _ => ?_
    simp only [leftAt, build, c, c', t, pure, if_true, Option.map_some, ne_eq, not_true_eq_false, not_false_eq_true, and_self]
    exact congrArg (fun m => PMF.pure ((), _, m)) (update_eq_iff.2 ⟨by simp [c, t], fun j e => by simp [e]⟩)
  | passed id =>
    refine tied s h fun x hx => ?_
    simp only [leftAt, early_passed s h hx, lateAt, PMF.pure_map, Option.bind_some]
    refine congrArg (fun a => PMF.pure (a, _)) ?_
    cases e : l.vouched i with
    | none =>
      cases e' : d.vouched i with
      | none => rfl
      | some v => cases e.symm.trans (s.prefix hi e')
    | some v =>
    have t := s.seated e
    have no (n : ¬ Done C d) : ((d.vouched i).bind fun v => if d.Passes C v then some (d.share x i) else none) = none := by
      cases e' : d.vouched i with
      | none => rfl
      | some w => exact if_neg fun p => n ((done_iff s hi (s.taken i t).1).2 ⟨w, e', p⟩)
    obtain h | ⟨u, lam, -, -, h | ⟨x', sh, dn, -, rfl⟩⟩ := h
    · rw [no fun ⟨_, _, _, _, q, _⟩ => (by cases h.1.symm.trans q), h.2.1]; rfl
    · rw [no h.2.1, h.1]; rfl
    · cases (PMF.mem_support_pure_iff ..).1 hx
      obtain ⟨w, e', p⟩ := (done_iff s hi (s.taken i t).1).1 dn
      simp only [e', sh, build, Option.bind_some, if_pos p, if_pos t, Option.map_some]

/-- **A corrupt member.** -/
theorem bad_step (hi : i ∈ C) (x : Run Γ) {y ν} (k : Tie C (poolOf x) y ν) : Mix (Tie C (poolOf x)) (ν.bind fun a => (earlyAt C i x a.1).map fun r => (r.1, r.2, a.2))
    (.pure ((relayAt C i x y.1).1, (relayAt C i x y.1).2, y.2)) := by
  obtain ⟨rfl, rfl⟩ | ⟨d, l, wait, H, rfl, s, h, rfl⟩ := k
  · cases x <;> refine empty ?_ <;> simp [earlyAt, relayAt, pure, PMF.pure_map, Run.refuse]
  have out : i ∉ l.taken := fun m => (s.taken i m).2 hi
  have ne : i ≠ d.last := fun e => s.good (e ▸ hi)
  have share (x) : d.share x i = (d.named · i) := funext fun g => if_neg ne
  cases x with
  | take id T B =>
    simp only [relayAt, Option.elim_some]
    by_cases c : d.set = T ∧ d.order = B ∧ i ∈ T ∧ i ∉ d.taken
    · rw [if_pos c]
      refine .of_eq ?_ rfl (.pure (μ := H.map (build _ l wait)) (.inr ⟨_, _, _, _, rfl, { s with took := fun j m => (mem_insert.1 m).elim (· ▸ hi) (s.took j) },
        h.keep rfl rfl .rfl rfl fun _ => _root_.id, rfl⟩))
      refine Eq.trans ?_ ((taking s h fun a x => (some (d.named · i), (build { d with taken := insert i d.taken } l wait x).1, a.2)).trans (PMF.map_comp ..).symm)
      rw [PMF.bind_map, PMF.bind_map]
      refine congrArg _ (funext fun x => ?_)
      obtain ⟨rfl, rfl, c₁, c₂⟩ := c
      simp only [comp_def, earlyAt, build, Option.elim_some, c₁, c₂, true_and, mem_union, out, or_self, not_false_eq_true, if_true, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun x' => Prod.ext (congrArg some (share x')) (Prod.ext ?_ rfl))
      simp [insert_nonempty]
    · rw [if_neg c]
      refine tied s h fun x _ => ?_
      have c' : ¬ (d.set = T ∧ d.order = B ∧ i ∈ T ∧ i ∉ d.taken ∪ l.taken) := fun q => c ⟨q.1, q.2.1, q.2.2.1, fun m => q.2.2.2 (mem_union_left _ m)⟩
      simp only [earlyAt, build, Option.elim_some, if_neg c', pure, PMF.pure_map]
  | «seal» => exact tied s h fun x _ => by simp only [earlyAt, pure, PMF.pure_map]
  | «open» => exact tied s h fun x _ => by simp only [earlyAt, pure, PMF.pure_map]
  | vouch id v =>
    have same (j) (m : j ∉ C) : update d.vouched i ((d.vouched i).or (some v)) j = d.vouched j := update_of_ne (by rintro rfl; exact m hi) ..
    refine tied { s with waits := fun j m => by simp only [same j m]; exact s.waits j m, linked := by simp only [same _ s.good]; exact s.linked }
      (h.keep rfl rfl ?_ rfl fun _ => _root_.id) fun x _ => by simp only [earlyAt, pure, PMF.pure_map]; rfl
    simp only [Done, Drawn.Passes, same _ s.good]
    exact exists_congr fun w => and_congr_right' (and_congr_left' (forall₃_congr fun j _ m => by rw [same j m]))
  | passed id =>
    refine tied s h fun x hx => ?_
    simp only [early_passed s h hx, relayAt, PMF.pure_map, Option.bind_some, bind, share]

end Glaze.Game.Joined.Delay
