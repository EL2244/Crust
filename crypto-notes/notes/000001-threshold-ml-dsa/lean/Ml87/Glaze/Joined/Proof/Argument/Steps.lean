import Ml87.Glaze.Joined.Proof.Argument.StepsStay
import Ml87.Glaze.Joined.Proof.Argument.Points
-- A copy of `Glaze.Joined.Proof.Argument.Steps` at the constants of ML-DSA-87.
/-! # Each call keeps the shape of the tables -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {κ : Kind} {C : Finset (Party Γ.ρ)} {s s₁ s' : Lab Γ}

theorem update_cases {T : Table₃ Γ} {z y : Ora₃ Γ} {v w} (e : update T z (some v) y = some w) : T y = some w ∨ (⟨y, w⟩ : Σ z : Ora₃ Γ, z.Ans) = ⟨z, v⟩ := by
  by_cases c : y = z
  · subst c; rw [update_self] at e; cases e; exact .inr rfl
  · exact .inl (update_of_ne c (some v) T ▸ e)
theorem update_keeps {T : Table₃ Γ} {z y : Ora₃ Γ} {w} (n : T z = none) (v) (e : T y = some w) : update T z v y = some w := by
  rwa [update_of_ne]; rintro rfl; simp [n] at e

/-! ## The two kinds of change -/
/-- A value enters the table: the simulator writes it, it is a new string at a new point, or it is a lucky matrix. -/
theorem Tidy.enter (t : Tidy C s) {z : Ora₃ Γ} {v : z.Ans} (nc : ¬ IsChallenge z) (tb : s'.table = update s.table z (some v))
    (ch : s'.chal = s.chal) (dn : s'.done = s.done) (kn : s.known ⊆ s'.known) (kz : IsDigest z → key z v ∈ s'.known ∧ holds z ⊆ s'.known)
    (ok : Written C s z ∨ s.table z = none ∧ (IsDigest z → key z v ∉ s.known) ∧ (Foul C z → ¬ s.Unlucky z v)) (rd : Ready s z ∨ Written C s z) :
    Tidy C s' ∧ Extends C s s' := by
  have h : Extends C s s' := by
    refine ⟨kn, ch ▸ fun _ _ => id, dn ▸ fun _ _ => id, fun y w d e => ?_, fun y w d e => ?_⟩
    · rw [tb]; rcases ok with ok | ok
      · rwa [update_of_ne]; rintro rfl; exact ok.not_drawn d
      · exact update_keeps ok.1 _ e
    · rcases update_cases (tb ▸ e) with e | e
      · exact .inl e
      · cases e; exact .inr (ok.symm.imp (·.2.1 d) (Written.mono (dn ▸ fun _ _ => id)))
  have apart {y w} (d : Drawn C z) (d' : Drawn C y) (e : s.table y = some w) : key z v ≠ key y w := fun k =>
    ok.elim (·.not_drawn d) fun o => o.2.1 d.digest (k ▸ (t.closed y w d'.digest e).1)
  refine ⟨⟨fun y w d e => ?_, fun y w y' w' d d' e e' k => ?_, fun κ b root o => h.known (t.roots κ b root (ch ▸ o)),
    fun κ b root u o => h.chal_ne ?_, ch ▸ t.law, fun y w o c => ?_, dn ▸ ch ▸ t.own⟩, h⟩
  · rcases update_cases (tb ▸ e) with e | e
    · exact ⟨h.known (t.closed y w d e).1, (t.closed y w d e).2.trans h.known⟩
    · cases e; exact kz d
  · rcases update_cases (tb ▸ e) with e | e <;> rcases update_cases (tb ▸ e') with e' | e'
    · exact t.once y w y' w' d d' e e' k
    · cases e'; exact absurd k.symm (apart d' d e)
    · cases e; exact absurd k (apart d d' e')
    · cases e; cases e'; rfl
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 o
    rcases update_cases (tb ▸ e) with e | e
    · exact t.tested κ b root u (by simp [e])
    · cases e; exact rd.elim id False.elim
  · by_cases cy : IsChallenge y
    · exact h.lucky t y w (by rwa [Lab.full_challenge _ cy, ch, ← Lab.full_challenge _ cy] at o) c
    rw [Lab.full_table _ cy, tb] at o
    rcases update_cases o with o | o
    · exact h.lucky t y w (by rwa [Lab.full_table _ cy]) c
    · cases o
      have r := rd.resolve_right fun w => w.not_foul c
      refine ⟨h.ready r, fun u => (ok.resolve_left fun w => w.not_foul c).2.2 c ((h.unlucky t c r (.inl ?_) _).1 u)⟩
      cases z <;> first | exact empty_subset _ | exact c.elim | exact absurd trivial nc
/-- The table stays, and each new challenge follows its distribution and is lucky. -/
theorem Tidy.draws (t : Tidy C s) (bk : s'.table = s.table) (kn : s.known ⊆ s'.known) (ch : ∀ z w, s.chal z = some w → s'.chal z = some w)
    (dn : ∀ b x, s.done b = some x → s'.done b = some x) (new : ∀ z w, s'.chal z = some w → s.chal z = some w ∨
      holds z ⊆ s'.known ∧ w ∈ z.law.support ∧ (Foul C z → Ready s z ∧ ¬ s.Unlucky z w))
    (own : ∀ κ b, ∀ x ∈ s'.done (κ, b), #x.2 ≤ 21 ∧ ∀ u q n v n', ∀ w ∈ s'.chal (.finish κ u q n v n'), u.name = b → w.2 = x.2 → label u.said = x.1) :
    Tidy C s' ∧ Extends C s s' := by
  have h : Extends C s s' := ⟨kn, ch, dn, bk ▸ fun _ _ _ => id, bk ▸ fun _ _ _ => .inl⟩
  refine ⟨⟨bk ▸ fun y w d e => ⟨kn (t.closed y w d e).1, (t.closed y w d e).2.trans kn⟩, bk ▸ t.once, fun κ b root o => ?_,
    fun κ b root u o => h.chal_ne (t.tested κ b root u (bk ▸ o)), fun z w e => (new z w e).elim (t.law z w) (·.2.1), fun z w e c => ?_, own⟩, h⟩
  · obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 o
    exact (new _ w e).elim (fun e => kn (t.roots κ b root (by simp [e]))) fun n => n.1 (mem_singleton_self _)
  · by_cases cz : IsChallenge z
    · rw [Lab.full_challenge _ cz] at e
      exact (new z w e).elim (fun o => h.lucky t z w (by rwa [Lab.full_challenge _ cz]) c) fun n =>
        ⟨h.ready (n.2.2 c).1, fun u => (n.2.2 c).2 ((h.unlucky t c (n.2.2 c).1 (.inr bk) w).1 u)⟩
    · exact h.lucky t z w (by rwa [Lab.full_table _ cz, bk, ← Lab.full_table _ cz] at e) c
theorem Tidy.shows (t : Tidy C s) (bk : s'.table = s.table) (kn : s.known ⊆ s'.known) (ch : s'.chal = s.chal) (dn : s'.done = s.done) : Tidy C s' ∧ Extends C s s' :=
  t.draws bk kn (ch ▸ fun _ _ => id) (dn ▸ fun _ _ => id) (ch ▸ fun _ _ => .inl) (dn ▸ ch ▸ t.own)

/-! ## Reads -/
variable (C) in
/-- What a read of `z` does to the state. -/
structure Adds (s s' : Lab Γ) (z : Ora₃ Γ) : Prop where
  tidy : Tidy C s'
  grows : Extends C s s'
  done : s'.done = s.done
  kept : ∀ y v, s.table y = some v → s'.table y = some v
  off : ∀ y, (IsChallenge z ∨ z ≠ y) → s'.table y = s.table y
theorem Adds.after {y z : Ora₃ Γ} (h : Adds C s s₁ y) (c : IsChallenge y) (h' : Adds C s₁ s' z) : Adds C s s' z :=
  ⟨h'.tidy, h.grows.trans h'.grows, h'.done.trans h.done, fun x v e => h'.kept x v (h.kept x v e), fun x e => (h'.off x e).trans (h.off x (.inl c))⟩
theorem prim_adds (t : Tidy C s) {z : Ora₃ Γ} (rd : Ready s z) {a} (m : (a, s') ∈ (prim z s).support) (g : ¬ s'.bad) : Adds C s s' z ∧ s'.full z = some a := by
  have m := mem_prim.1 m
  dsimp only at m
  rcases m with ⟨e, rfl⟩ | ⟨e, l, rfl⟩
  · exact ⟨⟨t, .refl _, rfl, fun _ _ => id, fun _ _ => rfl⟩, e⟩
  by_cases c : IsChallenge z
  · rw [Lab.full_challenge _ c] at e ⊢
    simp only [Lab.put, if_pos c, not_or] at g ⊢
    refine ⟨?_, update_self ..⟩
    suffices h : _ ∧ _ from ⟨h.1, h.2, rfl, fun _ _ => id, fun _ _ => rfl⟩
    refine t.draws rfl subset_union_left (fun y w => update_keeps e _) (fun _ _ => id) (fun y w o => ?_) fun κ b x d => ⟨(t.own κ b x d).1, ?_⟩
    · refine (update_cases o).imp_right fun o => ?_
      cases o; exact ⟨subset_union_right, l, fun _ => ⟨rd, g.2.1⟩⟩
    · intro u q n v n' w o hb hx
      rcases update_cases o with o | o
      · exact (t.own κ b x d).2 u q n v n' w o hb hx
      · cases o; exact absurd ⟨x, hb ▸ d, hx⟩ g.2.2
  · rw [Lab.full_table _ c] at e ⊢
    have fin {u : Lab Γ} (tb : u.table = update s.table z (some a)) (dn : u.done = s.done) (h : Tidy C u ∧ Extends C s u) : Adds C s u z ∧ u.table z = some a :=
      ⟨⟨h.1, h.2, dn, fun y w o => tb ▸ update_keeps e _ o, fun y o => tb ▸ update_of_ne (o.resolve_left c).symm ..⟩, tb ▸ update_self ..⟩
    by_cases d : IsDigest z
    · simp only [Lab.put, if_neg c, if_pos d, not_or] at g ⊢
      exact fin rfl rfl (t.enter c rfl rfl rfl (fun x m => mem_insert_of_mem (mem_union_left _ m))
        (fun _ => ⟨mem_insert_self _ _, fun x m => mem_insert_of_mem (mem_union_right _ m)⟩)
        (.inr ⟨e, fun _ k => g.2 (mem_union_left _ k), fun f => by cases z <;> first | exact f.elim | exact d.elim⟩) (.inl rd))
    · simp only [Lab.put, if_neg c, if_neg d, not_or] at g ⊢
      exact fin rfl rfl (t.enter c rfl rfl rfl Subset.rfl (absurd · d) (.inr ⟨e, (absurd · d), fun _ => g.2⟩) (.inl rd))
theorem prim_first (t : Tidy C s) {y : Ora₃ Γ} (c : IsChallenge y) (rd : Ready s y) {p : Code₃ Γ α} {a}
    (m : (a, s') ∈ (lawWith prim (ora₃ y >>= fun _ => p) s).support) (g : ¬ s'.bad) :
    ∃ s₁, Adds C s s₁ y ∧ s₁.chal y ≠ none ∧ (a, s') ∈ (lawWith prim p s₁).support := by
  obtain ⟨x, m, m'⟩ := mem_lawWith_seq.1 m
  rw [ora₃, lawWith_call] at m
  obtain ⟨h, e⟩ := prim_adds t rd m fun b => g (lawWith_inv (Inv := Lab.bad) prim_bad p b _ m')
  exact ⟨x.2, h, by rw [← Lab.full_challenge _ c, e]; simp, m'⟩
/-- **One read.** -/
theorem Goes.read (t : Tidy C s) {z : Ora₃ Γ} {a} (h : Goes s (low (.read z)) a s') : Adds C s s' z ∧ s'.full z = some a := by
  obtain ⟨m, g⟩ := goes_read.1 h
  have last {s₁ : Lab Γ} (t : Tidy C s₁) (rd : Ready s₁ z) (m : (a, s') ∈ (lawWith prim (ora₃ z) s₁).support) :=
    prim_adds t rd (lawWith_call prim z s₁ ▸ m) g
  cases z with
  | digest κ b root u =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := .degree κ b root) trivial trivial m g
    exact (last h₁.tidy o₁ m).imp_left (h₁.after trivial)
  | matrix u =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    exact (last h₁.tidy o₁ m).imp_left (h₁.after trivial)
  | mix κ u =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    exact (last h₁.tidy o₁ m).imp_left (h₁.after trivial)
  | points κ u q n =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    obtain ⟨_, h₂, o₂, m⟩ := prim_first h₁.tidy (y := .mix κ u) trivial o₁ m g
    exact (last h₂.tidy ⟨h₂.grows.chal_ne o₁, o₂⟩ m).imp_left fun h => h₁.after trivial (h₂.after trivial h)
  | finish κ u q n v n' =>
    obtain ⟨_, h₁, o₁, m⟩ := prim_first t (y := tested u) trivial trivial m g
    obtain ⟨_, h₂, o₂, m⟩ := prim_first h₁.tidy (y := .mix κ u) trivial o₁ m g
    obtain ⟨_, h₃, o₃, m⟩ := prim_first h₂.tidy (y := .points κ u q n) trivial ⟨h₂.grows.chal_ne o₁, o₂⟩ m g
    exact (last h₃.tidy ⟨h₃.grows.chal_ne (h₂.grows.chal_ne o₁), h₃.grows.chal_ne o₂, o₃⟩ m).imp_left
      fun h => h₁.after trivial (h₂.after trivial (h₃.after trivial h))
  | _ => exact last t trivial m

/-! ## The work -/
theorem ro_step {T : Table₃ Γ} {z : Ora₃ Γ} {x} (m : x ∈ (ro Ora₃.law z T).support) : (∀ y w, T y = some w → x.2 y = some w) ∧
    (∀ y w, x.2 y = some w → T y = some w ∨ y = z ∧ w ∈ y.law.support) ∧ x.2 z = some x.1 := by
  rcases e : T z with _ | v
  · rw [ro_none _ e, PMF.mem_support_map_iff] at m
    obtain ⟨v, l, rfl⟩ := m
    exact ⟨fun y w => update_keeps e _, fun y w o => (update_cases o).imp_right fun o => by cases o; exact ⟨rfl, l⟩, update_self z _ T⟩
  · rw [ro_some _ e, PMF.mem_support_pure_iff] at m
    subst m; exact ⟨fun _ _ => id, fun _ _ => .inl, e⟩
/-- The tables grow by lawful values at points that meet `P`. -/
def Gains (P : Ora₃ Γ → Prop) (T T' : Table₃ Γ) : Prop :=
  (∀ y w, T y = some w → T' y = some w) ∧ ∀ y w, T' y = some w → T y = some w ∨ P y ∧ w ∈ y.law.support
theorem Gains.trans {P} {T T' T'' : Table₃ Γ} (a : Gains P T T') (b : Gains P T' T'') : Gains P T T'' :=
  ⟨fun y w e => b.1 y w (a.1 y w e), fun y w e => (b.2 y w e).elim (a.2 y w) .inr⟩
/-- The work adds challenges of its own transcript alone, and what holds of each of its answers holds of its result. -/
theorem grind_adds {W : ℕ} {P : Ora₃ Γ → Prop} {ask : ℕ → Code₃ Γ (Fin (W + 1) × β)} {Got : Table₃ Γ → β → Prop}
    (one : ∀ n T, ∀ x ∈ (lawWith (ro Ora₃.law) (ask n) T).support, Gains P T x.2 ∧ Got x.2 x.1.2) {tries n : ℕ} {T : Table₃ Γ} {r}
    (m : r ∈ (lawWith (ro Ora₃.law) (grind ask tries n) T).support) : Gains P T r.2 ∧ Got r.2 r.1.2 := by
  induction tries generalizing n T with
  | zero => obtain ⟨x, l, rfl⟩ := mem_lawWith_map.1 m; exact one n T x l
  | succ tries ih =>
    obtain ⟨x, l, m⟩ := mem_lawWith_seq.1 m
    split at m
    · cases mem_lawWith_pure.1 m; exact one n T x l
    · exact (ih m).imp_left (one n T x l).1.trans
/-- The challenges of the work on the transcript `u`. -/
def Own (u : Start Γ κ) (y : Ora₃ Γ) : Prop := (∃ q n, y = .points κ u q n) ∨ ∃ q n v n', y = .finish κ u q n v n'
theorem labour_adds {u : Start Γ κ} {γ} {T : Table₃ Γ} {r} (m : r ∈ (lawWith (ro Ora₃.law) (labour u γ) T).support) :
    Gains (Own u) T r.2 ∧ ∃ q n v n' w, r.2 (.finish κ u q n v n') = some w ∧ w.2 = r.1.2.2.2.2 := by
  unfold labour at m
  generalize 2 ^ 24 = tries at m
  rw [lawWith_sample_seq, PMF.mem_support_bind_iff] at m
  obtain ⟨q, -, m⟩ := m
  obtain ⟨e, l, m⟩ := mem_lawWith_seq.1 m
  rw [lawWith_sample_seq, PMF.mem_support_bind_iff] at m
  obtain ⟨v, -, m⟩ := m
  obtain ⟨x, l', rfl⟩ := mem_lawWith_map.1 m
  have a := grind_adds (P := Own u) (Got := fun _ _ => True) (fun n T x h => by
    rw [ora₃, lawWith_call] at h; exact ⟨⟨(ro_step h).1, fun y w e => ((ro_step h).2.1 y w e).imp_right (And.imp_left fun e => .inl ⟨_, _, e⟩)⟩, trivial⟩) l
  have b := grind_adds (P := Own u) (Got := fun T G => ∃ q n v n' w, T (.finish κ u q n v n') = some w ∧ w.2 = G) (fun n T x h => by
    rw [ora₃, lawWith_call] at h
    exact ⟨⟨(ro_step h).1, fun y w e => ((ro_step h).2.1 y w e).imp_right (And.imp_left fun e => .inr ⟨_, _, _, _, e⟩)⟩, _, _, _, _, _, (ro_step h).2.2, rfl⟩) l'
  exact ⟨a.1.trans b.1, b.2⟩
theorem Goes.toil (t : Tidy C s) {u : Start Γ κ} {γ a} (c : u.name.2.1 ∉ C) (d : s.done (κ, u.name) = none) (h : Goes s (low (.toil κ u γ)) a s') :
    Tidy C s' ∧ Extends C s s' := by
  obtain ⟨T, m, rfl, -, g⟩ := goes_toil.1 h
  obtain ⟨⟨keep, new⟩, q₀, n₀, v₀, n₀', w₀, own, same⟩ := labour_adds m
  have law y w (e : T y = some w) : w ∈ y.law.support := (new y w e).elim (t.law y w) (·.2)
  refine t.draws rfl Subset.rfl keep (fun b x e => ?_) (fun y w e => (new y w e).imp_right ?_) fun κ' b x e => ?_
  · show update _ _ _ _ = _
    rwa [update_of_ne]; rintro rfl; simp [d] at e
  · rintro ⟨⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩, l⟩ <;> exact ⟨empty_subset _, l, fun f => absurd f c⟩
  by_cases hb : (κ', b) = (κ, u.name)
  · cases hb
    obtain rfl : (label u.said, a.2.2.2.2) = x := Option.some.inj ((update_self (κ, u.name) _ s.done).symm.trans e)
    refine ⟨(show w₀.2 = a.2.2.2.2 from same) ▸ (finish_card (law _ w₀ own)).le, fun u' q' n v' n' w o hb hx => ?_⟩
    rcases new _ w o with o' | ⟨⟨_, _, o'⟩ | ⟨_, _, _, _, o'⟩, -⟩
    · exact absurd ⟨d, u', q', n, v', n', w, o', hb, hx⟩ g
    · cases o'
    · cases o'; rfl
  · replace e : s.done (κ', b) = some x := update_of_ne hb _ s.done ▸ e
    refine ⟨(t.own κ' b x e).1, fun u' q' n v' n' w o hb' hx => ?_⟩
    rcases new _ w o with o' | ⟨⟨_, _, o'⟩ | ⟨_, _, _, _, o'⟩, -⟩
    · exact (t.own κ' b x e).2 u' q' n v' n' w o' hb' hx
    · cases o'
    · cases o'; exact absurd (by rw [hb']) hb

/-! ## The claims -/
theorem Roof.key_value (y : Roof Γ) (x : Seed) : key y.point (y.value x) = x := by cases y <;> rfl
theorem Roof.digest (y : Roof Γ) : IsDigest y.point := by cases y <;> trivial
theorem steps : Steps := fun Γ C s s' x a t f h => by
  cases x with
  | read z => exact ⟨(h.read t).1.tidy, (h.read t).1.grows⟩
  | write z v =>
    obtain ⟨rfl, -⟩ := goes_write.1 h
    exact t.enter (Written.not_challenge f) rfl rfl rfl (fun x m => mem_insert_of_mem (mem_union_left _ m))
      (fun _ => ⟨mem_insert_self _ _, fun x m => mem_insert_of_mem (mem_union_right _ m)⟩) (.inl f) (.inr f)
  | fresh => obtain ⟨rfl, -⟩ := goes_fresh.1 h; exact t.shows rfl (subset_insert _ _) rfl rfl
  | mark u => obtain ⟨rfl, -⟩ := goes_mark.1 h; exact t.shows rfl (subset_insert _ _) rfl rfl
  | top y =>
    obtain ⟨rfl, -, k⟩ := goes_top.1 h
    exact t.enter y.digest.not_challenge rfl rfl rfl (fun x m => mem_insert_of_mem (mem_union_left _ m))
      (fun _ => ⟨(y.key_value a).symm ▸ mem_insert_self _ _, fun x m => mem_insert_of_mem (mem_union_right _ m)⟩)
      (.inr ⟨f.1, fun _ m => k (mem_union_left _ (y.key_value a ▸ m)), fun c => by cases y <;> exact c.elim⟩) (.inl f.2)
  | look id l K x => obtain ⟨rfl, -⟩ := looks Γ C s s' id l K x a t h; exact ⟨t, .refl _⟩
  | toil κ u γ => exact h.toil t f.1 f.2
theorem reads_ok : Reads := fun Γ C α p s s' a t h => by
  induction p generalizing s with
  | ret b => obtain ⟨rfl, rfl, -⟩ := goes_pure.1 h; exact ⟨t, .refl _, rfl, rfl, fun _ _ => id, fun _ _ => rfl⟩
  | draw l k ih =>
    obtain ⟨x, m, h⟩ := goes_draw.1 (show Goes s (sample l >>= fun x => reads (k x)) a s' from h)
    obtain ⟨t', g, d, r, kept, off⟩ := ih x s t h
    exact ⟨t', g, d, ⟨x, m, r⟩, kept, fun z o => off z (o x)⟩
  | ask z k ih =>
    obtain ⟨v, s₁, h₁, h⟩ := goes_bind.1 (show Goes s (low (.read z) >>= fun x => reads (k x)) a s' from h)
    obtain ⟨n, e⟩ := h₁.read t
    obtain ⟨t', g, d, r, kept, off⟩ := ih v s₁ n.tidy h
    replace e : s'.full z = some v := by
      unfold Lab.full at e ⊢; split_ifs at e ⊢
      exacts [g.chal z v e, kept z v e]
    refine ⟨t', n.grows.trans g, d.trans n.done, ⟨v, e, r⟩, fun y w o => kept y w (n.kept y w o), fun y o => ?_⟩
    have ne : z ≠ y := fun e => by have := o.1; simp [e] at this
    exact (off y (by simpa using o.2 v)).trans (n.off y (.inr ne))

end Glaze.Game.Joined.Argument
