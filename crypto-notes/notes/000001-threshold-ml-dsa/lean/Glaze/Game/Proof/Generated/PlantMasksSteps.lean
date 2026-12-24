import Glaze.Game.Proof.Generated.PlantMasksQuiet
import Glaze.Game.Proof.Generated.PlantMasksEarly
/-! # One call at the last two levels

A state of level 4 is a state of level 5 with other masks for honest pairs and other contributions. On a view with a number, these come from one table
of masks until the first opening, and from the drawn openings after it. -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {α β : Type}

/-- Masks of honest pairs, and the contribution of each run. -/
abbrev Extra (Γ : Setting) := (Cell Γ → Option Part) × (Party Γ.ρ × ℕ → Part)
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (X : Fin R → Full Γ)
def patch (δ : Extra Γ) : Tweak Γ := ⟨fun T c => if c.2.1 ∉ C ∧ c.2.2 ∉ C then δ.1 c else T c, fun _ _ => none, fun p _ => δ.2 p⟩
/-- What holds at level 5 while no call came out of order. -/
structure Inv (m : Mach Γ R) : Prop where
  full : ∀ c : Cell Γ, m.number c.1 ≠ none → ∃ x, m.board.masks c = some x
  planted : ∀ v r, m.number v = some r → (∃ s, m.table (.salt v (m.coins v)) = some (s, (X r).1.1.1)) ∧
    m.table (.matrix (X r).1.1.1) = some (X r).1.1.2
  below : ∀ v r, m.number v = some r → r.1 < m.count
  once : ∀ v v' r, m.number v = some r → m.number v' = some r → v = v'
  sent : ∀ v i run, m.owner (v, i) = some run → m.sent (i, run) ≠ none
  alone : ∀ v v' i run, m.owner (v, i) = some run → m.owner (v', i) = some run → v = v'
  shown : ∀ v, m.parts v ≠ none → ∀ l ∉ C, m.made (v, l) ≠ none
/-- The mask that `i` shares with `l`. -/
def shared (w : Pads Γ) (T : Cell Γ → Option Part) (v : Entries Γ.ρ) (i l : Party Γ.ρ) : Part :=
  if l ∈ C then (T (v, min i l, max i l)).getD 0 else w (min i l, max i l)
def target (x : Full Γ) (w : Pads Γ) (T : Cell Γ → Option Part) (v : Entries Γ.ρ) (i : Party Γ.ρ) : Part :=
  trim Γ.ρ (bare x i x.1.1.2 + signed univ i (shared C w T v i))
structure Fit (W : Fin R → Pads Γ) (δ : Extra Γ) (m : Mach Γ R) : Prop where
  masks : ∀ c : Cell Γ, c.2.1 ∉ C → c.2.2 ∉ C → m.parts c.1 = none → δ.1 c = (m.number c.1).map fun r => W r c.2
  part : ∀ v, ∀ i ∉ C, m.made (v, i) ≠ none → ∃ run r, m.owner (v, i) = some run ∧ m.number v = some r ∧
    δ.2 (i, run) = (m.parts v).elim (target C (X r) (W r) m.board.masks v i) (· i)
def Good (W : Fin R → Pads Γ) (δ : Extra Γ) (m : Mach Γ R) : Prop := m.stop ∨ Inv C X m ∧ Fit C X W δ m
/-- Both levels answer `y` alike, and the relation holds after the call. -/
def Steps (W : Fin R → Pads Γ) (δ : Extra Γ) (y : Inner Γ) (m : Mach Γ R) : Prop := ∃ δ',
  answer test C 4 X y ((patch C δ).on m) = (patch C δ').lift <$> answer test C 5 X y m ∧
  Leaves (fun r => Good C X W δ' (r.2.after y r.1)) (answer test C 5 X y m)
variable {C X} {W : Fin R → Pads Γ} {δ : Extra Γ} {m m' : Mach Γ R}

theorem Inv.quiet (h : Inv C X m) (q : Quiet m m') : Inv C X m' where
  full c e := (h.full c (q.number ▸ e)).imp fun x => q.masks c x
  planted v r e := by
    obtain ⟨⟨s, a⟩, b⟩ := h.planted v r (q.number ▸ e)
    exact ⟨⟨s, q.coins ▸ q.table (.salt v (m.coins v)) trivial _ a⟩, q.table (.matrix _) trivial _ b⟩
  below := q.number ▸ q.count ▸ h.below
  once := q.number ▸ h.once
  sent := q.owner ▸ q.sent ▸ h.sent
  alone := q.owner ▸ h.alone
  shown := q.parts ▸ q.made ▸ h.shown
theorem target_congr {T T' : Cell Γ → Option Part} {v} (h : ∀ c, T' (v, c) = T (v, c)) (x w i) : target C x w T' v i = target C x w T v i := by
  unfold target shared; simp only [h]
theorem Fit.quiet (f : Fit C X W δ m) (h : Inv C X m) (q : Quiet m m') : Fit C X W δ m' where
  masks := q.number ▸ q.parts ▸ f.masks
  part v i hi e := by
    obtain ⟨run, r, a, b, c⟩ := f.part v i hi (q.made ▸ e)
    refine ⟨run, r, q.owner ▸ a, q.number ▸ b, ?_⟩
    rw [c, q.parts, target_congr fun d => ?_]
    obtain ⟨x, hx⟩ := h.full (v, d) (by simp [b])
    rw [hx, q.masks _ _ hx]
variable {test} (h : Inv C X m) (f : Fit C X W δ m)
include h f
theorem steps_quiet {y} (e : answer test C 4 X y ((patch C δ).on m) = (patch C δ).lift <$> answer test C 5 X y m)
    (q : Leaves (fun r => Quiet m (r.2.after y r.1)) (answer test C 5 X y m)) : Steps test C X W δ y m :=
  ⟨δ, e, q.mono fun _ q => .inr ⟨h.quiet q, f.quiet h q⟩⟩
theorem steps_ask (c x) (hc : ∀ i ∈ c, i ∈ C) : Steps test C X W δ (.ask c x) m := by
  refine steps_quiet h f (ask_on C _ m c x ?_) (quiet_ask C m c x)
  cases x with
  | mask v l =>
    intro i hi T
    have : ¬ (min i l ∉ C ∧ max i l ∉ C) := by
      have := hc i hi
      rcases le_total i l with a | a <;> simp [a, this]
    refine ⟨if_neg this, fun x => funext fun d => ?_⟩
    by_cases b : d = (v, min i l, max i l)
    · subst b; simp only [patch, upd_self, if_neg this]
    · simp only [patch, upd_ne b]
  | _ => trivial
omit h f in
theorem byCode_patch (i run v) {x} (g : Part → Part) (hx : ∀ t salt A, x ≠ .commit t salt A)
    (e : ∀ (s : Secrets Γ.ρ) π K, operate₅ test i run x ({ s with part := π }, K) =
      (fun r => (r.1, { r.2.1 with part := g π }, r.2.2)) <$> operate₅ test i run x (s, K)) :
    byCode test C 4 i run v x ((patch C δ).on m) =
      (patch C (δ.1, update δ.2 (i, run) (g (δ.2 (i, run))))).lift <$> byCode test C 5 i run v x m := by
  unfold byCode
  rw [show ((patch C δ).on m).secrets (i, run) = { m.secrets (i, run) with part := δ.2 (i, run) } from rfl,
    show ((patch C δ).on m).keys = m.keys from rfl, e, serve_map, low_four,
    Free.serve (patch C δ).on (fun y s hy => low_on C _ s 5 i v y hy) (free_operate test i run x hx _)]
  simp only [Functor.map_map]
  refine congrArg (· <$> _) (funext fun r => Prod.ext rfl ?_)
  refine congrArg (fun s => { (patch C δ).on r.2 with secrets := s, keys := update r.2.keys i r.1.2.2 }) (funext fun p => ?_)
  by_cases b : p = (i, run)
  · subst b; simp only [update_self, patch]
  · simp only [update_of_ne b, patch]; rfl
omit h f in
theorem byCode_aside (i run v) {x} (hx : Aside x) : byCode test C 4 i run v x ((patch C δ).on m) =
    (patch C δ).lift <$> byCode test C 5 i run v x m := by
  rw [byCode_patch i run v id (by rintro _ _ _ rfl; exact hx) (operate_part test i run x hx), id, update_eq_self]
theorem steps_toss (i run) (e : m.sent (i, run) = none) : Steps test C X W δ (.act i run .toss) m := by
  refine ⟨_, byCode_patch i run _ (fun _ => 0) (fun _ _ _ => nofun) fun s π K => by simp only [operate₅, map_bind, Functor.map_map],
    (quiet_byCode test C m 5 i run _ .toss).mono fun r q => .inr ?_⟩
  have h' := h.quiet q; have f' := f.quiet h q
  refine ⟨{ h' with sent := fun v l k a => ?_ }, { f' with part := fun v l hl a => ?_ }⟩
  · show update r.2.sent (i, run) (some r.1) (l, k) ≠ none
    by_cases b : (l, k) = (i, run)
    · simp [b]
    · rw [update_of_ne b]; exact h'.sent v l k a
  · obtain ⟨k, s, a, b, c⟩ := f'.part v l hl a
    refine ⟨k, s, a, b, (update_of_ne (fun z => h'.sent v l k a ?_) ..).trans c⟩
    rw [z, q.sent, e]
theorem steps_deal (i run v) (e : m.sent (i, run) ≠ none) (e₁ : ∀ v', m.owner (v', i) ≠ some run) (e₂ : m.owner (v, i) = none) :
    Steps test C X W δ (.act i run (.deal v)) m := by
  refine ⟨δ, byCode_aside i run _ trivial, (quiet_byCode test C m 5 i run _ (.deal v)).mono fun r q => .inr ?_⟩
  have h' := h.quiet q; have f' := f.quiet h q
  rw [← q.sent] at e; rw [← q.owner] at e₁ e₂
  have own {u l k} (a : update r.2.owner (v, i) (some run) (u, l) = some k) : (u, l, k) = (v, i, run) ∨ r.2.owner (u, l) = some k := by
    by_cases b : (u, l) = (v, i)
    · cases b; rw [upd_self] at a; cases a; exact .inl rfl
    · exact .inr ((upd_ne b ..).symm.trans a)
  refine ⟨{ h' with sent := fun u l k a => ?_, alone := fun u u' l k a a' => ?_ }, { f' with part := fun u l hl a => ?_ }⟩
  · rcases own a with b | b
    · cases b; exact e
    · exact h'.sent u l k b
  · rcases own a with b | b <;> rcases own a' with b' | b'
    · cases b; cases b'; rfl
    · cases b; exact (e₁ _ b').elim
    · cases b'; exact (e₁ _ b).elim
    · exact h'.alone u u' l k b b'
  · obtain ⟨k, s, a, b⟩ := f'.part u l hl a
    exact ⟨k, s, (upd_ne (fun z => by rw [z, e₂] at a; cases a) ..).trans a, b⟩
omit h f in
theorem coin_patch (i run v) : answer test C 4 X (.act i run (.coin v)) ((patch C δ).on m) =
    (patch C δ).lift <$> answer test C 5 X (.act i run (.coin v)) m := by
  simp only [answer_coin test C X _ (show 2 ≤ 4 by omega), answer_coin test C X _ (show 2 ≤ 5 by omega), map_bind, Functor.map_map]
  refine bind_congr fun c => ?_
  rw [coined_on, numbering_on, Functor.map_map]; rfl
/-- The coin of `i` is the last honest one on a view with no number. -/
def Last (C : Finset (Party Γ.ρ)) (m : Mach Γ R) (i : Party Γ.ρ) (v : Entries Γ.ρ) : Prop :=
  (∀ l ∉ C, l ≠ i → m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R
omit h f in
theorem last_iff (i run v c) : ((∀ l ∉ C, (coined m i run v c).opened v l ≠ none) ∧ (coined m i run v c).number v = none ∧
    (coined m i run v c).count < R) ↔ Last C m i v := by
  refine and_congr_left' (forall₂_congr fun l _ => ?_)
  show update m.opened v _ v l ≠ none ↔ _
  rw [upd_self]
  by_cases b : l = i
  · subst b; simp
  · simp [b]
theorem steps_coin (i run v) (e : ¬ Last C m i v) : Steps test C X W δ (.act i run (.coin v)) m := by
  refine steps_quiet h f (coin_patch i run v) ?_
  rw [answer_coin test C X _ (by omega)]
  refine fun c => Leaves.map _ ?_
  rw [numbering, dif_neg (mt (last_iff i run v c).1 e)]
  exact quiet_coined m i run v c
/-- The view `v` got the number `r`. -/
structure Numbered (X : Fin R → Full Γ) (m m' : Mach Γ R) (v : Entries Γ.ρ) (r : Fin R) : Prop where
  (board : m'.board = m.board) (count : m'.count = m.count + 1) (number : m'.number = update m.number v (some r))
  (owner : m'.owner = m.owner) (sent : m'.sent = m.sent) (made : m'.made = m.made) (parts : m'.parts = m.parts)
  coins : ∀ u ≠ v, m'.coins u = m.coins u
  salt : ∃ s, m'.table (.salt v (m'.coins v)) = some (s, (X r).1.1.1)
  matrix : m'.table (.matrix (X r).1.1.1) = some (X r).1.1.2
  salts : ∀ u ≠ v, ∀ c, m'.table (.salt u c) = m.table (.salt u c)
  matrices : ∀ rho a, m.table (.matrix rho) = some a → m'.table (.matrix rho) = some a
omit h f in
theorem numbering_leaves {v} (e : (∀ l ∉ C, m.opened v l ≠ none) ∧ m.number v = none ∧ m.count < R) :
    Leaves (fun m' => m'.stop ∨ Numbered X m m' v ⟨m.count, e.2.2⟩) (numbering C 5 X v m) := by
  rw [numbering, dif_pos e]
  refine fun salt κ => (Classical.em _).symm.imp Or.inr fun clean => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun u b => upd_ne b .., ⟨salt, ?_⟩, ?_,
    fun u b c => ?_, fun rho a b => ?_⟩
  · show plant C m.toLab v _ salt κ (.salt v (update m.coins v _ v)) = _
    rw [upd_self]; simp only [plant, and_self, if_true]; rfl
  · show plant C m.toLab v _ salt κ _ = _
    simp only [plant, early, if_true]; rfl
  · show plant C m.toLab v _ salt κ _ = _
    simp only [plant, b, false_and, if_false]; rfl
  · show plant C m.toLab v _ salt κ _ = _
    have : rho ≠ (X ⟨m.count, e.2.2⟩).1.1.1 := by rintro rfl; cases clean.2.1.symm.trans b
    simp only [plant, early, this, if_false]; exact b
theorem good_numbered {v r} (e : m.number v = none) (hr : r.1 = m.count) (g : Numbered X m m' v r) (w : Pads Γ) :
    Inv C X ((fill v w).on m') ∧ Fit C X W (filled v (W r) δ.1, δ.2) ((fill v w).on m') := by
  have num {u s} (a : m'.number u = some s) : (u, s) = (v, r) ∨ u ≠ v ∧ m.number u = some s := by
    rw [g.number] at a
    by_cases b : u = v
    · subst b; rw [upd_self] at a; cases a; exact .inl rfl
    · exact .inr ⟨b, (upd_ne b ..).symm.trans a⟩
  refine ⟨⟨fun c a => ?_, fun u s a => ?_, fun u s a => ?_, fun u u' s a a' => ?_, ?_, ?_, ?_⟩, fun c a b p => ?_, fun u i hi a => ?_⟩
  · show ∃ x, filled v w m'.board.masks c = some x
    unfold filled
    split_ifs with b
    · exact ⟨_, rfl⟩
    · obtain ⟨s, a⟩ := Option.ne_none_iff_exists'.1 a
      rcases num a with z | z
      · exact (b (congrArg Prod.fst z)).elim
      · exact g.board ▸ h.full c (by simp [z.2])
  · rcases num a with z | z
    · cases z; exact ⟨g.salt, g.matrix⟩
    · obtain ⟨⟨x, p⟩, p'⟩ := h.planted u s z.2
      exact ⟨⟨x, (g.salts u z.1 _).trans (g.coins u z.1 ▸ p)⟩, g.matrices _ _ p'⟩
  · show s.1 < m'.count
    rcases num a with z | z
    · cases z; rw [g.count, hr]; omega
    · have := h.below u s z.2; rw [g.count]; omega
  · rcases num a with z | z <;> rcases num a' with z' | z'
    · cases z; cases z'; rfl
    · cases z; exact ((h.below _ _ z'.2).ne hr).elim
    · cases z'; exact ((h.below _ _ z.2).ne hr).elim
    · exact h.once u u' s z.2 z'.2
  · exact fun u i k a => g.sent ▸ h.sent u i k (g.owner ▸ a)
  · exact fun u u' i k a a' => h.alone u u' i k (g.owner ▸ a) (g.owner ▸ a')
  · exact fun u a l hl => g.made ▸ h.shown u (g.parts ▸ a) l hl
  · show filled v (W r) δ.1 c = (m'.number c.1).map _
    have := f.masks c a b (g.parts ▸ p)
    rw [g.number, filled]
    split_ifs with z
    · rw [this, z, e, upd_self]; rfl
    · rw [upd_ne z, this]
  · obtain ⟨k, s, a, b, c⟩ := f.part u i hi (g.made ▸ a)
    have z : u ≠ v := by rintro rfl; cases e.symm.trans b
    refine ⟨k, s, g.owner ▸ a, ?_, c.trans ?_⟩
    · show m'.number u = _
      rw [g.number, upd_ne z, b]
    · show _ = (m'.parts u).elim (target C _ _ (filled v w m'.board.masks) u i) _
      rw [g.parts, g.board, target_congr (T := m.board.masks) (T' := filled v w m.board.masks) fun d => if_neg z]
theorem steps_last (i run v) (e : Last C m i v) (w : Pads Γ) :
    Steps test C X W (filled v (W ⟨m.count, And.right (And.right e)⟩) δ.1, δ.2) (.act i run (.coin v)) ((fill v w).on m) := by
  refine ⟨_, coin_patch i run v, ?_⟩
  rw [answer_coin test C X _ (by omega)]
  refine fun c => Leaves.map _ ?_
  rw [coined_on, numbering_on]
  have q := quiet_coined m i run v c
  exact Leaves.map _ ((numbering_leaves ((last_iff i run v c).2 e)).mono fun m' g => g.imp_right fun g =>
    good_numbered (h.quiet q) (f.quiet h q) e.2.1 rfl g w)
theorem masking_patch {i v r} (hi : i ∉ C) (e : m.number v = some r) (p : m.parts v = none) :
    masking C ((patch C δ).on m) 4 i v = pure (fun l => if l ∈ univ.erase i then shared C (W r) m.board.masks v i l else 0, (patch C δ).on m) := by
  refine serve_each_fixed _ fun l => ?_
  split_ifs with a
  · have : ((patch C δ).on m).board.masks (v, min i l, max i l) = some (shared C (W r) m.board.masks v i l) := by
      show (if min i l ∉ C ∧ max i l ∉ C then _ else _) = _
      have z : (min i l ∉ C ∧ max i l ∉ C) ↔ l ∉ C := by rcases le_total i l with a | a <;> simp [a, hi]
      unfold shared
      by_cases b : l ∈ C
      · obtain ⟨x, hx⟩ := h.full (v, min i l, max i l) (by simp [e])
        rw [if_neg (z.not.2 (not_not.2 b)), if_pos b, hx]; rfl
      · rw [if_pos (z.2 b), if_neg b, f.masks _ (z.2 b).1 (z.2 b).2 p, e]; rfl
    unfold ask₅
    rw [serve_call]
    simp only [low, Mach.ask, board, Option.elim, cell_some this]; rfl
  · rfl
theorem steps_commit (i run t salt A) (hi : i ∉ C) (e₁ : m.owner (t.step 1, i) = some run) (e₂ : m.number (t.step 1) ≠ none)
    (e₃ : m.made (t.step 1, i) = none) : Steps test C X W δ (.act i run (.commit t salt A)) m := by
  obtain ⟨r, e₂⟩ := Option.ne_none_iff_exists'.1 e₂
  obtain ⟨⟨s, a⟩, b⟩ := h.planted _ r e₂
  have p : m.parts (t.step 1) = none := by_contra fun c => h.shown _ c i hi e₃
  set m' := seeded m (t.step 1) salt A (s, (X r).1.1.1) (X r).1.1.2 with hm
  have q : Quiet m m' := { Quiet.refl m with stop := .inl }
  have five : answer test C 5 X (.act i run (.commit t salt A)) m =
      (·, bound m' (X r) i run (trim Γ.ρ (bare (X r) i A + signed univ i 0))) <$> sample (Common.unif Dig) := by
    rw [answer_commit test C X m (by omega), read_some m a, pure_bind, read_some m b, pure_bind, committing]
    show (m.number _).elim _ _ = _
    rw [e₂]; rfl
  let part := trim Γ.ρ (bare (X r) i A + signed univ i (shared C (W r) m.board.masks (t.step 1) i))
  refine ⟨(δ.1, update δ.2 (i, run) part), ?_, ?_⟩
  · rw [five, answer_commit test C X _ le_rfl, show ((patch C δ).on m).coins = m.coins from rfl, read_some ((patch C δ).on m) a, pure_bind,
      read_some ((patch C δ).on m) b, pure_bind, seeded_on, committing]
    show (m.number _).elim _ _ = _
    rw [e₂, Option.elim, masking_patch (h.quiet q) (f.quiet h q) hi e₂ p, pure_bind, Functor.map_map]
    dsimp only
    rw [signed_congr (r := fun l => if l ∈ univ.erase i then shared C (W r) m'.board.masks (t.step 1) i l else 0)
      (r' := shared C (W r) m.board.masks (t.step 1) i) univ i fun l _ c => if_pos (by simp [c])]
    refine congrArg (· <$> _) (funext fun d => Prod.ext rfl ?_)
    refine congrArg (fun s => { (patch C δ).on m' with secrets := s }) (funext fun z => ?_)
    by_cases c : z = (i, run)
    · subst c; simp only [bound, update_self, patch]; rfl
    · simp only [bound, update_of_ne c, patch]; rfl
  · rw [five]
    refine fun d => (Classical.em (salt ≠ s ∨ A ≠ (X r).1.1.2)).imp Or.inr fun c => ?_
    obtain rfl : A = (X r).1.1.2 := not_not.1 (not_or.1 c).2
    have made {u l} (z : (u, l) ≠ (t.step 1, i)) : update m.made (t.step 1, i) (some (t, d)) (u, l) = m.made (u, l) := upd_ne z ..
    refine ⟨{ h with shown := fun u a l hl => ?_ }, { f with part := fun u l hl a => ?_ }⟩
    · have z : (u, l) ≠ (t.step 1, i) := fun z => by cases z; exact a p
      exact (made z).trans_ne (h.shown u a l hl)
    · by_cases z : (u, l) = (t.step 1, i)
      · cases z
        refine ⟨run, r, e₁, e₂, (update_self ..).trans ?_⟩
        show _ = (m.parts _).elim _ _
        rw [p]; rfl
      · obtain ⟨k, s, a, b, c⟩ := f.part u l hl ((made z).symm.trans_ne a)
        refine ⟨k, s, a, b, (update_of_ne (fun y => z ?_) ..).trans c⟩
        cases y; rw [h.alone _ _ _ _ a e₁]
theorem steps_open (i run t p) (hi : i ∉ C) (e₁ : m.owner (t.step 1, i) = some run) (e₂ : m.parts (t.step 1) = some p) :
    Steps test C X W δ (.act i run (.open t)) m := by
  obtain ⟨k, r, a, b, c⟩ := f.part _ i hi (h.shown (t.step 1) (by simp [e₂]) i hi)
  obtain rfl : k = run := Option.some.inj (a.symm.trans e₁)
  have five : answer test C 5 X (.act i k (.open t)) m = unsealing m i t (p i) := by rw [answer_open_five, b, e₂]; rfl
  refine steps_quiet h f ?_ ?_
  · rw [five, answer_open_four, unsealing_on, show (((patch C δ).on m).secrets (i, k)).part = δ.2 (i, k) from rfl, c, e₂]; rfl
  · rw [five]; exact (quiet_unsealing m i t _).mono fun _ q => { q with }

end Glaze.Game.Generated.Plant.Masking
