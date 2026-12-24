import Glaze.Game.Proof.RimeKeys.HidesCore
/-! # Hidden strings: the code of the levels 1 and 2 -/
noncomputable section
namespace Glaze.Game.RimeKeys.Plant.Hiding
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated.Plant (Hash₃ OnHash)
open Generated.Plant.Writing (leaves_bind leaves_all leaves_map leaves_mono leaves_serve)
variable {ρ : Row} {Γ : Setting} {R : ℕ} {α β : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr : ℕ} {runs : Party Γ.ρ → ℕ}

/-! ## The state of level 1 -/
def mix (j : Party ρ) (S T : Table ρ) : Table ρ := fun z => if own j z then S z else T z
section
variable {j : Party ρ} (S T : Table ρ) {z : Ora₇ ρ}
theorem mix_other (h : ¬ own j z) : mix j S T z = T z := if_neg h
theorem mix_own (h : own j z) : mix j S T z = S z := if_pos h
theorem mix_update (h : ¬ own j z) (a) : mix j S (update T z a) = update (mix j S T) z a := funext fun w => by
  by_cases e : w = z
  · subst e; rw [mix_other _ _ h, update_self, update_self]
  · rw [update_of_ne e, mix, mix, update_of_ne e]
theorem update_mix (h : own j z) (a) : update (mix j S T) z a = mix j (update S z a) T := funext fun w => by
  by_cases e : w = z
  · subst e; rw [mix_own _ _ h, update_self, update_self]
  · rw [update_of_ne e, mix, mix, update_of_ne e]
theorem mix_write (h : own j z) (a) : mix j S (update T z a) = mix j S T := funext fun w => by
  unfold mix; split
  · rfl
  · next c => exact update_of_ne (fun e : w = z => c (e ▸ h)) ..
end
variable (j : Party Γ.ρ)
/-- The state of level 1 for the state `u` of level 2, the strings `ω` and the values `T`. -/
def lower (u : Mach Γ R) (ω : Strings) (T : Table Γ.ρ) : Mach Γ R := { u with
  table := mix j T u.table, coin := fun p => if p.1 = j then ω ⟨p.2, false⟩ else u.coin p, op := fun p => if p.1 = j then ω ⟨p.2, true⟩ else u.op p }
def down (ω : Strings) (T : Table Γ.ρ) (r : β × Mach Γ R) : β × Mach Γ R := (r.1, lower j r.2 ω T)
def core (u : Mach Γ R) : Core Γ.ρ :=
  ⟨u.tosses j, fun run => u.sent (j, run), fun v => u.owner (v, j), fun v => u.made (v, j), fun v => (v, j) ∈ u.shown, fun run => u.piece (j, run)⟩
/-- The table holds the salt and the matrix that were noted for the view. -/
def FoundAt (T : Table Γ.ρ) (v : Entries Γ.ρ) (c : Party Γ.ρ → B32) (y : Dig × Rho × Mat) : Prop :=
  T (.salt v c) = some (y.1, y.2.1) ∧ T (.matrix y.2.1) = some y.2.2
def Found (u : Mach Γ R) (v : Entries Γ.ρ) : Prop := FoundAt u.table v (u.coins v) (u.seed v)
/-- Nothing of `j` has changed. -/
structure Keep (u u' : Mach Γ R) : Prop where
  core : core j u' = core j u
  pub : ∀ z, own j z → u'.table z = u.table z
  found : ∀ v, Found u v → Found u' v ∧ u'.seed v = u.seed v
variable {j} {u u' u'' m : Mach Γ R} (ω : Strings) (T : Table Γ.ρ) {i : Party Γ.ρ} {run : ℕ} {v : Entries Γ.ρ} {t : Trail Γ.ρ}
theorem Keep.of_eq (a : Hiding.core j u' = Hiding.core j u) (b : u'.table = u.table) (c : u'.coins = u.coins) (d : u'.seed = u.seed) : Keep j u u' :=
  ⟨a, fun _ _ => by rw [b], fun v f => ⟨by unfold Found at f ⊢; rw [b, c, d]; exact f, by rw [d]⟩⟩
theorem Keep.refl : Keep j u u := .of_eq rfl rfl rfl rfl
theorem Keep.trans (a : Keep j u u') (b : Keep j u' u'') : Keep j u u'' := ⟨b.core.trans a.core, fun z o => (b.pub z o).trans (a.pub z o),
  fun v f => ⟨(b.found v (a.found v f).1).1, (b.found v (a.found v f).1).2.trans (a.found v f).2⟩⟩
theorem found_write {z} (h : own j z ∨ u.table z = none) (a) (f : Found u v) : Found (u.write z a) v := by
  refine ⟨(update_of_ne ?_ ..).trans f.1, (update_of_ne ?_ ..).trans f.2⟩ <;> rintro rfl
  · exact h.elim id fun e => by cases f.1.symm.trans e
  · exact h.elim id fun e => by cases f.2.symm.trans e
/-- A read finds its point or writes it. -/
theorem read_leaves (u : Mach Γ R) (z) : Leaves (fun r => r.2.table z = some r.1 ∧ (r.2 = u ∨ u.table z = none ∧ r.2 = u.write z r.1)) (u.read z) := by
  unfold Mach.read
  cases e : u.table z
  · exact fun a => ⟨update_self z (some a) u.table, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨e, .inl rfl⟩
theorem read_keep (u : Mach Γ R) {z} (h : ¬ own j z) : Leaves (fun r => Keep j u r.2) (u.read z) :=
  leaves_mono (read_leaves u z) fun r e => by
    rcases e.2 with e | ⟨f, e⟩ <;> rw [e]
    exacts [.refl, ⟨rfl, fun w o => update_of_ne (fun c : w = z => h (c ▸ o)) .., fun v g => ⟨found_write (j := j) (.inr f) _ g, rfl⟩⟩]
theorem read_lower (u : Mach Γ R) {z} (h : ¬ own j z) : (lower j u ω T).read z = down j ω T <$> u.read z := by
  unfold Mach.read
  rw [show (lower j u ω T).table z = u.table z from mix_other _ _ h]
  cases u.table z
  · simp only [Option.elim_none, Functor.map_map, down, lower, mix_update _ _ h]
  · rfl
theorem read_own (u : Mach Γ R) {z} (h : own j z) : (lower j u ω T).read z =
    (T z).elim ((fun a => (a, lower j u ω (update T z (some a)))) <$> sample z.law) fun a => pure (a, lower j u ω T) := by
  unfold Mach.read
  rw [show (lower j u ω T).table z = T z from mix_own _ _ h]
  simp only [lower, update_mix _ _ h]
theorem lower_write (u : Mach Γ R) {z} (h : own j z) (a) : lower j (u.write z a) ω T = lower j u ω T := by
  simp only [lower, Mach.write, mix_write _ _ h]
theorem ask_lower (u : Mach Γ R) (c x) : (lower j u ω T).ask C c x = down j ω T <$> u.ask C c x := by simp only [Mach.ask, Functor.map_map]; rfl
theorem ask_keep (u : Mach Γ R) (c x) : Leaves (fun r => Keep j u r.2) (u.ask C c x) := leaves_any _ fun _ => .of_eq rfl rfl rfl rfl
theorem allows_lower (u : Mach Γ R) (y) : (lower j u ω T).Allows C j n Qr runs y ↔ u.Allows C j n Qr runs y := by
  rcases y with _ | _ | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals rfl
theorem after_lower (u : Mach Γ R) (y a) : (lower j u ω T).after y a = lower j (u.after y a) ω T := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try cases x
  all_goals first | rfl | (cases a <;> rfl)
theorem coin_lower (u : Mach Γ R) (ne : i ≠ j) (c) : { lower j u ω T with coin := update (lower j u ω T).coin (i, run) c } =
    lower j { u with coin := update u.coin (i, run) c } ω T := by
  have : update (lower j u ω T).coin (i, run) c = fun p => if p.1 = j then ω ⟨p.2, false⟩ else update u.coin (i, run) c p :=
    funext fun p => by by_cases e : p = (i, run) <;> simp [e, lower, ne]
  rw [this]; rfl
theorem op_lower (u : Mach Γ R) (ne : i ≠ j) (f c) : { lower j u ω T with piece := f, op := update (lower j u ω T).op (i, run) c } =
    lower j { u with piece := f, op := update u.op (i, run) c } ω T := by
  have : update (lower j u ω T).op (i, run) c = fun p => if p.1 = j then ω ⟨p.2, true⟩ else update u.op (i, run) c p :=
    funext fun p => by by_cases e : p = (i, run) <;> simp [e, lower, ne]
  rw [this]; rfl
theorem front_lower (u : Mach Γ R) (salt A) : front t salt A (lower j u ω T) = (lower j · ω T) <$> front t salt A u := by
  simp only [front, read_lower ω T _ (z := .salt ..) id, read_lower ω T _ (z := .matrix _) id, down, _root_.bind_map_left, _root_.map_bind,
    Functor.map_map]
  rfl
theorem front_keep (u : Mach Γ R) (salt A) :
    Leaves (fun m => Keep j u m ∧ Found m (t.step 1) ∧ (¬ m.stop → (m.seed (t.step 1)).2.2 = A)) (front t salt A u) := by
  have same (u : Mach Γ R) (z) (h : ¬ own j z) : Leaves (fun r => Keep j u r.2 ∧ r.2.table z = some r.1 ∧ r.2.coins = u.coins ∧ r.2.seed = u.seed ∧
      ∀ w a, u.table w = some a → r.2.table w = some a) (u.read z) := by
    have k := read_keep (j := j) u h
    have l := read_leaves u z
    unfold Mach.read at k l ⊢
    cases e : u.table z <;> rw [e] at k l
    · exact fun a => ⟨k a, (l a).1, rfl, rfl, fun w b f => (update_of_ne (fun c => by subst c; cases e.symm.trans f) ..).trans f⟩
    · exact ⟨k, l.1, rfl, rfl, fun _ _ => id⟩
  refine leaves_bind (same u _ id) fun r a => leaves_map (same r.2 (.matrix r.1.2) id) fun r' b => ?_
  have f : Found ({ r'.2 with seed := update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) }.halt (salt ≠ r.1.1 ∨ A ≠ r'.1)) (t.step 1) := by
    show FoundAt r'.2.table _ (r'.2.coins _) (update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) (t.step 1))
    rw [update_self, b.2.2.1, a.2.2.1]
    exact ⟨b.2.2.2.2 _ _ a.2.1, b.2.1⟩
  have k := a.1.trans b.1
  refine ⟨⟨k.core, k.pub, fun v g => ?_⟩, f, fun s => ?_⟩
  · by_cases e : v = t.step 1
    · subst e
      obtain ⟨y, m⟩ := r
      obtain rfl : _ = y := Option.some.inj ((a.2.2.2.2 _ _ g.1).symm.trans a.2.1)
      have y := (b.2.2.2.2 _ _ (a.2.2.2.2 _ _ g.2)).symm.trans b.2.1
      exact ⟨f, (update_self ..).trans (Prod.ext rfl (Prod.ext rfl (Option.some.inj y).symm))⟩
    · have := k.found v g
      refine ⟨?_, (update_of_ne e ..).trans this.2⟩
      show FoundAt r'.2.table _ (r'.2.coins _) (update r'.2.seed (t.step 1) (r.1.1, r.1.2, r'.1) v)
      rw [update_of_ne e]; exact this.1
  · simp only [Mach.halt, update_self] at s ⊢
    exact by_contra fun c => s (.inr (.inr (Ne.symm c)))
theorem stepOn_lower (u : Mach Γ R) (x y z) : (lower j u ω T).stepOn C i run x y z = down j ω T <$> u.stepOn C i run x y z :=
  (serve_abs (lower j · ω T) (fun y s => by cases y; exacts [rfl, (ask_lower ω T s (some i) (.coins x _)).symm]) ..).symm
theorem stepOn_keep (u : Mach Γ R) (x y z) : Leaves (fun r => Keep j u r.2) (u.stepOn C i run x y z) :=
  leaves_host (I := Keep j u) (fun y s k => by
    cases y; exacts [leaves_any _ fun _ => k, leaves_mono (ask_keep s (some i) (.coins x _)) fun _ => k.trans]) _ .refl

/-! ## Calls that are answered alike -/
variable (j) in
/-- The calls that touch no string of `j`. -/
def Even : Inner Γ → Prop
  | .ora z | .act _ _ (.ora z) => ¬ own j z
  | .act i _ .toss | .act i _ (.coin _) | .act i _ (.hide ..) | .act i _ (.open _) => i ≠ j
  | _ => True
theorem before_even {y} (h : Even j y) (m : Mach Γ R) : m.before j y = m := by
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> first | rfl | exact if_neg h
theorem answer_lower (X : Fin R → Made Γ.ρ) (y) (h : Even j y) (u : Mach Γ R) :
    answer test C j 1 X y (lower j u ω T) = down j ω T <$> answer test C j 2 X y u := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · rfl
  · exact read_lower _ _ _ h
  · exact ask_lower ..
  cases x with
  | ora z => exact read_lower _ _ _ h
  | sign x => exact ask_lower ω T u _ (.sign x)
  | check l x => exact ask_lower ω T u _ (.check l x)
  | toss =>
    rw [answer, answer, if_neg (by simp), if_neg fun c => h c.2, _root_.map_bind]
    exact congrArg _ (funext fun c => by rw [coin_lower ω T u h]; exact read_lower ω T _ (z := .coin i c) h)
  | coin v => rw [answer, answer, if_neg h, if_neg h]; exact congrArg (fun c => pure (c, _)) (if_neg h)
  | hide t salt A =>
    rw [answer_hide, answer_hide, front_lower, _root_.bind_map_left, _root_.map_bind]
    refine congrArg _ (funext fun m => ?_)
    rw [if_neg (by decide), if_neg (by decide), _root_.map_bind]
    refine congrArg _ (funext fun p => ?_)
    cases p
    · rfl
    rw [Option.elim_some, Option.elim_some, cover, cover, if_neg (by simp), if_neg fun c => h c.2, _root_.map_bind]
    refine congrArg _ (funext fun op => ?_)
    rw [op_lower ω T m h, read_lower ω T _ (z := .pad t i op) h, Functor.map_map, Functor.map_map]; rfl
  | «open» t => rw [answer, answer, if_neg (by simp), if_neg fun c => h c.2]; exact congrArg (fun c => pure (c, _)) (if_neg h)
  | keep x => rfl
  | load x =>
    rw [answer, answer, ← serve_abs (lower j · ω T) (fun l s => (ask_lower ω T s (some i) (.key x.salt l)).symm), _root_.bind_map_left,
      _root_.map_bind]
    rfl
  | session x y =>
    rw [answer, answer]; dsimp only
    rw [if_neg (by decide), if_neg (by decide), show (lower j u ω T).states = u.states from rfl]
    cases u.states _
    · rfl
    · rw [Option.elim_some, Option.elim_some, stepOn_lower, Functor.map_map, Functor.map_map]; rfl
theorem answer_keep (X : Fin R → Made Γ.ρ) (y) (h : Even j y) (u : Mach Γ R) : Leaves (fun r => Keep j u r.2) (answer test C j 2 X y u) := by
  have all {γ : Type} (p : OnHash Γ γ) : Leaves (fun _ => True) p := leaves_all _ fun _ => trivial
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩
  · exact leaves_any _ fun _ => .refl
  · exact read_keep _ h
  · exact ask_keep ..
  cases x with
  | ora z => exact read_keep _ h
  | sign x => exact ask_keep u _ (.sign x)
  | check l x => exact ask_keep u _ (.check l x)
  | toss =>
    rw [answer, if_neg fun c => h c.2]
    exact leaves_bind (all _) fun c _ => leaves_mono (read_keep _ (z := .coin i c) h) fun _ k => .trans (by exact .of_eq rfl rfl rfl rfl) k
  | coin v => rw [answer, if_neg h]; exact Keep.refl
  | hide t salt A =>
    rw [answer_hide]
    refine leaves_bind (front_keep (j := j) u salt A) fun m k => leaves_bind (all _) fun p _ => ?_
    cases p
    · exact k.1
    rw [Option.elim_some, cover, if_neg fun c => h c.2]
    refine leaves_bind (all _) fun op _ => leaves_map (read_keep _ (z := .pad t i op) h) fun _ k' => k.1.trans (.trans ?_ k')
    exact .of_eq (Core.ext rfl rfl rfl rfl rfl (funext fun r => update_of_ne (by simp [Ne.symm h]) ..)) rfl rfl rfl
  | «open» t => rw [answer, if_neg fun c => h c.2]; exact Keep.refl
  | keep x => exact Keep.of_eq rfl rfl rfl rfl
  | load x =>
    exact leaves_bind (leaves_host (I := Keep j u) (fun l s k => leaves_mono (ask_keep s (some i) (.key x.salt l)) fun _ => k.trans) _ .refl)
      fun r k => k.trans (.of_eq rfl rfl rfl rfl)
  | session x y =>
    rw [answer]; dsimp only
    rw [if_neg (by decide)]
    cases u.states _
    exacts [Keep.refl, leaves_map (stepOn_keep u ..) fun _ k => k.trans (.of_eq rfl rfl rfl rfl)]
theorem after_keep (y) (h : Even j y) (a) (u : Mach Γ R) : Keep j u (u.after y a) := by
  rcases y with z | z | ⟨c, x⟩ | ⟨i, run, x⟩ <;> try exact .refl
  cases x with
  | toss => exact .of_eq (Core.ext (update_of_ne (Ne.symm h) ..) (funext fun _ => update_of_ne (by simp [Ne.symm h]) ..) rfl rfl rfl rfl) rfl rfl rfl
  | coin => exact .of_eq (Core.ext rfl rfl (funext fun _ => update_of_ne (by simp [Ne.symm h]) ..) rfl rfl rfl) rfl rfl rfl
  | hide => exact .of_eq (Core.ext rfl rfl rfl (funext fun _ => update_of_ne (by simp [Ne.symm h]) ..) rfl rfl) rfl rfl rfl
  | «open» => exact .of_eq (Core.ext rfl rfl rfl rfl (funext fun _ => by simp [core, Mach.after, Ne.symm h]) rfl) rfl rfl rfl
  | session => cases a <;> exact .of_eq rfl rfl rfl rfl
  | _ => exact .of_eq rfl rfl rfl rfl
theorem machine_lower (X : Fin R → Made Γ.ρ) (y) (h : Even j y) (a : u.Allows C j n Qr runs y) :
    machine test C j n Qr runs 1 X y (lower j u ω T) = down j ω T <$> machine test C j n Qr runs 2 X y u := by
  rw [machine_of test a, machine_of test ((allows_lower ω T u y).2 a), before_even h, before_even h, answer_lower ω T X y h]
  simp only [Functor.map_map, down, after_lower]
theorem machine_keep (X : Fin R → Made Γ.ρ) (y) (h : Even j y) (a : u.Allows C j n Qr runs y) :
    Leaves (fun r => Keep j u r.2) (machine test C j n Qr runs 2 X y u) := by
  rw [machine_of test a, before_even h]
  exact leaves_map (answer_keep X y h u) fun r k => k.trans (after_keep y h ..)

/-! ## The calls that show a string -/
variable (j) in
def numbered (v : Entries Γ.ρ) (c : B32) (m : Mach Γ R) : Mach Γ R := if h : m.count < R then
  { m with count := m.count + 1, number := update m.number v (some ⟨m.count, h⟩), coins := update m.coins v (coinsOf j m.table v c) } else m
theorem numbering_eq {k} (hk : ¬ 3 ≤ k) (X c) (m : Mach Γ R) : numbering j k X v c m = pure (numbered j v c m) := by
  unfold numbering numbered; split
  all_goals rfl
theorem numbered_lower (u : Mach Γ R) (c) : numbered j v c (lower j u ω T) = lower j (numbered j v c u) ω T := by
  have : coinsOf j (lower j u ω T).table v c = coinsOf j u.table v c := funext fun l => by
    unfold coinsOf; split
    · rfl
    · next e => simp only [show ∀ c, (lower j u ω T).table (.coin l c) = u.table (.coin l c) from fun c => mix_other _ _ (z := .coin l c) e]
  unfold numbered
  rw [this]
  by_cases h : u.count < R
  · rw [dif_pos h, dif_pos (show (lower j u ω T).count < R from h)]; rfl
  · rw [dif_neg h, dif_neg (show ¬ (lower j u ω T).count < R from h)]
theorem before_lower (u : Mach Γ R) : (lower j u ω T).before j (.act j run (.open t)) = lower j (u.before j (.act j run (.open t))) ω T := by
  have : (fun l => if l = j then 0 else imageOf (lower j u ω T).table t l) = fun l => if l = j then 0 else imageOf u.table t l := funext fun l => by
    split
    · rfl
    · next e => simp only [imageOf, show ∀ c, (lower j u ω T).table (.pad (t.take 2) l c) = u.table (.pad (t.take 2) l c) from
        fun c => mix_other _ _ (z := .pad _ l c) e]
  simp only [Mach.before, if_true, this]; rfl

end Glaze.Game.RimeKeys.Plant.Hiding
