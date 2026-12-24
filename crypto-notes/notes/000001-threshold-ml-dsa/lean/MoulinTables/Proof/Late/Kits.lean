import MoulinTables.Proof.Late.Mid

/-! # Kits and coins are drawn late -/
noncomputable section
namespace MoulinTables.Late
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open scoped ENNReal
variable {p : Profile} {N : Counts} (ball : Seed → Out) (key : Key)

/-- One cell for each kit and one for each coin. -/
abbrev Cell (p : Profile) := Kit p.seeds × Toss
abbrev Cells (p : Profile) := Name ⊕ Name → Cell p
instance : Inhabited (Kit p.seeds) := ⟨⟨⟨0, 0⟩, 0, 0⟩⟩
/-- A new kit: the reply and the kit. -/
def newKit (v : Fin p.seeds → Fp) : PMF (((Fin p.seeds → Fp) × Dial) × Kit p.seeds) :=
  (unif (Fin p.seeds → Fp)).bind fun υ => (unif (Fp × Fp)).bind fun h => Row.three.coin.bind fun E => (unif Dial).map fun o =>
    let e := o - E.1 - scaledSum (fun U => (v U, υ U)) h; ((υ, e), ⟨⟨fun U => (v U, υ U), e⟩, h, E⟩)
/-- The flat vault, with kits and coins as cells. -/
def eager : (x : Ask p) → (Seen₃ p × Nonces p) × Cells p → PMF (x.Shown × Option ((Seen₃ p × Nonces p) × Cells p))
  | .kit κ v, t => (newKit v).map fun r =>
      ((r.1, []), some ((t.1.1.note (.kit κ v) ⟨fun U => (v U, r.1.1 U), r.1.2⟩, t.1.2), update t.2 (.inl κ) (r.2, 0)))
  | .coin n, t => (unif Toss).map fun κ => (((), []), some ((t.1.1.note (.coin n) (), t.1.2), update t.2 (.inr n) (default, κ)))
  | .complete l, t => let κ := (t.2 (.inr l.coin)).2
    if t.1.1.Guessed κ l then .pure ((κ, []), none) else
      (openAll ball key.1.2 l l.positions).map fun w => ((κ, w.1), some ((t.1.1.note (.complete l) κ w.2, t.1.2), t.2))
  | .mask a κ c, t => let D := statistic key.2 (t.1.2 a) c + (t.2 (.inl κ)).1.mask
    .pure ((D, []), some ((t.1.1.note (.mask a κ c) D, t.1.2), t.2))
  | .verdict a κ c D, t => let z := shown key (t.1.2 a) c ((t.2 (.inl κ)).1.Passes .three (index p.seeds D))
    .pure ((z, []), some ((t.1.1.note (.verdict a κ c D) z, t.1.2), t.2))
  | x, t => (mid ball key x t.1).map fun r => (r.1, r.2.map (·, t.2))
def asCells (t : Seen₃ p × Vault p) : (Seen₃ p × Nonces p) × Cells p :=
  ((t.1, t.2.nonces), Sum.elim (fun κ => (t.2.kits κ, 0)) fun n => (default, t.2.coins n))

variable {ball key}
theorem flat_eager (good : KeyTest key.2) (x : Ask p) (t : Seen₃ p × Vault p) :
    (vaultAnswer ball key.1.2 (flatAnswer key) x t).map (fun r => (r.1, r.2.map asCells)) = eager ball key x (asCells t) := by
  obtain ⟨s, V⟩ := t
  cases x with
  | key =>
    refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.pure_map ..).trans (Eq.symm ((PMF.pure_map ..).trans ?_))))
    simp only [comp_apply, if_pos good]; rfl
  | nonce a v =>
    refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun x => Eq.trans ?_ (PMF.map_bind ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun r => Eq.trans ?_ (PMF.map_comp ..).symm))
    exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun μ => (PMF.pure_map ..).trans rfl))
  | kit κ v =>
    refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun υ => Eq.trans ?_ (PMF.map_bind ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun h => Eq.trans ?_ (PMF.map_bind ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun E => Eq.trans ?_ (PMF.map_comp ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun o => (PMF.pure_map ..).trans (congrArg PMF.pure ?_)))
    refine Prod.ext rfl (congrArg some (Prod.ext rfl (funext fun i => ?_)))
    rcases i with i | i
    · by_cases e : i = κ <;> simp [asCells, e, update_apply]
    · simp [asCells]
  | coin n =>
    refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun κ =>
      (PMF.pure_map ..).trans (congrArg PMF.pure ?_)))))
    refine Prod.ext rfl (congrArg some (Prod.ext rfl (funext fun i => ?_)))
    rcases i with i | i
    · simp [asCells]
    · by_cases e : i = n <;> simp [asCells, e, update_apply]
  | commit a C split =>
    refine (PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun e => Eq.trans ?_ (PMF.map_bind ..).symm))
    refine (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun Ω => Eq.trans ?_ (PMF.map_comp ..).symm))
    refine (PMF.map_bind ..).trans (Eq.trans (congrArg (PMF.bind _) (funext fun z => ?_)) (PMF.map_bind ..).symm)
    exact (PMF.map_bind ..).trans (congrArg (PMF.bind _) (funext fun y => (PMF.pure_map ..).trans rfl))
  | plus κ l i =>
    refine (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.map_comp ..).trans (Eq.trans ?_ (PMF.map_comp ..).symm)))
    simp only [lookUp, Seen.plus, asCells]
    cases s.shifts (κ, l, i) with
    | none => exact (PMF.map_comp ..).trans rfl
    | some y => exact (PMF.pure_map ..).trans (Eq.symm ((PMF.pure_map ..).trans rfl))
  | complete l =>
    simp only [vaultAnswer, eager, asCells, Sum.elim_inr]
    by_cases g : s.Guessed (V.coins l.coin) l
    · rw [if_pos g]; exact (PMF.pure_map ..).trans (if_pos g).symm
    · rw [if_neg g]; exact (PMF.map_comp ..).trans (if_neg g).symm
  | mask | verdict => exact (PMF.map_comp ..).trans ((PMF.map_comp ..).trans ((PMF.pure_map ..).trans rfl))

variable (key) in
def postCell (u : Seen₃ p × Nonces p) : Name ⊕ Name → PMF (Cell p)
  | .inl κ => ((u.1.masks κ).elim (unif Fp) fun y => .pure (pin key (u.2 y.1) (u.1.face κ) y.2.1 y.2.2)).bind fun a =>
      inner.map fun y => (⟨u.1.face κ, (a, y.1), y.2⟩, 0)
  | .inr _ => (unif Toss).map (default, ·)
def liveCell (u : Seen₃ p × Nonces p) : Name ⊕ Name → Prop
  | .inl κ => u.1.faces κ ≠ none ∧ ¬ Asked u.1 κ
  | .inr n => n ∈ u.1.coins ∧ u.1.lists n = none
variable (ball key) in
abbrev CellStep (x : Ask p) (u : Seen₃ p × Nonces p) : Prop := Step (mid ball key) (eager ball key) liveCell (postCell key) x u

theorem mid_next {x : Ask p} {u : Seen₃ p × Nonces p} (h : Sound u.1) (al : u.1.Allows N x.use) {r} (hr : r ∈ (mid ball key x u).support)
    {t} (ht : t ∈ r.2) : (∃ y o, t.1 = u.1.note x.use y o) ∧ ∀ a, u.1.commits a ≠ none → t.2 a = u.2 a := by
  cases x with
  | key | coin =>
    rw [(PMF.mem_support_pure_iff ..).1 hr] at ht
    obtain rfl := Option.some.inj ht
    exact ⟨⟨_, _, rfl⟩, fun _ _ => rfl⟩
  | kit | plus | mask | verdict =>
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain rfl := Option.some.inj ht
    exact ⟨⟨_, _, rfl⟩, fun _ _ => rfl⟩
  | nonce a v =>
    obtain ⟨x, -, h1⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', -, h2⟩ := (PMF.mem_support_bind_iff ..).1 h1
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    obtain rfl := Option.some.inj ht
    refine ⟨⟨_, _, rfl⟩, fun b c => update_of_ne (fun e => ?_) _ _⟩
    obtain ⟨y, c⟩ := Option.ne_none_iff_exists'.1 c
    exact (h.covered b y c).1 (e ▸ al.1)
  | commit a C split =>
    obtain ⟨x, -, h1⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨r', -, h2⟩ := (PMF.mem_support_bind_iff ..).1 h1
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
    obtain rfl := Option.some.inj ht
    exact ⟨⟨_, _, rfl⟩, fun b c => update_of_ne (fun e : b = a => c (e ▸ al.1.2.1)) _ _⟩
  | complete l =>
    obtain ⟨κ, -, h1⟩ := (PMF.mem_support_bind_iff ..).1 hr
    split_ifs at h1
    · rw [(PMF.mem_support_pure_iff ..).1 h1] at ht; cases ht
    · obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h1
      obtain rfl := Option.some.inj ht
      exact ⟨⟨_, _, rfl⟩, fun _ _ => rfl⟩

theorem others_cell {x : Ask p} {u : Seen₃ p × Nonces p} (h : Sound u.1) (al : u.1.Allows N x.use) (a : Option (Name ⊕ Name))
    (kits : ∀ y o κ, some (.inl κ) ≠ a → (u.1.note x.use y o).faces κ = u.1.faces κ ∧ (u.1.note x.use y o).masks κ = u.1.masks κ)
    (coins : ∀ y o n, some (.inr n) ≠ a → n ∈ (u.1.note x.use y o).coins → n ∈ u.1.coins) :
    Others (mid ball key) liveCell (postCell key) x u a := by
  intro r hr t ht b hb l
  obtain ⟨⟨y, o, e⟩, same⟩ := mid_next h al hr ht
  obtain ⟨s', ns⟩ := t
  obtain rfl : s' = _ := e
  rcases b with κ | n
  · obtain ⟨e, e'⟩ := kits y o κ hb
    refine ⟨⟨e ▸ l.1, fun t => l.2 (t.note al.1 y o)⟩, ?_⟩
    simp only [postCell, Seen.face, e, e']
    cases m : u.1.masks κ with
    | none => simp only [Option.elim_none]
    | some z => simp only [Option.elim_some, show ns z.1 = u.2 z.1 from same _ (h.masked κ z.1 z.2.1 z.2.2 m)]
  · refine ⟨⟨coins y o n hb l.1, by_contra fun c => ?_⟩, rfl⟩
    obtain ⟨e, c⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨e', c', -⟩ := lists_grow al.1 y o c
    rw [show (u.1.note x.use y o).lists n = none from l.2] at c'; cases c'

theorem mean_event {α : Type} (μ : PMF α) (E : α → Prop) (ψ : Prop → ℝ≥0∞) :
    mean μ (fun y => ψ (E y)) = mean (biased (μ.toOuterMeasure {y | E y})) fun b : Bool => ψ b := by
  have one := mean_ind_add_not μ E
  have le : μ.toOuterMeasure {y | E y} ≤ 1 := mean_ind μ E ▸ mean_ind_le_one μ E
  have e (y) : ψ (E y) = ind (E y) * ψ True + ind (¬ E y) * ψ False := by by_cases h : E y <;> simp [ind, h]
  rw [mean_biased, min_eq_left le, mean_congr μ fun y _ => e y, mean_add, mean_mul_const, mean_mul_const, ← mean_ind,
    ENNReal.eq_sub_of_add_eq (mean_ind_ne_top μ E) ((add_comm _ _).trans one)]
  simp

theorem step_kit {u : Seen₃ p × Nonces p} (h : Sound u.1) {κ v} (al : u.1.Allows N (Ask.kit κ v).use) : CellStep ball key (.kit κ v) u := by
  have m0 : u.1.masks κ = none := by_contra fun c => h.faced κ c al.1
  refine .cell (.inl κ) (fun _ => (newKit v).map fun r =>
      ((r.1, []), some ((u.1.note (.kit κ v) ⟨fun U => (v U, r.1.1 U), r.1.2⟩, u.2), (r.2, 0)))) (fun _ t => postCell key t (.inl κ))
    (fun m => ?_) (.inr fun _ => ?_) (fun _ _ _ _ _ => rfl)
    (others_cell h al _ (fun y o b hb => ⟨update_of_ne (by simpa using hb) _ _, rfl⟩) fun _ _ _ _ c => c)
  · simp only [eager, PMF.map_comp, comp_def, Option.map_some]; congr!
  · have P (φ : Face p.seeds) : postCell key (u.1.note (.kit κ v) φ, u.2) (.inl κ) =
        (unif Fp).bind fun a => inner.map fun y => (⟨φ, (a, y.1), y.2⟩, 0) := by
      simp [postCell, Seen.note, Seen.after, Seen.face, m0]
    have I : inner = (unif Fp).bind fun w => Row.three.coin.map (w, ·) := rfl
    refine ext_mean fun φ => ?_
    simp only [thenCell, mid, newKit, mean_bind, mean_map, Option.elim_some, P, I, mean_unif_prod]
    refine mean_congr _ fun υ _ => ?_
    rw [mean_comm (unif Dial)]
    refine mean_congr _ fun a _ => ?_
    rw [mean_comm (unif Dial)]
    refine mean_congr _ fun w _ => ?_
    rw [mean_comm (unif Dial)]
    refine mean_congr _ fun E _ => ?_
    rw [← mean_unif_equiv (Equiv.addRight ((E.1 : Dial) + scaledSum (fun U => (v U, υ U)) (a, w)))]
    simp only [Equiv.coe_addRight, sub_sub, add_sub_cancel_right]

theorem step_mask {u : Seen₃ p × Nonces p} (h : Sound u.1) {a κ c} (al : u.1.Allows N (Ask.mask a κ c).use) : CellStep ball key (.mask a κ c) u := by
  obtain ⟨-, m0, e, i, t⟩ := al.1
  refine .cell (.inl κ) (fun k => let D := statistic key.2 (u.2 a) c + k.1.mask; .pure ((D, []), some ((u.1.note (.mask a κ c) D, u.2), k)))
    (fun _ t => postCell key t (.inl κ)) (fun m => ?_) (.inl ⟨⟨(h.at_commit t).2, fun t => t.1 m0⟩, ?_⟩) (fun _ _ _ _ _ => rfl)
    (others_cell h al _ (fun y o b hb => ⟨rfl, update_of_ne (by simpa using hb) _ _⟩) fun _ _ _ _ c => c)
  · simp only [eager, PMF.pure_map, Option.map_some, update_eq_self]
  · have P (D : Fp) : postCell key (u.1.note (.mask a κ c) D, u.2) (.inl κ) =
        inner.map fun y => (⟨u.1.face κ, (pin key (u.2 a) (u.1.face κ) c D, y.1), y.2⟩, 0) := by
      simp only [postCell, Seen.note, Seen.after, update_self, Option.elim_some, PMF.pure_bind]; rfl
    refine ext_mean fun φ => ?_
    simp only [thenCell, mid, mean_bind, mean_map, Option.elim_some, P]
    simp only [postCell, show u.1.masks κ = none from m0, Option.elim_none, mean_bind, mean_map, mean_pure, Kit.mask]
    rw [← mean_unif_equiv (Equiv.subRight (statistic key.2 (u.2 a) c + ∑ U, ((u.1.face κ).known U).1 + widened (u.1.face κ).reply))]
    refine mean_congr _ fun D _ => ?_
    have e1 : D - (statistic key.2 (u.2 a) c + ∑ U, ((u.1.face κ).known U).1 + widened (u.1.face κ).reply) = pin key (u.2 a) (u.1.face κ) c D := by
      rw [pin]; ring
    have e2 : statistic key.2 (u.2 a) c + (∑ U, ((u.1.face κ).known U).1 + pin key (u.2 a) (u.1.face κ) c D + widened (u.1.face κ).reply) = D := by
      rw [pin]; ring
    simp only [Equiv.subRight_apply, e1, e2]

theorem step_ask {u : Seen₃ p × Nonces p} (h : Sound u.1) {a κ c D} (al : u.1.Allows N (Ask.verdict a κ c D).use) :
    CellStep ball key (.verdict a κ c D) u := by
  have m : u.1.masks κ = some (a, c, D) := al.1.1
  refine .last (.inl κ) (fun k => let z := shown key (u.2 a) c (k.1.Passes .three (index p.seeds D))
      .pure ((z, []), some ((u.1.note (.verdict a κ c D) z, u.2), k))) (fun m => ?_) ⟨h.faced κ (by simp [m]), not_asked al.1⟩ ?_
    (fun r hr t ht l => ?_) (others_cell h al _ (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ c => c)
  · simp only [eager, PMF.pure_map, Option.map_some, update_eq_self]
  · refine ext_mean fun φ => ?_
    simp only [postCell, m, Option.elim_some, PMF.pure_bind, mid, mean_bind, mean_map, mean_pure, Option.map_some]
    exact mean_event inner _ fun b => φ ((shown key (u.2 a) c b, []), some (u.1.note (.verdict a κ c D) (shown key (u.2 a) c b), u.2))
  · obtain ⟨⟨z, o, e⟩, -⟩ := mid_next h al hr ht
    exact l.2 (e ▸ asked_verdict al.1 z o)

theorem step_coin {u : Seen₃ p × Nonces p} (h : Sound u.1) {n} (al : u.1.Allows N (Ask.coin n).use) : CellStep ball key (.coin n) u := by
  refine .cell (.inr n) (fun _ => (unif Toss).map fun κ => (((), []), some ((u.1.note (.coin n) (), u.2), (default, κ))))
    (fun _ t => postCell key t (.inr n)) (fun m => ?_) (.inr fun _ => ?_) (fun _ _ _ _ _ => rfl)
    (others_cell h al _ (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ b hb c => c.resolve_left (by simpa using hb))
  · simp only [eager, PMF.map_comp, comp_def, Option.map_some]; congr!
  · simp only [thenCell, mid, PMF.pure_bind, Option.elim_some, postCell, PMF.map_comp, comp_def]

theorem step_complete {u : Seen₃ p × Nonces p} (h : Sound u.1) {l} (al : u.1.Allows N (Ask.complete l).use) :
    CellStep ball key (.complete l) u := by
  refine .last (.inr l.coin) (fun k => if u.1.Guessed k.2 l then .pure ((k.2, []), none) else
      (openAll ball key.1.2 l l.positions).map fun w => ((k.2, w.1), some ((u.1.note (.complete l) k.2 w.2, u.2), k))) (fun m => ?_)
    ⟨al.1.1, al.1.2.1⟩ ?_ (fun r hr t ht l' => ?_) (others_cell h al _ (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ c => c)
  · simp only [eager]
    split_ifs
    · simp only [PMF.pure_map, Option.map_none]
    · simp only [PMF.map_comp, comp_def, Option.map_some, update_eq_self]
  · simp only [postCell, mid, PMF.bind_map, PMF.map_bind, comp_def]
    refine congrArg (PMF.bind _) (funext fun κ => ?_)
    split_ifs
    · exact (PMF.pure_map ..).trans rfl
    · exact (PMF.map_comp ..).trans rfl
  · obtain ⟨⟨z, o, e⟩, -⟩ := mid_next h al hr ht
    have := l'.2
    rw [e] at this
    simp [Ask.use, Seen.note, Seen.after] at this

theorem cells_late (D : Prog (Ask p) Ask.Shown Prop) (ns : Nonces p) (m : Cells p) :
    val (guarded (fun x (t : (Seen₃ p × Nonces p) × Cells p) => t.1.1.Allows N x.use) (fun x => (x.refuse, [])) (eager ball key)) D
      (some (({}, ns), m)) =
      val (guarded (fun x (t : Seen₃ p × Nonces p) => t.1.Allows N x.use) (fun x => (x.refuse, [])) (mid ball key)) D (some ({}, ns)) := by
  refine val_late_start (ok := fun (x : Ask p) (t : Seen₃ p × Nonces p) => t.1.Allows N x.use) (live := liveCell) (post := postCell key)
    (fun u => Sound u.1) (fun x u hu al r hr t ht => ?_) (fun x u hu al => ?_) D ({}, ns) m sound_start ?_
  · obtain ⟨⟨y, o, e⟩, -⟩ := mid_next hu al hr ht
    exact e ▸ hu.note al.1 y o
  · cases x with
    | kit => exact step_kit hu al
    | coin => exact step_coin hu al
    | complete => exact step_complete hu al
    | mask => exact step_mask hu al
    | verdict => exact step_ask hu al
    | key | nonce | commit | plus => exact .idle (fun _ => rfl) (others_cell hu al _ (fun _ _ _ _ => ⟨rfl, rfl⟩) fun _ _ _ _ c => c)
  · rintro (κ | n) l
    · exact l.1 rfl
    · exact l.1

end MoulinTables.Late
