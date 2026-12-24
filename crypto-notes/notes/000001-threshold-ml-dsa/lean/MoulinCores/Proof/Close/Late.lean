import MoulinCores.Proof.Close.Keeps
import MoulinCores.Proof.Close.Merge
import MoulinCores.Proof.Close.Fresh

/-! # The late signer on fresh values of the hash and the lazy host show the same -/
noncomputable section
namespace MoulinCores.Close
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal
variable {p : Profile} (N : Counts) (ball : Seed → Out) (key : Key)

/-- The state of the late signer beside its arcs. -/
abbrev Rest (p : Profile) := Prop × Seen p × (Name → Option Chal) × ℕ
def glue (s : Rest p × (Name → High)) : Late p × ℕ := (⟨s.1.1, s.1.2.1, s.2, s.1.2.2.1⟩, s.1.2.2.2)
def split (s : Late p × ℕ) : Rest p × (Name → High) := ((s.1.valid, s.1.seen, s.1.chal, s.2), s.1.arc)
/-- The late signer, with its arcs as cells. -/
def eager (x : Ask p) (s : Rest p × (Name → High)) : PMF ((x.Reply × Writes) × Rest p × (Name → High)) :=
  (detached (late p N) (lateCaps N) ball key x (glue s)).map fun r => (r.1, split r.2)
def rest (u : Lazy p) : Rest p := (u.valid, u.seen, u.chal ball, u.count)
/-- An arc, given what has shown. -/
def arcLaw (u : Lazy p) (a : Name) : PMF High := if u.seen.turn a = none then .pure (u.arc a) else (unif High).map (u.fill a)

variable {N ball key} {u : Lazy p} {m : Name → High}
theorem update_same {β : Type} (m : Name → β) (a : Name) (v : β) :
    @update Name (fun _ => β) (fun a b => propDecidable (a = b)) m a v = update m a v := by congr; exact Subsingleton.elim _ _
theorem unif_merge_high {γ : Type} (P : Place → Prop) (F : High → PMF γ) :
    ((unif High).bind fun w => (unif High).bind fun w' => F (merge P w w')) = (unif High).bind F := by
  have := unif_merge P F
  rwa [Subsingleton.elim (@Pi.instFintype Place (fun _ => ZMod 16) (fun a b => propDecidable (a = b)) _ _) inferInstance] at this
theorem eager_pure {x : Ask p} {s : Rest p × (Name → High)} {r : x.Reply} {t : Late p} (h : lateStep N key x (glue s).1 = pure (r, t)) :
    eager N ball key x s = .pure ((r, []), split (t, s.1.2.2.2)) := by
  simp only [eager, detached, h]
  simp only [Pure.pure, lawWith, PMF.pure_map]
  rfl
theorem eager_blind {x : Ask p} {s : Rest p × (Name → High)} (h : lateStep N key x (glue s).1 =
    (fun r => (r.1, { (glue s).1 with seen := r.2.1, arc := r.2.2 })) <$> sample (blind N key.pub x (s.1.2.1, s.2))) :
    eager N ball key x s = (blind N key.pub x (s.1.2.1, s.2)).map fun r => ((r.1, []), (s.1.1, r.2.1, s.1.2.2), r.2.2) := by
  simp only [eager, detached, h, lawWith_map, lawWith_sample, PMF.map_comp]
  rfl
/-- An allowed call of the blind vault, other than a rounding. -/
theorem blind_plain {k : Public} {x : Ask p} {s : Seen p} (hx : s.Allows N x) (h : ∀ a J υ v, x ≠ .round a J υ v) :
    blind N k x (s, m) = (s.reply k m (asked k s) x).map fun r => (r, s.note x r, m) := by
  cases x with
  | round a J υ v => exact absurd rfl (h a J υ v)
  | _ => simp only [blind, hx, if_true, pure_bind]; rfl
theorem eager_settle (hk : GoodKey key) (h : Sound N u) {a : Name} {msg : Bytes} (hx : u.seen.Allows N (.settle a msg)) :
    eager N ball key (.settle a msg) (rest ball u, m) = (unif High).bind fun w => (unif Out).map fun o =>
      let arc : High := fun i => if p.slot i ∈ u.seen.tops a then m a i else w i
      ((arc, [(msg, [(arc, o)])]), (u.valid, u.seen.note (.settle a msg) arc, update (u.chal ball) a (some (chalOf ball o)), u.count + 1),
        update m a arc) := by
  have hn : u.count < N.tries := h.count ▸ h.counted.lt (h.counted.settled.trans h.counted.turns) (h.counted.rounded a hx.1.1).1 hx.2.1
  have ha := allow_fill (fun i => p.slot i ∈ u.seen.tops a) (m a) hx.2.2 hn
  have e : unif Out = (unif (Fin 1 → Out)).map (Equiv.funUnique (Fin 1) Out) := (unif_map_equiv _).symm
  simp only [eager, detached, lateStep, glue, rest, hk, hx, and_self, if_true, lawWith_call_seq, detach]
  rw [e, if_pos (by exact ha)]
  refine ext_mean fun g => ?_
  simp only [mean_map, mean_bind, mean_bind', mean_map', mean_pure', mean_pure, lawWith_call_seq, detach, mean_lawWith_pure]
  rfl

theorem arcLaw_settled (h : Sound N u) {a : Name} (ha : a ∈ u.seen.settled) : arcLaw u a = .pure (u.arc a) := by
  rw [arcLaw, if_neg (h.counted.settled ha), funext (Lazy.fill_settled ha)]
  exact PMF.map_const _ _
/-- A call that changes neither roundings, shown places nor arcs keeps the distribution of each arc. -/
theorem arcLaw_congr {u u' : Lazy p} {b : Name} (h1 : u'.seen.turn b = u.seen.turn b) (h2 : b ∈ u'.seen.settled ↔ b ∈ u.seen.settled)
    (h3 : u'.seen.tops b = u.seen.tops b) (h4 : u'.arc b = u.arc b) : arcLaw u' b = arcLaw u b := by
  have : u'.fill b = u.fill b := funext fun w => funext fun i => by simp only [Lazy.fill, h2, h3, h4]
  simp only [arcLaw, h1, this, h4]

/-- An allowed call whose reply reads no arc. -/
theorem cell_idle {x : Ask p} (hx : u.seen.Allows N x) (hr : ∀ a J υ v, x ≠ .round a J υ v) (hl : lazy N ball key.pub x u = u.plain key.pub x)
    (he : ∀ m, lateStep N key x (glue (rest ball u, m)).1 = (fun r => (r.1, { (glue (rest ball u, m)).1 with seen := r.2.1, arc := r.2.2 })) <$>
      sample (blind N key.pub x (u.seen, m)))
    (hm : ∀ m, u.seen.reply key.pub m (asked key.pub u.seen) x = u.seen.reply key.pub u.arc (asked key.pub u.seen) x)
    (h1 : ∀ r, (u.seen.note x r).turn = u.seen.turn ∧ (u.seen.note x r).settled = u.seen.settled ∧ (u.seen.note x r).tops = u.seen.tops) :
    ∃ a f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw x u a f := by
  refine ⟨0, _, .idle 0 (fun m => ?_) fun r hr b => ?_⟩
  · rw [eager_blind (s := (rest ball u, m)) (he m), hl]
    simp only [rest]
    rw [blind_plain hx hr, hm, Lazy.plain, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    have : Lazy.chal ball { u with seen := u.seen.note x r } = u.chal ball := funext fun a => by simp only [Lazy.chal, (h1 r).2.1]
    simp only [comp_def, this]
  · rw [hl] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact arcLaw_congr (congrFun (h1 y).1 b) (by simp only [(h1 y).2.1]) (congrFun (h1 y).2.2 b) rfl

/-- An allowed call on a settled attempt whose reply reads its arc. -/
theorem cell_settled (h : Sound N u) {x : Ask p} {a : Name} (ha : a ∈ u.seen.settled) (hx : u.seen.Allows N x)
    (hr : ∀ a J υ v, x ≠ .round a J υ v) (hl : lazy N ball key.pub x u = u.plain key.pub x)
    (he : ∀ m, lateStep N key x (glue (rest ball u, m)).1 = (fun r => (r.1, { (glue (rest ball u, m)).1 with seen := r.2.1, arc := r.2.2 })) <$>
      sample (blind N key.pub x (u.seen, m)))
    (hm : ∀ m, u.seen.reply key.pub m (asked key.pub u.seen) x = u.seen.reply key.pub (fun _ => m a) (asked key.pub u.seen) x)
    (h1 : ∀ r, (u.seen.note x r).turn = u.seen.turn ∧ (u.seen.note x r).settled = u.seen.settled ∧ (u.seen.note x r).tops = u.seen.tops) :
    ∃ a f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw x u a f := by
  have same (r : x.Reply) (b : Name) : arcLaw { u with seen := u.seen.note x r } b = arcLaw u b :=
    arcLaw_congr (congrFun (h1 r).1 b) (by simp only [(h1 r).2.1]) (congrFun (h1 r).2.2 b) rfl
  have chal (r : x.Reply) : Lazy.chal ball { u with seen := u.seen.note x r } = u.chal ball :=
    funext fun a => by simp only [Lazy.chal, (h1 r).2.1]
  refine ⟨a, fun w => (u.seen.reply key.pub (fun _ => w) (asked key.pub u.seen) x).map fun r =>
    ((r, []), (u.valid, u.seen.note x r, u.chal ball, u.count), w), fun m => ?_, ?_, fun r hr b _ => ?_⟩
  · rw [eager_blind (s := (rest ball u, m)) (he m)]
    simp only [rest]
    rw [blind_plain hx hr, hm, PMF.map_comp, PMF.map_comp]
    simp only [comp_def, update_eq_self]
  · rw [hl, arcLaw_settled h ha, PMF.pure_bind, Lazy.plain, PMF.bind_map, hm u.arc]
    simp only [comp_def, same, arcLaw_settled h ha, PMF.pure_map, rest, chal]
    rfl
  · rw [hl] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact same y b

theorem note_truth (s : Seen p) (a : Name) (v : View) (r : Prop) : (s.note (.truth a v) r).turn = s.turn ∧
    (s.note (.truth a v) r).settled = s.settled ∧ (s.note (.truth a v) r).tops = s.tops := by
  simp only [Seen.note]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

theorem cell_round (hk : GoodKey key) (h : Sound N u) {a J υ v} (hx : u.seen.Allows N (.round a J υ v)) :
    ∃ b f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw (.round a J υ v) u b f := by
  have hl : lazy N ball key.pub (.round a J υ v) u = .pure (((), []), { u with seen := u.seen.note (.round a J υ v) () }) := by
    simp only [lazy, hx, if_true, Lazy.plain, Seen.reply]; exact PMF.pure_map _ _
  refine ⟨a, fun _ => (unif High).map fun w => (((), []), (u.valid, u.seen.note (.round a J υ v) (), u.chal ball, u.count), w),
    fun m => ?_, ?_, fun r hr b hb => ?_⟩
  · rw [eager_blind (s := (rest ball u, m)) (by simp only [lateStep, glue, rest, hk, hx, and_self, if_true])]
    simp only [rest, blind, hx, if_true, Seen.reply]
    refine ext_mean fun g => ?_
    simp only [mean_map, mean_bind', mean_map', mean_pure', update_same]
  · have hf := h.counted.fresh a hx.2.2.1
    have e : Lazy.fill { u with seen := u.seen.note (.round a J υ v) () } a = id :=
      funext fun w => funext fun i => if_neg (by simp [Seen.note, hf.1, hf.2.1])
    rw [PMF.bind_const, hl, PMF.pure_bind, arcLaw, if_neg (by simp [Seen.note]), e, PMF.map_id]
    rfl
  · rw [hl, PMF.mem_support_pure_iff] at hr
    subst hr
    exact arcLaw_congr (update_of_ne hb ..) Iff.rfl rfl rfl

theorem cell_top (hk : GoodKey key) {a slots} (hx : u.seen.Allows N (.top a slots)) :
    ∃ b f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw (.top a slots) u b f := by
  let next (w : High) : Lazy p :=
    { u with seen := u.seen.note (.top a slots) (onSlots slots (u.fill a w)), arc := update u.arc a (u.fill a w) }
  have hl : lazy N ball key.pub (.top a slots) u = (unif High).map fun w => ((onSlots slots (u.fill a w), []), next w) := by
    simp only [lazy, hx, if_true, next]
  let F (w : High) : (High × Writes) × Rest p × High :=
    ((onSlots slots w, []), (u.valid, u.seen.note (.top a slots) (0 : High), u.chal ball, u.count), w)
  refine ⟨a, fun w => .pure (F w), fun m => ?_, ?_, fun r hr b hb => ?_⟩
  · rw [eager_blind (s := (rest ball u, m)) (by simp only [lateStep, glue, rest, hk, hx, and_self, if_true])]
    simp only [rest]
    rw [blind_plain hx (by simp)]
    simp only [Seen.reply, Pure.pure, PMF.pure_map, update_eq_self, F]
    rfl
  · let P (i : Place) : Prop := a ∈ u.seen.settled ∨ p.slot i ∈ u.seen.tops a ∪ slots
    have e (w w' : High) : ((onSlots slots (u.fill a w), ([] : Writes)), rest ball (next w), (next w).fill a w') =
        F (u.fill a (merge P w w')) := by
      refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) (Prod.ext rfl (funext fun i => ?_))
      · by_cases hi : p.slot i ∈ slots <;> simp [F, onSlots, Lazy.fill, merge, P, hi]
      · by_cases h1 : a ∈ u.seen.settled <;> by_cases h2 : p.slot i ∈ u.seen.tops a <;> by_cases h3 : p.slot i ∈ slots <;>
          simp [F, next, Seen.note, Lazy.fill, merge, P, h1, h2, h3]
    have e' (w : High) : arcLaw (next w) a = (unif High).map ((next w).fill a) := if_neg hx.1
    rw [hl, arcLaw, if_neg hx.1, PMF.bind_map, PMF.bind_map]
    simp only [comp_def, e', PMF.map_comp, e]
    exact (unif_merge_high P fun w => .pure (F (u.fill a w))).symm
  · rw [hl] at hr
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact arcLaw_congr rfl Iff.rfl (update_of_ne hb ..) (update_of_ne hb ..)

theorem cell_settle (hk : GoodKey key) (h : Sound N u) {a msg} (hx : u.seen.Allows N (.settle a msg)) :
    ∃ b f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw (.settle a msg) u b f := by
  let next (w : High) (o : Out) : Lazy p :=
    { u with seen := u.seen.note (.settle a msg) (u.fill a w), arc := update u.arc a (u.fill a w), value := update u.value a o
             count := u.count + 1 }
  have hl : lazy N ball key.pub (.settle a msg) u =
      (unif High).bind fun w => (unif Out).map fun o => ((u.fill a w, [(msg, [(u.fill a w, o)])]), next w o) := by
    simp only [lazy, hx, if_true, next]
  let F (w : High) (o : Out) : (High × Writes) × Rest p × High := ((w, [(msg, [(w, o)])]),
    (u.valid, u.seen.note (.settle a msg) (0 : High), update (u.chal ball) a (some (chalOf ball o)), u.count + 1), w)
  refine ⟨a, fun c => (unif High).bind fun w => (unif Out).map (F fun i => if p.slot i ∈ u.seen.tops a then c i else w i),
    fun m => ?_, ?_, fun r hr b hb => ?_⟩
  · rw [eager_settle hk h hx]
    simp only [PMF.map_bind, PMF.map_comp, comp_def, update_same]
    rfl
  · have e (c w : High) : (fun i => if p.slot i ∈ u.seen.tops a then u.fill a c i else w i) = u.fill a w :=
      funext fun i => by by_cases h2 : p.slot i ∈ u.seen.tops a <;> simp [Lazy.fill, hx.2.1, h2]
    have e1 (w : High) (o : Out) : arcLaw (next w o) a = .pure (u.fill a w) := by
      have : (next w o).fill a = fun _ => u.fill a w := funext fun w' => (Lazy.fill_settled (u := next w o) (Set.mem_insert a _) w').trans (update_self ..)
      rw [arcLaw, if_neg (show ¬ (next w o).seen.turn a = none from hx.1.1), this]
      exact PMF.map_const _ _
    have e2 (w : High) (o : Out) : (next w o).chal ball = update (u.chal ball) a (some (chalOf ball o)) := funext fun b => by
      by_cases hb : b = a <;> simp [Lazy.chal, next, Seen.note, hb]
    rw [hl, arcLaw, if_neg hx.1.1, PMF.bind_map]
    simp only [comp_def, e, PMF.bind_const, PMF.bind_bind, PMF.bind_map, e1, PMF.pure_map, rest, e2]
    rfl
  · rw [hl] at hr
    obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact arcLaw_congr rfl (by simp [next, Seen.note, hb]) rfl (update_of_ne hb ..)

theorem cell_verdict (hk : GoodKey key) {a v} (hx : u.seen.Allows N (.verdict a v)) :
    ∃ b f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw (.verdict a v) u b f := by
  refine ⟨0, _, .idle 0 (fun m => ?_) fun r hr b => ?_⟩
  · by_cases hc : u.chal ball a = some v.chal
    · rw [eager_blind (s := (rest ball u, m)) (by simp only [lateStep, glue, rest, hk, hx, hc, and_self, if_true])]
      simp only [rest]
      rw [blind_plain hx (by simp)]
      simp only [lazy, hx, hc, if_true, PMF.map_comp]
      rfl
    · rw [eager_pure (s := (rest ball u, m)) (by simp only [lateStep, glue, rest, hk, hx, hc, and_self, if_true, if_false]; rfl)]
      simp only [lazy, hx, hc, if_true, if_false, PMF.pure_map]
      rfl
  · simp only [lazy, hx, if_true] at hr
    split_ifs at hr
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hr]

theorem cell (hk : GoodKey key) (x : Ask p) (u : Lazy p) (h : Sound N u) :
    ∃ a f, OneCell (lazy N ball key.pub) (eager N ball key) (rest ball) arcLaw x u a f := by
  by_cases hx : u.seen.Allows N x
  swap
  · refine ⟨0, _, .idle 0 (fun m => ?_) fun r hr b => ?_⟩
    · rw [eager_pure (s := (rest ball u, m)) (by simp only [lateStep, glue, rest, hx, and_false, if_false]; rfl)]
      simp only [lazy, hx, if_false, PMF.pure_map]
      rfl
    · simp only [lazy, hx, if_false, PMF.mem_support_pure_iff] at hr
      rw [hr]
  cases x with
  | key =>
    refine ⟨0, _, .idle 0 (fun m => ?_) fun r hr b => ?_⟩
    · rw [eager_pure (s := (rest ball u, m)) (by simp only [lateStep, glue, rest, hk, hx, and_self, if_true]; rfl)]
      simp only [lazy, hx, if_true, PMF.pure_map]
      rfl
    · simp only [lazy, hx, if_true, PMF.mem_support_pure_iff] at hr
      rw [hr]; rfl
  | round a J υ v => exact cell_round hk h hx
  | top a slots => exact cell_top hk hx
  | settle a msg => exact cell_settle hk h hx
  | verdict a v => exact cell_verdict hk hx
  | check a v =>
    exact cell_settled h hx.1 hx (by simp) (by simp only [lazy, hx, if_true])
      (fun m => by simp only [lateStep, glue, rest, hk, hx, and_self, if_true]) (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩
  | truth a v =>
    exact cell_settled h hx.1.1 hx (by simp) (by simp only [lazy, hx, if_true])
      (fun m => by simp only [lateStep, glue, rest, hk, hx, and_self, if_true]) (fun _ => rfl) (note_truth _ a v)
  | _ =>
    exact cell_idle hx (by simp) (by simp only [lazy, hx, if_true])
      (fun m => by simp only [lateStep, glue, rest, hk, hx, and_self, if_true]) (fun _ => rfl) fun _ => ⟨rfl, rfl, rfl⟩

theorem lateLazy : LateLazy := by
  intro p N ball key D hk
  have e := lawWith_abs (h := detached (late p N) (lateCaps N) ball key) split (h' := eager N ball key) (fun _ _ => rfl) D ({}, 0)
  have e' := lawWith_late_start (Sound N) Sound.keeps (cell (ball := ball) hk) D {} 0 Sound.start fun a => if_pos rfl
  have e0 : split (({}, 0) : Late p × ℕ) = (rest ball ({} : Lazy p), 0) :=
    Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun a => (if_neg (Set.notMem_empty a)).symm) rfl))) rfl
  rw [← e', ← e0, ← e, PMF.map_comp]
  rfl

end MoulinCores.Close
