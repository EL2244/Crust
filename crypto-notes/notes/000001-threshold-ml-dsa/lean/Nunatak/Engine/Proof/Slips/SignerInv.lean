import Nunatak.Engine.Proof.Slips.SignerHost
import Nunatak.Engine.Proof.Slips.SignerShape
/-! # What holds while no slip has come

The order of coins, levels and ends in a run; the notes of what a step reads; and the invariant of live states, which a
redraw and a step keep. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-! ## The history of a run -/
/-- The order of a run with `n` openings: it shows at most five coins, takes a level only after the coin before it, shows a
point only after the level that it closes, shows a coin only once all halves are known, and ends only after five levels. -/
structure Hist (n : ℕ) (st : RunState F M) : Prop where
  five : Inputs.coinsOut st ≤ 5
  lev : (Inputs.levelsIn st).length ≤ Inputs.coinsOut st
  lev' : Inputs.coinsOut st ≤ (Inputs.levelsIn st).length + 1
  full : 0 < Inputs.coinsOut st → (Inputs.halvesOf st true).length = n ∧ (Inputs.halvesOf st false).length = n
  fin : Ended st → (Inputs.levelsIn st).length = 5
theorem Hist.start {n : ℕ} {st : RunState F M} (h : st.theirs = []) (h' : Inputs.coinsOut st = 0) (h'' : ¬ Ended st) : Hist n st :=
  ⟨by omega, by simp [Inputs.levelsIn, h], by omega, by omega, fun e => absurd e h''⟩
/-- The count of coins of the other's proof that a run has read: those shown, and the last point at the test. -/
def stage (st : RunState F M) : ℕ := if (Inputs.levelsIn st).length = 5 then 6 else Inputs.coinsOut st
/-- The count after the run takes the body `b`. -/
def stageAfter (n : ℕ) (st : RunState F M) (b : Body F) : ℕ :=
  if (Inputs.levelsIn (addBody st b)).length = 5 then 6
  else Inputs.coinsOut st + if ¬ Ended st ∧ Shows n (addBody st b) then 1 else 0
theorem levelsIn_add (st : RunState F M) (b : Body F) : Inputs.levelsIn (addBody st b) = Inputs.levelsIn st ++ b.level.toList := by
  rcases h : b.level with _ | lv <;> simp [Inputs.levelsIn, h]
theorem halves_add (st : RunState F M) (b : Body F) : Inputs.halvesOf (addBody st b) false = Inputs.halvesOf st false ++ b.halves := by
  simp [Inputs.halvesOf]
section Took
variable {Wt : Wts F} {I : Inputs F M} {P : Part F M} {st st' : RunState F M} {b : Body F} (h : Took Wt I P st b st')
include h
theorem Took.levels : Inputs.levelsIn st' = Inputs.levelsIn (addBody st b) := by unfold Inputs.levelsIn; rw [h.theirs]
theorem Took.theirHalves : Inputs.halvesOf st' false = Inputs.halvesOf (addBody st b) false := by
  simp only [Inputs.halvesOf, Bool.false_eq_true, if_false, h.theirs]
theorem Took.stage : stage st' = stageAfter I.total st b := by rw [Signer.stage, stageAfter, h.levels, h.coins]
theorem Took.count : (Inputs.levelsIn (addBody st b)).length = (Inputs.levelsIn st).length ∨
    ((Inputs.levelsIn (addBody st b)).length = (Inputs.levelsIn st).length + 1 ∧ (Inputs.levelsIn st).length < 5 ∧
      (Inputs.levelsIn st).length + 1 ≤ Inputs.coinsOut st) := by
  rw [levelsIn_add]
  rcases e : b.level with _ | lv
  · simp
  · exact .inr ⟨by simp, (h.level lv e).1, (h.level lv e).2.1⟩
/-- Once a coin is shown, the halves stay as they are. -/
theorem Took.fixed (k : Hist I.total st) (pos : 0 < Inputs.coinsOut st) :
    Inputs.halvesOf st' true = Inputs.halvesOf st true ∧ Inputs.halvesOf st' false = Inputs.halvesOf st false := by
  obtain ⟨f₁, f₂⟩ := k.full pos
  have e : b.halves = [] := List.length_eq_zero_iff.1 (by have := h.room; omega)
  refine ⟨?_, by rw [h.theirHalves, halves_add, e, List.append_nil]⟩
  have e' : halvesNext I P (addBody st b) = [] := by
    rw [← List.length_eq_zero_iff, length_halvesNext, List.length_eq_zero_iff, openNext, List.filter_eq_nil_iff]
    intro o ho
    have := List.mem_range.1 ho
    have f : (Inputs.halvesOf (addBody st b) true).length = I.total := f₁
    simp only [decide_eq_true_eq]; omega
  rw [h.halves, e', ite_self, List.append_nil]
theorem Took.hist (k : Hist I.total st) : Hist I.total st' := by
  have c := h.count
  have k₁ := k.five; have k₂ := k.lev; have k₃ := k.lev'
  by_cases s : ¬ Ended st ∧ Shows I.total (addBody st b)
  · have e : Inputs.coinsOut st' = Inputs.coinsOut st + 1 := by rw [h.coins, if_pos s]
    obtain ⟨ne, s₁, s₂, s₃, s₄⟩ := s
    have s₃' : Inputs.coinsOut st < 5 := s₃
    have s₄' : Inputs.coinsOut st = 0 ∨ Inputs.coinsOut st ≤ (Inputs.levelsIn (addBody st b)).length := s₄
    refine ⟨by omega, by rw [h.levels]; omega, by rw [h.levels]; omega, fun _ => ⟨?_, by rw [h.theirHalves]; exact s₁⟩,
      fun e' => by rw [h.levels]; exact (h.fin e').resolve_left ne⟩
    rw [h.halves, if_neg ne, List.length_append, length_halvesNext]; exact s₂
  · have e : Inputs.coinsOut st' = Inputs.coinsOut st := by rw [h.coins, if_neg s]; rfl
    refine ⟨by omega, by rw [h.levels]; omega, by rw [h.levels]; omega, fun pos => ?_, fun e' => ?_⟩
    · obtain ⟨a₁, a₂⟩ := h.fixed k (e ▸ pos)
      rw [a₁, a₂]; exact k.full (e ▸ pos)
    · rw [h.levels]
      rcases h.fin e' with e'' | e''
      · have := k.fin e''; omega
      · exact e''
theorem Took.stage_le (k : Hist I.total st) : Signer.stage st ≤ stageAfter I.total st b := by
  have c := h.count
  have k₁ := k.five; have k₂ := k.lev
  unfold Signer.stage stageAfter
  split_ifs <;> omega
end Took

/-! ## The notes -/
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) {W : World}
/-- The counts of coins read after a step. -/
def gNext (x : FAsk F M W) (z : RState F M) (g : Sid → ℕ) : Sid → ℕ :=
  match watchedTake c z x with
  | some y => update g y.2.1 (max (g y.2.1) (stageAfter (totalOf y.1.plan) y.1.st y.2.2))
  | none => g
/-- The last name that the oracle gave. -/
def lastName (z : RState F M) : Sid := (z.names.getLast?.map (·.2)).getD 0
/-- The points at which a step may read the weights and which the adversary knows. -/
def openMarks (z z' : RState F M) : FAsk F M W → List F.E
  | .inl (.inr (.weights y)) => [y]
  | .inr (.deal rq _ _) => [knownAt c Fpr key rq (lastName z')]
  | .inr (.relay i) => ((z.runs[i]?.bind fun r => r.sid.bind fun sd => (relayed z r sd).map fun b =>
      [firstIn (addBody r.st b), ((Fpr (key (r.plan.roles (roleOf (1 - r.me)))) sd).coins (1 - r.me)).1])).getD []
  | _ => []
/-- The points at which a run that takes a body from a corrupt signer may read the weights. -/
def takeMarks (cn : CoinTab F) (z : RState F M) (x : FAsk F M W) : List F.E :=
  match watchedTake c z x with
  | some y => firstIn (addBody y.1.st y.2.2) ::
      if 1 ≤ stageAfter (totalOf y.1.plan) y.1.st y.2.2 then [(cn y.2.1 (1 - y.1.me)).1] else []
  | none => []
theorem le_gNext (x : FAsk F M W) (z : RState F M) (g : Sid → ℕ) (k : Sid) : g k ≤ gNext c x z g k := by
  unfold gNext
  rcases watchedTake c z x with _ | y
  · exact le_rfl
  · dsimp only
    by_cases e : k = y.2.1
    · rw [e, update_self]; exact le_max_left ..
    · rw [update_of_ne e]
theorem length_marks (cn : CoinTab F) (z z' : RState F M) (x : FAsk F M W) :
    (openMarks c Fpr key z z' x ++ takeMarks c cn z x).length ≤ x.isWeights.toNat + 2 * x.isRead.toNat := by
  rcases x with (y | y) | x
  · exact Nat.zero_le _
  · cases y <;> first | exact Nat.zero_le _ | exact le_rfl
  cases x with
  | deal rq t₁ t₂ => exact (by decide : 1 ≤ 2)
  | relay i =>
    show (Option.getD _ [] ++ []).length ≤ 2
    rw [List.append_nil]
    rcases z.runs[i]? with _ | r
    · exact Nat.zero_le _
    rcases hs : r.sid with _ | sd
    · simp [hs]
    simp only [Option.bind_some, hs]
    cases relayed z r sd <;> simp
  | body i b =>
    show (takeMarks c cn z _).length ≤ 2
    unfold takeMarks
    split
    · split_ifs <;> simp
    · exact Nat.zero_le _
  | _ => exact Nat.zero_le _

/-! ## The invariant -/
variable (A : Mat)
/-- What holds of a run on a live state. -/
structure RunOk (s : St F M) (r : Run F M) : Prop where
  sound : Sound c r
  ok : r.plan.Ok
  named : ∀ sd, r.sid = some sd → ∃ rq, r.request F M = some rq ∧ (rq, sd) ∈ s.z.names
  hist : Hist (totalOf r.plan) r.st
  pair : Watched c r → ∀ rq sd P, r.request F M = some rq → r.sid = some sd → r.st.part = some P →
    firstDealt s.z sd = some rq ∧ Inputs.otherFromPart P = truePair c Fpr key s.Θ A s.Wt rq sd
  stage : Watched c r → ∀ sd, r.sid = some sd → ¬ r.st.failed →
    s.g sd = stage r.st ∧ (1 ≤ stage r.st → ((s.Θ sd).coins (1 - r.me)).1 ∈ s.seen)
/-- **What holds on live states.** -/
structure Inv (s : St F M) : Prop where
  one : One s.z
  dealt : ∀ d ∈ s.z.dealt, (d.1, d.2.1) ∈ s.z.names ∧ ¬ c.At d.1.plan.roles 0 ∧
    Inputs.otherFromPart (outPart (proverOf c d.1.plan.roles) d.2.2) = truePair c Fpr key s.Θ A s.Wt d.1 d.2.1 +
      Inputs.otherFromPart (padPart d.1 d.2.1 (fam (viewOf c Fpr key s.Θ) d.1 d.2.1) (proverOf c d.1.plan.roles))
  own : (s.z.runs.map (·.own)).Nodup
  run : ∀ r ∈ s.z.runs, RunOk c Fpr key A s r
  ghost : ∀ k, s.g k ≠ 0 → ∃ r ∈ s.z.runs, Watched c r ∧ r.sid = some k
variable {c Fpr key A}
theorem Watched.prover (hc : c.active = true) {r : Run F M} (w : Watched c r) : 1 - r.me = proverOf c r.plan.roles :=
  (at_proverOf c hc (fun h => absurd (h.2.symm.trans w.2) (Fin.succ_ne_zero _).symm) _).1 w
theorem Inv.first {s : St F M} (h : Inv c Fpr key A s) {d} (hd : d ∈ s.z.dealt) : firstDealt s.z d.2.1 = some d.1 := by
  unfold firstDealt
  generalize e : List.find? _ s.z.dealt = o
  rcases o with _ | d'
  · simpa using List.find?_eq_none.1 e d hd
  · have k : d'.2.1 = d.2.1 := by simpa using List.find?_some e
    exact congrArg some (h.one _ (h.dealt d' (List.mem_of_find?_eq_some e)).1 _ (h.dealt d hd).1 k)
theorem own_of_request {r r' : Run F M} {rq : Request} (h : r.request F M = some rq) (h' : r'.request F M = some rq)
    (e : r.me = r'.me) : r.own = r'.own := by
  unfold Run.request at h h'
  obtain ⟨o, -, h⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨o', -, h'⟩ := Option.map_eq_some_iff.1 h'
  rw [← e] at h'
  split_ifs at h h' <;> subst h <;> simp_all
/-- Two runs with a corrupt other signer under one name have the same fresh bytes. -/
theorem own_of_watched (hc : c.active = true) {z : RState F M} (one : One z) {r r' : Run F M} {rq rq' : Request} {sd : Sid}
    (w : Watched c r) (w' : Watched c r') (hq : r.request F M = some rq) (hq' : r'.request F M = some rq')
    (n : (rq, sd) ∈ z.names) (n' : (rq', sd) ∈ z.names) : r.own = r'.own := by
  obtain rfl : rq = rq' := one _ n _ n' rfl
  refine own_of_request hq hq' ?_
  have e := w.prover hc
  have e' := w'.prover hc
  rw [← request_plan hq] at e
  rw [← request_plan hq', ← e] at e'
  exact (sub_right_injective e').symm

/-- **A redraw keeps the invariant.** -/
theorem Inv.reset (hc : c.active = true) {s : St F M} (h : Inv c Fpr key A s) (C : CoinTab F) (W : Wts F) (Y : Shifts F) :
    Inv c Fpr key A (reset c Fpr key A s C W Y) := by
  have tp : ∀ rq k, firstDealt s.z k = some rq → truePair c Fpr key (Signer.reset c Fpr key A s C W Y).Θ A
      (Signer.reset c Fpr key A s C W Y).Wt rq k = truePair c Fpr key s.Θ A s.Wt rq k + shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt
        (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y k := fun rq k e => by
    simp only [shiftFor, e, add_sub_cancel]
    exact truePair_pads ..
  refine ⟨h.one, fun d hd => ⟨(h.dealt d hd).1, (h.dealt d hd).2.1, ?_⟩, ?_, fun r' hr' => ?_, fun k e => ?_⟩
  · have hid : hiddenKey c (d.1.plan.roles (lacking (pieceOf (1 - proverOf c d.1.plan.roles)))) := by
      rw [lacking_pieceOf', ← at_iff hc, at_proverOf c hc (h.dealt d hd).2.1]
    have e : fam (viewOf c Fpr key (Signer.reset c Fpr key A s C W Y).Θ) d.1 d.2.1 (pieceOf (1 - proverOf c d.1.plan.roles)) d.2.1 =
        tweak (newCoins s.g s.Θ C d.2.1) (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C)
          (newWts s.seen s.Wt W) Y d.2.1)
          (fam (viewOf c Fpr key s.Θ) d.1 d.2.1 (pieceOf (1 - proverOf c d.1.plan.roles)) d.2.1) := by
      rw [fam_hidden c Fpr key _ hid, fam_hidden c Fpr key _ hid]; rfl
    rw [tp _ _ (h.first hd), (h.dealt d hd).2.2, padPart_tweak d.1 d.2.1 _ e, otherFromPart_fix]
    abel
  · have : (shiftZ c (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y) s.z).runs.map
        (·.own) = s.z.runs.map (·.own) := by rw [shiftZ, List.map_map]; rfl
    exact this ▸ h.own
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    have k := h.run r hr
    refine ⟨⟨k.sound.1, fun o => ⟨(k.sound.2.1 o).1, congrArg (Option.map _) (k.sound.2.1 o).2⟩,
      fun p => k.sound.2.2 (Option.map_eq_none_iff.1 p)⟩, k.ok, k.named, ⟨k.hist.five, k.hist.lev, k.hist.lev', k.hist.full, k.hist.fin⟩,
      fun w rq sd P' hq hs hp => ?_, fun w sd hs hl => ⟨(k.stage w sd hs hl).1, fun p => ?_⟩⟩
    · obtain ⟨P, hp', rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨f, e⟩ := k.pair w rq sd P hq hs hp'
      refine ⟨f, ?_⟩
      have hs' : r.sid = some sd := hs
      rw [tp _ _ f, shiftPart, otherFromPart_fix, e, shiftOf, if_pos (show Watched c r from w), hs']; rfl
    · have e : 1 ≤ s.g sd := (k.stage w sd hs hl).1 ▸ p
      have := (k.stage w sd hs hl).2 p
      show (keepCoins (s.g sd) _ _).1 ∈ s.seen
      rwa [keepCoins, if_pos e]
  · obtain ⟨r, hr, w, hs⟩ := h.ghost k e
    exact ⟨_, List.mem_map_of_mem hr, w, hs⟩

/-! ## A step keeps the invariant -/
theorem mem_set_cases {l : List (Run F M)} (nd : (l.map (·.own)).Nodup) {i : ℕ} {r r' r'' : Run F M} (hr : l[i]? = some r)
    (h : r'' ∈ l.set i r') : r'' = r' ∨ (r'' ∈ l ∧ r''.own ≠ r.own) := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
  rw [List.length_set] at hj
  by_cases e : i = j
  · exact .inl (by simp [e])
  · refine .inr ?_
    rw [List.getElem_set_ne e]
    refine ⟨List.getElem_mem _, fun e' => e ?_⟩
    exact ((List.Nodup.getElem_inj_iff nd (i := j) (j := i) (hi := by simpa using hj) (hj := by simpa using hi)).1
      (by simpa using e')).symm
theorem mem_set_of {l : List (Run F M)} {i : ℕ} {r r' r₀ : Run F M} (hr : l[i]? = some r) (h : r₀ ∈ l) :
    r₀ = r ∨ r₀ ∈ l.set i r' := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
  by_cases e : i = j
  · exact .inl (by simp [e])
  · exact .inr (List.mem_iff_getElem.2 ⟨j, by simpa using hj, List.getElem_set_ne e _⟩)
theorem mem_set_self {l : List (Run F M)} {i : ℕ} {r r' : Run F M} (hr : l[i]? = some r) : r' ∈ l.set i r' :=
  List.mem_set (List.getElem?_eq_some_iff.1 hr).1 r'
theorem own_set {l : List (Run F M)} {i : ℕ} {r r' : Run F M} (hr : l[i]? = some r) (e : r'.own = r.own) :
    (l.set i r').map (·.own) = l.map (·.own) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hr
  rw [List.map_set, e, ← List.map_set, List.set_getElem_self]
theorem firstDealt_append {z z' : RState F M} {l} (e : z'.dealt = z.dealt ++ l) {k : Sid} {rq : Request}
    (h : firstDealt z k = some rq) : firstDealt z' k = some rq := by
  unfold firstDealt at h ⊢
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [e, List.find?_append, hd]; rfl

section Step
variable {s s' : St F M} (hΘ : s'.Θ = s.Θ) (hW : s'.Wt = s.Wt) (hs : ∀ y ∈ s.seen, y ∈ s'.seen) {q : Prop} (hb : Base q s.z s'.z)
  {l : List (Request × Sid × (PartOne F M × B32) × (PartTwo F M × B32))} (hd : s'.z.dealt = s.z.dealt ++ l)
include hΘ hW hs hb hd
/-- A run that the step leaves as it was. -/
theorem RunOk.frame {r : Run F M} (k : RunOk c Fpr key A s r) (hg : Watched c r → ∀ sd, r.sid = some sd → s'.g sd = s.g sd) :
    RunOk c Fpr key A s' r :=
  ⟨k.sound, k.ok, fun sd e => let ⟨rq, h₁, h₂⟩ := k.named sd e; ⟨rq, h₁, hb.names _ h₂⟩, k.hist,
    fun w rq sd P h₁ h₂ h₃ => ⟨firstDealt_append hd (k.pair w rq sd P h₁ h₂ h₃).1, by rw [hΘ, hW]; exact (k.pair w rq sd P h₁ h₂ h₃).2⟩,
    fun w sd h₁ h₂ => ⟨(hg w sd h₁).trans (k.stage w sd h₁ h₂).1, fun p => by rw [hΘ]; exact hs _ ((k.stage w sd h₁ h₂).2 p)⟩⟩
end Step

section Keep
variable {s s' : St F M} (h : Inv c Fpr key A s) (hΘ : s'.Θ = s.Θ) (hW : s'.Wt = s.Wt) (hs : ∀ y ∈ s.seen, y ∈ s'.seen) {q : Prop}
  (hb : Base q s.z s'.z) (live : s'.z.slips = [])
include h hΘ hW hs hb live
/-- A step that replaces one run. -/
theorem Inv.set (hc : c.active = true) (hd : s'.z.dealt = s.z.dealt) {i : ℕ} {r r' : Run F M} (hr : s.z.runs[i]? = some r)
    (e : s'.z.runs = s.z.runs.set i r') (own : r'.own = r.own) (w : Watched c r → Watched c r')
    (sid : ∀ k, r.sid = some k → r'.sid = some k) (hg : ∀ k, s'.g k = s.g k ∨ (Watched c r ∧ r.sid = some k))
    (ok : RunOk c Fpr key A s' r') : Inv c Fpr key A s' := by
  refine ⟨hb.one live h.one, fun d m => ?_, by rw [e, own_set hr own]; exact h.own, fun r'' m => ?_, fun k ne => ?_⟩
  · rw [hd] at m
    rw [hΘ, hW]
    exact ⟨hb.names _ (h.dealt d m).1, (h.dealt d m).2⟩
  · rw [e] at m
    rcases mem_set_cases h.own hr m with rfl | ⟨m, ne⟩
    · exact ok
    refine (h.run _ m).frame hΘ hW hs hb (l := []) (by rw [hd, List.append_nil]) fun w'' sd hs'' => (hg sd).resolve_right ?_
    rintro ⟨w₀, hs₀⟩
    obtain ⟨rq, q₁, n₁⟩ := (h.run _ m).named sd hs''
    obtain ⟨rq', q₂, n₂⟩ := (h.run _ (List.mem_of_getElem? hr)).named sd hs₀
    exact ne (own_of_watched hc h.one w'' w₀ q₁ q₂ n₁ n₂)
  · rw [e]
    rcases hg k with e' | ⟨w₀, hs₀⟩
    · obtain ⟨r₀, m, w₀, hs₀⟩ := h.ghost k (e' ▸ ne)
      rcases mem_set_of (r' := r') hr m with rfl | m
      · exact ⟨r', mem_set_self hr, w w₀, sid k hs₀⟩
      · exact ⟨r₀, m, w₀, hs₀⟩
    · exact ⟨r', mem_set_self hr, w w₀, sid k hs₀⟩
omit hΘ hW hs in
/-- A name that a run takes has had no coin read. -/
theorem Inv.fresh (hc : c.active = true) {r : Run F M} (w : Watched c r) {rq : Request} {sd : Sid} (hq : r.request F M = some rq)
    (n : (rq, sd) ∈ s'.z.names) (new : ∀ r' ∈ s.z.runs, r'.sid = some sd → r'.own ≠ r.own) : s.g sd = 0 := by
  by_contra ne
  obtain ⟨r₀, m, w₀, hs₀⟩ := h.ghost sd ne
  obtain ⟨rq₀, q₀, n₀⟩ := (h.run _ m).named sd hs₀
  exact new r₀ m hs₀ (own_of_watched hc (hb.one live h.one) w₀ w q₀ hq (hb.names _ n₀) n)
end Keep

theorem stage_empty {st : RunState F M} (h : st.theirs = []) (h' : Inputs.coinsOut st = 0) : stage st = 0 := by
  simp [stage, Inputs.levelsIn, h, h']
/-- **A step keeps the invariant** on live results. -/
theorem Inv.step (hc : c.active = true) {s s' : St F M} (h : Inv c Fpr key A s) {x : FAsk F M W}
    (sh : Shape c A (viewOf c Fpr key s.Θ) s.Wt x s.z s'.z) (hΘ : s'.Θ = s.Θ) (hW : s'.Wt = s.Wt) (hg : s'.g = gNext c x s.z s.g)
    (hs : ∀ y, y ∈ s.seen ∨ y ∈ takeMarks c (fun k => (s.Θ k).coins) s.z x → y ∈ s'.seen) (live : s'.z.slips = []) :
    Inv c Fpr key A s' := by
  have hs' : ∀ y ∈ s.seen, y ∈ s'.seen := fun y e => hs y (.inl e)
  have still : watchedTake c s.z x = none → s'.g = s.g := fun w => by rw [hg, gNext, w]
  have dealt : ∀ {q}, Base q s.z s'.z → ∀ d ∈ s.z.dealt, (d.1, d.2.1) ∈ s'.z.names ∧ ¬ c.At d.1.plan.roles 0 ∧
      Inputs.otherFromPart (outPart (proverOf c d.1.plan.roles) d.2.2) = truePair c Fpr key s'.Θ A s'.Wt d.1 d.2.1 +
        Inputs.otherFromPart (padPart d.1 d.2.1 (fam (viewOf c Fpr key s'.Θ) d.1 d.2.1) (proverOf c d.1.plan.roles)) :=
    fun hb d m => by rw [hΘ, hW]; exact ⟨hb.names _ (h.dealt d m).1, (h.dealt d m).2⟩
  cases sh with
  | idle k w =>
    refine ⟨k.one live h.one, fun d m => dealt k.toBase d (k.dealt ▸ m), k.runs ▸ h.own, fun r m => ?_, fun n e => ?_⟩
    · exact (h.run r (k.runs ▸ m)).frame hΘ hW hs' k.toBase (l := []) (by rw [k.dealt, List.append_nil]) fun _ _ _ => by rw [still w]
    · rw [k.runs]; exact h.ghost n (still w ▸ e)
  | add r k d e m st hh ok new o nm w =>
    refine ⟨k.one live h.one, fun d' m => dealt k d' (d ▸ m), ?_, fun r' m => ?_, fun n ne => ?_⟩
    · rw [e, List.map_append, List.nodup_append]
      refine ⟨h.own, by simp, fun a ha b hb => ?_⟩
      obtain ⟨r', m, rfl⟩ := List.mem_map.1 ha
      obtain rfl : b = r.own := by simpa using hb
      exact new live r' m
    · rw [e] at m
      rcases List.mem_append.1 m with m | m
      · exact (h.run r' m).frame hΘ hW hs' k (l := []) (by rw [d, List.append_nil]) fun _ _ _ => by rw [still w]
      obtain rfl := List.mem_singleton.1 m
      have s₀ : stage r'.st = 0 := by rw [st]; rfl
      refine ⟨⟨hh, fun e => ⟨o e, by rw [st]⟩, fun _ => by rw [st]; exact ⟨rfl, rfl⟩⟩, ok, nm,
        by rw [st]; exact .start rfl rfl (by simp [Ended]), fun _ _ _ _ _ _ e => by simp [st] at e,
        fun wt sd e _ => ⟨?_, fun p => by omega⟩⟩
      obtain ⟨rq, hq, n⟩ := nm sd e
      rw [still w, s₀]
      exact h.fresh k live hc wt hq n fun r₀ m _ => new live r₀ m
    · obtain ⟨r₀, m, k'⟩ := h.ghost n (still w ▸ ne)
      exact ⟨r₀, by rw [e]; exact List.mem_append_left _ m, k'⟩
  | adopt i r n sd k d hr o e nm w =>
    have m := List.mem_of_getElem? hr
    have r₀ := h.run r m
    obtain ⟨hsid, hp⟩ := r₀.sound.2.1 o
    obtain ⟨b₁, b₂⟩ := r₀.sound.2.2 hp
    refine h.set hΘ hW hs' k live hc d hr e rfl id (fun _ e => by simp [hsid] at e) (fun _ => .inl (by rw [still w]))
      ⟨⟨r₀.sound.1, fun e => by simp at e, r₀.sound.2.2⟩, r₀.ok, fun sd' e => ?_, r₀.hist, fun _ _ _ _ _ _ e => by simp [hp] at e,
        fun wt sd' e _ => ?_⟩
    · obtain rfl := Option.some.inj e; exact nm
    · obtain rfl := Option.some.inj e
      have s₀ : stage r.st = 0 := stage_empty b₂ (by simp [Inputs.coinsOut, b₁])
      obtain ⟨rq, hq, n'⟩ := nm
      refine ⟨?_, fun p => by change 1 ≤ stage r.st at p; omega⟩
      rw [still w]
      refine (h.fresh k live hc wt hq n' fun r₁ m₁ e₁ e₂ => ?_).trans s₀.symm
      obtain rfl := List.inj_on_of_nodup_map h.own m₁ m e₂
      simp [hsid] at e₁
  | deal rq sd out k e d nm hd sum m =>
    obtain ⟨t₁, t₂, rfl⟩ := m
    refine ⟨k.one live h.one, fun d' m => ?_, e ▸ h.own, fun r m => ?_, fun n ne => ?_⟩
    · rw [d] at m
      rcases List.mem_append.1 m with m | m
      · exact dealt k d' m
      · obtain rfl := List.mem_singleton.1 m
        rw [hΘ, hW]; exact ⟨nm, hd, sum _⟩
    · exact (h.run r (e ▸ m)).frame hΘ hW hs' k d fun _ _ _ => by rw [still rfl]
    · rw [e]; exact h.ghost n (still rfl ▸ ne)
  | fail i r k d hr e w =>
    have r₀ := (h.run r (List.mem_of_getElem? hr)).frame hΘ hW hs' k (l := []) (by rw [d, List.append_nil]) fun _ _ _ => by rw [still w]
    exact h.set hΘ hW hs' k live hc d hr e rfl id (fun _ => id) (fun _ => .inl (by rw [still w]))
      ⟨r₀.sound, r₀.ok, r₀.named, ⟨r₀.hist.five, r₀.hist.lev, r₀.hist.lev', r₀.hist.full, r₀.hist.fin⟩, r₀.pair,
        fun _ _ _ e => absurd rfl e⟩
  | part i r rq sd P st gs k d hr hq hsd hp e hst given w =>
    have r₀ := (h.run r (List.mem_of_getElem? hr)).frame hΘ hW hs' k (l := []) (by rw [d, List.append_nil]) fun _ _ _ => by rw [still w]
    obtain ⟨b₁, b₂⟩ := r₀.sound.2.2 hp
    refine h.set hΘ hW hs' k live hc d hr e rfl id (fun _ => id) (fun _ => .inl (by rw [still w]))
      ⟨⟨r₀.sound.1, fun o => ?_, fun p => ?_⟩, r₀.ok, r₀.named, .start hst.1 hst.2.2.2.1 hst.2.2.2.2,
        fun wt rq' sd' P' h₁ h₂ h₃ => ?_, fun wt sd' h₁ h₂ => ?_⟩
    · have := (r₀.sound.2.1 o).1; simp [hsd] at this
    · have : st.part = none := p; simp [hst.2.1] at this
    · obtain rfl := Option.some.inj (hq.symm.trans h₁)
      obtain rfl := Option.some.inj (hsd.symm.trans h₂)
      obtain rfl := Option.some.inj (hst.2.1.symm.trans h₃)
      obtain ⟨d', m, rfl, rfl, e'⟩ := given live wt
      have pr := Watched.prover hc (r := r) wt
      rw [← request_plan hq] at pr
      refine ⟨firstDealt_append (l := []) (by rw [d, List.append_nil]) (h.first m), ?_⟩
      rw [e', pr, (h.dealt d' m).2.2, add_sub_cancel_right, hΘ, hW]
    · have s₀ : stage r.st = 0 := stage_empty b₂ (by simp [Inputs.coinsOut, b₁])
      have s₁ : stage st = 0 := stage_empty hst.1 hst.2.2.2.1
      have := (r₀.stage wt sd' h₁ (hst.2.2.1 ▸ h₂)).1
      exact ⟨by rw [this, s₀]; exact s₁.symm, fun p => by change 1 ≤ stage st at p; omega⟩
  | take i r rq sd P b st k d hr hq hsd hp hl e hst w =>
    have m := List.mem_of_getElem? hr
    have r₀ := h.run r m
    have g' : ∀ n, s'.g n = s.g n ∨ (Watched c r ∧ r.sid = some n) := fun n => by
      rw [hg, gNext, w]
      by_cases wt : Watched c r
      · rw [if_pos wt]
        by_cases e' : n = sd
        · exact .inr ⟨wt, e' ▸ hsd⟩
        · exact .inl (update_of_ne e' ..)
      · rw [if_neg wt]; exact .inl rfl
    have part : st.part = some P := by
      rcases hst with rfl | t
      · exact hp
      · exact t.part.trans hp
    refine h.set hΘ hW hs' k live hc d hr e rfl id (fun _ => id) g'
      ⟨⟨r₀.sound.1, fun o => ?_, fun p => ?_⟩, r₀.ok, fun sd' e' => ?_, ?_, fun wt rq' sd' P' h₁ h₂ h₃ => ?_, fun wt sd' h₁ h₂ => ?_⟩
    · have := (r₀.sound.2.1 o).1; simp [hsd] at this
    · have : st.part = none := p; simp [part] at this
    · obtain ⟨rq', h₁, h₂⟩ := r₀.named sd' e'
      exact ⟨rq', h₁, k.names _ h₂⟩
    · rcases hst with rfl | t
      · exact ⟨r₀.hist.five, r₀.hist.lev, r₀.hist.lev', r₀.hist.full, r₀.hist.fin⟩
      · have := t.hist (by rw [total_inputs hq]; exact r₀.hist)
        rwa [total_inputs hq] at this
    · obtain rfl := Option.some.inj (part.symm.trans h₃)
      obtain ⟨f, e'⟩ := r₀.pair wt rq' sd' P h₁ h₂ hp
      exact ⟨firstDealt_append (l := []) (by rw [d, List.append_nil]) f, by rw [hΘ, hW]; exact e'⟩
    · obtain rfl := Option.some.inj (hsd.symm.trans h₁)
      have wt' : Watched c r := wt
      rcases hst with rfl | t
      · exact absurd rfl h₂
      have le := t.stage_le (by rw [total_inputs hq]; exact r₀.hist)
      have es := t.stage
      rw [total_inputs hq] at le es
      refine ⟨?_, fun p => hs _ (.inr ?_)⟩
      · rw [hg, gNext, w, if_pos wt']
        dsimp only
        rw [update_self, (r₀.stage wt' sd hsd hl.1).1, max_eq_right le]; exact es.symm
      · rw [takeMarks, w, if_pos wt']
        dsimp only
        rw [if_pos (es ▸ p), hΘ]
        simp [ran]
end Nunatak.Engine.Slips.Signer
