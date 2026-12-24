import Seed.Statement.PhaseReal

/-! # A round reads Encaps only at the ciphertexts of the dealings that it makes or makes again -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Twins
open Classical Finset _root_.Seed.Phase

variable {F : Type} [Field F] {τ : Types}
/-- The plan with another Encaps. -/
def rekem (q : Plan F τ) (en : τ.EK → τ.Cn → τ.Ct × τ.Key) : Plan F τ :=
  { q with kem := ⟨q.kem.keygen, en, q.kem.decaps⟩ }
variable (q : Plan F τ) (en en' : τ.EK → τ.Cn → τ.Ct × τ.Key) (H : Tables F τ)
/-- The two give dealer i's seed s the same ciphertexts and keys. -/
def Agree (fr : Frame F τ) (i : F) (s : τ.Bs) : Prop :=
  ∀ j, ∀ ek ∈ fr.joins j, en' ek (H.coins (fr.run q) i s j) = en ek (H.coins (fr.run q) i s j)

variable {q en en' H} {fr : Frame F τ} {i : F} {s : τ.Bs}
theorem Agree.capsule (h : Agree q en en' H fr i s) : capsule (rekem q en') H fr i s = capsule (rekem q en) H fr i s :=
  funext fun j => by
    unfold _root_.Seed.Phase.capsule
    rcases e : fr.joins j with _ | ek
    · rfl
    · exact congrArg some (h j ek e)
theorem Agree.streamTo (h : Agree q en en' H fr i s) :
    streamTo (rekem q en') H fr i s = streamTo (rekem q en) H fr i s := by
  funext κ j; unfold _root_.Seed.Phase.streamTo; rw [h.capsule]; rfl
theorem Agree.sharing (h : Agree q en en' H fr i s) : sharing (rekem q en') H fr i s = sharing (rekem q en) H fr i s := by
  funext κ x; unfold _root_.Seed.Phase.sharing; rw [h.streamTo]; rfl
theorem Agree.parts (h : Agree q en en' H fr i s) : parts (rekem q en') H fr i s = parts (rekem q en) H fr i s := by
  funext j; unfold _root_.Seed.Phase.parts; rw [h.capsule, h.sharing, h.streamTo]; rfl
theorem Agree.dealing (h : Agree q en en' H fr i s) : dealing (rekem q en') H fr i s = dealing (rekem q en) H fr i s := by
  unfold _root_.Seed.Phase.dealing; rw [h.parts, h.sharing]; rfl

variable {e : Env F τ} {m : Member F τ} {sd : F → Option τ.Bs}
theorem frame_rekem (en) : frameOf (rekem q en) m = frameOf q m := rfl
theorem checked_rekem (en en') : checked (rekem q en') H = checked (rekem q en) H := rfl
section Replay
variable (h : ∀ i, ∀ s ∈ sd i, Agree q en en' H (frameOf q m) i s)
include h
theorem trueDeal_eq : trueDeal (rekem q en') H m sd = trueDeal (rekem q en) H m sd := funext fun i => by
  unfold trueDeal
  rcases e : sd i with _ | s
  · rfl
  · exact congrArg some (h i s e).dealing
theorem trueShare_eq : trueShare (rekem q en') H m sd = trueShare (rekem q en) H m sd := by
  funext j i
  unfold trueShare
  rcases e : sd i with _ | s
  · simp only [Option.bind_none]
  · have a := h i s e
    simp only [Option.bind_some]
    rw [frame_rekem en', frame_rekem en, a.sharing, a.parts, a.dealing, checked_rekem en en']
theorem trueSlices_eq : trueSlices (rekem q en') H m sd = trueSlices (rekem q en) H m sd := by
  funext j; unfold trueSlices; rw [trueShare_eq h]; rfl
theorem replay_eq (two) : replay (rekem q en') H m sd two = replay (rekem q en) H m sd two := by
  unfold replay statements results trueRead trueId
  rw [trueDeal_eq h, trueShare_eq h, trueSlices_eq h]; rfl
end Replay

variable {x : Inbox F τ}
theorem frame_note (c s) : frameOf q (note q m x c s) = frameOf q m := rfl

/-- The dealings whose ciphertexts a round on the delivery x reads. -/
def Reads (q : Plan F τ) (e : Env F τ) (m : Member F τ) (x : Inbox F τ) (fr : Frame F τ) (i : F) (s : τ.Bs) : Prop :=
  (m.last = some .join ∧ fr = frameOf q { m with joins := some (joinsIn q m (view q m x).1) } ∧ i = e.me ∧
    s = seedOf q e m) ∨
  (m.last = some .deal ∧ fr = frameOf q m ∧ i = e.me ∧ s = seedOf q e m) ∨
  (m.last = some .reveal ∧ fr = frameOf q (catchUp q m x) ∧ seedsIn q m (view q m x).1 i = some s)

theorem round_eq (h : ∀ fr i s, Reads q e m x fr i s → Agree q en en' H fr i s) :
    _root_.Seed.Phase.round (rekem q en') H e m x = _root_.Seed.Phase.round (rekem q en) H e m x := by
  unfold _root_.Seed.Phase.round
  rcases hl : m.last with _ | s
  · rfl
  cases s
  case join =>
    have a := h _ _ _ (.inl ⟨hl, rfl, rfl, rfl⟩)
    refine if_congr Iff.rfl rfl ?_
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
    exact congrArg₂ (fun d p => post (rekem q en) _ .deal (.deal d) p) a.dealing a.parts
  case deal =>
    have a := h _ _ _ (.inr (.inl ⟨hl, rfl, rfl, rfl⟩))
    have r : receive (rekem q en') H e (note q m x (context q m .deal) .deal) (view q m x).1 =
        receive (rekem q en) H e (note q m x (context q m .deal) .deal) (view q m x).1 := by
      funext i
      unfold receive
      refine if_congr Iff.rfl rfl ?_
      split
      · refine ite_congr rfl (fun k => ?_) fun _ => rfl
        subst k
        exact congrArg (fun y => some (_, some fun κ => (y κ e.me).1, true)) a.sharing
      · rfl
    refine if_congr Iff.rfl rfl ?_
    show state (rekem q en') H e (note q m x (context q m .deal) .deal) (view q m x).1 =
      state (rekem q en) H e (note q m x (context q m .deal) .deal) (view q m x).1
    unfold state
    rw [r]; rfl
  case reveal =>
    refine if_congr Iff.rfl rfl ?_
    show blame (rekem q en') H m x = blame (rekem q en) H m x
    have r := fun two => replay_eq (m := catchUp q m x) (fun i s k => h _ i s (.inr (.inr ⟨hl, rfl, k⟩))) two
    unfold blame
    exact congrArg (fun y : Found F => if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause (catchUp q m x) else
      some ({ batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) }, none))
      (r _)
  all_goals rfl

/-! ## The joins that a member holds, and the parts that it makes -/

theorem follow_keeps {y m' o} (h : follow q e m y = some (m', o)) : m'.joins = m.joins ∧ ∀ u ∈ o, u.2.2.1 = fun _ => none := by
  unfold follow reveal at h
  split at h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, fun u k => Option.some.inj k ▸ rfl⟩
  split at h
  · split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exacts [⟨rfl, fun u k => Option.some.inj k ▸ rfl⟩, ⟨rfl, nofun⟩]
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact ⟨rfl, nofun⟩

theorem late_joins (c s) : (late q m x c s).joins = m.joins := by unfold late; split <;> rfl
theorem late_active (c s) : active q (late q m x c s) = active q m := by unfold late; split <;> rfl
theorem late_name (c s) : nameOf q (late q m x c s) = nameOf q m := by unfold late; split <;> rfl
theorem view_join : (view q m x).1 .join = (under x (.name (nameOf q m))).1 .join := rfl
/-- The joins after the late posts are those held, or those of the delivery. -/
theorem catchUp_joins : (catchUp q m x).joins = m.joins ∨ (catchUp q m x).joins = some (joinsIn q m (view q m x).1) := by
  have J : joinsIn q (note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide)
      (under x (.name (nameOf q (note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide)))).1 =
      joinsIn q m (view q m x).1 := by
    funext j
    unfold joinsIn
    rw [show active q (note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide) = active q m from
      late_active .., show nameOf q (note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide) =
      nameOf q m from late_name ..]
    rfl
  unfold catchUp
  dsimp only
  split
  · exact .inl (late_joins ..)
  · rw [J]
    show (late q _ x _ .spread).joins = _ ∨ (late q _ x _ .spread).joins = _
    rw [late_joins, late_joins, late_joins]
    show ((late q m x _ .join).joins <|> _) = _ ∨ ((late q m x _ .join).joins <|> _) = _
    rw [late_joins]
    cases m.joins
    exacts [.inr rfl, .inl rfl]

/-- A round keeps the joins, takes those of the delivery or drops them, and makes parts only as it deals. -/
theorem round_keeps {m' o} (h : _root_.Seed.Phase.round q H e m x = some (m', o)) :
    (m'.joins = m.joins ∨ m'.joins = some (joinsIn q m (view q m x).1) ∨ m'.joins = none) ∧
    ∀ u ∈ o, u.2.2.1 = (fun _ => none) ∨ (m.last = some .join ∧
      u.2.2.1 = parts q H (frameOf q { m with joins := some (joinsIn q m (view q m x).1) }) e.me (seedOf q e m)) := by
  have P : ∀ {n : Member F τ} {s b sl}, n.joins = m.joins → post q n s b (fun _ => none) sl = some (m', o) →
      (m'.joins = m.joins ∨ m'.joins = some (joinsIn q m (view q m x).1) ∨ m'.joins = none) ∧
      ∀ u ∈ o, u.2.2.1 = (fun _ => none) ∨ (m.last = some .join ∧
        u.2.2.1 = parts q H (frameOf q { m with joins := some (joinsIn q m (view q m x).1) }) e.me (seedOf q e m)) :=
    fun k h => by
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨.inl k, fun u k => .inl (Option.some.inj k ▸ rfl)⟩
  have Q : ∀ {n : Member F τ} {y}, n.joins = m.joins → follow q e n y = some (m', o) →
      (m'.joins = m.joins ∨ m'.joins = some (joinsIn q m (view q m x).1) ∨ m'.joins = none) ∧
      ∀ u ∈ o, u.2.2.1 = (fun _ => none) ∨ (m.last = some .join ∧
        u.2.2.1 = parts q H (frameOf q { m with joins := some (joinsIn q m (view q m x).1) }) e.me (seedOf q e m)) :=
    fun k h => ⟨.inl ((follow_keeps h).1.trans k), fun u w => .inl ((follow_keeps h).2 u w)⟩
  unfold _root_.Seed.Phase.round at h
  rcases hl : m.last with _ | s <;> rw [hl] at h <;> rw [← hl]
  · unfold join at h
    try dsimp only at h
    split at h
    exacts [P (by rfl) h, nomatch h]
  dsimp only at h
  by_cases k : ¬ q.timely ∧ s.early ∧ Lacking q e (if s.noted then note q m x (context q m s) s else m) (view q m x).1 s
  · rw [if_pos k] at h
    exact Q (by split <;> rfl) h
  rw [if_neg k] at h
  clear k
  cases s <;> simp only [Step.noted, if_true, Bool.false_eq_true, if_false] at h
  case join =>
    unfold deal at h
    try dsimp only at h
    split at h
    · exact P (by rfl) h
    split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact ⟨.inl rfl, nofun⟩
    · exact ⟨.inr (.inl rfl), fun u k => .inr ⟨hl, Option.some.inj k ▸ rfl⟩⟩
  case deal => exact P (by rfl) h
  case state =>
    unfold spread at h
    try dsimp only at h
    split at h <;> exact P (by rfl) h
  case spread => exact P (by rfl) h
  case gather =>
    unfold _root_.Seed.Phase.decide at h
    try dsimp only at h
    split at h
    · exact P (by rfl) h
    split at h
    exacts [Q (by rfl) h, P (by rfl) h]
  case decide => exact Q (by rfl) h
  case reveal =>
    unfold blame at h
    try dsimp only at h
    split at h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    · exact ⟨catchUp_joins.imp_right .inl, nofun⟩
    · exact ⟨.inr (.inr rfl), nofun⟩
  case digits =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact P (by rfl) h
  case spreadKeys =>
    unfold gatherKeys at h
    try dsimp only at h
    split at h
    exacts [(nomatch h), P (by rfl) h]
  case gatherKeys =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact P (by rfl) h
  case «show» => exact nomatch h

/-! ## Hosts -/

/-- The host with another Encaps. -/
def rehost (g : Host F τ) (en : τ.EK → τ.Cn → τ.Ct × τ.Key) : Host F τ := { g with plan := rekem g.plan en }
variable {g : Host F τ} {σ : Scene F τ} {j : F}
theorem act_eq {a : Act F τ} (h : ∀ j x, a ≠ .round j x) :
    ((rehost g en').reply σ a, (rehost g en').step σ a) = ((rehost g en).reply σ a, (rehost g en).step σ a) := by
  cases a
  case round => exact absurd rfl (h _ _)
  all_goals rfl
theorem family_eq : (rehost g en').family σ = (rehost g en).family σ := rfl
theorem read_eq : (rehost g en').Read σ = (rehost g en).Read σ := rfl
theorem step_mem {m' o} (h : g.out σ j x = some (m', o)) (l : F) :
    (l = j ∧ (g.step σ (.round j x)).mem l = m') ∨ (g.step σ (.round j x)).mem l = σ.mem l := by
  unfold Host.step
  simp only [h]
  by_cases e : l = j
  · exact .inl ⟨e, by rw [e, Function.update_self]⟩
  · exact .inr (Function.update_of_ne e ..)
variable
  (h : ∀ fr i s, Reads g.plan (g.env j) (σ.mem j) (g.filtered σ x) fr i s →
    Agree g.plan en en' (g.tablesOf (σ.mem j) (g.filtered σ x)) fr i s)
include h
theorem out_eq : (rehost g en').out σ j x = (rehost g en).out σ j x := if_congr Iff.rfl (round_eq h) rfl
theorem jammed_eq : (rehost g en').Jammed σ j x = (rehost g en).Jammed σ j x := by
  refine propext (and_congr_right fun hl => exists₂_congr fun i i' => exists_congr fun s => and_congr_right fun hs =>
    exists_congr fun s' => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun k => ?_)
  have := h _ i s (.inr (.inr ⟨hl, rfl, hs⟩)) i' _ k
  exact and_congr_right fun _ => iff_of_eq (congrArg (fun c : τ.Ct × τ.Key => g.plan.kem.decaps _ c.1 ≠ c.2) this)
theorem step_eq : (rehost g en').step σ (.round j x) = (rehost g en).step σ (.round j x) := by
  unfold Host.step
  dsimp only
  rw [out_eq h, jammed_eq h]; rfl

end Refine.Seed.BatchTop.Proof.Twins
