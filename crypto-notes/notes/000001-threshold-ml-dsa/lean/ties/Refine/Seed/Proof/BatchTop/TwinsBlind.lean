import Refine.Seed.Proof.BatchTop.TwinsRound

/-! # A round reads blinding values only for the dealings that it makes or makes again

A part that carries the rest of the first sharing names its dealer's blinding values one to one. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Twins
open Classical Finset _root_.Seed.Phase
open _root_.Seed (through)

variable {F : Type} [Field F] {τ : Types}
/-- The tables with other blinding values. -/
def reblind (H : Tables F τ) (bl : τ.Run → F → τ.Bs → Blind F τ) : Tables F τ := { H with blind := bl }
variable {q : Plan F τ} {H : Tables F τ} {bl bl' : τ.Run → F → τ.Bs → Blind F τ} {fr : Frame F τ} {i : F} {s : τ.Bs}

theorem sharing_blind (h : bl' (fr.run q) i s = bl (fr.run q) i s) :
    sharing q (reblind H bl') fr i s = sharing q (reblind H bl) fr i s := funext₂ fun κ x =>
  congrArg (fun b => through (nodes q fr κ i) (fun j => if j = 0 then
    (if κ then 0 else (H.values (fr.run q) i s, b)) else streamTo q H fr i s κ j) x) h
theorem parts_blind (h : bl' (fr.run q) i s = bl (fr.run q) i s) :
    parts q (reblind H bl') fr i s = parts q (reblind H bl) fr i s := by
  funext j; unfold parts; rw [sharing_blind h]; rfl
theorem dealing_blind (h : bl' (fr.run q) i s = bl (fr.run q) i s) :
    dealing q (reblind H bl') fr i s = dealing q (reblind H bl) fr i s := by
  unfold dealing; rw [parts_blind h, sharing_blind h]; rfl
theorem checked_blind (bl bl') : checked q (reblind H bl') = checked q (reblind H bl) := rfl

/-- The blinding values of the rest that the member r gets of the first sharing. -/
def restOf (q : Plan F τ) (H : Tables F τ) (fr : Frame F τ) (i : F) (s : τ.Bs) (r : F) : Blind F τ :=
  (sharing q H fr i s false r - streamTo q H fr i s false r).2
theorem parts_rest {r : F} {p} (h : parts q H fr i s r = some p) : (∀ κ, p.2 κ = none ↔ r ∈ nodes q fr κ i) ∧
    ∀ x ∈ p.2 false, x.2 = restOf q (reblind H fun _ _ _ => H.blind (fr.run q) i s) fr i s r := by
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
  refine ⟨fun κ => ite_eq_left_iff.trans ⟨fun w => by_contra fun c => (nomatch w c), fun w c => absurd w c⟩,
    fun y hy => ?_⟩
  obtain rfl := Option.some.inj (Option.ite_none_left_eq_some.1 hy).2
  rfl
theorem restOf_inj {r : F} (hr : r ∉ nodes q fr false i)
    (h : restOf q (reblind H bl') fr i s r = restOf q (reblind H bl) fr i s r) :
    bl' (fr.run q) i s = bl (fr.run q) i s := by
  have z : (0 : F) ∈ nodes q fr false i := mem_insert_self _ _
  have e : ∀ b, restOf q (reblind H b) fr i s r =
      (∏ l ∈ (nodes q fr false i).erase 0, (r - l) / (0 - l)) • b (fr.run q) i s +
        (∑ j ∈ (nodes q fr false i).erase 0, (∏ l ∈ (nodes q fr false i).erase j, (r - l) / (j - l)) •
          (streamTo q H fr i s false j).2 - (streamTo q H fr i s false r).2) := fun b => by
    show (through (nodes q fr false i) (fun j => if j = 0 then (if false then 0 else (H.values (fr.run q) i s,
      b (fr.run q) i s)) else streamTo q H fr i s false j) r - streamTo q H fr i s false r).2 = _
    rw [through, ← add_sum_erase _ _ z, Prod.snd_sub, Prod.snd_add, Prod.snd_sum, add_sub_assoc, if_pos rfl]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· - ·) (sum_congr rfl fun j hj => ?_) rfl)
    rw [if_neg (ne_of_mem_erase hj)]; rfl
  rw [e, e, add_left_inj] at h
  refine smul_right_injective _ (prod_ne_zero_iff.2 fun l hl => div_ne_zero (sub_ne_zero.2 fun c => ?_)
    (sub_ne_zero.2 (ne_of_mem_erase hl).symm)) h
  exact hr (c ▸ mem_of_mem_erase hl)

variable {e : Env F τ} {m : Member F τ} {sd : F → Option τ.Bs}
section Replay
variable (h : ∀ i, ∀ s ∈ sd i, bl' ((frameOf q m).run q) i s = bl ((frameOf q m).run q) i s)
include h
theorem trueDeal_blind : trueDeal q (reblind H bl') m sd = trueDeal q (reblind H bl) m sd := funext fun i => by
  unfold trueDeal
  rcases e : sd i with _ | s
  · rfl
  · exact congrArg some (dealing_blind (h i s e))
theorem trueShare_blind : trueShare q (reblind H bl') m sd = trueShare q (reblind H bl) m sd := by
  funext j i
  unfold trueShare
  rcases e : sd i with _ | s
  · simp only [Option.bind_none]
  · have a := h i s e
    simp only [Option.bind_some]
    rw [sharing_blind a, parts_blind a, dealing_blind a, checked_blind bl bl']
theorem trueSlices_blind : trueSlices q (reblind H bl') m sd = trueSlices q (reblind H bl) m sd := by
  funext j; unfold trueSlices; rw [trueShare_blind h]
theorem replay_blind (two) : replay q (reblind H bl') m sd two = replay q (reblind H bl) m sd two := by
  unfold replay statements results trueRead trueId
  rw [trueDeal_blind h, trueShare_blind h, trueSlices_blind h]; rfl
end Replay

variable {x : Inbox F τ}
theorem round_blind (h : ∀ fr i s, Reads q e m x fr i s → bl' (fr.run q) i s = bl (fr.run q) i s) :
    _root_.Seed.Phase.round q (reblind H bl') e m x = _root_.Seed.Phase.round q (reblind H bl) e m x := by
  unfold _root_.Seed.Phase.round
  rcases hl : m.last with _ | s
  · rfl
  cases s
  case join =>
    have a := h _ _ _ (.inl ⟨hl, rfl, rfl, rfl⟩)
    refine if_congr Iff.rfl rfl ?_
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
    exact congrArg₂ (fun d p => post q _ .deal (.deal d) p) (dealing_blind a) (parts_blind a)
  case deal =>
    have a := h _ _ _ (.inr (.inl ⟨hl, rfl, rfl, rfl⟩))
    have r : receive q (reblind H bl') e (note q m x (context q m .deal) .deal) (view q m x).1 =
        receive q (reblind H bl) e (note q m x (context q m .deal) .deal) (view q m x).1 := by
      funext i
      unfold receive
      refine if_congr Iff.rfl rfl ?_
      split
      · refine ite_congr rfl (fun k => ?_) fun _ => rfl
        subst k
        exact congrArg (fun y => some (_, some fun κ => (y κ e.me).1, true)) (sharing_blind a)
      · rfl
    refine if_congr Iff.rfl rfl ?_
    show state q (reblind H bl') e (note q m x (context q m .deal) .deal) (view q m x).1 =
      state q (reblind H bl) e (note q m x (context q m .deal) .deal) (view q m x).1
    unfold state
    rw [r]
  case reveal =>
    refine if_congr Iff.rfl rfl ?_
    show blame q (reblind H bl') m x = blame q (reblind H bl) m x
    have r := fun two => replay_blind (H := H) (m := catchUp q m x) (fun i s k => h _ i s (.inr (.inr ⟨hl, rfl, k⟩))) two
    unfold blame
    exact congrArg (fun y : Found F => if ¬ q.timely ∧ ¬ y.2.2 ⊆ y.1 then pause (catchUp q m x) else
      some ({ batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) }, none))
      (r _)
  all_goals rfl

/-! ## Hosts -/

/-- The host with other blinding values, by batch and joins. -/
def blindHost (g : Host F τ) (B : τ.Name → (F → Option τ.EK) → F → τ.Bs → Blind F τ) : Host F τ :=
  { g with tables := fun n J => reblind (g.tables n J) fun _ => B n J }
variable {g : Host F τ} {σ : Scene F τ} {j : F} {B B' : τ.Name → (F → Option τ.EK) → F → τ.Bs → Blind F τ}
theorem act_blind {a : Act F τ} (h : ∀ j x, a ≠ .round j x) :
    ((blindHost g B').reply σ a, (blindHost g B').step σ a) = ((blindHost g B).reply σ a, (blindHost g B).step σ a) := by
  cases a
  case round => exact absurd rfl (h _ _)
  all_goals rfl
variable
  (h : ∀ fr i s, Reads g.plan (g.env j) (σ.mem j) (g.filtered σ x) fr i s →
    B' (nameOf g.plan (σ.mem j)) (g.listed (σ.mem j) (g.filtered σ x)) i s =
      B (nameOf g.plan (σ.mem j)) (g.listed (σ.mem j) (g.filtered σ x)) i s)
include h
theorem out_blind : (blindHost g B').out σ j x = (blindHost g B).out σ j x := if_congr Iff.rfl (round_blind h) rfl
theorem step_blind : (blindHost g B').step σ (.round j x) = (blindHost g B).step σ (.round j x) := by
  unfold Host.step
  dsimp only
  rw [out_blind h]; rfl

end Refine.Seed.BatchTop.Proof.Twins
