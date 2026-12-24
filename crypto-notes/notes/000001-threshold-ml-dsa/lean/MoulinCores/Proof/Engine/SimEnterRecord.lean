import MoulinCores.Proof.Engine.SimEnterPlan
import MoulinCores.Proof.Engine.Wired.Truth

/-! # What an entry shows and records, place by place -/
noncomputable section
namespace MoulinCores.Run.Enter
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Frame.Order Over Wired
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}

/-- Party `j` sends the terms of attempt `a` in round `r`. -/
def Sends (o : F.Order) (j : p.Party) (r : ℕ) (a : F.Index) : Prop := o.Has .attempts a ∧ r = o.sends ∧ j ∈ p.signers o.crew
variable (C') in
/-- The lists of `j` in round `r`, for the padded terms `d`. -/
def listsOf (o : F.Order) (t : F.Streams) (j : p.Party) (r : ℕ) (d : F.Index → Vec 6 Fq) : (y : F.Spot) → Option (F.kind y.sort).V
  | .input c i => if o.New c.1 (F.home c.2.1) ∧ r = 1 ∧ o.dealer c = j ∧ j ∈ C'.1 then
      some (spell (larger (part t j (·.1.xi c))) i - part t j (·.2 (.input c i))) else none
  | .void a l => if Sends o j r a ∧ l = j then some (if Void (d a) then (1 : Bit) else 0) else none
  | _ => none
variable (C') in
/-- The answer to the entry. -/
def replyOf (o : F.Order) (t : F.Streams) (j : p.Party) (r : ℕ) (d : F.Index → Vec 6 Fq) : F.Values
  | .terms a => if Sends o j r a then cells (p := p) (d a) else 0
  | y => (listsOf C' o t j r d y).getD 0

theorem enter_plain {G : Setting} [G.Chosen] {B : G.Record} {y : G.Place} {c : Wired.Class} (h : roleClass (B.req.prog.role y) = some c)
    (hc : c ≠ .input ∧ c ≠ .note ∧ c ≠ .sum) (t x j r e z offset u) :
    (B.enter t x j r e z offset u).2.own y = B.own y ∧ (B.enter t x j r e z offset u).1 y = 0 := by
  generalize ro : B.req.prog.role _ = z at h
  simp only [Record.enter, ro]
  rcases z with _ | _ | _ | _ | ⟨_, _, _ | _ | _⟩ | _ | ⟨_, _, _, _, _ | _⟩ <;> cases h <;> simp_all

variable {o : F.Order} {L : F.Layout C C'} {B : (F.setting C C').Record} (hq : B.req.prog = o.program' L) (t : F.Streams)
  (x : F.Index → Vec 6 Fq) (j : p.Party) {r : ℕ} (e offset u : F.Values)
/-- The padded terms that the entry shows. -/
def shownOf (B : (F.setting C C').Record) (t : F.Streams) (x : F.Index → Vec 6 Fq) (j : p.Party) (r : ℕ) (e offset u : F.Values)
    (a : F.Index) : Vec 6 Fq :=
  B.shownTerms t x j r (B.req.prog.privately j (B.req.prog.own j (B.hand t) x) e ()) offset u (.terms a)
/-- The private term. -/
def ownOf (o : F.Order) (t : F.Streams) (x : F.Index → Vec 6 Fq) (j : p.Party) (a : F.Index) : Vec 6 Fq :=
  x a + fun i => ((∑ l with F.holder o.crew i l = j, number ((Over.tot o t).dither a l i) : ℕ) : Fq) * 16⁻¹
include hq
theorem privately_eq {a} (ha : o.Has .attempts a) :
    B.req.prog.privately j (B.req.prog.own j (B.hand t) x) e () (.terms a) = ownOf o t x j a := by
  rw [hq, privately_terms ha, ownTerm_own]
  refine congrArg (x a + ·) (funext fun i => congrArg (fun z : ℕ => (z : Fq) * 16⁻¹) (sum_congr rfl fun l hl => ?_))
  obtain rfl := (mem_filter.1 hl).2; rfl
theorem shownOf_eq {a} (h : Sends o j r a) : shownOf B t x j r e offset u a =
    if ∀ l ∈ (p.signers o.crew \ C).erase j, (B.terms (.terms a) l).isSome then
      ownOf o t x j a + (fun i => -16⁻¹ * coreValue o t B.car a i) + offset (.terms a) +
        ∑ l ∈ (p.signers o.crew \ C).erase j, ((B.terms (.terms a) l).map fun y => y.1 - y.2).getD 0
    else u (.terms a) := by
  have s : B.req.prog.senders (.prog (.terms a)) = p.signers o.crew := by rw [hq]; simp only [Program.senders, role_terms h.1]
  have m : B.req.prog.summed (B.hand t) (B.run t x) (.terms a) = fun i => -16⁻¹ * coreValue o t B.car a i := by
    rw [hq]; exact summed_terms _ (B.hand t) h.1
  simp only [shownOf, Record.shownTerms, s, m, privately_eq hq t x j e h.1]
  rw [if_pos ⟨by rw [hq, round_uses (x := .terms a) h.1, h.2.1]; rfl, h.2.2⟩]
theorem enter_terms (a) : (B.enter t x j r e () offset u).2.terms (.terms a) = if Sends o j r a then
    update (B.terms (.terms a)) j (some (ownOf o t x j a, shownOf B t x j r e offset u a)) else B.terms (.terms a) := by
  by_cases ha : o.Has .attempts a
  · have := privately_eq hq t x j e ha
    have ro : B.req.prog.role (.terms a) = _ := hq ▸ role_terms ha
    have rd : B.req.prog.round (.terms a) = o.sends := hq ▸ round_uses (x := .terms a) ha
    simp only [Record.enter, ro, rd, this, Sends, ha, true_and, eq_comm (a := r)]; rfl
  · have ro : B.req.prog.role (.terms a) = .idle := hq ▸ role_idle (x := .terms a) ha
    simp only [Record.enter, ro, Sends, ha, false_and, if_false]
theorem enter_terms_other {y} (hy : ∀ a, y ≠ .terms a) : (B.enter t x j r e () offset u).2.terms y = B.terms y := by
  simp only [Record.enter]
  split
  · rename_i S a ws c b ro
    rw [hq] at ro
    have h := class_role (L := L) (uses_of_role (x := y) (by rw [ro]; simp))
    rw [ro] at h
    cases y <;> first | exact (hy _ rfl).elim | (cases b <;> cases h)
  · rfl
theorem enter_lists (hr : 1 ≤ r) (y) : (B.enter t x j r e () offset u).2.own y =
      (listsOf C' o t j r (shownOf B t x j r e offset u) y).or (B.own y) ∧
    (B.enter t x j r e () offset u).1 y = replyOf C' o t j r (shownOf B t x j r e offset u) y := by
  by_cases hy : Uses o y
  · have rd : B.req.prog.round y = o.round y := hq ▸ round_uses hy
    cases y
    case input c i =>
      have ro : B.req.prog.role (.input c i) = _ := hq ▸ role_input hy
      have tr : B.req.prog.truth (B.hand t) (fun _ => x) e (.input c i) = _ := hq ▸ truth_inputAt (B.hand t) _ e hy
      have hy' : o.New c.1 (F.home c.2.1) := hy
      simp only [Record.enter, plus_eq, ro, rd, tr, listsOf, replyOf, hy', true_and, Order.round, eq_comm (a := r), ← ite_and]
      constructor <;> congr 1 <;> split_ifs with h <;> first | rfl | (rw [h.2.1]; rfl)
    case void a l =>
      have ro : B.req.prog.role (.void a l) = _ := hq ▸ role_void hy
      have rt : B.req.prog.role (.terms a) = _ := hq ▸ role_terms hy.1
      have e' : (o.sends = r ∧ l = j) ↔ (Sends o j r a ∧ l = j) :=
        ⟨fun h => ⟨⟨hy.1, h.1.symm, h.2 ▸ hy.2⟩, h.2⟩, fun h => ⟨h.1.2.1.symm, h.2⟩⟩
      simp only [Record.enter, ro, rt, rd, listsOf, replyOf, Order.round, ← ite_and, e']
      exact ⟨rfl, rfl⟩
    case terms a =>
      have ro : B.req.prog.role (.terms a) = _ := hq ▸ role_terms hy
      have hy' : o.Has .attempts a := hy
      simp only [Record.enter, ro, rd, listsOf, replyOf, Order.round, ite_self, Sends, hy', true_and, eq_comm (a := r)]
      first | rfl | exact ⟨rfl, rfl⟩
    all_goals
      have h := class_role (L := L) hy
      rw [← hq] at h
      exact enter_plain h (by simp [cls]) ..
  · have ro : B.req.prog.role y = .idle := hq ▸ role_idle hy
    have : listsOf C' o t j r (shownOf B t x j r e offset u) y = none := by
      cases y
      case input c i => exact if_neg fun h => hy h.1
      case void a l => exact if_neg fun h : Sends o j r a ∧ l = j => hy ⟨h.1.1, h.2 ▸ h.1.2.2⟩
      all_goals rfl
    simp only [Record.enter, ro, ite_self, this]
    refine ⟨trivial, ?_⟩
    cases y
    case terms a => exact (if_neg fun h : Sends o j r a => hy h.1).symm
    all_goals simp only [replyOf, this]
theorem lists_unformed {d y} (h : (listsOf C' o t j r d y).isSome) : ¬ B.req.prog.Formed y := by
  rw [hq]
  cases y
  case input c i =>
    simp only [listsOf, Option.isSome_ite] at h
    exact fun f => (formed_input.1 f).2 (h.2.2.1 ▸ h.2.2.2)
  case void a l => exact fun f => by simpa [cls] using (formed_iff (x := .void a l) (by simp [cls])).1 f
  all_goals cases h
omit hq
theorem lists_congr {t t' : F.Streams} (ht : ∀ U, U ≠ C' → t U = t' U) {d d' : F.Index → Vec 6 Fq} (hd : ∀ a, Sends o j r a → d a = d' a) :
    listsOf C' o t j r d = listsOf C' o t' j r d' ∧ replyOf C' o t j r d = replyOf C' o t' j r d' := by
  have l : listsOf C' o t j r d = listsOf C' o t' j r d' := funext fun y => by
    cases y
    case input c i =>
      simp only [listsOf]
      split_ifs with h
      · have {β : Type} [AddCommMonoid β] (g : F.Sources × F.Values → β) : part t j g = part t' j g :=
          sum_congr rfl fun U hU => by rw [ht U fun e => (mem_filter.1 hU).2 (e ▸ h.2.2.2)]
        rw [this, this]
      · rfl
    case void a l =>
      simp only [listsOf]
      split_ifs with h <;> first | rfl | simp_all
    all_goals rfl
  refine ⟨l, funext fun y => ?_⟩
  cases y
  case terms a =>
    simp only [replyOf]
    split_ifs with h
    · rw [hd a h]
    · rfl
  all_goals simp only [replyOf, l]

end MoulinCores.Run.Enter
