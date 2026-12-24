import Block.Proof.Middle
import Block.Proof.Deliver
import Block.Proof.Linear
/-! # The state of the scheme as a function of the state of the middle game -/
noncomputable section
namespace Block.Middle
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open _root_.Block.Core (Secrets)
open MoulinTracked.Signer (Kit Slot row noise)
set_option linter.unusedSectionVars false
variable [kit : Kit]
variable (g : Table) (bad : ℕ → Prop) (u : Secrets) (b : Prep)

instance : Inhabited Task := ⟨.keygen ⟨0, ∅, 0⟩⟩
/-- The committee that holds the share that a task reads. -/
def _root_.Block.Task.com : Task → Committee τ | .reshare _ h .. | .batch _ h .. => h.com | .keygen c => c
def taskOf (sid : ℕ) : Task := ((b.named sid).map (·.1)).getD default
def tot (t : Task) (sid : ℕ) : Totals := match t with
  | .batch _ _ _ k => ⟨0, (u.batch sid).total row, 0, fun a => ((u.batch sid).tries a).e⟩
  | _ => ⟨(u.keying sid).total u.s, 0, (u.keying sid).wide, 0⟩
/-- The true values of the session that wrote the share. -/
def oldOf (t : Task) : Keying := t.old.elim default u.keying
def moves (t : Task) (j : ℕ) : Vec 5 Fq := t.weight Fq j • vanish Fq t.com bad j • modq (oldOf u t).wide.1
def lift (t : Task) (sid j : ℕ) (f : Fetched) : Fetched := f.raise bad t (moves bad u t) (tot u t sid) j
def upPrep : Prep := { b with drawn := fun sid => (b.drawn sid).map fun f j => lift bad u (taskOf b sid) sid j (f j) }
def upMachine (i : ℕ) (m : Machine) : Machine :=
  { m with got := fun sid new => if (i, sid, new) ∈ b.fetched then lift bad u (taskOf b sid) sid i (m.got sid new) else m.got sid new }
/-- The part of the load that party `j` lacks on zero values. -/
def gapLoad (p : Place) (j : ℕ) : Val := if p.attempt = none ∧ p.view = [] ∧ p.task.old.isSome then
  Field.load.of (p.task.weight Fp j • vanish Fp p.task.com bad j • (oldOf u p.task).M) else 0
/-- The true sum less the sum on zero values, where `i₀` sent `x`. -/
def truthOn (p : Place) (x : Val) : Val := truth g bad u b { Board.init rounds with sent := fun _ _ => some x } p
def gap (p : Place) (j : ℕ) (x : Val) : Val := gapLoad bad u p j +
  if j = p.task.lead bad then truthOn g bad u b p x - ∑ i ∈ honest bad p.task.S, gapLoad bad u p i else 0
def gapCheck (p : Place) (j : ℕ) : F := if j = p.task.lead bad then truthCheck g u p else 0
def upBoard (B : Board rounds) : Board rounds :=
  { B with sent := fun a j => (B.sent a j).map fun x => x + gap g bad u b a.1 j x
           vowed := fun a j => (B.vowed a j).map (· + gapCheck g bad u a.1 j) }
theorem truth_eq (B : Board rounds) (p : Place) :
    truth g bad u b B p = truthOn g bad u b p ((B.sent p.at (p.task.lead bad)).getD 0) := rfl

/-! ## Facts on the resources -/
def Live (a : rounds.At) : Prop := Memo.Known b a ∧ (b.drawn a.1.sid).isSome ∧ (a.1.attempt.isSome → a.1.task.old.isSome)
structure PrepFacts : Prop where
  fit : ∀ sid t N, b.named sid = some (t, N) → t.Fit bad
  fetched : ∀ i sid new, (i, sid, new) ∈ b.fetched → (b.drawn sid).isSome
  drawn : ∀ sid f, b.drawn sid = some f → ∃ t N, b.named sid = some (t, N) ∧ (∀ o ∈ t.old, (b.drawn o).isSome) ∧
    ∀ o h S k, t = .batch o h S k → ∀ j, u.y sid j = (IdealSigner.Attempt.make kit.size ((u.batch sid).tries j).x 0 0
      (-(f (t.lead bad)).nonce (t.first (t.lead bad)) j) ((u.batch sid).tries j).e).y
structure BoardFacts (B : Board rounds) : Prop where
  sent : ∀ a j, (B.sent a j).isSome → Live b a
  vowed : ∀ a j, (B.vowed a j).isSome → Live b a
  counted : ∀ a j, (B.counted a j).isSome → (B.vowed a j).isSome

variable {g bad u b}
theorem taskOf_eq {sid t N} (h : b.named sid = some (t, N)) : taskOf b sid = t := by rw [taskOf, h]; rfl
theorem fit_honest {t : Task} (h : t.Fit bad) : ∃ j ∈ t.S, ¬ bad j := by
  cases t with
  | keygen c => exact exists_honest h.2.2.2 Subset.rfl h.2.1
  | reshare => exact exists_honest h.1.2.2.2 h.2.1 h.2.2.1
  | batch => exact exists_honest h.1.2.2.2 h.2.1 h.2.2
theorem fit_card {t : Task} (h : t.Fit bad) : #t.S ≤ 128 := by
  cases t with
  | keygen c => exact h.2.2.1
  | reshare => exact (card_le_card h.2.1).trans h.1.2.2.1
  | batch => exact (card_le_card h.2.1).trans h.1.2.2.1
variable {B : Board rounds}
theorem sum_up (P : PrepFacts bad u b) (F : BoardFacts b B) (a : rounds.At) :
    ((upBoard g bad u b B).look bad (.sum a)).1 = sum g bad u b B a := by
  simp only [sum, Board.look, Channels.total, upBoard, Option.isSome_map]
  split_ifs with h k
  · obtain ⟨e, N, hN⟩ := k
    have hon := fit_honest (P.fit _ _ _ hN)
    have S : a.2 = a.1.task.S := congrArg Prod.snd e
    refine congrArg some ?_
    rw [sum_congr rfl fun j hj => show ((B.sent a j).map fun x => x + gap g bad u b a.1 j x).getD 0 =
      (B.sent a j).getD 0 + (gapLoad bad u a.1 j + if j = a.1.task.lead bad then truth g bad u b B a.1 -
        ∑ i ∈ honest bad a.1.task.S, gapLoad bad u a.1 i else 0) from ?_, sum_add_distrib, sum_add_distrib, S, honest,
      sum_lead hon, add_sub_cancel]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (h j hj)
    rw [hx, truth_eq, ← e]
    by_cases l : j = a.1.task.lead bad
    · rw [← l, hx]; simp only [gap, ← l, Option.map_some, Option.getD_some]
    · simp only [gap, if_neg l, Option.map_some, Option.getD_some]
  · refine congrArg some (sum_congr rfl fun j hj => absurd (F.sent a j (h j hj)).1 k)
  all_goals rfl
theorem check_up (P : PrepFacts bad u b) (F : BoardFacts b B) (a : rounds.At) :
    (upBoard g bad u b B).check bad a = check g bad u b B a := by
  show Channels.total bad a.2 (fun j => (B.counted a j).isSome) (fun j => (B.vowed a j).map (· + gapCheck g bad u a.1 j)) =
    (Channels.total bad a.2 (fun j => (B.counted a j).isSome) (B.vowed a)).map _
  unfold Channels.total
  by_cases h : ∀ j ∈ honest bad a.2, (B.counted a j).isSome
  swap; · rw [if_neg h, if_neg h]; rfl
  rw [if_pos h, if_pos h, Option.map_some]
  split_ifs with k
  · obtain ⟨e, N, hN⟩ := k
    have hon := fit_honest (P.fit _ _ _ hN)
    have S : a.2 = a.1.task.S := congrArg Prod.snd e
    refine congrArg some ?_
    rw [sum_congr rfl fun j hj => show ((B.vowed a j).map (· + gapCheck g bad u a.1 j)).getD 0 =
      (B.vowed a j).getD 0 + if j = a.1.task.lead bad then truthCheck g u a.1 else 0 from ?_, sum_add_distrib, S, honest, sum_lead hon]
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (F.counted a j (h j hj))
    rw [hx]; rfl
  · refine congrArg some (sum_congr rfl fun j hj => absurd (F.vowed a j (F.counted a j (h j hj))).1 k)
theorem put_apply {M : Type} (f : rounds.At → ℕ → Option M) (a i x a' j) :
    put f a i x a' j = if a' = a ∧ j = i then some x else f a' j := by
  by_cases e : a' = a
  · subst e
    by_cases e' : j = i
    · subst e'; simp [put]
    · simp [put, Function.update, e']
  · simp [put, Function.update, e]
theorem map_put {M : Type} (f : rounds.At → ℕ → Option M) (φ : rounds.At → ℕ → M → M) (a i x) :
    (fun a' j => (put f a i x a' j).map (φ a' j)) = put (fun a' j => (f a' j).map (φ a' j)) a i (φ a i x) := by
  funext a' j
  rw [put_apply, put_apply]
  split_ifs with e
  · rw [e.1, e.2]; rfl
  · rfl
theorem isSome_put {M : Type} {f : rounds.At → ℕ → Option M} {a i x a' j} (h : (put f a i x a' j).isSome) :
    (f a' j).isSome ∨ a' = a ∧ j = i := by
  rw [put_apply] at h; split_ifs at h with e; exacts [.inr e, .inl h]
theorem put_isSome {M : Type} {f : rounds.At → ℕ → Option M} (a i x) {a' j} (h : (f a' j).isSome) : (put f a i x a' j).isSome := by
  rw [put_apply]; split_ifs; exacts [rfl, h]
variable {i : ℕ} {a : rounds.At}
theorem send_up {x x' : Val} (e : x' = x + gap g bad u b a.1 i x) :
    ((upBoard g bad u b B).act bad i (.send a x')).2 = upBoard g bad u b (B.act bad i (.send a x)).2 := by
  simp only [Board.act, upBoard, Option.map_eq_none_iff, e]
  split_ifs
  · rw [← map_put B.sent (fun a j x => x + gap g bad u b a.1 j x)]
  · rfl
theorem commit_up {x x' : F} (e : x' = x + gapCheck g bad u a.1 i) :
    ((upBoard g bad u b B).act bad i (.commit a x')).2 = upBoard g bad u b (B.act bad i (.commit a x)).2 := by
  simp only [Board.act, upBoard, e]
  split_ifs
  · rw [← map_put B.vowed (fun a j x => x + gapCheck g bad u a.1 j)]
  · rfl
theorem release_up : (upBoard g bad u b B).act bad i (.release a) =
    ((B.act bad i (.release a)).1, upBoard g bad u b (B.act bad i (.release a)).2) := by
  simp only [Board.act, upBoard, Option.isSome_map]
  split
  · split_ifs <;> rfl
  · rfl
theorem BoardFacts.send (F : BoardFacts b B) (l : Live b a) (x) : BoardFacts b (B.act bad i (.send a x)).2 := by
  refine ⟨fun a' j h => ?_, F.vowed, F.counted⟩
  simp only [Board.act] at h
  split_ifs at h
  · exact (isSome_put h).elim (F.sent a' j) fun e => e.1 ▸ l
  · exact F.sent a' j h
theorem BoardFacts.commit (F : BoardFacts b B) (l : Live b a) (x) : BoardFacts b (B.act bad i (.commit a x)).2 := by
  refine ⟨F.sent, fun a' j h => ?_, fun a' j h => ?_⟩ <;> simp only [Board.act] at h ⊢
  · split_ifs at h
    · exact (isSome_put h).elim (F.vowed a' j) fun e => e.1 ▸ l
    · exact F.vowed a' j h
  · split_ifs
    · exact put_isSome _ _ _ (F.counted a' j h)
    · exact F.counted a' j h
theorem BoardFacts.release (F : BoardFacts b B) : BoardFacts b (B.act bad i (.release a)).2 := by
  simp only [Board.act]
  split
  · split_ifs with h
    · exact ⟨F.sent, F.vowed, fun a' j h' => (isSome_put h').elim (F.counted a' j) fun e => by rw [e.1, e.2]; exact h.2.1⟩
    · exact F
  · exact F
end Block.Middle
