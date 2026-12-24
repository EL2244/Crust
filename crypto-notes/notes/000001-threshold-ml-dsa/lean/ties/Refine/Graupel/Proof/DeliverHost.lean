import Refine.Graupel.Proof.DeliverSpec
import Refine.Graupel.Proof.GameHost
/-! # A round on bytes, through the relay, is a round of the model -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Aeneas Aeneas.Std Finset Function Common Common.Threshold Rust _root_.Graupel Deployment
variable (D : Deployment)

/-- The replies as bytes. -/
def enc (n : ℕ) (ρ : ByParty Output) : ByParty Bytes := fun j => (ρ j).bind (reply n)
/-- The record after the answer y of party j, where the move adds the commands cs. -/
def upd (cs : List (Command types)) (r : ℕ) (x : Command types ⊕ Input) (j : Party) (y : Option Output) (w : Record) : Record :=
  y.elim w fun y => Record.next { w with commands := cs ++ w.commands } j r x y
def after (cs : List (Command types)) (r : ℕ) (x : Command types ⊕ Input) : List Party → ByParty Output → Record → Record
  | [], _, w => w
  | j :: l, ρ, w => after cs r x l ρ (upd cs r x j (ρ j) w)
variable {cs : List (Command types)} {r : ℕ} {x : Command types ⊕ Input}
theorem after_update {l : List Party} {j} (h : j ∉ l) (ρ y w) : after cs r x l (update ρ j y) w = after cs r x l ρ w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    rw [List.mem_cons, not_or] at h
    rw [after, after, update_of_ne (Ne.symm h.1), ih h.2]
theorem upd_frame (j y) (w : Record) : (upd cs r x j y w).corrupt = w.corrupt ∧ (upd cs r x j y w).file = w.file ∧
    ((upd cs r x j y w).commands = w.commands ∨ (upd cs r x j y w).commands = cs ++ w.commands) ∧
    ∀ i ≠ j, (upd cs r x j y w).run i = w.run i ∧ (upd cs r x j y w).ready i = w.ready i := by
  cases y with
  | none => exact ⟨rfl, rfl, .inl rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | some y => have := next_frame { w with commands := cs ++ w.commands } j r x y
              exact ⟨this.1, next_file .., .inr this.2.1, this.2.2⟩
theorem upd_local (j y) {w w' : Record} (h : w.run j = w'.run j) (h' : w.ready j = w'.ready j) :
    (upd cs r x j y w).run j = (upd cs r x j y w').run j ∧ (upd cs r x j y w).ready j = (upd cs r x j y w').ready j := by
  cases y with
  | none => exact ⟨h, h'⟩
  | some y =>
    simp only [upd, Option.elim_some, Record.next, h, h']
    split <;> try simp [h, h']
    cases w'.ready j _ <;> simp [h, h']
theorem after_frame (l : List Party) (nd : l.Nodup) (ρ) (w : Record) : (after cs r x l ρ w).corrupt = w.corrupt ∧
    (after cs r x l ρ w).file = w.file ∧ (after cs r x l ρ w).commands.length ≤ w.commands.length + cs.length * l.length ∧
    (∀ c ∈ (after cs r x l ρ w).commands, c ∈ cs ∨ c ∈ w.commands) ∧
    (∀ j ∉ l, (after cs r x l ρ w).run j = w.run j ∧ (after cs r x l ρ w).ready j = w.ready j) ∧
    ∀ j ∈ l, (after cs r x l ρ w).run j = (upd cs r x j (ρ j) w).run j ∧
      (after cs r x l ρ w).ready j = (upd cs r x j (ρ j) w).ready j := by
  induction l generalizing w with
  | nil => exact ⟨rfl, rfl, by simp [after], fun _ => .inr, fun _ _ => ⟨rfl, rfl⟩, nofun⟩
  | cons i l ih =>
    obtain ⟨hi, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih nd (upd cs r x i (ρ i) w)
    obtain ⟨b1, b2, b3, b4⟩ := upd_frame (cs := cs) (r := r) (x := x) i (ρ i) w
    rw [after]
    refine ⟨a1.trans b1, a2.trans b2, ?_, fun c hc => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [List.length_cons, Nat.mul_succ]
      rcases b3 with e | e <;> rw [e] at a3
      · omega
      · rw [List.length_append] at a3; omega
    · rcases a4 c hc with h | h
      · exact .inl h
      · rcases b3 with e | e <;> rw [e] at h
        exacts [.inr h, List.mem_append.1 h]
    · rw [List.mem_cons, not_or] at hj
      exact ⟨(a5 j hj.2).1.trans (b4 j hj.1).1, (a5 j hj.2).2.trans (b4 j hj.1).2⟩
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact a5 j hi
      · have ne : j ≠ i := fun e => hi (e ▸ hj)
        have := upd_local (cs := cs) (r := r) (x := x) j (ρ j) (b4 j ne).1 (b4 j ne).2
        exact ⟨(a6 j hj).1.trans this.1, (a6 j hj).2.trans this.2⟩

/-- The relay passes the move of party j on as x. -/
def Forwards (cs : List (Command types)) (r n : ℕ) (xc : Command types ⊕ Option Bytes) (x : Command types ⊕ Input) (j : Party)
    (w : Record) : Prop :=
  D.host (.step j r xc) w = (fun y => (y.map fun y => (reply n y.1, y.2), upd cs r x j (y.map (·.1)) w)) <$>
    call (Q := Move (scheme D.F D.T D.N)) (R := Move.Reply) (.step j r x)
theorem ask_serve {n xc} (Inv : List Party → Record → Prop) (hstep : ∀ j l w, Inv (j :: l) w → Forwards D cs r n xc x j w)
    (hkeep : ∀ j l w y, j ∉ l → Inv (j :: l) w → Inv l (upd cs r x j y w)) (l : List Party) (nd : l.Nodup) (w : Record)
    (h : Inv l w) : (D.ask r xc l).serve D.host w =
      (fun ρ => (enc n ρ, after cs r x l ρ w)) <$> Control.round D.F D.T D.N r x l := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨hj, nd⟩ := List.nodup_cons.1 nd
    rw [Deployment.ask, Control.round, serve_seq, serve_call, hstep j l w h]
    refine congrArg (Prog.ask _) (funext fun y => ?_)
    show Prog.serve D.host (_ >>= _) (upd cs r x j (y.map (·.1)) w) = _ <$> (Control.round D.F D.T D.N r x l >>= _)
    rw [serve_seq, ih nd _ (hkeep j l w _ hj h), _root_.map_bind, _root_.bind_map_left]
    refine bind_congr fun ρ => ?_
    rw [serve_pure, map_pure, after, update_self, after_update hj]
    congr 2
    funext i
    by_cases e : i = j
    · subst e; simp only [enc, update_self]; cases y <;> rfl
    · simp only [enc, update_of_ne e]

theorem forwards_message {j w y ph} (clean : ¬ w.corrupt j) (run : w.run j r = ph) (busy : ph ≠ .idle)
    (short : y.length + 321 ≤ Usize.max) : Forwards D [] r ph.signers (.inr (some y)) (.inr (decode ph y)) j w := by
  unfold Forwards
  simp only [host, if_neg clean, run]
  cases ph <;> first | exact absurd rfl busy | skip
  all_goals
    simp only [if_pos short]
    congr 1; funext u
    cases u <;> rfl
theorem forwards_command {j w c} (capped : Capped (c :: w.commands)) (passes : Passes w j c) (run : w.run j r = .idle) :
    Forwards D [c] r 0 (.inl c) (.inl c) j w := by
  unfold Forwards
  simp only [host, if_pos capped, run]
  have e : (if Passes w j c then c else .other (.inr (0, ∅))) = c := if_pos passes
  generalize (if Passes w j c then c else .other (.inr (0, ∅))) = c' at e ⊢
  subst e
  congr 1; funext u
  cases u <;> rfl
theorem capped_short (l : List (Command types)) (h : l.length ≤ 2 ^ 20) : Capped l := by
  constructor
  · refine (List.sum_le_card_nsmul _ 8 fun x hx => ?_).trans (by simp; omega)
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    split
    · rename_i t; have := t.extra.2; omega
    · omega
  · have key : ∀ l : List (Command types), ({x : Digest × Attempt | ∃ r I, Command.sign r ∈ l ∧ r.aux = .inr (x.1, I) ∧ x.2 ∈ I}).encard
        ≤ (56 * l.length : ℕ) := by
      intro l
      induction l with
      | nil => simp
      | cons c l ih =>
        let d : Digest := match c with | .sign ⟨_, _, _, .inr (rid, _)⟩ => rid | _ => 0
        refine (Set.encard_le_encard (t := Set.range (fun a : Attempt => (d, a)) ∪ _) ?_).trans
          ((Set.encard_union_le _ _).trans ((add_le_add (b := ((56 : ℕ) : ℕ∞)) ?_ ih).trans_eq ?_))
        · rintro ⟨rid, a⟩ ⟨⟨h, S, m, aux⟩, I, hm, rfl, ha⟩
          rcases List.mem_cons.1 hm with rfl | hm
          · exact .inl ⟨a, rfl⟩
          · exact .inr ⟨_, I, hm, rfl, ha⟩
        · rw [← Set.image_univ]; exact (Set.encard_image_le _ _).trans (by simp)
        · rw [List.length_cons, ← Nat.cast_add]; congr 1; ring
    have := key l
    rw [Set.ncard_def]
    exact ENat.toNat_le_of_le_coe (this.trans (by exact_mod_cast (by omega : 56 * l.length ≤ 2 ^ 60)))

variable (t : Task)
theorem ask_message {w y ph} (clean : ∀ j ∈ t.signers, ¬ w.corrupt j) (run : ∀ j ∈ t.signers, w.run j r = ph) (busy : ph ≠ .idle)
    (short : y.length + 321 ≤ Usize.max) : (D.ask r (.inr (some y)) t.signers.toList).serve D.host w =
      (fun ρ => (enc ph.signers ρ, after [] r (.inr (decode ph y)) t.signers.toList ρ w)) <$>
        Control.round D.F D.T D.N r (.inr (decode ph y)) t.signers.toList :=
  ask_serve D (fun l w => ∀ j ∈ l, ¬ w.corrupt j ∧ w.run j r = ph)
    (fun j l w h => forwards_message D (h j (by simp)).1 (h j (by simp)).2 busy short)
    (fun j l w y hj h i hi => by
      obtain ⟨b1, -, -, b4⟩ := upd_frame (cs := []) (r := r) (x := .inr (decode ph _)) j y w
      rw [b1, (b4 i fun e => hj (e ▸ hi)).1]; exact h i (by simp [hi])) _ (nodup_toList _) w
    fun j hj => ⟨clean j (mem_toList.1 hj), run j (mem_toList.1 hj)⟩
theorem passes_of {w w' : Record} {j c} (h : w'.ready j = w.ready j) (h' : w'.file = w.file) (p : Passes w j c) : Passes w' j c := by
  unfold Passes at *
  split
  · rw [h, h']; exact p
  · trivial
theorem ask_command {w c} (run : ∀ j ∈ t.signers, w.run j r = .idle) (passes : ∀ j ∈ t.signers, Passes w j c)
    (few : w.commands.length ≤ 1000) : (D.ask r (.inl c) t.signers.toList).serve D.host w =
      (fun ρ => (enc 0 ρ, after [c] r (.inl c) t.signers.toList ρ w)) <$> Control.round D.F D.T D.N r (.inl c) t.signers.toList :=
  ask_serve D (fun l w => (∀ j ∈ l, w.run j r = .idle ∧ Passes w j c) ∧ w.commands.length + l.length ≤ 2000)
    (fun j l w h => forwards_command D (capped_short _ (by have := h.2; simp at this ⊢; omega)) (h.1 j (by simp)).2 (h.1 j (by simp)).1)
    (fun j l w y hj h => by
      obtain ⟨-, b2, b3, b4⟩ := upd_frame (cs := [c]) (r := r) (x := .inl c) j y w
      refine ⟨fun i hi => ?_, ?_⟩
      · have := b4 i fun e => hj (e ▸ hi)
        exact ⟨this.1 ▸ (h.1 i (by simp [hi])).1, passes_of this.2 b2 (h.1 i (by simp [hi])).2⟩
      · have := h.2
        rcases b3 with e | e <;> rw [e] <;> simp at this ⊢ <;> omega) _ (nodup_toList _) w
    ⟨fun j hj => ⟨run j (mem_toList.1 hj), passes j (mem_toList.1 hj)⟩, by
      have : #t.signers ≤ 128 := by simpa using t.signers.card_le_univ
      rw [length_toList]; omega⟩
end Refine.Graupel.Deliver
