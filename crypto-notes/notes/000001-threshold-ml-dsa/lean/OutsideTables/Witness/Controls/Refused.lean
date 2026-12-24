import OutsideTables.Witness.Controls.Sets

/-! # Refused calls of a script, beside the true signers -/
noncomputable section
namespace OutsideTables.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position Fp)
variable {p : Profile} {Cs : Finset p.Holder} {Q : ℕ} {H : Bytes → Out} {key : Key} {P : Memory p × Book p → Vault p → Prop} {V : Vault p}
  {l : Steps p} {m : Memory p} {B : Book p} {j : p.Holder} {n i : ℕ} {o : Open p}

theorem no_join {b} (h : B.key = some key.pub ∧ ¬ ∃ x ∈ B.orders b, x.Fits ∧ j ∈ x.signers ∧ B.newest j = some (x.salt j))
    (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q ((fun _ => .join j b) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_pure nx)
theorem no_take {b} (h : B.key = some key.pub ∧ b ∉ B.live j) (nx : Ends H key P (after none Cs Q l m B) V) :
    Ends H key P (after none Cs Q ((fun _ => .take j b 0 0) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_pure nx)
theorem no_list {msg pairs named} (h : B.key = some key.pub ∧ ∃ y ∈ (B.listing j n msg pairs).items, B.mark j y ≠ .free ∨ B.setOf y ≠ B.setOf (.coin n))
    (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q ((fun _ => .list j n msg pairs named) :: l) m B) V := by
  obtain ⟨k, y, hy, h⟩ := h
  rw [after_cons, step_act k, actBy_none]; simp only [Book.act]
  rw [if_neg fun e => h.elim (· (e.2.2.2.2 y hy).1) (· (e.2.2.2.2 y hy).2)]
  exact ends_bind (ends_pure nx)
theorem no_ask (h : B.key = some key.pub ∧ ∀ t ∈ B.records n, ∀ y ∈ t.masks i, ∃ j ∈ t.list.signers \ Cs, .answer t.list i y.1 y.2 ∉ B.called j)
    (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q ((fun _ => .ask n i) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act]
  cases e : B.records n with
  | none => exact ends_bind (ends_pure nx)
  | some t => cases e' : t.masks i with
    | none => simp only [Option.elim_some, e']; exact ends_bind (ends_pure nx)
    | some y =>
      obtain ⟨a, ha, hn⟩ := h.2 t e y e'
      simp only [Option.elim_some, e']
      rw [if_neg fun k => hn (k.2 a ha)]; exact ends_bind (ends_pure nx)
/-- A request on a list that is not open changes nothing. -/
theorem off {x : Memory p → Call p} (h : B.key = some key.pub ∧ B.lists j n = none) (hx : (∃ e, x m = .seeds j n e) ∨ x m = .mask j n i ∨ (∃ v, x m = .open j n i v) ∨
    x m = .answer j n i ∨ ∃ b, x m = .show j n i b) (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q (x :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]
  generalize x m = y at hx
  rcases hx with ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ | rfl | ⟨_, rfl⟩ <;> simp only [Book.act, Book.onList, h.2] <;> exact ends_bind (ends_pure nx)
theorem off_respond (h : B.key = some key.pub ∧ B.lists j n = none) (nx : Ends H key P (after none Cs Q l (m.ok False) B) V) :
    Ends H key P (after none Cs Q ((fun _ => .respond j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act, Book.onList, h.2]
  exact ends_bind (ends_pure nx)
theorem shut_seeds {e} (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ ¬ B.Lets (.seeds j n e))
    (nx : Ends H key P (after none Cs Q l m (left B j n fun _ => False)) V) : Ends H key P (after none Cs Q ((fun _ => .seeds j n e) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none, letsBy_none]; simp only [Book.act, Book.onList, ho, Option.elim_some, h.2, and_false, if_false]
  exact ends_bind (ends_pure nx)
theorem shut_mask (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ o.seeds = none)
    (nx : Ends H key P (after none Cs Q l m (left B j n fun _ => False)) V) : Ends H key P (after none Cs Q ((fun _ => .mask j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act, ho, Option.elim_some, h.2]
  exact ends_bind (ends_pure nx)
theorem shut_answer {π v} (ho : B.lists j n = some o) (hπ : o.picks[i]? = some π) (hv : o.told i = some v) (h : B.key = some key.pub ∧ i ≠ 0 ∧ i - 1 ∉ o.refused)
    (nx : Ends H key P (after none Cs Q l m (left B j n fun _ => False)) V) : Ends H key P (after none Cs Q ((fun _ => .answer j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act, Book.onList, ho, Option.elim_some, hπ, hv, h.2.1, h.2.2, or_false, and_false, if_false]
  exact ends_bind (ends_pure nx)
theorem shut_respond (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ i ∉ o.answered)
    (nx : Ends H key P (after none Cs Q l (m.ok False) (left B j n fun _ => False)) V) : Ends H key P (after none Cs Q ((fun _ => .respond j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none]; simp only [Book.act, Book.onList, ho, Option.elim_some, if_neg h.2]
  exact ends_bind (ends_pure nx)
theorem shut_show {b} (ho : B.lists j n = some o) (h : B.key = some key.pub ∧ ¬ B.Lets (.show j n i b))
    (nx : Ends H key P (after none Cs Q l m (left B j n fun _ => False)) V) : Ends H key P (after none Cs Q ((fun _ => .show j n i b) :: l) m B) V := by
  rw [after_cons, step_act h.1, actBy_none, letsBy_none]; simp only [Book.act, Book.onList, ho, Option.elim_some, h.2, and_false, if_false]
  exact ends_bind (ends_pure nx)
theorem no_listing {msg xs} (h : B.key = some key.pub ∧ B.lists j n = none ∧ ∃ y ∈ (B.listing j n msg xs).items, B.mark j y ≠ .free ∨ B.setOf y ≠ B.setOf (.coin n))
    (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q (listing j n msg xs ++ l) m B) V :=
  no_list ⟨h.1, h.2.2⟩ (off (i := 0) ⟨h.1, h.2.1⟩ (.inl ⟨_, rfl⟩) nx)
theorem no_testing {k} (h : B.key = some key.pub ∧ B.lists j n = none ∧ ∀ t ∈ B.records n, ∀ y ∈ t.masks i, ∃ j ∈ t.list.signers \ Cs, .answer t.list i y.1 y.2 ∉ B.called j)
    (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q (testing j n i k ++ l) m B) V :=
  off ⟨h.1, h.2.1⟩ (.inr (.inr (.inl ⟨_, rfl⟩))) (off ⟨h.1, h.2.1⟩ (.inr (.inr (.inr (.inl rfl)))) (no_ask ⟨h.1, h.2.2⟩ nx))
theorem no_single {msg a κ k} (h : B.key = some key.pub ∧ B.lists j n = none ∧ B.records n = none ∧
      ∃ y ∈ (B.listing j n msg [(a, κ)]).items, B.mark j y ≠ .free ∨ B.setOf y ≠ B.setOf (.coin n))
    (nx : Ends H key P (after none Cs Q l m B) V) : Ends H key P (after none Cs Q (single j n msg a κ k ++ l) m B) V := by
  rw [single, List.append_assoc, List.cons_append]
  exact no_listing ⟨h.1, h.2.1, h.2.2.2⟩ (off ⟨h.1, h.2.1⟩ (.inr (.inl rfl)) (no_testing ⟨h.1, h.2.1, by simp [h.2.2.1]⟩ nx))
theorem on_nil {r} (h : P (m, B) V) : Ends H key P (after r Cs Q [] m B) V := ends_pure h
theorem last_single {msg a κ k} (h : B.key = some key.pub ∧ B.lists j n = none ∧ B.records n = none ∧
      ∃ y ∈ (B.listing j n msg [(a, κ)]).items, B.mark j y ≠ .free ∨ B.setOf y ≠ B.setOf (.coin n)) (nx : P (m, B) V) :
    Ends H key P (after none Cs Q (single j n msg a κ k) m B) V := List.append_nil (single j n msg a κ k) ▸ no_single h (on_nil nx)

end OutsideTables.Controls
