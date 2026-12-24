import LargeTables.Witness.Controls.SignerScript

/-! # The steps of a script, for lists with one signer and one attempt -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position KeyTest)
open MoulinTables.Witness (Steady)
open MoulinCores (Chal)
variable {p : Profile}

/-- The rest of a script, from the memory m and the book B on. -/
def after (T : Item → Prop) (Q : ℕ) (l : List (Memory p → Call p)) (m : Memory p) (B : Book p) : Code p (Memory p × Book p) :=
  (script l m).serve (changed T Q) B
variable {T : Item → Prop} {Q : ℕ} {H : Bytes → Out} {key : Key} {P : Memory p × Book p → Vault p → Prop} {V : Vault p}
  {l : List (Memory p → Call p)} {m : Memory p} {B : Book p} {j : p.Party}
theorem after_nil : after T Q [] m B = pure (m, B) := rfl
theorem after_cons (x : Memory p → Call p) : after T Q (x :: l) m B =
    Book.step ∅ Q (x m) B >>= fun r => after T Q l (m.note (x m) r.1) (soften T r.2) := by
  simp [after, script, changed, ask]
theorem step_act (h : B.key = some key.pub) (x : Call p) : Book.step ∅ Q x B = B.act ∅ Q key.pub x := by simp only [Book.step, h]

theorem key_gives (hk : KeyTest key.2) : Gives H key (Book.step ∅ Q .key ({} : Book p)) V (some key.pub, { key := some key.pub, keyed := True }) := by
  simp only [Book.step, if_neg id, map_eq_pure_bind]
  exact Gives.bind (a := some key.pub) ((law_vault ..).trans (by simp only [Vault.answer, if_pos hk])) (gives_pure _)
theorem on_key (hk : KeyTest key.2) (nx : Ends H key P (after T Q l m { key := some key.pub, keyed := True }) V) :
    Ends H key P (after T Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact ends_bind ((key_gives hk).ends nx)
theorem at_key (hk : KeyTest key.2) (nx : Reaches H key P (after T Q l m { key := some key.pub, keyed := True }) V) :
    Reaches H key P (after T Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact reaches_bind ((key_gives hk).ends nx).reaches
/-- The book with one more item. -/
def made (y : Item) (B : Book p) : Book p := { B with made := insert y B.made }
theorem on_nonce {a} (h : B.key = some key.pub ∧ .attempt a ∉ B.made) (nx : ∀ V', Ends H key P (after T Q l m (soften T (made (.attempt a) B))) V') :
    Ends H key P (after T Q ((fun _ => .nonce a) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
theorem at_nonce {a} (h : B.key = some key.pub ∧ .attempt a ∉ B.made) {r} (hr : r ∈ (Vault.answer key (.nonce a) V).support)
    (nx : Reaches H key P (after T Q l m (soften T (made (.attempt a) B))) r.2) : Reaches H key P (after T Q ((fun _ => .nonce a) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact reaches_bind (reaches_map ⟨r, by rwa [law_vault], nx⟩)
theorem on_kit {κ} (h : B.key = some key.pub ∧ .kit κ ∉ B.made) (nx : ∀ V', Ends H key P (after T Q l m (soften T (made (.kit κ) B))) V') :
    Ends H key P (after T Q ((fun _ => .kit κ) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
theorem at_kit {κ} (h : B.key = some key.pub ∧ .kit κ ∉ B.made) {r} (hr : r ∈ (Vault.answer key (.kit κ) V).support)
    (nx : Reaches H key P (after T Q l m (soften T (made (.kit κ) B))) r.2) : Reaches H key P (after T Q ((fun _ => .kit κ) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact reaches_bind (reaches_map ⟨r, by rwa [law_vault], nx⟩)
theorem on_coin {n} (h : B.key = some key.pub ∧ .coin n ∉ B.made)
    (nx : ∀ V', Alike V V' → Ends H key P (after T Q l m (soften T (made (.coin n) B))) V') :
    Ends H key P (after T Q ((fun _ => .coin n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  refine ends_bind (ends_map fun r hr => nx _ ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, rfl, rfl⟩
theorem on_commit {a split} (h : B.key = some key.pub ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums ∅ a)
    (nx : Ends H key P (after T Q l m (soften T { B with committed := insert a B.committed, tries := B.tries + 1 })) V) :
    Ends H key P (after T Q ((fun _ => .commit a split) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act]
  rw [if_pos (by first | exact h.2 | exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩)]
  refine ends_bind (ends_map fun r hr => ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nx
/-- The mark that a pass gives. -/
def fresh : Item → Mark | .attempt _ => .waits | _ => .free
theorem on_hold {y} (h : B.key = some key.pub ∧ y ∈ B.made ∧ B.mark j y = none) (nx : Ends H key P (after T Q l m
      (soften T (B.setMarks j (update (B.mark j) y (some (fresh y)))))) V) : Ends H key P (after T Q ((fun _ => .hold j y) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_pos (And.intro (notMem_empty j) h.2)]
  exact ends_bind (ends_pure (by cases y <;> exact nx))
theorem on_take {a} (h : B.key = some key.pub ∧ B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed) (nx : Ends H key P (after T Q l m
      (soften T { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a 0) })) V) :
    Ends H key P (after T Q ((fun _ => .take j a 0) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_pos h.2]
  exact ends_bind (ends_pure nx)
theorem on_ask {n a κ} (r : Record p) (c : Chal) (h : B.key = some key.pub ∧ B.records n = some r ∧ r.list.positions[r.asked]? = some ⟨a, 0, κ⟩ ∧
      r.numbers[r.asked]? = some (c, number key V c a κ) ∧ r.asked < r.ready ∧ r.passed = none)
    (nx : Ends H key P (after T Q l { m with outs := m.outs ++ [shown key V c a κ] }
      (soften T (B.note n { r with asked := r.asked + 1, passed := (shown key V c a κ).map fun _ => r.asked }))) V) :
    Ends H key P (after T Q ((fun _ => .ask n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, Option.elim_some, h.2.2.1, h.2.2.2.1, if_pos h.2.2.2.2]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact nx

/-- The list of j alone, with w* = 0. -/
def alone (j : p.Party) (msg : Bytes) (n a κ : Name) : Listing p := ⟨{j}, msg, n, [⟨a, 0, κ⟩]⟩
/-- List, Number and Release. -/
def serve (j : p.Party) (msg : Bytes) (n a κ : Name) : List (Memory p → Call p) :=
  [fun _ => .list j (alone j msg n a κ), fun m => .number j n m.toss, fun m => .release j n m.last 1]
/-- What the three calls leave, with no chain. -/
structure Served (T : Item → Prop) (j : p.Party) (L : Listing p) (y : Chal × Long) (B B' : Book p) : Prop where
  key : B'.key = B.key
  took : B'.took = B.took
  record : ∃ r, B'.records = update B.records L.coin (some r) ∧ r.list = L ∧ r.numbers = [y] ∧ r.ready = 1 ∧ r.asked = 0 ∧ r.passed = none
  others : ∀ i y, i ≠ j → B'.mark i y = (B.mark i y).map (soft T y)
  spent : ∀ y ∈ L.all, B'.mark j y = some (soft T y .spent)
  rest : ∀ y ∉ L.all, B.mark j y = some .free → B'.mark j y = some .free
  lists : ∀ n ≠ L.coin, B'.lists j n = B.lists j n

theorem on_serve {msg n a κ} {c : Chal} (hc : Steady H key msg c) (h : B.key = some key.pub ∧ p.T = 1 ∧ p.chain = false ∧
      B.mark j (.coin n) = some .free ∧ B.mark j (.attempt a) = some .free ∧ B.mark j (.kit κ) = some .free ∧ B.took j a = 0)
    (nx : ∀ V' B' m', Alike V V' → Served T j (alone j msg n a κ) (c, number key V c a κ) B B' →
      m'.outs = m.outs → m'.all = m.all ++ [number key V c a κ] → Ends H key P (after T Q l m' B') V') :
    Ends H key P (after T Q (serve j msg n a κ ++ l) m B) V := by
  obtain ⟨hk, hT, hch, coin, att, kit, took⟩ := h
  have e₁ : (alone j msg n a κ).signers = {j} := rfl
  have e₂ : (alone j msg n a κ).coin = n := rfl
  have e₃ : (alone j msg n a κ).msg = msg := rfl
  have e₄ : (alone j msg n a κ).positions = [⟨a, 0, κ⟩] := rfl
  have e₅ : ∀ y, y ∈ (alone j msg n a κ).all ↔ y = .coin n ∨ y = .attempt a ∨ y = .kit κ := fun y => by
    simp [Listing.all, alone, MoulinTables.Listing.items]
  have nd : (alone j msg n a κ).items.Nodup := by simp [alone, MoulinTables.Listing.items]
  simp only [serve, List.cons_append, List.nil_append]
  generalize alone j msg n a κ = L at *
  subst e₂ e₃
  have agreed (B : Book p) (o : Open p) (e : o.view.list = L) : (B.send j L.coin o).Agreed ∅ o.view := fun i hi => by
    obtain rfl : i = j := by simpa [e, e₁] using hi
    simp [Book.send]
  -- List
  rw [after_cons, step_act hk]; simp only [Book.act]
  rw [if_pos ⟨by simp [e₁, hT], by simp [e₁], by simp [e₄], by simp [e₄, Profile.most, hch], nd,
    fun y hy => by rcases (e₅ y).1 hy with rfl | rfl | rfl <;> assumption, by simp [e₄, took]⟩, if_pos (agreed _ _ rfl)]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]
  -- Number
  rw [after_cons, step_act (by simpa [soften, Book.note, Book.send, Book.setMarks] using hk)]
  simp only [Book.act, Memory.note, soften, Book.note, Book.send, Book.setMarks, update_self, Option.elim_some, if_true, e₄, List.length_singleton,
    List.range_one, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine ends_bind ((ends_pick (V := V) (i := 0) hc _ (by simp [e₄])).mono fun x V₁ ⟨e, s₁⟩ => ?_)
  subst e
  refine ends_bind ?_
  rw [if_neg (by simp), if_pos (by
    intro i hi; obtain rfl : i = j := by simpa [e₁] using hi
    simp)]
  simp only [List.filterMap_cons, id, List.filterMap_nil, List.zip_cons_cons, List.zip_nil_left, List.mapM_cons, List.mapM_nil, bind_assoc, pure_bind]
  refine ends_bind (α := Long) (Gives.ends (a := number key V c a κ) ((law_vault ..).trans (by rw [← s₁.number]; rfl)) (ends_pure ?_))
  -- Release
  rw [after_cons, step_act (by simpa using hk)]
  simp only [Book.act, Book.next, Memory.note, soften, Book.note, Book.send, Book.setMarks, update_self, Option.bind_some, View.sent, List.sum_nil, e₄,
    List.length_singleton, hch]
  rw [if_pos (by simp)]
  simp only [Option.elim_some, update_self, if_true, List.nil_append, Bool.false_eq_true, if_false]
  rw [if_pos ⟨by
    intro i hi; obtain rfl : i = j := by simpa [e₁] using hi
    simp, by simp, by simp⟩]
  refine ends_bind (ends_pure (nx _ _ _ s₁ ⟨rfl, rfl, ⟨_, by simp only [soften, Book.leave, Book.setMarks, update_idem]; rfl, rfl, rfl, ?_, rfl, rfl⟩,
    fun i y hi => ?_, fun y hy => ?_, fun y hy f => ?_, fun n hn => ?_⟩ rfl rfl))
  · simp [View.sent]
  · simp [soften, Book.leave, Book.setMarks, update_of_ne hi, Function.comp_def, soft_soft]
  · simp [soften, Book.leave, Book.setMarks, hy, soft]
  · simp [soften, Book.leave, Book.setMarks, hy, soft, f]
  · simp [soften, Book.leave, Book.setMarks, update_of_ne hn]
/-- If an item of the list is not free, the three calls and an ask are refused. -/
theorem on_refused {msg n a κ} (y : Item) (h : B.key = some key.pub ∧ y ∈ (alone j msg n a κ).all ∧ B.mark j y ≠ some .free ∧ B.lists j n = none ∧
      B.records n = none) (nx : P (m, B) V) : Ends H key P (after (fun _ => False) Q (serve j msg n a κ ++ [fun _ => .ask n]) m B) V := by
  simp only [serve, List.cons_append, List.nil_append]
  rw [after_cons, step_act h.1]; simp only [Book.act, soften_false]
  rw [if_neg fun e => h.2.2.1 (e.2.2.2.2.2.1 y h.2.1)]
  refine ends_bind (ends_pure ?_)
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.2.2.1, Option.elim_none, soften_false]
  refine ends_bind (ends_pure ?_)
  rw [after_cons, step_act h.1]; simp only [Book.act, Book.next, h.2.2.2.1, Option.bind_none, Option.elim_none, soften_false]
  refine ends_bind (ends_pure ?_)
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.2.2.2, Option.elim_none, soften_false]
  exact ends_bind (ends_pure (ends_pure nx))

end LargeTables.Witness.Controls
