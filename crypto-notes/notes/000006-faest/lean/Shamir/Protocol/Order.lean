import Shamir.Protocol.Defs
import Rep3.Protocol.Paths
/-! What has happened when an honest member reaches a step. -/
namespace Faest.Shamir.Order
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat}

/-- The step changes no share of a wire that exists and no published value. -/
def Static : Op n → Prop
  | .input l _ => l = []
  | .layer ps .. | .settle ps .. => ps = []
  | .compare | .gamma .. | .certify .. | .verify .. | .opening .. | .give .. | .spread _ => True
  | _ => False

/-- Since the last comparison, or since the start if there are no inputs, all steps are static. -/
def Tail (inputs : Party → Nat) (l : List (Op n)) : Prop := ∃ a b, l = a ++ b ∧ (∀ op ∈ b, Static op) ∧
  (a = [] ∧ inputBits inputs = [] ∨ b.head? = some .compare)

variable {S : Settings n} {inputs : Party → Nat}

theorem opsFrom_append (before a b) : S.opsFrom inputs before (a ++ b) = S.opsFrom inputs before a ++ S.opsFrom inputs (before ++ a) b := by
  induction a generalizing before with
  | nil => simp [Settings.opsFrom]
  | cons x a ih => simp [Settings.opsFrom, ih]

theorem path_snoc (a i) : S.path inputs (a ++ [i]) = S.path inputs a ++ S.ops inputs a i := by
  simp [Settings.path, opsFrom_append, Settings.opsFrom]

theorem Tail.append {l m : List (Op n)} (h : Tail inputs l) (hm : ∀ op ∈ m, Static op) : Tail inputs (l ++ m) := by
  obtain ⟨a, b, e, s, t⟩ := h
  refine ⟨a, b ++ m, by simp [e], fun op h => (List.mem_append.1 h).elim (s op) (hm op), t.imp id fun t => ?_⟩
  cases b <;> simp_all

theorem Tail.of {l a m : List (Op n)} (hm : ∀ op ∈ m, Static op) : Tail inputs (l ++ (a ++ .compare :: m)) :=
  ⟨l ++ a, .compare :: m, by simp, by simpa [Static] using hm, .inr rfl⟩

theorem fresh_snoc (b i) : freshWires inputs (b ++ [i]) = match i with
    | .coin j => freshWires inputs b ++ [(.wire (.coin j), .F2)]
    | .mask m F => freshWires inputs b ++ [(.wire (.mask m), F)]
    | .layer ps => freshWires inputs b ++ results ps
    | _ => [] := by
  simp only [freshWires, List.foldl_append, List.foldl_cons, List.foldl_nil]; cases i <;> rfl

theorem unchecked_snoc (b i) : unchecked (b ++ [i]) = match i with | .check => [] | _ => unchecked b ++ i.products := by
  simp only [unchecked, List.foldl_append, List.foldl_cons, List.foldl_nil]; cases i <;> rfl

theorem static_reveal {op : Op n} (h : Static op) (b) : ∀ x ∈ reveal b op, Static x := by
  cases b <;> simp [reveal, h]; trivial

theorem tail_cert {b} (ih : freshWires inputs b = [] → Tail inputs (S.path inputs b)) :
    Tail inputs (S.path inputs b ++ (if (freshWires inputs b).isEmpty then [] else S.certify b 0 (freshWires inputs b) [])) := by
  split
  · next e => simpa using ih (by simpa using e)
  · exact Tail.of (a := [_]) (m := [_, _]) (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro _ (rfl | rfl) <;> trivial)

theorem tail (b) : freshWires inputs b = [] → unchecked b = [] → Tail inputs (S.path inputs b) := by
  induction b using Three.Paths.snoc_induction with
  | nil =>
    intro f _
    have e : inputBits inputs = [] := by simpa [freshWires] using f
    exact ⟨[], _, rfl, by simp [Settings.opsFrom, Static, e], .inl ⟨rfl, e⟩⟩
  | snoc b i ih =>
    intro f u
    rw [fresh_snoc] at f; rw [unchecked_snoc] at u; rw [path_snoc]
    cases i with
    | coin j => simp at f
    | mask m F => simp at f
    | layer ps =>
      simp only [List.append_eq_nil_iff, Instr.products] at f u
      exact (ih f.1 u.1).append (by simp [Settings.ops, Static, u.2])
    | check => exact Tail.of (static_reveal (by trivial) _)
    | opening x =>
      simp only [Settings.ops, ← List.append_assoc]
      exact (tail_cert (ih · (by simpa [Instr.products] using u))).append (static_reveal (by trivial) _)
    | give x =>
      simp only [Settings.ops, ← List.append_assoc]
      exact (tail_cert (ih · (by simpa [Instr.products] using u))).append (by simp [Static])

theorem certify_closed (b m f e) : ∀ x ∈ S.certify b m f e, x.isOpening = false := by simp [Settings.certify, Op.isOpening, Op.core]

theorem reveal_closed {op : Op n} (h : op.isOpening = false) (c : op.core = op) (b) : ∀ x ∈ reveal b op, x.isOpening = false := by
  have : (Op.spread op).isOpening = false := by rw [← h]; simp only [Op.isOpening, c]; rfl
  cases b <;> simp [reveal, h, this]

theorem stage_closed (b f m) : ∀ x ∈ S.stage b f m, x.isOpening = false := by
  intro x h
  simp only [Settings.stage, List.mem_append, List.mem_cons] at h
  rcases h with h | rfl | h
  · split at h
    · exact certify_closed _ _ _ _ _ h
    · split at h
      · cases h
      · exact certify_closed _ _ _ _ _ h
  · rfl
  · split at h
    · exact reveal_closed rfl rfl _ _ h
    · simp at h; subst h; rfl

theorem ops_opening {b i} {op : Op n} (h : op ∈ S.ops inputs b i) (o : op.isOpening = true) :
    i.isOpening = true ∧ ∃ m, S.ops inputs b i = (if (freshWires inputs b).isEmpty then [] else S.certify b 0 (freshWires inputs b) []) ++ m ∧
      ∀ x ∈ m, Static x := by
  cases i with
  | coin j => simp [Settings.ops] at h; subst h; cases o
  | mask m F => simp [Settings.ops] at h; subst h; cases o
  | layer ps => simp [Settings.ops] at h; rcases h with rfl | rfl <;> cases o
  | check =>
    simp only [Settings.ops, List.mem_append, List.mem_flatMap, List.mem_cons] at h
    rcases h with ⟨_, _, h⟩ | rfl | h
    · rw [stage_closed _ _ _ _ h] at o; cases o
    · cases o
    · rw [reveal_closed rfl rfl _ _ h] at o; cases o
  | opening x => exact ⟨rfl, _, rfl, static_reveal (by trivial) _⟩
  | give x => exact ⟨rfl, _, rfl, by simp [Static]⟩

theorem split_after {α : Type} {p : α → Bool} {l m a b : List α} {x : α} (e : l ++ m = a ++ x :: b) (hx : p x = true)
    (hl : ∀ z ∈ l, p z = false) : ∃ c, a = l ++ c ∧ m = c ++ x :: b := by
  induction l generalizing a with
  | nil => exact ⟨a, rfl, e⟩
  | cons z l ih =>
    cases a with
    | nil => simp at e; simp [← e.1, hl z] at hx
    | cons w a =>
      simp at e
      obtain ⟨c, h1, h2⟩ := ih e.2 fun z h => hl z (List.mem_cons_of_mem _ h)
      exact ⟨c, by simp [e.1, h1], h2⟩

theorem tail_in {b i a m} {op : Op n} (u : i.isOpening = true → unchecked b = []) (e : S.ops inputs b i = a ++ op :: m)
    (o : op.isOpening = true) : Tail inputs (S.path inputs b ++ a ++ [op]) := by
  obtain ⟨io, k, e3, st⟩ := ops_opening (op := op) (by rw [e]; simp) o
  obtain ⟨c, rfl, rfl⟩ := split_after (p := Op.isOpening) (e3.symm.trans e) o (by
    split; simp; exact certify_closed _ _ _ _)
  have := (tail_cert (S := S) (inputs := inputs) (tail b · (u io))).append (m := c ++ [op]) fun x h => st x (by simp at h ⊢; grind)
  simpa only [List.append_assoc] using this

theorem tail_at (b) (wf : ∀ x i y, b = x ++ i :: y → i.isOpening = true → unchecked x = []) {l m} {op : Op n}
    (e : S.path inputs b = l ++ op :: m) (o : op.isOpening = true) : Tail inputs (l ++ [op]) := by
  induction b using Three.Paths.snoc_induction generalizing m with
  | nil =>
    cases l with
    | nil => simp [Settings.path] at e; rw [← e.1] at o; cases o
    | cons => simp [Settings.path, Settings.opsFrom] at e
  | snoc b i ih =>
    rw [path_snoc] at e
    rcases List.append_eq_append_iff.1 e with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
    · rw [e1]; exact tail_in (wf b i [] rfl) e2 o
    · cases a with
      | nil =>
        simp only [List.nil_append, List.append_nil] at e1 e2
        simpa [e1] using tail_in (a := []) (wf b i [] rfl) e2.symm o
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at e2
        exact ih (fun x j y h => wf x j (y ++ [i]) (by simp [h])) (e2.1 ▸ e1)

variable {G : Committee n} {F : Full G} {C P D} {a : Sent n}

theorem lt_of_op {path : List (Op n)} {r op} (e : opAt path r = op) (h : op ≠ .take []) : r < path.length :=
  Classical.byContradiction fun l => h (by rw [← e]; simp [opAt, List.getElem?_eq_none (Nat.le_of_not_lt l)])

theorem wellFormed (g : F.Good C P D) : WellFormed P.inputs P.coins (Three.follow C.listing F.out.opened) :=
  g.valid.listing.wellFormed _ (Three.Paths.follow_branch ..)

theorem op_zero (g : F.Good C P D) : F.op 0 = .input (inputBits P.inputs) C.settings.first := by simp [Full.op, g.path, Choice.path, Settings.path, opAt]

/-- Before an opening there is a comparison, or there are no inputs, and only static steps follow. -/
theorem before_opening (g : F.Good C P D) {r} (o : (F.op r).isOpening = true) :
    ∃ s, s ≤ r ∧ (s = 0 ∧ inputBits P.inputs = [] ∨ s < r ∧ F.op s = .compare) ∧ ∀ u, s ≤ u → u < r → Static (F.op u) := by
  have l : r < F.path.length := lt_of_op rfl fun e => by rw [Full.op, e] at o; cases o
  have e : F.path = F.path.take r ++ F.op r :: F.path.drop (r + 1) := by simp [Full.op, opAt, l]
  obtain ⟨x, y, e1, st, t⟩ := tail_at (S := C.settings) (inputs := P.inputs) _ (fun x i y h io => by
    have := (wellFormed g).allowed x i y h
    cases i <;> first | (cases io; done) | exact this.1) ((show _ = F.path from g.path.symm).trans e) o
  have len : x.length + y.length = r + 1 := by
    rw [← List.length_append, ← e1, List.length_append, List.length_take, List.length_singleton]; omega
  have get : ∀ u, x.length ≤ u → u ≤ r → y[u - x.length]? = some (F.op u) := fun u h1 h2 => by
    rw [← List.getElem?_append_right h1, ← e1]
    have : F.path.take r ++ [F.op r] = F.path.take (r + 1) := by simp [Full.op, opAt, l]
    rw [this, List.getElem?_take, ite_eq_left (by omega)]
    simp [Full.op, opAt, show u < F.path.length by omega]
  rcases t with ⟨rfl, z⟩ | t
  · exact ⟨0, Nat.zero_le _, .inl ⟨rfl, z⟩, fun u h1 h2 => st _ (List.mem_of_getElem? (get u h1 (by omega)))⟩
  · have y0 : 0 < y.length := by cases y; cases t; simp
    have c : F.op x.length = .compare := by
      have := get x.length (Nat.le_refl _) (by omega)
      rw [Nat.sub_self, ← List.head?_eq_getElem?, t] at this
      exact (Option.some.inj this).symm
    have ne : x.length ≠ r := fun e => by rw [← e, c] at o; cases o
    exact ⟨x.length, by omega, .inr ⟨by omega, c⟩, fun u h1 h2 => st _ (List.mem_of_getElem? (get u h1 (by omega)))⟩

theorem mono {r s i} (h : s ≤ r) (x : F.reach a r i) : F.reach a s i := by
  induction h with
  | refl => exact x
  | step _ ih => exact ih x.1

theorem honest {r i} (x : F.reach a r i) : F.Honest i := mono (Nat.zero_le r) x

theorem reach_sub {b} (h : Sub a b) {r i} (x : F.reach a r i) : F.reach b r i := by
  induction r generalizing i with
  | zero => exact x
  | succ r ih =>
    refine ⟨ih x.1, x.2.1, x.2.2.1, fun j l => ?_⟩
    have := x.2.2.2 j l
    split
    · next c => rw [ite_eq_left c] at this; exact Nat.lt_of_lt_of_le this (h j i).length_le
    · next c => rw [ite_eq_right c] at this; exact ih this

theorem barrier {r i j} (e : F.op r = .compare) (x : F.reach a (r + 1) i) (hj : F.Honest j) : F.reach a r j := by
  by_cases c : j = i
  · exact c ▸ x.1
  · simpa [show F.corrupt j = false from hj] using x.2.2.2 j (by simp [e, Committee.link, Committee.keys, c])

theorem afterCompare (g : F.Good C P D) {r i} (e : F.op r = .compare) (x : F.reach a (r + 1) i) :
    supplied G P.inputs F.corrupt a = true := by
  have r0 : r ≠ 0 := fun z => by rw [z, op_zero g] at e; cases e
  simp only [supplied, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  intro c _ j _
  refine Classical.or_iff_not_imp_left.2 fun h => ?_
  have hc : F.corrupt c = true := by grind
  have hj : F.corrupt j = false := by grind
  have := (mono (show 1 ≤ r by omega) (barrier e x hj)).2.2.2 c (by rw [op_zero g]; exact (by grind : G.link (.input (inputBits P.inputs) (Op.compare).supply) c j = true))
  rw [ite_eq_left hc] at this
  cases z : a c j <;> simp_all [Committee.place]

theorem opening (g : F.Good C P D) {r i} (o : (F.op r).isOpening = true) (x : F.reach a r i) :
    supplied G P.inputs F.corrupt a = true := by
  obtain ⟨s, _, ⟨_, z⟩ | ⟨l, e⟩, _⟩ := before_opening g o
  · simp [supplied, z, Committee.link, Committee.keys]
  · exact afterCompare g e (mono l x)

theorem last_opening (g : F.Good C P D) : 0 < F.path.length ∧ (F.op (F.path.length - 1)).isOpening = true := by
  obtain ⟨i, e, o⟩ := (wellFormed g).ends
  obtain ⟨b, e⟩ := List.getLast?_eq_some_iff.1 e
  have : ∃ l op, F.path = l ++ [op] ∧ op.isOpening = true := by
    rw [g.path, Choice.path, e, path_snoc]
    cases i with
    | opening x =>
      simp only [Settings.ops, reveal]
      split
      all_goals split
      all_goals first
        | exact ⟨_, _, by simp only [← List.append_assoc]; rfl, rfl⟩
        | exact ⟨_ ++ [_], _, by simp only [List.append_assoc]; rfl, rfl⟩
        | skip
      all_goals exact ⟨(_ ++ _) ++ [_], _, by simp only [List.append_assoc]; rfl, rfl⟩
    | give x => exact ⟨_, _, by simp only [Settings.ops, ← List.append_assoc]; rfl, rfl⟩
    | _ => cases o
  obtain ⟨l, op, e, o⟩ := this
  simpa [Full.op, opAt, e] using o

end Order

theorem orderStep : OrderStep := fun _ _ _ _ _ _ _ g =>
  ⟨fun _ _ _ => Order.mono, fun _ _ _ h => Order.reach_sub h, fun _ _ _ => Order.barrier, fun _ _ => Order.afterCompare g,
   fun _ _ => Order.opening g, fun _ x => Order.opening g (Order.last_opening g).2 (Order.mono (Nat.sub_le ..) x)⟩

end Faest.Shamir
