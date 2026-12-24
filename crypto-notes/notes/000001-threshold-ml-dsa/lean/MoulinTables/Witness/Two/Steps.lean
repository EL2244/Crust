import MoulinTables.Witness.Two.Script
import MoulinCores.Proof.Table.Magnitudes

/-! # The steps of a script in two rounds, for lists with one signer, and small profiles -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal byMass restAtZero nearest)
open MoulinTables.Witness (Steady)
variable {p : Profile}

/-- The rest of a script, from the memory `m` and the book `B` on. -/
def after (C' : Finset p.Party) (Q : ℕ) (l : List (Memory p → Call p)) (m : Memory p) (B : Book p) : Code p (Memory p × Book p) :=
  (script l m).serve (holders C' Q) B
variable {C' : Finset p.Party} {Q : ℕ} {H : Bytes → Out} {key : Key} {P : Memory p × Book p → Vault p → Prop} {V : Vault p}
  {l : List (Memory p → Call p)} {m : Memory p} {B : Book p} {j : p.Party}
theorem around_script : around ∅ C' Q (script l {}) = after C' Q l {} {} := around_holders ..
theorem after_nil : after C' Q [] m B = pure (m, B) := rfl
theorem after_cons (x : Memory p → Call p) : after C' Q (x :: l) m B = Book.step ∅ C' Q (x m) B >>= fun r => after C' Q l (m.note (x m) r.1) r.2 := by
  simp [after, script, holders, ask]
theorem step_act (h : B.key = some key.pub) (x : Call p) : Book.step ∅ C' Q x B = B.act ∅ C' Q key.pub x := by simp only [Book.step, h]

theorem key_gives (hk : KeyTest key.2) : Gives H key (Book.step ∅ C' Q .key ({} : Book p)) V (some key.pub, { key := some key.pub, keyed := True }) := by
  simp only [Book.step, if_neg id, map_eq_pure_bind]
  exact Gives.bind (a := some key.pub) ((law_vault ..).trans (by simp only [Vault.answer, if_pos hk])) (gives_pure _)
theorem on_key (hk : KeyTest key.2) (nx : Ends H key P (after C' Q l m { key := some key.pub, keyed := True }) V) :
    Ends H key P (after C' Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact ends_bind ((key_gives hk).ends nx)
theorem at_key (hk : KeyTest key.2) (nx : Reaches H key P (after C' Q l m { key := some key.pub, keyed := True }) V) :
    Reaches H key P (after C' Q ((fun _ => .key) :: l) m {}) V := by
  rw [after_cons]; exact reaches_bind ((key_gives hk).ends nx).reaches
/-- The book with one more item. -/
def made (y : Item) (B : Book p) : Book p := { B with made := insert y B.made }
theorem on_attempt {a known} (h : B.key = some key.pub ∧ .attempt a ∉ B.made) (nx : ∀ V', Ends H key P (after C' Q l m (made (.attempt a) B)) V') :
    Ends H key P (after C' Q ((fun _ => .attempt a known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact ends_bind (ends_map fun r _ => nx _)
theorem at_attempt {a known} (h : B.key = some key.pub ∧ .attempt a ∉ B.made) {r} (hr : r ∈ (Vault.answer key (.attempt a known) V).support)
    (nx : Reaches H key P (after C' Q l m (made (.attempt a) B)) r.2) : Reaches H key P (after C' Q ((fun _ => .attempt a known) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  exact reaches_bind (reaches_map ⟨r, by rwa [law_vault], nx⟩)
theorem on_coin {n} (h : B.key = some key.pub ∧ .coin n ∉ B.made)
    (nx : ∀ V', V'.attempts = V.attempts → Ends H key P (after C' Q l m (made (.coin n) B)) V') :
    Ends H key P (after C' Q ((fun _ => .coin n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_neg h.2]
  refine ends_bind (ends_map fun r hr => nx _ ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
theorem on_commit {a split} (h : B.key = some key.pub ∧ .attempt a ∈ B.made ∧ a ∉ B.committed ∧ B.tries < Q ∧ split.Sums ∅ a)
    (nx : Ends H key P (after C' Q l m { B with committed := insert a B.committed, tries := B.tries + 1 }) V) :
    Ends H key P (after C' Q ((fun _ => .commit a split) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_pos h.2]
  refine ends_bind (ends_map fun r hr => ?_)
  rw [law_vault] at hr
  obtain ⟨_, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact nx
/-- The mark that a pass gives. -/
def fresh : Item → Mark | .attempt _ => .waits | _ => .free
theorem on_hold {y} (h : B.key = some key.pub ∧ j ∈ p.preparers ∧ y ∈ B.made ∧ B.mark j y = none)
    (nx : Ends H key P (after C' Q l m (B.setMarks j (update (B.mark j) y (some (fresh y))))) V) :
    Ends H key P (after C' Q ((fun _ => .hold j y) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, sdiff_empty, if_pos h.2]
  exact ends_bind (ends_pure (by cases y <;> exact nx))
theorem on_take {a} (h : B.key = some key.pub ∧ B.mark j (.attempt a) = some .waits ∧ a ∈ B.committed) (nx : Ends H key P (after C' Q l m
      { B.setMarks j (update (B.mark j) (.attempt a) (some .free)) with took := update B.took j (update (B.took j) a 0) }) V) :
    Ends H key P (after C' Q ((fun _ => .take j a 0) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, if_pos h.2]
  exact ends_bind (ends_pure nx)
theorem on_ask {n} (r : Record p) (a : Name) (c : Chal) (h : B.key = some key.pub ∧ B.records n = some r ∧
      r.list.positions[r.asked]? = some ⟨a, 0, a⟩ ∧ r.ready[r.asked]? = some c ∧ ¬ r.passed)
    (nx : Ends H key P (after C' Q l { m with outs := m.outs ++ [shown key V c a] }
      { B.note n { r with asked := r.asked + 1, passed := (shown key V c a).2.isSome } with
        passed := if (shown key V c a).2.isSome then insert a B.passed else B.passed }) V) :
    Ends H key P (after C' Q ((fun _ => .ask n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, Option.elim_some, h.2.2.1, h.2.2.2.1, if_neg h.2.2.2.2]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]; exact nx
theorem on_ask_late {n} (r : Record p) (h : B.key = some key.pub ∧ B.records n = some r ∧ r.passed)
    (nx : Ends H key P (after C' Q l m B) V) : Ends H key P (after C' Q ((fun _ => .ask n) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, Option.elim_some]
  split
  · rw [if_pos h.2.2]; exact ends_bind (ends_pure nx)
  · exact ends_bind (ends_pure nx)
theorem on_reclaim_not {n i} (o : Open p) (h : B.key = some key.pub ∧ B.lists j n = some o ∧
      ¬ (j ∈ C' ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ B.passed)) (nx : Ends H key P (after C' Q l m B) V) :
    Ends H key P (after C' Q ((fun _ => .reclaim j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, if_neg fun e : _ ∧ _ => h.2.2 e.2]
  exact ends_bind (ends_pure nx)
theorem on_reclaim {n i} (o : Open p) (h : B.key = some key.pub ∧ B.lists j n = some o ∧ i < o.sent ∧
      (j ∈ C' ∨ ∃ x ∈ o.view.list.positions[i]?, x.attempt ∈ B.passed))
    (nx : Ends H key P (after C' Q l m (B.leave j n fun y => ∃ x ∈ o.view.list.positions.drop (i + 1), y = .attempt x.attempt)) V) :
    Ends H key P (after C' Q ((fun _ => .reclaim j n i) :: l) m B) V := by
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.1, if_pos h.2.2]
  exact ends_bind (ends_pure nx)

/-- The list of `j` alone, with `w* = 0` at each position. -/
def alone (j : p.Party) (msg : Bytes) (n : Name) (xs : List Name) : Listing p := ⟨{j}, msg, n, xs.map fun a => ⟨a, 0, a⟩⟩
/-- List, and Answer on all positions. -/
def serve (j : p.Party) (msg : Bytes) (n : Name) (xs : List Name) : List (Memory p → Call p) :=
  [fun _ => .list j (alone j msg n xs), fun m => .step j n m.toss xs.length]
/-- What the two calls leave. -/
structure Served (j : p.Party) (msg : Bytes) (n : Name) (xs : List Name) (c : Chal) (B B' : Book p) : Prop where
  key : B'.key = B.key
  took : B'.took = B.took
  passed : B'.passed = B.passed
  record : ∃ r, B'.records = update B.records n (some r) ∧ r.list = alone j msg n xs ∧ r.ready = xs.map (fun _ => c) ∧ r.asked = 0 ∧ ¬ r.passed
  list : ∃ o, B'.lists j = update (B.lists j) n (some o) ∧ o.view.list = alone j msg n xs ∧ o.sent = xs.length
  others : ∀ i, i ≠ j → B'.mark i = B.mark i
  mark : ∀ y, B'.mark j y = if y = .coin n then some .spent else if ∃ a ∈ xs, y = .attempt a then some (.listed n) else B.mark j y

theorem on_serve {msg n xs} {c : Chal} (hc : Steady H key msg c) (h : B.key = some key.pub ∧ j ∈ p.preparers ∧ p.T = 1 ∧ xs ≠ [] ∧ xs.length ≤ 16 ∧
      xs.Nodup ∧ B.mark j (.coin n) = some .free ∧ ∀ a ∈ xs, B.mark j (.attempt a) = some .free ∧ B.took j a = 0)
    (nx : ∀ V' B' m', Same V V' → Served j msg n xs c B B' → m'.outs = m.outs → Ends H key P (after C' Q l m' B') V') :
    Ends H key P (after C' Q (serve j msg n xs ++ l) m B) V := by
  obtain ⟨hk, hj, hT, ne, len, nodup, coin, free⟩ := h
  have ln : (alone j msg n xs).positions.length = xs.length := by simp [alone]
  have nm : (alone j msg n xs).positions.map (·.attempt) = xs := by simp [alone, Function.comp_def]
  have e₁ : (alone j msg n xs).signers = {j} := rfl
  have e₂ : (alone j msg n xs).coin = n := rfl
  have e₃ : (alone j msg n xs).msg = msg := rfl
  have tk : ∀ x ∈ (alone j msg n xs).positions, x.kit = x.attempt ∧ B.mark j (.attempt x.attempt) = some .free ∧ B.took j x.attempt = x.commit :=
    fun x hx => by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨rfl, free y hy⟩
  have pos : 0 < xs.length := List.length_pos_iff.2 ne
  simp only [serve, List.cons_append, List.nil_append]
  have agreed (B : Book p) (o : Open p) (e : o.view.list = alone j msg n xs) : (B.send j n o).Agreed ∅ o.view := fun i hi => by
    obtain rfl : i = j := by simpa [e, e₁] using hi
    simp [Book.send]
  -- List
  rw [after_cons, step_act hk]; simp only [Book.act, nm, e₂]
  rw [if_pos ⟨by simp [e₁, hj], by simp [e₁, hT], by simp [e₁], ne, len, nodup, coin, tk⟩, if_pos (agreed _ _ rfl)]
  refine ends_bind (ends_map fun y hy => ?_)
  rw [law_vault] at hy
  rw [(PMF.mem_support_pure_iff _ _).1 hy]
  -- Answer
  rw [after_cons, step_act (by simpa [Book.note, Book.send, Book.setMarks] using hk)]
  simp only [Book.act, Memory.note, Book.note, Book.send, Book.setMarks, update_self, Option.elim_some, if_true, List.nil_append, zero_add, e₂]
  rw [if_pos ⟨ln.ge, pos⟩]
  refine ends_bind (ends_bind ((ends_picks (l := alone j msg n xs) hc _ _ fun i hi => by simp at hi; omega).mono fun a V₁ ⟨e, s₁⟩ => ?_))
  have fm : (a.filterMap id) = xs.map fun _ => c := by
    rw [e, List.filterMap_map, List.map_const']; simp [List.filterMap_eq_map']
  rw [if_neg (by simp [e]), fm, if_pos ⟨fun i hi => by rw [show i = j by simpa [e₁] using hi]; simp, trivial⟩]
  exact ends_pure (nx _ _ _ s₁ ⟨rfl, rfl, rfl, ⟨_, update_idem .., rfl, rfl, rfl, id⟩, ⟨_, by simp only [update_self, update_idem]; rfl, rfl, rfl⟩,
    fun i hi => update_of_ne hi .., fun y => by simp only [update_self]⟩ rfl)
/-- A list that names an attempt that is not free is refused, and nothing can be asked of it. -/
theorem on_refused {msg n xs} (a : Name) (h : B.key = some key.pub ∧ a ∈ xs ∧ B.mark j (.attempt a) ≠ some .free ∧ B.lists j n = none ∧ B.records n = none)
    (nx : Ends H key P (after C' Q l m B) V) : Ends H key P (after C' Q (serve j msg n xs ++ (fun _ => .ask n) :: l) m B) V := by
  simp only [serve, List.cons_append, List.nil_append]
  rw [after_cons, step_act h.1]; simp only [Book.act]
  rw [if_neg fun e => h.2.2.1 (e.2.2.2.2.2.2.2 ⟨a, 0, a⟩ (List.mem_map.2 ⟨a, h.2.1, rfl⟩)).2.1]
  refine ends_bind (ends_pure ?_)
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.2.2.1, Option.elim_none]
  refine ends_bind (ends_pure ?_)
  rw [after_cons, step_act h.1]; simp only [Book.act, h.2.2.2.2, Option.elim_none]
  exact ends_bind (ends_pure nx)

/-! ## Small profiles, and an attempt that always passes -/
/-- On row 2 with `p' = 101`, all `n + 1` holders prepare and stand on each panel, and one of them signs. No party is corrupt. -/
abbrev few (n : ℕ) : Profile where
  N := n + 1
  f := 0
  T := 1
  T₁ := n + 1
  T₂ := n + 1
  seeds := 0
  preparers := univ
  wide _ _ := univ
  narrow _ _ := univ
  dev := (10 ^ 6, 10 ^ 6)
  rank _ _ j := j.castLE (by norm_num)
  row := .two
  digit := 101
/-- All bounds on a profile hold but the one on two signer sets, which alone reads `T`. -/
def OkButOverlap (p : Profile) : Prop := ∃ T, Profile.Ok { p with T }
theorem few_ok {n : ℕ} (hn : n ≤ 255) : Profile.Ok { few n with T := n + 1 } := by
  have s₁ : Row.two.smooth₁ ≤ 10 ^ 11 := by norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have s₂ : Row.two.smooth₂ ≤ 10 ^ 11 := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]
  have one : (1 : ℝ) ≤ (n + 1 - 0 : ℕ) := by simp
  exact ⟨by simp, ⟨by simp; omega, ⟨nofun, by norm_num, by norm_num, nofun⟩, by simp, by simp⟩, fun _ => ⟨fun _ => by simp, fun _ => by simp⟩,
    ⟨by norm_num, by norm_num, by dsimp only; nlinarith, by dsimp only; nlinarith⟩, fun _ _ => Fin.castLE_injective (by norm_num)⟩
theorem one_ok : (few 0).Ok := few_ok (by norm_num)
/-- Party 0 holds the whole nonce. -/
def points (n : ℕ) : Split (few n) := ⟨fun j _ => if j = 0 then 1 else 0, 0, fun j _ => if j = 0 then 1 else 0, 0, 0, 0⟩
theorem points_sums (n a : ℕ) : (points n).Sums ∅ a := ⟨fun _ => by simp [points], fun _ => by simp [points]⟩

theorem top_mass : Row.two.highMasses (Fin.last _) ≠ 0 := by
  have l : Row.two.circle ≤ 3 := by norm_num [Row.circle, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have e : (1 / 27 : ℝ) ≤ Real.exp (-(Row.two.circle / Row.two.cells)) ^ 14 := by
    rw [← Real.exp_nat_mul]
    refine le_trans ?_ (Real.exp_le_exp.2 (show (-((3 : ℕ) * 1) : ℝ) ≤ _ by simp only [Row.cells]; push_cast; linarith))
    rw [Real.exp_neg, one_div, Real.exp_nat_mul]
    exact inv_anti₀ (by positivity) ((pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (show _ ≤ (3 : ℝ) by norm_num)) 3).trans (by norm_num))
  rw [Row.highMasses, restAtZero, if_neg (by decide), if_pos (Fin.val_last _), nearest, Ne, Nat.floor_eq_zero, not_lt]
  simp only [Fin.val_last, show Row.two.top = 14 from rfl, Row.cells] at e ⊢
  push_cast at e ⊢; linarith
theorem top_coin : ∃ E ∈ Row.two.coin.support, E.2 = 14 := by
  obtain ⟨lo, hlo⟩ := (Row.two.above 1 Row.two.digits).support_nonempty
  have s : ∑ j, Row.two.highMasses j ≠ 0 := fun h => top_mass (sum_eq_zero_iff.1 h _ (mem_univ _))
  refine ⟨((0 : Fin 2).val + lo, (Fin.last Row.two.top).val), ?_, rfl⟩
  simp only [Row.coin, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  refine ⟨0, PMF.mem_support_uniformOfFintype _, lo, hlo, Fin.last _, ?_, rfl⟩
  rw [PMF.mem_support_iff, MoulinCores.byMass_apply _ s]
  exact ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 top_mass, ENNReal.natCast_ne_top _⟩
/-- An attempt whose `E_hi` has its last value passes at each index. -/
theorem top_passes {m : ℕ} {t : Attempt .two m} (h : t.coin.2 = 14) (j : ℤ) : t.Passes j := by
  simp only [Attempt.Passes, h, Row.cells, Row.k₀]; push_cast; omega
theorem sure_attempt {n : ℕ} (key : Key) (a : Name) (known) (V : Vault (few n)) : ∃ r ∈ (Vault.answer key (.attempt a known) V).support,
    ∃ t, r.2.attempts = update V.attempts a t ∧ t.coin.2 = 14 := by
  obtain ⟨E, hE, e⟩ := top_coin
  obtain ⟨x, hx⟩ := Row.two.table.support_nonempty
  simp only [Vault.answer, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  exact ⟨_, ⟨x, hx, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE,
    0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, rfl⟩, _, rfl, e⟩
theorem shown_sure {n : ℕ} {key : Key} {V : Vault (few n)} {a : Name} (h : (V.attempts a).coin.2 = 14) (c : Chal) :
    shown key V c a = ((V.attempts a).value c, some ((V.attempts a).mask + modq (scale c key.2.1))) := congrArg _ (if_pos (top_passes h _))

end MoulinTables.Two.Witness
