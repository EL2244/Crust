import Graupel.Keygen.Whole.Witness.SignsSpec
import Graupel.Keygen.Whole.Witness.Claims
import Graupel.Witness.Resharing.Lift
import Graupel.Witness.Resharing.Named
/-! # Key generation: the states that parties store, and a coordinator of signing on them -/
noncomputable section
namespace Graupel.Keygen.Whole.Relay
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure Plays Conf sure_bind sure_map sure_serve_bind sure_all sure_skip)
open Graupel.Reshare.Control (Tame)
open _root_.Graupel.Keygen.Whole.Control _root_.Graupel.Keygen.Whole.Order
open Checks (primeQ)
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {w : Held}
  {g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z} {α : Type} {S : Finset Party}

/-! ## Shares modulo the primes give one polynomial modulo Q -/
theorem reduce_onto (y : (l : Fin 6) → ZMod (primeQ l)) : ∃ a : ZQ, ∀ l, reduce l a = y l := by
  have inj : Injective fun (a : ZQ) l => reduce l a := fun a b e => sub_eq_zero.1 (by_contra fun n => by
    obtain ⟨l, hl⟩ := exists_reduce n
    exact hl (by rw [map_sub, show reduce l a = reduce l b from congrFun e l, sub_self]))
  have card : Nat.card ((l : Fin 6) → ZMod (primeQ l)) ≤ Nat.card ZQ := by
    rw [Nat.card_pi, Nat.card_zmod]
    simp only [Nat.card_zmod]
    decide +kernel
  obtain ⟨a, e⟩ := (inj.bijective_of_nat_card_le card).2 y
  exact ⟨a, congrFun e⟩
theorem one_polynomial (pos : 0 < T) {κ : Made} {x : Party → RQ} (h : TrueShares T κ S x) : ∃ a : Fin (T - 1) → RQ,
    ∀ j ∈ S, x j = ringElement κ.ok + ∑ k, ((j.val + 1 : ℕ) : ZQ) ^ (k.val + 1) • a k := by
  choose f low zero value using h
  choose c hc using fun (i : Fin (T - 1)) (k : Fin 15360) => reduce_onto fun l => (f l k).coeff (i.val + 1)
  have back (v) : coefficients (coefficientElement v) = v := by
    rw [coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]
  have ok : ringElement κ.ok = coefficientElement fun k => (κ.ok k : ZQ) := by
    simp only [ringElement, RingOk.element, coefficientElement, Fintype.linearCombination_apply, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  refine ⟨fun i => coefficientElement (c i), fun j m => coefficients.injective (funext fun k => sub_eq_zero.1 (by_contra fun n => ?_))⟩
  obtain ⟨l, hl⟩ := exists_reduce n
  refine hl ?_
  have e := value l k _ (mem_image_of_mem _ m)
  obtain ⟨T, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have deg : (f l k).natDegree < T + 1 := by
    by_cases z : f l k = 0
    · rw [z, Polynomial.natDegree_zero]; exact pos
    · exact (Polynomial.natDegree_lt_iff_degree_lt z).2 (low l k)
  dsimp only at e
  rw [party_eq, val_eq, Polynomial.eval_eq_sum_range' deg, sum_range_succ', sum_range, pow_zero, mul_one,
    Polynomial.coeff_zero_eq_eval_zero, zero] at e
  rw [map_sub, ← e, ok, map_add, map_sum, back]
  simp only [map_smul, back, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sum, map_mul, map_pow,
    map_natCast, map_intCast, hc]
  rw [add_comm, sub_eq_zero]
  exact congrArg _ (sum_congr rfl fun _ _ => mul_comm ..)

/-! ## What a party holds once it has stored -/
/-- The keys of all pairs. -/
def pairs (C : Finset Party) (s : Run) (p : Party × Party) : Key := if p.1 ∈ C ∨ p.2 ∈ C then (s.stored.getD 0).2 p else s.keys p
/-- No step of signing has run, and each party that has stored holds the table of the log, one handle and these keys. -/
structure Fresh (u : Control.Stage T N C loads F) : Prop where
  events : u.2.2.1.log.events = (firstConfig T N C F).log.events
  early : u.1 = false → ∀ j, u.2.1.round j = 21
  order : ∀ j, u.2.1.sent j 31 ≠ none → u.2.1.round j = 0 ∨ 31 ≤ u.2.1.round j
  stored : ∀ j ∈ honest N C, u.2.1.round j = 32 → u.2.1.stored.isSome ∧ ∃ v x, u.2.1.Echo N C 31 v ∧ u.2.2.1.log.pub = v.table ∧
    u.2.2.1.state j = (⟨⟨j, T, N, v.table, (u.2.1.stored.getD 0).1, x, fun k => pairs C u.2.1 (min j k, max j k)⟩,
      fun _ => .idle, fun _ => none⟩ : Graupel.State E)
theorem secrets_eq {s : Run} {i : Party} (hi : i ∉ C) (v : View) : s.secrets T N C i v =
    ⟨i, T, N, v.table, (s.stored.getD 0).1, (s.secrets T N C i v).share, fun k => pairs C s (min i k, max i k)⟩ := by
  refine congrArg (Secrets.mk i T N v.table _ _) (funext fun k => if_congr ?_ rfl rfl)
  rcases le_total i k with h | h <;> simp [h, hi]
theorem fresh_answer {x u} (h : Fresh u) (no : isStep T N F x = false) :
    Sure g (replies T N C loads F w x u) fun r => Fresh r.2 := by
  obtain ⟨b, s, c, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · rcases m with z | _ | _ | ⟨_, e⟩
    · exact sure_map.2 (sure_pos trivial h)
    · cases no
    · exact sure_map.2 (sure_neg id h)
    · exact e.elim
  · exact h
  · refine sure_map.2 ?_
    by_cases hi : i ∉ honest N C
    · exact sure_pos hi h
    refine sure_neg hi (sure_map.2 ?_)
    rcases e : (s.view i).take (s.round i) x with _ | p
    · rw [step_none e]; exact h
    have range := take_range e
    have hi := not_not.1 hi
    have named : ¬ b = false := fun n => by have := h.early n i; dsimp only at this; omega
    have old {j} {n : ℕ} (ne : n ≠ 32) (r : update s.round i n j = 32) : s.round j = 32 := by
      by_cases c : j = i
      · subst c; rw [update_self] at r; exact absurd r ne
      · rwa [update_of_ne c] at r
    have order {n : ℕ} (ok : n = 0 ∨ 31 ≤ n) (j) (y : s.sent j 31 ≠ none) : update s.round i n j = 0 ∨ 31 ≤ update s.round i n j := by
      by_cases c : j = i
      · subst c; rwa [update_self]
      · rw [update_of_ne c]; exact h.order j y
    rw [step_some e]
    by_cases last : s.round i = 31
    · rw [last] at e
      obtain ⟨handle, keys, rfl⟩ : ∃ a b, x = .store a b := by cases x <;> first | exact ⟨_, _, rfl⟩ | cases e
      obtain rfl := Option.some.inj e
      refine sure_bind.2 (Graupel.Control.sure_pure.2 ?_)
      unfold after
      split_ifs with pass
      swap; · exact ⟨h.events, fun n => absurd n named, order (.inl rfl), fun j hj r => h.stored j hj (old (by decide) r)⟩
      rw [last] at pass
      refine ⟨h.events, fun n => absurd n named, order (.inr (by decide)), fun j hj r => ⟨rfl, s.view i, ?_⟩⟩
      by_cases q : j = i
      · subst q
        exact ⟨_, pass.1, rfl, (update_self ..).trans (congrArg (Graupel.State.mk · _ _) (secrets_eq (mem_honest.1 hj).2 _))⟩
      · obtain ⟨st, v, y, echo, -, u⟩ := h.stored j hj ((update_of_ne q ..).symm.trans r)
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 st
        obtain rfl : v = s.view i := Option.some.inj ((echo i hi).symm.trans (pass.1 i hi))
        refine ⟨y, pass.1, rfl, (update_of_ne q ..).trans (u.trans ?_)⟩
        dsimp only at hz
        simp only [pairs, Run.note, hz, Option.getD_some]
        rfl
    refine sure_skip fun v' => ?_
    unfold after
    split_ifs with pass
    swap; · exact ⟨h.events, fun n => absurd n named, order (.inl rfl), fun j hj r => h.stored j hj (old (by decide) r)⟩
    have none : s.sent i 31 = none := by_contra fun y => by have := h.order i y; dsimp only at this; omega
    refine sure_map.2 (sure_all _ fun u => ⟨h.events, fun n => absurd n named, fun j y => ?_, fun j hj r => ?_⟩)
    · simp only [send_round, send_sent, note_round, note_sent] at y ⊢
      by_cases c : j = i
      · subst c
        rw [update_self] at y ⊢
        by_cases n : 31 = s.round j + 1
        · omega
        · rw [update_of_ne n] at y; exact absurd none y
      · rw [update_of_ne c] at y ⊢; exact h.order j y
    · obtain ⟨-, v, -, echo, -⟩ := h.stored j hj (old (n := s.round i + 1) (by omega) (by simpa using r))
      cases none.symm.trans (echo i hi)
  · unfold replies
    dsimp only
    split_ifs with n
    · exact h
    · refine ⟨h.events, nofun, fun j y => ?_, fun _ _ r => absurd (show 22 = 32 from r) (by decide)⟩
      have := h.order j y
      rw [h.early (by simpa using n) j] at this
      omega
theorem fresh_serve {p : Player T N F α} {u} (h : Fresh u) (no : Law.Calls (isStep T N F) p 0) :
    Sure g (p.serve (replies T N C loads F w) u) fun r => Fresh r.2 := by
  induction p generalizing u with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b h (no b m)
  | ask x k ih =>
    have e : isStep T N F x = false := by have := no.1; revert this; cases isStep T N F x <;> simp
    exact Sure.bind (fresh_answer h e) fun r u => ih _ u (by simpa using no.2 r.1)

/-- The oracles give the matrix and the uniform halves of the table at its seeds. -/
def Expanded (g : (z : Oracle ⊕ Stream) → Two Oracle.Ans Stream.Ans z) (t : Table) : Prop :=
  t.A = g (.inl (.expandA t.ρ)) ∧ t.halvesSk = g (.inl (.halvesSk t.seed)) ∧ t.halvesOk = g (.inl (.halvesOk t.seed))
theorem take_expanded {v : View} {ι x p} (e : v.take ι x = some p) (h : 24 ≤ ι → Expanded g v.table) :
    Sure g p fun v' => 23 ≤ ι → Expanded g v'.table := by
  unfold View.take at e
  split at e <;> cases e <;> first | exact fun _ => h (by decide) | exact fun _ => ⟨rfl, rfl, rfl⟩ | exact fun n => absurd n (by decide)
variable (g) in
/-- So it is in each view from round 24 on, and in the log once a party has stored. -/
def Read (u : Control.Stage T N C loads F) : Prop := (∀ j, 24 ≤ u.2.1.round j → u.2.1.round j ≤ 31 → Expanded g (u.2.1.view j).table) ∧
  ∀ j, u.2.1.round j = 32 → Expanded g u.2.2.1.log.pub
theorem read_answer {x u} (h : Read g u) (no : isStep T N F x = false) : Sure g (replies T N C loads F w x u) fun r => Read g r.2 := by
  obtain ⟨b, s, c, l⟩ := u
  rcases x with (m | z | ⟨i, x⟩) | σ
  · rcases m with z | _ | _ | ⟨_, e⟩
    · exact sure_map.2 (sure_pos trivial h)
    · cases no
    · exact sure_map.2 (sure_neg id h)
    · exact e.elim
  · exact h
  · refine sure_map.2 ?_
    by_cases hi : i ∉ honest N C
    · exact sure_pos hi h
    refine sure_neg hi (sure_map.2 ?_)
    rcases e : (s.view i).take (s.round i) x with _ | p
    · rw [step_none e]; exact h
    have range := take_range e
    have views {s' : Run} {n} (round : s'.round = update s.round i n) (sent : ∀ j, j ≠ i → s'.sent j = s.sent j)
        (own : 24 ≤ n → n ≤ 31 → Expanded g (s'.view i).table) (j) (a : 24 ≤ s'.round j) (b : s'.round j ≤ 31) :
        Expanded g (s'.view j).table := by
      by_cases q : j = i
      · subst q; rw [round, update_self] at a b; exact own a b
      · rw [Run.view, sent j q]; rw [round, update_of_ne q] at a b ⊢; exact h.1 j a b
    have old {j} {n : ℕ} (ne : n ≠ 32) (r : update s.round i n j = 32) : s.round j = 32 := by
      by_cases c : j = i
      · subst c; rw [update_self] at r; exact absurd r ne
      · rwa [update_of_ne c] at r
    rw [step_some e]
    refine Sure.bind (take_expanded e fun a => h.1 i a range.2) fun v' good => ?_
    unfold after
    split_ifs with pass last
    · exact ⟨views (n := 32) (by simp) (fun _ _ => by simp) fun _ n => absurd n (by decide), fun _ _ => good (by omega)⟩
    · refine sure_map.2 (sure_all _ fun u => ⟨views (n := s.round i + 1) (by simp) (fun j q => by simp [update_of_ne q]) fun a _ => ?_,
        fun j r => h.2 j (old (n := s.round i + 1) (by omega) (by simpa using r))⟩)
      simpa [Run.view] using good (by omega)
    · exact ⟨views (n := 0) rfl (fun _ _ => rfl) fun n => absurd n (by decide), fun j r => h.2 j (old (by decide) r)⟩
  · unfold replies
    dsimp only
    split_ifs
    exacts [h, ⟨fun _ n => absurd (show 24 ≤ 22 from n) (by decide), fun _ r => absurd (show 22 = 32 from r) (by decide)⟩]
theorem read_serve {p : Player T N F α} {u} (h : Read g u) (no : Law.Calls (isStep T N F) p 0) :
    Sure g (p.serve (replies T N C loads F w) u) fun r => Read g r.2 := by
  induction p generalizing u with
  | ret => exact h
  | draw _ _ ih => exact fun b m => ih b h (no b m)
  | ask x k ih =>
    have e : isStep T N F x = false := by have := no.1; revert this; cases isStep T N F x <;> simp
    exact Sure.bind (read_answer h e) fun r u => ih _ u (by simpa using no.2 r.1)

/-! ## Signing on these states -/
/-- The parties of S have stored, and they stand in the game v as in the stage u. -/
def Near (S : Finset Party) (v : Conf F T N) (u : Control.Stage T N C loads F) : Prop :=
  v.log = u.2.2.1.log ∧ ∀ j ∈ S, v.state j = u.2.2.1.state j ∧ u.2.1.round j = 32
theorem step_near {g : (z : Oracle) → z.Ans} {v c : Conf F T N} {j run x Q} (log : v.log = c.log) (same : ∀ j ∈ S, v.state j = c.state j)
    (m : j ∈ S) (h : Sure g ((model F T N).answer (.step j run x) v) Q) : Sure g ((model F T N).answer (.step j run x) c) fun r =>
      ∃ v' : Conf F T N, v'.log = r.2.log ∧ (∀ j ∈ S, v'.state j = r.2.state j) ∧ Q (r.1, v') := by
  rw [Model.answer] at h ⊢
  rw [log, same j m] at h
  split_ifs at h ⊢
  · refine sure_bind.2 ((sure_bind.1 h).mono fun b u => sure_bind.2 ((sure_bind.1 u).mono fun ⟨⟨y, s⟩, z⟩ q => ⟨_, ?_, fun i mi => ?_, q⟩))
    · rfl
    · by_cases e : i = j
      · subst e; exact (dif_pos rfl).trans (dif_pos rfl).symm
      · exact (dif_neg e).trans (Eq.symm ((dif_neg e).trans (same i mi).symm))
  · exact ⟨v, log, same, h⟩
theorem plays_onward {p : Graupel.Control.Player F T N α} {n v u P} (tame : Tame S p n) (near : Near S v u)
    (h : Plays (fun z => g (.inl z)) p v P) :
    Sure g ((onward T N F p).serve (replies T N C loads F w) u) fun r => ∃ v', Near S v' r.2 ∧ P (r.1, v') := by
  induction p generalizing n v u with
  | ret => exact ⟨v, near, h⟩
  | draw _ _ ih => exact fun b m => ih b (tame b) near (h b m)
  | ask x k ih => cases x with
    | oracle z => exact sure_bind.2 (sure_map.2 (sure_pos trivial (ih _ (tame _) near h)))
    | corrupt | ideal => exact tame.elim
    | step j run x =>
      refine sure_bind.2 (sure_map.2 (sure_pos (near.2 j tame.1).2 (sure_map.2 (Sure.via (g := fun z => g (.inl z)) (fun _ => rfl)
        ((step_near near.1 (fun i m => (near.2 i m).1) tame.1 ((sure_bind (p := Model.answer _ _ v)).1 h)).mono ?_)))))
      rintro r ⟨v', log, same, q⟩
      exact ih _ (tame.2.2.2 _) ⟨log, fun i m => ⟨same i m, (near.2 i m).2⟩⟩ q
end Graupel.Keygen.Whole.Relay
