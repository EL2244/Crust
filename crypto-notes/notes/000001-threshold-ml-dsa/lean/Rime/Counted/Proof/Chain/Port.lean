import Rime.Counted.Proof.Chain.Stub
import Rime.Counted.Proof.Chain.Tool
import Rime.Counted.Proof.Library.Programs.TopLend
import Rime.Counted.Proof.Outer.No
import Rime.Counted.Witness.Proof.Code
open Cost Rime.Counted.Library.Lending Rime.Counted.Library.Programs Rime.Counted.Witness
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
namespace Rime.Counted
open Classical Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends pieces)
open scoped ENNReal
variable {x : Caps} {E : Library} {φ φ' : Fees} {θ : Ghost x} {n a b : ℕ}

structure Raised (n : ℕ) (φ φ' : Fees) : Prop where
  (β : φ'.β = φ.β) (call : φ.call + n ≤ φ'.call) (big : φ.big + n ≤ φ'.big) (cell : φ.cell ≤ φ'.cell) (bit : φ.bit ≤ φ'.bit)
  (op : φ.op + n ≤ φ'.op) (req : φ.req + n ≤ φ'.req)
theorem Raised.bits (h : Raised n φ φ') (k : ℕ) : φ.bit * k ≤ φ'.bit * k := Nat.mul_le_mul_right k h.bit
theorem Raised.ora (h : Raised n φ φ') (z : Ora x.T) : oraFee θ φ z + n ≤ oraFee θ φ' z := by
  have := h.bits (code (back θ z)).size; have := h.call; have := h.big
  simp only [oraFee]; split_ifs <;> omega
theorem Raised.hash (h : Raised n φ φ') (k : ℕ) : φ.call + φ.bit * k + n ≤ φ'.call + φ'.bit * k := by
  have := h.bits k; have := h.call; omega
theorem one_le_blocks (u : Use) : 1 ≤ blocks u := by cases u <;> simp [blocks]
theorem blocks_more {p q : ℕ} (h : p + n ≤ q) (u : Use) : blocks u * p + n ≤ blocks u * q := by
  have := Nat.mul_le_mul_left (blocks u) h; have := Nat.mul_le_mul_right n (one_le_blocks u)
  rw [Nat.mul_add] at *; omega
theorem above_of {Q : Type} {R : Q → Type} (U : Fees → Port Q R) (h : φ'.β = φ.β)
    (same : ∀ ψ : Fees, (U ψ).call = (U ⟨ψ.β, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).call ∧ (U ψ).reply = (U ⟨ψ.β, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).reply)
    (fee : ∀ z, (U φ).fee z + n ≤ (U φ').fee z) : Above n (U φ) (U φ') := fun z u c => by
  rw [(same φ).1, (same φ).2, (same φ').2, ← h, ← (same φ').1]
  exact ⟨c, fun _ _ => id, fee z⟩
theorem Raised.onOp (h : Raised n φ φ') : Above n (opPort θ φ) (opPort θ φ') := above_of (opPort θ) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by
  have := h.op; have := h.req
  cases z <;> first | exact h.ora _ | (simp only [opPort, port]; split_ifs <;> omega)
theorem Raised.onDealt (h : Raised n φ φ') : Above n (dealtPort θ φ) (dealtPort θ φ') :=
  above_of (dealtPort θ) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by cases z <;> first | exact h.ora _ | exact h.op | exact h.req
theorem Raised.onSums (h : Raised n φ φ') : Above n (sumsPort x φ) (sumsPort x φ') :=
  above_of (sumsPort x) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by cases z <;> first | exact h.hash _ | exact h.op | exact h.req
theorem Raised.onCore (h : Raised n φ φ') : Above n (corePort x φ) (corePort x φ') :=
  above_of (corePort x) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by cases z <;> first | exact h.hash _ | exact h.op
theorem Raised.onMid (h : Raised n φ φ') : Above n (midPort x φ) (midPort x φ') :=
  above_of (midPort x) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by rcases z with (z | z) | z; exacts [h.hash _, h.req, h.op]
theorem Raised.onLow (h : Raised 0 φ φ') : Above 0 (lowPort θ φ) (lowPort θ φ') :=
  above_of (lowPort θ) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by
    rcases z with z | c
    · exact h.ora z
    have := h.hash (2 ^ 12); have := h.cell
    cases c <;> first | exact blocks_more h.cell _ | exact h.big | (simp only [lowPort, cellFee]; split_ifs <;> omega)
theorem Raised.onSide (h : Raised 0 φ φ') : Above 0 (sidePort θ φ) (sidePort θ φ') :=
  above_of (sidePort θ) h.β (fun _ => ⟨rfl, rfl⟩) fun z => by cases z <;> first | exact h.ora _ | exact h.cell | exact h.big
theorem Raised.onKey (h : Raised 0 φ φ') : Above 0 (keyPort x φ) (keyPort x φ') := fun z _ c => ⟨c, fun _ _ => id, blocks_more h.cell _⟩
theorem Raised.onSeed (h : Raised 0 φ φ') : Above 0 (seedPort x φ) (seedPort x φ') := fun z _ c => ⟨c, fun _ _ => id, h.cell⟩
theorem Raised.onFips (h : Raised n φ φ') : Above n (fipsPort φ) (fipsPort φ') :=
  above_of fipsPort h.β (fun _ => ⟨rfl, rfl⟩) fun z => h.hash _
theorem above_call (h : φ'.β = φ.β) (l : φ.req + n ≤ φ'.req) : Above n (callPort θ φ) (callPort θ φ') :=
  above_of (callPort θ) h (fun _ => ⟨rfl, rfl⟩) fun _ => l
theorem above_move {O : Type} {Rp : O → Type} (h : φ'.β = φ.β) (l : φ.req + n ≤ φ'.req) : Above n (movePort θ φ Rp) (movePort θ φ' Rp) :=
  above_of (movePort θ · Rp) h (fun _ => ⟨rfl, rfl⟩) fun _ => l
theorem above_pair (l : φ.op + n ≤ φ'.op) : Above n (pairPort x φ) (pairPort x φ') := fun _ _ c => ⟨c, fun _ _ => id, l⟩
theorem above_hidden (l : φ.op + n ≤ φ'.op) : Above n (hiddenPort x φ) (hiddenPort x φ') :=
  fun _ _ c => ⟨c, fun _ _ => id, blocks_more l _⟩
theorem above_top {f f' : ℕ} (l : f + n ≤ f') : Above n (topPort x f) (topPort x f') := fun _ _ c => ⟨c, fun _ _ => id, l⟩

theorem resends_of {Q : Type} {R : Q → Type} {U U' : Port Q R} (h : Above 0 U U')
    (fee : ∀ z v, U'.call z (.inl v) → U.fee z + v.size + 91 ≤ U'.fee z) : Resends E U' U .id :=
  resends_id fun z v c => ⟨(h z _ c).1, (h z _ c).2.1, fee z v c⟩
structure Resent (a b : ℕ) (φ φ' : Fees) : Prop extends Raised 100 φ φ' where
  (more : φ.bit + 1 ≤ φ'.bit) (light : φ.op + a ≤ φ'.op) (heavy : φ.req + b ≤ φ'.req)
theorem Raised.zero (h : Raised n φ φ') : Raised 0 φ φ' :=
  ⟨h.β, le_trans (by omega) h.call, le_trans (by omega) h.big, h.cell, h.bit, le_trans (by omega) h.op, le_trans (by omega) h.req⟩
theorem Resent.hash (h : Resent a b φ φ') (k : ℕ) : φ.call + φ.bit * k + k + 100 ≤ φ'.call + φ'.bit * k := by
  have := Nat.mul_le_mul_right k h.more; have := h.call; rw [Nat.add_mul] at *; omega
theorem Resent.ora (h : Resent a b φ φ') (z : Ora x.T) : oraFee θ φ z + (code (back θ z)).size + 100 ≤ oraFee θ φ' z := by
  have := Nat.mul_le_mul_right (code (back θ z)).size h.more; have := h.call; have := h.big
  rw [Nat.add_mul] at *; simp only [oraFee]; split_ifs <;> omega
theorem Resent.onDealt (h : Resent a b φ φ') (ha : φ.β + 2 ^ 23 + 99 ≤ a) (hb : φ.β + 2 ^ 10 + 91 ≤ b) :
    Resends E (dealtPort θ φ') (dealtPort θ φ) .id := resends_of h.toRaised.zero.onDealt fun z v => by
  rintro ⟨_, ⟨⟩, ⟨⟨rfl, l⟩, u⟩, -⟩
  have := h.light; have := h.heavy; have := h.β
  cases z with
  | s z => have := h.ora (θ := θ) (.s z); change oraFee θ φ (.s z) + (1 + (code (back θ (.s z))).size + 1) + 91 ≤ oraFee θ φ' (.s z); omega
  | f z => have := h.ora (θ := θ) (.f z); change oraFee θ φ (.f z) + (1 + (code (back θ (.f z))).size + 1) + 91 ≤ oraFee θ φ' (.f z); omega
  | request => have := u.2; change φ.req + _ + _ ≤ φ'.req; omega
  | _ => change φ.op + _ + _ ≤ φ'.op; omega
theorem Resent.onSums (h : Resent a b φ φ') (ha : φ.β + 2 ^ 23 + 99 ≤ a) (hb : φ.β + 2 ^ 23 + 99 ≤ b) :
    Resends E (sumsPort x φ') (sumsPort x φ) .id := resends_of h.toRaised.zero.onSums fun z v => by
  rintro ⟨_, ⟨⟩, ⟨⟨rfl, l⟩, u⟩, -⟩
  have := h.light; have := h.heavy; have := h.β
  cases z with
  | f y => have := h.hash (code y).size; change φ.call + φ.bit * _ + (1 + (code y).size + 1) + 91 ≤ φ'.call + φ'.bit * _; omega
  | bind | sign => change φ.req + _ + _ ≤ φ'.req; omega
  | _ => change φ.op + _ + _ ≤ φ'.op; omega
theorem tag_size {α : Type} [_root_.Cost.Data α] (k : ℕ) (a : α) (h : k < 16 := by omega) : (code (k, a)).size ≤ (code a).size + 6 := by
  have := size_num (b := 4) h; rw [size_two]; omega
theorem resends_pair (hN : x.W.qRun < 2 ^ 256) (l : φ.op + 12910 ≤ φ'.op) : Resends E (pairPort x φ') (pairPort x φ) .id :=
  resends_of (above_pair (by omega)) fun z v => by
    rintro ⟨_, ⟨⟩, u, -⟩
    have s (m : Fin x.W.qRun) : (code m).size ≤ 257 := Nat.succ_le_succ (Nat.size_le.2 (m.isLt.trans hN))
    change φ.op + _ + _ ≤ φ'.op
    cases z with
    | key m => obtain rfl := u; have := s m; have := tag_size 1 m; omega
    | enc m => obtain rfl := u; have := s m; have := tag_size 2 m; omega
    | dec m c =>
      obtain rfl := u; have := s m; have := b_size (n := 1568) c
      have := tag_size (α := _ × B 1568) 3 (m, c); have := size_two (C := B 1568) m c; omega
theorem use_size {u : Use} (h : UseFits u) : (code u).size ≤ 556 := by
  cases u with
  | id c l => have := size_num h; have := b_size l; exact (tag_size 0 (c, l)).trans (by rw [size_two]; omega)
  | mask c l => have := size_num h; have := b_size l; exact (tag_size 1 (c, l)).trans (by rw [size_two]; omega)
  | tag => exact h.elim
  | _ l => have := b_size l; exact (tag_size _ l).trans (by omega)
theorem hidden_size (hn : x.ρ.n ≤ 5) (i : HiddenKey x.G) : (code i).size ≤ 16 := by
  have s (m : Fin x.ρ.n) : (code m).size ≤ 4 := Nat.succ_le_succ (Nat.size_le.2 (show m.val < 2 ^ 3 by omega))
  rcases i with a | p | _
  · have := s a.1; exact (tag_size (α := Fin x.ρ.n) 0 a.1).trans (by omega)
  · have := s p.1.1.1; have := s p.1.2.1
    exact (tag_size (α := Fin x.ρ.n × Fin x.ρ.n) 1 (p.1.1.1, p.1.2.1)).trans (by rw [size_two]; omega)
  · exact (tag_size 2 ()).trans (by decide)
theorem resends_hidden (hn : x.ρ.n ≤ 5) (l : φ.op + 670 ≤ φ'.op) : Resends E (hiddenPort x φ') (hiddenPort x φ) .id :=
  resends_of (above_hidden (by omega)) fun z v => by
    rintro ⟨_, ⟨⟩, ⟨rfl, u⟩, -⟩
    have := blocks_more l z.2; have := use_size u; have := hidden_size hn z.1
    have := tag_size 1 z; have := size_both z
    change blocks z.2 * φ.op + _ + 91 ≤ blocks z.2 * φ'.op; omega
theorem resends_game {Q : Type} {R : Q → Type} [_root_.Cost.Data Q] [∀ z, _root_.Cost.Data (R z)] (l : φ.req + b + 91 ≤ φ'.req) :
    Resends E (gamePort R b φ') (gamePort R b φ) .id := resends_id fun z v ⟨c, s⟩ =>
  ⟨⟨c, s⟩, fun _ _ => id, by cases c; change φ.req + _ + _ ≤ φ'.req; omega⟩
theorem resends_nothing : Resends E nothing nothing .id := fun z => z.elim

section
variable {Q : Type} {R : Q → Type} {U : Port Q R} {o : Q → Bool} {d : (z : Q) → R z} {c : Code}
theorem declines (h : Refuses E U o d c) (t : ∀ z v, ¬ o z → U.call z (.inl v) → ∃ w m, run E c v = pure (w, m) ∧ m ≤ n) :
    Declines E U o d c n := fun z v a b => by
  obtain ⟨w, m, e, r, -⟩ := (h z v a b).out
  obtain ⟨w', m', e', l⟩ := t z v a b
  cases e.symm.trans e'
  exact ⟨w, m, e, r, l⟩
theorem declines_zero (h : Refuses E U o d (.num 0)) : Declines E U o d (.num 0) 1 := declines h fun _ _ _ _ => ⟨_, _, rfl, le_rfl⟩
theorem run_tag {k j m : ℕ} {a : Code} {v w : Val} (e : v.fst = num j) (hj : j < 8) (hk : k < 8) (h : run E a v = pure (w, m)) :
    ∃ w m', run E (atTag k a) v = pure (w, m') ∧ m' ≤ m + 20 := by
  have := Nat.size_le.2 (show j < 2 ^ 3 from hj); have := Nat.size_le.2 (show k < 2 ^ 3 from hk)
  have s : (1 + (k.size + 1) + 1 + (v.fst.size + (num k).size) + 1) ≤ 16 := by rw [e]; simp only [Val.size]; omega
  change ∃ w m', Prog.bind (if num (if v.fst = num k then 1 else 0) = num 0 then _ else run E a v) _ = _ ∧ _
  split_ifs with p q q
  · cases q
  · rw [h]; exact ⟨_, _, rfl, le_trans (Nat.add_le_add_right (Nat.add_le_add_right s _) _) (by omega)⟩
  · exact ⟨_, _, rfl, le_trans (Nat.add_le_add_right (Nat.add_le_add_right s _) _) (by simp)⟩
  · exact absurd rfl q
end
theorem call_declines : Declines E (callPort θ φ) Rime.Call.isOra (noCall x) (atTag 4 (.pair (.num 0) (.num 1))) 24 :=
  declines no_call fun z v h => by
    rintro ⟨_, ⟨⟩, u, -⟩
    have go {j} (e : v.fst = num j) (l : j < 8) := run_tag (E := E) (k := 4) (a := .pair (.num 0) (.num 1)) (m := 4) e l (by omega) rfl
    cases z with
    | ora z => exact absurd rfl h
    | name p => obtain ⟨_, rfl, -⟩ := u; exact go rfl (by omega)
    | start i => obtain rfl := u; exact go rfl (by omega)
    | step | recover => obtain ⟨rfl, -⟩ := u; exact go rfl (by omega)
    | request => obtain ⟨⟨rfl, -⟩, -⟩ := u; exact go rfl (by omega)
    | away i y =>
      cases y <;> first | exact u.elim | skip
      obtain rfl := u; exact go rfl (by omega)
theorem dealt_declines : Declines E (dealtPort θ φ) Dealt.Call.isOra (noDealt x) (atTag 5 (.pair (.num 0) (.num 0))) 24 :=
  declines no_dealt fun z v h => by
    rintro ⟨_, ⟨⟩, ⟨⟨rfl, -⟩, -⟩, -⟩
    cases z <;> exact (run_tag (m := 3) rfl (by omega) (by omega) rfl).imp fun _ => .imp fun _ => .imp_right (·.trans (by omega))
theorem pair_declines : Declines E (pairPort x φ) (fun _ => false) (noPair x) (atTag 1 (ap .shl (.num 1) (.num (8 * 1568)))) 12600 :=
  declines no_pair fun z v h => by
    rintro ⟨_, ⟨⟩, u, -⟩
    obtain ⟨w, m, e, -, l⟩ := (no_zeros (E := E) (v := v) 1568).out
    have l' : m + 20 ≤ 12600 := le_trans (Nat.add_le_add_right l _) (by decide +kernel)
    cases z <;> (obtain rfl := u; exact (run_tag rfl (by omega) (by omega) e).imp fun _ => .imp fun _ => .imp_right (·.trans l'))
end Rime.Counted
