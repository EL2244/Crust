import Stateless.Steps.Proof.Realizes.Lock.Mono
/-! # Two runs in step: the halves that the dealer forms

The dealer's halves of an evaluator agree in both games if the other evaluator is honest, they stay as later streams are drawn, and
an honest evaluator holds them. -/
noncomputable section
namespace Stateless.Steps.Ops.Dealer
open Classical Finset Function Common
open Nunatak.Adder (Bit)
open Nunatak.Engine (B64)
open Stateless.Sessions (Pieces Book label)

variable {P : Setup} {X : Fix P} {s : Sess} {x : Place} {n : ℕ}

/-! ## Wires -/
theorem gates_round (k : Kind) (plan : Bool) : ∀ g ∈ (circuitOf k plan).gates, g.1 ≤ (circuitOf k plan).E + 1 := by
  cases k <;> cases plan <;> decide +kernel
/-- Halves that agree on the wires of all rounds are equal. -/
theorem halves_ext {h h' : List Bit} (l : h.length = s.C.gates.length) (l' : h'.length = s.C.gates.length)
    (e : ∀ j, s.C.round j ≤ s.C.E + 1 → h.getD j 0 = h'.getD j 0) : h = h' := by
  refine Circuit.ext_getD (l.trans l'.symm) fun j => ?_
  rcases k : s.C.gates[j]? with _ | ⟨m, g⟩
  · rw [Circuit.getD_past l k, Circuit.getD_past l' k]
  · exact e j ((Circuit.round_of k).trans_le (gates_round _ _ _ (List.mem_of_getElem? k)))
theorem round_of_dealt {m j : ℕ} (h : s.C.dealtIn m j) : s.C.round j = m ∧ m ≤ s.C.E ∧ j < 256 := by
  obtain ⟨_, _, _, e⟩ := Circuit.dealtIn_iff.1 h
  exact ⟨Circuit.round_of e, (s.order.deal e).1, (Circuit.lt_of_gate e).trans_le s.order.gates_le⟩
theorem halfD_one {Memo : Type} (F : Pieces) (A : Mat) (l : Dig) (z : Run P Memo) : halfD F A s l z 1 = half₁ F A s l z.stA := if_pos rfl
theorem halfD_two {Memo : Type} (F : Pieces) (A : Mat) (l : Dig) (z : Run P Memo) :
    halfD F A s l z 2 = dealt₂ F A s l z.stA z.stB := if_neg (by decide)
theorem length_halfD {Memo : Type} (F : Pieces) (A : Mat) (l : Dig) (z : Run P Memo) (x : Place) (k : Fin 64) (i : Fin 1536) :
    (halfD F A s l z x k i).length = s.C.gates.length := by
  unfold halfD; split
  exacts [Circuit.length_first .., Circuit.length_dealt ..]
/-- The dealer's relations hold on its halves. -/
theorem holds_dealer {Memo : Type} (v : s.Valid) (F : Pieces) (A : Mat) (l : Dig) (z : Run P Memo) :
    Ops.Holds (dealerSide s true (halfD F A s l z 1)) (dealerSide s false (halfD F A s l z 2)) :=
  (v.tables_holds (fun _ _ => s.shape_dealer _ _) fun _ _ => s.shape_dealer _ _).2 fun _ _ _ =>
    (Circuit.hold_dealer _ _).2 fun _ _ _ _ _ e => by
      rw [halfD_one, halfD_two, dealt₂]; exact s.order.dealt _ _ _ e
theorem dealtAt_congr {m : ℕ} {h h' : Fin 64 → Fin 1536 → List Bit}
    (e : ∀ k i, s.Uses k i → ∀ j, s.C.round j ≤ m → (h k i).getD j 0 = (h' k i).getD j 0) : dealtAt s m h = dealtAt s m h' := by
  funext k i j
  unfold dealtAt
  split_ifs with c
  exacts [e k i c.1 j (round_of_dealt c.2).1.le, rfl]
theorem topsOf_congr {h h' : Fin 64 → Fin 1536 → List Bit} (e : ∀ k i, s.Uses k i → h k i = h' k i) : topsOf s h = topsOf s h' := by
  funext k i t
  unfold topsOf
  split_ifs with c
  exacts [by rw [e k i c.1], rfl]
theorem openerSide₁_congr (v : s.Valid) {h h' : Fin 64 → Fin 1536 → List Bit} (e : ∀ k i, s.Uses k i → h k i = h' k i) :
    openerSide₁ s h = openerSide₁ s h' := v.tables_congr fun k i u => by rw [e k i u]
theorem dealerSide_congr (v : s.Valid) (c : Bool) {h h' : Fin 64 → Fin 1536 → List Bit} (e : ∀ k i, s.Uses k i → h k i = h' k i) :
    dealerSide s c h = dealerSide s c h' := v.tables_congr fun k i u => by rw [e k i u]
/-- The dealt halves of all rounds give each dealt wire its half. -/
theorem sum_dealtAt {h : Fin 64 → Fin 1536 → List Bit} {k : Fin 64} {i : Fin 1536} (u : s.Uses k i) {m j : ℕ} (e : s.C.dealtIn m j) :
    (∑ m ∈ range (s.C.E + 1), dealtAt s m h).at k i j = (h k i).getD j 0 := by
  obtain ⟨e₁, e₂, e₃⟩ := round_of_dealt e
  rw [Planes.at, dif_pos e₃, Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    sum_eq_single_of_mem m (mem_range.2 (Nat.lt_succ_of_le e₂))]
  · exact if_pos ⟨u, e⟩
  · exact fun m' _ ne => if_neg fun c => ne ((round_of_dealt c.2).1.symm.trans e₁)

/-! ## Roles -/
theorem ne_across (v : s.Valid) (x : Place) : s.party (across x) ≠ s.party x := v.party_inj.ne (across_ne x)
theorem due_low (hn : n ≤ s.C.E) : s.Due n 0 x ↔ x = 2 := by simp [Sess.due_low hn]
theorem due_two : s.Due (s.C.E + 2) 0 x ↔ x ≠ 0 := by simp [Sess.due_two, eq_comm]
theorem not_due (hn : n ≤ s.C.E) : ¬ s.Due n x 0 := by simp [Sess.Due, hn]
theorem held_link (h : s.party 0 ≠ X.J) (c : X.Holds s 0 x) : s.party x = X.J := (Fix.holds_iff.1 c).resolve_left h

/-! ## The halves on the streams -/
variable {S S' : B64 → Option Planes} {l : Dig} {views views' : ℕ → B64} {slots slots' : ℕ → Slots} {mu : Bytes} {σ : St P}
theorem index_blank (hX : X.Ok) {j : Party} (hj : j ≠ X.J) :
    pieceIndex X.A s l (blank X.J X.n) j = pieceIndex X.A s l X.F j := by
  funext k i
  simp only [pieceIndex, blank, update_of_ne hj, hX.nonce _ _ _ hj, hX.attempt _ _ _ _ hj]
theorem strm_held {j : Party} (hj : j ≠ X.J) : X.strm S j views = X.strm S' j views := by
  funext m
  simp only [Fix.strm, if_neg hj]
theorem halfD_eq {Memo : Type} {w : Run P Memo} (d : X.Drew σ s mu 0 n slots w) (F : Pieces) (x : Place) :
    halfD F X.A s (label mu) w x = X.canon F σ.2.S s (label mu) w.views (min n (s.C.E + 1)) x := by
  unfold halfD Fix.canon
  rw [← (d.stA (by decide)).2, ← (d.stB (by decide)).2]
/-- A half reads the streams of the rounds up to that of its wire. -/
theorem canon_near (F : Pieces) {n' r : ℕ} (h : r ≤ n) (h' : r ≤ n') (ev : ∀ m ≤ r, views m = views' m) (x : Place) (k : Fin 64)
    (i : Fin 1536) : ∀ j, s.C.round j ≤ r → (X.canon F S s l views n x k i).getD j 0 = (X.canon F S s l views' n' x k i).getD j 0 := by
  have up (j : Party) (m : ℕ) (hm : m ≤ r) : (upTo n (X.strm S j views) m).at k i = (upTo n' (X.strm S j views') m).at k i := by
    rw [upTo, upTo, if_pos (hm.trans h), if_pos (hm.trans h'), Fix.strm_congr (ev m hm)]
  unfold Fix.canon
  split
  · exact s.order.first_congr _ (up _)
  · exact s.order.dealt_congr _ (s.order.first_congr _ (up _)) (up _)
/-- If the other evaluator is honest, the halves agree in both games. -/
theorem canon_same (hX : X.Ok) {T : Table P} (M : X.Match T S S') (v : s.Valid) (b : s.blank = s) (H : Hist T s l views slots n)
    (hn : n ≤ s.C.E + 1) (d : X.Drawn S s.S.E₂ views n) (hx : x ≠ 0) (ho : s.party (across x) ≠ X.J) {k : Fin 64} {i : Fin 1536}
    (u : s.Uses k i) {j : ℕ} (hj : s.C.round j ≤ n) :
    (X.canon X.F S s l views n x k i).getD j 0 = (X.canon (blank X.J X.n) S' s l views n x k i).getD j 0 := by
  have one (e : s.S.E₂ ≠ X.J) : half₁ X.F X.A s l (upTo n (X.strm S s.S.E₂ views)) =
      half₁ (blank X.J X.n) X.A s l (upTo n (X.strm S' s.S.E₂ views)) := by
    funext k i
    rw [half₁, half₁, index_blank hX e, strm_held (S' := S') e]
  rcases place_cases hx with rfl | rfl
  · simp only [Fix.canon, if_true, one ho]
  by_cases e : s.S.E₂ = X.J
  · exact (M.same s l views slots n 2 v b hn hx e H (d e n le_rfl)).2.1 rfl k i j u hj
  · simp only [Fix.canon, show (2 : Place) ≠ 1 by decide, if_false, dealt₂, one e, index_blank hX (show s.S.E₁ ≠ X.J from ho),
      strm_held (S := S) (S' := S') (show s.S.E₁ ≠ X.J from ho)]

section Game
variable {Memo τ : Type} {G : Game P Memo τ} {w : Run P Memo} {old : Msgs P}
/-- The last reply of the dealer, in one game. -/
def Before (X : Fix P) (G : Game P Memo τ) (σ : St P) (s : Sess) (mu : Bytes) (n : ℕ) (slots : ℕ → Slots) (w : Run P Memo)
    (old : Msgs P) : Prop :=
  ∀ m, n = m + 1 → ∃ slots₀ h, X.Base σ s mu 0 m slots₀ h ∧ X.Own G σ s mu 0 m h.z h.msg ∧ old = h.msg ∧
    (∀ k ≤ m, w.views k = h.z.views k) ∧ ∀ k < m, slots₀ k = slots k
/-- The halves dealt before are those that the dealer forms now. -/
theorem Before.dealt (p : Before X G σ s mu n slots w old) (d : X.Drew σ s mu 0 n slots w) {m : ℕ} (hm : m < n) (hE : m ≤ s.C.E) :
    (old m 0 2).1 = dealtAt s m (halfD G.F X.A s (label mu) w 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
  obtain ⟨slots₀, h, hb, ho, rfl, ev, -⟩ := p n rfl
  rw [ho.dealt rfl m (by omega), halfD_eq d, halfD_eq hb.drew]
  exact dealtAt_congr fun k i _ => canon_near _ (by omega) (by omega) (fun k hk => (ev k (by omega)).symm) 2 k i
/-- An honest evaluator holds the halves that the dealer forms. -/
theorem Before.half (p : Before X G σ s mu (s.C.E + 2) slots w old) (d : X.Drew σ s mu 0 (s.C.E + 2) slots w) (inj : Inj σ.T)
    (hx : x ≠ 0) {h : Half P Memo} (hb : X.Base σ s mu x (s.C.E + 1) slots' h) (ho : X.Own G σ s mu x (s.C.E + 1) h.z h.msg)
    (e : h.z.views (s.C.E + 1) = w.views (s.C.E + 1)) {k : Fin 64} {i : Fin 1536} (u : s.Uses k i) :
    halfE G.F X.A s (label mu) x h.z k i = halfD G.F X.A s (label mu) w x k i := by
  obtain ⟨-, -, -, ev, es⟩ := hb.drew.hist.unique inj (d.hist.take (Nat.le_succ _)) e
  have up (j : Party) : upTo (min (s.C.E + 1) (s.C.E + 1)) (X.strm σ.2.S j h.z.views) =
      upTo (min (s.C.E + 2) (s.C.E + 1)) (X.strm σ.2.S j w.views) := by
    rw [min_self, min_eq_right (Nat.le_succ _)]
    exact Fix.upTo_strm_congr ev
  rcases place_cases hx with rfl | rfl
  · simp only [halfE, halfD, if_true]
    rw [(hb.drew.stA (by decide)).2, up, ← (d.stA (by decide)).2]
  · simp only [halfE, halfD, show (2 : Place) ≠ 1 by decide, if_false]
    rw [(hb.drew.stB (by decide)).2, up, ← (d.stB (by decide)).2]
    refine s.order.second_eq_dealt _ _ fun m j c => ?_
    obtain ⟨slots₀, h₀, hb₀, -, e₀, ev₀, es₀⟩ := p _ rfl
    rw [ho.got rfl, min_self, sum_congr rfl fun m hm => ?_]
    · exact sum_dealtAt (h := halfD G.F X.A s (label mu) w 2) u c
    have hm := mem_range.1 hm
    have due : s.Due m 0 2 := (due_low (by omega)).2 rfl
    rw [← p.dealt d (by omega) (by omega), e₀, (hb.took m hm 0 due).unique inj (hb₀.gave m hm 2 due)
      ((ev m hm.le).trans (ev₀ m hm.le)) (by rw [es m hm, es₀ m hm])]
end Game

/-! ## A dealer that is ready -/
variable {D : Recs P} {z : Notes} {a : St P} {b : St P × Book} {d : Delivery P} {old old' : Msgs P} {w : Run P Unit} {w' : Run P Shown}
  {inbox inbox' : Place → Option (Payload P)} (R : X.Ready D z a b s mu 0 n slots d old old' w w' inbox inbox')
include R
theorem before : Before X X.one a s mu n slots w old ∧ Before X X.two b.1 s mu n slots w' old' := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;> obtain ⟨ρ, e, rfl, rfl, hy, rfl, es, e₁, e₂, ev, -⟩ := R.prev m hm <;>
    have k := R.inv.recs _ _ e <;> have ev (j) (hj : j ≤ ρ.n) : w.views j = ρ.one.z.views j := by
      rw [ev, update_of_ne (by omega)]
  · exact ⟨_, _, hy ▸ k.baseA, hy ▸ k.ownA, e₁, ev, es⟩
  · exact ⟨_, _, hy ▸ k.baseB, hy ▸ k.ownB, e₂, fun j hj => by rw [R.views, ev j hj, k.rel.views], es⟩
theorem near (hX : X.Ok) (hx : x ≠ 0) (ho : s.party (across x) ≠ X.J) (k : Fin 64) (i : Fin 1536) (u : s.Uses k i) (j : ℕ)
    (hj : s.C.round j ≤ min n (s.C.E + 1)) :
    (halfD X.one.F X.A s (label mu) w x k i).getD j 0 = (halfD X.two.F X.A s (label mu) w' x k i).getD j 0 := by
  rw [halfD_eq R.drewA, halfD_eq R.drewB, R.views]
  exact canon_same hX R.inv.streams R.started.valid R.blank (R.drewA.hist.take (min_le_left ..)) (min_le_right ..)
    (R.drewA.stA (by decide)).1 hx ho u hj
theorem same (hX : X.Ok) (hn : s.C.E + 1 ≤ n) (hx : x ≠ 0) (ho : s.party (across x) ≠ X.J) (k : Fin 64) (i : Fin 1536) (u : s.Uses k i) :
    halfD X.one.F X.A s (label mu) w x k i = halfD X.two.F X.A s (label mu) w' x k i :=
  halves_ext (length_halfD ..) (length_halfD ..) fun j hj => near R hX hx ho k i u j (by omega)
end Stateless.Steps.Ops.Dealer
