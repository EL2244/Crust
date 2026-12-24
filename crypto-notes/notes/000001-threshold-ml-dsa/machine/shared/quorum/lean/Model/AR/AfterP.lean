import Model.AR.FaceX
import Model.AR.FmA
import Model.AR.FiC
import Model.AR.AvS
import Model.AR.IdC
import Model.AM.WithC
/-! The lists of the simulator and the ideal world after a corruption. -/
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {p : Party} {s : RWorld K} {x : SB K} {σ : Sh K} {z v : RW K} {U : Setup} {b : ISt K} {ms : List (KN K × Inner)}
  {P Q : RProc K} {u : Msg} {ρ : Rec K} {cur : Option (RProc K)}

theorem look_keep {X Z : Type} [DecidableEq X] (q : X → Prop) [DecidablePred q] (τ : Table X Z) (a : X) (y : Z) :
    look (τ.filter fun e => decide (q e.1)) a = some y ↔ look τ a = some y ∧ q a := by
  induction τ with
  | nil => simp [look]
  | cons e τ ih =>
    obtain ⟨k, w⟩ := e
    by_cases h : q k <;> by_cases e : k = a
    · subst e; simp [List.filter, h, look]
    · simp [List.filter, h, look, e, ih]
    · subst e; simp [List.filter, h, ih]
    · simp [List.filter, h, look, e, ih]
theorem purge_two : Q ∈ (purge U σ b p ms).two ↔ Q ∈ σ.two ∧ Q.p ≠ p := by simp [purge]
theorem purge_fin {e} : e ∈ (purge U σ b p ms).fin ↔ e ∈ σ.fin ∧ ¬ Left σ p e := by simp [purge]
theorem purge_marked {e} : e ∈ (purge U σ b p ms).marked ↔ e ∈ σ.marked ∧ ¬ Left σ p e := by simp [purge]
theorem purge_hs {e n} : look (purge U σ b p ms).hs e = some n ↔ look σ.hs e = some n ∧ ¬ Left σ p e :=
  look_keep (fun e => ¬ Left σ p e) σ.hs e n
theorem purge_blk {e l} : look (purge U σ b p ms).blk e = some l ↔ look σ.blk e = some l ∧ ¬ Left σ p e :=
  look_keep (fun e => ¬ Left σ p e) σ.blk e l
theorem purge_line {e th} : look (purge U σ b p ms).line e = some th ↔ look σ.line e = some th ∧ ∃ r ∈ firsts σ.recs,
    (look σ.msgs r.1).isSome ∧ r.2.x ≠ none ∧ r.2.rid = e.1 ∧ r.2.P.round = e.2 ∧ ¬ AX.Cor U r.2.P.p :=
  look_keep (fun e : Y × Nat => ∃ r ∈ firsts σ.recs, (look σ.msgs r.1).isSome ∧ r.2.x ≠ none ∧
    r.2.rid = e.1 ∧ r.2.P.round = e.2 ∧ ¬ AX.Cor U r.2.P.p) σ.line e th
theorem left_iff {e} : Left σ p e ↔ ∃ Q, Two σ Q e.1 ∧ Q.i = e.2 ∧ Q.p = p :=
  ⟨fun ⟨Q, a, d, f⟩ => ⟨Q, ⟨a, d⟩, f⟩, fun ⟨Q, a, f⟩ => ⟨Q, a.1, a.2, f⟩⟩
theorem idx_map {α : Type} [_root_.BEq α] [LawfulBEq α] (f : α → α) (k : α) (l : List α) (h : ∀ e ∈ l, f e = k ↔ e = k) :
    (k ∈ l.map f ↔ k ∈ l) ∧ (l.map f).idxOf k = l.idxOf k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have e : (f a == k) = (a == k) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact h a List.mem_cons_self
    refine ⟨?_, by rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, e, ih.2]⟩
    rw [List.map_cons, List.mem_cons, List.mem_cons, ih.1, eq_comm, h a List.mem_cons_self, eq_comm]

theorem corrupted_add (h : U.Can p) {q : Party} : Corrupted (U.add p) q ↔ Corrupted U q ∨ q = p :=
  AL.cor_addOn.trans (or_congr Iff.rfl ⟨fun a => Prod.ext a.2.1 a.1, fun a => by subst a; exact ⟨rfl, rfl, h⟩⟩)
theorem C_add (h : U.Can p) {hd : Head} {j : Id} : ((U.add p).par hd).C j = true ↔ (U.par hd).C j = true ∨ partyAt hd j = p := by
  have := corrupted_add h (q := partyAt hd j)
  rw [C_eq, C_eq]; simp only [Cmt.bad, Bool.and_eq_true]
  exact ⟨fun a => (this.1 a.2).imp_left fun d => ⟨a.1, d⟩, fun a => a.elim (fun d => ⟨d.1, this.2 (.inl d.2)⟩)
    fun d => ⟨decide_eq_true (by rw [d]; exact h.1), this.2 (.inr d)⟩⟩
theorem C_less (h : U.Can p) {hd : Head} {j : Id} (a : ((U.add p).par hd).C j = false) : (U.par hd).C j = false :=
  Bool.eq_false_iff.2 fun w => Bool.eq_false_iff.1 a ((C_add h).2 (.inl w))
theorem Static.lasts (a : Static c s x P) (h : c.U.Can p) : ((c.U.add p).par P.hd).C P.i = false ↔ P.p ≠ p := by
  rw [Bool.eq_false_iff, Ne, C_add h, ← a.party, a.hon]; simp
theorem Inv0.notLeft (I : Inv0 c cur s x σ z) (a : Core c s x P u ρ) (n : P.p ≠ p) : ¬ Left σ p (ρ.rid, P.i) := fun l => by
  obtain ⟨Q, t, e1, e2⟩ := left_iff.1 l
  obtain ⟨R, _, _, co, _, er, q⟩ := I.two_core t
  rw [q] at e1 e2; exact n (((co.same_rid I.sound a er).2.2 e1).2.symm.trans e2)
theorem Core.ofLeft (a : Core c s x P u ρ) (A : Anc σ P) (n : ¬ Left σ p (ρ.rid, P.i)) : P.p ≠ p := fun q =>
  let ⟨Q, d, b1, _, _, b4, b5, _⟩ := A; n ⟨Q, d, b5.trans a.pr.rid.1, b4, b1.trans q⟩
/-- The ideal party of P is corrupted with the class of p. -/
theorem Inv0.hits (I : Inv0 c cur s x σ z) (h : c.U.Can p) (a : Core c s x P u ρ) :
    AL.Hits (wide c.U c.cap) (· / (c.cap.run + 1) = p.1) p.2 (partyI c σ ρ.rid P) ↔ P.p = p := by
  obtain ⟨n, hn, e⟩ : ∃ n, n ≤ c.cap.run ∧ partyI c σ ρ.rid P = (code c.cap P.p.1 n, P.p.2) := by
    refine ⟨_, ?_, by rw [a.static.party]; exact hdI_party P.i⟩
    have h1 := I.num_le a.pr.rid.2; have h2 := I.idx_le P.name
    split; split <;> assumption; assumption
  have d : code c.cap P.p.1 n / (c.cap.run + 1) = P.p.1 := by
    unfold code; rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt (Nat.lt_succ_of_le hn), Nat.add_zero]
  rw [e]
  refine ⟨fun w => Prod.ext (d.symm.trans w.2.1) w.1, fun w => ⟨by rw [w], by rw [← w]; exact d, ?_⟩⟩
  show c.U.Can (code c.cap P.p.1 n / (c.cap.run + 1), p.2)
  rw [d, w]; exact h
/-- Tags of places that are not corrupted stay in the ideal logs. -/
theorem CorOut.logged {o} (C : CorOut c p s x σ z.w o v.w) (I : Inv0 c cur s x σ z) (h : c.U.Can p) (a : Core c s x P u ρ) (n : P.p ≠ p)
    {nm j cs y} (l : Logged z (σ.num ρ.rid) nm P.i j cs y) : Logged v (σ.num ρ.rid) nm P.i j cs y := by
  unfold Logged at l ⊢; split <;> rename_i q
  · rw [if_pos q] at l
    obtain ⟨R, ω, pn, t, e, g⟩ := l
    obtain ⟨hd, nm, nl, _, _, _, r, _, e'⟩ := I.ridok _ a.pr.rid.2
    obtain ⟨_, _, r', _⟩ := a.pr.hrid
    have := Hs.inj I.sound r r'; injection this with e1; subst e1
    rw [e] at e'; cases e'
    obtain ⟨_, _, _, d, E⟩ := (C.eng _ _ _ _ _ _ _ r a.pr.rid.2 e).1
    exact ⟨_, _, _, _, d, E.tags _ g ((a.static.lasts h).2 n)⟩
  · rw [if_neg q] at l; rw [C.world]; exact l

/-- What the corruption keeps on the side of the store. -/
structure Carry (c : Cx) (p : Party) (s : RWorld K) (x : SB K) (L : AK.LSt K) (σ : Sh K) (z : RW K) (o : Shown)
    (ms : List (KN K × Inner)) (v : RW K) : Prop where
  inv : Inv0 c none s x σ z
  can : c.U.Can p
  cor : CorOut c p s x σ z.w o v.w
  cut : CutOut c p s x σ z ms v
  core : ∀ {P u ρ}, Core c s x P u ρ → P.p ≠ p → Core (c.add p) s (setL x L) P u ρ
  opn : ∀ {P m ρ}, Open c s x σ P m ρ → P.p ≠ p → Open (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) P m ρ
  opn' : ∀ {P m ρ}, Open (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) P m ρ → Open c s x σ P m ρ ∧ P.p ≠ p
  chain : ∀ {rid hd cs th}, Chain x c.U rid hd cs th → Chain (setL x L) (c.U.add p) rid hd cs th
  bound : ∀ {κ}, Bound c s x σ κ → Bound (c.add p) s (setL x L) (purge (c.U.add p) σ x.1 p ms) κ
  hot : ∀ {n}, Hot x n → Hot (setL x L) n
  keyHot : ∀ {P u ρ j}, Core c s x P u ρ → P.p = p → j ∈ others c.U P → Hot (setL x L) (x.1.name (P.pk j))
  svHot : ∀ {P}, Static c s x P → P.p = p → Hot (setL x L) (x.1.name P.sv)

end E2E.AR
