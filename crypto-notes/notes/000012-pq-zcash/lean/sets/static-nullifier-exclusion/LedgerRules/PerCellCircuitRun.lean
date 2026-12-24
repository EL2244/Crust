import CellSpec.TransactionBalance
/-! The cell relation and the Run with parameters and a signature verifier for each action. -/
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Cell.PerCellCircuits
open TowerField Leaf
variable {P : Nat → Par} {Vf : Nat → Dg → Dg → (Nat → K) → Prop}
/-- a run of the automaton over n actions -/
structure Run (P : Nat → Par) (Vf : Nat → Dg → Dg → (Nat → K) → Prop) (n : Nat) (x : Stmt K) (nf cm : Nat → Dg) (A : Nat → Act) (st : Nat → State) : Prop where
  step : ∀ a < n, Step (P a) (Vf a) x a (nf a) (cm a) (A a) (st a) (st (a + 1))
  start : st 0 = closed (st 0).u ∧ ((st 0).u : Int) = 2 ^ 62 - x.pub.toInt
  fin : (st n).opn = false ∧ (st n).u = 2 ^ 62
/-- The cell relation of a circuit that lists several signature algorithms: action 0 runs under P and V, and action 1 under P' and V'.
A signature check that counts for nothing is also taken under its action's verifier, which a filler meets (`refill`). -/
structure Rel2 (P P' : Par) (V V' : Dg → Dg → (Nat → K) → Prop) (x : Stmt K) (u : Wit) : Prop where
  shape : x.kind = n64 P.kind ∧ x.i.toNat < x.m.toNat ∧ x.m.toNat ≤ 2 ^ 11 ∧ x.h.toNat < 2 ^ 32 - 64 ∧ x.phi.toNat < 2 ^ 51 ∧ x.pub.toInt.natAbs < 2 ^ 51
  start : if x.i = 0 then x.lkIn = Z ∧ (u.s0.u : Int) = 2 ^ 62 - x.pub.toInt ∧ u.s0 = ⟨u.s0.u, false, ⟨0, 0, 0, 0⟩, Z, 0, 0⟩
    else x.lkIn = link P u.saltIn u.s0 ∧ u.s0.ok
  act0 : Step P V x (2 * x.i.toNat) x.nf0 x.cm0 u.a0 u.s0 u.s1
  act1 : Step P' V' x (2 * x.i.toNat + 1) x.nf1 x.cm1 u.a1 u.s1 u.s2
  fin : if x.i.toNat + 1 = x.m.toNat then u.s2.u = 2 ^ 62 ∧ u.s2.opn = false ∧ x.lkOut = Z else x.lkOut = link P u.saltOut u.s2
/-- `Cell.Accept` with `Rel2` in place of `Rel` -/
def Accept2 (P P' : Par) (V V' : Dg → Dg → (Nat → K) → Prop) (y : Nat → K) (x : Stmt K) (u : Wit) : Prop := Rel2 P P' V V' x u ∧
  ((⟨y 1, y 2, y 3, y 4⟩ : Dg) = Hstmt P x.l ∨ H P "td" (u.td0.l ++ u.td1.l) = Z) ∧ y 5 = n64 P.id ∧ y 6 = 0 ∧ y 7 = 0
/-- In a step with act = 0, a filler for any verifier V' can take the place of the checked values. -/
theorem refill {P V x a nf cm A s s'} {V' : Dg → Dg → (Nat → K) → Prop} {k m σ} (q : Step P V x a nf cm A s s') (h : A.act = false) (v : V' k m σ) :
    Step P V' x a nf cm { A with ak := k, msg := m, sig := σ } s s' :=
  ⟨q.S1, q.S2, q.O, q.A1, q.A2, ⟨v, fun z => absurd (h.symm.trans z) nofun⟩, q.A4, q.B⟩
/-- With one algorithm for both actions, these are the relations of `CellSpec.CellRelation`. -/
theorem rel2_self {P V x u} : Rel2 P P V V x u ↔ Rel P V x u :=
  ⟨fun r => ⟨r.shape, r.start, r.act0, r.act1, r.fin⟩, fun r => ⟨r.shape, r.start, r.act0, r.act1, r.fin⟩⟩
theorem accept2_self {P V y x u} : Accept2 P P V V y x u ↔ Accept P V y x u := and_congr_left' rel2_self
theorem Accept2.native {P P' V V' y x u} (a : Accept2 P P' V V' y x u) (x' : Stmt K) (e : (⟨y 1, y 2, y 3, y 4⟩ : Dg) = Hstmt P x'.l) :
    Rel2 P P' V V' x' u ∨ (x.l ≠ x'.l ∧ Hstmt P x.l = Hstmt P x'.l) ∨ H P "td" (u.td0.l ++ u.td1.l) = Z := by
  rcases a.2.1 with d | d
  · by_cases c : x.l = x'.l
    · have : x = x' := by cases x; cases x'; simp only [Stmt.l, D.l, List.cons_append, List.nil_append, List.cons.injEq] at c; simp only [Stmt.mk.injEq, D.ext_iff, c, and_self]
      exact .inl (this ▸ a.1)
    · exact .inr (.inl ⟨c, d.symm.trans e⟩)
  · exact .inr (.inr d)
/-- the link rule makes one run, or two named inputs of H_lk collide -/
theorem cells_run {P' : Nat → Par} {Vf' : Nat → Dg → Dg → (Nat → K) → Prop} (G : Par) (hl : ∀ i, link (P i) = link G) (m : Nat) (hm : 0 < m) (x : Nat → Stmt K) (u : Nat → Wit) (r : ∀ i < m, Rel2 (P i) (P' i) (Vf i) (Vf' i) (x i) (u i) ∧ (x i).i.toNat = i ∧ (x i).m.toNat = m ∧ (x i).sh = (x 0).sh ∧ (x i).h = (x 0).h ∧ (x i).root = (x 0).root ∧ (x i).phi = (x 0).phi)
    (lk : ∀ i, i + 1 < m → (x i).lkOut = (x (i + 1)).lkIn) :
    Run (two P P') (two Vf Vf') (2 * m) (x 0) (two (fun i => (x i).nf0) fun i => (x i).nf1) (two (fun i => (x i).cm0) fun i => (x i).cm1) (actOf u) (stOf u) ∨
    ∃ i, i + 1 < m ∧ (Col G "lk" (lkW (u i).s2) (lkW (u (i + 1)).s0) ∨
      Col G "lk" (comIn G (H G "lk" (lkW (u i).s2)) (u i).saltOut) (comIn G (H G "lk" (lkW (u (i + 1)).s0)) (u (i + 1)).saltIn)) := by
  by_cases c : ∃ i, i + 1 < m ∧ lkW (u i).s2 ≠ lkW (u (i + 1)).s0
  · obtain ⟨i, a, b⟩ := c; refine .inr ⟨i, a, ?_⟩
    have f := (r i (by omega)).1.fin; have s := (r (i + 1) a).1.start; have := r i (by omega); have := (r (i + 1) a).2.1
    rw [if_neg (by omega)] at f; rw [if_neg (fun z => by rw [z] at this; simp at this)] at s
    rw [hl] at f s
    exact (com_bind (f.symm.trans ((lk i a).trans s.1))).imp_left fun e => ⟨b, e.1⟩
  have s0 := (r 0 hm).1.start; rw [if_pos (show (x 0).i = 0 from n64_of _ 0 (r 0 hm).2.1)] at s0
  have ok : ∀ i < m, (u i).s0.ok := by
    intro i hi; have s := (r i hi).1.start; split at s
    · have := (r i hi).1.shape.2.2.2.2.2; have := s.2.1; rw [s.2.2]; exact ⟨by show (u i).s0.u < _; omega, by simp [Scope.ok], by simp, by simp⟩
    · exact s.2
  have e : ∀ i < m, stOf u (2 * i) = (u i).s0 := by
    intro i hi; unfold stOf; rw [if_neg (by omega)]; cases i with
    | zero => rfl
    | succ i =>
      rw [if_neg (by omega), show 2 * (i + 1) / 2 - 1 = i by omega]; have q := (r i (by omega)).1
      exact lkW_inj (q.act1.ok (q.act0.ok (ok i (by omega)))) (ok _ hi) (by by_contra z; exact c ⟨i, hi, z⟩)
  have e1 : ∀ i, stOf u (2 * i + 1) = (u i).s1 := fun i => by unfold stOf; rw [if_pos (by omega), show (2 * i + 1) / 2 = i by omega]
  have e2 : ∀ i, stOf u (2 * i + 1 + 1) = (u i).s2 := fun i => by unfold stOf; rw [if_neg (by omega), if_neg (by omega), show (2 * i + 1 + 1) / 2 - 1 = i by omega]
  refine .inl ⟨fun a ha => ?_, ⟨s0.2.2, s0.2.1⟩, ?_⟩
  · obtain ⟨i, rfl | rfl⟩ : ∃ i, a = 2 * i ∨ a = 2 * i + 1 := ⟨a / 2, by omega⟩ <;> obtain ⟨q, q1, -, q3⟩ := r i (by omega) <;> unfold actOf two <;> beta_reduce
    · rw [e i (by omega), e1, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), show 2 * i / 2 = i by omega]; have := q.act0.congr q3; rwa [q1] at this
    · rw [e1, e2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2 * i + 1) / 2 = i by omega]; have := q.act1.congr q3; rwa [q1] at this
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have q := r k (by omega); have f := q.1.fin; rw [if_pos (by omega)] at f; rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, e2]; exact ⟨f.2.1, f.1⟩
variable {n : Nat} {sh : Dg} {y : Stmt K} {nf cm : Nat → Dg} {A : Nat → Act} {st : Nat → State}
theorem Run.balance (r : Run P Vf n y nf cm A st) : (sumN (fun a => (A a).val) n : Int) = sumN (fun a => (A a).v'.toNat) n + y.pub.toInt := by
  have : ∀ k ≤ n, (st k).u + sumN (fun a => (A a).v'.toNat) k = (st 0).u + sumN (fun a => (A a).val) k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => have s := r.step k hk; have := s.B.1; have := ih (by omega); simp only [sumN]; omega
  have := this n (by omega); have := r.start.2; have := r.fin.2; omega
/-- action b is an active row of policy pol on the message of sc -/
def Good (P : Nat → Par) (Vf : Nat → Dg → Dg → (Nat → K) → Prop) (sh : Dg) (A : Nat → Act) (sc : Scope) (pol : Dg) (b : Nat) : Prop :=
  sc.lo ≤ b ∧ b ≤ sc.hi ∧ (A b).pol (P b) = pol ∧ Vf b (A b).ak (H (P b) "msg" (sh.l ++ sc.l)) (A b).sig ∧ (A b).knode (P b) 4 = (A b).kr
def Quo (P : Nat → Par) (Vf : Nat → Dg → Dg → (Nat → K) → Prop) (sh : Dg) (A : Nat → Act) (sc : Scope) (pol : Dg) (need last T : Nat) : Prop :=
  ∃ L : List Nat, L.length + need = T ∧ (∀ b ∈ L, Good P Vf sh A sc pol b ∧ (A b).idx < last) ∧ L.Pairwise fun b c => (A c).idx < (A b).idx
theorem part_step {x a nf cm s s' T} (q : Step (P a) (Vf a) x a nf cm (A a) s s') (e : x.sh = sh) (lo : (scOf (A a) s).lo ≤ a)
    (p : Quo P Vf sh A (scOf (A a) s) ((A a).pol (P a)) (need1 (A a) s) (last1 (A a) s) T) : Quo P Vf sh A (scOf (A a) s) ((A a).pol (P a)) (need2 (A a) s) (last2 (A a) s) T := by
  unfold need2 last2; split
  · next c =>
    obtain ⟨L, l1, l2, l3⟩ := p; obtain ⟨b1, b2, b3, b4⟩ := q.A3.2 c; have v := q.A3.1; rw [b2, e] at v
    refine ⟨a :: L, by simp; omega, ?_, List.pairwise_cons.2 ⟨fun b hb => by have := (l2 b hb).2; omega, l3⟩⟩
    intro b hb; rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨⟨lo, q.A1.2.1, rfl, v, b3⟩, by omega⟩
    · exact ⟨(l2 b hb).1, by have := (l2 b hb).2; omega⟩
  · exact p
theorem nxt {x a nf cm s s'} (q : Step (P a) (Vf a) x a nf cm (A a) s s') : if a = (scOf (A a) s).hi then need2 (A a) s = 0 ∧ s'.opn = false
    else s'.opn = true ∧ s'.sc = scOf (A a) s ∧ s'.pol = (A a).pol (P a) ∧ s'.need = need2 (A a) s ∧ s'.last = last2 (A a) s := by
  have a4 := q.A4; have a2 := q.A2; split at a4
  · next c => rw [if_pos c, a4.2]; exact ⟨a4.1, rfl⟩
  · next c => rw [if_neg c, a4]; refine ⟨rfl, rfl, ?_, rfl, rfl⟩; dsimp only; split
              · rfl
              · next d => rw [if_neg d] at a2; exact a2.symm
/-- an open state completes its quorum, inside the transaction -/
theorem Run.finish (r : Run P Vf n y nf cm A st) (T) : ∀ k a, a + k = n → (st a).opn → (st a).sc.lo ≤ a →
    ((st a).sc.hi < n) ∧ (Quo P Vf y.sh A (st a).sc (st a).pol (st a).need (st a).last T → ∃ l, Quo P Vf y.sh A (st a).sc (st a).pol 0 l T) := by
  intro k; induction k with
  | zero => intro a e o; obtain rfl : a = n := e; rw [r.fin.1] at o; cases o
  | succ k ih =>
    intro a e o lo; have es : y.sh = y.sh := rfl; have q := r.step a (by omega)
    have sc : scOf (A a) (st a) = (st a).sc := if_pos o
    have nx := nxt q; have a2 := q.A2; have ps := part_step (T := T) q es (sc ▸ lo); rw [sc] at nx ps
    have ih := fun o l => ih (a + 1) (by omega) o l
    refine ⟨by split at nx; omega; have := (ih nx.1 (by rw [nx.2.1]; omega)).1; rwa [nx.2.1] at this, fun p => ?_⟩
    split at a2
    · exact ⟨_, a2 ▸ p⟩
    · next c =>
      rw [a2, need1, last1, if_neg c, if_neg c] at ps; have ps := ps p; split at nx
      · exact ⟨_, nx.1 ▸ ps⟩
      · have := (ih nx.1 (by rw [nx.2.1]; omega)).2; rw [nx.2.1, nx.2.2.1, nx.2.2.2.1, nx.2.2.2.2, a2] at this; exact this ps
/-- Quorum per action: a lies in a range inside the transaction, and t >= 1 rows of that range, at distinct leaves, all of a's pol, verify on H_msg(sh, sc);
t is that of an action b with the same pol. -/
theorem Run.quorum (r : Run P Vf n y nf cm A st) (a) (ha : a < n) : let sc := scOf (A a) (st a)
    sc.lo ≤ a ∧ a ≤ sc.hi ∧ sc.hi < n ∧ y.h.toNat + 64 ≤ sc.D ∧ sc.D ≤ y.h.toNat + 1216 ∧
    ∃ b ≤ a, (A b).pol (P b) = (A a).pol (P a) ∧ 1 ≤ (A b).t.toNat ∧ ∃ l, Quo P Vf y.sh A sc ((A a).pol (P a)) 0 l (A b).t.toNat := by
  have inv : ∀ a < n, (scOf (A a) (st a)).lo ≤ a ∧ ∃ b ≤ a, (A b).pol (P b) = (A a).pol (P a) ∧ 1 ≤ (A b).t.toNat ∧
      Quo P Vf y.sh A (scOf (A a) (st a)) ((A a).pol (P a)) (need2 (A a) (st a)) (last2 (A a) (st a)) (A b).t.toNat := by
    intro a; induction a with
    | zero =>
      intro ha; have es : y.sh = y.sh := rfl; have q := r.step 0 ha; have o : (st 0).opn = false := by rw [r.start.1]; rfl
      have k := q.A1.1 o; have lo : (scOf (A 0) (st 0)).lo ≤ 0 := by simp [scOf, o, k.2.1]
      exact ⟨lo, 0, by omega, rfl, q.S1.1, part_step q es lo ⟨[], by simp [need1, k.2.2], by simp, by simp⟩⟩
    | succ a ih =>
      intro ha; have es : y.sh = y.sh := rfl; have q := r.step _ ha; have q' := r.step a (by omega); obtain ⟨i1, b, b1, b2, b3, b4⟩ := ih (by omega)
      have nx := nxt q'; have a2 := q.A2
      have lo : (scOf (A (a + 1)) (st (a + 1))).lo ≤ a + 1 := by
        split at nx
        · simp [scOf, nx.2, (q.A1.1 nx.2).2.1]
        · rw [scOf, if_pos nx.1, nx.2.1]; omega
      refine ⟨lo, ?_⟩; split at a2
      · next c => exact ⟨a + 1, by omega, rfl, q.S1.1, part_step q es lo ⟨[], by simp [need1, c], by simp, by simp⟩⟩
      · next c =>
        split at nx
        · exact absurd (q.A1.1 nx.2).2.2 c
        · refine ⟨b, by omega, by rw [a2, nx.2.2.1, b2], b3, part_step q es lo ?_⟩
          rw [scOf, if_pos nx.1, need1, last1, if_neg c, if_neg c, a2, nx.2.1, nx.2.2.1, nx.2.2.2.1, nx.2.2.2.2]; exact b4
  have q := r.step a ha; obtain ⟨i1, b, b1, b2, b3, b4⟩ := inv a ha; have nx := nxt q; have a1 := q.A1
  have f := fun o l => r.finish (A b).t.toNat (n - (a + 1)) (a + 1) (by omega) o l
  refine ⟨i1, a1.2.1, ?_, a1.2.2.1, a1.2.2.2.1, b, b1, b2, b3, ?_⟩ <;> split at nx
  · omega
  · have := (f nx.1 (by rw [nx.2.1]; omega)).1; rwa [nx.2.1] at this
  · exact ⟨_, nx.1 ▸ b4⟩
  · have := (f nx.1 (by rw [nx.2.1]; omega)).2; rw [nx.2.1, nx.2.2.1, nx.2.2.2.1, nx.2.2.2.2] at this; exact this b4
/-- tiling: every action of [lo, hi] has this scope (so ranges are equal or disjoint); the range of action 0 has phi <= cap <= v'_0 -/
theorem Run.tile (r : Run P Vf n y nf cm A st) (a) (ha : a < n) : (∀ b, (scOf (A a) (st a)).lo ≤ b → b ≤ (scOf (A a) (st a)).hi → scOf (A b) (st b) = scOf (A a) (st a)) ∧
    y.phi.toNat ≤ (scOf (A 0) (st 0)).cap ∧ (scOf (A 0) (st 0)).cap ≤ (A 0).v'.toNat := by
  refine ⟨?_, (r.step 0 (by omega)).A1.2.2.2.2 rfl⟩
  have up : ∀ a k, a + k < n → a + k ≤ (scOf (A a) (st a)).hi → scOf (A (a + k)) (st (a + k)) = scOf (A a) (st a) := by
    intro a k; induction k with
    | zero => exact fun _ _ => rfl
    | succ k ih =>
      intro p q; have e := ih (by omega) (by omega); have nx := nxt (r.step (a + k) (by omega)); rw [e, if_neg (by omega)] at nx
      exact (if_pos nx.1).trans nx.2.1
  have dn : ∀ a < n, scOf (A (scOf (A a) (st a)).lo) (st (scOf (A a) (st a)).lo) = scOf (A a) (st a) := by
    intro a; induction a with
    | zero => intro p; rw [show (scOf (A 0) (st 0)).lo = 0 by have := (r.quorum 0 p).1; omega]
    | succ a ih =>
      intro p; have nx := nxt (r.step a (by omega)); split at nx
      · rw [show (scOf (A (a + 1)) (st (a + 1))).lo = a + 1 by simp [scOf, nx.2, ((r.step _ p).A1.1 nx.2).2.1]]
      · rw [show scOf (A (a + 1)) (st (a + 1)) = scOf (A a) (st a) from (if_pos nx.1).trans nx.2.1]; exact ih (by omega)
  intro b p q; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p; have := (r.quorum a ha).2.2.1
  rw [up _ k (by omega) (by rw [dn a ha]; exact q), dn a ha]
end Cell.PerCellCircuits
#print axioms Cell.PerCellCircuits.Run.quorum
#print axioms Cell.PerCellCircuits.Run.tile
#print axioms Cell.PerCellCircuits.Run.balance
