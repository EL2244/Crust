import RerandomisableKeys.DeviceSpec
import LedgerRules.KeyRowSound
/-! The circuit for L gives the fact L (EitherOrderSigning.L), once the lane gives the ring equation and the ranges. The join (refines, ledger, authority) goes on from EitherOrderSigning.S = L, the wires and R. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe CompiledCircuits
section
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
def nil0 : Row W U Bool := ⟨[], [], [], []⟩
/-- the witness of EitherOrderSigning.L, read off the circuit's; kap, h, x = salt, key top and (r, -e') of each row -/
def lwOf (i : OIn W U Bool) (kap : Nat → W × W) (h : Nat → E.Hh) (x : Nat → E.X) : LWit E := let w := i.2.1; let a := i.2.2.headD nil0
  let op := fun c rest blinds => (⟨c, E.o.H DomainTagNumber.al [c, (val E.o).n2 w.lo w.hi], rest, List.map (owOf (val E.o) w.au) blinds, blinds⟩ : Open W)
  ⟨i.1.Ap, i.1.A, i.1.m, i.1.k.toNat, w.lo.toNat, w.hi.toNat, (a.ns.headD 0).toNat, op w.z w.rest w.blinds, op w.zP w.restP w.blindsP, w.au, a.key (val E.o), a.snd (val E.o), w.blindsP.headD (z E),
    fun n => let r := i.2.2.tail.getD n nil0; ⟨kap n, h n, x n, r.snd (val E.o), r.path⟩⟩
variable {E G}
theorem riseW_last {o : Ops W} (hd t kr) : ∀ (l : List (Row W U Bool)) (j : Nat) p, j + l.length < 2 ^ 64 → allOk (riseW (val o) hd t kr j p l) → t.toNat ≤ j + l.length
  | [], j, _, b, k => by simpa [allOk, riseW, Chk.ok, lt_val (j := j) b, show (val o).cB false = false from rfl] using k
  | _ :: l, j, _, b, k => by have := riseW_last hd t kr l (j + 1) _ (by simp at b; omega) fun c m => k c (.tail _ (.tail _ m)); simp; omega
omit [DecidableEq W] in
theorem idx_lt' : ∀ p : List (Bool × W), AppendTrees.idx p < 2 ^ p.length
  | [] => Nat.one_pos
  | (b, _) :: p => by have := idx_lt' p; rw [← ofBits_idx] at *; cases b <;> simp [ofBits, Nat.pow_succ] at * <;> omega
theorem ord_spec {P : Par} (hP : P.Ok) (on : ∀ r, G.off r = false) (M : G.M = false) (C : G.C = P.C) (al : G.alg = 1) (t16 : G.T < 2 ^ 16) (d64 : G.d ≤ 64) {i kap h x vk}
    (sh : LedgerRules.ChainCircuits.Tr.oin.map unit i = OIn.blankL P G.T G.d) (k : P.ok (OIn.cks (val E.o) P G.d 1 i))
    (ak : ∀ (n : Nat) r, i.2.2.tail[n]? = some r → r.key (val E.o) = E.o.H DomainTagNumber.ak ((kap n).1 :: (kap n).2 :: E.enc (h n)))
    (lane : ∀ n < G.T, E.lift (vk n) = E.up (h n) + E.f (x n) ∧ E.P (x n)) : ok G (L E G (itemS (val E.o) i.1) vk (lwOf E i kap h x)) = true := by
  obtain ⟨s, w, rs⟩ := i
  have b1 : w.blinds.length = P.C := by simpa [LW.map, OIn.blankL] using congrArg (·.2.1.blinds.length) (show (_, w.map unit, _) = _ from sh)
  have b2 : w.blindsP.length = P.C := by simpa [LW.map, OIn.blankL] using congrArg (·.2.1.blindsP.length) (show (_, w.map unit, _) = _ from sh)
  have rs0 : rs.map Row.shape = linkShape G.T G.d := by
    have := congrArg (·.2.2.map Row.shape) (show (_, _, rs.map (Row.map unit)) = _ from sh)
    simp [OIn.blankL, Function.comp_def, Row.shape, Row.map, Row.blank, blankP, mapP] at this; exact this
  simp only [Par.ok, hP.on, Bool.false_or, OIn.cks, Lcore, List.all_eq_true, List.forall_mem_append, List.forall_mem_cons] at k
  obtain ⟨⟨⟨k1, k2, k3, k4, -⟩, k5, k6, -⟩, k7⟩ := k
  obtain _ | ⟨a, _ | ⟨r, l⟩⟩ := rs; cases rs0; simp [ordMet, Chk.ok, Alg.tt, val] at k7
  obtain ⟨sa, sr⟩ := List.cons.inj rs0
  have ln : l.length + 1 = G.T := by simpa using congrArg List.length sr
  have sy : ∀ n < G.T, ∃ u v p, (r :: l)[n]? = some ⟨[u, v], [], [], p⟩ ∧ p.length = G.d := fun n m => by
    have e := List.getElem?_eq_getElem (l := r :: l) (i := n) (by simpa [ln] using m)
    have := List.eq_of_mem_replicate (sr ▸ List.mem_map_of_mem (f := Row.shape) (List.mem_of_getElem? e))
    generalize (r :: l)[n]'_ = y at e this
    match y, this with | ⟨[u, v], [], [], p⟩, q => exact ⟨u, v, p, e, congrArg (·.2.2.2) q⟩
  obtain ⟨kr, hv, t, rfl⟩ : ∃ kr hv t, a = ⟨[kr, hv], [t], [], []⟩ := match a, sa with | ⟨[u, v], [t], [], []⟩, _ => ⟨u, v, t, rfl⟩
  simp only [ordMet, List.forall_mem_cons] at k7
  have th := riseW_last _ _ _ l 1 _ (by omega) k7.2.2
  have rk : ∀ c bl, rkOf (val E.o) P c bl = E.o.H DomainTagNumber.rk (c :: bl) := fun _ _ => by rw [rkOf, show LedgerRules.ChainCircuits.u (val E.o) P .i_rk_o = id from funext fun _ => by simp [LedgerRules.ChainCircuits.u, hP.on], List.map_id]; rfl
  have op : ∀ c rest bl, openA (val E.o) P w.au c rest bl w.lo w.hi = E.o.H DomainTagNumber.A [E.o.H DomainTagNumber.rk (E.o.H DomainTagNumber.al [c, (val E.o).n2 w.lo w.hi] :: bl.map (owOf (val E.o) w.au)), rest] := fun _ _ _ => by
    simp only [openA, rk, LedgerRules.ChainCircuits.u, hP.on]; rfl
  rw [op] at k1 k4
  simp only [Chk.ok, beq_iff_eq, Alg.tt, val, id, Bool.not_true, Bool.false_or, Bool.not_not, Bool.or_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, Bool.not_eq_true', ← UInt64.toNat_inj, UInt64.reduceToNat, List.headD_cons] at k1 k2 k3 k4 k5 k6 th
  have re : s.k.toNat = w.lo.toNat → ∃ n, max 1 t.toNat ≤ n ∧ (((r :: l).take n).map (·.place (val E.o))).Pairwise (· < ·) ∧ ∀ y ∈ (r :: l).take n, (y.below (val E.o) true kr).2.ok := fun e => by
    have g : w.hd = true := k3.resolve_right (by omega)
    rw [g] at k7; obtain ⟨n, -, u, q, f⟩ := riseW_ok _ _ l 1 _ (by omega) k7.2.2
    exact ⟨n + 1, by simp at u; omega, q, List.forall_mem_cons.2 ⟨k7.2.1, f⟩⟩
  simp only [ok, L, on, lwOf, LWit.real, u, M, hs, dsC, alC, auC, al, Bool.false_or, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.false_eq_true, ite_false, UInt64.ofNat_toNat, List.length_map, List.headD_cons, List.tail_cons, b1, b2, C, and_true, true_and, or_true, List.getD_eq_getElem?_getD]
  refine ⟨⟨by have := k3.imp (fun g => k5.resolve_left (by simp [g])) id; omega, fun n m => ?_⟩, rfl, k1, rfl, by have := k3.imp (fun g => k5.resolve_left (by simp [g])) id; omega, k2,
    (by simpa [Chk.ok, Alg.tt, val] using k7.1 : w.au = auOf (val E.o) 1 G.d t [kr, hv]), by omega, fun n m => (lane n m).1, fun n m => (lane n m).2, fun n m => ?_, ?_, k4.imp (fun g => k5.resolve_left (by simp [g])) id, .inr ?_⟩
  · obtain ⟨_, _, _, e, q⟩ := sy n m; simpa [e] using q
  · split at m; swap; cases m
    obtain ⟨j, a, -, f⟩ := re ‹_›; have m := List.mem_range.1 m
    obtain ⟨_, _, _, e, -⟩ := sy n (by omega)
    have f := f _ (List.mem_of_getElem? ((List.getElem?_take_of_lt (by omega : n < j)).trans e)); have g := ak n _ e
    simp only [e, Option.getD_some, LRow.pw, LRow.ak, hs, akC, u, on, Bool.false_eq_true, ite_false, ← g, climb, ← climb_val]
    simp only [Row.below, Chk.ok, Bool.not_true, Bool.false_or, beq_iff_eq] at f; exact f
  · split; swap; exact .nil
    obtain ⟨j, a, q, -⟩ := re ‹_›
    refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {y n} my mn lt => ?_)
    have my := List.mem_range.1 my; have mn := List.mem_range.1 mn
    obtain ⟨_, _, p1, e1, q1⟩ := sy y (by omega); obtain ⟨_, _, p2, e2, q2⟩ := sy n (by omega)
    have := List.pairwise_iff_getElem.1 q y n (by simp; omega) (by simp; omega) lt
    have c1 := idx_lt' p1; have c2 := idx_lt' p2; have := Nat.pow_le_pow_right (by decide : 0 < 2) d64
    simp only [List.getElem_map, List.getElem_take, (List.getElem?_eq_some_iff.1 e1).2, (List.getElem?_eq_some_iff.1 e2).2, Row.place, val, ofBits_idx, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', q1, q2, e1, e2, Option.getD_some] at *
    omega
  · cases q : w.blindsP with
    | nil => have := hP.C.1; simp [q] at b2; omega
    | cons => rfl
end
open TowerField RowChecker Leaf in
/-- The link circuit's constraints and its lane give the link relation EitherOrderSigning.L. The hypothesis on the lane is that copy n's hashed planes code an h n that meets the ring equation and the ranges with the public planes vk n. -/
theorem ord_cell {E : Env W4} {G : Cls W4} {I : Inst} {net chid} (o : E.o = I.o) (cv : I.cv DomainTagNumber.ak = encW (tagCv net chid DomainTagNumber.ak)) (hk : ∀ l, I.o.H DomainTagNumber.ak l = hashT net chid DomainTagNumber.ak l) {P : LedgerRules.ChainCircuits.Par} (hP : P.Ok) (on : ∀ r, G.off r = false) (M : G.M = false) (C : G.C = P.C) (al : G.alg = 1) (t16 : G.T < 2 ^ 16) (d64 : G.d ≤ 64)
    {Lg : Calls} (hL : ∀ t lf k p q lo hi, Lg t lf k p q lo hi → realC t lf k p q = (lo, hi)) {ex n p Ly gs xb} (k : checkW P G.T G.d I.cv ex n p Ly gs xb = true)
    {w} (one : w 168 = 1#64) (bk : ∀ b < (parse ex).NB, BK Lg (blk w b)) (rows : ∀ r ∈ table (parse ex) n, r.Holds w) {h x vk}
    (rd : ∀ (j : Nat) b, xb[j]? = some b → E.enc (h j) = planes w b) (lane : ∀ j < G.T, E.lift (vk j) = E.up (h j) + E.f (x j) ∧ E.P (x j)) :
    ok G (L E G (decW (d4 w 169)) vk (lwOf E (LedgerRules.ChainCircuits.Tr.oin.ofVars (OIn.blankL P G.T G.d) (wit Ly decW w)) (fun j => let l := (gs[j]?.map (keySalt w ·.2)).getD []; (l.getD 0 .z, l.getD 1 .z)) h x)) = true := by
  obtain ⟨a, b, c⟩ := ord_rows hL cv k one bk rows
  rw [← o] at a b c; rw [← b]
  refine ord_spec hP on M C al t16 d64 (LedgerRules.ChainCircuits.Tr.unit_ofVars ..) a (fun j r e => ?_) lane
  obtain ⟨g, q, u, v, y⟩ := c j r e
  rw [y, u, rd j q v, o, hk]; rfl
/-- the slot: L on (f, vk) and R on the same f and vk give the evidence that Cov asks for -/
theorem ord_slot {W : Type} [DecidableEq W] {E : Env W} {G : Cls W} {ch f vk l r} (a : ok G (L E G f vk l) = true) (b : ∀ n < G.T, ok G (R E G ch f n (vk n) (r n)) = true) :
    S E G ch f f ⟨vk, l, f, vk, r, false⟩ = true := by
  simp only [S, Bool.false_eq_true, ite_false]; rw [ok, List.all_append]; exact Bool.and_eq_true_iff.2 ⟨a, by simpa using .inr b⟩
#print axioms ord_slot
#print axioms ord_spec
#print axioms ord_cell
end EitherOrderSigning
