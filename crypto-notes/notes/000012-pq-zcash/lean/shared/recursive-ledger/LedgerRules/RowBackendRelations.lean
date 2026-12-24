import LedgerRules.RecursiveRelation
import LedgerRules.LeafRelations
/-! The recursive back end: mg and mv as relations over any gate algebra (the text that is laid out and checked); natural; on values they give a node of the recursive design.
    Ports: own root, then the children's. The public word is a free variable (the object's header digest). -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B)
def pth (o n : Nat) : Path W B := (range n).map fun j => (v.b (o + j), v.w (o + j))
/-- words 0 public, 1 anchor, 2-4 its opening, number 0; a child at o: words t, anchor, path; bits lift, free, path -/
def kidK (o : Nat) : Cks W N B := (.slot 1, .eqW (A.not (v.b o)) (v.w (o + 1)) (A.sel (v.b (o + 1)) A.z (v.w 1))) ::
  (Lift A P (v.w 1) ⟨v.w (o + 1), v.n 0, v.w 2, v.w 3, v.w 4, pth v (o + 2) (P.lgE + 2)⟩).map fun c => (c.1, c.2.gate A (v.b o))
/-- a level at o: sibling, side; tag bit at o + 11 -/
def upsA : W → List Nat → List W
  | x, [] => [x]
  | x, o :: p => x :: upsA (A.Hb (v.b (o + 11)) tls tsn [A.sel (v.b o) (v.w o) x, A.sel (v.b o) x (v.w o)]) p
def stp (o : Nat) : List B := (range 6).map fun j => v.b (o + 6 + j)
/-- a slot at o: word, on; levels; stop bits; tag bits -/
def slotK (o : Nat) : Cks W N B := (.slot 2, .isT A.tt ((stp v o).foldr A.or (A.cB false))) ::
  ((stp v o).zip (upsA A v (v.w o) (range' (o + 1) 5))).map fun y => (.slot 3, .eqW y.1 y.2 (v.w 5))
/-- a step at o: words A, B, out, p, v, q; bits pop A, pop B, emit; the registers go on at o + 6 -/
def popK (o : Nat) : Cks W N B := let h := A.H tls [v.w (o + 3), v.w (o + 4)]
  [(.slot 4, .eqW (v.b o) (v.w o) h), (.slot 5, .eqW (v.b (o + 1)) (v.w (o + 1)) h), (.slot 6, .eqW (v.b (o + 2)) (v.w (o + 2)) (A.H tls [v.w (o + 5), v.w (o + 4)])),
   (.slot 7, .eqN (v.b (o + 2)) (A.bits [v.b o]) (A.bits [A.not (v.b (o + 1))])), (.slot 8, .eqW A.tt (v.w (o + 6)) (A.sel (v.b o) (v.w (o + 3)) (v.w o))),
   (.slot 9, .eqW A.tt (v.w (o + 7)) (A.sel (v.b (o + 1)) (v.w (o + 3)) (v.w (o + 1)))), (.slot 10, .eqW A.tt (v.w (o + 8)) (A.sel (v.b (o + 2)) (v.w (o + 5)) (v.w (o + 2))))]
def chA : W → List Nat → W
  | x, [] => x
  | x, o :: l => chA (A.sel (v.b o) (A.H tls [x, v.w o]) x) l
def sl (s : Nat) : List Nat := (range 18).map (s + 17 * ·)
def mvK (n s a : Nat) : Cks W N B := kidK A P v 5 ++ (sl s).flatMap (slotK A v) ++ (range n).flatMap (fun i => popK A v (a + 6 * i)) ++
  [(.slot 11, .eqW A.tt (v.w a) (v.w s)), (.slot 12, .eqW A.tt (v.w (a + 1)) (chA A v (A.sel (v.b (s + 17)) (v.w (s + 17)) A.z) ((sl s).drop 2))),
   (.slot 13, .eqW A.tt (v.w (a + 6 * n + 2)) (A.sel (v.b 0) (v.w (a + 6 * n)) (A.sel (v.b 1) (v.w (a + 6 * n + 1)) A.z)))]
end
variable (P : Par)
def mgR : Rel Ck := let k := P.lgE + 9; ⟨fun A v => kidK A P v 5 ++ kidK A P v k, fun _ v => v.w 0,
  fun A v => [A.H DomainTagNumber.it [A.sel (v.b 0) (A.H tsn [v.w 5, v.w k]) (v.w 5), v.w 1], A.H DomainTagNumber.it [v.w 5, v.w 6], A.H DomainTagNumber.it [v.w k, v.w (k + 1)]]⟩
def mvR (n : Nat) : Rel Ck := ⟨fun A v => mvK A P v n (P.lgE + 9) (P.lgE + 315), fun _ v => v.w 0, fun A v => [A.H DomainTagNumber.it [v.w (P.lgE + 317), v.w 1], A.H DomainTagNumber.it [v.w 5, v.w 6]]⟩
section
variable {W N B W' N' B' : Type} {f : Fn W N B W' N' B'} {A : Alg W N B} {A' : Alg W' N' B'} (h : Hom f A A') (v : Vars W N B)
theorem pth_hom (o n) : mapP f (pth v o n) = pth (after f v) o n := by simp only [mapP, pth, map_map]; rfl
include h
theorem kid_hom (o) : kidK A' P (after f v) o = mapC f (kidK A P v o) := by
  simp only [kidK, Lift, ancOf, mapC, map_cons, map_nil, Chk.gate, Chk.map, h.not, h.sel, h.z, h.and, h.tt, h.H, h.n, h.uN, h.climb, pth_hom]; rfl
theorem ups_hom : ∀ p x, upsA A' (after f v) (f.w x) p = (upsA A v x p).map f.w
  | [], _ => rfl
  | o :: p, x => by simp only [upsA, map_cons, ← ups_hom p, h.Hb, h.sel, map_nil]; rfl
theorem slot_hom (o) : slotK A' (after f v) o = mapC f (slotK A v o) := by
  have : stp (after f v) o = (stp v o).map f.b := by simp only [stp, map_map]; rfl
  have e : ∀ l : List B, f.b (l.foldr A.or (A.cB false)) = (l.map f.b).foldr A'.or (A'.cB false) := fun l => by induction l <;> simp only [foldr, map, h.cB, h.or, *]
  simp only [slotK, this, show (after f v).w o = f.w (v.w o) from rfl, ups_hom h v, mapC, map_cons, Chk.map, h.tt, e, zip_map, map_map]; rfl
theorem pop_hom (o) : popK A' (after f v) o = mapC f (popK A v o) := by
  simp only [popK, mapC, map_cons, map_nil, Chk.map, h.not, h.sel, h.tt, h.H, h.bits]; rfl
theorem ch_hom : ∀ l x, f.w (chA A v x l) = chA A' (after f v) (f.w x) l
  | [], _ => rfl
  | o :: l, x => by simp only [chA, ch_hom l, h.sel, h.H]; rfl
end
theorem mg_nat : (mgR P).Natural := fun h v => ⟨by simp only [mgR, kid_hom P h]; exact map_append.symm, rfl, by simp only [mgR, map_cons, map_nil, h.H, h.sel]; rfl⟩
theorem mv_nat (n) : (mvR P n).Natural := fun {_ _ _ _ _ _ f _ _} h v => ⟨by
  show _ = mapC f _
  simp only [mvR, mvK, kid_hom P h, funext (slot_hom h v), pop_hom h, mapC, map_append, map_flatMap, map_cons, map_nil, Chk.map, h.tt, h.sel, h.z, ch_hom h]; rfl,
  rfl, by simp only [mvR, map_cons, map_nil, h.H]; rfl⟩
variable {W : Type} [DecidableEq W] {o : Ops W} (v : Vars W U Bool)
def kidW (k : Nat) : Kid W := ⟨v.w k, v.w (k + 1), (v.b k).toNat, v.b (k + 1), true, pth v (k + 2) (P.lgE + 2), []⟩
def popW (a : Nat) : Pop W := ⟨v.b a, v.b (a + 1), v.b (a + 2), v.w (a + 3), v.w (a + 4), v.w (a + 5)⟩
def mgW : Wit W := ⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 1, v.w 1, v.n 0, [kidW P v 5, kidW P v (P.lgE + 9)], [v.b 0], false, false, false, [], [], []⟩
def mvW (n : Nat) : Wit W := ⟨v.w 1, v.w 2, v.w 3, v.w 4, v.w 5, v.w (P.lgE + 317), v.n 0, [kidW P v 5], [], false, v.b 0, v.b 1,
  (sl (P.lgE + 9)).map fun s => ⟨v.b s, v.w s, (range' (s + 1) 5).map fun o => (v.b (o + 11), v.b o, v.w o), stp v s⟩, [], (range' 0 n).map fun i => popW v (P.lgE + 315 + 6 * i)⟩
abbrev Ok (l : Cks W U Bool) : Prop := ∀ c ∈ l, c.2.ok = true
variable {P v}
theorem kid_ok {k g} {w : Wit W} (h : Ok (kidK (val o) P v k)) (u : g.un = 0) (e : (w.x, w.e, w.rt, w.hr, w.sp) = (v.w 1, v.n 0, v.w 2, v.w 3, v.w 4)) :
    (kidW P v k).ok o P g w (o.H DomainTagNumber.it [v.w k, v.w (k + 1)]) := by
  simp only [Prod.mk.injEq] at e
  simp only [Ok, kidK, Lift, map_cons, map_nil, forall_mem_cons, Chk.gate, Chk.ok] at h
  simp only [Kid.ok, kidW, Wit.lw, unlift, Par.ok, Lift, e, u, unOk, all_cons, all_nil, Chk.ok, show (pth v (k + 2) (P.lgE + 2)).length = P.lgE + 2 by simp [pth]]
  cases z : v.b k <;> rw [z] at h
  · simpa [val, zero] using h.1
  · have a := eq_of_beq (a := v.w 1) h.2.1; have b := eq_of_beq (b := v.w 4) h.2.2.1; simp [← a, b]
theorem mg_ok {y q} (h : (mgR P).Holds o v y q) : ∃ rs, q = (Step.n mg rs (mgW P v)).root o :: rs ∧ (mgW P v).ok o P mg rs := by
  have k := forall_mem_append.1 h.1
  refine ⟨_, h.2.2.symm, ?_⟩
  simp only [Wit.ok, mgW, zip_cons_cons, zip_nil_right, all_cons, Bool.and_eq_true]
  exact ⟨⟨⟨rfl, rfl⟩, kid_ok k.1 rfl rfl, kid_ok k.2 rfl rfl, rfl⟩, rfl⟩
omit [DecidableEq W] in
theorem ups_val : ∀ p (x : W), upsA (val o) v x p = (ups o x (p.map fun o => (v.b (o + 11), v.b o, v.w o))).1
  | [], _ => rfl
  | k :: p, x => by simp only [upsA, ups_val p, map_cons, ups, pair]; cases v.b k <;> rfl
omit [DecidableEq W] in
theorem ch_val : ∀ l (x : W), chA (val o) v x l = (chain o x (l.map fun s => (v.w s, v.b s))).1
  | [], _ => rfl
  | _ :: l, _ => ch_val l _
theorem walk_ok {a e0 e1} : ∀ n i, (∀ j < i + n, Ok (popK (val o) v (a + 6 * j))) → v.w (a + 6 * (i + n) + 2) = (if e0 then v.w (a + 6 * (i + n)) else if e1 then v.w (a + 6 * (i + n) + 1) else zero o) →
    walk o true e0 e1 ((range' i n).map fun j => popW v (a + 6 * j)) (v.w (a + 6 * i)) (v.w (a + 6 * i + 1)) (v.w (a + 6 * i + 2))
  | 0, _, _, e => by simpa [walk] using e
  | n + 1, i, h, e => by
    have r := walk_ok n (i + 1) (Nat.add_right_comm i 1 n ▸ h) (Nat.add_right_comm i 1 n ▸ e)
    have k := h i (by omega)
    simp only [Ok, popK, forall_mem_cons, Chk.ok] at k
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, -⟩ := k
    rw [show v.w (a + 6 * (i + 1)) = _ from eq_of_beq k5, show v.w (a + 6 * (i + 1) + 1) = _ from eq_of_beq k6, show v.w (a + 6 * (i + 1) + 2) = _ from eq_of_beq k7] at r
    simp only [range', map_cons, walk, Bool.and_eq_true]
    refine ⟨⟨⟨⟨rfl, k1⟩, k2⟩, ?_⟩, r⟩
    revert k3 k4; simp only [popW]
    cases v.b (a + 6 * i) <;> cases v.b (a + 6 * i + 1) <;> cases v.b (a + 6 * i + 2) <;> simp [val, ofBits, ls]
theorem mv_ok {n y q} (h : (mvR P (n + 1)).Holds o v y q) : ∃ rs, q = (Step.n (mv (n + 1) true) rs (mvW P v (n + 1))).root o :: rs ∧ (mvW P v (n + 1)).ok o P (mv (n + 1) true) rs := by
  have k := h.1
  simp only [mvR, mvK, forall_mem_append, forall_mem_flatMap, forall_mem_cons, mem_range] at k
  obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4, k5, k6, -⟩ := k
  refine ⟨_, h.2.2.symm, ?_⟩
  have w := walk_ok (a := P.lgE + 315) (n + 1) 0 (by simpa using k3) (by rw [Nat.zero_add]; exact eq_of_beq k6)
  rw [show v.w (P.lgE + 315 + 6 * 0) = _ from eq_of_beq k4, show v.w (P.lgE + 315 + 6 * 0 + 1) = _ from eq_of_beq k5, ch_val] at w
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.and_eq_true_iff.2 ⟨kid_ok k1 rfl rfl, rfl⟩⟩, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨beq_self_eq_true _, rfl⟩,
    all_eq_true.2 (forall_mem_map.2 fun s m => ?_)⟩, Bool.and_eq_true_iff.2 ⟨by simp [mvW, mv], w⟩⟩⟩
  have k := k2 s m
  simp only [slotK, forall_mem_cons, forall_mem_map, ups_val, Chk.ok] at k
  have e : ∀ l : List Bool, l.foldr (val o).or ((val o).cB false) = l.contains true := fun l => by induction l <;> simp_all [val]
  exact Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨rfl, Bool.or_eq_true_iff.2 (.inr (e _ ▸ k.1))⟩, all_eq_true.2 k.2⟩
end LedgerRules.RecursiveRows
#print axioms LedgerRules.RecursiveRows.mg_ok
#print axioms LedgerRules.RecursiveRows.mv_ok
#print axioms LedgerRules.RecursiveRows.mv_nat
