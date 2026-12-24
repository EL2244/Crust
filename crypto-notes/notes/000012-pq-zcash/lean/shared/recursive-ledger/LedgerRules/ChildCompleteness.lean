import LedgerRules.ChildHonestTable
/-! COMPLETENESS of the child relation: the builder's reads, laid end to end, give a table that Holds. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.ChildWeights
open Safe
variable {o : Ops W4}
def oAt (l : List Rd) : Nat → W4 | 0 => .z | i+1 => (l[i]?.map (·.prev)).getD .z
def tabOfReads (o : Ops W4) (pk : W4) (Kp : List U → W4) (X : Nat → U) (R : Nat) (l : List Rd) : Tab :=
  ⟨R, fun i => match l[i]? with
    | some r => r.row o pk (oAt l i)
    | none => fun w => if 260 ≤ w ∧ w < 264 then lim (oAt l i) (w - 260) else 0, X, pk, Kp⟩
def Rd.opn (r : Rd) : Option Rd := if r.last then none else some r
def After (o : Ops W4) (r : Rd) : Option Rd → Prop | none => r.first = true | some a => r.first = false ∧ r.j = a.j ∧ a.prev = r.link o
/-- runs end to end; p = the read whose run is open -/
def Runs (o : Ops W4) : Option Rd → List Rd → Prop | p, [] => p = none | p, r :: t => After o r p ∧ Runs o r.opn t
theorem Runs.at : ∀ {l : List Rd} {p i a}, Runs o p l → l[i]? = some a →
    match l[i+1]? with | none => a.opn = none | some r => After o r a.opn
  | [_], _, 0, _, h, rfl => h.2
  | _ :: _ :: _, _, 0, _, h, rfl => h.2.1
  | _ :: _, _, i+1, _, h, e => Runs.at (i := i) h.2 e
def stL : List Rd → U | [] => 0 | r :: t => gt r.first (eb r.j) ^^^ stL t
theorem stL_app (a b) : stL (a ++ b) = stL a ^^^ stL b := by induction a <;> simp [stL, *, UInt64.xor_assoc]
theorem lim_z (j) : lim .z j = 0 := by unfold lim; split <;> rfl
theorem tab_holds {pk Kp X R l} (w : WiredQuad o pk Kp finB) (len : l.length < R) (g : ∀ r ∈ l, r.Good o X) (s : Runs o none l)
    (b : stL l = (tabOfReads o pk Kp X R l).beW 8) : (tabOfReads o pk Kp X R l).Holds := by
  generalize e : tabOfReads o pk Kp X R l = L at *
  obtain ⟨rfl, rfl, rfl, rfl⟩ : L.R = R ∧ L.X = X ∧ L.pk = pk ∧ L.Kp = Kp := by subst e; exact ⟨rfl, rfl, rfl, rfl⟩
  have lv : ∀ i r, l[i]? = some r → L.T i = r.row o L.pk (oAt l i) := fun i r h => by
    have := congrArg (·.T i) e; simp only [tabOfReads, h] at this; exact this.symm
  have dd : ∀ i, l[i]? = none → ∀ w, L.T i w = if 260 ≤ w ∧ w < 264 then lim (oAt l i) (w - 260) else 0 := fun i h w => by
    have := congrArg (·.T i w) e; simp only [tabOfReads, h] at this; exact this.symm
  have ow : ∀ i, w4 (L.T i) 260 = oAt l i := fun i => by
    cases h : l[i]? with
    | some r => rw [lv i r h]; exact r.row_grp o _ _ (g := 65) (by omega)
    | none => exact w4_eq fun j k => by rw [dd i h, if_pos (by omega), Nat.add_sub_cancel_left]
  have ok : ∀ i, RowOk L i := fun i => by
    cases h : l[i]? with
    | none =>
      refine dead_ok (fun w q => by rw [dd i h, if_neg (by omega)]) fun w => ?_
      have : l[i+1]? = none := by simp at h ⊢; omega
      simp [Tab.nx, dd _ this, oAt, h, lim_z]
    | some r =>
      have n := nx_eq (L := L) (i := i) (by have := (List.getElem?_eq_some_iff.1 h).1; omega)
      refine live_ok w (lv i r h) (g r (List.mem_of_getElem? h)) (fun f => ?_) (by rw [n, ow, oAt, h]; rfl) ?_
      · cases i with
        | zero => cases l <;> cases h; exact absurd (f ▸ s.1 : false = true) nofun
        | succ i =>
          have p := List.getElem?_eq_getElem (l := l) (i := i) (by have := (List.getElem?_eq_some_iff.1 h).1; omega)
          have := s.at p
          simp only [h, Rd.opn] at this
          rw [oAt, p]
          split at this
          · exact absurd (f ▸ this : false = true) nofun
          · exact this.2.2
      · have := s.at h
        rw [n]
        cases q : l[i+1]? with
        | none => simp only [q, Rd.opn] at this; cases u : r.last <;> simp [u, dd _ q, gt] at this ⊢
        | some y =>
          simp only [q, Rd.opn] at this
          rw [lv _ y q, Rd.row_one _ _ _ _ (by omega), Rd.row_one _ _ _ _ (by omega)]
          cases u : r.last <;> simp [u, After] at this <;> simp [Rd.one, gt, this]
  refine ⟨fun i _ => (ok i).eqn, ?_, fun i _ => ?_, fun i _ s hs h hh => ?_⟩
  · have : ∀ n, L.stSum n = stL (l.take n) := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Tab.stSum, ih, List.take_add_one, stL_app, UInt64.xor_comm]
        cases h : l[n]? with
        | none => rw [dd n h]; rfl
        | some r => rw [lv n r h, Rd.row_one _ _ _ _ (by omega)]; simp [stL, Rd.one]
    rw [this, List.take_of_length_le (by omega), b]
  · cases h : l[i]? with
    | none => exact adds_zero fun w q => by rw [dd i h, if_neg (by omega)]
    | some r => rw [lv i r h]; exact fill_adds _
  · cases q : l[i]? with
    | none => simp (disch := omega) only [dd i q, if_neg, ite_self]; unfold Bor; decide
    | some r => rw [lv i r q]; exact fill_bor _ _ s hs h hh
/-- the null child: all words 0 -/
theorem null_holds (R pk Kp) : (⟨R, fun _ _ => 0, fun _ => 0, pk, Kp⟩ : Tab).Holds := by
  refine ⟨fun i _ => RowOk.eqn (dead_ok (fun _ _ => rfl) fun _ => by simp [Tab.nx]), ?_, fun _ _ => adds_zero fun _ _ => rfl,
    fun _ _ _ _ _ _ => by simp only [ite_self]; unfold Bor; decide⟩
  have : ∀ k, Tab.stSum ⟨R, fun _ _ => 0, fun _ => 0, pk, Kp⟩ k = 0 := fun k => by induction k <;> simp [Tab.stSum, *]
  rw [this]; simp [Tab.beW, Tab.be]

variable (o) (two : Bool) (files : Nat → List W4)
/-- the reads of runQuad -/
def runR (ka : W4) (b j : Nat) : Bool → Nat → List Rd
  | _, 0 => []
  | go, w+1 => if w < b then [] else
      ⟨chQuad o two files (nxt two w), ka, w, nxt two w, sortW o (files w),
        ((sortW o (files w)).takeWhile (o.lt · (finB ka (.ofNat w)))).length, j, !go, nxt two w ≤ b⟩ :: runR ka b j true (nxt two w)
termination_by _ n => n
decreasing_by unfold nxt; split <;> omega
def poolR (n : Nat) (l : List ((Bool × W4 × U) × Nat)) : List Rd :=
  l.flatMap fun y => if y.1.1 then runR o two files (kaOf (val o) true y.1.2.1) y.1.2.2.toNat y.2 false n else []
/-- port words: hr, nonce, then (ka, lo, be) a run -/
def portX (nonce : Nat → U) (n : Nat) (ps : Ps W4) (w : Nat) : U :=
  if w < 4 then lim (chQuad o two files n) w else if w < 6 then nonce w else
    let r := portQuad o two true n ps (w/6 - 1)
    if w % 6 < 4 then lim (r.w (val o) 0) (w % 6) else if w % 6 = 4 then r.n (val o) 0 else bU (r.b (val o) 0)
def mkTab (pk : W4) (Kp : List U → W4) (nonce : Nat → U) (R n : Nat) (ps : Ps W4) : Tab := tabOfReads o pk Kp (portX o two files nonce n ps) R (poolR o two files n ps.zipIdx)
variable {o two files} {P : Par} {pk Kp} (w : WiredQuad o pk Kp finB) (cap : ∀ w, (files w).length / 3 < 4^14)
include w cap
theorem runR_ok {X ka b j tl} (hj : j < 8) (k : w4 X (6+6*j) = ka) (lo : X (10+6*j) = .ofNat (nxt two b)) (t : Runs o none tl) :
    ∀ n go rs, n ≤ 2^24 → runQuad o P two true 13 8 files ka b j go n = some rs → (go = false → w4 X 0 = chQuad o two files n) →
      let l := runR o two files ka b j go n
      l.length = rs.length ∧ (∀ r ∈ l, r.Good o X) ∧ stL l = gt (!go && decide (b < n)) (eb j) ∧
      ∀ p, (match p with | none => b < n → go = false | some a => b < n ∧ go = true ∧ j = a.j ∧ a.prev = chQuad o two files n) →
        Runs o p (l ++ tl) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro go rs h24 e hr
    have nil : ¬ b < n → ∀ p : Option Rd, (match p with | none => b < n → go = false | some a => b < n ∧ go = true ∧ j = a.j ∧ a.prev = chQuad o two files n) →
        Runs o p ([] ++ tl) := fun q p h => by cases p; exact t; exact absurd h.1 q
    cases n with
    | zero => rw [runQuad] at e; cases e; rw [runR]; exact ⟨rfl, nofun, by simp [stL, gt], nil (by omega)⟩
    | succ n =>
      rw [runQuad] at e; rw [runR]
      split at e
      · next q => cases e; rw [if_pos q]; exact ⟨rfl, nofun, by simp [stL, gt]; omega, nil (by omega)⟩
      · next q =>
        simp only [w.fin] at e
        split at e
        case isFalse => cases e
        next u =>
        obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 e
        have le : nxt two n ≤ n := by unfold nxt; split <;> omega
        have ⟨i1, i2, i3, i4⟩ := ih _ (by omega) _ s (by omega) hs nofun
        rw [if_neg q]
        rw [chQuad] at hr ⊢
        refine ⟨by simp [i1], List.forall_mem_cons.2 ⟨⟨⟨h24, Nat.lt_of_le_of_lt le h24, hj, (List.takeWhile_sublist _).length_le,
          by rw [length_sortW]; exact cap n⟩, w.lt ▸ u.1, w.lt ▸ u.2, k, fun y => ?_, fun y => hr (by simpa using y)⟩, i2⟩,
          by simp [stL, i3, gt, show b < n + 1 by omega], fun p hp => ⟨?_, i4 _ ?_⟩⟩
        · have y := of_decide_eq_true y
          exact lo.trans (congrArg _ (by cases two <;> simp [nxt] at y ⊢ <;> omega))
        · cases p with
          | none => simp [After, hp (by omega)]
          | some a => exact ⟨by simp [hp.2.1], hp.2.2⟩
        · by_cases y : nxt two n ≤ b <;> simp [Rd.opn, y] <;> omega
theorem poolR_ok {X n} (h24 : n ≤ 2^24) (hr : w4 X 0 = chQuad o two files n) : ∀ (ps : Ps W4) k rs, k + ps.length ≤ 8 →
    (∀ y ∈ ps.zipIdx k, owesQuad n y.1 = true → w4 X (6+6*y.2) = kaOf (val o) true y.1.2.1 ∧ X (10+6*y.2) = .ofNat (nxt two y.1.2.2.toNat)) →
    poolQuad o P two true 13 8 files n (ps.zipIdx k) = some rs → let l := poolR o two files n (ps.zipIdx k)
    l.length = rs.length ∧ (∀ r ∈ l, r.Good o X) ∧ Runs o none l ∧
      ∀ a, tb (stL l) a = (decide (k ≤ a) && (ps[a-k]?.map (owesQuad n)).getD false)
  | [], _, _, _, _, e => by cases e; exact ⟨rfl, nofun, rfl, by simp [poolR, stL, tb_zero]⟩
  | p :: ps, k, rs, c, x, e => by
    simp only [List.zipIdx_cons, poolQuad, Option.bind_eq_some_iff, Option.map_eq_some_iff, List.length_cons, List.forall_mem_cons] at e c x
    obtain ⟨a, ha, t, ht, rfl⟩ := e
    have ⟨b1, b2, b3, b4⟩ := poolR_ok h24 hr ps (k+1) t (by omega) x.2 ht
    have ⟨l, e, a1, a2, a3, a4⟩ : ∃ l, poolR o two files n ((p :: ps).zipIdx k) = l ++ poolR o two files n (ps.zipIdx (k+1)) ∧ l.length = a.length ∧
        (∀ r ∈ l, r.Good o X) ∧ stL l = gt (owesQuad n p) (eb k) ∧ Runs o none (l ++ poolR o two files n (ps.zipIdx (k+1))) := by
      refine ⟨_, rfl, ?_⟩
      cases s : p.1 <;> simp only [s, Bool.false_eq_true, ite_false, ite_true] at ha ⊢
      · cases ha; exact ⟨rfl, nofun, by simp [stL, owesQuad, s, gt], b3⟩
      · by_cases q : p.2.2.toNat < n
        · have z := x.1 (by simp [owesQuad, s, q])
          have ⟨a1, a2, a3, a4⟩ := runR_ok w cap (by omega) z.1 z.2 b3 n false a h24 ha fun _ => hr
          exact ⟨a1, a2, by simpa [owesQuad, s] using a3, a4 none fun _ => rfl⟩
        · cases n with
          | zero => rw [runQuad] at ha; cases ha; rw [runR]; exact ⟨rfl, nofun, by simp [stL, owesQuad, gt], b3⟩
          | succ n =>
            rw [runQuad, if_pos (by omega)] at ha; cases ha; rw [runR, if_pos (by omega)]
            exact ⟨rfl, nofun, by simp [stL, owesQuad, gt, q], b3⟩
    simp only [e]
    refine ⟨by simp [a1, b1], fun r m => (List.mem_append.1 m).elim (a2 r) (b2 r), a4, fun y => ?_⟩
    have : tb (gt (owesQuad n p) (eb k)) y = (owesQuad n p && decide (k = y)) := by
      cases owesQuad n p <;> simp [gt, tb_zero, tb_eb (show k < 64 by omega)]
    rw [stL_app, tb_xor, a3, b4, this]
    rcases Nat.lt_trichotomy k y with u | rfl | u
    · simp [show k ≠ y by omega, show k + 1 ≤ y from u, show k ≤ y by omega, show y - k = y - (k+1) + 1 by omega]
    · simp [show ¬ k + 1 ≤ k by omega]
    · simp [show k ≠ y by omega, show ¬ k + 1 ≤ y by omega, show ¬ k ≤ y by omega]
/-- If the builder answers for R rows, the table of R + 1 rows Holds and each position meets V's duty on its own port. -/
theorem child_complete {R n nonce rows} {ps : Ps W4} (h24 : n ≤ 2^24) (c : ps.length ≤ 8)
    (e : buildQuad o P two true 13 8 R files n ps = some rows) : let L := mkTab o two files pk Kp nonce (R+1) n ps
    L.Holds ∧ ∀ y ∈ ps.zipIdx, Duty L o (chQuad o two files n) n (y.1, if owesQuad n y.1 then some y.2 else none) := by
  intro L
  simp only [buildQuad, Option.bind_eq_some_iff] at e
  obtain ⟨rs, hr, e⟩ := e
  have le : rs.length ≤ R := Classical.byContradiction fun q => by simp [q] at e
  have x0 : w4 L.X 0 = chQuad o two files n := rfl
  have x : ∀ j k, k < 6 → L.X (6+6*j+k) = (let r := portQuad o two true n ps j
      if k < 4 then lim (r.w (val o) 0) k else if k = 4 then r.n (val o) 0 else bU (r.b (val o) 0)) := fun j k h => by
    show portX .. = _
    rw [portX, if_neg (by omega), if_neg (by omega), show (6+6*j+k)/6 - 1 = j by omega, show (6+6*j+k)%6 = k by omega]
  have be : ∀ j, L.be j = (ps[j]?.map (owesQuad n)).getD false := fun j => by
    rw [Tab.be, show 11+6*j = 6+6*j+5 by omega, x j 5 (by omega), portQuad]
    cases ps[j]? with
    | none => rfl
    | some p => simp only [Option.map_some, Option.getD_some]; cases owesQuad n p <;> rfl
  have pv : ∀ y ∈ ps.zipIdx, owesQuad n y.1 = true → w4 L.X (6+6*y.2) = kaOf (val o) true y.1.2.1 ∧
      L.X (10+6*y.2) = .ofNat (nxt two y.1.2.2.toNat) := fun y m z => by
    have p := List.mem_zipIdx_iff_getElem?.1 m
    exact ⟨w4_eq fun k h => by simp [x _ k (by omega), h, portQuad, p, z, Row.w],
      by rw [show 10+6*y.2 = 6+6*y.2+4 by omega]; simp [x _ 4 (by omega), portQuad, p, z, Row.n]⟩
  have ⟨a1, a2, a3, a4⟩ := poolR_ok w cap h24 x0 ps 0 rs (by omega) pv hr
  refine ⟨tab_holds w (by omega) a2 a3 (tb_ext fun j _ => ?_), fun y m => ?_⟩
  · have : ∀ k, L.beW k = mkW L.be k := fun k => by induction k <;> simp [Tab.beW, mkW, *]
    show _ = tb (L.beW 8) j
    rw [a4, this, tb_mkW _ _ _ (by omega), be]
    by_cases q : j < 8
    · simp [q]
    · simp [q, List.getElem?_eq_none (show ps.length ≤ j by omega)]
  · have p := List.mem_zipIdx_iff_getElem?.1 m
    cases z : owesQuad n y.1
    · exact fun s => by simpa [owesQuad, show y.1.1 = true from s] using z
    · refine ⟨by have := (List.getElem?_eq_some_iff.1 p).1; omega, x0, by simp [be, p, z], (pv y m z).1, fun _ => ?_⟩
      rw [(pv y m z).2, UInt64.toNat_ofNat']; refine Nat.le_trans (Nat.mod_le ..) ?_
      unfold nxt; split <;> simp
end LedgerRules.ChainCircuits.ChildWeights
#print axioms LedgerRules.ChainCircuits.ChildWeights.child_complete
#print axioms LedgerRules.ChainCircuits.ChildWeights.null_holds
