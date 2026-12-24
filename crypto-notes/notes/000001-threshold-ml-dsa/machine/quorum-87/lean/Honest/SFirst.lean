import Honest.SDef
import Honest.BRead
import Honest.BCut
import Model.SR.LocalB
/-! Round 1. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
theorem kp_mem {R : Par} (ok : R.Ok) {i j : Place} (hi : i ∈ R.places) (hj : j ∈ keyPlaces R i) : j ∈ R.places ∧ j ≠ i ∧ i ∈ keyPlaces R j := by
  unfold keyPlaces at *
  cases hk : R.kind with
  | batch => simp [hk] at hj
  | keygen =>
    have hN := ok.N_nil (by simp [hk]) (by simp [Par.pk, hk])
    simp only [hk, List.mem_filter, Par.places, hN, List.append_nil, decide_eq_true_eq] at *
    exact ⟨hj.1, hj.2, hi, fun e => hj.2 e.symm⟩
  | reshare =>
    have hN := (ok.N_ok hk).2.2.1
    simp only [hk] at hj ⊢
    by_cases s : i ∈ R.S
    · rw [if_pos s] at hj
      have a := hN j hj; have b := ok.S_old i s
      have nj : j ∉ R.S := fun h => by have := ok.S_old j h; omega
      have ne : j ≠ i := fun e => nj (e ▸ s)
      rw [if_neg nj]
      exact ⟨List.mem_append_right _ hj, ne, List.mem_filter.2 ⟨hi, decide_eq_true fun e => ne e.symm⟩⟩
    · rw [if_neg s] at hj
      have h := List.mem_filter.1 hj; have ne : j ≠ i := of_decide_eq_true h.2
      refine ⟨h.1, ne, ?_⟩
      split
      · exact (List.mem_append.1 hi).resolve_left s
      · exact List.mem_filter.2 ⟨hi, decide_eq_true fun e => ne e.symm⟩
theorem lookup_pair {β : Type} {l : List Place} (f : Place → β) {b : Place} (h : b ∈ l) : (l.map fun j => (j, f j)).lookup b = some (f b) := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    by_cases e : b = a
    · subst e; simp [List.lookup]
    · have : (b == a) = false := by simpa using e
      simp only [List.map_cons, List.lookup, this]
      exact ih ((List.mem_cons.1 h).resolve_left e)
theorem find_pair {β : Type} (l : List Place) (f : Place → β) (b : Place) :
    ((l.map fun j => (j, f j)).find? fun x => decide (x.1 = b)).map (·.2) = if b ∈ l then some (f b) else none := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases e : a = b
    · subst e; simp
    · have e' : ¬ b = a := fun h => e h.symm
      simp only [List.map_cons, List.find?_cons, e, decide_false, ih, List.mem_cons, e', false_or]
theorem getD_idx {α β : Type} [BEq α] [LawfulBEq α] {l : List α} (f : α → β) {a : α} (h : a ∈ l) (z : β) : (l.map f).getD (l.idxOf a) z = f a := by
  have hl := List.idxOf_lt_length_of_mem h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]; rfl
theorem len_bytes {n : Nat} (y : Fin n → Fin 256) : (bytesOf y).length = n := by simp [bytesOf]
theorem len_flatY (l : List Y) : (flatY l).length = 64 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [flatY, List.flatMap_cons, List.length_append, len_bytes, List.length_cons] at *; omega
theorem len_flat {l : List Bytes} {n : Nat} (h : ∀ x ∈ l, x.length = n) : l.flatten.length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatten_cons, List.length_append, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx), List.length_cons, Nat.mul_succ]; omega
theorem tab_getD {α : Type} (l : List α) (z : α) : tab l.length (fun k => l.getD k z) = l := by
  apply List.ext_getElem (by simp [tab])
  intro k h1 h2
  simp [tab, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
theorem stop_pos (R : Par) (i : Place) : 0 < R.stop i := by
  unfold Par.stop; repeat' split
  all_goals omega

theorem join_step (R : Par) (ω : Om) (J : Join) {i : Place} (hin : i ∈ R.places) : ∃ t, (alone R i).step ω .init (.join i J) =
    (.msg (R.send (view (alone R i).C ω i J) J.key i []), t) ∧ t.join i = some J ∧ t.tr i = [] ∧ t.dead i = false := by
  have c : i ∈ (alone R i).places ∧ (alone R i).C i = false ∧ (RunSt.init.join i).isNone := ⟨hin, by simp [alone], rfl⟩
  have z : ¬ (([] : List Reply).length = (alone R i).stop i ∧ (alone R i).keeps i) := fun e => by
    have a := stop_pos (alone R i) i; have b := e.1; rw [List.length_nil] at b; omega
  rw [Par.step, if_pos c, Par.emit]
  dsimp only
  rw [if_neg z, SR.alone_send]
  exact ⟨_, rfl, if_pos rfl, if_pos rfl, rfl⟩

variable {o : Ops} {U : Setup} {C : Crew}
/-- The keys after round 1, as the process forms them. -/
def newPk (o : Ops) (P : SP) (cts : Place → Bytes) (j : Place) : Bytes :=
  (((P.cts.map fun x => (x.1, pairKey o x.2.2 (bytesOf (K.dec P.dk (cts x.1))) P.i x.1
    (if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name)))
    (if P.i < x.1 then x.2.1 else cts x.1) (if P.i < x.1 then cts x.1 else x.2.1))).find? fun x => x.1 = j).map (·.2)).getD (P.pk j)
theorem first_gen (P : SP) (ns : Place → Y) (cts : Place → Bytes) (rc : List Y) (hin : P.i ∈ (U.par P.hd).places) (ht : P.t = .init)
    (h : rc.length = (U.par P.hd).places.length ∧ rc[(U.par P.hd).places.idxOf P.i]? =
      some (o.ro (.key [] (.rcpt (.cts (P.cts.map fun x => cts x.1)) []))).y ∧ ns P.i = P.nonce) :
    let R := U.par P.hd; let rid := pubH o (.rid P.hd P.name (R.places.map ns)); let th := pubH o (.first rid (R.places.map ns) rc)
    let rk := (partners R P.i).map fun j => (j, derive o (newPk o P cts j) (.run rid (lo P.i j) (hi P.i j)))
    let J : Join := ⟨fun _ => true, Spec.fetch o R P.i rid (newPk o P cts) rk, P.share⟩
    ∃ (hs : List Bytes) (t : RunSt), Spec.first o U P ns cts rc = (.msg (R.send (view (alone R P.i).C P.ω P.i J) P.share P.i []) [] hs,
      { P with pk := newPk o P cts, rk := rk, rid := some rid, rc := rc, th := th, round := 2, t := t
               seeds := (if P.hd.kind = .batch ∧ P.i ∈ R.D then List.range (nPairs R) else []).map fun c => derive o P.sv (.seed th P.i c) }, none) ∧
      t.join P.i = some J ∧ t.tr P.i = [] ∧ t.dead P.i = false := by
  intro R rid th rk J
  obtain ⟨t, st, t1⟩ := join_step R P.ω J hin
  rw [← ht] at st
  unfold Spec.first
  dsimp only
  rw [if_neg (not_not_intro h)]
  generalize hy : Par.step _ _ _ _ = y
  have e : y = _ := hy.symm.trans st
  subst e
  exact ⟨_, t, rfl, t1⟩

/-- The ciphertext and the secret of i for j. -/
def Crew.enc (o : Ops) (U : Setup) (C : Crew) (i j : Place) : Bytes × Bytes :=
  let x := encI (Kem.keyGen (C.kem j)).1 (coinsOf (o.ro (.key (C.start o U i).2.sv (.coins (C.hd, C.name) (C.start o U i).2.i j (Kem.keyGen (C.kem j)).1))))
  (x.1, bytesOf x.2)
theorem enc_len (i j : Place) : (C.enc o U i j).1.length = 1568 := (octs_ct _ _).1
theorem start_out (i : Place) : (C.start o U i).1 = .hello (C.start o U i).2.nonce ((C.start o U i).2.cts.map fun x => (x.1, x.2.1)) := rfl
theorem start_cts' (i : Place) : (C.start o U i).2.cts = (keyPlaces (U.par C.hd) (C.start o U i).2.i).map fun j => (j, C.enc o U i j) := rfl

variable (g : C.Good o U)
include g
theorem start_me {i : Place} (hi : i ∈ (U.par C.hd).places) : (C.start o U i).2.i = i := by
  have ok := g.sound.1.1
  show (if decide (C.hd.kind = .reshare ∧ (partyAt C.hd i).1 = C.hd.newDesc) then newId (partyAt C.hd i).2 else oldId (partyAt C.hd i).2) = i
  unfold partyAt
  by_cases h : i.val < 128
  · rw [dif_pos h, if_neg (by simpa using g.apart)]; rfl
  · have hN : i ∈ (U.par C.hd).N := (List.mem_append.1 hi).resolve_left fun s => h (ok.S_old i s)
    have hk : C.hd.kind = .reshare := Classical.byContradiction fun k => by
      by_cases p : (U.par C.hd).pk
      · exact h ((ok.P_ok p).2.2.2 i hN)
      · rw [ok.N_nil k p] at hN; cases hN
    rw [dif_neg h, if_pos (by simp [hk])]
    apply Fin.ext; show 128 + (i.val - 128) = i.val; omega
theorem start_cts {i : Place} (hi : i ∈ (U.par C.hd).places) :
    (C.start o U i).2.cts = (keyPlaces (U.par C.hd) i).map fun j => (j, C.enc o U i j) := by rw [start_cts', start_me g hi]
theorem look {i j : Place} (hi : i ∈ (U.par C.hd).places) (hj : j ∈ keyPlaces (U.par C.hd) i) :
    ((C.start o U i).2.cts.lookup j).getD ([], []) = C.enc o U i j := by rw [start_cts g hi, lookup_pair _ hj]; rfl
theorem pk_eq {i j : Place} (hi : i ∈ (U.par C.hd).places) (hj : j ∈ keyPlaces (U.par C.hd) i) : C.pk o U i j =
    pairKey o (C.enc o U i j).2 (C.enc o U j i).2 i j (if C.hd.kind = .keygen then .inl C.hd.desc else .inr (pubH o (.task C.hd C.name)))
      (C.enc o U (lo i j) (E2E.RO.hi i j)).1 (C.enc o U (E2E.RO.hi i j) (lo i j)).1 := by
  obtain ⟨a, -, b⟩ := kp_mem g.sound.1.1 hi hj
  unfold Crew.pk; simp only []; rw [if_pos hj]
  unfold lo E2E.RO.hi
  by_cases c : i < j <;> simp only [c, if_true, if_false, look g hi hj, look g a b]
/-- The pair keys agree at both ends; new ones have 64 bytes, and old ones stay. -/
theorem pk_symm {i j : Place} (hi : i ∈ (U.par C.hd).places) (hj : j ∈ (U.par C.hd).places) (ne : j ≠ i) : C.pk o U i j = C.pk o U j i := by
  by_cases k : j ∈ keyPlaces (U.par C.hd) i
  · obtain ⟨-, -, b⟩ := kp_mem g.sound.1.1 hi k
    have l : lo j i = lo i j ∧ E2E.RO.hi j i = E2E.RO.hi i j := by
      unfold lo E2E.RO.hi
      have : j.val ≠ i.val := fun e => ne (Fin.ext e)
      by_cases c : i < j
      · have : ¬ j < i := by rw [Fin.lt_def] at *; omega
        simp [c, this]
      · have : j < i := by rw [Fin.lt_def] at *; omega
        simp [c, this]
    rw [pk_eq g hi k, pk_eq g hj b, l.1, l.2]; unfold pairKey; exact xor_comm _ _
  · have k' : i ∉ keyPlaces (U.par C.hd) j := fun b => k (kp_mem g.sound.1.1 hj b).2.2
    unfold Crew.pk; simp only []; rw [if_neg k, if_neg k']; exact g.paired i hi j hj ne k
theorem pk_new {i j : Place} (hi : i ∈ (U.par C.hd).places) (hj : j ∈ keyPlaces (U.par C.hd) i) : Octs 64 (C.pk o U i j) := by
  rw [pk_eq g hi hj]; exact octs_xor (octs_take _ _) (octs_take _ _)
theorem pk_old {i j : Place} (hi : i ∈ (U.par C.hd).places) (hj : j ∉ keyPlaces (U.par C.hd) i) : C.pk o U i j = (C.start o U i).2.pk j := by
  have _ := g; have _ := hi
  unfold Crew.pk; simp only []; rw [if_neg hj]
theorem hello_bytes {i : Place} (hi : i ∈ (U.par C.hd).places) : outOf (C.start o U i).1 =
    bytesOf (C.start o U i).2.nonce ++ ((keyPlaces (U.par C.hd) i).map fun j => (C.enc o U i j).1).flatten ++ [] := by
  rw [start_out, start_cts g hi]; simp [outOf, List.flatMap_map, List.flatMap_def, Function.comp_def]
theorem nonces_eq : (U.par C.hd).places.map (fun i => yAt (outOf (C.start o U i).1) 0) = (U.par C.hd).places.map fun i => (C.start o U i).2.nonce :=
  List.map_congr_left fun i hi => by rw [hello_bytes g hi, List.append_assoc, yAt_bytes]
theorem cts_eq {j : Place} (hj : j ∈ (U.par C.hd).places) :
    (keyPlaces (U.par C.hd) j).map (fun i => cut (outOf (C.start o U i).1) (64 + 1568 * (keyPlaces (U.par C.hd) i).idxOf j) 1568) =
      (keyPlaces (U.par C.hd) j).map fun i => (C.enc o U i j).1 := List.map_congr_left fun i hi => by
  obtain ⟨a, -, b⟩ := kp_mem g.sound.1.1 hj hi
  have := cut_flatten (l := (keyPlaces (U.par C.hd) i).map fun j => (C.enc o U i j).1) (n := 1568)
    (fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact enc_len _ _) (bytesOf (C.start o U i).2.nonce) []
    (k := (keyPlaces (U.par C.hd) i).idxOf j) (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem b)
  rw [len_bytes, getD_idx _ b] at this
  rw [hello_bytes g a, this]
/-- The list of round 1. -/
def Crew.rc1 (o : Ops) (U : Setup) (C : Crew) : List Y := (U.par C.hd).places.map fun j =>
  (o.ro (.key [] (.rcpt (.cts ((keyPlaces (U.par C.hd) j).map fun i => (C.enc o U i j).1)) []))).y
theorem coordinator_one : let ns := (U.par C.hd).places.map fun i => (C.start o U i).2.nonce
    let x := coordinatorFirst o U C.hd C.name fun i => outOf (C.start o U i).1
    x.1 = { rid := C.rid o U, th := pubH o (.first (C.rid o U) ns (C.rc1 o U)), rc := C.rc1 o U } ∧ ∀ j ∈ (U.par C.hd).places,
      x.2 j = flatY ns ++ ((keyPlaces (U.par C.hd) j).map fun i => (C.enc o U i j).1).flatten ++ flatY (C.rc1 o U) := by
  have rc : (U.par C.hd).places.map (fun j => (o.ro (.key [] (.rcpt (.cts ((keyPlaces (U.par C.hd) j).map fun i =>
      cut (outOf (C.start o U i).1) (64 + 1568 * (keyPlaces (U.par C.hd) i).idxOf j) 1568)) []))).y) = C.rc1 o U :=
    List.map_congr_left fun j hj => by rw [cts_eq g hj]
  intro ns x
  refine ⟨?_, fun j hj => ?_⟩
  · simp only [x, coordinatorFirst, nonces_eq g, rc]; rfl
  · simp only [x, coordinatorFirst, nonces_eq g, rc, cts_eq g hj]; rfl
omit g in
theorem session_one : session o U C 1 = (let x := coordinatorFirst o U C.hd C.name fun i => outOf (C.start o U i).1
    let r := fun j => if j ∈ (U.par C.hd).places then call o U (C.start o U j).2 .first (x.2 j) [] else still (C.start o U j).2
    ⟨fun j => (r j).2.1, fun j => (r j).1, fun j => (r j).2.2.or none, x.1⟩) := by
  simp only [session, coordinator, if_true, Nat.zero_add]
theorem first_rs : (session o U C 1).rs =
    { rid := C.rid o U, th := pubH o (.first (C.rid o U) ((U.par C.hd).places.map fun i => (C.start o U i).2.nonce) (C.rc1 o U)), rc := C.rc1 o U } := by
  rw [session_one]; exact (coordinator_one g).1
theorem first_rid : (session o U C 1).rs.rid = C.rid o U := by rw [first_rs g]
theorem first_res {i : Place} (hi : i ∈ (U.par C.hd).places) : let R := U.par C.hd; let P := (C.start o U i).2; let s := session o U C 1
    ∃ (hs : List Bytes) (t : RunSt), s.out i = .msg (R.send (view (alone R i).C zeroOm i (C.join o U i)) (C.key o U i) i []) [] hs ∧
      s.P i = { P with pk := C.pk o U i, rk := C.rk o U i, rid := some (C.rid o U), rc := C.rc1 o U, th := s.rs.th, round := 2, t := t
                       seeds := (if C.hd.kind = .batch ∧ i ∈ R.D then List.range (nPairs R) else []).map fun c => derive o P.sv (.seed s.rs.th i c) } ∧
      t.join i = some (C.join o U i) ∧ t.tr i = [] ∧ t.dead i = false := by
  intro R P s
  have me : P.i = i := start_me g hi
  have hc : P.cts = (keyPlaces R i).map fun j => (j, C.enc o U i j) := start_cts g hi
  let ns := R.places.map fun i => (C.start o U i).2.nonce
  let cl := (keyPlaces R i).map fun j => (C.enc o U j i).1
  have cll : ∀ x ∈ cl, x.length = 1568 := fun x hx => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact enc_len _ _
  let inp := flatY ns ++ cl.flatten ++ flatY (C.rc1 o U)
  have l1 : (flatY ns).length = 64 * R.places.length := by rw [len_flatY, List.length_map]
  have l2 : cl.flatten.length = 1568 * (keyPlaces R i).length := by rw [len_flat cll, List.length_map]
  have l3 : (C.rc1 o U).length = R.places.length := List.length_map _
  have lc : P.cts.length = (keyPlaces R i).length := by rw [hc, List.length_map]
  have c1 : P.cts.map (·.1) = keyPlaces R i := by rw [hc, List.map_map]; exact List.map_id' _
  let ns' : Place → Y := fun j => yAt inp (64 * R.places.idxOf j)
  let cts' : Place → Bytes := fun j => cut inp (64 * R.places.length + 1568 * (P.cts.map (·.1)).idxOf j) 1568
  have n1 : ∀ j ∈ R.places, ns' j = (C.start o U j).2.nonce := fun j hj => by
    have := yAt_flat ns [] (cl.flatten ++ flatY (C.rc1 o U)) (k := R.places.idxOf j)
      (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem hj)
    rw [getD_idx _ hj] at this
    simpa [ns', inp, List.append_assoc] using this
  have n2 : R.places.map ns' = ns := List.map_congr_left n1
  have k1 : ∀ j ∈ keyPlaces R i, cts' j = (C.enc o U j i).1 := fun j hj => by
    have := cut_flatten cll (flatY ns) (flatY (C.rc1 o U)) (k := (keyPlaces R i).idxOf j)
      (by rw [List.length_map]; exact List.idxOf_lt_length_of_mem hj)
    rw [getD_idx _ hj, l1] at this
    simp only [cts', c1]; exact this
  have r1 : (tab R.places.length fun k => yAt inp (64 * R.places.length + 1568 * P.cts.length + 64 * k)) = C.rc1 o U := by
    rw [← tab_getD (C.rc1 o U) (fun _ => 0), l3]
    refine List.map_congr_left fun k hk => ?_
    have := yAt_flat (C.rc1 o U) (flatY ns ++ cl.flatten) [] (k := k) (by rw [l3]; exact List.mem_range.1 hk)
    rw [List.append_nil, List.length_append, l1, l2] at this
    rw [lc]; exact this
  have cl1 : call o U P .first inp [] = Spec.first o U P ns' cts' (C.rc1 o U) := by
    have ln : ¬ inp.length ≠ 128 * R.places.length + 1568 * P.cts.length := by
      simp only [inp, List.length_append, l1, l2, len_flatY, l3, lc]; omega
    rw [← r1]
    unfold call; simp only []
    rw [if_neg (show ¬ P.dead = true from Bool.false_ne_true), if_neg (show ¬ P.rid.isSome = true from Bool.false_ne_true)]
    exact if_neg ln
  have pk : newPk o P cts' = C.pk o U i := funext fun j => by
    unfold newPk
    rw [hc, List.map_map, me]
    have := find_pair (keyPlaces R i) (fun j => pairKey o (C.enc o U i j).2 (bytesOf (K.dec P.dk (cts' j))) i j
      (if P.hd.kind = .keygen then .inl P.hd.desc else .inr (pubH o (.task P.hd P.name)))
      (if i < j then (C.enc o U i j).1 else cts' j) (if i < j then cts' j else (C.enc o U i j).1)) j
    refine (congrArg (·.getD (P.pk j)) this).trans ?_
    by_cases k : j ∈ keyPlaces R i
    · obtain ⟨a, -, b⟩ := kp_mem g.sound.1.1 hi k
      have d : bytesOf (K.dec P.dk (C.enc o U j i).1) = (C.enc o U j i).2 := Classical.byContradiction fun e =>
        g.kem ⟨j, a, (i, C.enc o U j i), by rw [start_cts g a]; exact List.mem_map.2 ⟨i, b, rfl⟩, e⟩
      rw [if_pos k, pk_eq g hi k, k1 j k, d]
      unfold lo E2E.RO.hi
      by_cases c : i < j <;> simp only [c, if_true, if_false] <;> rfl
    · rw [if_neg k, pk_old g hi k]; rfl
  obtain ⟨hs, t, e, t1, t2, t3⟩ := first_gen (o := o) (U := U) P ns' cts' (C.rc1 o U) (by rw [me]; exact hi) rfl (by
    refine ⟨l3, ?_, by rw [me]; exact n1 i hi⟩
    have : P.cts.map (fun x => cts' x.1) = cl := by rw [hc, List.map_map]; exact List.map_congr_left k1
    have hl := List.idxOf_lt_length_of_mem hi
    rw [this, me]
    show (C.rc1 o U)[R.places.idxOf i]? = _
    unfold Crew.rc1
    rw [List.getElem?_map, List.getElem?_eq_getElem hl, List.getElem_idxOf hl]; rfl)
  have n3 : (U.par P.hd).places.map ns' = ns := n2
  rw [n3, pk, me] at e t1
  rw [me] at t2 t3
  have so : s.out i = (call o U P .first inp []).1 ∧ s.P i = (call o U P .first inp []).2.1 := by
    simp only [s, session_one, if_pos hi, (coordinator_one g).2 i hi]; exact ⟨rfl, rfl⟩
  have th : s.rs.th = pubH o (.first (C.rid o U) ns (C.rc1 o U)) := by rw [first_rs g]
  refine ⟨hs, t, ?_, ?_, t1, t2, t3⟩
  · rw [so.1, cl1, e]; rfl
  · rw [so.2, cl1, e, th, ← me]; rfl
theorem seeds_ok {i : Place} (hi : i ∈ (U.par C.hd).places) : (∀ x ∈ C.seeds o U i, Octs 64 x) ∧
    (C.seeds o U i).length = if C.hd.kind = .batch ∧ i ∈ (U.par C.hd).D then nPairs (U.par C.hd) else 0 := by
  obtain ⟨_, t, -, e, -⟩ := first_res g hi
  unfold Crew.seeds; rw [e]
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; exact octs_take _ _
  · simp only [List.length_map]; split <;> simp
/-- The state after round 1. The message is formed on the view of the process itself. -/
theorem first_state {i : Place} (hi : i ∈ (U.par C.hd).places) : let s := session o U C 1; let P := s.P i; let R := U.par C.hd
    PartySlot o U C 2 s.rs.th i P ∧ (∃ hs, s.out i = .msg (R.send (view (alone R i).C zeroOm i (C.join o U i)) (C.key o U i) i []) [] hs) ∧
    P.cs = none ∧ P.t.join i = some (C.join o U i) ∧ P.t.tr i = [] ∧ P.t.dead i = false ∧ P.rc = s.rs.rc ∧ P.ω = zeroOm := by
  obtain ⟨hs, t, a, e, t1, t2, t3⟩ := first_res g hi
  have rc : (session o U C 1).rs.rc = C.rc1 o U := by rw [first_rs g]
  intro s P R
  have e' : P = _ := e
  refine ⟨?_, ⟨hs, a⟩, ?_⟩
  · rw [e']; exact ⟨rfl, rfl, start_me g hi, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [e']; exact ⟨rfl, t1, t2, t3, rc.symm, rfl⟩
omit g in
theorem first_file (P : SP) (inp : Bytes) : (call o U P .first inp []).2.2 = none := by
  unfold call Spec.first; simp only []
  repeat' split
  all_goals rfl
omit g in
theorem first_coordinator : (session o U C 1).rs.cs = [] ∧ (session o U C 1).rs.h = [] ∧ ∀ i, (session o U C 1).file i = none := by
  rw [session_one]
  refine ⟨rfl, rfl, fun i => ?_⟩
  simp only []
  split
  · rw [first_file]; rfl
  · rfl
end
end Threshold.Moulin.Hon
