import Honest.SFirst
/-! The sealed layer of one round. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew} {m : Nat} {T : Place → Text}
theorem kind_kg {R : Par} (ok : R.Ok) (h : R.kind = .keygen) : ¬ R.pk ∧ R.k = 15 ∧ R.N = [] := by
  have n : ¬ R.pk := fun p => by have := p.1; rw [h] at this; cases this
  refine ⟨n, ?_, ok.N_nil (by rw [h]; decide) n⟩
  unfold Par.k Par.lens; rw [if_neg n, if_neg (by rw [h]; decide)]; simp only [List.length_map, Pg.keygenShape, List.length_cons, List.length_nil]
theorem kind_bt {R : Par} (ok : R.Ok) (h : R.kind = .batch) : R.pk ∧ R.k = 10 ∧ R.K = 32 := by
  have p : R.pk := ⟨h, (ok.K_ok h).2⟩
  exact ⟨p, by unfold Par.k; rw [if_pos p], (ok.K_ok h).1⟩
/-- The speakers of round n. -/
theorem speaks_iff {R : Par} (ok : R.Ok) {n : Nat} (h2 : 2 ≤ n) (hn : n ≤ rounds R) (j : Place) : Speaks R n j ↔
    j ∈ (if R.kind = .reshare ∧ n = 7 then R.N else if R.kind = .batch ∧ R.k + 8 < n then R.S else R.places) := by
  unfold Speaks Sends inner grp Par.stop Par.keeps
  unfold rounds at hn
  cases h : R.kind
  · obtain ⟨a, b, c⟩ := kind_kg ok h
    rw [h] at hn; simp only at hn
    simp only [a, b, Par.places, c, List.append_nil, reduceCtorEq, false_and, if_false]
    split
    · exact ⟨fun x => x.1, fun x => ⟨x, .inl (by omega)⟩⟩
    · rfl
  · obtain ⟨a, b, -⟩ := kind_bt ok h
    rw [h] at hn; simp only at hn
    simp only [a, b, reduceCtorEq, false_and, if_false, true_and]
    by_cases c : n < 10 + 7 + 2
    · rw [if_pos c, if_neg (show ¬ 10 + 8 < n by omega)]
      refine ⟨fun x => x.1, fun x => ⟨x, ?_⟩⟩
      by_cases s : j ∈ R.S
      · rw [if_neg (fun z => z s)]; exact .inl (by omega)
      · rw [if_pos s]
        by_cases e : n - 2 < 10 + 6
        · exact .inl e
        · exact .inr ⟨by omega, fun z => z.2 s⟩
    · rw [if_neg c, if_pos (show 10 + 8 < n by omega)]
  · rw [h] at hn; simp only at hn
    simp only [reduceCtorEq, false_and, if_false, true_and, if_true]
    by_cases c : n < 5 + 2
    · rw [if_pos c, if_neg (show ¬ n = 7 by omega)]
      refine ⟨fun x => x.1, fun x => ⟨x, ?_⟩⟩
      by_cases s : j ∈ R.S
      · rw [if_pos s]
        by_cases e : n - 2 < 4
        · exact .inl e
        · exact .inr ⟨by omega, fun z => z.1.elim (fun z => z rfl) fun z => z s⟩
      · rw [if_neg s]; exact .inl (by omega)
    · rw [if_neg c, if_pos (show n = 7 by omega)]
theorem speaks_place {R : Par} {n : Nat} {j : Place} (h : Speaks R n j) : j ∈ R.places := by
  unfold Speaks grp at h
  split at h
  · exact h.1
  · split at h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
theorem speaks_listed (g : C.Good o U) {n : Nat} (h2 : 2 ≤ n) (hn : n ≤ rounds (U.par C.hd)) {j : Place} (h : Speaks (U.par C.hd) n j) :
    j ∈ listed U C.hd n := by
  have e := (speaks_iff g.sound.1.1 h2 hn j).1 h
  unfold listed
  by_cases c : C.hd.kind = .batch ∧ (U.par C.hd).k + 8 < n
  · rw [if_pos c]
    rw [if_neg (fun z => by have := z.1; rw [show (U.par C.hd).kind = C.hd.kind from rfl, c.1] at this; cases this),
      if_pos (show (U.par C.hd).kind = .batch ∧ (U.par C.hd).k + 8 < n from c)] at e
    exact e
  · rw [if_neg c]; exact speaks_place h
/-- Who speaks in a round of the session: the peers of a speaker are the other speakers. -/
theorem peers_iff (g : C.Good o U) {n : Nat} (h2 : 3 ≤ n) (hn : n ≤ rounds (U.par C.hd)) {i j : Place} (hi : Speaks (U.par C.hd) n i) :
    j ∈ peers U C.hd i n ↔ Speaks (U.par C.hd) n j ∧ j ≠ i := by
  rw [speaks_iff g.sound.1.1 (by omega) hn]
  unfold peers listed
  rw [List.mem_filter, decide_eq_true_iff]
  exact Iff.rfl
theorem derive_vtag (k : Bytes) (a b : Place) (y : Y) (w : Wt) : Octs 48 (derive o k (.vtag a b y w)) := octs_take _ 48
/-- The bytes of a sealed message of a speaker. -/
theorem out_sealed (h : Step o U C m T) (h1 : m ≠ 1) {i : Place} (hi : Speaks (U.par C.hd) (m + 1) i) :
    let s := session o U C m; let G := peers U C.hd i (m + 1)
    (s.P i).sk = sumOf (G.map fun j => derive o (C.pk o U i j) (.vtag j i s.rs.th false)) ∧ ∃ hh : List Bytes, (∀ x ∈ hh, x.length = 64) ∧
      64 * hh.length = (if Goes (U.par C.hd) (m + 1) i then 64 * G.length else 0) ∧
      outOf (s.out i) = (G.map fun j => (j, derive o (C.pk o U i j) (.vtag i j s.rs.th false))).flatMap (·.2) ++ hh.flatten ++
        xorB (plain ((T i).m, (T i).tags) (T i).keys)
          ((o.ro (.key (s.P i).sk (.stream s.rs.th i false))).take (plain ((T i).m, (T i).tags) (T i).keys).length) := by
  obtain ⟨st, se, -⟩ := h.partySlot i hi
  unfold Sent at se
  rw [if_neg (by omega)] at se
  obtain ⟨ea, ek⟩ := se
  intro s G
  rw [st.hd, st.me, st.th] at ea ek
  refine ⟨?_, tagHashes o (s.P i) s.rs.th false (if Goes (U.par C.hd) (m + 1) i then G else []), fun x hx => ?_, ?_, ?_⟩
  · rw [ek]; unfold sumKey; rw [st.pk, st.me]
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    exact length_take _ _
  · unfold Spec.tagHashes; rw [List.length_map]; split <;> simp
  · rw [ea, ek]; unfold sealed; rw [st.pk, st.me]; rfl
theorem sumFor_eq (g : C.Good o U) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) (h1 : m ≠ 1) {j : Place}
    (hj : Speaks (U.par C.hd) (m + 1) j) :
    sumFor (fun i => peers U C.hd i (m + 1)) (fun i => outOf ((session o U C m).out i)) j = ((session o U C m).P j).sk := by
  have p := h.pos
  rw [(out_sealed h h1 hj).1]
  unfold sumFor
  congr 1
  refine List.map_congr_left fun i hi => ?_
  obtain ⟨si, ne⟩ := (peers_iff g (by omega) (by omega) hj).1 hi
  obtain ⟨-, hh, -, -, e⟩ := out_sealed h h1 si
  have mj : j ∈ peers U C.hd i (m + 1) := (peers_iff g (by omega) (by omega) si).2 ⟨hj, ne.symm⟩
  show cut (outOf ((session o U C m).out i)) _ 48 = _
  rw [e, List.append_assoc, cut_tag (fun a _ => (derive_vtag _ _ _ _ _).1) _ mj, pk_symm g (speaks_place hj) (speaks_place si) ne]
/-- The coordinator reads the texts and the sums. -/
theorem heard (g : C.Good o U) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) : let s := session o U C m
    textsOf o U C.hd (m + 1) s.rs (fun i => outOf (s.out i)) = T ∧ sumsOf U C.hd (m + 1) (fun i => outOf (s.out i)) = C.sums o U m := by
  intro s
  constructor
  · funext i
    unfold textsOf
    by_cases hi : Speaks (U.par C.hd) (m + 1) i
    · rw [if_neg (fun z => z hi)]
      obtain ⟨-, se, ft⟩ := h.partySlot i hi
      by_cases h1 : m = 1
      · unfold Sent at se
        rw [if_pos (show m + 1 = 2 by omega)] at se ⊢
        obtain ⟨rest, e⟩ := se
        show Form.read _ (outOf (s.out i)) = _
        rw [e, Form.read_enc ft]
      · rw [if_neg (by omega)]
        obtain ⟨-, hh, l64, hl, e⟩ := out_sealed h h1 hi
        unfold inside
        simp only []
        rw [sumFor_eq g hm h h1 hi, ← hl, e, drop_tags (fun a _ => (derive_vtag _ _ _ _ _).1) l64]
        have x := xor_cancel (a := plain ((T i).m, (T i).tags) (T i).keys)
          (s := (o.ro (.key (s.P i).sk (.stream s.rs.th i false))).take (plain ((T i).m, (T i).tags) (T i).keys).length)
          (Nat.le_of_eq (length_take _ _).symm)
        rw [x.2, x.1]
        have d : (plain ((T i).m, (T i).tags) (T i).keys).drop 48 = (T i).enc := by
          unfold plain Text.enc; rw [List.append_assoc, List.drop_left' (by simp)]
        rw [d, Form.read_enc' ft]
    · rw [if_pos hi, h.mute i hi]
  · funext j
    unfold sumsOf Crew.sums
    by_cases h1 : m = 1
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1]
      split
      · next hj => exact sumFor_eq g hm h h1 hj
      · rfl
theorem session_succ (hm : 1 ≤ m) : session o U C (m + 1) =
    let s := session o U C m; let x := coordinatorLater o U C.hd C.salt (m + 1) s.rs fun i => outOf (s.out i)
    let r := fun j => if Hears (U.par C.hd) (m + 1) j then call o U (s.P j) .step (x.2 j) [] else still (s.P j)
    ⟨fun j => (r j).2.1, fun j => (r j).1, fun j => (r j).2.2.or (s.file j), x.1⟩ := by
  rw [session]
  simp only [coordinator, if_neg (show ¬ m = 0 by omega), if_neg (show ¬ m + 1 = 1 by omega)]
/-- The record of the coordinator after the round. -/
theorem next_rs (g : C.Good o U) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) : (session o U C (m + 1)).rs = C.next o U m T := by
  obtain ⟨a, b⟩ := heard g hm h
  rw [session_succ h.pos]
  simp only [coordinatorLater_eq]
  rw [a, b]; rfl
/-- The call at a place that hears, if the reply has the awaited form. -/
theorem next_at (g : C.Good o U) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) {j : Place} (hj : Hears (U.par C.hd) (m + 1) j) {pl : Plan}
    (hp : stepPlan U ((session o U C m).P j) = some pl) (hr : pl.roots = decide (m - 1 = 1 ∧ (U.par C.hd).kind = .keygen))
    (hs : Small pl) (hf : pl.Fits (C.got o U m T j)) : let s := session o U C m; let s' := session o U C (m + 1); let y := C.got o U m T j
    let r := reply o U (s.P j) y.1 y.2.1 y.2.2
    s'.out j = r.1 ∧ s'.P j = r.2.1 ∧ s'.file j = r.2.2.or (s.file j) := by
  obtain ⟨a, b⟩ := heard g hm h
  have al := (h.partySlot j hj.1).1.alive
  have e : call o U ((session o U C m).P j) .step (({ roots := decide (m + 1 - 2 = 1 ∧ (U.par C.hd).kind = .keygen), rc := 0 } : Plan).wire
      (C.got o U m T j)) [] = reply o U ((session o U C m).P j) (C.got o U m T j).1 (C.got o U m T j).2.1 (C.got o U m T j).2.2 := by
    rw [← wire_roots (pl := pl) (by rw [hr, show m + 1 - 2 = m - 1 by omega])]
    unfold call
    simp only [al, Bool.false_eq_true, if_false, hp, Option.bind_some, read_wire hs hf]
  intro s s' y r
  have z : s' = _ := session_succ (o := o) (U := U) (C := C) h.pos
  simp only [coordinatorLater_eq] at z
  rw [a, b] at z
  rw [z]
  simp only [if_pos hj]
  refine ⟨congrArg (·.1) e, congrArg (·.2.1) e, congrArg (fun x => x.2.2.or (s.file j)) e⟩
theorem next_off (hm : 1 ≤ m) {j : Place} (hj : ¬ Hears (U.par C.hd) (m + 1) j) :
    (session o U C (m + 1)).P j = (session o U C m).P j ∧ (session o U C (m + 1)).file j = (session o U C m).file j := by
  rw [session_succ hm]
  simp only [if_neg hj, Spec.still, Option.none_or, and_self]
/-- The sum is a string of bytes of the awaited length. -/
theorem sum_octs (g : C.Good o U) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) (j : Place) : Octs (if m = 1 then 0 else 48) (C.sums o U m j) := by
  have _ := g; have _ := hm
  unfold Crew.sums
  by_cases h1 : m = 1
  · rw [if_pos h1, if_pos h1]; exact ⟨rfl, fun _ hx => nomatch hx⟩
  · rw [if_neg h1, if_neg h1]
    split
    · next hj =>
      rw [(out_sealed h h1 hj).1]
      refine octs_sumOf fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact derive_vtag ..
    · exact ⟨List.length_replicate, fun x hx => by rw [List.eq_of_mem_replicate hx]; decide⟩
theorem map_idxOf {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) {l : List α} {a : α} (h : a ∈ l) : (l.map f)[l.idxOf a]? = some (f a) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]; rfl
theorem prv_ok (n : Nat) (s : RS) (j : Place) : { prvOf o U C.hd C.salt n s T j with ok := fun _ => false } = prvOf o U C.hd C.salt n s T j := by
  unfold prvOf
  simp only []
  split
  · rfl
  · split <;> rfl
/-- List and sum pass at a place that hears. -/
theorem receive_ok (g : C.Good o U) (hm : m < rounds (U.par C.hd)) (h : Step o U C m T) {j : Place} (hj : Hears (U.par C.hd) (m + 1) j)
    (k : Common → Y → Res) : let y := C.got o U m T j
    receive o U ((session o U C m).P j) y.1 y.2.1 y.2.2 k = k { y.1.x.com with aux := [y.2.2] } (C.next o U m T).th := by
  intro y
  obtain ⟨st, -, -⟩ := h.partySlot j hj.1
  have p := h.pos
  have mj := speaks_listed g (by omega) (by omega) hj.1
  unfold Spec.receive
  simp only [st.hd, st.round, st.me, st.th]
  rw [if_neg]
  · rfl
  · refine fun z => z ⟨List.length_map _, ?_, ?_⟩
    · show (listOf ..)[_]? = _
      unfold listOf
      rw [map_idxOf _ mj]
      show _ = some (o.ro (.key [] (.rcpt (.later { prvOf o U C.hd C.salt (m + 1) _ T j with ok := fun _ => false } _) _))).y
      rw [prv_ok]; rfl
    · show C.sums o U m j = _
      unfold Crew.sums
      by_cases h1 : m = 1
      · rw [if_pos h1, if_pos (show m + 1 = 2 by omega)]
      · rw [if_neg h1, if_pos hj.1, if_neg (show ¬ m + 1 = 2 by omega)]
/-- A message that leaves by emit. -/
theorem emit_partySlot {n : Nat} {th : Y} {i : Place} {P : SP} (hn : 2 ≤ n) (hk : (U.par C.hd).kind = .batch → (U.par C.hd).k = 10) (h : PartySlot o U C n th i P)
    (t : Text) (file : Option File) : let r := emit o U P (t.m, t.tags) t.keys file
    PartySlot o U C (n + 1) th i r.2.1 ∧ Sent o U (n + 1) r.1 r.2.1 t ∧ r.2.2 = file ∧
      r.2.1 = { P with sk := r.2.1.sk, round := n + 1 } := by
  have lv : Leaves U P ↔ Goes (U.par P.hd) (n + 1) P.i := by
    unfold Spec.Leaves Goes
    rw [h.round, h.hd]
    refine or_congr (and_congr Iff.rfl (and_congr (by omega) Iff.rfl)) (and_congr_right fun b => and_congr ?_ Iff.rfl)
    rw [hk b]; omega
  intro r
  refine ⟨⟨h.hd, h.name, h.me, h.party, h.rid, h.pk, h.sv, h.share, h.alive, congrArg (· + 1) h.round, h.th, h.phases⟩, ?_, rfl, ?_⟩
  · unfold Sent
    rw [if_neg (by omega)]
    show _ = sealed o P P.th false (peers U P.hd P.i (n + 1)) (if Goes (U.par P.hd) (n + 1) P.i then _ else []) _ _ ∧
      _ = sumKey o P P.th false (peers U P.hd P.i (n + 1))
    simp only [r, Spec.emit, h.round, lv, and_self]
  · simp only [r, Spec.emit, h.round]
/-- A tag that i forms for j passes the test of j. -/
theorem tag_symm (g : C.Good o U) {n : Nat} {th : Y} {i j : Place} {P Q : SP} (hi : i ∈ (U.par C.hd).places) (hj : j ∈ (U.par C.hd).places) (ne : j ≠ i)
    (a : PartySlot o U C n th i P) (b : PartySlot o U C n th j Q) (y : Y) (nm : Tn) (x : Vec) : tag o P y nm i j j x = tag o Q y nm i j i x := by
  unfold tag; rw [a.pk, b.pk, pk_symm g hi hj ne]
end
end Threshold.Moulin.Hon
