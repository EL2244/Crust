import Coordinator.JLaid
import Honest.BAsm
import Honest.BRead
import Moulin.JStepF
import MoulinProg.OOpen
import Model.PH.FitA
/-! The sheet in the bytes of a docket. -/
namespace Threshold.Moulin.Out
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit}
  {o : Ops} {c : Docket} {w : World Store} {G : Nat → Option SP} {s : Sheet} {k : Key}

theorem drop_flat {α : Type} {m : Nat} {f : α → Bytes} (hf : ∀ t, (f t).length = m) (r : Bytes) {x : α} :
    ∀ (l : List α) (t : Nat), l[t]? = some x → ∃ r', (l.flatMap f ++ r).drop (m * t) = f x ++ r'
  | a :: l, 0, h => by cases h; exact ⟨_, by rw [List.flatMap_cons, List.append_assoc]; rfl⟩
  | a :: l, t + 1, h => by
    rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (hf a)]
    exact drop_flat hf r l t h
theorem range_getD (l : List Nat) : (List.range l.length).map (l.getD · 0) = l :=
  List.ext_getElem (by simp) fun i h1 h2 => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
/-- The commitments as bytes. -/
def wRow (v : Nat → Fq) : Bytes := (tab 2048 fun m => le 4 (v m).val).flatten
theorem wRow_eq (v : Nat → Fq) : wRow v = (List.range 2048).flatMap fun m => le 4 (v m).val := by rw [List.flatMap_def]; rfl
theorem wRow_len (v : Nat → Fq) : (wRow v).length = 8192 := by
  rw [wRow_eq, length_flat (n := 4) fun _ _ => length_le .., List.length_range]
theorem parts {b pk hd rt S : Bytes} {n : Nat} {v : Nat → Nat → Fq} (e : b = pk ++ hd ++ rt ++ (List.range n).flatMap (fun j => wRow (v j)) ++ S)
    (l1 : pk.length = 2592) (l2 : hd.length = 12) (l3 : rt.length = 128) :
    b.take 2592 = pk ∧ cut b 2592 12 = hd ∧ (∃ r, b.drop 2604 = rt ++ r) ∧ b.drop (2732 + 8192 * n) = S ∧
    ∀ j, j < n → ∀ m, m < 2048 → (nat (num (cut b (2732 + 8192 * j + 4 * m) 4)) : Fq) = v j m := by
  have l4 : ((List.range n).flatMap fun j => wRow (v j)).length = 8192 * n := by
    rw [length_flat (n := 8192) fun _ _ => wRow_len _, List.length_range]
  have d : b.drop 2732 = (List.range n).flatMap (fun j => wRow (v j)) ++ S := by
    rw [e, List.append_assoc, List.drop_left' (by simp only [List.length_append]; omega)]
  refine ⟨?_, ?_, ?_, ?_, fun j hj m hm => ?_⟩
  · rw [e, List.append_assoc, List.append_assoc, List.append_assoc, List.take_left' l1]
  · rw [cut, e, List.append_assoc, List.append_assoc, List.append_assoc, List.drop_left' l1, List.take_left' l2]
  · exact ⟨_, by rw [e, List.append_assoc, List.append_assoc, List.drop_left' (by simp only [List.length_append]; omega)]⟩
  · rw [← List.drop_drop, d, List.drop_left' l4]
  · obtain ⟨r, a⟩ := drop_flat (fun j => wRow_len (v j)) S _ j (List.getElem?_range hj)
    obtain ⟨r', a'⟩ := drop_flat (f := fun m => le 4 (v j m).val) (fun _ => length_le ..) r _ m (List.getElem?_range hm)
    have q := valQ_lt (v j m)
    rw [cut, ← List.drop_drop, ← List.drop_drop, d, a, wRow_eq, a', List.take_left' (length_le ..), num_le, Nat.mod_eq_of_lt (by omega)]
    exact Sig.ZP.ofNat_val _
theorem two_y {b r : Bytes} {y z : Y} (h : b.drop 2604 = bytesOf y ++ bytesOf z ++ r) : yAt b 2604 = y ∧ yAt b 2668 = z := by
  refine ⟨by rw [Hon.yAt_drop, h, List.append_assoc, Hon.yAt_bytes], ?_⟩
  rw [Hon.yAt_drop, show 2668 = 2604 + 64 from rfl, ← List.drop_drop, h, List.append_assoc, List.drop_left' (length_bytesOf y), Hon.yAt_bytes]
theorem cut_getD {b x : Bytes} {y n i : Nat} (h : cut b y n = x) (hi : i < n) : b.getD (y + i) 0 = x.getD i 0 := by
  rw [← h, cut, Orc.getD_take _ hi, Orc.getD_drop]
theorem shape_small {I : List Nat} (h : Shape I) : (∀ u ∈ I, u < 2 ^ 16) ∧ 1024 + phNo I ∈ I ∧ 1 ≤ (nonces I).length ∧ (nonces I).length ≤ 3 := by
  obtain ⟨-, a, b, d, e, g, -⟩ := id h
  have ne : I ≠ [] := fun z => by rw [z] at a; cases a
  refine ⟨fun u hu => ?_, PB.Tr.last_mem h, ?_⟩
  · rw [← List.dropLast_concat_getLast ne] at hu
    rcases List.mem_append.1 hu with m | m
    · have := g u m; omega
    · have z : I.getLastD 0 = u := by rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne, List.mem_singleton.1 m]; rfl
      unfold phNo at e; omega
  · rw [nonces, List.length_map, List.length_dropLast]; omega
theorem map_back (l : List Place) : (l.map (·.val)).map (Fin.ofNat 256) = l := by
  rw [List.map_map]
  exact (List.map_congr_left fun i _ => Fin.ext (Nat.mod_eq_of_lt i.isLt)).trans (List.map_id _)
/-- The fields of a sheet, read from the bytes. -/
theorem has_eq (h : c.Has s) : c.I = s.I ∧ c.req.nat.take 32 = s.ms ∧ c.S = s.S.map (·.val) ∧ c.seen.nat.take 2592 = s.k.pk ∧
    yAt c.seen.nat 2604 = s.rid ∧ yAt c.seen.nat 2668 = s.th ∧ (∀ j, j < s.n → ∀ m, m < 2048 → (sheetOf c k).w j m = s.w j m) ∧
    ∃ a N b, a.length = 8 ∧ cut c.seen.nat 2592 12 = a ++ [s.T, 192 + s.f, N, b] ∧ (∀ i ∈ s.S, i.val < N) ∧
      s.need = max (max s.T (2 * s.f + 1)) ((s.S.length + b + 1) / 2) := by
  obtain ⟨⟨r1, r2, r3, -⟩, ⟨a, N, b, p1, -, -, -, -, p6, p7, p8⟩, -⟩ := h
  have eI : c.I = s.I := by rw [Docket.I, r2, List.drop_left' r1, codesOf_is, (Hon.codesOf_enc (shape_small r3).1).1]
  obtain ⟨q1, q2, ⟨r, q3⟩, q4, q5⟩ := parts p8 (Orc.pk_facts _).1 (by simp [p1]) (by simp [length_bytesOf])
  exact ⟨eI, by rw [r2, List.take_left' r1], by rw [Docket.S, eI]; exact q4, q1, (two_y q3).1, (two_y q3).2, q5, a, N, b, p1, q2, p6, p7⟩
theorem yp_eq (y : Nat → Fq) : encQ (tab 5376 y) = encQ (tab 5376 fun m => y (1792 * (m / 1792) + m % 1792)) := by
  simp only [Nat.div_add_mod]
theorem head_bytes {b a : Bytes} {x y z u : Nat} (l : a.length = 8) (h : cut b 2592 12 = a ++ [x, y, z, u]) :
    b.getD 2600 0 = x ∧ b.getD 2601 0 = y ∧ b.getD 2602 0 = z ∧ b.getD 2603 0 = u :=
  ⟨(cut_getD h (i := 8) (by omega)).trans (l ▸ Orc.getD_append_right a _ 0), (cut_getD h (i := 9) (by omega)).trans (Hon.asm_right a _ (i := 1) l),
    (cut_getD h (i := 10) (by omega)).trans (Hon.asm_right a _ (i := 2) l), (cut_getD h (i := 11) (by omega)).trans (Hon.asm_right a _ (i := 3) l)⟩

theorem has_sheet (h : c.Has s) (e : k.pk = s.k.pk) : c.Has (sheetOf c k) := by
  obtain ⟨e1, e2, e3, -, e5, e6, e7, -⟩ := has_eq (k := k) h
  obtain ⟨⟨r1, r2, r3, r4, -, r6⟩, ⟨a, N, b, p1, p2, p3, p4, p5, p6, p7, p8⟩, -⟩ := h
  obtain ⟨f1, f2, -, f4⟩ := head_bytes p1 (parts p8 (Orc.pk_facts _).1 (by simp [p1]) (by simp [length_bytesOf])).2.1
  have g : sheetOf c k = ⟨k, s.T, s.f, s.need, s.S, s.rid, s.th, s.ms, s.I, c.M.nat, (sheetOf c k).w, (sheetOf c k).yp⟩ := by
    rw [p7, ← e1, ← e2, ← e5, ← e6]
    unfold sheetOf
    simp only [f1, f2, f4, e3, map_back, List.length_map, Nat.add_sub_cancel_left]
  rw [g]
  refine ⟨⟨r1, r2, r3, r4, rfl, r6⟩, ⟨a, N, b, p1, p2, p3, p4, p5, p6, p7, p8.trans ?_⟩, yp_eq _⟩
  rw [← e]
  refine congrArg (fun z => _ ++ z ++ _) (Sig.Encode.flatMap_congr' fun j hj => congrArg List.flatten (List.map_congr_left fun m hm => ?_))
  rw [← e7 j (List.mem_range.1 hj) m (List.mem_range.1 hm)]
theorem has_facts (h : c.Has (sheetOf c k)) : let s := sheetOf c k
    c.S = s.S.map (·.val) ∧ s.S.length ≤ 128 ∧ s.S.Nodup ∧ (∀ i ∈ s.S, i.val < 128) ∧ c.seen.nat.take 2592 = k.pk ∧ 1 ≤ s.n ∧ s.n ≤ 3 ∧
    (∀ n, n < s.S.length → (c.who n).2 = (s.at n).val ∧ s.at n ∈ s.S ∧ s.S.idxOf (s.at n) = n) ∧
    (∀ n, s.S.length ≤ n → s.at n ∉ s.S ∧ (c.who n).2 = 128) ∧ (∀ i ∈ s.S, s.S.idxOf i < s.S.length ∧ s.at (s.S.idxOf i) = i) ∧
    ∀ i : Place, i.val ∈ asked c.req.nat ↔ i ∈ inMask s.ms 16 := by
  obtain ⟨-, e2, e3, e4, -⟩ := has_eq (k := k) h
  obtain ⟨⟨-, -, r3, -⟩, ⟨a, N, b, -, -, -, p4, p5, p6, -⟩, -⟩ := h
  have ek : (sheetOf c k).k = k := rfl
  rw [ek] at e4
  generalize sheetOf c k = s at *
  intro _
  have nd : s.S.Nodup := p5.imp fun x => Fin.ne_of_lt x
  have lt : ∀ i ∈ s.S, i.val < 128 := fun i hi => Nat.lt_of_lt_of_le (p6 i hi) p4
  have nv : (s.S.map (·.val)).Nodup := List.Pairwise.map _ (fun _ _ x e => x (Fin.ext e)) nd
  have len := nv.length_le_of_subset (l₂ := List.range 128) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (lt i hi)
  rw [List.length_map, List.length_range] at len
  have at1 : ∀ n (hn : n < s.S.length), s.at n = s.S[n] := fun n hn => by
    rw [Sheet.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]; rfl
  have ix : ∀ n, n < s.S.length → s.S.idxOf (s.at n) = n := fun n hn => by rw [at1 n hn]; exact nd.idxOf_getElem n hn
  refine ⟨e3, len, nd, lt, e4, (shape_small r3).2.2.1, (shape_small r3).2.2.2, fun n hn => ⟨?_, at1 n hn ▸ List.getElem_mem hn, ix n hn⟩,
    fun n hn => ⟨fun m => ?_, ?_⟩, fun i hi => ?_, fun i => ?_⟩
  · rw [Docket.who, e3, at1 n hn, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hn]; rfl
  · have := lt _ m
    rw [Sheet.at, List.getD_eq_getElem?_getD, List.getElem?_eq_none hn] at this
    exact absurd this (by decide)
  · rw [Docket.who, e3, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_map]; exact hn)]; rfl
  · have l := List.idxOf_lt_length_of_mem hi
    exact ⟨l, by rw [at1 _ l, List.getElem_idxOf]⟩
  · rw [← asked_take, e2]
    refine ⟨fun m => ?_, mem_asked⟩
    have m := List.mem_filter.1 m
    exact List.mem_filter.2 ⟨List.mem_finRange i, decide_eq_true ⟨List.mem_range.1 m.1, m.2⟩⟩
/-- With the head of the committee, the thresholds are those of the game. -/
theorem has_head (hW : ∀ d, (W d).Fit) (h : c.Has (sheetOf c k)) (e : cut c.seen.nat 2592 12 = head W c.d) : let s := sheetOf c k
    s.T = (W c.d).T ∧ s.f = (W c.d).f ∧ s.need = max (W c.d).least ((s.S.length + (W c.d).b + 1) / 2) ∧
    (s.S.filter (¬ c.hon W ·)).length ≤ s.f := by
  obtain ⟨-, -, -, -, -, -, -, a, N, b, l, p, lt, nd⟩ := has_eq (k := k) h
  have nup := (has_facts h).2.2.1
  generalize sheetOf c k = s at *
  intro _
  obtain ⟨f1, f2, f3, f4⟩ := head_bytes l p
  obtain ⟨g1, g2, g3, g4⟩ := head_bytes (by simp) e
  have ef : s.f = (W c.d).f := by omega
  refine ⟨f1.symm.trans g1, ef, by rw [nd, Com.least, ← f1, ← f4, g1, g4, ef], ?_⟩
  have nv : ((s.S.filter (¬ c.hon W ·)).map (·.val)).Nodup := List.Pairwise.map _ (fun _ _ x e => x (Fin.ext e)) (nup.filter _)
  have len := nv.length_le_of_subset (l₂ := (W c.d).bad) fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hi := List.mem_filter.1 hi
    have := lt i hi.1
    exact Classical.byContradiction fun z => of_decide_eq_true hi.2 ⟨by show i.val < (W c.d).N; omega, z⟩
  rw [List.length_map] at len
  exact Nat.le_trans len (ef ▸ (hW c.d).2.2.2.2.1)
theorem agreed_eq (ag : c.Agreed W w) {n : Nat} {z : Store} (e : c.partySlots w n = some z) (h4 : z.1.head? = some 4)
    {U : Setup} {Q : SP} {rid cs k'} (l : Lay o U Q z rid cs k') : c.seen.nat = k'.pk ++ head W c.d ++ (bytesOf rid ++ bytesOf Q.th) ++
      (List.range (nonces c.I).length).flatMap (fun j => wRow (wFull (o.E.xa k'.ρ) (U.par Q.hd) cs Q.wh ((nonces c.I).getD j 0))) ++
      (U.par Q.hd).S.map (·.val) := by
  have a := ag.2 n z e ⟨h4, l.alive⟩
  obtain ⟨p1, p2, p3, p4⟩ := l.pub
  rw [cut_is, p1, p2, p3, Sig.Encode.flatMap_congr' fun x hx => p4 x (by obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx; omega)] at a
  rw [a, ← List.flatMap_map (f := ((nonces c.I).getD · 0)) (g := fun x => wRow (wFull (o.E.xa k'.ρ) (U.par Q.hd) cs Q.wh x)), range_getD]
  rfl
/-- A ready holder that takes the request shows that the bytes hold a sheet. -/
theorem has_of_answer (hL : Laid code Rep) (h : Cast c (Rep W (setup W hW) o) o (setup W hW) w G) (ag : c.Agreed W w) {n : Nat} {Q : SP}
    (g : G n = some Q) {e : Entry} (he : e = .begin ∨ e = .assist) (a : outOf (call o (setup W hW) Q e c.req.nat c.M.nat).1 ≠ []) :
    ∃ s, c.Has s := by
  obtain ⟨u1, -, u3, -, u5⟩ := h.up n Q g
  have st := h.sat n
  rw [g] at st
  obtain ⟨ok, z, e1, e2, e3⟩ := st
  obtain ⟨rid, cs, k, l⟩ := hL.lay _ _ _ _ _ e2 (e3 u1) u1
  obtain ⟨-, l2, -, l4, l5, -, l7, -⟩ := l.up
  have cm : (setup W hW).com Q.hd.desc = cmtOf (W c.d) c.d := by rw [← l7, u3]; exact st_com_at c.d
  have ef : ((setup W hW).par Q.hd).f = (W c.d).f := by
    show ((setup W hW).com Q.hd.desc).f = _
    rw [cm]; simp only [cmtOf, Cmt.f]; omega
  have ce : call o (setup W hW) Q e c.req.nat c.M.nat = if c.req.nat.length % 2 = 0 ∧ c.M.nat ≠ [] then
      begin o (setup W hW) Q cs k (e = .begin) (c.req.nat.take 32) c.I c.M.nat else still Q := by
    rcases he with rfl | rfl <;> (unfold call; dsimp only; rw [if_neg (by rw [u1]; nofun), l4, l2, l5]; rfl)
  rw [ce] at a
  split at a
  case isFalse => exact absurd rfl a
  next ev =>
  obtain ⟨ev, mn⟩ := ev
  unfold Spec.begin at a
  split at a
  · exact absurd rfl a
  next t =>
  obtain ⟨-, -, -, -, t1, t2, t3, -⟩ := Classical.not_not.1 t
  have t4 := l.codes.2 _ (t2 _ (shape_small t1).2.1) (Nat.le_add_right ..)
  have t5 : ((setup W hW).par Q.hd).nph cs ≤ 24 := Nat.min_le_left ..
  have b := st_isBytes_nat c.req
  have ln := t3
  rw [List.length_take] at ln
  refine ⟨⟨k, (W c.d).T, (W c.d).f, max (max (W c.d).T (2 * (W c.d).f + 1)) ((((setup W hW).par Q.hd).S.length + (W c.d).b + 1) / 2), ((setup W hW).par Q.hd).S, rid, Q.th, c.req.nat.take 32, c.I, c.M.nat,
    fun j => wFull (o.E.xa k.ρ) ((setup W hW).par Q.hd) cs Q.wh ((nonces c.I).getD j 0), fun j n => c.yp (1792 * j + n)⟩,
    ⟨t3, ?_, t1, by show phNo c.I < 24; omega, rfl, mn⟩, ⟨(List.range 8).map (c.d.val / 256 ^ · % 256), (W c.d).N, (W c.d).b, ?_, (hW c.d).1, ef ▸ ok.S_len, (hW c.d).2.2.2.1, ok.S_sorted,
      fun i hi => ?_, rfl, ?_⟩, yp_eq _⟩
  · show _ = _ ++ (codesOf _).flatMap _
    rw [(JPf.codes_le (fun x hx => b x (List.mem_of_mem_drop hx)) (by rw [List.length_drop]; omega)).1, List.take_append_drop]
  · simp
  · have := u5 i hi
    rwa [cm] at this
  · have := agreed_eq ag e1 (e3 u1) l
    unfold head wRow at this
    dsimp only [Sheet.n]
    exact this
/-- What Agreed gives at a ready holder. -/
theorem agreed_at (hs : c.Has (sheetOf c k)) (ag : c.Agreed W w) {n : Nat} {z : Store} (e : c.partySlots w n = some z) (h4 : z.1.head? = some 4)
    {U : Setup} {Q : SP} {rid cs k'} (l : Lay o U Q z rid cs k') : let s := sheetOf c k
    k'.pk = k.pk ∧ rid = s.rid ∧ Q.th = s.th ∧ s.S = (U.par Q.hd).S ∧
    ∀ j, j < s.n → ∀ m, m < 2048 → wFull (o.E.xa k'.ρ) (U.par Q.hd) cs Q.wh ((nonces s.I).getD j 0) m = s.w j m := by
  obtain ⟨q1, -, ⟨r, q3⟩, q4, q5⟩ := parts (agreed_eq ag e h4 l) (Orc.pk_facts _).1 (by simp [head]) (by simp [length_bytesOf])
  refine ⟨q1.symm.trans (has_facts hs).2.2.2.2.1, (two_y q3).1.symm, (two_y q3).2.symm, ?_, fun j hj m hm => (q5 j hj m hm).symm⟩
  show c.S.map _ = _
  rw [Docket.S, q4, map_back]
end Threshold.Moulin.Out
