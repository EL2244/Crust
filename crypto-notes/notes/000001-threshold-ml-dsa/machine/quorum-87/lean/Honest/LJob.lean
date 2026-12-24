import Honest.Links
import Honest.Chain
import Honest.BControl
import Honest.BOut
import Moulin.JInj
/-! Jobs on held stored shares. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical
attribute [local irreducible] tab tOf marks Job.made session Job.run
variable {W : Num → Com} {h : ∀ d, (W d).Fit}

theorem mem_val {l : List Place} {i : Place} : i ∈ l ↔ i.val ∈ l.map (·.val) :=
  ⟨fun c => List.mem_map.2 ⟨i, c, rfl⟩, fun c => by obtain ⟨a, ha, e⟩ := List.mem_map.1 c; exact Fin.ext e ▸ ha⟩
theorem old_val {S : List Nat} (hS : ∀ i ∈ S, i < 128) : ((toFin S).map oldId).map (·.val) = S := by
  rw [List.map_map]; exact JPf.toFin_val hS
theorem mem_all {N : Nat} (hN : N ≤ 128) {i : Place} : i ∈ (toFin (List.range N)).map oldId ↔ i.val < N := by
  rw [mem_val, old_val fun x hx => Nat.lt_of_lt_of_le (List.mem_range.1 hx) hN, List.mem_range]
theorem task_parts (y : Y) (n κ w : Nat) (S : List Nat) (r : Bytes) : let b := task y n κ w S r
    b.getD 64 0 = n ∧ b.getD 65 0 = κ ∧ b.getD 66 0 = w ∧ b.getD 67 0 = S.length ∧ setOf b = S ∧ b.drop (68 + S.length) = r ∧
    b.take 64 = bytesOf y ∧ yAt b 0 = y := by
  intro b
  have l : (bytesOf y).length = 64 := length_bytesOf y
  have g : ∀ m, b.getD (64 + m) 0 = ([n, κ, w, S.length] ++ (S ++ r)).getD m 0 := fun m => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    show (bytesOf y ++ _)[64 + m]?.getD 0 = _
    rw [List.getElem?_append_right (by omega), l, Nat.add_sub_cancel_left]
  have dr : b.drop 68 = S ++ r := by
    show (bytesOf y ++ _).drop 68 = _
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), l]; rfl
  have g7 : b.getD 67 0 = S.length := g 3
  refine ⟨g 0, g 1, g 2, g7, ?_, ?_, List.take_left' l, yAt_bytes _ _⟩
  · unfold setOf; rw [dr, g7, List.take_left]
  · rw [← List.drop_drop, dr, List.drop_left]
theorem task_bytes {y : Y} {n κ w : Nat} {S : List Nat} {r : Bytes} (a : n < 256) (b : κ < 256) (c : w < 256) (e : S.length < 256)
    (f : ∀ i ∈ S, i < 256) (g : IsBytes r) : IsBytes (task y n κ w S r) :=
  JPf.bytes_app (ib_bytesOf y) (JPf.bytes_cons a (JPf.bytes_cons b (JPf.bytes_cons c (JPf.bytes_cons e (JPf.bytes_app (a := S) f g)))))
theorem set_ok {c : Com} {S : List Nat} (q : Quor c S) (y n κ w r) : SetOk c (task y n κ w S r) := by
  obtain ⟨-, -, -, e, s, -⟩ := task_parts y n κ w S r
  unfold SetOk; rw [s, e]; exact ⟨q.1, q.2.1, q.2.2, rfl⟩
theorem com_eq (h : ∀ d, (W d).Fit) (d : Num) : let c := (setup W h).com d
    c.f = (W d).f ∧ c.N = (W d).N ∧ c.T = 2 * (W d).f + 1 ∧ c.t = (W d).T := by
  have e : (setup W h).com d = cmtOf (W d) d := congrArg (cmtOf · d.val) (comAt_val W d)
  rw [e]
  exact ⟨by show (2 * (W d).f + 1 - 1) / 2 = _; omega, rfl, rfl, rfl⟩
theorem clear_bad {d : Num} (c : Clear (W d)) (i : Fin 128) : ((setup W h).com d).bad i = false := by
  have e : (setup W h).com d = cmtOf (W d) d := congrArg (cmtOf · d.val) (comAt_val W d)
  rw [e]
  by_cases k : i.val < (W d).N
  · simp [Cmt.bad, cmtOf, c _ k]
  · simp [Cmt.bad, cmtOf, k]
theorem all_clear {hd : E2E.Head} {d d' : Num} (e : hd.desc = d) (e' : hd.newDesc = d') (c : Clear (W d)) (c' : Clear (W d')) (i : Place) :
    ((setup W h).par hd).C i = false := by
  show (if _ : _ then ((setup W h).com hd.desc).bad _ else ((setup W h).com hd.newDesc).bad _) = false
  rw [e, e']; split
  · exact clear_bad c _
  · exact clear_bad c' _
theorem head_ok {hd : E2E.Head} {d : Num} {S : List Nat} (e : hd.desc = d) (eS : hd.S = toFin S) (q : Quor (W d) S) :
    hd.S.Pairwise (· < ·) ∧ (∀ i ∈ hd.S, i.val < ((setup W h).com hd.desc).N) ∧ ((setup W h).com hd.desc).T ≤ hd.S.length ∧
    ((setup W h).com hd.desc).t ≤ hd.S.length := by
  obtain ⟨-, a, b, c⟩ := com_eq h d
  obtain ⟨-, -, -, f4, -⟩ := h d
  have m := q.2.2
  unfold Com.least at m
  have s : ∀ i ∈ S, i < 128 := fun i hi => Nat.lt_of_lt_of_le (q.2.1 i hi) f4
  rw [e, eS, a, b, c]
  exact ⟨JPf.toFin_sorted q.1 s, fun i hi => q.2.1 _ ((JPf.mem_toFin s).1 hi), by rw [toFin, List.length_map]; omega⟩

theorem batch_job : BatchJob := by
  intro O W h o d X fl y k x C S κ w t H cl sz q k1 k2 w1 w2
  have w3 : (W d).T ≤ w ∧ 2 * (W d).f + 1 ≤ w := by unfold Com.least at w1; omega
  obtain ⟨f1, f2, f3, f4, -⟩ := h d
  obtain ⟨sf, sN, sT, st⟩ := com_eq h d
  have s : ∀ i ∈ S, i < 128 := fun i hi => Nat.lt_of_lt_of_le (q.2.1 i hi) f4
  have ln : S.length ≤ 128 := JPf.sorted_len q.1 s
  have tl : (toFin S).length = S.length := by rw [toFin, List.length_map]
  have kl : k.t.length = 2048 := by rw [H.1.2.2.1]; exact len_tOf _ _
  have sH : ∀ i ∈ S.take w, i < 128 := fun i hi => s i (List.mem_of_mem_take hi)
  have tz : ∀ l, (toFin l).length = l.length := fun l => by rw [toFin, List.length_map]
  generalize e : (⟨.batch, 32, d, toFin S, d, some k, κ, w⟩ : E2E.Head) = hd
  have e5 : hd.W = toFin (S.take w) := by
    rw [← e]; unfold E2E.Head.W
    rw [if_pos ⟨rfl, by show κ ≠ 0; omega⟩]; exact List.map_take.symm
  have e1 : hd.kind = .batch := by rw [← e]
  have e2 : hd.desc = d := by rw [← e]
  have e3 : hd.S = toFin S := by rw [← e]
  have ok : ((setup W h).par hd).Ok := by
    obtain ⟨a, b, c⟩ := head_ok (h := h) e2 e3 q
    refine PA.par_ok ⟨a, b, ⟨c.1, c.2, fun _ => ?_⟩, by rw [e1]; nofun, fun _ => ?_, by rw [e1]; nofun⟩
    · rw [e5, e2, st, sT, tz, List.length_take]; omega
    subst e
    exact ⟨rfl, by show κ ≠ 0; omega, fun _ => ⟨k1, by show 2 * (((setup W h).com d).f + κ - 1) + 1 ≤ (toFin S).length; omega,
      by show ((setup W h).com d).T ≤ w; omega, by show w ≤ (toFin S).length; omega⟩⟩
  have tk : TaskOk hd := by
    subst e
    exact ⟨(by decide : 32 < 256), by show κ < 256; omega, by show w < 256; omega, d.isLt, d.isLt, by show (toFin S).length < 256; omega,
      fun _ z => Option.some.inj z ▸ kl⟩
  have pv : ((setup W h).par hd).places.map (·.val) = S := by rw [PA.places_old _ (by rw [e1]; decide), e3, old_val s]
  have ef : ((setup W h).par hd).f = (W d).f := by show ((setup W h).com hd.desc).f = _; rw [e2, sf]
  have pl : ∀ i ∈ ((setup W h).par hd).places, i.val ∈ S := fun i hi => pv ▸ mem_val.1 hi
  obtain ⟨a, b, -, -, hf⟩ := fits_exists (setup W h) hd ok
  refine ⟨hd, a, b, ?_⟩
  intro J R
  have eE : ∀ i, J.entry i = .batch := fun i => by show (match hd.kind with | .keygen => _ | .batch => _ | .reshare => _) = _; rw [e1]
  have eO : ∀ i, J.own i = d := fun i => ite_self _
  have eT : ∀ i, J.other i = d := fun i => ite_self _
  have eS : ∀ i, J.partySlot i = (d.val, Fin.ofNat 128 i.val) := fun i => by rw [Job.partySlot, eO]
  have K := H.1.sub (G' := R.places) fun i hi => (mem_all f4).2 (q.2.1 _ (pl i hi))
  have ad : ∀ i ∈ R.places, J.added O W i = X i := fun i hi => by
    obtain ⟨F, a1, -, a3⟩ := H.2 i (q.2.1 _ (pl i hi))
    have : J.C.file i = some F := a1
    rw [Job.added, eE, eS, this, a3]; rfl
  obtain ⟨p1, p2, p3, -, p5, p6, p7, -⟩ := task_parts y 32 κ w S []
  refine ⟨⟨t, ⟨⟨ok, all_clear e2 (show hd.newDesc = d by rw [← e]) cl cl⟩, tk, sz.1, sz.2⟩,
    task_bytes (by decide) (by omega) (by omega) (by omega) (fun i hi => Nat.lt_trans (s i hi) (by decide)) nofun,
    ⟨hf, batch_not_blank e1⟩, fun i hi => ?_⟩,
    e1, by rw [← e], pv, by show (hd.W.map oldId).map _ = _; rw [e5, old_val sH], e2, by rw [ef]; exact K, ad⟩
  have i1 := pl i hi; have i2 := s _ i1
  obtain ⟨F, a1, a2, a3⟩ := H.2 i (q.2.1 _ i1)
  obtain ⟨-, -, -, G, -, g⟩ := K
  obtain ⟨g1, g2, g3, -⟩ := g i hi
  obtain rfl : G i = F := Option.some.inj (g1.symm.trans a1)
  have fi : J.C.file i = some (G i) := a1
  have md : i.val % 128 = i.val := Nat.mod_eq_of_lt i2
  refine ⟨by rw [eO, md]; exact q.2.1 _ i1, by rw [ad i hi, a3]; rfl, fun z hz => ?_, ?_⟩
  · obtain rfl : G i = z := Option.some.inj (fi.symm.trans hz)
    exact ⟨by rw [eS]; exact a2, by rw [g2]; exact p7.symm⟩
  · rw [eE, eO, eT, fi, md]
    show taskOf .batch _ _ _ _ _ _ (task y 32 κ w S []) _ = some (hd, some y)
    simp only [taskOf, Option.bind_some, p1, p2, p3, p5, p6]
    rw [if_pos ⟨set_ok q .., i1, trivial, trivial, k1, k2, w1, w2⟩, g2, g3, e]

theorem bound_lt (o : Ops) (r : Bytes) : Moulin.bound o r < 2 ^ 512 := by
  have := num_lt (b := bytesOf (o.H (255 :: r))) (ib_bytesOf _)
  rw [length_bytesOf] at this
  exact Nat.lt_of_lt_of_eq this (by decide +kernel)
theorem keyIn_eq {k : Key} (l : k.t.length = 2048) : Spec.keyIn (k.pk ++ encQ k.t) = some k := by
  have ex : ∃ k' : Key, k'.t.length = 2048 ∧ k'.pk ++ encQ k'.t = k.pk ++ encQ k.t := ⟨k, l, rfl⟩
  unfold Spec.keyIn; rw [dif_pos ex, key_inj (choose_spec ex).2]

theorem reshare_job : ReshareJob := by
  intro O W h o d d' X fl y k x C S t H cl cl' lt sz nb q
  obtain ⟨f1, f2, f3, f4, -⟩ := h d
  obtain ⟨sf, sN, sT, -⟩ := com_eq h d
  obtain ⟨-, sN', -⟩ := com_eq h d'
  have f4' := (h d').2.2.2.1
  have lt' : d.val < d'.val := lt
  have s : ∀ i ∈ S, i < 128 := fun i hi => Nat.lt_of_lt_of_le (q.2.1 i hi) f4
  have ln : S.length ≤ 128 := JPf.sorted_len q.1 s
  have tl : (toFin S).length = S.length := by rw [toFin, List.length_map]
  have kl : k.t.length = 2048 := by rw [H.1.2.2.1]; exact len_tOf _ _
  generalize hw : Moulin.bound o (comDescrOf W d' ((⟨C, d, d', [], 0, 0⟩ : Job).keys O true)) = w
  have wl : w < 2 ^ 512 := hw ▸ bound_lt _ _
  generalize e : (⟨.reshare, 0, d, toFin S, d', some k, 0, w⟩ : E2E.Head) = hd
  have e1 : hd.kind = .reshare := by rw [← e]
  have e2 : hd.desc = d := by rw [← e]
  have e2' : hd.newDesc = d' := by rw [← e]
  have e3 : hd.S = toFin S := by rw [← e]
  have ok : ((setup W h).par hd).Ok := by
    obtain ⟨a, b, c⟩ := head_ok (h := h) e2 e3 q
    exact PA.par_ok ⟨a, b, ⟨c.1, c.2, by rw [e1]; nofun⟩, by rw [e1]; nofun, by rw [e1]; nofun, fun _ => by rw [e2, e2']; exact Nat.ne_of_lt lt'⟩
  have tk : TaskOk hd := by
    subst e
    exact ⟨(by decide : 0 < 256), (by decide : 0 < 256), (by rw [if_neg (by nofun)]; exact wl), d.isLt, d'.isLt, Nat.lt_of_le_of_lt (tl ▸ ln : (toFin S).length ≤ 128) (by decide),
      fun _ z => Option.some.inj z ▸ kl⟩
  clear wl
  have pv : ((setup W h).par hd).S.map (·.val) = S := by
    show (hd.W.map oldId).map (·.val) = S
    rw [JPf.W_eq (by rw [e1]; decide), e3, old_val s]
  have ef : ((setup W h).par hd).f = (W d).f := by show ((setup W h).com hd.desc).f = _; rw [e2, sf]
  have pl : ∀ i ∈ ((setup W h).par hd).S, i.val ∈ S := fun i hi => pv ▸ mem_val.1 hi
  have pn : ∀ i ∈ ((setup W h).par hd).N, 128 ≤ i.val ∧ i.val % 128 < (W d').N := fun i hi => by
    have eN : ((setup W h).par hd).N = ((setup W h).com hd.newDesc).parties.map newId := if_pos e1
    rw [eN, e2'] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have := of_decide_eq_true (List.mem_filter.1 hj).2
    have := j.isLt
    show 128 ≤ 128 + j.val ∧ (128 + j.val) % 128 < _
    omega
  obtain ⟨a, b, -, -, hf⟩ := fits_exists (setup W h) hd ok
  refine ⟨hd, a, b, ?_⟩
  intro J R
  have ek : J.keys O true = (⟨C, d, d', [], 0, 0⟩ : Job).keys O true := keys_congr O (J := J) (J' := ⟨C, d, d', [], 0, 0⟩) rfl rfl _
  have eE : ∀ i, J.entry i = if 128 ≤ i.val then .join else .leave := fun i => by
    show (match hd.kind with | .keygen => _ | .batch => _ | .reshare => _) = _; rw [e1]
  have fo : ∀ i : Place, i.val < 128 → J.C.file i = fl i := fun i c => if_pos c
  have fn : ∀ i : Place, 128 ≤ i.val → J.C.file i = none := fun i c => if_neg (by omega)
  have K : Kept o R.S (W d).f J.C.file y k x := by
    obtain ⟨a1, a2, a3, F, a4, a5⟩ := H.1.sub (G' := R.S) fun i hi => (mem_all f4).2 (q.2.1 _ (pl i hi))
    exact ⟨a1, a2, a3, F, a4, fun i hi => ⟨(fo i (s _ (pl i hi))).trans (a5 i hi).1, (a5 i hi).2⟩⟩
  have ad : ∀ i ∈ R.S, J.added O W i = (X i).map fun z => (z.1 ++ comDescrOf W d' (J.keys O true), z.2) := fun i hi => by
    have i2 := s _ (pl i hi); have n : ¬ 128 ≤ i.val := by omega
    obtain ⟨F, a1, -, a3⟩ := H.2 i (q.2.1 _ (pl i hi))
    have eO : J.own i = d := if_neg n
    have eT : J.other i = d' := if_neg n
    rw [Job.added, eE, if_neg n, Job.partySlot, eO, eT, fo i i2, a1, a3, decide_eq_true i2]; rfl
  obtain ⟨p1, p2, p3, -, p5, p6, p7, p8⟩ := task_parts y 0 0 0 S (k.pk ++ encQ k.t)
  refine ⟨⟨t, ⟨⟨ok, all_clear e2 e2' cl cl'⟩, tk, sz.1, sz.2⟩,
    task_bytes (by decide) (by decide) (by decide) (by omega) (fun i hi => Nat.lt_trans (s i hi) (by decide)) (JPf.keyBytes_bytes k).1,
    ⟨hf, fun ⟨i, _, j, m, b⟩ => nb j ((List.mem_append.1 (keyPlaces_sub _ i j m)).imp (pl j) (pn j)) b⟩, fun i hi => ?_⟩,
    e1, by rw [← e], pv, by rw [ef]; exact K, fun j hj => fn j (pn j hj).1, ad⟩
  rcases List.mem_append.1 hi with hi | hi
  · have i1 := pl i hi; have i2 := s _ i1; have n : ¬ 128 ≤ i.val := by omega
    obtain ⟨F, a1, a2, a3⟩ := H.2 i (q.2.1 _ i1)
    obtain ⟨-, -, -, G, -, g⟩ := K
    obtain ⟨fi, g2, g3, -⟩ := g i hi
    obtain rfl : G i = F := Option.some.inj (fi.symm.trans ((fo i i2).trans a1))
    have eO : J.own i = d := if_neg n
    have eT : J.other i = d' := if_neg n
    have md : i.val % 128 = i.val := Nat.mod_eq_of_lt i2
    refine ⟨by rw [eO, md]; exact q.2.1 _ i1, by rw [ad i hi, a3]; rfl, fun z hz => ?_, ?_⟩
    · obtain rfl : G i = z := Option.some.inj (fi.symm.trans hz)
      exact ⟨by rw [Job.partySlot, eO]; exact a2, by rw [g2]; exact p7.symm⟩
    · rw [eE, if_neg n, if_pos rfl, eO, eT, fi, md, show J.new = d' from rfl, ek, hw]
      show taskOf .leave _ _ _ _ _ _ (task y 0 0 0 S _) _ = some (hd, some y)
      simp only [taskOf, Option.bind_some, p1, p2, p3, p5, p6]
      rw [if_pos ⟨set_ok q .., i1, trivial, trivial, trivial, lt', by rw [g3]⟩, g2, g3, e]
  · obtain ⟨n, m⟩ := pn i hi
    have eO : J.own i = d' := if_pos n
    have eT : J.other i = d := if_pos n
    refine ⟨by rw [eO]; exact m, by rw [Job.added, eE, if_pos n]; rfl, fun z hz => (by rw [fn i n] at hz; cases hz), ?_⟩
    rw [eE, if_pos n, if_neg (by decide), eO, eT, fn i n, decide_eq_true n, ek, hw]
    show taskOf .join _ _ _ _ _ _ (task y 0 0 0 S _) _ = some (hd, some y)
    simp only [taskOf, p1, p2, p3, p5, p6, p8, keyIn_eq kl, Option.bind_some]
    rw [if_pos ⟨set_ok q .., trivial, trivial, trivial, lt'⟩, e]

theorem holds_any (h : ∀ d, (W d).Fit) (o : Ops) (d : Num) : ∃ X fl y k x, Holds o W d X fl y k x := by
  obtain ⟨F, K, e⟩ := kept_const o ((toFin (List.range (W d).N)).map oldId) (W d).f (fun _ => 0) 0 (x := fun _ => 0) (fun _ _ => by dsimp only; decide) keyTest_zero
  refine ⟨fun i => some (filePub W (d, Fin.ofNat 128 i.val) F, fileSec W (d, Fin.ofNat 128 i.val) F), _, _, _, _, K, fun i hi => ⟨F, rfl, ?_, rfl⟩⟩
  obtain ⟨-, -, t, G, -, g⟩ := K
  obtain ⟨g1, -, g3, g4, -⟩ := g i ((mem_all (h d).2.2.2.1).2 hi)
  obtain rfl : F = G i := Option.some.inj g1
  exact ⟨by rw [g3]; exact len_tOf _ _, g4, fun j _ _ => by rw [e]; exact octs0 _⟩
theorem sized0 : (crew (hdK 0) none fun _ => none).Sized := ⟨fun _ => ⟨octs0 _, octs0 _, Nat.two_pow_pos _⟩, fun _ => octs0 _⟩
theorem quor5 (d : Num) : Quor (W5 d) [0, 1, 2, 3, 4] := ⟨by decide, by show ∀ i ∈ [0, 1, 2, 3, 4], i < 5; decide, by show max 3 (2 * 1 + 1) ≤ 5; decide⟩
/-- Controls: the settings of BatchC and ReshareC, with kept stored shares, for all oracles. One batch is at 3 of 5 with b = 3 and κ = 2, the other
at 3 of 4 with b = 2 and κ = 1. All parties are holders, and all but one bind a request. -/
theorem set_batch (O : Oracle) (o : Ops) (t : Tied O o) (big : Bool) : ∃ W h J y k x, Set O W h o J ∧
    W J.old = (if big then ⟨3, 1, 5, 3, []⟩ else ⟨3, 1, 4, 2, []⟩) ∧ J.inp.getD 65 0 = (if big then 2 else 1) ∧
    ((setup W h).par J.C.hd).S.map (·.val) = List.range (W J.old).N ∧
    ((setup W h).com J.C.hd.desc).need ((setup W h).par J.C.hd).S.length + 1 = ((setup W h).par J.C.hd).S.length ∧
    J.C.hd.kind = .batch ∧ J.C.hd.kh = some k ∧
    J.C.name = some y ∧ Kept o ((setup W h).par J.C.hd).places ((setup W h).par J.C.hd).f J.C.file y k x := by
  let V : Num → Com := fun _ => if big then ⟨3, 1, 5, 3, []⟩ else ⟨3, 1, 4, 2, []⟩
  have v : ∀ d, (V d).Fit := fun _ => by cases big <;> simp [Com.Fit, Com.least, V]
  obtain ⟨X, fl, y, k, x, H⟩ := holds_any v o 0
  obtain ⟨hd, a, b, Q⟩ := batch_job O V v o 0 X fl y k x _ (List.range (V 0).N) (if big then 2 else 1)
    (V 0).N t H (by unfold Clear V; cases big <;> exact fun _ _ => List.not_mem_nil) sized0 (by unfold Quor Com.least V; cases big <;> decide)
    (by cases big <;> decide) (by unfold V; cases big <;> decide) (by unfold Com.least V; cases big <;> decide) (Nat.le_of_eq (by rw [List.length_range]))
  have s : ((setup V v).par hd).S.map (·.val) = List.range (V 0).N := Q.2.2.2.2.1.trans (List.take_of_length_le (Nat.le_of_eq (by rw [List.length_range])))
  have l : ((setup V v).par hd).S.length = (V 0).N := by simpa using congrArg List.length s
  refine ⟨V, v, _, y, k, x, Q.1, rfl, (task_parts ..).2.1, s, ?_, Q.2.1, Q.2.2.1, rfl, Q.2.2.2.2.2.2.1⟩
  show (cmtOf (V 0) hd.desc).need ((setup V v).par hd).S.length + 1 = ((setup V v).par hd).S.length
  rw [l]; cases big <;> simp [V, Cmt.need, cmtOf]
theorem set_reshare (O : Oracle) (o : Ops) (t : Tied O o) : ∃ W h J y k x, Set O W h o J ∧ J.C.hd.kind = .reshare ∧ J.C.hd.kh = some k ∧
    J.C.name = some y ∧ Kept o ((setup W h).par J.C.hd).S ((setup W h).par J.C.hd).f J.C.file y k x ∧
    ∀ j ∈ ((setup W h).par J.C.hd).N, J.C.file j = none := by
  obtain ⟨X, fl, y, k, x, H⟩ := holds_any fit5 o 0
  obtain ⟨hd, a, b, Q⟩ := reshare_job O W5 fit5 o 0 1 X fl y k x _ _ t H (fun _ _ => List.not_mem_nil) (fun _ _ => List.not_mem_nil) (by decide) sized0
    (fun _ _ => zero_not_blank) (quor5 0)
  exact ⟨W5, fit5, _, y, k, x, Q.1, Q.2.1, Q.2.2.1, rfl, Q.2.2.2.2.1, Q.2.2.2.2.2.1⟩
end Threshold.Moulin.Hon
