import Coordinator.LLineS
import Coordinator.JGhost
import Honest.BCut
/-! The points whose answers must not clash on a line. -/
namespace Threshold.Moulin.Out.L
open E2E hiding Head PartySlot
open MM hiding upd
open Skel Skel.Prog Orc E2E.RO Fields Spec Lang Classical
noncomputable section
/-- Streams and hashes under the true tags tg, and under those of the coordinator. -/
def sealPts (i : Place) (y : Y) (t : Bool) (G : List Place) (tg : Place → Bytes) (tags sum : Bytes) : List Pt :=
  [sumOf (G.map tg), tagSum G.length tags, sum].map (fun x => .ro (.key x (.stream y i t))) ++
    G.zipIdx.flatMap fun j => [tg j.1, cut tags (64 * j.2) 64].map fun x => .ro (.key x (.thash y j.1 i))
def replyPts (th : Y) (g : Got) : List Pt := [.ro (.pub (.view th { g.1.x.com with aux := [g.2.2] })),
  .ro (.key [] (.rcpt (.later { g.1.x.prv with ok := fun _ => false } g.1.tags) g.2.1))]
variable (c : Lot) (sec : Bytes) (l : Line) (p : Bytes)
def tagAt (i : Place) (y : Y) (t : Bool) (j : Place) : Pt := .ro (.key (keyTo sec j) (.vtag j i y t))
def ghostAt : PP Unit :=
  let i : Place := Fin.ofNat 256 l.p.2; let th := fun m => yAt p (24576 + 64 * m); let G := c.R.places.filter (· ≠ i)
  if 128 < c.R.places.length then .ret () else
  thenG (G.map (tagAt sec i (yAt p 544) true) ++ (List.range 22).flatMap fun m => G.map (tagAt sec i (th m) false)) fun Ω =>
    thenG (sealPts i (yAt p 544) true G (fun j => (Ω (tagAt sec i (yAt p 544) true j)).take 64) l.shut.nat [] ++ (List.range 22).flatMap fun m =>
      sealPts i (th m) false (peers c.U c.hd i m) (fun j => (Ω (tagAt sec i (th m) false j)).take 64) l.tags.nat (l.sums.getD m []).nat ++
        [(l.ys.take 20).getD m [], l.zs.getD m []].flatMap fun y => ((c.plan i (m + 1)).read y.nat).toList.flatMap (replyPts (th (m + 1)))) fun _ => .ret ()
def noFile : File := ⟨default, ⟨0, []⟩, .nil, fun _ => []⟩
def ghostL (W : Num → Com) (_ : List Nat) (w : World Store) (x : Bool × Line × Bytes) : PP Unit := let l := x.2.1
  @dite _ (∀ d, (W d).Fit) (propDecidable _) (fun h => ghostAt ⟨W, h, l.p.1, noFile, JPf.Bat.batchHead l.p.1 noFile l.task.nat⟩
    ((w.input W l.p .batch 0 l.task.nat).getD ([], [])).2 l x.2.2) fun _ => .ret ()
end
theorem gl_seal (i y t tg tags sum) {G : List Place} (h : G.length ≤ 128) : (sealPts i y t G tg tags sum).length ≤ 259 := by
  have := flat_le (m := 2) (f := fun j : Place × Nat => [tg j.1, cut tags (64 * j.2) 64].map fun x => Pt.ro (.key x (.thash y j.1 i)))
    (fun _ => Nat.le_refl _) G.zipIdx
  rw [List.length_zipIdx] at this
  rw [sealPts, List.length_append]
  exact Nat.le_trans (Nat.add_le_add (Nat.le_refl 3) this) (by omega)
theorem gl_peers {c : Lot} (k : c.hd.kind = .batch) (i : Place) (m : Nat) : (peers c.U c.hd i m).Sublist (c.R.places.filter (· ≠ i)) := by
  unfold peers listed
  rw [if_neg fun v => by rw [k] at v; cases v.1]
  split
  · exact (List.sublist_append_left ..).filter _
  · exact List.Sublist.refl _
theorem gl_few {c : Lot} (k : c.hd.kind = .batch) (sec l p) : (ghostAt c sec l p).Budget (fun _ => 1) (2 ^ 30) := by
  unfold ghostAt
  dsimp only
  split
  · trivial
  next h =>
  have g : (c.R.places.filter (· ≠ Fin.ofNat 256 l.p.2)).length ≤ 128 := Nat.le_trans (List.length_filter_le ..) (by omega)
  refine (budget_then (n := 2 ^ 16) _ (fun Ω => (budget_then (n := 0) (k := fun _ => .ret ()) _ (fun _ => trivial) _).mono ?_) _).mono ?_
  · rw [List.length_append]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (gl_seal _ _ _ _ _ _ g) (flat_le (m := 263) (fun m => ?_) _)) _) (by decide)
    rw [List.length_append]
    refine Nat.add_le_add (gl_seal _ _ _ _ _ _ (Nat.le_trans (gl_peers k ..).length_le g)) (flat_le (m := 2) (fun y => ?_) _)
    cases Plan.read _ _
    · exact Nat.zero_le _
    · exact Nat.le_refl _
  · rw [List.length_append, List.length_map]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add g (flat_le (m := 128) (fun m => by rw [List.length_map]; exact g) _)) _) (by decide)
theorem ghostL_few (W a w x) : (ghostL W a w x).Budget (fun _ => 1) (2 ^ 30) := by
  rcases Classical.em (∀ d, (W d).Fit) with h | h
  · rw [ghostL, dif_pos h]; exact gl_few rfl ..
  · rw [ghostL, dif_neg h]; trivial
section
variable {Ω : Pt → Big} {E : Env} {L : List Pt}
theorem gl_eq (no : ¬ Clash Ω L) {x y : Pt} (hx : x ∈ L) (hy : y ∈ L) (e : (Ω x).take 64 = (Ω y).take 64) : x = y :=
  Classical.byContradiction fun n => no ⟨x, hx, .inr ⟨y, hy, n, .inl e⟩⟩
theorem gl_y {a b : Big} (h : a.y = b.y) : a.take 64 = b.take 64 := List.map_congr_left fun n m => by
  have l := List.mem_range.1 m
  unfold Big.byte
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact congrArg Fin.val (congrFun h ⟨n, by omega⟩)
theorem gl_calm (no : ¬ Clash Ω L) {P : SP} {y : Y} {t : Bool} {G : List Place} {tg tags sum} (s : sealPts P.i y t G tg tags sum ⊆ L)
    (h : ∀ j ∈ G, tg j = derive (opsOf Ω E) (P.pk j) (.vtag j P.i y t)) : CalmT (opsOf Ω E) P y t G tags ∧ CalmS (opsOf Ω E) P y t G sum := by
  have e : sumOf (G.map tg) = sumKey (opsOf Ω E) P y t G := congrArg _ (List.map_congr_left h)
  have k : ∀ x ∈ [sumOf (G.map tg), tagSum G.length tags, sum], CalmS (opsOf Ω E) P y t G x := fun x m q => by
    have := gl_eq no (s (List.mem_append_left _ (List.mem_map_of_mem m))) (s (List.mem_append_left _ (List.mem_map_of_mem List.mem_cons_self))) (e ▸ q)
    injection this with this; injection this with this; exact this.trans e
  refine ⟨⟨k _ (by simp), fun u j m q => ?_⟩, k _ (by simp)⟩
  have z : ∀ x ∈ [tg j, cut tags (64 * u) 64], Pt.ro (.key x (.thash y j P.i)) ∈ L := fun x a =>
    s (List.mem_append_right _ (List.mem_flatMap.2 ⟨(j, u), List.mem_zipIdx_iff_getElem?.2 m, List.mem_map_of_mem a⟩))
  rw [h j (List.mem_of_getElem? m)] at z
  have := gl_eq no (z _ (List.mem_cons_of_mem _ List.mem_cons_self)) (z _ List.mem_cons_self) q
  injection this with this; injection this
theorem gl_tied (no : ¬ Clash Ω L) {c F i n} {pl : Plan} {g g' : Got} {y z : Bytes} (s : replyPts (F.ths n) g ⊆ L) (s' : replyPts (F.ths n) g' ⊆ L)
    (r : pl.read y = some g) (r' : pl.read z = some g') (b : Bound (opsOf Ω E) c F i n g) (b' : Bound (opsOf Ω E) c F i n g') : z = y := by
  have e1 := gl_eq no (s List.mem_cons_self) (s' List.mem_cons_self) (gl_y (b.1.trans b'.1.symm))
  obtain ⟨⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _, _, _⟩⟩, _⟩, _, _⟩ := g
  obtain ⟨⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _, _, _⟩⟩, _⟩, _, _⟩ := g'
  cases e1
  have e2 := gl_eq no (s (List.mem_cons_of_mem _ List.mem_cons_self)) (s' (List.mem_cons_of_mem _ List.mem_cons_self))
    (gl_y (Option.some.inj (b.2.symm.trans b'.2)))
  cases e2
  rw [← (fo_some r).2, ← (fo_some r').2]
  unfold Plan.wire
  dsimp only
  split <;> rfl
theorem gl_at {p : Bytes} {x : Nat} {y : Y} (h : cut p x 64 = bytesOf y) : yAt p x = y := by
  rw [Hon.yAt_drop, ← List.take_append_drop 64 (p.drop x), show (p.drop x).take 64 = _ from h, Hon.yAt_bytes]
theorem gl_quiet {room c p} {w : World Store} {l : Line} {P : SP} {F : Ledger} (b : Begun (opsOf Ω E) room w l c P)
    (hp : cut p 544 64 = bytesOf F.rid ∧ ∀ n, n < 22 → cut p (24576 + 64 * n) 64 = bytesOf (F.ths n))
    (no : ¬ Clash Ω (asks Ω (ghostAt c ((w.input c.W l.p .batch 0 l.task.nat).getD ([], [])).2 l p))) :
    Quiet (opsOf Ω E) c P (fun u => ((l.ys.take 20).getD u []).nat) F (fun u => (l.zs.getD u []).nat) (fun u => (l.sums.getD u []).nat)
      l.tags.nat l.shut.nat := by
  obtain ⟨-, ok, -, pk, -⟩ := b.start.1.par
  have t := JPf.Pk.task_eq pk ok
  have ky := b.keys
  have ei : Fin.ofNat 256 l.p.2 = P.i := Fin.ext (by rw [← b.set.2.2.1]; exact Nat.mod_eq_of_lt P.i.isLt)
  unfold ghostAt at no
  dsimp only at no
  rw [if_neg (by omega), ei, gl_at hp.1] at no
  generalize ((w.input c.W l.p .batch 0 l.task.nat).getD ([], [])).2 = sec at no ky
  generalize e : thenG _ _ = G at no
  obtain ⟨Ω₁, a1, e1⟩ := asks_then Ω _ _ _ |>.imp fun _ h => And.intro h.1 ((congrArg (asks Ω) e.symm).trans h.2)
  generalize e' : thenG _ _ = G' at e1
  obtain ⟨_, e2⟩ := asks_then Ω _ _ _ |>.imp fun _ h => (congrArg (asks Ω) e'.symm).trans h.2
  rw [e1, e2] at no
  replace no := fun k => no (Clash.mono k fun _ m => List.mem_append_right _ (List.mem_append_left _ m))
  have tg : ∀ y (t : Bool) j, j ∈ c.R.places.filter (· ≠ P.i) → Ω₁ (tagAt sec P.i y t j) = Ω (tagAt sec P.i y t j) →
      (Ω₁ (tagAt sec P.i y t j)).take 64 = derive (opsOf Ω E) (P.pk j) (.vtag j P.i y t) := fun y t j m q => by
    rw [q, tagAt, ky j (List.mem_filter.1 m).1 (of_decide_eq_true (List.mem_filter.1 m).2)]; rfl
  refine ⟨fun m hm => ?_, (gl_calm no (List.subset_append_left ..) fun j m => tg _ _ j m (a1 _ (.inl (List.mem_append_left _ (List.mem_map_of_mem m))))).1,
    fun u g g' u1 u2 r r' => ?_⟩
  · rw [← gl_at (hp.2 m hm)]
    refine gl_calm no (fun x a => List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, List.mem_append_left _ a⟩)) fun j a => ?_
    have a := (gl_peers b.start.1.task.2.2.1 ..).subset a
    exact tg _ _ j a (a1 _ (.inl (List.mem_append_right _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, List.mem_map_of_mem a⟩))))
  · refine gl_tied no (fun x a => ?_) (fun x a => ?_) r r' <;> rw [← gl_at (hp.2 (u + 1) (by omega))] at a <;>
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨u, List.mem_range.2 (by omega), List.mem_append_right _ (List.mem_flatMap.2 ?_)⟩)
    · exact ⟨_, List.mem_cons_self, List.mem_flatMap.2 ⟨g, Option.mem_toList.2 r, a⟩⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, List.mem_flatMap.2 ⟨g', Option.mem_toList.2 r', a⟩⟩
end
theorem quiet_of {Ω E room W hW f hd a v p} {w : World Store} {l : Line} {P : SP} {F : Ledger} (b : Begun (opsOf Ω E) room w l ⟨W, hW, l.p.1, f, hd⟩ P)
    (hp : cut p 544 64 = bytesOf F.rid ∧ ∀ n, n < 22 → cut p (24576 + 64 * n) 64 = bytesOf (F.ths n)) (no : ¬ Clash Ω (asks Ω (ghostL W a w (v, l, p)))) :
    Quiet (opsOf Ω E) ⟨W, hW, l.p.1, f, hd⟩ P (fun u => ((l.ys.take 20).getD u []).nat) F (fun u => (l.zs.getD u []).nat) (fun u => (l.sums.getD u []).nat)
      l.tags.nat l.shut.nat := by
  obtain rfl : hd = JPf.Bat.batchHead l.p.1 f l.task.nat := b.set.1
  unfold ghostL at no
  dsimp only at no
  rw [dif_pos hW] at no
  exact gl_quiet b hp no
/-- While a batch can be closed, rid and th stand in the public part. -/
def Ids (Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop) : Prop := ∀ W U o Q z rid, Rep W U o (some Q) z → Q.rid = some rid →
  outOf (call o U Q .close [] []).1 ≠ [] → cut z.1 7040 64 = bytesOf rid ∧ cut z.1 7104 64 = bytesOf Q.th
theorem ids : Ids (JPf.Rep JPf.eng) := fun W U o Q z rid h e n => by
  have ov : ¬ JPf.Over U Q := fun v => n (by rw [v]; rfl)
  have k : ∀ r, JPf.Keyed U Q r z.1.toArray z.2.toArray → cut z.1 7040 64 = bytesOf rid ∧ cut z.1 7104 64 = bytesOf Q.th := fun r k => by
    cases e.symm.trans k.rid_eq.1
    have a := k.rid_eq.2.2; have b := k.th.2
    rw [length_bytesOf] at a b
    exact ⟨a, b⟩
  obtain ⟨-, -, v⟩ | ⟨-, ⟨-, -, -, v⟩ | ⟨-, -, -, _, _, v, -⟩ | ⟨-, -, -, _, _, v, -⟩ | ⟨-, -, -, ⟨-, _, v, -⟩ | ⟨v, -⟩⟩⟩ := h.1
  · exact absurd v ov
  · cases e.symm.trans v.fresh.1
  · exact k _ v
  · exact k _ v
  · exact k _ v
  · exact absurd (fun _ _ _ _ => if_pos v) ov
theorem gl_erase {l : List Place} (h : l.Nodup) (i : Place) : (l.map (·.val)).erase i.val = (l.filter (· ≠ i)).map (·.val) := by
  rw [List.Nodup.erase_eq_filter (List.Pairwise.map _ (fun _ _ k e => k (Fin.ext e)) h), List.filter_map]
  exact congrArg _ (List.filter_congr fun j _ => by simp [Fin.ext_iff, bne]; rfl)
/-- The numbers of the line are those of the task. -/
theorem Begun.nums {o room c} {w : World Store} {l : Line} {P : SP} (b : Begun o room w l c P) : c.at (l.k % 256) = P.i ∧ l.g = c.R.places.length - 1 ∧
    l.bound c.W = boundOf c P.i ∧ l.core c.W = coreOf c P.i ∧ (∀ j, j ∉ (setOf l.task.nat).erase l.p.2 → ∀ u ∈ c.R.places, u ≠ P.i → j ≠ u.val) ∧
    ∀ (r : Record) ys, r.task = l.task.nat → r.Notes ys → ys.length ≤ 20 → ∀ u, u < ys.length → Noted c u (ys.getD u []) (r.xs.getD u []) := by
  obtain ⟨-, ok, -, pk, -, -, -, me, -⟩ := b.start.1.par
  obtain ⟨t1, -, -, -, -, t6, -, -, -, -, nd, -⟩ := JPf.Pk.task_eq pk ok
  obtain ⟨-, p2, -⟩ := JPf.Pk.pos_iff pk ok me
  obtain ⟨-, s2, s3, s4, s5⟩ := b.set
  have lt := List.idxOf_lt_length_of_mem me
  have ek : l.k = c.R.places.idxOf P.i := by rw [Line.k, ← s4, ← s3, JPf.idxOf_val]
  have eg : l.g = c.R.places.length - 1 := by rw [Line.g, ← s4, List.length_map]
  have eb : l.bound c.W = boundOf c P.i := by simp only [Line.bound, boundOf, Lot.seedNo, eg, ek, ← s2, p2]
  have tk := (b.reads 0).2.2.2
  rw [JPf.Bat.taskOf_batch] at tk
  have bi : JPf.Bat.BatchIs (c.W c.d) ((setOf l.task.nat).headD 0) l.task.nat := Classical.byContradiction fun n => nomatch (if_neg n).symm.trans tk
  have l1 : l.task.nat.getD 67 0 = c.R.places.length := by rw [← bi.1.2.2.2, ← s4, List.length_map]
  have l2 : l.task.nat.getD 66 0 = c.R.S.length := by
    have := congrArg List.length s5
    rw [List.length_map, holders, List.length_take, Nat.min_eq_left bi.2.2.2.2.2.2.2] at this
    exact this.symm
  refine ⟨?_, eg, eb, funext fun n => funext fun a => ?_, fun j hj u m ne e => hj ?_, fun r ys e h h20 u hu => ?_⟩
  · rw [ek, Nat.mod_eq_of_lt (by omega), Lot.at, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, List.getElem_idxOf]; rfl
  · rw [Line.core, coreOf, eb, eg, ← s5, ← s3, gl_erase (nd.sublist (List.sublist_append_left ..)), List.length_map]
  · rw [← s4, ← s3, gl_erase nd, e]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true ne⟩)
  · obtain ⟨x, x1, x2⟩ := h u _ (List.getElem?_eq_getElem hu)
    rw [Nat.min_eq_left (by omega)] at x1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, x1, List.getElem?_eq_getElem hu, Noted]
    rw [e] at x2
    by_cases q : u < 18
    · rw [if_pos q, l1] at x2; rw [if_pos q]; exact x2
    · rw [if_neg q, l2] at x2; rw [if_neg q]; exact x2
end Threshold.Moulin.Out.L
