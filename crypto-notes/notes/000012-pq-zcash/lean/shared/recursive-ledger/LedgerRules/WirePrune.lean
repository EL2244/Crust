import LedgerRules.WireDelegOrder
import LedgerRules.PruneSizes
import LedgerRules.LikeHonestPacks
/-! The recursive design in wire order: game prune. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants
open Safe List
open Safe.X (Ext coreX extS)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode}
  {w : World (cS o P Hs low)} {G : Ghost (cS o P Hs low)}
theorem pack_bodyS (i : Inv E w G) {k r x} (m : some k ∈ w.packs) (a : k.plan = some r) (h : w.plan? r = some x) :
    x.txid.isSome = true ∧ ∃ ch n an ws fee, (arch o P Hs ch).ancs[n]? = some an ∧
      x.plan.wits o P (nkOf o E x.p) an ((arch o P Hs ch).find o P n) (Hs.build o ((arch o P Hs ch).views.take n)) [] = some ws ∧
      k.pack = [(x.plan.body o P Hs (P.x an.n) fee ws, an.n, an.word o P)] := by
  obtain ⟨x', n, dk, fee, dp, t, st, dk', hs, e, tx, _, _, _, pr, _⟩ := (i.pack k m).made r a
  cases h.symm.trans e
  obtain ⟨y, pr, q⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨an, ws, a1, a2, _, a3, _⟩ := prove_inv o P Hs (k := y.1) (st := y.2) pr
  exact ⟨tx, _, _, an, ws, fee, a1, a2, (congrArg Prod.fst q).symm.trans a3⟩
theorem plan_slim (L : Lv (extS o P Hs low (arch o P Hs))) (hP : P.Ok) (i : Inv E w G) (ix : ∀ a ∈ E.accts, a.2 < 2 ^ 256) {r x} (h : w.plan? r = some x) :
    Slim x.plan (x.req.ins.length + x.req.outs.length) := by
  obtain ⟨b, mb, _, k⟩ := i.plan r x h
  obtain ⟨n, dk, dk', hn, fu, pt⟩ := (i.born b mb).made
  obtain ⟨d, a, c, _, jn⟩ := part_inv (low := low) (dk := ()) pt
  have ix := fun y m => ix _ (funded_pk L hP i fu y m).1
  rw [k.same.2.2.1]
  cases cl : x.closed
  · rw [k.opn cl]; exact close_slim a ix c
  · obtain ⟨_, _, _, j, _⟩ := k.join cl
    have j := (jn _ _).symm.trans j
    split at j
    · obtain ⟨_, c', e⟩ := Option.map_eq_some_iff.1 j; exact e ▸ (close_slim a ix c').shut
    · cases j
theorem plan_sigs (i : Inv E w G) {r x} (h : w.plan? r = some x) : x.sigs.length ≤ 1 := by
  obtain ⟨b, _, _, k⟩ := i.plan r x h
  cases e : x.txid with
  | none => simp [k.idle e]
  | some id =>
    obtain ⟨_, D, pr, _⟩ := k.press id e
    obtain ⟨y, s, q⟩ := Option.map_eq_some_iff.1 pr.sign
    have s : sign o P box (fun _ => SReq.plain) (E.seed x.p) x.plan.q = some y := s
    unfold sign at s; split at s <;> cases s
    rw [← show _ = x.sigs from congrArg Prod.snd q]
    refine Nat.le_trans (length_filter_le ..) ?_
    split <;> simp
theorem sum_mono {α} {f g : α → Nat} (h : ∀ a, f a ≤ g a) (l : List α) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with | nil => simp | cons a _ ih => exact Nat.add_le_add (h a) ih
theorem size_blkS (b : Blk W) : (dl dPack b).size ≤ ((cS o P Hs low).docBlk b).size := by
  have p : ∀ k : Pack W, (dPack k).size ≤ (dPackS o P k).size := fun k =>
    Nat.le_trans (Nat.le_of_eq (size_dl dEnt k)) (Nat.le_trans (sum_mono (fun y => by simp only [Doc.size]; omega) k)
      (Nat.le_of_eq (size_dl (fun y => .cons (.w (y.1.m o P)) (dEnt y)) k).symm))
  exact Nat.le_trans (Nat.le_of_eq (size_dl ..)) (Nat.le_trans (sum_mono (fun k => by have := p k; omega) b)
    (Nat.le_of_eq (size_dl (dPackS o P) b).symm))
theorem packS_le (hP : P.Ok) {ks nk x q ck} {p : Plan W} {all f rg} (b : Built o P box ks nk x q ck p all f rg) {an find hist sig ws e fee n a}
    (hw : p.wits o P nk an find hist sig = some ws) (l : n < 2 ^ 64) :
    (dPackS o P [(p.body o P Hs e fee ws, n, a)]).size ≤ 4 * P.dH + 16 + 8 * (1 + q.ins.length + q.outs.length + q.memo.length) := by
  have s1 := (size_dBody (p.body o P Hs e fee ws)).2
  have s2 := size_hd b.ok.memo.2
  rw [b.ok.pairs hP hw, body_hd, length_map] at s1; rw [b.ok.lenAs, b.ok.len, b.hd.2.1] at s2
  have := (cells_le hP.C.1 all.length).1; have := b.size.1
  show max 1 (max 1 1 + (dEnt _).size) + 0 ≤ _
  rw [dEnt]; sz; rw [size_nat l]; omega
theorem mk_one (ch) (k : Pack W) : (cS o P Hs low).mkBlk ch [k] = [k] := mergeSort_singleton _
theorem mk_nil (ch) : (cS o P Hs low).mkBlk ch [] = [] := mergeSort_nil
theorem no_prune (L : Lv (extS o P Hs low (arch o P Hs))) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (i : Inv E w G)
    (kn : ∀ k, some k ∈ w.packs → ∀ x ∈ (dPackS o P k.pack).words, ∀ K, x ∈ K → E.knows K x = true) :
    win mde E w .prune = false := win_false fun t n hn => by
  have c : Chain o P Hs n.chain n.st := node_chain L i hn
  rw [Bool.eq_false_iff]
  simp only [winAt, mk_nil, ne_eq, Bool.or_eq_true, any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rintro (((((h | h) | h) | h) | ⟨⟨_, ix⟩, ⟨x, r⟩, m, h⟩) | ⟨⟨k, v⟩, m, (⟨x, e, _, h⟩ | h) | h⟩)
  · have := Nat.le_mul_of_pos_right (4 * P.dH + 16) (show 0 < 1 + n.chain.length.log2 by omega)
    exact absurd (Nat.le_trans (size_state hP law d c) (Nat.add_le_add_right this _)) (Nat.not_le.2 h.2)
  · cases h
  · cases h
  · have g := Nat.le_trans (wt_ge (o := o) (P := P) n.chain).2.2 (sum_mono (fun b => Nat.add_le_add_left (size_blkS (o := o) (P := P) (Hs := Hs) (low := low) b) 1) _)
    exact absurd (Nat.le_trans (size_store law d c) (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.le_add_left_of_le g))) (Nat.not_le.2 h)
  · have e := mem_planL.1 m
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rcases h with ⟨y, _, h⟩ | ⟨_, h | ⟨y, my, h⟩⟩
    · exact absurd (size_note y ▸ h : 4 > 16) (by decide)
    · exact Nat.not_le.2 h (Nat.max_le.2 ⟨b.made_le hP, Nat.le_trans (plan_sigs i e) (by omega)⟩)
    · exact Nat.not_le.2 h (b.plan_le hP (plan_slim L hP i (fun a m => Nat.lt_trans (of_decide_eq_true (all_eq_true.1 ix a m)) (by decide)) e) y my)
  · obtain ⟨r, a, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨_, ch, j, an, ws, fee, ha, hw, q⟩ := pack_bodyS i (pack?_mem (mem_packL.1 m)) a e
    obtain ⟨_, _, _, _, _, _, all, f, b⟩ := plan_built L hP i e
    rw [q] at h; exact Nat.not_le.2 h (packS_le hP b hw (arch_n hP law.toSound ha))
  · erw [mk_one] at h
    have h : max 1 (dPackS o P k.pack).size + 0 > 64 + 2 * (dPackS o P k.pack).size := h
    omega
  · erw [mk_one] at h
    refine Bool.eq_false_iff.1 h (all_eq_true.2 fun y my => ?_)
    have my : y ∈ (dPackS o P k.pack).words := by simpa using (show y ∈ (dPackS o P k.pack).words ++ [] from my)
    exact kn k (pack?_mem (mem_packL.1 m)) y my _ (mem_append_right _ my)
theorem run_prune (L : Lv (extS o P Hs low (arch o P Hs))) (hP : P.Ok) (law : Law o P Hs) (d : DeclP law) (pl : PubLaw o P Hs) (vp : VirtPub o P) (k : Knows o E Q)
    {ms} (r : LedgerRules.run E (World.start (cS o P Hs low)) ms = some w) : win mde E w .prune = false :=
  no_prune L hP law d (run_inv r) fun y m x mx K mk => k.mem K x mk (((run_wf k pl vp hP law.toSound r).packs y m).1 x mx)
end LedgerRules.ChainCircuits.Variants
