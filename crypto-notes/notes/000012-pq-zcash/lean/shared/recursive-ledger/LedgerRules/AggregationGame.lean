import LedgerRules.SafeTry
/-! Game agg with its size clause as a parameter sl (tied to GameWin by agg_eq). sl = true: every clause but size. -/
set_option linter.unusedSectionVars false
namespace LedgerRules
variable {W : Type} [DecidableEq W] {c : Core W} (sl : c.Pack → List (Doc W) → Bool) (mde : Mode) (E : Env W) (w : World c)
def aggOkG (t u v dp : Nat) : Bool :=
  let k := w.packs.length
  let t' := w.nodes.length
  (run E w [.agg 0 t (.lift dp) [u], .agg 0 t (.lift dp) [v], .agg 0 t .merge [k, k + 1], .agg 0 t .cut [k + 2, k + 1],
      .mine t [v], .agg 0 t' .cut [k + 2, k + 1]]).any fun w' =>
    let all := bodies w' (k + 2)
    same all (bodies w u ++ bodies w v) && same (bodies w' (k + 3)) (bodies w u) &&
    ((w'.pack? (k + 2)).any fun m => sl m.pack all) &&
    ((tryMine E w' t [k + 2]).any fun b => b.chain.head?.any fun x => same ((c.txs x).map c.docTx) all) &&
    (tryMine E w' t [k + 3]).isSome && ((tryMine E w' t' [u]).isNone || (same (bodies w' (k + 4)) (bodies w u) && (tryMine E w' t' [k + 4]).isSome))
def winAgg (t : Nat) (n : Node c) : Bool := w.packL.any fun (k, u) => w.packL.any fun (k', v) => u != v && k.hon && k'.hon &&
      let ep (i : Nat) := (w.nodes[i]?).map (tagEpoch c)
      apart E w t u v && ((tryMine E w t [u, v]).isNone || (k'.anchor :: k.was ++ k'.was).all (ep · == ep k.anchor) &&
        (n.path.findIdx? fun i => ep i == ep k.anchor).any fun dp => !aggOkG sl E w t u v dp)
def wonAgg : Bool := fair mde w && w.nodes.zipIdx.any fun (n, t) => winAgg sl E w t n
theorem agg_eq : win mde E w .agg = wonAgg (fun k => slim (c := c) E (c.docPack k)) mde E w := rfl
variable {sl mde E w} {G : Ghost c}
theorem aggOkG_of (i : Inv E w G) {t u v dp : Nat} {n n' ku kv k1 k2 k3 k4 tb3 st3 tb4 st4 tbv stv} (hn : w.nodes[t]? = some n)
    (hu : w.pack? u = some ku) (hv : w.pack? v = some kv) (ou : ku.hon = true) (ov : kv.hon = true)
    (a1 : Aggs E w t n (.lift dp) [ku] w.t k1) (a2 : Aggs E w t n (.lift dp) [kv] (w.t + 1) k2)
    (a3 : Aggs E w t n .merge [k1, k2] (w.t + 2) k3) (a4 : Aggs E w t n .cut [k3, k2] (w.t + 3) k4)
    (s3 : same ((c.packTxs k3.pack).map c.docTx) ((c.packTxs ku.pack).map c.docTx ++ (c.packTxs kv.pack).map c.docTx) = true)
    (s4 : same ((c.packTxs k4.pack).map c.docTx) ((c.packTxs ku.pack).map c.docTx) = true)
    (sz : sl k3.pack ((c.packTxs k3.pack).map c.docTx) = true)
    (f3 : Fits E w n (c.mkBlk n.chain [k3.pack]) k3.tab tb3 st3 (c.claims k3.pack).2 k3.oks)
    (sb : same ((c.txs (c.mkBlk n.chain [k3.pack])).map c.docTx) ((c.packTxs k3.pack).map c.docTx) = true)
    (f4 : Fits E w n (c.mkBlk n.chain [k4.pack]) k4.tab tb4 st4 (c.claims k4.pack).2 k4.oks)
    (fv : Fits E w n (c.mkBlk n.chain [kv.pack]) kv.tab tbv stv (c.claims kv.pack).2 kv.oks)
    (e' : n' = child w n (linkOn w n (c.mkBlk n.chain [kv.pack]) tbv) stv)
    (a5 : ∀ tb st, Fits E w n' (c.mkBlk n'.chain [ku.pack]) ku.tab tb st (c.claims ku.pack).2 ku.oks → ∃ k5 tb5 st5,
      Aggs E w w.nodes.length n' .cut [k3, k2] (w.t + 5) k5 ∧
      same ((c.packTxs k5.pack).map c.docTx) ((c.packTxs ku.pack).map c.docTx) = true ∧
      Fits E w n' (c.mkBlk n'.chain [k5.pack]) k5.tab tb5 st5 (c.claims k5.pack).2 k5.oks) : aggOkG sl E w t u v dp = true := by
  have h0 : Added w w 0 [] [] := ⟨rfl, (List.append_nil _).symm, rfl, rfl, rfl, rfl, rfl, (List.append_nil _).symm⟩
  have hon : ∀ {j k}, w.pack? j = some k → k.hon = true → ∀ x ∈ [j], x ∉ w.taint := fun a b x hx t => by
    cases List.mem_singleton.1 hx; exact nomatch b.symm.trans ((i.taint _ t).2 _ a)
  have new : ∀ a b, ∀ x ∈ [w.packs.length + a, w.packs.length + b], x ∉ w.taint := fun a b x hx t => by
    have := (i.taint x t).1; simp at hx; omega
  obtain ⟨v1, _, e1, h1, q⟩ := h0.agg (E := E) (ks := [ku]) t (.lift dp) [u] hn (hon hu ou) (by simp [hu])
  cases q _ a1
  obtain ⟨v2, _, e2, h2, q⟩ := h1.agg (E := E) (ks := [kv]) t (.lift dp) [v] (h1.node hn) (hon hv ov) (by simp [h1.old hv])
  cases q _ a2
  obtain ⟨v3, _, e3, h3, q⟩ := h2.agg (E := E) (ks := [k1, k2]) t .merge [w.packs.length, w.packs.length + 1] (h2.node hn)
    (new 0 1) (by simp [show v2.pack? w.packs.length = _ from h2.new 0, h2.new 1])
  cases q _ a3
  obtain ⟨v4, _, e4, h4, q⟩ := h3.agg (E := E) (ks := [k3, k2]) t .cut [w.packs.length + 2, w.packs.length + 1] (h3.node hn)
    (new 2 1) (by simp [h3.new])
  cases q _ a4
  obtain ⟨v5, e5, h5⟩ := h4.mine hn hv fv
  rw [← e'] at h5
  obtain ⟨v6, o, e6, h6, q⟩ := h5.agg (E := E) (ks := [k3, k2]) (n := n') w.nodes.length .cut
    [w.packs.length + 2, w.packs.length + 1] (by simp [h5.nodes]) (new 2 1) (by simp [h5.new])
  have n6 : v6.nodes[w.nodes.length]? = some n' := by simp [h6.nodes]
  have p3 : v6.pack? (w.packs.length + 2) = some k3 := h6.new 2
  have p4 : v6.pack? (w.packs.length + 3) = some k4 := h6.new 3
  have m3 := tryMine_one.2 ⟨n, k3, tb3, st3, h6.node hn, p3, h6.fits.2 f3, rfl⟩
  have m4 := tryMine_one.2 ⟨n, k4, tb4, st4, h6.node hn, p4, h6.fits.2 f4, rfl⟩
  simp only [aggOkG, run, List.foldlM_cons, List.foldlM_nil, e1, e2, e3, e4, e5, e6, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.any_some, bodies, p3, p4, hu, hv, m3, m4, Option.map_some, Option.getD_some, s3, s4, child,
    linkOn, List.head?_cons, sb, sz, decide_true, Option.isSome_some, Bool.true_and]
  cases m : tryMine E v6 w.nodes.length [u] with
  | none => rfl
  | some b =>
    obtain ⟨_, _, tb, st, x, y, f, _⟩ := tryMine_one.1 m
    cases n6.symm.trans x; cases (h6.old hu).symm.trans y
    obtain ⟨k5, tb5, st5, a, s5, f5⟩ := a5 tb st (h6.fits.1 f)
    cases q _ a
    have p5 : v6.pack? (w.packs.length + 4) = some k5 := h6.new 4
    simp [p5, s5, tryMine_one.2 ⟨n', k5, tb5, st5, n6, p5, h6.fits.2 f5, rfl⟩]

theorem aggG_read (i : Inv E w G) {t : Nat} {n} (hn : w.nodes[t]? = some n) (h : winAgg sl E w t n = true) :
    ∃ u v ku kv tu tv su sv, w.pack? u = some ku ∧ w.pack? v = some kv ∧ u ≠ v ∧ ku.hon = true ∧ kv.hon = true ∧
      Apart E w n ku kv tu tv su sv ∧ (tryMine E w t [u, v] = none ∨
        (∀ j ∈ kv.anchor :: ku.was ++ kv.was, tagAt w j = tagAt w ku.anchor) ∧
        ∃ dp, n.path.findIdx? (fun j => tagAt w j == tagAt w ku.anchor) = some dp ∧ aggOkG sl E w t u v dp = false) := by
  simp only [winAgg, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, List.all_eq_true,
    bne_iff_ne, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
  obtain ⟨⟨ku, u⟩, a, ⟨kv, v⟩, b, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
  obtain ⟨tu, tv, su, sv, ap⟩ := apart_read i hn (mem_packL.1 a) (mem_packL.1 b) h4
  exact ⟨u, v, ku, kv, tu, tv, su, sv, mem_packL.1 a, mem_packL.1 b, h1, h2, h3, ap, h5⟩

end LedgerRules
