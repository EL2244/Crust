import HostLayer.EmptyAskSweep
import HostLayer.PartlessQuietLosses
/-! The empty ask does not sync objM either. -/
namespace LedgerRules.ChainCircuits
open Safe List
section
variable [Stream] {P : Par} {Hs : Hist} {em : Bool} {ac : List Acct}
theorem no_sweepB (hP : P.Ok) (law : Sound symOps P Hs) (pl : PubLaw symOps P Hs) {w : World (nodeB P Hs em Term symOps)} {n : Node (nodeB P Hs em Term symOps)} {S B a m k dk τ}
    (cn : Chain symOps P Hs n.chain n.st) (e : n.chain = replicate k [] ++ [B]) (old : (recent _ n).length ≤ k) (hd : hid P S B a m = true) (t2 : 2 ≤ τ) :
    ¬ Sweeps (symEnv ac [] Term.lt) w n a m dk τ (some []) := by
  simp only [hid, Bool.and_eq_true, all_eq_true, any_eq_true, contains_iff_mem, Bool.not_eq_true', beq_iff_eq, ← Bool.not_eq_true] at hd
  obtain ⟨⟨⟨⟨t, mb⟩, z, mz, zs⟩, pk⟩, q⟩ := hd
  have c := tight_closed (lt := Term.lt) t
  obtain ⟨q0, q⟩ := forall_mem_cons.1 q; obtain ⟨q1, q2⟩ := forall_mem_append.1 q
  rintro ⟨p, pt, d1, p', D, ss, _, _, _, _, u1, u2, u3, -, -, u4, -⟩
  obtain ⟨-, y, pr, ru⟩ := u4 _ rfl
  obtain ⟨all, f, b⟩ := part_built (dk := ()) (low := fun _ => 0) (E := symEnv ac [] Term.lt) hP u1 (forall_mem_singleton.2 pk) (pl' := p') (.inr ⟨[], [0], (u2 :)⟩)
  obtain ⟨y, e2, rfl⟩ := Option.map_eq_some_iff.1 pr
  obtain ⟨an, ws, -, hw, -, -, st⟩ := prove_inv symOps P Hs (k := y.1) (st := y.2) e2
  obtain ⟨A1, A2, A3⟩ := cn.arch
  have lf : (arch symOps P Hs n.chain).leaves = B.leaves :: replicate k [] := A3.trans ((congrArg (leaves symOps P) e).trans (by simp [leaves, Blk.leaves] : leaves symOps P (replicate k [] ++ [B]) = _))
  have l : 0 < ws.length := by have := (b.ok.wits_inv hw).1; have := (b.ok.cells_pos hP).1; omega
  obtain ⟨cl, pv, ex, rows, -, -, -, -, fd, -, ew⟩ := (b.ok.wits_inv hw).2 0 _ (getElem?_eq_getElem l)
  obtain ⟨i, r, rfl⟩ := exists_cons_of_length_pos b.ok.n.2.1
  have sp : i.1.sp = true := by
    have := b.outs.length_eq
    cases v : i.1.sp; simp [v, bOuts, sweepReq] at this; rfl
  obtain ⟨_, my, nt, -⟩ := b.spend (.head _) sp
  cases mem_singleton.1 my
  have mi : i ∈ chunk P (i :: r) 0 := by obtain ⟨j, v⟩ := Nat.exists_eq_add_one.2 hP.C.1; simp [chunk, v]
  have fi := fd i mi
  rw [fnd, if_pos sp, nt] at fi
  obtain ⟨j, -, -, v, ep⟩ := (archOk hP law _).find_eq fi
  rw [lf] at v ep; rw [findIdx_cons, contains_iff_mem.2 mb] at v; cases v
  have kn := runs_can ru (fun x u => by obtain ⟨_, _, rfl⟩ := mem_map.1 (st ▸ u); exact ⟨_, _, rfl⟩) _ _
    (st ▸ mem_map_of_mem ((mem_tabOf symOps P).2 ⟨0, _, getElem?_eq_getElem l, .inl rfl⟩))
  have fin : DQ (· ∉ S) (.tup 0 [dl dLW [], dVW ws[0].1]) → False := fun h => (dq_vw.1 (dq_tup.1 h _ (.tail _ (.head _)))).2.2.1 (mkPos symOps P p'.au i (paOf symOps P _ i))
      (by rw [ew]; exact mem_append_left _ (mem_map_of_mem mi)) z (Eq.subst (motive := (z ∈ ·)) ep.symm (mem_append_left _ mz)) zs
  refine fin fun x u => (built_out t ?_ x).1 (can_iff.1 kn x u)
  refine all_app (all_app (all_app (all_app (all_app nofun (all_app ?_ ?_)) (dq_note.2 ⟨q2 _ (by simp), q2 _ (by simp), q2 _ (by simp)⟩)) (dq_ws.2 fun x u => q2 x (.tail _ (.tail _ (.tail _ u))))) ?_) ?_
  · refine A1 ▸ (archOk hP law _).stR c pl (lf ▸ forall_mem_cons.2 ⟨q0, fun _ u => eq_of_mem_replicate u ▸ c.root _ _ nofun⟩) fun g u => ?_
    replace u : g ∈ acts (views symOps P (replicate k [] ++ [B])) := Eq.subst (motive := fun l => g ∈ acts l) (A2.trans (congrArg (views symOps P) e)) u
    have : g ∈ (B.view symOps P).pairs := by simpa [views, acts, Blk.view] using u
    exact ⟨q1 _ (mem_flatMap.2 ⟨g, this, .head _⟩), q1 _ (mem_flatMap.2 ⟨g, this, .tail _ (.head _)⟩)⟩
  · refine forall_mem_flatMap.2 fun x u => ?_
    have : x ∈ replicate k ([] : Blk Term) := (prefix_of_prefix_length_le (take_prefix _ _) (e ▸ prefix_append ..) (Nat.le_trans old (Nat.le_of_eq length_replicate.symm))).subset u
    cases eq_of_mem_replicate this; exact nofun
  · obtain ⟨x, g, u⟩ := Option.map_eq_some_iff.1 u3
    cases u; cases (Option.ite_none_right_eq_some.1 g).2
    refine (dq_dl (f := fun x : Term × Term => .ws [x.1, x.2])).2 fun x u => ?_
    cases mem_singleton.1 (mem_ite_nil_right.1 (mem_filter.1 u).1).2
    exact dq_ws.2 (forall_mem_cons.2 ⟨fun u => (tight_h t u).1.1 rfl, forall_mem_singleton.2 fun u => (tight_h t u).1.2 rfl⟩)
  · refine forall_mem_flatMap.2 fun x u => forall_mem_map.2 fun _ _ v => ?_
    have : 3 * x < 6 := of_decide_eq_true (all_eq_true.1 t _ v)
    simp at u; omega
end
namespace Late
open Boxed (ord)
variable {P : Par} {Hs : Hist} {mde : Mode}
def beganB (P : Par) (Hs : Hist) : Bool := began P { Fast.coreF symOps P true Hs (Fast.srt symOps) (Fast.Rf symOps P Hs) with ask := fun _ _ _ _ _ _ _ => @noAsk ⟨true⟩ _ } id id
theorem emptyBQ [Flo P Hs] (h : QuietNodeDuties.Owed P Hs) (kp : Hs.kept ≤ 3) (lg : 3 * P.E + 2 < 2 ^ 24)
    (s : beganB P Hs = true) :
    ¬ QuietG (@nodeB ⟨true⟩ P Hs true) mde .sync ∧ ¬ QuietG (@nodeB ⟨true⟩ P Hs true) mde .syncList := by
  letI : Stream := ⟨true⟩
  obtain ⟨law, du, -, pl⟩ := h.law _ ord; have hP := h.ok
  unfold beganB at s; rw [Fast.srt_eq, Fast.Rf_eq _ P Hs law] at s
  replace s : began P (nodeB P Hs true Term symOps) id id = true := s
  simp only [began, Option.any_eq_true, Bool.and_eq_true, any_eq_true, decide_eq_true_eq, beq_iff_eq, contains_iff_mem] at s
  obtain ⟨w0, r0, ⟨⟨f1, f2⟩, t0⟩, n0, h0, ⟨⟨a1, a2⟩, a3⟩, B, mB, y, hy, y1, hd⟩ := s
  have ev : EnvOk _ (Boxed.env Term.lt) := envOk_sym ord
  have go : ∀ j, j ≤ 3 * P.E → ∃ ms w, any ms noisy = false ∧ run (Boxed.env Term.lt) (World.start (nodeB P Hs true Term symOps)) ms = some w ∧ Old mde w [] B y j := fun j => by
    induction j with
    | zero => exact fun _ => ⟨_, w0, rfl, r0, by cases mde <;> assumption, t0, n0, 1, h0, a1, a2, by
        obtain ⟨_, e⟩ := length_eq_one_iff.1 a3; rw [e] at mB ⊢; cases mem_singleton.1 mB; rfl, hy, y1⟩
    | succ j ih =>
      intro l
      obtain ⟨ms, w, qt, r, a⟩ := ih (by omega)
      obtain ⟨t, v, s, a⟩ := old_step (Variants.QuietViewGames.mk_nil (low := fun _ => 0)) rfl (PartlessNodeList.games h mde .survive (by decide) _ _ _ ms w ord r) (by omega) a
      exact ⟨ms ++ [.mine t []], v, q_app qt, run_snoc r s, a⟩
  obtain ⟨ms, w, qt, r, fr, t2, n, t, hn, p, e, ce, hy, yt⟩ := go _ (Nat.le_refl _)
  have i := run_inv r; have pe := P.E_pos; have := hP.lag
  have ln : n.chain.length = 3 * P.E + 1 := (congrArg length ce).trans ((length_append ..).trans (congrArg (· + 1) length_replicate))
  have ep : 0 < tagEpoch _ n := Nat.div_pos (show P.E ≤ n.chain.length - (P.lag + 1) by omega) pe
  have sw := Variants.swept (N := .plain law.toSound (by rw [h.live.vt]; rfl)) Variants.lvN law (du _) ev h.live.n h.live.win ⟨nc_sym _ _, ev.num, hP⟩ i fr
    (subset_append_left _ _) hn hy (subset_append_right _ _)
  have old : (recent _ n).length ≤ 3 * P.E := by
    refine Nat.le_trans (length_take_le ..) ?_
    show n.chain.length - ((n.chain.length - 1) / P.E + 1 - Hs.kept) * P.E ≤ _
    rw [ln, Nat.add_sub_cancel, Nat.mul_div_cancel _ pe]
    have := Nat.mul_le_mul_right P.E (show 1 ≤ 3 + 1 - Hs.kept by omega); omega
  have := empty_lost (q := ([] : List (Nat × Term))) i fr hn p e hy yt ep sw (fun _ _ _ _ _ _ _ => rfl) rfl (by exact congrArg (dl fun j : Nat => (.n j : Doc Term)) mergeSort_nil) (fun _ _ => rfl) rfl
    fun v dk l => no_sweepB hP law.toSound pl (Variants.node_chain Variants.lvN i hn) ce old hd (by omega)
  exact ⟨fun k => Bool.eq_false_iff.1 (k _ _ _ ms w ord qt r) this.1, fun k => Bool.eq_false_iff.1 (k _ _ _ ms w ord qt r) this.2⟩
end Late
end LedgerRules.ChainCircuits
