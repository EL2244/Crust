import LedgerRules.ProfileBoxPrune
/-! Profile W with the full job meets the soft game delegAll. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.Variants.WideSignerGames
open Safe List
open Safe.X (coreX extW)
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {low : W → U} {Q : W → Prop} {E : Env W} {mde : Mode} {full ride : Bool}
/-- with L's witnesses in the job a prover makes the whole version -/
theorem no_delegAll {w : World (cW o P Hs low true ride)} {Gh} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok)
    (law : Sound o P Hs) (ek : EnvOk o E) (i : Inv E w Gh) (cl : Clean Q w) (tmp : Tmp E w (lvW true ride)) :
    win mde E w .delegAll = false := win_false fun _ n hn => by
  refine any_eq_false.2 fun ⟨x, r⟩ m => ?_
  have h := mem_planL.1 m
  have gp : DQ Q (dPlan x.plan) := (cl.plan h).plan
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', not_and, not_or, Bool.not_eq_false, Bool.not_eq_true]
  have lq := fun {K} s => linksQ (P := P) (k.cl K) vp (k.dq gp s)
  refine fun tx => ⟨can_dq.2 (dq_cons.2 ⟨jobQ (low := low) (ss := []) (k.cl _) pl vp
    (k.dq gp fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q))) fun j q => ?_,
    extraQ (lq fun _ q => mem_append_left _ (mem_append_left _ (mem_append_left _ q)))⟩), ?_⟩
  · obtain ⟨y, my, rfl⟩ := plan_key i h q
    exact k.mem _ _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨y, my, .tail _ (.head _)⟩))) (k.keys _ _).2.2.1
  · refine (Option.any_eq_false _ _).2 fun z e0 => any_eq_false.2 fun s ms => ?_
    obtain ⟨_, e1, rfl⟩ := Option.map_eq_some_iff.1 e0
    obtain ⟨y, e, rfl⟩ := Option.map_eq_some_iff.1 e1
    obtain ⟨an, ws, ea, hw, _, st⟩ := prove_mem (k := y.1) (st := y.2) e
    rcases mem_append.1 ms with ms | ms; rotate_left
    · obtain ⟨_, m1, q⟩ := mem_flatMap.1 ms
      obtain ⟨u, m2, rfl⟩ := mem_map.1 m1
      obtain ⟨_, _, _, _, _, _, all, f, B⟩ := plan_built (lvW true ride) hP i h
      obtain ⟨_, _, _, po⟩ := i.plan r x h
      obtain ⟨_, Dp, pr, _⟩ := po.press _ (plan_txid (lvW true ride) i h tx.2)
      obtain ⟨ss, dv, sg⟩ := pressed (lvW true ride) hP ek B pr.party
      cases dv.symm.trans pr.sign
      have nh : ∀ {v m}, (∀ a ∈ E.accts, vkOf (cW o P Hs low true ride) E a ≠ v) → sigOk E w (x.sigs ++ []) (v, m) = true := fun g =>
        Bool.or_eq_true_iff.2 (.inr (by
          simp only [honestKey, Bool.not_eq_true', any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]; exact fun a m _ => g a m))
      obtain ⟨a, b, c⟩ := links_ok hP B.ok (ok := sigOk E w (x.sigs ++ [])) ((Decidable.em (x.req.ins = [])).elim
        (fun q => nh fun a m => (tmp r x h a m).1 q) fun q => Bool.or_eq_true_iff.2 (.inl (contains_iff_mem.2 (mem_append_left _ (sg q)))))
        (fun v m _ => nh fun a q e => (tmp r x h a q).2 (e ▸ m)) u m2
      have g := fun K s => dq_cons.1 (dq_dl.1 (k.dq (K := K) (extraQ (full := true) (linksQ k.good vp gp)) s) u m2)
      rcases q with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
      · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨[], if_pos ?_, rfl⟩⟩
        · have := g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))
          exact dq_tup.2 (by simp [this.1, dq_ws.1 this.2])
        · cases d : u.2.1.hd <;> simp [a, d]; rw [b d]
      · refine .inr ⟨can_gen fun K hK => ?_, (Option.any_eq_true _ _).2 ⟨_, if_pos (beq_self_eq_true _), (Bool.and_true _).trans c⟩⟩
        have := g K fun _ q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_right _ q))
        have th := dq_ws.1 this.2 _ (.head _)
        refine dq_tup.2 (forall_mem_cons.2 ⟨dq_w.2 ?_, forall_mem_singleton.2 (dq_w.2 th)⟩)
        obtain ⟨_, _, rfl⟩ := mem_map.1 m2
        dsimp only; split
        · exact dq_ws.1 (dq_list.1 this.1 _ (.head _)) _ (.head _)
        · exact (k.cl K).H _ _ (forall_mem_singleton.2 ((k.cl K).H _ _ (forall_mem_singleton.2 th)))
      · exact .inl rfl
    obtain ⟨s, m1, rfl⟩ := mem_map.1 ms
    obtain ⟨v, mv, j, r, mo, rfl | rfl⟩ := st s (mem_filter.1 m1).1; rotate_left; · cases (mem_filter.1 m1).2
    simp only [stepW, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, Bool.and_eq_true]
    · refine .inr ⟨can_gen fun K hK => dq_tup.2 (forall_mem_singleton.2 ?_), (Option.any_eq_true _ _).2 ⟨[], R_vnil r, rfl⟩⟩
      have c := k.cl K
      have a := archQ (o := o) (P := P) (Hs := Hs) fun b m => blkS_K (Hs := Hs) (low := low) (k.dq (K := K) (cl.node hn b m) fun x q =>
        hK ▸ mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨b, m, q⟩)))
      have jb := k.dq (K := K) (jobQ (low := low) (ss := []) (ks := ksOf o E x.p) (ch := n.chain) (f := x.req.cap) (d := 0) k.good pl vp gp fun j _ => (k.keys x.p j).2.2.1)
        fun x q => hK ▸ mem_append_left _ (mem_append_left _ (mem_append_left _ q))
      exact vwQ c pl vp hw mv ((dq_job c).1 (dq_dl.1 jb (.own (.v _) (.v [] v.1)) (by erw [e]; exact mo))).2 ((archOk hP law _).ancQ c pl a.1 a.2 _ _ ea)
        (fun _ _ _ f => (archOk hP law _).findQ c a.1 f) fun q b => pl.build c (a.2.take _) (fun p m _ => q p m) b
theorem meets_delegAll {two R} (hP : P.Ok) (nv : P.vt = .empty) (hl : two = true → P.lag = 0) : LedgerRules.Solo (designW P two R true) mde .delegAll :=
  fun lt a b _ _ t r => have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have S := hGap_sound _ two hP R (ord_of ev.ord) ev.num hl
  no_delegAll knows_sym (hGap_pub two R) (virtPub_empty nv) hP S ev (run_inv r) (run_wf knows_sym (hGap_pub two R) (virtPub_empty nv) hP S r)
    (tmp_sym _ hP (run_inv r))
end LedgerRules.ChainCircuits.Variants.WideSignerGames
#print axioms LedgerRules.ChainCircuits.Variants.WideSignerGames.meets_delegAll
