import LedgerRules.PrivacyOrderOblivious
import LedgerRules.ActiveSlotNames
import LedgerRules.PassiveSimInterface
import LedgerRules.PassiveSimFrame
import LedgerRules.PassiveSimShowMoves
import LedgerRules.PassiveSimAskJobSend
import LedgerRules.PassiveSimPackMoves
import LedgerRules.PassiveSimMining
import LedgerRules.PassiveSimRun
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveWordWorld
import LedgerRules.PassiveUniqueness
import LedgerRules.PassivePlanMoves
import LedgerRules.PassiveJoinPlan
import LedgerRules.PassiveShowBags
import LedgerRules.PassiveShowObjects
import LedgerRules.PassiveShowCover
import LedgerRules.PassiveAssemblyLemmas
import LedgerRules.PassiveAnchorsLemmas
import LedgerRules.DeliveredNoteNamesLemmas
import LedgerRules.ActiveSimInterface
import LedgerRules.ActiveLeakNames
import LedgerRules.ActiveShowCover
import LedgerRules.ActiveViewMatch
import LedgerRules.ActiveSimShowMoves
import LedgerRules.ActiveSimPackMoves
import LedgerRules.ActiveSimBlockStep
import LedgerRules.ActiveSimBlocks
import LedgerRules.ActiveSimInvariant
import LedgerRules.ActiveSimPrefixes
import LedgerRules.ActiveWorldTransfer
import LedgerRules.ActiveAdmissibility
import LedgerRules.ActivePublicWorld
import LedgerRules.ActiveRunsInStep
import LedgerRules.ActivePublicCorrespond
import LedgerRules.ActiveWordMaps
import LedgerRules.ActiveRigidPinning
import LedgerRules.ActiveEntryOwes
/-! Privacy of the design under its leak with an active coalition, on rigid runs that follow the ledger. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.Priv.DeliverySim hiding AncP Apart B0 BE Br BrP Cl Ent Ext FM Fol GotM Keep KeyM Lk NB NL NM NodeOk Obey Obeys One PM PlanM PlanN PlanO Post Pre Prv SM Same SameP Show Sim SimE SimK SimN SimP Uq Wk agree_last anc anc_at anc_eq anc_hgt anc_ht anc_mono anc_rel ar as_eq askD back block_ok body_dr br_of br_same cD capD chg_at cl_filter cl_iff cln cls0 cr_of dev_eq ents_new fair_any fill fm_made fold_nm form_dr from_len got_nil got_nil0 has_plan hkW hon_made hr_of item_eq its_at its_len job_dr keep key_mono key_pk kn_inj kx named nb_of_mem nfok nl_run nl_step nm_kn nm_of nm_x nodes_le note_dp notes_dp ord_ne out_at out_item out_made out_rcm owed_nb pas pasF pasU pas_hk pk_eq planU plan_dr pokU post_agg post_all post_ask post_credit post_job post_join post_mine post_nop post_pack post_plan post_press post_prove post_put post_reveal post_send post_serve post_show post_upd pre_apart pre_nil provable_cap prove_out realN ref_ok run_cons run_of same_iff sc_key set_get shn show_dp sigs_dp simK_frame simP_deliver sim_ind sim_of_post sim_run sim_start slot_at sreq_dr stamp_dp step_keep tau_new tot_eq unseen uq uqU uq_of wire_pt wk_any wk_of wk_ofU x1_eq x_small
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {g : CoreLeakView.Dial}
theorem suf_cls {C} : ∀ (l : List Ev) {x}, rigid C (l ++ x) = true ∧ clean (l ++ x) = true → rigid C x = true ∧ clean x = true
  | [], _, h => h | _ :: l, _, h => suf_cls l ⟨(Bool.and_eq_true_iff.1 h.1).2, (Bool.and_eq_true_iff.1 h.2).2⟩
theorem actv_nd : ∀ {l : List Ev}, PostAnswers.actd g l = true → noDisk l.reverse = true
  | [], _ => rfl
  | e :: l, h => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 h
    have := actv_nd b; rw [noDisk, List.all_reverse] at this ⊢
    refine Bool.and_eq_true_iff.2 ⟨?_, this⟩
    cases e <;> first | rfl | (rename_i x; cases x <;> first | rfl | cases a)
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.zip {α β γ δ} {Q : α → β → Prop} {f : γ → Doc α} {f' : δ → Doc β} : ∀ {l l'}, PR Q (.list (List.map f l)) (.list (List.map f' l')) →
    ∀ y ∈ l.zip l', PR Q (f y.1) (f' y.2)
  | [], _, _ => nofun | _ :: _, _ :: _, .cons a h => List.forall_mem_cons.2 ⟨a, QuadSlotNames.LedgerRules.Criterion.PR.zip h⟩
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.tags {Q lt lt'} : ∀ {l : List (Move (KC P two R lt))} {l' : List (Move (KC P two R lt'))},
    PR Q (.list (l.map Move.input)) (.list (l'.map Move.input)) → l.map (Criterion.mtag · == 5) = l'.map (Criterion.mtag · == 5)
  | [], [], _ => rfl | _ :: _, _ :: _, .cons a h => List.cons_eq_cons.2 ⟨congrArg (· == 5) a.mtagQuad, QuadSlotNames.LedgerRules.Criterion.PR.tags h⟩
theorem dlv_eq (dl : Dl P two) {lt} : ∀ n {ms} {w : World (KC P two R lt)}, ms.length = n → run (symEnv accts roles lt) (World.start _) ms = some w →
    w.ev.map TallyMatch.isD = (ms.map (mtag · == 5)).reverse
  | 0, [], _, _, r => by cases r; rfl
  | n + 1, _, _, l, r => by
    obtain ⟨ms, m, rfl, l1⟩ := snoc_of dl l
    obtain ⟨u, r0, t⟩ := run_split r; obtain ⟨_, t, k⟩ := LedgerRules.run_cons t; cases k
    rw [List.map_append, List.reverse_append, ← dlv_eq dl n l1 r0]
    rcases got_cases m with ⟨_, _, a, _⟩ | ⟨a, _⟩
    · cases m <;> cases a; obtain ⟨_, _, t⟩ := bind_some t; unchg t u; cases t; rfl
    · obtain ⟨_, e, b, c, _⟩ := (PostAnswers.step_ng t).resolve_left fun ⟨_, _, _, q⟩ => a (q ▸ rfl)
      have : TallyMatch.isD e = false := by cases e <;> first | rfl | cases c
      erw [b]; exact List.cons_eq_cons.2 ⟨this.trans (beq_false_of_ne a).symm, rfl⟩
variable (g) in
/-- a play of the class -/
structure Ac (p : KP P two R accts roles) : Prop where
  act : PostAnswers.actd g p.w.ev = true ∧ fair .any p.w = true
  ob : QuadFileSlot.HostPresses.Obeys (symEnv accts roles p.lt) g p.ms
  more : QuadFileSlot.HostPresses.Mores (symEnv accts roles p.lt) g p.ms
  rg : rigid roles p.w.ev = true ∧ clean p.w.ev = true
  rect : PostAnswers.Rect accts p.w.ev
variable {p q : KP P two R accts roles} (D : DialOk g P) (lag : two = true → P.lag = 0)
structure Pre' (g) (p : KP P two R accts roles) (a : List (Move (KC P two R p.lt))) (u : World (KC P two R p.lt)) : Prop where
  run : run (symEnv accts roles p.lt) (World.start _) a = some u
  fol : QuadFileSlot.HostPresses.FolD accts roles g u
  pf : QuadFileSlot.HostPresses.Pf g u p.w
  rg : rigid roles u.ev = true ∧ clean u.ev = true
  hk : u.hkeys <+: p.w.hkeys
  ob : (QuadFileSlot.HostPresses.Obeys (symEnv accts roles p.lt) g a ∧ QuadFileSlot.HostPresses.Mores (symEnv accts roles p.lt) g a) ∧ fair .any u = true
include D
theorem Ac.pre (h : Ac g p) {a b u} (e : p.ms = a ++ b) (r : run (symEnv accts roles p.lt) (World.start _) a = some u) : Pre' g p a u := by
  obtain ⟨_, r', s⟩ := run_split (e ▸ p.ok); cases r.symm.trans r'
  obtain ⟨f, pf⟩ := QuadFileSlot.HostPresses.pf_ofD D h.act (e ▸ h.ob) (e ▸ h.more) r s
  obtain ⟨l, k⟩ := pf.ev
  exact ⟨r, f, pf, suf_cls l (k ▸ h.rg), hk_pre r s, ⟨fun x m y u v z => h.ob x m (List.append y b) u v (e.trans (z ▸ List.append_assoc ..)),
    fun x m y u v z => h.more x m (List.append y b) u v (e.trans (z ▸ List.append_assoc ..))⟩, (QuadFileSlot.HostPresses.backD (run_ok (run_inv r) s).1.le h.act).2⟩
include lag
theorem Pre'.pin {a m u v d} (y : Pre' g p a u) (x : Pre' g p (a ++ [m]) v) (t : step (symEnv accts roles p.lt) u m = some v) (e : v.view = d :: u.view) :
    Pin (· ∈ u.K) d := pin_step ⟨D.ok, D.lay.2.2, lag⟩ p.ord y.run t (actv_nd x.fol.pas) x.rg.1 x.rg.2
  (fun _ _ _ _ a b c d e => (uqU y.fol.sim.p D ⟨_, y.run⟩ (PostAnswers.actd_tape y.fol.pas)).as _ _ _ _ ⟨a, c⟩ ⟨b, d⟩ (.inr e)) e
theorem static_act (a : Ac g p) (b : Ac g q) (l : p.x.map PostAnswers.hbit = q.x.map PostAnswers.hbit → TallyMatch.HK g roles p.x q.x) (e : OEq p.lt q.lt (p.seen 1) (q.seen 1)) :
    ∃ S, BiU S ∧ (∀ y ∈ (p.seen 1).words.zip (q.seen 1).words, C2 S y.1 y.2) ∧ DP (C2 S) (.list (p.w.view.take 1)) (.list (q.w.view.take 1)) := by
  have dl : Dl P two := ⟨D.ok, D.lay.2.2, lag⟩
  obtain ⟨_, uz, oz⟩ := oeq_iff.1 e
  have .cons zi zv := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z (p.seen 1) (q.seen 1) = Z at uz oz zi zv
  rw [List.append_nil, List.append_nil] at zi; rw [List.drop_one, List.drop_one] at zv
  obtain ⟨S, mono, main⟩ := QuadFileSlot.HostPresses.pasD D (a.pre D (List.append_nil _).symm p.ok).fol (b.pre D (List.append_nil _).symm q.ok).fol (l (by
    rw [Play.x, Play.x, List.map_reverse, List.map_reverse,
      hbit_eq dl uz oz p.ord q.ord _ rfl p.ok q.ok ⟨actv_nd a.act.1, a.rg.1⟩ ⟨actv_nd b.act.1, b.rg.1⟩ zi zv])) fun _ => by
      erw [dlv_eq dl _ rfl p.ok, dlv_eq dl _ rfl q.ok, zi.tags]
  have key : ∀ n {ms ms' r r' u u'}, ms.length = n → p.ms = ms ++ r → q.ms = ms' ++ r' → run (symEnv accts roles p.lt) (World.start _) ms = some u →
      run (symEnv accts roles q.lt) (World.start _) ms' = some u' → PR (C2 Z) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) →
      PR (C2 Z) (.list (u.view.tail.map (·.wire p.lt))) (.list (u'.view.tail.map (·.wire q.lt))) →
      BiU (S u.ev u'.ev) ∧ (∀ x y, C2 (S u.ev u'.ev) x y → (acct p x).isSome = (acct q y).isSome) ∧ u.ev.map PostAnswers.hbit = u'.ev.map PostAnswers.hbit ∧
      PR (Both (S u.ev u'.ev) Z) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) ∧
      PR (Both (S u.ev u'.ev) Z) (.list (u.view.tail.map (·.wire p.lt))) (.list (u'.view.tail.map (·.wire q.lt))) ∧
      DP (C2 (S u.ev u'.ev)) (.list (u.view.take 1)) (.list (u'.view.take 1)) ∧
      (PR (C2 Z) (.list (u.view.map (·.wire p.lt))) (.list (u'.view.map (·.wire q.lt))) →
        PR (Both (S u.ev u'.ev) Z) (.list (u.view.map (·.wire p.lt))) (.list (u'.view.map (·.wire q.lt)))) := by
    intro n
    induction n <;> intro ms ms' r r' v v' l e e' s s' zi zv <;> have ln := zi.len <;> rw [List.length_map, List.length_map] at ln <;>
      have x := a.pre D e s <;> have x' := b.pre D e' s'
    · cases List.length_eq_zero_iff.1 (ln.symm.trans l); cases List.length_eq_zero_iff.1 l
      have k := main _ _ x.fol x'.fol x.pf x'.pf
      cases s; cases s'
      replace k := k rfl (fun _ _ _ => nofun) fun _ _ _ q => nomatch List.mem_of_getElem? q
      exact ⟨k.1, k.2.1 a.rect b.rect, rfl, .nil, .nil, .nil, fun _ => .nil⟩
    rename_i n ih
    obtain ⟨ms', m', rfl, l2⟩ := snoc_of dl (ln.symm.trans l); obtain ⟨ms, m, rfl, l1⟩ := snoc_of dl l
    obtain ⟨u, r0, t1⟩ := run_split s; obtain ⟨u', r0', t1'⟩ := run_split s'
    obtain ⟨_, t, k⟩ := LedgerRules.run_cons t1; cases k; obtain ⟨_, t', k⟩ := LedgerRules.run_cons t1'; cases k
    rw [List.append_assoc] at e e'
    have y := a.pre D e r0; have y' := b.pre D e' r0'
    obtain ⟨ev, d, e1, e2, cs⟩ := (step_nx (run_inv r0) t).cs; obtain ⟨ev', d', e1', e2', cs'⟩ := (step_nx (run_inv r0') t').cs
    have t2 : v.view.tail = u.view := congrArg List.tail e2
    have t2' : v'.view.tail = u'.view := congrArg List.tail e2'
    rw [t2, t2'] at zv ⊢; rw [List.map_append, List.map_append] at zi
    obtain ⟨-, ac, hb, ti, -, -, tv⟩ := ih l1 e e' r0 r0' zi.init zv.tail
    have mo := mono _ _ _ _ y.fol y'.fol (QuadFileSlot.HostPresses.pf_ofD D ⟨x.fol.pas, x.ob.2⟩ x.ob.1.1 x.ob.1.2 r0 t1).2
      (QuadFileSlot.HostPresses.pf_ofD D ⟨x'.fol.pas, x'.ob.2⟩ x'.ob.1.1 x'.ob.1.2 r0' t1').2
    replace ti := ti.mono (R' := C2 _) fun _ _ _ _ => .base; replace tv := (tv zv).mono (R' := C2 _) fun _ _ _ _ => .base
    generalize S u.ev u'.ev = S0 at ac ti tv mo
    have ut : BiU (Both S0 Z) := uz.mono fun _ _ => (·.2)
    have ot : OrdPair p.lt q.lt (C2 (Both S0 Z)) := fun _ _ _ _ i j => oz _ _ _ _ i.both.2 j.both.2
    have st := (both D.ok.on dl.vt ut ot p.ord q.ord _ l1 r0 r0' (actv_nd y.fol.pas) (actv_nd y'.fol.pas) ti tv.tail).2.2.2 tv
    have pi : PR (C2 (Both S0 Z)) m.input m'.input := zi.last.mono fun a q b _ z => by
      obtain ⟨c, k⟩ := (der_of_known (can_iff.1 (input_can t) a q)).lift fun a m => let ⟨b, _, k⟩ := st.tw.word m; ⟨b, k⟩
      exact (uz _ _ _ _ k.both.2 z).1 rfl ▸ k
    have ti' : PR (C2 (Both S0 Z)) (.list ((ms ++ [m]).map Move.input)) (.list ((ms' ++ [m']).map Move.input)) := by
      rw [List.map_append, List.map_append]; exact PR.app (.cons pi .nil) ti
    obtain ⟨wk, ⟨lv, lv'⟩, -⟩ := both D.ok.on dl.vt ut ot p.ord q.ord _ l s s' (actv_nd x.fol.pas) (actv_nd x'.fol.pas) ti' (t2 ▸ t2' ▸ tv)
    obtain ⟨hz, h1, h2, -⟩ := wk.hk fun y k z j => by
      have := ac _ _ ((pr_iff.1 (ti'.zip y k)).2 z j).both.1
      rw [← Option.not_isSome, ← Option.not_isSome]; exact congrArg (!·) this
    have up : ∀ a b, C2 (Both S0 Z) a b → C2 (S v.ev v'.ev) a b := fun _ _ k => k.both.1.mono fun _ _ z => .base (mo _ _ z)
    have up2 : ∀ {d d'}, PR (C2 (Both S0 Z)) d d' → PR (Both (S v.ev v'.ev) Z) d d' := fun k => k.mono fun _ _ _ _ z => ⟨up _ _ z, z.both.2⟩
    obtain ⟨us, ac', k⟩ := main _ _ x.fol x'.fol x.pf x'.pf ((one s).len.1.trans (lv.trans (lv'.symm.trans (one s').len.1.symm))) (fun i a b j j' f f' => by
      have c := (pre_get x.hk (List.getElem?_eq_getElem j)).symm.trans f; have c' := (pre_get x'.hk (List.getElem?_eq_getElem j')).symm.trans f'
      rw [← List.getElem?_eq_getElem] at c c'
      erw [h1, List.getElem?_map] at c; erw [h2, List.getElem?_map] at c'
      obtain ⟨z, k, rfl⟩ := Option.map_eq_some_iff.1 c
      rw [k] at c'; cases c'; exact up _ _ z.2) fun i a b f f' => by
      have := (wk.got.get .nil i).1
      erw [List.getElem?_map, List.getElem?_map, f, f'] at this
      have .cons _ (.cons _ (.cons (.w c) (.cons (.w c') _))) := this
      exact ⟨up _ _ c, up _ _ c'⟩
    have nd : ∀ {lt} {v : World (KC P two R lt)} {e l}, v.ev = e :: l → PostAnswers.actd g v.ev = true → ∀ p k, e ≠ .reveal (.disk p k) := fun a b =>
      nd_head a (actv_nd b)
    have hb1 := st.hbit dl cs cs' pi (nd e1 x.fol.pas) (nd e1' x'.fol.pas) y.rg.1 y'.rg.1
    have hb' : v.ev.map PostAnswers.hbit = v'.ev.map PostAnswers.hbit := by erw [e1, e1']; exact List.cons_eq_cons.2 ⟨hb1, hb⟩
    obtain ⟨z, o, ez⟩ := echo_ev g (CoreLeakView.run g u.ev.reverse) ev; obtain ⟨z', o', ez'⟩ := echo_ev g (CoreLeakView.run g u'.ev.reverse) ev'
    have en := (k hb').2
    unfold QuadFileSlot.HostPresses.zv at en; erw [DeliverySim.QuadFileSlot.run_cons e1, DeliverySim.QuadFileSlot.run_cons e1', o, o', e2, e2'] at en
    have .cons en _ := en
    have dp := en.2 _ (fun _ _ => id) (st.hos dl cs cs' pi (nd e1 x.fol.pas) (nd e1' x'.fol.pas) us up hb1 e1 (step_ok (run_inv r0') t').le (one s')
      (heights D.ok r0) ez ez')
    refine ⟨us, ac' a.rect b.rect, hb', up2 ti', up2 tv, by erw [e2, e2']; exact .cons dp .nil, fun zz => ?_⟩
    erw [e2, e2'] at zz ⊢
    have .cons zd _ := zz
    exact .cons ((y.pin D lag x t e2).both us uz (fun a m => let ⟨b, _, k⟩ := st.tw.word m; ⟨b, up _ _ k, k.both.2⟩) dp.dl zd) (up2 tv)
  obtain ⟨u, -, -, i, v, d, -⟩ := key _ rfl (List.append_nil _).symm (List.append_nil _).symm p.ok q.ok zi zv
  refine ⟨_, u, (pr_iff.1 (PR.mono (R := Both _ Z) (.cons ?_ ?_) fun _ _ _ _ => (·.1))).2, d⟩
  · rw [List.append_nil, List.append_nil]; exact i
  · rw [List.drop_one, List.drop_one]; exact v
end LedgerRules.Criterion.ActiveSlot
