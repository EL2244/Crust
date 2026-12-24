import LedgerRules.PrefixSimulation
import LedgerRules.PassiveAnchors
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
/-! What the coalition's part of an entry owes (Hos), from two worlds in step. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion.ActiveSlot
open LedgerRules.BuiltQuadSlot _root_.QuadSlotNames _root_.QuadSlotNames.LedgerRules.Criterion
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.Priv.DeliverySim hiding AncP Apart B0 BE Br BrP Cl Ent Ext FM Fol GotM Keep KeyM Lk NB NL NM NodeOk Obey Obeys One PM PlanM PlanN PlanO Post Pre Prv SM Same SameP Show Sim SimE SimK SimN SimP Uq Wk agree_last anc anc_at anc_eq anc_hgt anc_ht anc_mono anc_rel ar as_eq askD back block_ok body_dr br_of br_same cD capD chg_at cl_filter cl_iff cln cls0 cr_of dev_eq ents_new fair_any fill fm_made fold_nm form_dr from_len got_nil got_nil0 has_plan hkW hon_made hr_of item_eq its_at its_len job_dr keep key_mono key_pk kn_inj kx named nb_of_mem nfok nl_run nl_step nm_kn nm_of nm_x nodes_le note_dp notes_dp ord_ne out_at out_item out_made out_rcm owed_nb pas pasF pasU pas_hk pk_eq planU plan_dr pokU post_agg post_all post_ask post_credit post_job post_join post_mine post_nop post_pack post_plan post_press post_prove post_put post_reveal post_send post_serve post_show post_upd pre_apart pre_nil provable_cap prove_out realN ref_ok run_cons run_of same_iff sc_key set_get shn show_dp sigs_dp simK_frame simP_deliver sim_ind sim_of_post sim_run sim_start slot_at sreq_dr stamp_dp step_keep tau_new tot_eq unseen uq uqU uq_of wire_pt wk_any wk_of wk_ofU x1_eq x_small
def zOf : Ev → AllowedLeakage.LEv
  | .pressX _ => .oracle 0 | .absorb _ _ _ false | .reveal (.disk ..) => .own 1 | .offer .. => .both (.send [] default) (.held [])
  | .block _ _ _ _ _ false _ => .both (.own 2) .hid | _ => .hid
theorem echo_ev (g : CoreLeakView.Dial) (s : CoreLeakView.S) (e : Ev) : ∃ z, (CoreLeakView.lowerEv g s e).t.out = z :: s.t.out ∧ ∀ d, PostAnswers.echo z d = PostAnswers.echo (zOf e) d := by
  have q : ∀ (u : CoreLeakView.S) k x no a b, u.t.out = s.t.out → (∀ d, PostAnswers.echo x d = .nil) → ∃ z, (CoreLeakView.put? u k x no a b).t.out = z :: s.t.out ∧ ∀ d, PostAnswers.echo z d = .nil :=
    fun u k x no a b e n => by unfold CoreLeakView.put?; split; exact ⟨_, congrArg _ e, n⟩; exact ⟨.no x.to, congrArg _ e, fun _ => rfl⟩
  cases e with
  | press | send | ask => exact q _ _ _ _ _ _ rfl fun _ => rfl
  | job => simp only [CoreLeakView.lowerEv]; split; exact ⟨_, rfl, fun _ => rfl⟩; exact q _ _ _ _ _ _ rfl fun _ => rfl
  | absorb _ _ _ h => cases h <;> exact ⟨_, rfl, fun _ => rfl⟩
  | block _ _ _ _ _ h k =>
    cases h
    · cases k <;> exact ⟨_, rfl, fun _ => by set_option smartUnfolding false in rfl⟩
    · cases k <;> exact q _ _ _ _ _ _ rfl fun _ => rfl
  | credit => simp only [CoreLeakView.lowerEv]; (repeat' split) <;> exact ⟨_, rfl, fun _ => rfl⟩
  | reveal x => cases x <;> first | exact ⟨_, rfl, fun _ => rfl⟩ | exact q _ _ _ _ _ _ rfl fun _ => rfl
  | _ => exact ⟨_, rfl, fun d => by cases d <;> rfl⟩
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {lt lt' : Term → Term → Bool} {S T : Term → Term → Prop}
  {w v : World (KC P two R lt)} {w' v' : World (KC P two R lt')} {m m' e e' d d'}
/-- the echo, from what was written and the verdict -/
def echoM (ok : Option (Nat × Bool)) : Move (KC P two R lt) → Doc Term
  | .pressX _ s => dSReq s | .answer _ _ _ _ fs => dl dFact fs | .offer k _ => dPack k
  | .forge tip b _ => if ok.any (·.2) then .list [.n tip, .nil, dBlk b] else .list [.n tip, dBlk b] | _ => .nil
theorem _root_.QuadSlotNames.LedgerRules.Criterion.Cs.echo (h : Cs (symEnv accts roles lt) w v m e d) (nd : ∀ p k, e ≠ .reveal (.disk p k)) : PostAnswers.echo (zOf e) d = echoM (PostAnswers.hbit e) m ∧
    (mtag m ≠ 3 ∧ PostAnswers.hbit e = none ∨ ∃ tip b st x y z u ok, m = .forge tip b st ∧ e = .block x tip y z u false ok) := by
  cases h with
  | other _ _ _ _ _ _ a b q _ ec =>
    cases ec with
    | none k c f =>
      have : zOf e = .hid ∧ PostAnswers.hbit e = none := by
        cases e with
        | pressX => cases k | offer => cases q
        | absorb _ _ _ h => cases h; cases k; exact ⟨rfl, rfl⟩
        | block _ _ _ _ _ h => cases h; cases q; exact ⟨rfl, rfl⟩
        | reveal x => cases x <;> first | exact ⟨rfl, rfl⟩ | exact absurd rfl (nd _ _)
        | _ => exact ⟨rfl, rfl⟩
      exact ⟨by rw [this.1]; cases m <;> first | rfl | contradiction, .inl ⟨a, this.2⟩⟩
    | _ => exact ⟨rfl, .inl ⟨nofun, rfl⟩⟩
  | forge | fail => exact ⟨rfl, .inr ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩⟩
  | _ => exact ⟨rfl, .inl ⟨nofun, rfl⟩⟩
theorem echo_dp {Q k} {m : Move (KC P two R lt)} {m' : Move (KC P two R lt')} (h : PR Q m.input m'.input) : DP Q (echoM k m) (echoM k m') := by
  have t := h.mtagQuad
  have z : ∀ {lt} {m : Move (KC P two R lt)}, mtag m = 0 ∨ mtag m = 5 → echoM k m = .nil := fun {_ m} q => by
    cases m <;> first | rfl | rcases q with q | q <;> cases q
  cases m with
  | pressX => cases m' <;> cases t; have .cons _ (.cons _ (.cons a _)) := h; exact (a.flat (flat_sreq _)).2
  | answer => cases m' <;> cases t; have .cons _ (.cons _ (.cons _ (.cons a _))) := h; exact (a.flat (flat_facts _)).2
  | offer => cases m' <;> cases t; have .cons _ (.cons a _) := h; exact a.pack
  | forge =>
    cases m' <;> cases t; have .cons _ (.cons a (.cons (.set b) _)) := h
    unfold echoM; dsimp only; split
    · exact .cons (a.flat trivial).2 (.cons .nil (.cons (.set b.blk (.refl _)) .nil))
    · exact .cons (a.flat trivial).2 (.cons (.set b.blk (.refl _)) .nil)
  | deliver => rw [z (.inr t.symm)]; exact .nil
  | _ => rw [z (.inl t.symm)]; exact .nil
theorem heights (hP : P.Ok) {ms} (r : run (symEnv accts roles lt) (World.start _) ms = some w) :
    ∀ n ∈ w.nodes, n.st.n = n.chain.length ∧ ∀ y ∈ n.st.ancs, y.1 ≤ n.st.n := by
  refine run_nx (I := fun w => ∀ n ∈ w.nodes, n.st.n = n.chain.length ∧ ∀ y ∈ n.st.ancs, y.1 ≤ n.st.n) ?_ inv_start
    (all_one ⟨rfl, all_one (Nat.le_refl _)⟩) r
  rintro w _ v _ - h - - ⟨⟨_, d, -, -, cs⟩, -⟩
  by_cases b : Big .blk d
  · obtain ⟨_, _, _, _, _, _, _, _, a, ⟨⟨x, g, g2, g3, -⟩, -⟩, -⟩ := cs.blk b
    have k := h _ (List.mem_of_getElem? a.1)
    refine g ▸ all_app h (all_one ?_)
    rw [g2.1, g3, apply_n a.2.2.1]
    exact ⟨congrArg (· + 1) k.1, fun y q => ((apply_anc hP a.2.2.1).2 y q).elim Nat.le_of_eq fun q => Nat.le_succ_of_le (k.2 y q)⟩
  · exact (cs.small b).1 ▸ h
theorem hk_pre {a b} (r : run (symEnv accts roles lt) (World.start _) a = some w) (s : run (symEnv accts roles lt) w b = some v) : w.hkeys <+: v.hkeys := by
  have st : ∀ {l : List Term} {x y : World (KC P two R lt)} {m}, x.hkeys.eraseDups = x.hkeys ∧ l <+: x.hkeys → Nx (symEnv accts roles lt) x y m →
      y.hkeys.eraseDups = y.hkeys ∧ l <+: y.hkeys := fun h n => n.hkeys.elim
    (fun e => e ▸ ⟨(ed_map (f := id) (fun _ _ => id) _ _ (Nat.lt_succ_self _)).2, by
      rw [List.eraseDups_append]; erw [h.1]; exact h.2.trans (List.prefix_append ..)⟩) fun e => e.2 ▸ h
  exact (run_nx (I := fun x => x.hkeys.eraseDups = x.hkeys ∧ w.hkeys <+: x.hkeys) (fun _ _ _ _ _ h _ _ => st h) (run_inv r)
    ⟨(run_nx (I := fun x => x.hkeys.eraseDups = x.hkeys ∧ [] <+: x.hkeys) (fun _ _ _ _ _ h _ _ => st h) inv_start ⟨rfl, List.nil_prefix⟩ r).1, List.prefix_refl _⟩ s).2
variable (D : Dl P two) (h : Strong accts roles T w w') (cs : Cs (symEnv accts roles lt) w v m e d) (cs' : Cs (symEnv accts roles lt') w' v' m' e' d')
  (pi : PR (C2 T) m.input m'.input) (nd : ∀ p k, e ≠ .reveal (.disk p k)) (nd' : ∀ p k, e' ≠ .reveal (.disk p k))
include D h cs cs' pi nd nd'
theorem Strong.hbit (c : rigid roles w.ev = true) (c' : rigid roles w'.ev = true) : PostAnswers.hbit e = PostAnswers.hbit e' := by
  rcases (cs.echo nd).2 with a | ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩ <;> rcases (cs'.echo nd').2 with b | ⟨_, _, _, _, _, _, _, _, rfl, rfl⟩
  · exact a.2.trans b.2.symm
  · exact absurd pi.mtagQuad a.1
  · exact absurd pi.mtagQuad.symm b.1
  · have .cons _ (.cons p0 _) := pi
    exact congrArg some (Prod.ext (Int.natCast_inj.1 (Doc.n.inj (pr_iff.1 p0).1)) (Bool.eq_iff_iff.2
      ⟨fun q => by cases q; exact h.verdict D.ok.on D.vt c cs cs' pi, fun q => by cases q; exact h.symm.verdict D.ok.on D.vt c' cs' cs pi.c2flip⟩))
theorem Strong.hos (u : BiU S) (up : ∀ a b, C2 T a b → C2 S a b) (hb : PostAnswers.hbit e = PostAnswers.hbit e') (ev : v.ev = e :: w.ev) (le' : Le w' v') (o' : One accts roles v')
    (ht : ∀ n ∈ w.nodes, n.st.n = n.chain.length ∧ ∀ y ∈ n.st.ancs, y.1 ≤ n.st.n) {z z'} (ez : ∀ d, PostAnswers.echo z d = PostAnswers.echo (zOf e) d)
    (ez' : ∀ d, PostAnswers.echo z' d = PostAnswers.echo (zOf e') d) : QuadFileSlot.HostPresses.Hos accts roles (C2 S) v v' z d z' d' := by
  refine ⟨fun a k x x' p p' ib _ _ => ?_, ?_, fun i k k' f f' ⟨_, _, _, _, b, _⟩ r => ?_, fun _ _ _ _ _ => dev_tw D.vt u⟩
  · obtain ⟨n, p1, p2⟩ := Option.bind_eq_some_iff.1 p; obtain ⟨y, p3, p4⟩ := Option.map_eq_some_iff.1 p2
    obtain ⟨n', q1, q2⟩ := Option.bind_eq_some_iff.1 p'; obtain ⟨y', q3, q4⟩ := Option.map_eq_some_iff.1 q2
    suffices o : w.nodes[a]? = some n by
      have o' := List.getElem?_eq_getElem (h.len ▸ (List.getElem?_eq_some_iff.1 o).1)
      cases q1.symm.trans (pre_get le'.nodes o')
      have nr := h.nodes _ _ _ o o'
      exact (Prod.mk.inj p4).2 ▸ (Prod.mk.inj q4).2 ▸ up _ _ (arch_rel h.tw.u h.tw.o nr.2.2.2.1 p3 (nr.1 ▸ q3))
    by_cases b : Big .blk d
    · obtain ⟨_, _, _, _, _, _, _, _, ac, ⟨⟨x, g, g2, -⟩, -⟩, rfl, -⟩ := cs.blk b
      replace p1 := g ▸ p1
      by_cases l : a < w.nodes.length
      · exact List.getElem?_append_left l ▸ p1
      · erw [List.getElem?_append_right (Nat.le_of_not_lt l)] at p1
        cases List.mem_singleton.1 (List.mem_of_getElem? p1)
        obtain ⟨_, q⟩ := ib _ _ _ _ rfl
        have k := ht _ (List.mem_of_getElem? ac.1)
        have := k.1 ▸ k.2 _ ((apply_anc D.ok ac.2.2.1).1 _ q)
        exact absurd (((Prod.mk.inj p4).1.symm.trans (congrArg List.length g2.1)) ▸ this :) (Nat.not_succ_le_self _)
    · exact (cs.small b).1 ▸ p1
  · rw [ez, ez', (cs.echo nd).1, (cs'.echo nd').1, hb]; exact echo_dp (pi.mono fun _ _ _ _ => up _ _)
  · obtain ⟨_, _, _, _, _, _, _, _, -, g, -⟩ := cs.blk (b ▸ .blk)
    obtain ⟨⟨l, f1⟩, f2⟩ := f
    replace f1 := (List.mem_cons.1 (ev ▸ f1)).resolve_left fun q => by
      obtain ⟨_, _, _, -, -, -, -, -, z⟩ := cs.off (.inr ⟨_, _, q.symm⟩); cases b.symm.trans z
    obtain ⟨y, my, e1, p, c⟩ := h.a.off i k (List.any_eq_true.2 ⟨_, f1, beq_self_eq_true _⟩) (pack?_iff.2 (g.2.2 ▸ pack?_iff.1 f2))
    have .w r := r
    have := (u _ _ _ _ r (up _ _ c)).1 rfl
    rw [(o'.rel y (le'.packs.subset my)).2 k' (pack?_mem f'.2) (by injection this; omega)]
    exact (p.mono fun _ _ _ _ => up _ _).pack
omit h cs cs' pi nd nd'
theorem snoc_of {α : Type} {n} {l : List α} (e : l.length = n + 1) : ∃ (a : List α) (b : α), l = a ++ [b] ∧ a.length = n := by
  rcases l.eq_nil_or_concat with rfl | ⟨a, b, rfl⟩
  · cases e
  · exact ⟨a, b, by simp, by simpa using e⟩
omit D in
theorem _root_.QuadSlotNames.LedgerRules.Criterion.PR.tail {α β} {Q : α → β → Prop} {f : Doc α → Doc α} {f' : Doc β → Doc β} : ∀ {l l'}, PR Q (.list (List.map f l)) (.list (List.map f' l')) →
    PR Q (.list (l.tail.map f)) (.list (l'.tail.map f'))
  | [], [], _ => .nil | _ :: _, _ :: _, .cons _ h => h
omit D in
theorem nd_head {l} (a : v.ev = e :: l) (n : noDisk v.ev.reverse = true) (p k) : e ≠ .reveal (.disk p k) := fun c =>
  nomatch List.all_eq_true.1 n _ (List.mem_reverse.2 (c ▸ a ▸ .head _ : Ev.reveal (.disk p k) ∈ v.ev))
/-- parents and verdicts of forged blocks agree -/
theorem hbit_eq (u : BiU S) (o : OrdPair lt lt' (C2 S)) (t : StrictTotal lt) (t' : StrictTotal lt') : ∀ n {ms ms'} {w : World (KC P two R lt)} {w' : World (KC P two R lt')},
    ms.length = n → run (symEnv accts roles lt) (World.start _) ms = some w → run (symEnv accts roles lt') (World.start _) ms' = some w' →
    noDisk w.ev.reverse = true ∧ rigid roles w.ev = true → noDisk w'.ev.reverse = true ∧ rigid roles w'.ev = true →
    PR (C2 S) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) →
    PR (C2 S) (.list (w.view.tail.map (·.wire lt))) (.list (w'.view.tail.map (·.wire lt'))) → w.ev.map PostAnswers.hbit = w'.ev.map PostAnswers.hbit := by
  intro n
  induction n <;> intro ms ms' v v' l r r' c c' pi pv <;> have ln := pi.len <;> rw [List.length_map, List.length_map] at ln
  · cases List.length_eq_zero_iff.1 (ln.symm.trans l); cases List.length_eq_zero_iff.1 l; cases r; cases r'; rfl
  rename_i n ih
  obtain ⟨ms', m', rfl, -⟩ := snoc_of D (ln.symm.trans l); obtain ⟨ms, m, rfl, l1⟩ := snoc_of D l
  obtain ⟨x, r0, s⟩ := run_split r; obtain ⟨x', r0', s'⟩ := run_split r'
  obtain ⟨_, s, k⟩ := LedgerRules.run_cons s; cases k; obtain ⟨_, s', k⟩ := LedgerRules.run_cons s'; cases k
  obtain ⟨e, d, e1, e2, cs⟩ := (step_nx (run_inv r0) s).cs; obtain ⟨e', d', e1', e2', cs'⟩ := (step_nx (run_inv r0') s').cs
  have a := And.intro (nd_sub (step_ok (run_inv r0) s).le.ev c.1) (Bool.and_eq_true_iff.1 ((congrArg (rigid roles) e1).symm.trans c.2)).2
  have a' := And.intro (nd_sub (step_ok (run_inv r0') s').le.ev c'.1) (Bool.and_eq_true_iff.1 ((congrArg (rigid roles) e1').symm.trans c'.2)).2
  rw [show v.view.tail = x.view from congrArg List.tail e2, show v'.view.tail = x'.view from congrArg List.tail e2'] at pv
  rw [List.map_append, List.map_append] at pi
  erw [e1, e1']
  exact List.cons_eq_cons.2 ⟨(((both D.ok.on D.vt u o t t' _ l1 r0 r0' a.1 a'.1 pi.init pv.tail).2.2.2 pv).hbit D cs cs' pi.last
    (nd_head e1 c.1) (nd_head e1' c'.1) a.2 a'.2), ih l1 r0 r0' a a' pi.init pv.tail⟩
end LedgerRules.Criterion.ActiveSlot
