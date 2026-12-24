import LedgerRules.HostileObjects
import LedgerRules.ShowMatchedEntries
import LedgerRules.LeakDocumentParts
/-! HostPresses.Show + Cov => DP, given what the coalition wrote (echo), its offers and the device's answers. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.TallyMatch LedgerRules.Criterion
variable {lt lt' : Term → Term → Bool} {accts : List Acct} {roles : List LedgerRules.Role} {Q : Term → Term → Prop} {P : Par} {two : Bool} {Kc : Nat}
def ans (lt : Term → Term → Bool) (P : Par) (two : Bool) (Kc : Nat) (accts : List Acct) (roles : List LedgerRules.Role) (p : Nat) (q : SReq Term) : Doc Term :=
  ((device (cD lt P two Kc) (symEnv accts roles lt) p q).map fun x => docSigs x.2).getD (.n 0)
/-- what is owed for one entry -/
structure Hos (accts : List Acct) (roles : List LedgerRules.Role) (Q : Term → Term → Prop) (w : World (cD lt P two Kc)) (w' : World (cD lt' P two Kc)) (z : LEv) (d : Doc Term) (z' : LEv) (d' : Doc Term) : Prop where
  anc : ∀ a h x x', anc w a = some (h, x) → anc w' a = some (h, x') → InB d (h, x) → InE d (h, x) → (∃ st ∈ stampsOf z, InS st a) → Q x x'
  echo : DP Q (echo z d) (echo z' d')
  off : ∀ u k k', Off w u k → Off w' u k' → (∃ par rs b o, d = .list [.n par, .list rs, b, .set o] ∧ relW (symEnv accts roles lt) k.rel ∈ rs) →
    DP Q (relW (symEnv accts roles lt) k.rel) (relW (symEnv accts roles lt') k'.rel) → DP Q (dPack k.pack) (dPack k'.pack)
  dev : ∀ p p' q q', (∃ r, d = .cons (dSReq q) r) → Q (auT p) (auT p') → DP Q (dSReq q) (dSReq q') → DP Q (ans lt P two Kc accts roles p q) (ans lt' P two Kc accts roles p' q')
theorem own_eq {on R} (S : Std on) {a b} (h : DM R (stamp on true a) (stamp on true b)) : a.own = b.own := by
  have h : DM R (.list (a.own.map .n)) (.list (b.own.map .n)) := by
    unfold stamp at h
    cases e : a.forms <;> cases e' : b.forms <;> simp only [e, e', S.t .mark (by decide), if_true, Doc.tup, Doc.list, dm_cons] at h <;> exact h.2.2.1.2.2
  have := MoveVerdicts.unmap (dm_list h); clear h; generalize a.own = l at this; generalize b.own = m at this
  induction this with | nil => rfl | cons p _ ih => rw [dm_n.1 p, ih]
variable {g : CoreLeakView.Dial} {w : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat} {c : Cx} {w' : World (cD lt' P two Kc)} {s' : CoreLeakView.S} {τ' : List Nat}
  (hP : P.Ok) (h : Hy c.X c.Y c.al) (S : Std c.on) (all : ∀ i, g.has i = true) (B : Br c w s τ) (B' : Br c.symm w' s' τ') (hQ : ∀ a b, RC c a b → Q a b)
  (o : c.on .recv = true ∧ c.on .parent = true ∧ c.on .rel = true)
theorem cred_dp (oc : c.on .credit = true) {b b' : Bool} (k : All2 (Cov c) [.credit b] [.credit b']) : DP Q (.n (if b then 1 else 0)) (.n (if b' then 1 else 0)) := by
  have := (a2_1 k).1.1; simp only [ev, Doc.tup, Doc.list, dm_cons, num, oc, if_true, dm_n] at this; rw [this.2.1]; exact .n _
include B B' hQ o
theorem rel_dp {a a' t t'} (k : StC c a a') (e : τ[a.rel]? = some t) (e' : τ'[a'.rel]? = some t') :
    DP Q (relW (symEnv accts roles lt) t) (relW (symEnv accts roles lt') t') := by
  have := rk_M (X := c.X) (Y := c.Y) (.atm (k.2.2.2.1 o.2.2))
  have n : ∀ t, 3 * (2 * t + 1) + 1 = 6 * t + 4 := fun t => by omega
  refine .w (hQ _ _ ?_); simp only [symEnv, n, ← B.rx _ _ e, ← B'.rx _ _ e']; exact this
include hP h S all
theorem mixed_dp (HT : ∀ a y y', anc w a = some y → anc w' a = some y' → y.1 = y'.1) {as bs fs ns ms as' bs' fs' ns' ms' z z'} {par e par' e' : Nat} (ez : stampsOf z = as.map (tagS g))
    (p : All2 (SA w s τ) as bs) (n : NB w s ns ms) (p' : All2 (SA w' s' τ') as' bs') (n' : NB w' s' ns' ms')
    (k : All2 (Cov c) [.block 0 par e (as.map (tagS g)), .held fs, .notes ns] [.block 0 par' e' (as'.map (tagS g)), .held fs', .notes ns'])
    {d d'} {bk bk' : Blk Term} (ed : d = .list [.n par, .list (bs.map fun b => relW (symEnv accts roles lt) b.1), dBlk bk, bagN ms])
    (ed' : d' = .list [.n par', .list (bs'.map fun b => relW (symEnv accts roles lt') b.1), dBlk bk', bagN ms'])
    (bp : bk.Perm (bs.map (·.2))) (bp' : bk'.Perm (bs'.map (·.2)))
    (H : Hos accts roles Q w w' z d z' d') : DP Q d d' := by
  subst ed ed'; replace k := a2_1 k
  obtain ⟨dm, _, _, _, _, q, pa, f⟩ := k.1; cases q; cases pa o.2.1
  obtain ⟨_, _, _, _, q, _, ow⟩ := cov_block S (by exact trivial) dm; cases q
  have := all2_three (Z := fun u v => DP Q (relW (symEnv accts roles lt) u.1) (relW (symEnv accts roles lt') v.1) ∧ DP Q (dPack u.2) (dPack v.2))
    (MoveVerdicts.unmap (MoveVerdicts.and f ow)) (MoveVerdicts.imp p fun _ m _ _ r => And.intro m r) p' fun x y u v m ⟨i, ow⟩ ⟨mx, j⟩ l => by
    have ow : x.1.own = y.1.own := (own_eq S ow :)
    rcases j with j | ⟨a, k, f, rfl, rfl, t⟩ <;> rcases l with l | ⟨a', k', f', rfl, rfl, t'⟩
    · exact stamp_dp hP h S all B B' hQ o.2.2 j l i fun a y y' i j q z => have e := HT a y y' i j; ⟨e, H.anc a y.1 _ _ i (e ▸ j) (fun _ _ _ _ e => by
        simp only [Doc.list, Doc.cons.injEq] at e; rw [← (Laws.dl_iff Laws.pack _ _).1 (Doc.set.inj e.2.2.1)]
        exact q.imp fun _ q => List.mem_flatten.2 ⟨_, bp.symm.subset (List.mem_map_of_mem m), q⟩)
          (q.imp fun _ q => .inr ⟨_, _, _, _, rfl, List.mem_flatten.2 ⟨_, bp.symm.subset (List.mem_map_of_mem m), q⟩⟩) ⟨_, ez ▸ List.mem_map_of_mem mx, z⟩⟩
    · rw [j.2.2.1] at ow; cases ow
    · rw [l.2.2.1] at ow; cases ow
    · obtain rfl : a = a' := by simpa [offS, Int.natCast_inj] using ow
      exact ⟨rel_dp B B' hQ o i t t', H.off a k k' f f' ⟨_, _, _, _, rfl, List.mem_map_of_mem m⟩ (rel_dp B B' hQ o i t t')⟩
  refine .cons (.n _) (.cons (dp_list (all2_mapd (MoveVerdicts.imp this fun _ _ _ _ r => r.1))) (.cons ?_ (.cons (notes_dp h B B' hQ n n' (a2_1 (a2_1 k.2).2).1) .nil)))
  exact dp_bag ⟨_, .refl _, this⟩ ⟨_, all2_graph _, bp.symm⟩ ⟨_, all2_graph _, bp'.symm⟩ fun _ _ _ _ _ r u v => u ▸ v ▸ r.2
theorem show_dpA (oc : c.on .credit = true) (hC : c.C = .chain :: roles) (HT : ∀ a, CoreLeakView.ht s a = CoreLeakView.ht s' a) (HA : ∀ a y y', anc w a = some y → anc w' a = some y' → y.1 = y'.1)
    {z e d z' e' d'} (a : Show (symEnv accts roles lt) g w s τ z e d) (a' : Show (symEnv accts roles lt') g w' s' τ' z' e' d')
    (H : Hos accts roles Q w w' z d z' d') (v : EvC c z z') (v' : seen c.C z' = true → seen c.C z = true)
    (xm : seen c.C z = true → XM c s s' z z' e e') : DP Q d d' := by
  have carryOver : ∀ {as bs}, All2 (SM w s τ) as bs → All2 (SA w s τ) as bs := fun p => MoveVerdicts.imp p fun _ _ _ _ => .inl
  have old' : ∀ {as bs}, All2 (SM w' s' τ') as bs → All2 (SA w' s' τ') as bs := fun p => MoveVerdicts.imp p fun _ _ _ _ => .inl
  by_cases oo : DeliverySim.Show (symEnv accts roles lt) g w s τ z e d ∧ DeliverySim.Show (symEnv accts roles lt') g w' s' τ' z' e' d'
  · exact show_dp hP h S all B B' hQ o hC HT oo.1 oo.2 (fun a y y' i j b m z => have e := HA a y y' i j; ⟨e, H.anc a y.1 _ _ i (e ▸ j) b m z⟩) v v' xm
  have sn : seen c.C z = true := by
    cases a with
    | carryOver a => refine v' ?_; cases a' <;> first | exact absurd ⟨a, ‹_›⟩ oo | (rw [hC]; rfl)
    | _ => rw [hC]; rfl
  have k := (v sn).2; have xm := xm sn; have t := tg_eq k; have ec := H.echo
  cases a <;> cases a' <;> (try (first | exact absurd ⟨‹_›, ‹_›⟩ oo | (cases t; done) | (cases (a2_1 k).2; done)))
  case pressX.pressX => exact .cons ec (H.dev _ _ _ _ ⟨_, rfl⟩ (hQ _ _ (rk_M (.ac xm.1))) ec)
  case answer.answer => exact ec
  case credit.credit => exact cred_dp oc k
  case offer.offer => obtain ⟨_, _, _, e, f⟩ := (a2_1 k).1; cases e; exact .cons (rel_dp B B' hQ o f ‹_› ‹_›) ec
  case forgeNo.forgeNo => exact ec
  case forgeNo.forge => cases ec with | cons _ b => cases b with | cons _ b => cases b
  case forge.forgeNo => cases ec with | cons _ b => cases b with | cons _ b => cases b
  case forge.forge =>
    cases ec with | cons a b => cases b with | cons b x => cases x with | cons x _ =>
      exact .cons a (.cons b (.cons x (.cons (notes_dp h B B' hQ ‹_› ‹_› (a2_1 (a2_1 (a2_1 k).2).2).1) .nil)))
  case mixed.mixed => exact mixed_dp hP h S all B B' hQ o HA rfl ‹_› ‹_› ‹_› ‹_› k rfl rfl ‹_› ‹_› H
  all_goals
    cases ‹DeliverySim.Show ..› <;> first
      | (cases t; done)
      | exact cred_dp oc k
      | (obtain ⟨_, _, e, _⟩ := (a2_1 (a2_1 k).2).1; cases e; done)
      | exact mixed_dp hP h S all B B' hQ o HA rfl (carryOver ‹_›) ‹_› ‹_› ‹_› k rfl rfl ‹_› ‹_› H
      | exact mixed_dp hP h S all B B' hQ o HA rfl ‹_› ‹_› (old' ‹_›) ‹_› k rfl rfl ‹_› ‹_› H
#print axioms show_dpA
end LedgerRules.Priv.DeliverySim.PostAnswers
