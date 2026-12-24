import LedgerRules.CountPerCoalition
import LedgerRules.ActivePrivacyRigid
import LedgerRules.PrivacyUniqueFrame
/-! On rigid runs the requests and the look fix the frame: the third clause of PrivOn. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.Criterion
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.DeliverySim
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {g : CoreLeakView.Dial}
variable {p q : KP P two R accts roles} (D : DialOk g P) (lag : two = true → P.lag = 0)
include D lag
theorem unique_act (a : Ac g p) (b : Ac g q) (ac : q.act = p.act) (e : OEq p.lt q.lt (p.seen 0) (q.seen 0)) : q.seen 0 = p.seen 0 := by
  have dl : Dl P two := ⟨D.ok, D.lay.2.2, lag⟩
  obtain ⟨_, uz, oz⟩ := oeq_iff.1 e
  have .cons zi zv := (oeq_pr e).mono (R' := C2 _) fun _ _ _ _ => .base
  generalize Z (p.seen 0) (q.seen 0) = Z at uz oz zi zv
  rw [List.append_nil, List.append_nil] at zi
  let I : Term → Term → Prop := fun x y => True ∧ x = y
  have ui : BiU I := fun _ _ _ _ x y => by rw [cl_diag x, cl_diag y]
  have ut : BiU (Both I Z) := uz.mono fun _ _ => (·.2)
  have ot : OrdPair p.lt q.lt (C2 (Both I Z)) := fun _ _ _ _ i j => oz _ _ _ _ i.both.2 j.both.2
  have eq : ∀ {d d'}, PR (C2 (Both I Z)) d d' → d = d' := fun k => (k.mono fun _ _ _ _ z => cl_diag z.both.1).eq
  have key : ∀ n {ms ms' r r' u u'}, ms.length = n → p.ms = ms ++ r → q.ms = ms' ++ r' → run (symEnv accts roles p.lt) (World.start _) ms = some u →
      run (symEnv accts roles q.lt) (World.start _) ms' = some u' → PR (C2 Z) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) →
      PR (C2 Z) (.list (u.view.map (·.wire p.lt))) (.list (u'.view.map (·.wire q.lt))) →
      u.ev.map Ev.req = u'.ev.map Ev.req → ms.map Move.disk = ms'.map Move.disk →
      PR (C2 (Both I Z)) (.list (ms.map Move.input)) (.list (ms'.map Move.input)) ∧
      PR (C2 (Both I Z)) (.list (u.view.map (·.wire p.lt))) (.list (u'.view.map (·.wire q.lt))) := by
    intro n
    induction n <;> intro ms ms' r r' v v' l e e' s s' zi zv rq dk <;> have ln := zi.len <;> rw [List.length_map, List.length_map] at ln
    · cases List.length_eq_zero_iff.1 (ln.symm.trans l); cases List.length_eq_zero_iff.1 l; cases s; cases s'; exact ⟨.nil, .nil⟩
    rename_i n ih
    have x := a.pre D e s
    obtain ⟨ms', m', rfl, l2⟩ := snoc_of dl (ln.symm.trans l); obtain ⟨ms, m, rfl, l1⟩ := snoc_of dl l
    obtain ⟨u, r0, t1⟩ := run_split s; obtain ⟨u', r0', t1'⟩ := run_split s'
    obtain ⟨_, t, k⟩ := LedgerRules.run_cons t1; cases k; obtain ⟨_, t', k⟩ := LedgerRules.run_cons t1'; cases k
    rw [List.append_assoc] at e e'
    have y := a.pre D e r0; have y' := b.pre D e' r0'
    obtain ⟨ev, d, e1, e2, -⟩ := (step_nx (run_inv r0) t).cs; obtain ⟨ev', d', e1', e2', -⟩ := (step_nx (run_inv r0') t').cs
    erw [e2, e2'] at zv ⊢; rw [List.map_append, List.map_append] at zi
    have .cons zd zv := zv
    obtain ⟨ti, tv⟩ := ih l1 e e' r0 r0' zi.init zv (by erw [e1, e1'] at rq; exact (List.cons.inj rq).2)
      (by rw [List.map_append, List.map_append] at dk; exact (List.append_inj' dk rfl).1)
    have tw := tw_of (sane (dl.vt ▸ rfl) r0 (actv_nd y.fol.pas)) (sane (dl.vt ▸ rfl) r0' (actv_nd y'.fol.pas)) ut ot tv
    have pi : PR (C2 (Both I Z)) m.input m'.input := zi.last.mono fun a q b _ z => by
      obtain ⟨c, k⟩ := (der_of_known (can_iff.1 (input_can t) a q)).lift fun a m => let ⟨b, _, k⟩ := tw.word m; ⟨b, k⟩
      exact (uz _ _ _ _ k.both.2 z).1 rfl ▸ k
    have ti' : PR (C2 (Both I Z)) (.list ((ms ++ [m]).map Move.input)) (.list ((ms' ++ [m']).map Move.input)) := by
      rw [List.map_append, List.map_append]; exact PR.app (.cons pi .nil) ti
    have dt := RigidEntries.det (fun _ => design_wire _ P two R) (rerun_K D.ok dl.vt lag R) ⟨p.lt, p.ord, _, v, s⟩ ⟨q.lt, q.ord, _, v', s'⟩ (actv_nd x.fol.pas)
      (Prod.ext (by simp only [Play.act, Play.x, List.map_reverse, rq]) dk) (dlist_inj (eq ti')) fun a b i j => by
        have : ∀ {a}, Der (· ∈ (Play.seen (⟨p.lt, p.ord, _, v, s⟩ : KP P two R accts roles) 1).words) a → C2 (Both I Z) a a := fun i => by
          obtain ⟨c, k⟩ := i.lift (S := Both I Z) fun a m => by
            rcases List.mem_append.1 m with m | m
            · rw [List.append_nil] at m; exact let ⟨b, _, k⟩ := ti'.left a m; ⟨b, k⟩
            · erw [e2] at m; exact let ⟨b, _, k⟩ := tv.left a m; ⟨b, k⟩
          cases cl_diag k.both.1; exact k
        exact (ot _ _ _ _ (this i) (this j)).symm
    erw [e2, e2'] at dt
    refine ⟨ti', .cons (((y.pin D lag x t e2).both ui uz (fun a m => let ⟨b, _, k⟩ := tw.word m; ⟨b, k.both⟩) (unwire (lt := q.lt) (lt' := q.lt) ?_) zd).mono
      fun _ _ _ _ => .base) tv⟩
    rw [show d'.wire q.lt = d.wire q.lt from (List.cons.inj dt).1]; exact pr_refl fun _ _ => .base ⟨trivial, rfl⟩
  obtain ⟨i, v⟩ := key _ rfl (List.append_nil _).symm (List.append_nil _).symm p.ok q.ok zi zv
    (by have := congrArg (List.reverse ·.1) ac; simpa [Play.act, Play.x] using this.symm) (congrArg (·.2) ac).symm
  refine (eq (.cons ?_ v)).symm
  rw [List.append_nil, List.append_nil]; exact i
theorem count_act {mde B Lk} (h : ∀ p : KP P two R accts roles, p.good mde B = true → Ac g p) (k : PrivX (design P two R) mde B Lk accts roles) :
    CountAt (design P two R) mde B Lk accts roles := fun p q a b l e => by
  obtain ⟨r, x1, x2, x3, x4⟩ := k p q a b l e
  refine ⟨fun _ => r.seen 0, fun _ _ => ⟨r, x1, x2, congrArg _ x3, x4, rfl⟩, ?_⟩
  rintro _ _ ⟨x, a1, a2, _, a3, rfl⟩ ⟨y, b1, b2, _, b3, rfl⟩ _
  rw [unique_act D lag (h p a) (h x a2) a1 a3, unique_act D lag (h p a) (h y b2) b1 b3]
end LedgerRules.Criterion
