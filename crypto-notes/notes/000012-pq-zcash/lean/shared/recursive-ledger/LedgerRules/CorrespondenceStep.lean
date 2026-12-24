import LedgerRules.TallyCorrespondence
/-! Which runs pass corBase: one move. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
/-- The move e in the states t (the tally), s (the recursive design's). acc, rej: both accept, refuse; op: jobs, presses, plan files, host keys may be shown. -/
def dE (g : CoreLeakView.Dial) (op : Bool) (t : AllowedLeakage.Tab) (s : CoreLeakView.S) (e : Ev) : Bool :=
  let acc := (lowerEv onA t e).nos.head?.map (·.1) = some 0 && (CoreLeakView.lowerEv g s e).ok.head? = some (some true)
  let rej := (lowerEv onA t e).nos.head?.map (·.1) ≠ some 0 && (CoreLeakView.lowerEv g s e).ok.head? = some (some false)
  match e with
  | .plan _ _ _ _ outs _ _ _ _ _ _ _ tape _ => acc && tape = 0 && outs.all (·.2.2 = 0)
  | .join r hon hos ord _ => acc && hon = [] && hos = 0 && !(s.t.plan r).closed && ord.isPerm (List.range (s.t.plan r).part.acts.length)
  | .press _ to _ => op || to = [] | .reveal (.host _) | .reveal (.plan _) => op
  | .prove _ r _ _ a _ help _ => let x := t.plan r
    acc && help = [] && a < s.t.nodes.length && (x.q.ext.coin % 2 = 0 || x.q.ext.coin / 2 % 256 = x.p) || rej && !x.mixed
  | .job r tip fee a to => (op || to = []) && CoreLeakView.provable g s r fee tip a = 0 && a < s.t.nodes.length
  | .agg _ _ _ o args _ => rej || acc && match o with
    | .lift _ => true | .merge => CoreLeakView.oneAnc (args.map (CoreLeakView.ents s)).flatten
    | .cut => let k := (t.pack (args.getD 0 0)).1.forms   -- the host stays; one index
      (t.pack (args.getD 1 0)).1.forms.all fun f => k.head?.all (!sameForm · f) && k.all (·.e = f.e)
  | .ask _ _ _ _ pl _ _ => acc && pl.mode = 2 && !pl.birth || rej
  | .absorb _ _ _ hon => hon
  | .block b _ _ packs _ hon ok => acc && hon && ok && b = s.t.nodes.length && (packs.map fun v => (t.pack v).1.rel).Nodup || rej && hon && !ok
  | .credit _ (.got _) .. => false
  | .credit .. | .send .. | .nop | .reveal (.pk _) | .reveal (.pak _) | .reveal (.seed _) | .reveal (.note _) => true
  | _ => false
def Nx (g : CoreLeakView.Dial) (op : Bool) (t : AllowedLeakage.Tab) (s : CoreLeakView.S) (k : Nat) (t' : AllowedLeakage.Tab) (s' : CoreLeakView.S) : Prop := ∃ u z x m, t'.out = u :: t.out ∧ s'.t.out = z :: s.t.out ∧ s'.ex = x :: s.ex ∧
  s'.t.nodes = s.t.nodes ++ m ∧ IP t' s' ∧ IK t' s' ∧ IN t' s' ∧ IB t' s' ∧ Rl s g op (du u) k z x
variable {g : CoreLeakView.Dial} {op : Bool} {t t' : AllowedLeakage.Tab} {s s' : CoreLeakView.S} (h : InvRun t s)
theorem flt (r) : ∀ (is os : List Nt) (k), let l := ((is.map (true, ·) ++ os.map (false, ·)).zipIdx k).map fun y => (⟨r, y.2, y.1.1, y.1.2⟩ : AllowedLeakage.Act)
    l.filter (!·.spend) = l.drop is.length
  | [], os, k => List.filter_eq_self.2 fun a m => by
    obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨_, _, e⟩ := List.mem_map.1 (List.fst_mem_of_mem_zipIdx u); simp [← e]
  | _ :: is, os, k => flt r is os (k + 1)
theorem look {f f' : α → Nat} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ((l.map f).zip (l.map f')).lookup (f a) = some (f' a)
  | b :: l, n, a, m => by
    have n := List.nodup_cons.1 n; rcases List.mem_cons.1 m with rfl | m
    · simp
    · have : (f a == f b) = false := by simpa using fun e : f a = f b => n.1 (e ▸ List.mem_map_of_mem m)
      simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons, this]; exact look n.2 a m
include h
theorem nx (l : SLe s s') {k u z x} (o : t'.out = u :: t.out) (o' : s'.t.out = z :: s.t.out) (e : s'.ex = x :: s.ex) (n : t'.nodes = t.nodes ∧ s'.t.nodes = s.t.nodes)
    (d : bss u = none) (p : IP t' s') (q : IK t' s') (b : IB t' s') (r : Rl s g op u k z x) (w : du u = u := by rfl) : Nx g op t s k t' s' :=
  ⟨u, z, x, [], o, o', e, by simp [n.2], p, q, h.n.frame n.1 n.2 o d, b, w.symm ▸ r⟩
theorem evk {e} (d : dE g op t s e = true) : EvK s e := by
  cases e <;> simp only [dE, EvK, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, Bool.not_eq_true', List.isPerm_iff] at d ⊢
  · exact d.1.2
  · rename_i r _ _ _ _; obtain ⟨_, b, _, c, _, _, k⟩ := h.p.2.2 r
    exact fun n => ⟨d.1.2, by rw [(k (c.trans n)).2.2.1, b]; simpa using d.2⟩
macro "fr" h:ident l:ident : tactic => `(tactic| exact nx $h $l rfl rfl rfl ⟨rfl, rfl⟩ rfl (($h).p.frame rfl rfl rfl (Nat.le_succ _))
  (($h).k.frame $l (List.append_nil _).symm rfl rfl rfl) ($h).b (rl_plain (fun _ _ => rfl) (by first | exact fun _ => rfl | exact fun h => Bool.noConfusion h) rfl (by simp [flat])))
theorem nx_plan (ow : g.own = false) {r p tip ins outs pub cap chg memo len ext hk tape ok} (d : dE g op t s (.plan r p tip ins outs pub cap chg memo len ext hk tape ok) = true)
    (l : SLe s (CoreLeakView.lowerEv g s (.plan r p tip ins outs pub cap chg memo len ext hk tape ok))) : Nx g op t s 0 (lowerEv onA t (.plan r p tip ins outs pub cap chg memo len ext hk tape ok))
      (CoreLeakView.lowerEv g s (.plan r p tip ins outs pub cap chg memo len ext hk tape ok)) := by
  simp only [dE, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at d; obtain ⟨⟨⟨a, b⟩, rfl⟩, sd⟩ := d
  obtain ⟨q, src, no, e, se, _, eq, n⟩ := plan_new (g := g) h.ok ow r p tip ins outs pub cap chg memo len ext hk ok
  generalize CoreLeakView.lowerEv g s _ = u at *
  have z : ∀ y ∈ outs.zipIdx, y.1.2.2 = 0 := fun y m => sd _ (List.fst_mem_of_mem_zipIdx m)
  rw [h.b.2.2.2.2, List.filter_eq_nil_iff.2 fun y m => by obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; simp [z y m']] at se
  rw [se] at e; subst e; obtain rfl : no = 0 := by simpa [CoreLeakView.put] using b
  have fi : ∀ e : Option Ev, tapeOf e = t.out.length + 2 → (t.plans.findIdx fun y => decide (y.src = e)) = s.t.plans.length := fun e z =>
    h.p.1 ▸ List.findIdx_eq_length.2 fun x m => by have := h.p.2.1 x m; simp only [decide_eq_false_iff_not]; exact fun c => by rw [c] at this; omega
  simp only [lowerEv, Tab.mark, Tab.emit, if_true, List.head?_cons, Option.map_some, Option.some.injEq] at a ⊢
  rw [a, fi _ rfl, List.map_congr_left (l := outs.zipIdx) (g := outN s.t.plans.length hk) fun y m => by simp only [z y m, if_true, outN], funext (ref_eq h)]
  rw [(n rfl).2.1] at eq
  refine nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl ⟨by simp [CoreLeakView.put, Tab.emit, addPlan, h.p.1], fun x m => ?_, fun k => ?_⟩
    (h.k.frame l (List.append_nil _).symm rfl rfl rfl) ⟨h.b.1, h.b.2.1, h.b.2.2.1, h.b.2.2.2.1, rfl⟩ (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat]))
  · rcases List.mem_append.1 m with m | m
    · have := h.p.2.1 x m; simp only [List.length_cons]; omega
    · cases List.mem_singleton.1 m; simp [tapeOf]
  · have := h.p.2.2 k; have ln := h.ok.len
    simp only [Tab.plan, ax, CoreLeakView.put, Tab.emit, addPlan, List.getD_eq_getElem?_getD, List.getElem?_append, h.p.1, ln] at this ⊢
    split
    · exact this
    · cases k - s.t.plans.length
      · subst eq; refine ⟨by simp [Function.comp_def], by simp [Function.comp_def], rfl, rfl, ⟨nofun, .rfl, rfl⟩, absurd rfl, fun _ => ⟨rfl, rfl, by simp, ?_⟩⟩
        have := flt (2 * s.t.plans.length) (ins.map fun x => (CoreLeakView.ref s x.2).1) (outs.zipIdx.map (outN s.t.plans.length hk)) 0
        rw [List.length_map] at this; exact this
      · rwa [List.getElem?_eq_none (by rw [h.p.1]; omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)] at this
theorem nx_join {r hon hos ord ok} (d : dE g op t s (.join r hon hos ord ok) = true) (l : SLe s (CoreLeakView.lowerEv g s (.join r hon hos ord ok))) :
    Nx g op t s 2 (lowerEv onA t (.join r hon hos ord ok)) (CoreLeakView.lowerEv g s (.join r hon hos ord ok)) := by
  simp only [dE, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at d; obtain ⟨⟨⟨⟨⟨a, b⟩, rfl⟩, rfl⟩, _⟩, pm⟩ := d
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.p.2.2 r
  have n : (s.t.plan r).no = 0 := by simpa [CoreLeakView.lowerEv, CoreLeakView.put] using b
  obtain ⟨k1, k2, k3, k4⟩ := p7 (p4.trans n); have f := (h.ok.plan r n).f
  have o : ord.filterMap (fun i => (((s.aux.getD r default).slot)[i]?).join) = ord := by
    have : ∀ l : List Nat, (∀ i ∈ l, i < (t.plan r).part.acts.length) → l.filterMap (fun i => (((s.aux.getD r default).slot)[i]?).join) = l := fun l m => by
      induction l with | nil => rfl | cons a l ih => rw [List.filterMap_cons, ih fun i u => m i (.tail _ u), show (s.aux.getD r default).slot = _ from k3]; simp [m a (.head _)]
    exact this _ fun i m => p2 ▸ List.mem_range.1 (pm.mem_iff.1 m)
  have hd : (([(t.plan r).q].filter (·.cap > 0)).head?).getD (t.plan r).q = (t.plan r).q := by rw [List.filter_cons]; split <;> rfl
  simp only [lowerEv, Tab.mark, Tab.emit, if_true, List.head?_cons, Option.map_some, Option.some.injEq, List.map_nil, List.flatMap_nil, List.append_nil, hd] at a ⊢
  rw [a]
  exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.set rfl rfl rfl (Nat.le_succ _) rfl ⟨by simp only [o, p1], p2, rfl, n.symm, ⟨fun _ => rfl, p5.2.1, rfl⟩, absurd rfl,
    fun _ => ⟨by simp [p1, f.1, f.2], rfl, k3, k4⟩⟩) (h.k.frame l (List.append_nil _).symm rfl rfl rfl) h.b (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat]))
theorem nx_prove {v r fee tip a e help ok} (d : dE g op t s (.prove v r fee tip a e help ok) = true) (l : SLe s (CoreLeakView.lowerEv g s (.prove v r fee tip a e help ok))) :
    Nx g op t s 5 (lowerEv onA t (.prove v r fee tip a e help ok)) (CoreLeakView.lowerEv g s (.prove v r fee tip a e help ok)) := by
  simp only [dE] at d; rw [Bool.or_eq_true] at d; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at d; obtain ⟨⟨⟨⟨a, b⟩, rfl⟩, lt⟩, co⟩ | ⟨⟨a, b⟩, mx⟩ := d
  rotate_left
  · simp only [lowerEv, CoreLeakView.lowerEv, CoreLeakView.put, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, beq_eq_false_iff_ne, ne_eq] at a b
    exact nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.add l rfl rfl rfl rfl ⟨iff_of_false a b, by simp only [mx]; rfl, rfl, fun n => absurd n a⟩)
      h.b (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat]))
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.p.2.2 r
  simp only [lowerEv, CoreLeakView.lowerEv, CoreLeakView.put, Tab.mark, Tab.emit, List.head?_cons, Option.map_some, Option.some.injEq, beq_iff_eq] at a b l ⊢
  have w := DeliverySim.why_zero.1 a; simp only [List.forall_mem_cons] at w
  have n := w.2.1; obtain ⟨k1, k2, _⟩ := p7 n; have P := h.ok.plan r (p4 ▸ n)
  have bs : ((t.plan r).q.f :: (t.plan r).q.acts.map (·.r)).eraseDups.erase (t.plan r).q.me = [] := by
    rw [List.eraseDups_cons, List.filter_eq_nil_iff.2 fun x m => by
      obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨i, u⟩ := List.getElem?_of_mem (p1 ▸ u); simp [p1, P.f.1, (P.act i y u).1]]; simp [p1, P.f.1, P.f.2]
  have e0 : c0 ⟨(t.plan r).q, e, fee, atFee (t.plan r).q ((t.plan r).q.cap - fee), [], [((t.plan r).q.me, cp r (t.plan r).signed)], true⟩ = CoreLeakView.formOf s r e fee := by rw [p1]; rfl
  simp only [show onA .wide = false from rfl, Bool.false_eq_true, if_false, bs, co, k2, a, b, List.filter_nil, List.filterMap_nil, Bool.true_or] at l ⊢
  refine nx h l rfl rfl rfl ⟨rfl, rfl⟩ rfl (h.p.frame rfl rfl rfl (Nat.le_succ _)) (h.k.add l rfl rfl rfl rfl ⟨.rfl, rfl, rfl, fun _ => ⟨congrArg (· :: []) e0.symm, rfl, ⟨rfl, nofun⟩, lt, fun f m => ?_⟩⟩)
    h.b (rl_plain (fun _ _ => rfl) nofun rfl (by simp [flat]))
  cases List.mem_singleton.1 m; exact ⟨r, ⟨p4 ▸ n, p3 ▸ p5.1 (by simpa using w.1.1)⟩, e0, by simpa [k1, p1] using w.1.2.1⟩
end LedgerRules.Priv.TallyMatch
