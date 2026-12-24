import LedgerRules.HonestAcceptance
import LedgerRules.AnchorLeak
/-! What the design asks beyond the tally on honest solo runs without strangers (fits); with it, the design's ledger takes what the tally takes. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
/-- no plan so far spends class c -/
def idle (s : CoreLeakView.S) (c : Nat) : Bool := s.t.plans.all (·.part.acts.all fun a => !a.spend || a.n.cls != c)
/-- FITS: a request balances when made, has an action and a ground (input or coin), within caps; a proof is inside the approval's window and the read rows;
    a block has room, and each anchor's own block is on the branch and alive. SETTING (plain, on names): a class is put in one plan and credited before,
    a plan is not yet mined and mined once a branch. The rest is bookkeeping of the machine. -/
def fitE (g : CoreLeakView.Dial) (t : AllowedLeakage.Tab) (s : CoreLeakView.S) : Ev → Bool
  | .plan _ _ _ ins outs pub cap _ _ _ ext _ tape _ => let is := ins.map fun x => (CoreLeakView.ref s x.2).1
    (cap + (outs.map (·.2.1)).sum = ((is.map (·.v)).sum - pub : Int) && cap ≤ g.MAX && pub.natAbs ≤ g.MAX && outs.all (·.2.1 ≤ g.MAX) && 0 < ins.length + outs.length &&
      ins.length + outs.length ≤ g.maxN && (ext.coin > 0 || !ins.isEmpty)) && (is.all (idle s ·.cls) && (is.map (·.cls)).Nodup) && (tape = 0 && outs.all (·.2.2 = 0))
  | .join r hon hos ord _ => hon = [] && hos = 0 && !(s.t.plan r).closed && ord.isPerm (List.range (s.t.plan r).part.acts.length)
  | .press _ to _ => to = []
  | .prove _ r _ _ a _ help _ => let q := (s.t.plan r).q; let e := g.x (CoreLeakView.ht s a); let l := q.ord.filterMap (q.acts[·]?)
    ((g.win = 0 || (ax s r).pub || e ≤ (s.aux.getD r default).xp + g.win) && (CoreLeakView.chunks g.C l.length l).all fun c => (c.map fun z => if z.spend then g.reads ((s.t.born a z.n).headD 0) e else 0).sum ≤ g.K) &&
    s.t.nodes.all (·.fs.all (·.p.f != 2 * r)) && (help = [] && a < s.t.nodes.length && ((t.plan r).q.ext.coin % 2 = 0 || (t.plan r).q.ext.coin / 2 % 256 = (t.plan r).p))
  | .block b par _ packs _ hon ok => let ks := packs.map (CoreLeakView.ents s); let fs := ks.flatten.map (·.1); let n := CoreLeakView.ht s par; let ch := s.t.chain par
    ((n + 1 < g.len && (fs.map (·.p.acts.length + 1)).sum ≤ g.room) && ks.flatten.all fun y => n ≤ g.exp y.1.e && ch.any (·.cls = y.2)) &&
    ((fs.map (·.p.f)).Nodup && ch.all (·.fs.all fun h => fs.all (·.p.f != h.p.f))) && (hon && (!ok || b = s.t.nodes.length) && (packs.map fun v => (t.pack v).1.rel).Nodup)
  | .credit _ (.got _) .. => false | .credit _ n .. => idle s (CoreLeakView.ref s n).1.cls
  | .send .. | .nop | .reveal (.pk _) | .reveal (.note _) => true
  | _ => false
def Pl (s : CoreLeakView.S) (f : Form) : Prop := ∃ r, (s.t.plan r).no = 0 ∧ f.p.acts = (s.t.plan r).part.acts ∧ f.p.f = 2 * r
structure InvTab (t : AllowedLeakage.Tab) (s : CoreLeakView.S) : Prop where
  n : t.nodes.map (fun n => (n.ep, n.fs.map c0)) = s.t.nodes.map fun n => (n.ep, n.fs)
  c : t.credits = s.t.credits
  f : ∀ n ∈ s.t.nodes, ∀ f ∈ n.fs, Pl s f
  u : ∀ r (i : Nat) a r' (i' : Nat) a', (s.t.plan r).part.acts[i]? = some a → (s.t.plan r').part.acts[i']? = some a' → a.spend = true → a'.spend = true → a.n.cls = a'.n.cls → r = r' ∧ i = i'
  k : ∀ r, (s.t.plan r).no = 0 → (ax s r).cap = (s.t.plan r).q.cap
variable {g : CoreLeakView.Dial} {t : AllowedLeakage.Tab} {s : CoreLeakView.S}
theorem node_mem {f} (b) (m : f ∈ (s.t.node b).fs) : ∃ n ∈ s.t.nodes, f ∈ n.fs := by
  unfold Tab.node at m; cases e : s.t.nodes[b]? <;> rw [e] at m; cases m; exact ⟨_, List.mem_of_getElem? e, m⟩
theorem idle_no {c r a} (i : idle s c = true) (m : a ∈ (s.t.plan r).part.acts) (p : a.spend = true) : a.n.cls ≠ c := by
  unfold Tab.plan at m; cases e : s.t.plans[r]? <;> rw [e] at m; cases m
  simpa [p] using List.all_eq_true.1 (List.all_eq_true.1 i _ (List.mem_of_getElem? e)) a m
def kap : AllowedLeakage.Nm → Nat × Nat | .nf _ c _ _ => (0, c) | .cm i | .pad i => (1, i) | _ => (2, 0)
def kaA (a : AllowedLeakage.Act) : Nat × Nat := if a.spend then (0, 2 * a.n.cls) else (1, a.n.id)
theorem words_eq (f : Form) : ∃ w : AllowedLeakage.Act → Nat × AllowedLeakage.Nm × AllowedLeakage.Nm, CoreLeakView.words f = f.p.acts.map w ∧ ∀ a, kap (w a).2.1 = kaA a ∧ kap (w a).2.2 = kaA a :=
  ⟨_, rfl, fun a => by
    have : nfc onCore a.n = 2 * a.n.cls := by unfold nfc; split <;> rfl
    unfold pair kaA; rw [this]; split <;> exact ⟨rfl, rfl⟩⟩
theorem win_ok (T) : ∀ (ys : List (Nat × AllowedLeakage.Nm × AllowedLeakage.Nm)) (old : List (Nat × AllowedLeakage.Nm)), (∀ y ∈ ys, kap y.2.2 = kap y.2.1 ∧ ∀ z ∈ old, kap z.2 ≠ kap y.2.1) → ys.Pairwise (kap ·.2.1 ≠ kap ·.2.1) →
    (ys.foldl (fun (a : List (Nat × AllowedLeakage.Nm) × Bool) y => (CoreLeakView.files g T y ++ a.1, a.2 && !a.1.contains (y.1, y.2.1) && !a.1.contains (y.1 + 1, y.2.2))) (old, true)).2 = true
  | [], _, _, _ => rfl
  | y :: ys, old, a, b => by
    have k := a y (.head _); have b := List.pairwise_cons.1 b
    rw [List.foldl_cons, Bool.eq_false_iff.2 fun c => k.2 _ (List.contains_iff_mem.1 c) rfl, Bool.eq_false_iff.2 fun c => k.2 _ (List.contains_iff_mem.1 c) k.1]
    refine win_ok T ys _ (fun x m => ⟨(a x (.tail _ m)).1, fun z q => (List.mem_append.1 q).elim (fun q => ?_) ((a x (.tail _ m)).2 z)⟩) b.2
    rcases List.mem_cons.1 (List.mem_filter.1 q).1 with rfl | q; exact b.1 x m
    cases List.mem_singleton.1 q; exact k.1 ▸ b.1 x m
variable (h : InvRun t s) (j : InvTab t s)
include h j
theorem chain_eq (b) : (t.chain b).map (fun n => (n.ep, n.fs.map c0)) = (s.t.chain b).map fun n => (n.ep, n.fs) := by
  simp only [Tab.chain, path_eq h.n, List.map_map]; refine List.map_congr_left fun a _ => ?_
  have := congrArg (·[a]?) j.n; simp only [List.getElem?_map] at this; simp only [Function.comp, Tab.node]
  cases p : t.nodes[a]? <;> cases q : s.t.nodes[a]? <;> simp [p, q] at this ⊢; rfl; exact this
theorem born_eq (b n) : t.born b n = s.t.born b n := by
  have := congrArg (fun l : List (Nat × List Form) => (l.filter (·.2.any fun f => (tags f).contains (.cm n.id))).map (·.1)) (chain_eq h j b)
  simp only [List.filter_map, List.map_map, Function.comp_def, List.any_map] at this; exact this
theorem cred_eq (b a n) : t.credited b a n = s.t.credited b a n := by simp only [Tab.credited, j.c, path_eq h.n]
theorem unspent {b n} (k : ∀ m ∈ s.t.nodes, ∀ f ∈ m.fs, ∀ r, f.p.f = 2 * r → ∀ a ∈ (s.t.plan r).part.acts, a.spend = true → a.n.cls ≠ n.cls) : CoreLeakView.spent s b n = false :=
  Bool.eq_false_iff.2 fun c => by
    simp only [CoreLeakView.spent, Tab.chain, List.any_eq_true, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at c
    obtain ⟨_, ⟨i, _, rfl⟩, f, m, a, u, v⟩ := c; obtain ⟨x, y, z⟩ := node_mem i m; obtain ⟨r, _, p, q⟩ := j.f x y f z
    exact k x y f z r q a (p ▸ u) v.1.1 v.2
theorem ka_inj {r r'} {i i' : Nat} {a a'} (n : (s.t.plan r).no = 0) (n' : (s.t.plan r').no = 0) (p : (s.t.plan r).part.acts[i]? = some a) (p' : (s.t.plan r').part.acts[i']? = some a')
    (e : kaA a = kaA a') : r = r' ∧ i = i' := by
  have P := h.ok.plan r n; have P' := h.ok.plan r' n'
  obtain ⟨_, _, x, _, y⟩ := P.act i a (by rw [P.q]; exact p); obtain ⟨_, _, x', _, y'⟩ := P'.act i' a' (by rw [P'.q]; exact p')
  unfold kaA at e; split at e <;> split at e <;> simp only [Prod.mk.injEq, true_and, Nat.reduceEqDiff, false_and] at e
  · exact j.u _ _ _ _ _ _ p p' ‹_› ‹_› (by omega)
  · obtain ⟨k, _, _, _, z, w, _⟩ := y (by simpa [x] using ‹¬a.spend = true›); obtain ⟨k', _, _, _, z', w', _⟩ := y' (by simpa [x'] using ‹¬a'.spend = true›)
    rw [w, w'] at e; simp only [mkNote] at e
    have := (cp_inj (cp_inj (Nat.eq_of_mul_eq_mul_left (by decide) e)).1).1; have := cp_inj (show cp (2 * r) k = cp (2 * r') k' by omega)
    obtain rfl : r = r' := by omega
    cases this.2; exact ⟨rfl, Option.some.inj (z.symm.trans z')⟩
omit j in
theorem ent_pl {v y} (n : (t.pack v).2 = 0) (m : y ∈ CoreLeakView.ents s v) : Pl s y.1 := by
  rw [ents_eq h.k n] at m; obtain ⟨f, m', rfl⟩ := List.mem_map.1 m; obtain ⟨r, c, e, _⟩ := ((h.k.2.2 v).2.2.2 n).2.2.2.2 f m'
  have P := h.ok.plan r c.1; exact ⟨r, c.1, by rw [e]; exact (congrArg Plan.acts P.q :), by rw [e]; exact P.f.1⟩
theorem min_ok {b par e packs fm hon ok} (f : fitE g t s (.block b par e packs fm hon ok) = true) (z : ∀ v ∈ packs, (t.pack v).2 = 0)
    (a : t.minable par e (packs.map fun v => (t.pack v).1) = 0) : CoreLeakView.minable g s par (packs.map (CoreLeakView.ents s)) = 0 := by
  simp only [fitE] at f; obtain ⟨f, -⟩ := Bool.and_eq_true_iff.1 f; obtain ⟨f, f3⟩ := Bool.and_eq_true_iff.1 f; obtain ⟨f1, f2⟩ := Bool.and_eq_true_iff.1 f
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at f3
  have fk : (packs.map (CoreLeakView.ents s)).flatten.map (·.1) = ((packs.map fun v => (t.pack v).1).flatMap (·.forms)).map c0 := by
    simp only [List.flatMap_map, List.map_flatMap, List.map_flatten, List.map_map]
    exact congrArg List.flatten (List.map_congr_left fun v m => by simp only [Function.comp, ents_eq h.k (z v m), List.map_map]; rfl)
  have pl : ∀ f ∈ (packs.map (CoreLeakView.ents s)).flatten.map (·.1), Pl s f := List.forall_mem_map.2 fun y m => by
    obtain ⟨_, u, m⟩ := List.mem_flatten.1 m; obtain ⟨v, u', rfl⟩ := List.mem_map.1 u; exact ent_pl h (z v u') m
  have df : ∀ {f f'}, Pl s f → Pl s f' → f.p.f ≠ f'.p.f → ∀ y ∈ CoreLeakView.words f, ∀ y' ∈ CoreLeakView.words f', kap y.2.1 ≠ kap y'.2.1 ∧ kap y.2.2 ≠ kap y'.2.1 := by
    rintro f f' ⟨r, n, p, q⟩ ⟨r', n', p', q'⟩ d y m y' m'
    obtain ⟨w, e, k⟩ := words_eq f; obtain ⟨w', e', k'⟩ := words_eq f'
    obtain ⟨x, u, rfl⟩ := List.mem_map.1 (e ▸ m); obtain ⟨x', u', rfl⟩ := List.mem_map.1 (e' ▸ m')
    obtain ⟨i, u⟩ := List.getElem?_of_mem (p ▸ u); obtain ⟨i', u'⟩ := List.getElem?_of_mem (p' ▸ u')
    rw [(k x).1, (k x).2, (k' x').1, and_self]; exact fun c => d (by rw [q, q', (ka_inj h j n n' u u' c).1])
  have a := ((DeliverySim.why_zero.1 a).1 _ (.tail _ (.tail _ (.head _)))).resolve_right nofun
  refine DeliverySim.why_zero.2 ⟨?_, nofun⟩
  simp only [List.forall_mem_cons]
  refine ⟨.inl f1, .inl (Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 (List.forall_mem_map.2 fun v m => ?_)))), .inl (win_ok _ _ _ (fun y m => ?_) ?_), .inl f2, .inl ?_, nofun⟩
  · rw [ents_eq h.k (z v m)]; cases (t.pack v).1.forms <;> simp [CoreLeakView.oneAnc]
  · obtain ⟨f, u, m⟩ := List.mem_flatMap.1 m
    refine ⟨by obtain ⟨w, e, k⟩ := words_eq f; obtain ⟨x, _, rfl⟩ := List.mem_map.1 (e ▸ m); rw [(k x).1, (k x).2], fun x q => ?_⟩
    simp only [List.mem_flatMap] at q; obtain ⟨n, c, y', ⟨f', d, e⟩, q⟩ := q
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 c; obtain ⟨o, o1, o2⟩ := node_mem i d
    have := df (j.f o o1 f' o2) (pl f u) (f3.2 _ c f' d f u).symm y' e y m
    rcases List.mem_cons.1 (List.mem_filter.1 q).1 with rfl | q; exact this.1
    cases List.mem_singleton.1 q; exact this.2
  · refine List.pairwise_flatMap.2 ⟨fun f u => ?_, (List.pairwise_map.1 f3.1).imp_of_mem fun u u' d y m y' m' => (df (pl _ u) (pl _ u') d y m y' m').1⟩
    obtain ⟨w, e, k⟩ := words_eq f; obtain ⟨r, n, p, _⟩ := pl f u
    rw [e, List.pairwise_map, p, List.pairwise_iff_getElem]; intro i i' _ _ l c; rw [(k _).1, (k _).1] at c
    exact Nat.ne_of_lt l (ka_inj h j n n (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) c).2
  · have c := congrArg (fun l : List (Nat × List Form) => (l.flatMap (·.2)).map (·.p.ext.coin)) (chain_eq h j par)
    have l : (t.chain par).length - 1 = CoreLeakView.ht s par := by simp [Tab.chain, CoreLeakView.ht, path_eq h.n]
    simp only [List.flatMap_map, ← List.map_flatMap, List.map_map] at c
    simp only [fk, List.map_append, ← c, List.map_map, List.all_map, Bool.and_eq_true, List.all_eq_true, l, Function.comp] at a ⊢
    exact ⟨a.1, fun f m => ⟨(a.2 f m).1.2, (a.2 f m).2⟩⟩
end LedgerRules.Priv.TallyMatch
