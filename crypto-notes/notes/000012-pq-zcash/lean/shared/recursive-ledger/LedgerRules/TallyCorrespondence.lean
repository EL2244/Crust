import LedgerRules.ReductionClassTest
/-! Which runs pass corBase: the game's tally and the design's ledger side by side. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
def c0 (f : Form) : Form := cvG f.p.ext.till f
def Fo0 (s : CoreLeakView.S) (f : Form) : Prop := ∃ r, ClN s r ∧ c0 f = CoreLeakView.formOf s r f.e f.fee ∧ f.fee ≤ (qK s r).cap
def PE (x y : PlanR) (a : CoreLeakView.Aux) : Prop := x.q = y.q ∧ x.part = y.part ∧ x.closed = y.closed ∧ x.no = y.no ∧ ((x.signed > 0 → x.closed = true) ∧ (x.signed > 0 ↔ y.signed > 0) ∧ x.got = []) ∧
  (x.no ≠ 0 → x.part.acts = [] ∧ x.closed = false) ∧
  (x.no = 0 → x.fee = true ∧ x.mixed = false ∧ a.slot = (List.range x.part.acts.length).map some ∧ x.part.acts.filter (!·.spend) = x.part.acts.drop a.ins)
def KE (s : CoreLeakView.S) (x y : Stamp × Nat) (l : List Nat) : Prop := (x.2 = 0 ↔ y.2 = 0) ∧ x.1.own = [] ∧ y.1.own = [] ∧ (x.2 = 0 → y.1.forms = x.1.forms.map c0 ∧
  l = x.1.forms.map (fun _ => CoreLeakView.cls s x.1.anchor) ∧ (y.1.anchor = CoreLeakView.cls s x.1.anchor ∧ x.1.forms ≠ []) ∧ x.1.anchor < s.t.nodes.length ∧ ∀ f ∈ x.1.forms, Fo0 s f)
variable (t : AllowedLeakage.Tab) (s : CoreLeakView.S)
def IP : Prop := t.plans.length = s.t.plans.length ∧ (∀ x ∈ t.plans, tapeOf x.src < t.out.length + 2) ∧ ∀ k, PE (t.plan k) (s.t.plan k) (ax s k)
def IK : Prop := t.packs.length = s.t.packs.length ∧ s.anc.length = s.t.packs.length ∧ ∀ v, KE s (t.pack v) (s.t.pack v) (s.anc.getD v [])
def IN : Prop := t.nodes.map (·.path) = s.t.nodes.map (·.path) ∧ (∀ n ∈ s.t.nodes, ∀ a ∈ n.path, a < s.t.nodes.length) ∧ 0 < s.t.nodes.length ∧
  s.t.nodes.map (fun n => (n.cls, n.sig.1, n.sig.2.2)) = t.out.reverse.foldl cstep [(0, 0, [])]
def IB : Prop := t.inbox = s.t.inbox ∧ t.bad = s.t.bad ∧ t.got = [] ∧ s.t.got = [] ∧ s.seeds = []
structure InvRun : Prop where
  ok : SOk s
  p : IP t s
  k : IK t s
  n : IN t s
  b : IB t s
def Ag (cl : Nat → Nat) : Prop := ∀ a, a < s.t.nodes.length → cl a = CoreLeakView.cls s a
def rlOf (u z : LEv) (v : Nat) : Nat := (((rels u).zip (rels z)).lookup v).getD v
/-- the tally's event u, the kind k; the recursive design's event z and item e -/
def Rl (g : CoreLeakView.Dial) (op : Bool) (u : LEv) (k : Nat) (z : LEv) (e : CoreLeakView.Ex) : Prop := (∀ cl, Ag s cl → eqB z (cv g cl (rlOf u z) u) = true) ∧
  (op = false → pubE u = true → exOk (u, k) e = true) ∧ (∀ f ∈ bF [u], Fo0 s f) ∧ ∀ c, .seed c ∉ flat u
variable {t s} {t' : AllowedLeakage.Tab} {s' : CoreLeakView.S} {g : CoreLeakView.Dial} {op : Bool}
theorem Fo0.mono (l : SLe s s') {f} : Fo0 s f → Fo0 s' f := fun ⟨r, c, e, b⟩ => by
  have := l r (no_lt c.1); dsimp only at this
  have q := this.2.2.2.2.2 c.1 c.2
  exact ⟨r, ⟨this.1.trans c.1, q.1⟩, by rw [e]; simp only [CoreLeakView.formOf, q.2], by simpa only [qK, q.2] using b⟩
theorem cls_app {l} (e : s'.t.nodes = s.t.nodes ++ l) {a} (h : a < s.t.nodes.length) : CoreLeakView.cls s' a = CoreLeakView.cls s a := by
  simp only [CoreLeakView.cls, Tab.node, e, List.getElem?_append_left h]
theorem Rl.mono (l : SLe s s') {m} (e : s'.t.nodes = s.t.nodes ++ m) {u k z x} (h : Rl s g op u k z x) : Rl s' g op u k z x :=
  ⟨fun cl a => h.1 cl fun i b => (a i (by rw [e, List.length_append]; omega)).trans (cls_app e b), h.2.1, fun f m => (h.2.2.1 f m).mono l, h.2.2.2⟩
theorem IP.frame (h : IP t s) (a : t'.plans = t.plans) (b : s'.t.plans = s.t.plans) (c : s'.aux = s.aux) (d : t.out.length ≤ t'.out.length) : IP t' s' :=
  ⟨by rw [a, b, h.1], fun x m => by have := h.2.1 x (a ▸ m); omega, fun k => by simp only [Tab.plan, ax, a, b, c]; exact h.2.2 k⟩
theorem IP.set (h : IP t s) {r x y} (a : t'.plans = t.plans.set r x) (b : s'.t.plans = s.t.plans.set r y) (c : s'.aux = s.aux) (d : t.out.length ≤ t'.out.length)
    (e : x.src = (t.plan r).src) (p : PE x y (ax s r)) : IP t' s' := by
  refine ⟨by simp [a, b, h.1], fun z m => ?_, fun k => ?_⟩
  · by_cases l : r < t.plans.length
    · rcases List.mem_or_eq_of_mem_set (a ▸ m) with m | rfl
      · have := h.2.1 z m; omega
      · have := h.2.1 _ (List.getElem_mem l); simp [Tab.plan, l] at e; rw [e]; omega
    · rw [a, List.set_eq_of_length_le (by omega)] at m; have := h.2.1 z m; omega
  · have := h.2.2 k; simp only [Tab.plan, ax, a, b, c, List.getElem?_set, h.1] at this ⊢
    by_cases e : r = k <;> by_cases l : r < s.t.plans.length <;> simp only [e, l, if_true, if_false] <;> (try exact this)
    · subst e; simp only [l, if_true]; exact p
    · subst e; simpa only [l, if_false, List.getElem?_eq_none (Nat.le_of_not_lt l), List.getElem?_eq_none (h.1 ▸ Nat.le_of_not_lt l)] using this
theorem KE.mono (l : SLe s s') {m} (e : s'.t.nodes = s.t.nodes ++ m) {x y a} (h : KE s x y a) : KE s' x y a := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun n => ?_⟩; obtain ⟨d, f, i, j, k⟩ := h.2.2.2 n; rw [cls_app e j]
  exact ⟨d, f, i, by rw [e, List.length_append]; omega, fun f m => (k f m).mono l⟩
theorem IK.frame (h : IK t s) (l : SLe s s') {m} (e : s'.t.nodes = s.t.nodes ++ m) (a : t'.packs = t.packs) (b : s'.t.packs = s.t.packs) (c : s'.anc = s.anc) : IK t' s' :=
  ⟨by rw [a, b, h.1], by rw [b, c, h.2.1], fun v => by simp only [Tab.pack, a, b, c]; exact (h.2.2 v).mono l e⟩
theorem IK.add (h : IK t s) (l : SLe s s') (e : s'.t.nodes = s.t.nodes) {x y z} (a : t'.packs = t.packs ++ [x]) (b : s'.t.packs = s.t.packs ++ [y]) (c : s'.anc = s.anc ++ [z])
    (k : KE s x y z) : IK t' s' := by
  refine ⟨by simp [a, b, h.1], by simp [b, c, h.2.1], fun v => KE.mono l (m := []) (by simp [e]) ?_⟩
  have := h.2.2 v; simp only [Tab.pack, a, b, c, List.getD_eq_getElem?_getD, List.getElem?_append, h.1, h.2.1] at this ⊢
  split
  · exact this
  · rename_i n; cases v - s.t.packs.length
    · exact k
    · rwa [List.getElem?_eq_none (by rw [h.1]; omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [h.2.1]; omega)] at this
theorem IN.frame (h : IN t s) {z} (a : t'.nodes = t.nodes) (b : s'.t.nodes = s.t.nodes) (c : t'.out = z :: t.out) (d : bss z = none) : IN t' s' := by
  unfold IN; rw [a, b, c, List.reverse_cons, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil, cstep, d]; exact h
theorem path_eq (h : IN t s) (a) : (t.node a).path = (s.t.node a).path := by
  have := congrArg (·[a]?) h.1; simp only [List.getElem?_map] at this; unfold Tab.node
  cases p : t.nodes[a]? <;> cases q : s.t.nodes[a]? <;> simp [p, q] at this ⊢; exact this
theorem ref_eq (h : InvRun t s) (i) : t.ref i = CoreLeakView.ref s i := by
  cases i with
  | got k => simp only [CoreLeakView.ref, Tab.ref, h.b.2.2.1, h.b.2.2.2.1]
  | chg r f =>
    obtain ⟨a, _, c, d, _, e, k⟩ := h.p.2.2 r; simp only [CoreLeakView.ref, Tab.ref, CoreLeakView.chgAt, ← a, ← c, ← d]
    by_cases n : (t.plan r).no = 0
    · simp [n, (k n).1, Tab.takes]
    · simp [(e n).2]
  | out r i =>
    obtain ⟨_, b, _, d, _, e, k⟩ := h.p.2.2 r; simp only [CoreLeakView.ref, Tab.ref, ← b, ← d]
    by_cases n : (t.plan r).no = 0
    · have z := (k n).2.2.1; simp only [ax] at z k; rw [z, (k n).2.2.2, List.getElem?_drop]; generalize (s.aux.getD r default).ins + i = j
      by_cases l : j < (t.plan r).part.acts.length <;> simp [l, n, Tab.takes]
    · simp [(e n).1]
theorem made_c0 (l : List Form) : (l.map c0).flatMap made = l.flatMap made := by rw [List.flatMap_map]; rfl
theorem ents_eq (h : IK t s) {v} (n : (t.pack v).2 = 0) : CoreLeakView.ents s v = (t.pack v).1.forms.map fun f => (c0 f, CoreLeakView.cls s (t.pack v).1.anchor) := by
  obtain ⟨d, e, _⟩ := (h.2.2 v).2.2.2 n; rw [CoreLeakView.ents, d, e, List.zip_map']
theorem shown_eq (h : IK t s) {cl rl v} (a : Ag s cl) (n : (t.pack v).2 = 0) (r : rl (t.pack v).1.rel = (s.t.pack v).1.rel) : CoreLeakView.shownPack g s v = cvS g cl rl (t.pack v).1 := by
  obtain ⟨_, b, c, k⟩ := h.2.2 v; obtain ⟨_, _, i, j, _⟩ := k n
  unfold CoreLeakView.shownPack cvS; rw [ents_eq h n, a _ j, r, b, ← c, ← i.1, List.map_map]; rfl
theorem anc_A (h : IK t s) (v) : t.anc onA (t.pack v).1 = (t.pack v).1 := by unfold Tab.anc; rw [(h.2.2 v).2.1]; rfl
theorem eqB_rfl (z) : eqB z z = true := by simp [eqB]
theorem emit_A (t : AllowedLeakage.Tab) (x no) : t.emit? onA x no = t.emit (if no = 0 then x else .no x.to) := by
  unfold Tab.emit?; by_cases n : no = 0 <;> simp only [n, decide_true, decide_false, Bool.true_or, if_true, if_false] <;> rfl
theorem rl_plain {u k x} (a : ∀ cl rl, cv g cl rl u = u) (b : pubE u = true → exOk (u, k) x = true) (c : bss u = none) (d : ∀ c, .seed c ∉ flat u) : Rl s g op u k u x :=
  ⟨fun _ _ => by rw [a]; exact eqB_rfl _, fun _ => b, by simp [bF, c], d⟩
theorem rl_op {u k x z} (a : ∀ cl rl, Ag s cl → cv g cl rl u = z) (b : op = false → pubE u = false) (c : bss u = none) (d : ∀ c, .seed c ∉ flat u) : Rl s g op u k z x :=
  ⟨fun _ h => by rw [a _ _ h]; exact eqB_rfl _, fun o p => by simp [b o] at p, by simp [bF, c], d⟩
end LedgerRules.Priv.TallyMatch
