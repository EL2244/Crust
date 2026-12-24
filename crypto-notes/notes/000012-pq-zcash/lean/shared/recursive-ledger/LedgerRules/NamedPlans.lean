import LedgerRules.PlanWorld
import LedgerRules.SimulationFrameLemmas
/-! From SimP to names: every named note is the note its name builds; every plan is Named. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
def dfl : Note Term := ⟨.nil, .nil, .nil, 0⟩
noncomputable def realN (w : World (cD lt P two Kc)) (s : CoreLeakView.S) (c : Nat) : Note Term := match srcK s c with
  | .out r t => ((w.plan? (r / 2)).bind fun x => ((x.plan.q.cells.flatMap (·.acts))[t]?).map (·.nt)).getD dfl
  | .fee r => ((w.plan? (r / 2)).bind fun x => x.plan.q.chg (symOps lt) P).getD dfl
  | .adv => ((w.got[s.t.got.findIdx (·.2.cls = c)]? : Option (Note Term))).getD dfl
def hkW (w : World (cD lt P two Kc)) (i : Nat) : Term := w.hkeys.getD (i - 1) (.adv 0)
noncomputable def B0 (w : World (cD lt P two Kc)) (s : CoreLeakView.S) : Base := baseK s P.C (fun c => (realN w s c).psi) (fun c => (realN w s c).rcm) (hkW w)
theorem fm_get {α : Type} (L : List α) : ∀ l : List Nat, (∀ i ∈ l, i < L.length) → ∀ t : Nat, (l.filterMap (L[·]?))[t]? = (l[t]?).bind (L[·]?)
  | [], _, _ => by simp
  | a :: l, b, t => by have := b a (by simp); cases t <;> simp [this, fm_get L l fun i m => b i (by simp [m])]
section
variable {ks : Acct → PK Term} {q : Req (Note Term) Term} {d : Draft Term}
theorem items_len : (items lt ks q d).length = q.ins.length + q.outs.length := by simp [items]
theorem items_in {i : Nat} {y} (e : q.ins[i]? = some y) : (items lt ks q d)[i]? = some (spI lt ks d y i) := by
  obtain ⟨l, rfl⟩ := List.getElem?_eq_some_iff.1 e; unfold items; rw [List.getElem?_append_left (by simpa using l)]; simp [l]
theorem items_out {j : Nat} {y} (e : q.outs[j]? = some y) : (items lt ks q d)[q.ins.length + j]? = some (ouI d y j) := by
  unfold items; rw [List.getElem?_append_right (by simp)]; simp [e]
theorem outs_get {α β : Type} (l : List α) (g : α → Nat → β) (j : Nat) : ((l.zipIdx.map fun y => some (g y.1 y.2))[j]?).join = (l[j]?).map (g · j) := by
  rw [List.getElem?_map, List.getElem?_zipIdx]; cases l[j]? <;> simp
end
theorem cmp_len {α β : Type} : ∀ (S : List (Option β)) (A : List (Option α)), (∀ i : Nat, (S[i]?.join).isSome = (A[i]?.join).isSome) →
    (S.filterMap id).length = (A.filterMap id).length
  | [], [], _ => rfl
  | [], x :: A, a => by have z := a 0; cases x; exact cmp_len [] A fun i => a (i + 1); cases z
  | y :: S, [], a => by have z := a 0; cases y; exact cmp_len S [] fun i => a (i + 1); cases z
  | y :: S, x :: A, a => by have := a 0; have := cmp_len S A fun i => a (i + 1); cases x <;> cases y <;> simp_all
theorem all2_at {R : α → β → Prop} {l m} (h : All2 R l m) : ∀ (i : Nat) a, l[i]? = some a → ∃ b, m[i]? = some b ∧ R a b := by
  induction h with
  | nil => intro _ _ e; simp at e
  | cons p _ ih => intro i a e; cases i with | zero => cases e; exact ⟨_, rfl, p⟩ | succ i => exact ih i a e
theorem half (k : Nat) : 2 * k / 2 = k := by omega
variable {w : World (cD lt P two Kc)} {s : CoreLeakView.S} (hP : P.Ok) (h : SimP (symEnv accts roles lt) w s)
include hP
theorem pk_eq (a : Acct) : pkOf (cD lt P two Kc) (symEnv accts roles lt) a = pkT a.1 a.2 := by
  show PK.pk (symOps lt) P (keysOf lt a.1 a) = _; simp only [PK.pk, u, hP.on]; rfl
theorem key_pk {n k} (e : KeyM (symEnv accts roles lt) w n k) : (B0 w s).tw.pkw n = k := by
  unfold LeakWd.pkw; cases q : n.key with
  | some a => have := List.find?_some (e.1.trans q); rw [pk_eq hP] at this; simpa using this
  | none =>
    obtain ⟨m, z⟩ := e.2 q
    show w.hkeys.getD (n.hk - 1) _ = k; simp [z, List.idxOf_lt_length_of_mem m]
include h
theorem has_plan {k} (n : (s.t.plan k).no = 0) : ∃ x, w.plan? k = some x := Option.ne_none_iff_exists'.1 fun e => h.no k e n
theorem run_of {k x} (e : w.plan? k = some x) : runK s (2 * k) := ⟨by omega, by rw [half]; exact (h.yes k x e).st.1⟩
theorem its_at {k x t d o i j} (e : w.plan? k = some x) (f : Lk s k x t d o) (z : sl (ax s k) i = some j) : (d.acts.filterMap id)[j]? = d.acts[i]?.join :=
  (cmp_get _ _ 0 _ f.fold (List.range_eq_range' ▸ (h.ok.plan k (h.yes k x e).st.1).slot.1.1) i j z).2
theorem its_len {k x t d o} (e : w.plan? k = some x) (f : Lk s k x t d o) : (d.acts.filterMap id).length = (s.t.plan k).q.acts.length := by
  rw [← cmp_len _ _ f.fold, (h.ok.plan k (h.yes k x e).st.1).slot.1.1, List.length_range]
theorem wire_pt {k x t d o} (e : w.plan? k = some x) (f : Lk s k x t d o) (j : Nat) :
    (wire d o)[j]? = ((ordK s k)[j]?).bind ((d.acts.filterMap id)[·]?) := by
  rw [← fm_get _ _ fun i m => its_len hP h e f ▸ List.mem_range.1 ((ord_perm h.ok (h.yes k x e).st.1).mem_iff.1 m), f.ord, List.filterMap_filterMap]
  refine congrArg (fun g => (o.filterMap g)[j]?) (funext fun i => ?_)
  have := f.fold i; cases z : sl (ax s k) i with
  | none => rw [z] at this; exact Option.not_isSome_iff_eq_none.1 (by simp [← this])
  | some c => exact (its_at hP h e f z).symm
omit h in
theorem out_at {k x t d o} (e : w.plan? k = some x) (f : PlanLayout.From x t d o) (j : Nat) : noteAt w (.out k j) = (d.acts[x.req.ins.length + j]?.join).map (·.1.nt) := by
  simp only [noteAt, e, Option.bind_some]; exact (from_O hP f).2 j
theorem out_item {k x t d o i j} (e : w.plan? k = some x) (f : Lk s k x t d o) (z : sl (ax s k) (x.req.ins.length + j) = some i) :
    ∃ y, x.req.outs[j]? = some y ∧ d.acts[x.req.ins.length + j]?.join = some (ouI d y j) := by
  have a := f.fold (x.req.ins.length + j); rw [z] at a; obtain ⟨it, b⟩ := Option.isSome_iff_exists.1 a.symm
  obtain ⟨y, c, v⟩ := Option.bind_eq_some_iff.1 (((from_O hP f.f).1.out j).symm.trans b); split at v <;> cases v; exact ⟨y, c, b⟩
theorem chg_at {k x t d o} (e : w.plan? k = some x) (f : PlanLayout.From x t d o) : x.plan.q.chg (symOps lt) P = some ((B0 w s).tw.kn (s.t.plan k).q.chg) ∧
    ∀ j, ChainCircuits.atFee ((B0 w s).tw.kn (s.t.plan k).q.chg) j = (B0 w s).tw.kn (CoreLeakView.chgAt (s.t.plan k).q j) := by
  have p := h.ok.plan k (h.yes k x e).st.1; obtain ⟨key, hk, c⟩ := p.chg
  have v : (s.t.plan k).q.chg.v = (s.t.plan k).q.cap := by rw [c]; rfl
  have z : srcK s (s.t.plan k).q.chg.cls = .fee (2 * k) := (src_fee h.ok).2 ⟨run_of hP h e, by rw [c]; rfl⟩
  have a := (from_acts hP f).2.2; have D := (from_O hP f).1
  have r : realN w s (s.t.plan k).q.chg.cls = ⟨d.chg, x.plan.prev.cell (val (symOps lt)) P, coC d.ck (ordT d o) 0, d.w⟩ := by
    unfold realN; rw [z]; dsimp only; rw [half, e, Option.bind_some, a]; rfl
  refine ⟨?_, fun j => ?_⟩
  · rw [a]; show _ = some (⟨_, (realN w s _).psi, (realN w s _).rcm, _⟩ : Note Term)
    rw [r, key_pk hP (h.more.plan k x e).chg, f.run.D.au.2.2.2, D.w.1, v, ← (h.more.plan k x e).cap]; rfl
  · have : (uu (s.t.plan k).q.chg.v).toNat = (s.t.plan k).q.cap := by have := p.cap.2; rw [v]; simp only [uu, UInt64.toNat_ofNat']; omega
    show (⟨_, _, _, uu ((uu _).toNat - j)⟩ : Note Term) = _; rw [this]; rfl
theorem nm_kn {n m} (a : NM w s n m) : (B0 w s).tw.kn n = m ∧ KeyM (symEnv accts roles lt) w n m.pk := by
  obtain ⟨i, a, b⟩ := a
  cases i with
  | got k =>
    obtain ⟨y, p, rfl⟩ := ref_got.1 a; have my := List.mem_of_getElem? p; obtain ⟨_, q, ky, v⟩ := all2_at h.got.m k y p; cases b.symm.trans q
    have l : s.t.got.findIdx (·.2.cls = y.2.cls) < s.t.got.length := List.findIdx_lt_length.2 ⟨y, my, by simp⟩
    obtain ⟨n, t, _⟩ := all2_at h.got.m _ _ (List.getElem?_eq_getElem l)
    have e := (h.got.cls _ k _ n y m (List.getElem?_eq_getElem l) t p b).1 (of_decide_eq_true (List.findIdx_getElem (w := l)))
    have r : realN w s y.2.cls = n := by unfold realN; rw [src_adv h.ok (got_cls h.ok my)]; exact congrArg (Option.getD · dfl) t
    have km : KeyM (symEnv accts roles lt) w y.2 m.pk := ⟨ky, fun z => by obtain ⟨_, _, _, _, u, _⟩ := (h.ok.got y my).1; rw [u] at z; cases z⟩
    simp only [Prod.mk.injEq] at e; refine ⟨?_, km⟩
    show (⟨_, (realN w s _).psi, (realN w s _).rcm, _⟩ : Note Term) = _; rw [r, key_pk hP km, e.2.1, e.2.2, ← v]
  | out k j =>
    obtain ⟨no, i, y, z0, p, rfl⟩ := (ref_outO h.ok).1 a; obtain ⟨x, e⟩ := has_plan hP h no
    have N := h.more.plan k x e; obtain ⟨t, d, od, f⟩ := N.frm; have ge := (h.ok.plan k no).ge z0; rw [N.len.1] at z0
    obtain ⟨o, q, it⟩ := out_item hP h e f z0; rw [out_at hP e f.f, it] at b; cases b
    obtain ⟨_, yi, sp, _⟩ := (h.ok.plan k no).act _ _ p
    obtain ⟨c, wc⟩ := wire_has h.ok no p; have oc := (wire_inv h.ok wc).2.1; rw [half, yi] at oc
    obtain ⟨v, ky, _⟩ := N.outs j o i y q z0 p
    have z : srcK s y.n.cls = .out (2 * k) c := (src_out h.ok).2 ⟨y, wc, sp.trans (decide_eq_false (Nat.not_lt.2 ge)), rfl⟩
    have r : realN w s y.n.cls = (ouI d o j).1.nt := by
      unfold realN; rw [z]; dsimp only
      rw [half, e, Option.bind_some, (from_acts hP f.f).1, List.getElem?_map, wire_pt hP h e f, oc, Option.bind_some, its_at hP h e f z0, it]; rfl
    refine ⟨?_, ky⟩
    show (⟨_, (realN w s _).psi, (realN w s _).rcm, _⟩ : Note Term) = _; rw [r, key_pk hP ky, v]; rfl
  | chg k j =>
    simp only [CoreLeakView.ref, Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at a; obtain ⟨rfl, no, _⟩ := a
    obtain ⟨x, e⟩ := has_plan hP h no; have N := h.more.plan k x e; obtain ⟨t, d, _, f, _⟩ := N.frm
    simp only [noteAt, e, Option.bind_some] at b; split at b <;> try cases b
    have b : ((x.plan.q.chg (symOps lt) P).toList.map (ChainCircuits.atFee · j)).head? = some m := b
    rw [(chg_at hP h e f).1] at b; cases b
    exact ⟨((chg_at hP h e f).2 j).symm, by show KeyM _ w _ ((B0 w s).tw.pkw _); rw [key_pk hP N.chg]; exact N.chg⟩
theorem item_eq {k x t d o} (e : w.plan? k = some x) (f : Lk s k x t d o) (i : Nat) : ((d.acts.filterMap id)[i]?).map (fun y => (y.1.sp, y.1.nt)) =
    ((s.t.plan k).q.acts[i]?).map fun a => (a.spend, (B0 w s).tw.kn a.n) := by
  have N := h.more.plan k x e; have no := (h.yes k x e).st.1; have K := h.ok.plan k no
  by_cases l : i < (s.t.plan k).q.acts.length
  · have p := List.getElem?_eq_getElem l; obtain ⟨_, _, sp, _, ou⟩ := K.act _ _ p
    rw [p, Option.map_some, sp]
    by_cases c : i < (ax s k).ins
    · have q := List.getElem?_eq_getElem (N.len.1 ▸ c)
      rw [its_at hP h e f (K.slot.1.2 i c), (from_O hP f.f).1.inp q, (nm_kn hP h (N.ins i _ _ q p)).1, decide_eq_true c]; rfl
    · obtain ⟨j, _, _, _, z, _⟩ := ou (Nat.le_of_not_lt c); have z' := z; rw [N.len.1] at z'; obtain ⟨y, _, it⟩ := out_item hP h e f z'
      rw [its_at hP h e f z', it, (nm_kn hP h (m := (ouI d y j).1.nt) ⟨.out k j, (ref_outO h.ok).2 ⟨no, _, _, z, p, rfl⟩, by rw [out_at hP e f.f, it]; rfl⟩).1, decide_eq_false c]; rfl
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt l), List.getElem?_eq_none (its_len hP h e f ▸ Nat.le_of_not_lt l)]; rfl
theorem named {k x t d o} (e : w.plan? k = some x) (L : Lk s k x t d o) : Named (B0 w s) (2 * k) x := by
  have f := L.f; have M := h.yes k x e; have u := run_of hP h e; obtain ⟨a1, a2, a3⟩ := from_acts hP f; have D := (from_O hP f).1
  have c := a3.symm.trans (chg_at hP h e f).1; injection c with c
  obtain ⟨_, _, _, c0, cf⟩ := cf_eq h.ok u
  refine ⟨?_, List.ext_getElem? fun j => ?_, ?_, ?_, fun j => ?_⟩
  · show (s.t.plan (2 * k / 2)).p = _ ∧ (s.t.plan (2 * k / 2)).q.ext.coin = _; rw [half, M.hd.2.2.2.2.1]; exact ⟨M.st.2.1, rfl⟩
  · show _ = (((wireK s (2 * k)).map _).map _)[j]?
    rw [a1]; simp only [List.getElem?_map, wire_pt hP h e L, wire_get h.ok u, half, Option.map_map]
    cases (ordK s k)[j]?; rfl; exact item_eq hP h e L _
  · show _ = some ((B0 w s).tw.pkw (s.t.plan (2 * k / 2)).q.chg, (B0 w s).rcm (s.t.plan (2 * k / 2)).q.chg.cls, uu (s.t.plan (2 * k / 2)).q.cap, uu (ax s (2 * k / 2)).cap) ∧
      (B0 w s).psi (s.t.plan (2 * k / 2)).q.chg.cls = _
    rw [half, a2, D.w.1, D.w.2.1, ← (h.more.plan k x e).cap, show (ax s k).cap = _ from M.hd.2.2.2.2.2.1]
    exact ⟨by rw [show d.chg = _ from congrArg Note.pk c, show coC _ _ 0 = _ from congrArg Note.rcm c]; rfl, (congrArg Note.psi c).symm⟩
  · show (plK s (2 * k)).chg.v = _; rw [c0, cf]; rfl
  · show (cfK s (2 * k) j).v = _; rw [cf]; rfl
theorem nm_of {i n} (e : CoreLeakView.ref s i = (n, true)) : noteAt w i = some ((B0 w s).tw.kn n) := by
  have := h.ref i; rw [e] at this; obtain ⟨m, f⟩ := Option.isSome_iff_exists.1 this.symm
  rw [(nm_kn hP h ⟨i, e, f⟩).1]; exact f
theorem sc_key {n} (c : scK s n) : acctOf (cD lt P two Kc) (symEnv accts roles lt) ((B0 w s).tw.pkw n) = n.key := by
  rcases c with ⟨i, e⟩ | ⟨r, f, u, rfl⟩
  · exact (nm_kn hP h ⟨i, e, nm_of hP h e⟩).2.1
  · obtain ⟨x, e⟩ := has_plan hP h u.2; have N := (h.more.plan _ x e).chg; exact (congrArg _ (key_pk (s := s) hP N)).trans N.1
omit h in
theorem out_made {x : PlanRec (cD lt P two Kc)} {t d o y j} {i : Nat} (f : PlanLayout.From x t d o) (it : d.acts[i]?.join = some (ouI d y j)) : (ouI d y j).1.nt ∈ ChainCircuits.Plan.outs x.plan := by
  have g := Option.join_eq_some_iff.1 it; unfold ChainCircuits.Plan.outs; cases c : x.closed
  · rw [(f.opn c).2, if_neg (show ¬d.acts.isEmpty = true by cases e : d.acts <;> simp [e] at g ⊢)]
    exact List.mem_filterMap.2 ⟨_, List.mem_of_getElem? g, rfl⟩
  · rw [if_pos (show x.plan.dr.acts.isEmpty = true by rw [f.shut c]; rfl), SReq.acts, (from_acts hP f).1]
    exact List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_filterMap.2
      ⟨i, f.run.pm.mem_iff.2 (List.mem_range.2 (List.getElem?_eq_some_iff.1 g).1), it⟩), rfl⟩)
theorem hon_made {n} (c : scK s n) (a : n.cls % 4 ≠ 3) : ∃ r x, ∃ m : Note Term, w.plan? r = some x ∧ m ∈ madeAll (cD lt P two Kc) x.plan 0 ∧
    m.pk = ((B0 w s).tw.kn n).pk ∧ m.rcm = ((B0 w s).tw.kn n).rcm ∧ m.psi = ((B0 w s).tw.kn n).psi := by
  rcases sc_cases h.ok c with ⟨r, t, y, p, o, rfl⟩ | ⟨r, f, u, rfl⟩ | ⟨y, m, rfl⟩
  · obtain ⟨u, _, q⟩ := wire_inv h.ok p; obtain ⟨j, _, _, _, l, _⟩ := (out_cls h.ok p o).2; obtain ⟨x, e⟩ := has_plan hP h u.2
    have N := h.more.plan _ x e; obtain ⟨_, d, _, f⟩ := N.frm; obtain ⟨z, _, it⟩ := out_item hP h e f (N.len.1 ▸ l)
    rw [(nm_kn hP h (m := (ouI d z j).1.nt) ⟨.out _ j, (ref_outO h.ok).2 ⟨u.2, _, _, l, q, rfl⟩, by rw [out_at hP e f.f, it]; rfl⟩).1]
    exact ⟨_, x, _, e, List.mem_append_left _ (out_made hP f.f it), rfl, rfl, rfl⟩
  · obtain ⟨x, e⟩ := has_plan hP h u.2; obtain ⟨_, _, _, f, _⟩ := (h.more.plan _ x e).frm
    refine ⟨_, x, ChainCircuits.atFee ((B0 w s).tw.kn (s.t.plan (r / 2)).q.chg) 0, e, List.mem_append_right _ ?_, rfl, rfl, rfl⟩
    show _ ∈ (x.plan.q.chg (symOps lt) P).toList.map (ChainCircuits.atFee · 0); rw [(chg_at hP h e f).1]; exact .head _
  · exact absurd (got_cls h.ok m) a
/-- classes of delivered notes are faithful -/
theorem cls0 (m m') (a : scK s m) (b : scK s m') (z : srcK s m.cls = .adv ∨ srcK s m'.cls = .adv) (k : m.key = m'.key)
    (r : (B0 w s).rcm m.cls = (B0 w s).rcm m'.cls) (p : (B0 w s).psi m.cls = (B0 w s).psi m'.cls) : m.cls = m'.cls := by
  have one : ∀ {m m'}, scK s m → scK s m' → srcK s m.cls = .adv → m.key = m'.key → (B0 w s).rcm m.cls = (B0 w s).rcm m'.cls →
      (B0 w s).psi m.cls = (B0 w s).psi m'.cls → m.cls = m'.cls := fun {m m'} a b z k r p => by
    rcases sc_src h.ok a with ⟨_, _, _, _, _, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨y, my, rfl, _⟩ <;> try cases e.symm.trans z
    obtain ⟨i, e⟩ := List.getElem?_of_mem my; have t := nm_of hP h (ref_got.2 ⟨y, e, rfl⟩)
    have pk : (B0 w s).tw.pkw y.2 = (B0 w s).tw.pkw m' := by obtain ⟨c, _, _, _, u, _⟩ := (h.ok.got y my).1; have : y.2.key = some c := by rw [u]; rfl
                                                             simp only [LeakWd.pkw, ← k, this]
    by_cases n : m'.cls % 4 = 3
    · obtain ⟨x, mx, rfl⟩ := sc_adv h.ok b n; obtain ⟨j, f⟩ := List.getElem?_of_mem mx
      exact (h.got.cls i j y _ x _ e t f (nm_of hP h (ref_got.2 ⟨x, f, rfl⟩))).2 (Prod.ext pk (Prod.ext r p))
    · obtain ⟨_, x, v, e1, e2, e3⟩ := hon_made hP h b n
      exact absurd ⟨e3.1.trans pk.symm, e3.2.1.trans r.symm, e3.2.2.trans p.symm⟩ (h.got.apart _ (List.mem_of_getElem? t) _ x e1 v e2)
  exact z.elim (fun z => one a b z k r p) fun z => (one b a z k.symm r.symm p.symm).symm
/-- table layout: nothing is folded -/
theorem capD (ow : P.own = false) {k x} (e : w.plan? k = some x) : (s.t.plan k).q.cap = x.req.cap ∧ (ax s k).slot = (List.range (s.t.plan k).q.acts.length).map some := by
  have N := h.more.plan k x e; obtain ⟨t, d, o, f⟩ := N.frm; obtain ⟨_, D⟩ := (from_U hP ow f.f).1
  refine ⟨by have := N.cap; have := D.sum; simp only [wR, foldR, ow, Bool.false_and, Bool.not_false, List.filter_eq_self.2 fun _ _ => rfl] at *; omega, ?_⟩
  rw [← (h.ok.plan k (h.yes k x e).st.1).slot.1.1]
  have : ∀ l : List (Option Nat), (∀ i, i < l.length → (l[i]?.join).isSome) → l = (l.filterMap id).map some := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih => intro b; obtain ⟨y, rfl⟩ := Option.isSome_iff_exists.1 (b 0 (by simp)); exact congrArg _ (ih fun i c => b (i + 1) (by simpa using c))
  exact this _ fun i l => (f.fold i).trans (by have := (N.len.2.trans (items_len (lt := lt) (ks := keysOf lt x.p) (d := d)).symm) ▸ l; simp [D.acts, this])
theorem pokU (ow : P.own = false) {k} (n : (s.t.plan k).no = 0) : POk s k (s.t.plan k) (ax s k) :=
  let ⟨x, e⟩ := has_plan hP h n; (h.ok.plan k n).T (capD hP h ow e).2 ((h.yes k x e).hd.2.2.2.2.2.1.trans (capD hP h ow e).1.symm)
theorem planU (ow : P.own = false) {k x} (e : w.plan? k = some x) : PlanN (symEnv accts roles lt) w s k x := by
  have N := h.more.plan k x e; obtain ⟨t, d, o, f⟩ := N.frm; have c := (capD hP h ow e).2
  have l : (s.t.plan k).q.acts.length = x.req.ins.length + x.req.outs.length := by rw [← N.len.2, c]; simp
  have g : ∀ i, i < (s.t.plan k).q.acts.length → sl (ax s k) i = some i := fun i l => by rw [sl, c]; simp [l]
  have : ∀ o : List Nat, (∀ i ∈ o, i < (s.t.plan k).q.acts.length) → o.filterMap (sl (ax s k)) = o := fun o => by
    induction o with | nil => exact fun _ => rfl | cons a o ih => intro b; rw [List.filterMap_cons, g a (b a (by simp)), ih fun i m => b i (by simp [m])]
  obtain ⟨_, D⟩ := (from_U hP ow f.f).1
  exact ⟨⟨t, d, by rw [f.ord, this o fun i m => by have := List.mem_range.1 (f.f.run.pm.mem_iff.1 m); rwa [D.acts, List.length_map, items_len.trans l.symm] at this]; exact f.f⟩,
    ⟨N.len.1, l⟩, N.ins, fun i y a p q => N.outs i y _ a p (g _ (List.getElem?_eq_some_iff.1 q).1) q, N.chg, N.x1⟩
end LedgerRules.Priv.DeliverySim
