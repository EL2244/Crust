import Sponge.FullLowA
import Small.TopMain
/-! The lowering of the program in which ML-KEM asks oracles. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
open KCode.Ora (asks asking)
variable {D : Data} {vec : Proc → Option (Fn × (Dyn → Processor.K Unit))} {S : Source}

theorem keys_ne : ka ≠ ks ∧ k3 ≠ ks ∧ k3 ≠ ka ∧ 3 < ks ∧ 3 < ka ∧ 3 < k3 := by decide +kernel
theorem callee5_cases {f x} (e : D.callee5 vec S f = some x) :
    (f = ks ∧ ∃ q, D.shaFn vec = some q ∧ x = .proc q) ∨ (f = ka ∧ ∃ q, D.askFn vec = some q ∧ x = .proc q) ∨
      (f = k3 ∧ x = .hook .shake128 3) ∨ (f ≠ ks ∧ (D.hook f = none → S.H.lookup f = none) ∧ D.callee vec S f = some x) := by
  unfold Data.callee5 at e
  split at e
  · obtain ⟨q, a, b⟩ := Option.map_eq_some_iff.1 e; exact .inl ⟨‹_›, q, a, b.symm⟩
  split at e
  · obtain ⟨q, a, b⟩ := Option.map_eq_some_iff.1 e; exact .inr (.inl ⟨‹_›, q, a, b.symm⟩)
  split at e
  · exact .inr (.inr (.inl ⟨‹_›, (Option.some.inj e).symm⟩))
  split at e
  · cases e
  · rename_i a _ _ k
    refine .inr (.inr (.inr ⟨a, fun z => ?_, e⟩))
    cases y : S.H.lookup f with
    | none => rfl
    | some v => exact absurd ⟨by rw [z]; rfl, by rw [y]; rfl⟩ k
theorem callee5_proc {f q} (e : D.callee5 vec S f = some (.proc q)) :
    (f = ks ∧ D.shaFn vec = some q) ∨ (f = ka ∧ D.askFn vec = some q) ∨
      (f ≠ ks ∧ S.H.lookup f = none ∧ D.callee vec S f = some (.proc q)) := by
  rcases callee5_cases e with ⟨a, _, b, c⟩ | ⟨a, _, b, c⟩ | ⟨_, c⟩ | ⟨a, b, c⟩
  · cases c; exact .inl ⟨a, b⟩
  · cases c; exact .inr (.inl ⟨a, b⟩)
  · cases c
  · refine .inr (.inr ⟨a, b ?_, c⟩)
    cases y : D.hook f with
    | none => rfl
    | some v => unfold Data.callee at c; rw [y] at c; split at c <;> cases c
theorem callee5_hook {f d j} (e : D.callee5 vec S f = some (.hook d j)) :
    (f = k3 ∧ d = .shake128 ∧ j = 3) ∨ D.callee vec S f = some (.hook d j) := by
  rcases callee5_cases e with ⟨_, _, _, c⟩ | ⟨_, _, _, c⟩ | ⟨a, c⟩ | ⟨_, _, c⟩
  · cases c
  · cases c
  · cases c; exact .inl ⟨a, rfl, rfl⟩
  · exact .inr c
theorem callee5_out {f j} (e : D.callee5 vec S f = some (.out j)) : D.callee vec S f = some (.out j) := by
  rcases callee5_cases e with ⟨_, _, _, c⟩ | ⟨_, _, _, c⟩ | ⟨a, c⟩ | ⟨_, _, c⟩
  · cases c
  · cases c
  · cases c
  · exact c
theorem callee5_ks : D.callee5 vec S ks = (D.shaFn vec).map .proc := if_pos rfl
theorem callee5_ka : D.callee5 vec S ka = (D.askFn vec).map .proc := by rw [Data.callee5, if_neg keys_ne.1, if_pos rfl]
theorem callee5_k3 : D.callee5 vec S k3 = some (.hook .shake128 3) := by
  rw [Data.callee5, if_neg keys_ne.2.1, if_neg keys_ne.2.2.1, if_pos rfl]
theorem hook_ks (h : D.Ok vec S) (hF : D.FullOk vec S) : D.hook ks = none :=
  (h.fns _ (List.mem_append_right _ (mem_of_lookup hF.look.1))).2.2
theorem callee5_of (h : D.Ok vec S) (hF : D.FullOk vec S) {f a d j} (e : D.hook f = some (a, d, j)) :
    D.callee5 vec S f = some (.hook d j) := by
  have n : ∀ g, D.hook g = none → f ≠ g := fun g k z => by rw [z, k] at e; cases e
  rw [Data.callee5, if_neg (n _ (hook_ks h hF)), if_neg (n _ hF.free.2.2.1), if_neg (n _ hF.free.1), if_neg (by simp [e])]
  simp [Data.callee, hook_notOut h e, e]
theorem callee5_two (h : D.Ok vec S) (hF : D.FullOk vec S) : ∀ d ∈ [Dom.shake128, .shake256],
    D.callee5 vec S (key (hasher d 2).head.name) = some (.hook d 2) := fun d hd => (hF.two d hd).elim fun _ e => callee5_of h hF e
theorem entry_ne (hS : S.Ok) (hF : D.FullOk vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) : key p.head.name ≠ ks := fun z => by
  have := (hS.entry _ hp).1
  rw [show (key p.head.name, p).1 = ks from z, hF.look.2.1] at this; cases this
theorem asking_entry (hS : S.Ok) (hF : D.FullOk vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) :
    asking p = ⟨p.head, asks p.body, p.res⟩ := asking_other fun z => entry_ne hS hF hp (by rw [z]; rfl)
theorem ranked5 (hF : D.FullOk vec S) {i q} (h : ranked D.tbl i q = true) : ranked D.tbl5 i q = true := by
  simp only [ranked, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, fun g hg => ?_⟩
  obtain ⟨j, a, b, c⟩ := h.2 g hg
  rw [Data.tbl5, if_neg fun z => by rw [z, hF.free.2.2.2.1] at a; cases a]
  split
  · exact ⟨_, rfl, h.1, Nat.zero_lt_of_lt c⟩
  · exact ⟨j, a, b, c⟩
theorem plain5 (hF : D.FullOk vec S) {f i} (hi : D.tbl f = some i) (hk : D.hook f = none) (hs : f ≠ ks) (hH : S.H.lookup f = none) :
    D.callee5 vec S f = D.callee vec S f ∧ D.tbl5 f = some i := by
  have n : ∀ g, D.tbl g = none → f ≠ g := fun g k z => by rw [z, k] at hi; cases hi
  have a := n _ hF.free.2.2.2.1
  have b := n _ hF.free.2.1
  exact ⟨by rw [Data.callee5, if_neg hs, if_neg a, if_neg b, if_neg (by simp [hH])], by rw [Data.tbl5, if_neg a, if_neg (by simp [b, hk]), hi]⟩
theorem sha_parts : KCode.Ora.kem_sha.body.direct = [KCode.Ora.kem_ask, KCode.Ora.kem_ask] ∧
    KCode.Ora.kem_sha.body.hashes = [(.shake128, 2), (.shake256, 2), (.shake256, 2), (.shake256, 2)] ∧ KCode.Ora.kem_sha.tables = [] ∧
    KCode.Ora.kem_ask.body.direct = [] ∧ KCode.Ora.kem_ask.body.hashes = [(.shake128, 3)] ∧ KCode.Ora.kem_ask.tables = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def procs5 (S : Source) : List Proc :=
  KCode.Ora.kem_ask :: S.L.filterMap fun x => if (S.H.lookup x.1).isNone then (S.L.lookup x.1).map asking else none
theorem linked5 (hS : S.Ok) (h : D.Ok vec S) (hF : D.FullOk vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E) :
    Linked (D.cfg5 vec) (D.callee5 vec S) D.tbl5 D.image (asking p :: procs5 S) := by
  have mem : ∀ q ∈ asking p :: procs5 S, q = KCode.Ora.kem_ask ∨ q = KCode.Ora.kem_sha ∨ ∃ x ∈ S.E ++ S.L, S.H.lookup x.1 = none ∧ x.1 ≠ ks ∧
      q = ⟨x.2.head, asks x.2.body, x.2.res⟩ := fun q hq => by
    rcases List.mem_cons.1 hq with rfl | hq
    · exact .inr (.inr ⟨_, List.mem_append_left _ hp, hF.entry _ hp, entry_ne hS hF hp, asking_entry hS hF hp⟩)
    rcases List.mem_cons.1 hq with rfl | hq
    · exact .inl rfl
    obtain ⟨x, -, e⟩ := List.mem_filterMap.1 hq
    split at e
    case isFalse => cases e
    rename_i z
    obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 e
    by_cases k : y.head.name = "kem_sha"
    · exact .inr (.inl (asking_sha k))
    · refine .inr (.inr ⟨(x.1, y), List.mem_append_right _ (mem_of_lookup a), Option.isNone_iff_eq_none.1 z, fun w => k ?_, asking_other k⟩)
      rw [show x.1 = ks from w, hF.look.1] at a; cases a; rfl
  have sh : ∀ x ∈ S.E ++ S.L, x.2.body.Shas := fun x hx => shas_of hS hF.look.1 fun q m => (hS.calls x hx q m).2
  refine ⟨fun k hk => ?_, fun p' hp' q hq => ?_, fun p' hp' x hx => ?_, fun p' hp' T hT => ?_⟩
  · have o : isOut k = true := by revert k; decide
    have l : k ≤ 3 := by revert k; decide
    have := keys_ne
    have n : S.H.lookup k = none := by
      cases e : S.H.lookup k with
      | none => rfl
      | some y => exact absurd (hF.outs k l) (by rw [e]; nofun)
    rw [Data.callee5, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by simp [n])]
    simp only [Data.callee, o, if_true]
  · rcases mem p' hp' with rfl | rfl | ⟨x, hx, x1, x2, rfl⟩
    · rw [sha_parts.2.2.2.1] at hq; cases hq
    · have : q = KCode.Ora.kem_ask := by rw [sha_parts.1] at hq; simpa using hq
      subst this
      obtain ⟨f, a, b⟩ := hF.ask
      exact ⟨List.mem_cons_of_mem _ List.mem_cons_self, fun _ => ⟨f, _, a, callee5_ka.trans (by rw [a]; rfl), if_pos rfl, b⟩⟩
    · rw [direct_asks (sh x hx)] at hq
      obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨a, b⟩ := hS.calls x hx q hq'
      have m := mem_of_lookup b
      have o := hF.outer x hx x1 x2 q hq'
      refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_, m, by simp [o, b]⟩)), fun e => ?_⟩
      by_cases k : q.head.name = "kem_sha"
      · rw [asking_sha k]
        obtain ⟨f, i, c1, c2, c3⟩ := hF.sha
        refine ⟨f, i, c1, callee5_ks.trans (by rw [c1]; rfl), ?_, c3⟩
        show D.tbl5 ks = _
        rw [Data.tbl5, if_neg keys_ne.1.symm, if_neg (by simp [keys_ne.2.1.symm, hook_ks h hF]), c2]
      · have nk : key q.head.name ≠ ks := fun w => k (by rw [w, hF.look.1] at b; cases b; rfl)
        have sq := sh _ (List.mem_append_right _ m)
        have v := hF.same _ m nk
        rw [asking_other k] at e v ⊢
        have e : inline q.head q.body = false := by rw [← e, inline, inline, loops_asks sq]
        obtain ⟨f1, f2, f3⟩ := h.fns _ (List.mem_append_right _ m)
        have fn : D.fn vec S (key q.head.name) = fnOf (D.cfg vec) q := by simp [Data.fn, Data.proc, a, b, e]
        simp only [Data.fnOk, fn] at f1 f2 f3
        cases z : fnOf (D.cfg vec) q with
        | none => simp [z, b, e] at f1
        | some f =>
          simp only [z, Bool.and_eq_true, Option.isSome_iff_exists] at f1
          obtain ⟨⟨g, k1⟩, -⟩ := f1
          obtain ⟨i, k2, k3, -⟩ := checked_of k1
          obtain ⟨c1, c2⟩ := plain5 hF k2 f3 nk o
          refine ⟨f, i, ?_, c1.trans (by simp [Data.callee, f2, f3, fn, z]), c2, ranked5 hF k3⟩
          have v' : ((D.cfg5 vec).vec ⟨q.head, asks q.body, q.res⟩).map (·.1) = ((D.cfg vec).vec q).map (·.1) := v
          rw [fnOf, v']
          rw [fnOf] at z
          cases w : (D.cfg vec).vec q with
          | some u => rw [w] at z; exact z
          | none =>
            rw [w, Option.map_none, Option.none_or] at z
            obtain ⟨⟨f', g'⟩, y1, y2⟩ := Option.map_eq_some_iff.1 z
            cases y2
            obtain ⟨f'', y⟩ := lowFn_asks sq y1
            rw [y]; rfl
  · rcases mem p' hp' with rfl | rfl | ⟨y, hy, -, -, rfl⟩
    · rw [sha_parts.2.2.2.2.1] at hx; cases List.mem_singleton.1 hx; exact callee5_k3
    · rw [sha_parts.2.1] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
      rcases hx with rfl | rfl <;> exact callee5_two h hF _ (by simp)
    · obtain ⟨a, e⟩ := h.hashes y hy x (hashes_asks _ ▸ hx)
      exact callee5_of h hF e
  · rcases mem p' hp' with rfl | rfl | ⟨y, hy, -, -, rfl⟩
    · rw [sha_parts.2.2.2.2.2] at hT; cases hT
    · rw [sha_parts.2.2.1] at hT; cases hT
    · refine table_of (vec := vec) (h.tabs y (List.mem_append_left _ hy) T ?_)
      simpa only [Proc.tables, exprs_asks] using hT
/-- The body of the entry asking p has the code of p, and runs in the intermediate form over callee5. -/
theorem lowers5 (hL : Lowers (D.cfg5 vec)) (hS : S.Ok) (h : D.Ok vec S) (hF : D.FullOk vec S) {p : Proc} (hp : (key p.head.name, p) ∈ S.E)
    {c : Call} (hI : c.I.bytes = D.image.bytes) (hh : c.head = p.head) {i : Info} (hi : D.tbl (key p.head.name) = some i)
    (hw : i.room ≤ c.work) {s0 : State} {ins} (hR : c.Ready s0 ins) (O : Oracle) (hn : Ev.fault ∉ trace O (asking p) ins) :
    ∃ q flow y n, D.fn vec S (key p.head.name) = some q ∧ lowFn (D.cfg5 vec) true (asking p) = some (q, flow) ∧
      frameOf (D.cfg vec) true p.head p.body = some (y, n, q.ps) ∧ frameOf (D.cfg5 vec) true p.head (asking p).body = some (y, n, q.ps) ∧
      D.callee5 vec S (key p.head.name) = some (.proc q) ∧
      let t := upTo c.durable [] 0 (trace O (asking p) ins)
      ∃ u b s, run (c.env O (D.callee5 vec S)) (i.deep + 1) q c.P.work (c.first q s0.mem) = some (u, b, s) ∧ noLeak u = noLeak t ∧
        Turns (flow (c.dyn y) 0 fun _ => .done) t u .done := by
  obtain ⟨e1, e2, ⟨sc, e3⟩, -⟩ := hS.entry _ hp
  obtain ⟨f1, f2, f3⟩ := h.fns _ (List.mem_append_left _ hp)
  simp only at e1 e2 e3 f1 f2 f3
  obtain ⟨q, flow0, hq⟩ : ∃ q flow, lowFn (D.cfg vec) true p = some (q, flow) := by
    unfold Data.fnOk Data.fn at f1
    rw [e1] at f1
    cases e : lowFn (D.cfg vec) true p with
    | none => simp [e] at f1
    | some x => exact ⟨_, _, rfl⟩
  obtain ⟨y, n, hy⟩ : ∃ y n, frameOf (D.cfg vec) true p.head p.body = some (y, n, q.ps) := by
    simp only [lowFn, Option.bind_eq_bind, Option.bind_eq_some_iff] at hq
    obtain ⟨⟨y, n, ps⟩, a, _, -, _, -, b⟩ := hq
    cases b; exact ⟨y, n, a⟩
  have fq : D.fn vec S (key p.head.name) = some q := by simp only [Data.fn, e1, hq, Option.map_some]
  have rk : ranked D.tbl i q = true := by
    simp only [Data.fnOk, fq, Bool.and_eq_true, Option.isSome_iff_exists] at f1
    obtain ⟨⟨_, k⟩, -⟩ := f1
    obtain ⟨i', k1, k2, -⟩ := checked_of k
    rw [hi] at k1; cases k1; exact k2
  have sh : p.body.Shas := shas_of hS hF.look.1 fun q m => (hS.calls _ (List.mem_append_left _ hp) q m).2
  obtain ⟨flow, hq'⟩ := lowFn_asks sh hq
  have lk := linked5 hS h hF hp
  have ae := asking_entry hS hF hp
  rw [ae] at lk hn ⊢
  refine ⟨q, flow, y, n, fq, hq', hy, frame_asks hy, (plain5 hF hi f3 (entry_ne hS hF hp) (hF.entry _ hp)).1.trans
    (by simp [Data.callee, f2, f3, fq]), ?_⟩
  exact hL _ D.tbl5 _ ⟨p.head, asks p.body, p.res⟩ q flow y n q.ps i c O s0 ins e2 ⟨sc, asks_wf _ sh e3⟩ hh
    ⟨lk.outs, lk.calls, lk.hooks, hI ▸ lk.tables⟩ hq' (frame_asks hy) (ranked5 hF rk) hw hR hn
end Small
