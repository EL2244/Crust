import LedgerRules.ReadSession
/-! The safety and scan statements for the read-session program. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.ReadSession
open List
variable {N B X : Type} [DecidableEq N] {v : Env N B X} {S : Srv N B X} {w : World N B} {F G : List (Fact N B X)} {s : St N B X}
macro "fm" : tactic => `(tactic| exact ⟨fun h => by
  obtain ⟨f, m, e⟩ := mem_filterMap.1 h; cases f <;> cases e; exact ⟨_, m⟩, fun ⟨_, m⟩ => mem_filterMap.2 ⟨_, m, rfl⟩⟩)
theorem mem_founds {n t} : (n, t) ∈ founds F ↔ ∃ x, .found n t x ∈ F := by fm
theorem mem_creds {n t} : (n, t) ∈ creds F ↔ ∃ x, .cred n t x ∈ F := by fm
theorem mem_owns {n t y} : (n, t, y) ∈ owns F ↔ ∃ x, .own n t y x ∈ F := by fm
theorem mem_rows {n t} : (n, t) ∈ rows F ↔ ∃ x, .row n t x ∈ F := by fm
theorem mem_mems {n t} : (n, t) ∈ mems F ↔ ∃ x, .mem n t x ∈ F := by fm
theorem fm_mono {β} {f : Fact N B X → Option β} (h : F ⊆ G) : F.filterMap f ⊆ G.filterMap f := filterMap_subset f h
theorem marked_iff {n} : marked v F n = true ↔ ∃ t y, (n, t, y) ∈ owns F ∧ ∀ c ∈ v.chg y, (c, t) ∈ creds F := by
  simp only [marked, any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, t, y⟩, m, e, h⟩ => ⟨t, y, e ▸ m, h⟩, fun ⟨_, _, m, h⟩ => ⟨_, m, rfl, h⟩⟩
theorem marked_mono (h : F ⊆ G) {n} (m : marked v F n = true) : marked v G n = true :=
  let ⟨t, y, a, b⟩ := marked_iff.1 m; marked_iff.2 ⟨t, y, fm_mono h a, fun c q => fm_mono h (b c q)⟩
theorem mem_pend {e n t} : (n, t) ∈ pend v F e ↔ (n, t) ∈ creds F ∧ t / v.E ≤ e ∧ marked v F n = false ∧ (n, e) ∉ rows F := by
  simp only [pend, mem_filter, mem_eraseDups, decide_eq_true_eq]
theorem mem_owed {e n t} : (n, t) ∈ owed v F e ↔ ((n, t) ∈ founds F ∨ ∃ p y, (p, t, y) ∈ owns F ∧ n ∈ v.chg y) ∧ t / v.E = e ∧ (n, t) ∉ creds F := by
  simp only [owed, mem_filter, mem_eraseDups, decide_eq_true_eq, mem_append, mem_flatMap, mem_map, Prod.mk.injEq]
  exact and_congr_left' (or_congr_right ⟨fun ⟨⟨p, _, y⟩, m, _, c, e1, e2⟩ => ⟨p, y, e2 ▸ m, e1 ▸ c⟩, fun ⟨_, _, m, c⟩ => ⟨_, m, _, c, rfl, rfl⟩⟩)
def AllT (v : Env N B X) (w : World N B) (F : List (Fact N B X)) : Prop := ∀ f ∈ F, w.Tr v f

/-- what may be asked -/
def Leg (v : Env N B X) (d0 : Nat) (F : List (Fact N B X)) : Need N → Prop
  | .disc lo _ => d0 ≤ lo | .spend n _ => ∃ t, (n, t) ∈ creds F | .file n e => v.out e = true ∧ ∃ t, (n, t) ∈ creds F
  | .leaf n t => (n, t) ∈ founds F ∨ ∃ p y, (p, t, y) ∈ owns F ∧ n ∈ v.chg y
theorem leg {d0 e} : (∀ q ∈ look v F e, Leg v d0 F q) ∧ (∀ q ∈ get v F e, Leg v d0 F q) ∧ ∀ q ∈ test v F e, Leg v d0 F q := by
  refine ⟨forall_mem_map.2 fun y m => ⟨_, (mem_pend.1 (mem_filter.1 m).1).1⟩, forall_mem_map.2 fun y m => (mem_owed.1 m).1, ?_⟩
  unfold test; split
  · exact forall_mem_map.2 fun y m => ⟨‹_›, _, (mem_pend.1 (mem_filter.1 m).1).1⟩
  · nofun
/-- needs read names only, never evidence -/
theorem needs_congr (a : founds F = founds G) (b : creds F = creds G) (c : owns F = owns G) (d : rows F = rows G) (f : mems F = mems G)
    (g : misses F = misses G) (e) : look v F e = look v G e ∧ get v F e = get v G e ∧ test v F e = test v G e := by
  have m : marked v F = marked v G := funext fun n => by simp only [marked, b, c]
  have p : pend v F e = pend v G e := by simp only [pend, m, b, d]
  simp only [look, get, test, owed, p, a, b, c, f, g, and_self]
variable (mu : v.mu = {})
include mu
theorem pass_F (qs) : (pass v S qs s).F = (if s.stop || S.void s.τ then [] else (qs s.F).flatMap (took v S s.τ)) ++ s.F ∧
    (pass v S qs s).dc = s.dc ∧ (pass v S qs s).a = s.a ∧ (pass v S qs s).stop = (s.stop || S.void s.τ) := by
  unfold pass; split
  · next h => exact ⟨rfl, rfl, rfl, h.symm⟩
  · next h =>
    refine ⟨congrArg (· ++ _) (congrArg (flatMap · _) (funext fun q => ?_)), rfl, rfl, by simp at h; simp [h]⟩
    cases q <;> simp [mu]
theorem pass_sub (qs) : s.F ⊆ (pass v S qs s).F := by rw [(pass_F mu qs).1]; exact subset_append_right ..
theorem pass_new {qs f} (h : f ∈ (pass v S qs s).F) : f ∈ s.F ∨ ∃ q ∈ qs s.F, f ∈ S.ans s.τ q ∧ fits v q f = true ∧ v.ok f = true := by
  rw [(pass_F mu qs).1, mem_append] at h
  refine h.symm.imp_right fun h => ?_
  split at h; · cases h
  obtain ⟨q, m, h⟩ := mem_flatMap.1 h
  exact ⟨q, m, by simpa [took] using h⟩
omit mu in
/-- an invariant of passes on legal needs -/
structure Keeps (v : Env N B X) (S : Srv N B X) (d0 : Nat) (I : St N B X → Prop) : Prop where
  pass : ∀ s qs, I s → (∀ q ∈ qs s.F, Leg v d0 s.F q) → I (pass v S qs s)
  a : ∀ s a, I s → I { s with a := a }
  disc : ∀ s e, I s → I (disc v S e s)
omit mu in
theorem Keeps.turn {d0 I} (k : Keeps v S d0 I) (e) (h : I s) : I (turn v S e s) :=
  k.pass _ _ (k.pass _ _ (k.pass _ _ h leg.1) leg.2.1) leg.2.2
omit mu in
theorem Keeps.loop {d0 I} (k : Keeps v S d0 I) (e) : ∀ f j s, I s → I (loop v S e f j s)
  | 0, _, _, h => h
  | f+1, j, s, h => by simp only [ReadSession.loop]; split; exact k.turn e h; exact k.loop e f _ _ (k.turn e h)
theorem unit_eq (e) : ∃ a, unit v S s e = { loop v S e (2 * v.E + 2) 0 (disc v S e s) with a := a } := by
  simp only [unit, mu, Bool.false_eq_true, ite_false]; split <;> exact ⟨_, rfl⟩
theorem Keeps.units {d0 I} (k : Keeps v S d0 I) (a) (h : I s) : I (fall v (units v S a s)) := by
  simp only [fall, mu, Bool.false_eq_true, ite_false]
  refine k.a _ _ ?_
  unfold ReadSession.units; generalize range' _ _ = l
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => obtain ⟨_, q⟩ := unit_eq (S := S) (s := s) mu e; exact ih (q ▸ k.a _ _ (k.loop e _ _ _ (k.disc _ _ h)))
theorem Keeps.send {d0 I} (k : Keeps v S d0 I) (ns) (h : I (load v s)) : I (send v S ns s) := by
  have c : ∀ {F : List (Fact N B X)} {y : N × Nat}, (creds F).any (·.1 = y.1) = true → ∃ t, (y.1, t) ∈ creds F := fun h =>
    let ⟨z, m, e⟩ := any_eq_true.1 h; ⟨z.2, of_decide_eq_true e ▸ m⟩
  unfold ReadSession.send; generalize load v s = r at h
  simp only [fall, mu, Bool.false_eq_true, ite_false]
  exact k.a _ _ (k.pass _ _ h (forall_mem_map.2 fun y m => (Bool.and_eq_true_iff.1 (mem_filter.1 m).2).imp_right c))
/-- invariants that read the facts and the flags only -/
theorem keeps {d0} {J : List (Fact N B X) → Bool → Bool → Prop}
    (h : ∀ s qs, J s.F s.bad s.stop → (∀ q ∈ qs s.F, Leg v d0 s.F q) → let r := pass v S qs s; J r.F r.bad r.stop) :
    Keeps v S d0 fun s => d0 ≤ s.dc ∧ J s.F s.bad s.stop := by
  refine ⟨fun s qs i l => ⟨Nat.le_trans i.1 (Nat.le_of_eq (pass_F mu qs).2.1.symm), h s qs i.2 l⟩, fun _ _ i => i, fun s e i => ?_⟩
  unfold disc; split
  · have := h s (fun _ => [.disc s.dc e]) i.2 (forall_mem_singleton.2 i.1)
    simp only; split
    · exact ⟨Nat.le_trans i.1 (Nat.le_max_left ..), this⟩
    · exact ⟨Nat.le_trans i.1 (Nat.le_of_eq (pass_F mu _).2.1.symm), this⟩
  · exact i

omit mu in
/-- provenance: credits hang on the roots R -/
structure Sub (v : Env N B X) (w : World N B) (R : N → Nat → Prop) (F : List (Fact N B X)) : Prop where
  found : ∀ n t, (n, t) ∈ founds F → R n t
  cred : ∀ n t, (n, t) ∈ creds F → Scan v w R n t
  own : ∀ n t y, (n, t, y) ∈ owns F → ∃ u, (n, u) ∈ creds F
theorem pass_Sub {R d0 qs} (hR : ∀ n t x q, .found n t x ∈ S.ans s.τ q → w.Rc n t → d0 ≤ t → R n t) (l : ∀ q ∈ qs s.F, Leg v d0 s.F q)
    (T : AllT v w (pass v S qs s).F) (i : Sub v w R s.F) : Sub v w R (pass v S qs s).F := by
  have sub := pass_sub (S := S) (s := s) mu qs
  refine ⟨fun n t m => ?_, fun n t m => ?_, fun n t y m => ?_⟩
  · obtain ⟨x, m⟩ := mem_founds.1 m
    rcases pass_new mu m with o | ⟨q, mq, an, ft, _⟩
    · exact i.found _ _ (mem_founds.2 ⟨x, o⟩)
    · have := l q mq; cases q <;> simp [fits] at ft; exact hR _ _ _ _ an (T _ m) (Nat.le_trans this ft.1)
  · obtain ⟨x, m⟩ := mem_creds.1 m
    rcases pass_new mu m with o | ⟨q, mq, _, ft, _⟩
    · exact i.cred _ _ (mem_creds.2 ⟨x, o⟩)
    · have := l q mq; cases q <;> simp [fits] at ft; obtain ⟨rfl, rfl⟩ := ft
      rcases this with a | ⟨p, y, a, c⟩
      · exact .root (i.found _ _ a)
      · obtain ⟨u, b⟩ := i.own _ _ _ a; obtain ⟨_, a⟩ := mem_owns.1 a
        exact .chg (i.cred _ _ b) (T _ (sub a)) c
  · obtain ⟨x, m⟩ := mem_owns.1 m
    rcases pass_new mu m with o | ⟨q, mq, _, ft, _⟩
    · exact (i.own _ _ _ (mem_owns.2 ⟨x, o⟩)).imp fun _ z => fm_mono sub z
    · have := l q mq; cases q <;> simp [fits] at ft; obtain ⟨rfl, _⟩ := ft
      exact this.imp fun _ z => fm_mono sub z
theorem load_F : (load v s).F ⊆ s.F ∧ (∀ f ∈ (load v s).F, v.ok f = true) ∧ (∀ n t y, (n, t, y) ∈ owns (load v s).F → ∃ u, (n, u) ∈ creds (load v s).F) ∧
    (∀ n t x, .found n t x ∈ s.F → v.ok (.found n t x) = true → .found n t x ∈ (load v s).F) ∧
    (load v s).dc = min s.dc v.fork ∧ (load v s).bad = false ∧ (load v s).stop = false := by
  simp only [load, fall, mu, Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_false, and_true]
  refine ⟨fun f m => (mem_filter.1 (mem_filter.1 m).1).1, fun f m => (mem_filter.1 (mem_filter.1 m).1).2, fun n t y m => ?_,
    fun n t x m k => mem_filter.2 ⟨mem_filter.2 ⟨m, k⟩, rfl⟩⟩
  obtain ⟨x, m⟩ := mem_owns.1 m
  obtain ⟨⟨_, u⟩, a, e⟩ := any_eq_true.1 (mem_filter.1 m).2
  cases of_decide_eq_true e
  obtain ⟨z, a⟩ := mem_creds.1 a
  exact ⟨u, mem_creds.2 ⟨z, mem_filter.2 ⟨a, rfl⟩⟩⟩
theorem fall_cur {e} (h : e < (fall v s).a) : debt v (fall v s) e = false := by
  simp only [fall, mu, Bool.false_eq_true, ite_false] at h ⊢
  show debt v s e = false
  cases q : (range s.a).find? (debt v s) with
  | none => rw [q] at h; simpa using find?_eq_none.1 q e (mem_range.2 h)
  | some x => rw [q] at h; simpa using (find?_range_eq_some.1 q).2.2 e h
omit mu in
/-- epoch e is settled -/
def Done (v : Env N B X) (w : World N B) (F : List (Fact N B X)) (e : Nat) (n : N) : Prop :=
  (w.In v n e → marked v F n = true) ∧ (v.out e = true → marked v F n = true ∨ (n, e) ∈ rows F)
theorem clean {e} (T : AllT v w s.F) (h : debt v s e = false) : v.out e = true ∧ (e + 1) * v.E ≤ s.dc ∧
    (∀ n t, (n, t) ∈ founds s.F → t / v.E = e → (n, t) ∈ creds s.F) ∧ ∀ n t, (n, t) ∈ creds s.F → t / v.E ≤ e → Done v w s.F e n := by
  simp only [debt, mu, Bool.false_and, Bool.not_false, Bool.or_eq_false_iff, any_eq_false, Bool.not_eq_false', isEmpty_iff,
    decide_eq_false_iff_not, not_true, imp_false] at h
  refine ⟨h.1.2, by omega, fun n t a b => Classical.byContradiction fun c => ?_, fun n t a b => ?_⟩
  · cases h.1.1.2 ▸ mem_owed.2 ⟨.inl a, b, c⟩
  · have : marked v s.F n = true ∨ (n, e) ∈ rows s.F := Classical.byContradiction fun c =>
      h.1.1.1 _ (mem_pend.2 ⟨a, b, by simpa using (not_or.1 c).1, (not_or.1 c).2⟩)
    exact ⟨fun i => this.resolve_right fun r => let ⟨_, r⟩ := mem_rows.1 r; T _ r i, fun _ => this⟩
omit mu
theorem mark_chg (ok : w.Ok v) (T : AllT v w F) {n u t y} (l : w.Lf n u) (m : marked v F n = true) (sp : w.Sp n t y) :
    ∀ c ∈ v.chg y, (c, t) ∈ creds F := by
  obtain ⟨t', y', a, b⟩ := marked_iff.1 m
  obtain ⟨_, a⟩ := mem_owns.1 a
  obtain ⟨rfl, rfl⟩ := ok.once l sp (T _ a); exact b
theorem cred_lf (T : AllT v w F) {n t} (h : (n, t) ∈ creds F) : w.Lf n t := let ⟨_, h⟩ := mem_creds.1 h; T _ h
/-- what the safety statement says of a cache; s = the cache loaded -/
structure Safe (v : Env N B X) (w : World N B) (s z : St N B X) : Prop where
  cred : ∀ n t, (n, t) ∈ creds z.F → w.Lf n t ∧ Scan v w (fun n t => (n, t) ∈ creds (load v s).F ∨ w.Rc n t) n t
  mark : ∀ n, marked v z.F n = true → ∃ t y, w.Sp n t y
  row : ∀ n e, (n, e) ∈ rows z.F → ¬ w.In v n e
  cur : ∀ n u t y, (n, u) ∈ creds z.F → w.Sp n t y → t / v.E < z.a → marked v z.F n = true ∧ ∀ c ∈ v.chg y, (c, t) ∈ creds z.F
  owed : ∀ n t, (n, t) ∈ founds z.F → t / v.E < z.a → (n, t) ∈ creds z.F
  lag : ∀ e, e < z.a → v.out e = true ∧ (e + 1) * v.E ≤ z.dc
include mu
theorem safe_units (ok : w.Ok v) {r g : St N B X} (K : ∀ I, Keeps v S 0 I → I r → I (fall v g))
    (k : ∀ f ∈ r.F, v.ok f = true) (c : creds r.F = creds (load v s).F) (o : owns r.F = owns (load v s).F) :
    let z := fall v g; r.F ⊆ z.F ∧ (∀ f ∈ z.F, v.ok f = true) ∧ (AllT v w z.F → Safe v w s z) := by
  intro z
  have := K _ (keeps (S := S) (d0 := 0) mu (J := fun F _ _ => r.F ⊆ F ∧ (∀ f ∈ F, v.ok f = true) ∧
      (AllT v w F → Sub v w (fun n t => (n, t) ∈ creds (load v s).F ∨ w.Rc n t) F)) fun u qs i l =>
    ⟨i.1.trans (pass_sub mu qs), fun f m => (pass_new mu m).elim (i.2.1 f) fun ⟨_, _, h⟩ => h.2.2,
      fun T => pass_Sub mu (fun _ _ _ _ _ h _ => .inr h) l T (i.2.2 fun f m => T f (pass_sub mu qs m))⟩)
    ⟨Nat.zero_le _, Subset.refl _, k, fun T => ⟨fun n t m => let ⟨_, m⟩ := mem_founds.1 m; .inr (T _ m),
      fun n t m => .root (.inl (c ▸ m)), fun n t y m => c ▸ (load_F mu).2.2.1 n t y (o ▸ m)⟩⟩
  refine ⟨this.2.1, this.2.2.1, fun T => ?_⟩
  have cl := fun e (h : e < z.a) => clean mu T (fall_cur mu h)
  refine ⟨fun n t m => ⟨cred_lf T m, (this.2.2.2 T).cred n t m⟩, fun n m => ?_, fun n e m => let ⟨_, m⟩ := mem_rows.1 m; T _ m,
    fun n u t y m sp h => ?_, fun n t m h => (cl _ h).2.2.1 n t m rfl, fun e h => ⟨(cl e h).1, (cl e h).2.1⟩⟩
  · obtain ⟨t, y, a, _⟩ := marked_iff.1 m; obtain ⟨_, a⟩ := mem_owns.1 a; exact ⟨t, y, T _ a⟩
  · have := ((cl _ h).2.2.2 n u m (Nat.div_le_div_right (Nat.le_of_lt (ok.sp sp (cred_lf T m)).1))).1 ⟨t, y, sp, rfl⟩
    exact ⟨this, mark_chg ok T (cred_lf T m) this sp⟩
/-- SAFETY. Any servers, any cache: every fact kept passes its check; if the checks bind on the kept evidence, the cache is Safe. -/
theorem session_safe (ok : w.Ok v) (S s) : (∀ f ∈ (session v S s).F, v.ok f = true) ∧ (AllT v w (session v S s).F → Safe v w s (session v S s)) :=
  (safe_units mu ok (fun _ k => k.units mu _) (load_F mu).2.1 rfl rfl).2
theorem send_safe (ok : w.Ok v) (S ns s) : (∀ f ∈ (send v S ns s).F, v.ok f = true) ∧ (AllT v w (send v S ns s).F → Safe v w s (send v S ns s)) :=
  (safe_units mu ok (fun _ k => k.send mu _) (load_F mu).2.1 rfl rfl).2
theorem lone_safe (ok : w.Ok v) (S n t x s) :
    (∀ f ∈ (lone v S n t x s).F, v.ok f = true) ∧ (AllT v w (lone v S n t x s).F → Safe v w s (lone v S n t x s)) := by
  refine (safe_units mu ok (fun _ k => k.units mu _) ?_ ?_ ?_).2 <;> split <;> first | rfl | exact (load_F mu).2.1 | exact forall_mem_cons.2 ⟨‹_›, (load_F mu).2.1⟩

omit mu in
/-- a send passes no input spent below epoch x; a spent input passes only if the server is not void and some spend query of an epoch it is in has no reply -/
theorem gate_safe (ok : w.Ok v) {x n t u y} (T : AllT v w s.F) (g : gate v S s x n t = true) (sp : w.Sp n u y) :
    x ≤ u / v.E ∧ ¬ (S.void s.τ = false → ∀ e, w.In v n e → S.ans s.τ (.spend n e) ≠ []) := by
  obtain ⟨c, q, _, h⟩ := of_decide_eq_true g
  have := ok.sp sp (cred_lf T c)
  have h := h (u / v.E) (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))) (Nat.div_le_div_right (by omega))
  split at h
  · obtain ⟨_, r⟩ := mem_rows.1 h; exact (T _ r ⟨u, y, sp, rfl⟩).elim
  · exact ⟨by omega, fun tr => tr q.2 _ ⟨u, y, sp, rfl⟩ h⟩
omit mu in
theorem disc_all (tr : S.True v w) {τ lo e} : ∀ f ∈ S.ans τ (.disc lo e), (fits v (.disc lo e) f && v.ok f) = true := fun f m => by
  simp [(tr.good _ _ f m).resolve_right fun ⟨_, _, _, u, _⟩ => nomatch u]
/-! True servers. -/
omit mu in
def Live (v : Env N B X) (w : World N B) (s : St N B X) : Prop := AllT v w s.F ∧ s.bad = false ∧ s.stop = false
variable (ok : w.Ok v) (tr : S.True v w)
include ok tr
theorem pass_live {qs d0} (h : Live v w s) (l : ∀ q ∈ qs s.F, Leg v d0 s.F q) : Live v w (pass v S qs s) ∧
    ∀ q ∈ qs s.F, took v S s.τ q ⊆ (pass v S qs s).F ∧ (q.must = true → S.ans s.τ q ≠ []) := by
  have ne : ∀ q ∈ qs s.F, q.must = true → S.ans s.τ q ≠ [] := fun q m k => by
    have := l q m
    cases q <;> cases k
    · refine tr.leaf _ _ _ (this.elim (fun a => ?_) fun ⟨_, _, a, c⟩ => ?_)
      · obtain ⟨_, a⟩ := mem_founds.1 a; exact ok.rc (h.1 _ a)
      · obtain ⟨_, a⟩ := mem_owns.1 a; exact ok.chg (h.1 _ a) c
    · obtain ⟨a, _, b⟩ := this; exact tr.file _ _ _ _ (cred_lf h.1 b) a
  refine ⟨⟨fun f m => (pass_new mu m).elim (h.1 f) fun ⟨_, _, a, _, k⟩ => ((tr.good _ _ _ a).resolve_right (by simp [k])).2.2, ?_, by rw [(pass_F mu qs).2.2.2, h.2.2, tr.void]; rfl⟩,
    fun q m => ⟨fun f a => ?_, ne q m⟩⟩
  · simp only [pass, h.2.2, h.2.1, tr.void, Bool.or_self, Bool.false_eq_true, ite_false, Bool.false_or, any_eq_false, Bool.or_eq_true, not_or,
      any_eq_true, Bool.and_eq_true, isEmpty_iff]
    exact fun q m => ⟨fun ⟨x, f, a, b⟩ => (tr.good _ _ f a).elim (fun g => by simp [g] at b) fun ⟨_, n, e, u, i⟩ => by
      subst u; obtain ⟨_, y⟩ := mem_mems.1 (by simpa [Need.lax] using x); exact i (h.1 _ y), fun b => ne q m b.1 b.2⟩
  · rw [(pass_F mu qs).1, h.2.2, tr.void]
    exact mem_append_left _ (mem_flatMap.2 ⟨q, m, a⟩)
theorem pass_got {qs q} (h : Live v w s) (l : ∀ q ∈ qs s.F, Leg v 0 s.F q) (m : q ∈ qs s.F) (ne : q.must = true ∨ ∃ n e, q = .spend n e ∧ w.In v n e) :
    ∃ f ∈ (pass v S qs s).F, fits v q f = true := by
  have := (pass_live mu ok tr h l).2 q m
  obtain ⟨f, a⟩ := exists_mem_of_ne_nil _ (ne.elim this.2 fun ⟨_, _, u, i⟩ => u ▸ tr.spend _ _ _ i)
  have g := (tr.good _ _ _ a).resolve_right fun ⟨_, _, _, u, i⟩ => by
    subst u; exact ne.elim nofun fun ⟨_, _, u, j⟩ => by cases u; exact i j
  exact ⟨f, this.1 (mem_filter.2 ⟨a, by simp [g]⟩), g.1⟩
theorem turn_live (e) (h : Live v w s) : let z := turn v S e s; Live v w z ∧ s.F ⊆ z.F ∧ (z.F.length = s.F.length → z.F = s.F) ∧ z.dc = s.dc ∧
    (∀ n t, (n, t) ∈ founds s.F → t / v.E = e → (n, t) ∈ creds z.F) ∧ ∀ n t, (n, t) ∈ creds s.F → t / v.E ≤ e →
      (v.out e = true → marked v z.F n = true ∨ (n, e) ∈ rows z.F ∨ (n, e) ∈ mems z.F) ∧
      ((v.out e = true → marked v s.F n = true ∨ (n, e) ∈ rows s.F ∨ (n, e) ∈ mems s.F) → w.In v n e → marked v z.F n = true) := by
  have h1 := (pass_live (qs := (look v · e)) (d0 := 0) mu ok tr h leg.1).1
  have h2 := (pass_live (qs := (get v · e)) (d0 := 0) mu ok tr h1 leg.2.1).1
  have h3 := (pass_live (qs := (test v · e)) (d0 := 0) mu ok tr h2 leg.2.2).1
  have g1 := fun q => pass_got (qs := (look v · e)) (q := q) mu ok tr h leg.1
  have g2 := fun q => pass_got (qs := (get v · e)) (q := q) mu ok tr h1 leg.2.1
  have g3 := fun q => pass_got (qs := (test v · e)) (q := q) mu ok tr h2 leg.2.2
  have p1 := pass_F (S := S) (s := s) mu (look v · e)
  unfold turn
  generalize pass v S (look v · e) s = s1 at *
  have p2 := pass_F (S := S) (s := s1) mu (get v · e)
  generalize pass v S (get v · e) s1 = s2 at *
  have p3 := pass_F (S := S) (s := s2) mu (test v · e)
  generalize pass v S (test v · e) s2 = z at *
  have u1 : s.F <:+ s1.F := ⟨_, p1.1.symm⟩; have u2 : s1.F <:+ s2.F := ⟨_, p2.1.symm⟩; have u3 : s2.F <:+ z.F := ⟨_, p3.1.symm⟩
  have u := (u1.trans u2).trans u3
  have met : ∀ n t, ((n, t) ∈ founds s1.F ∨ ∃ p y, (p, t, y) ∈ owns s1.F ∧ n ∈ v.chg y) → t / v.E = e → (n, t) ∈ creds z.F := fun n t a b => by
    refine fm_mono u3.subset (if c : (n, t) ∈ creds s1.F then fm_mono u2.subset c else ?_)
    obtain ⟨f, m, ft⟩ := g2 _ (mem_map_of_mem (mem_owed.2 ⟨a, b, c⟩)) (.inl rfl)
    cases f <;> simp [fits] at ft; exact mem_creds.2 ⟨_, ft.1 ▸ ft.2 ▸ m⟩
  refine ⟨h3, u.subset, fun l => (u.eq_of_length l.symm).symm, by rw [p3.2.1, p2.2.1, p1.2.1],
    fun n t a => met n t (.inl (fm_mono u1.subset a)), fun n t c b => ⟨fun o => ?_, fun q ⟨t', y, sp, ep⟩ => ?_⟩⟩
  · refine Classical.byContradiction fun x => ?_
    simp only [not_or] at x
    obtain ⟨f, m, ft⟩ := g3 (.file n e) (by
      simp only [test, o, ite_true]
      exact mem_map.2 ⟨(n, t), mem_filter.2 ⟨mem_pend.2 ⟨fm_mono (u1.trans u2).subset c, b, Bool.eq_false_iff.2 fun k => x.1 (marked_mono u3.subset k),
        fun k => x.2.1 (fm_mono u3.subset k)⟩, decide_eq_true fun k => x.2.2 (fm_mono u3.subset k)⟩, rfl⟩) (.inl rfl)
    cases f <;> simp [fits] at ft <;> obtain ⟨rfl, rfl⟩ := ft
    · exact x.2.1 (mem_rows.2 ⟨_, m⟩)
    · exact x.2.2 (mem_mems.2 ⟨_, m⟩)
  · cases k : marked v s.F n
    case true => exact marked_mono u.subset k
    have nr : (n, e) ∉ rows s.F := fun r => let ⟨_, r⟩ := mem_rows.1 r; h.1 _ r ⟨t', y, sp, ep⟩
    obtain ⟨t2, y2, a⟩ : ∃ t2 y2, (n, t2, y2) ∈ owns s1.F := Classical.byContradiction fun x => by
      obtain ⟨f, m, ft⟩ := g1 (.spend n e) (mem_map.2 ⟨(n, t), mem_filter.2 ⟨mem_pend.2 ⟨c, b, k, nr⟩, decide_eq_true
        ⟨fun ⟨_, _, _⟩ a e => by cases e; exact x ⟨_, _, fm_mono u1.subset a⟩, fun _ o => ((q o).resolve_left (by simp [k])).resolve_left nr,
          by simp [mu]⟩⟩, rfl⟩) (.inr ⟨_, _, rfl, t', y, sp, ep⟩)
      cases f <;> simp [fits] at ft; exact x ⟨_, _, mem_owns.2 ⟨_, ft.1 ▸ m⟩⟩
    obtain ⟨_, a'⟩ := mem_owns.1 a
    obtain ⟨rfl, rfl⟩ := ok.once (cred_lf h.1 c) sp (h1.1 _ a')
    exact marked_iff.2 ⟨_, _, fm_mono (u2.trans u3).subset a, fun c' m => met _ _ (.inr ⟨_, _, a, m⟩) ep⟩
variable {R : N → Nat → Prop} (hR : ∀ n t, R n t → w.Lf n t)
omit mu ok tr in
/-- after i turns of unit e -/
structure Q (v : Env N B X) (w : World N B) (R : N → Nat → Prop) (e i : Nat) (F : List (Fact N B X)) : Prop where
  root : ∀ n t, R n t → t / v.E = e → (n, t) ∈ founds F ∨ (n, t) ∈ creds F
  a : ∀ n t, Scan v w R n t → t / v.E ≤ e → t < e * v.E + i / 2 → (n, t) ∈ creds F
  b : ∀ n t, Scan v w R n t → t / v.E ≤ e → 1 ≤ i → t < e * v.E + (i - 1) / 2 → v.out e = true →
    marked v F n = true ∨ (n, e) ∈ rows F ∨ (n, e) ∈ mems F
  c : ∀ n t, Scan v w R n t → t / v.E ≤ e → 2 ≤ i → t < e * v.E + (i - 2) / 2 → w.In v n e → marked v F n = true
include hR
omit mu tr in
theorem scan_lf {n t} (h : Scan v w R n t) : w.Lf n t := by cases h with | root h => exact hR _ _ h | chg _ a b => exact ok.chg a b
theorem turn_Q {e i} (h : Live v w s) (q : Q v w R e i s.F) : Q v w R e (i+1) (turn v S e s).F := by
  obtain ⟨l, u, _, _, f, g⟩ := turn_live mu ok tr e h
  have c : ∀ n t, Scan v w R n t → t / v.E ≤ e → 1 ≤ i → t < e * v.E + (i - 1) / 2 → w.In v n e → marked v (turn v S e s).F n = true :=
    fun n t a b x y => (g n t (q.a n t a b (by omega)) b).2 (q.b n t a b x y)
  refine ⟨fun n t a b => (q.root n t a b).imp (fm_mono u ·) (fm_mono u ·), fun n t a b x => ?_,
    fun n t a b _ x => (g n t (q.a n t a b x) b).1, fun n t a b x y => c n t a b (by omega) y⟩
  by_cases y : t < e * v.E + i / 2
  · exact fm_mono u (q.a n t a b y)
  have ep : t / v.E = e := Nat.le_antisymm b ((Nat.le_div_iff_mul_le ok.pos).2 (by omega))
  cases a with
  | root a => exact (q.root n t a ep).elim (f n t · ep) (fm_mono u ·)
  | @chg p r _ _ _ a sp m =>
    have lf := scan_lf ok hR a; have := (ok.sp sp lf).1
    exact mark_chg ok l.1 lf (c p r a (ep ▸ Nat.div_le_div_right (by omega)) (by omega) (by omega) ⟨_, _, sp, ep⟩) sp n m
theorem loop_Q {e} : ∀ f k i s, Live v w s → Q v w R e i s.F → let z := loop v S e f k s
    Live v w z ∧ s.F ⊆ z.F ∧ z.dc = s.dc ∧ Q v w R e (i + f) z.F
  | 0, _, _, _, h, q => ⟨h, Subset.refl _, rfl, q⟩
  | f+1, k, i, s, h, q => by
    obtain ⟨l, u, fx, d, _⟩ := turn_live mu ok tr e h
    simp only [loop]; split
    · next x =>
      have fx := fx (x.resolve_right (by simp [l.2.1]))
      refine ⟨l, u, d, fx.symm ▸ ?_⟩
      generalize f + 1 = j
      induction j with
      | zero => exact q
      | succ j ih => exact fx ▸ turn_Q mu ok tr hR h ih
    · have := loop_Q f (k+1) (i+1) _ l (turn_Q mu ok tr hR h q)
      exact ⟨this.1, u.trans this.2.1, this.2.2.1.trans d, by rw [show i + (f+1) = i + 1 + f by omega]; exact this.2.2.2⟩
omit mu ok tr hR in
/-- before unit e -/
structure Pre (v : Env N B X) (w : World N B) (R : N → Nat → Prop) (e : Nat) (s : St N B X) : Prop where
  live : Live v w s
  root : ∀ n t, R n t → (n, t) ∈ founds s.F ∨ (n, t) ∈ creds s.F ∨ (w.Rd n t ∧ s.dc ≤ t)
  a : ∀ n t, Scan v w R n t → t / v.E < e → (n, t) ∈ creds s.F
  done : ∀ n t j, Scan v w R n t → t / v.E ≤ j → j < e → Done v w s.F j n
theorem unit_Pre {e} (p : Pre v w R e s) : Pre v w R (e+1) (unit v S s e) := by
  have lt : ∀ t, t / v.E ≤ e → t < e * v.E + v.E := fun t h => by
    have := (Nat.div_lt_iff_lt_mul ok.pos).1 (Nat.lt_succ_of_le h); rwa [Nat.succ_mul] at this
  obtain ⟨r, er, l, u, d, g⟩ : ∃ r, disc v S e s = r ∧ Live v w r ∧ s.F ⊆ r.F ∧ (r.dc = s.dc ∨ e * v.E ≤ s.dc ∧ r.dc ≤ (e + 1) * v.E) ∧
      ∀ n t, w.Rd n t → s.dc ≤ t → t / v.E = e → (n, t) ∈ founds r.F := by
    refine ⟨_, rfl, ?_⟩
    unfold disc; split
    · have k := pass_live (qs := fun _ => [.disc s.dc e]) (d0 := 0) mu ok tr p.live (forall_mem_singleton.2 (Nat.zero_le _))
      have g : ∀ n t, w.Rd n t → s.dc ≤ t → t / v.E = e → (n, t) ∈ founds (pass v S (fun _ => [.disc s.dc e]) s).F := fun n t a c b =>
        let ⟨x, m⟩ := tr.disc s.τ n t _ a c; mem_founds.2 ⟨x, (k.2 _ (.head _)).1 (mem_filter.2 ⟨b ▸ m, disc_all tr _ (b ▸ m)⟩)⟩
      simp only; split
      · next z => exact ⟨k.1, pass_sub mu _, .inr ⟨z.1, by show max _ _ ≤ _; omega⟩, g⟩
      · exact ⟨k.1, pass_sub mu _, .inl (pass_F mu _).2.1, g⟩
    · exact ⟨p.live, Subset.refl _, .inl rfl, fun _ t _ x y => by have := lt t (by omega); rw [Nat.add_mul] at *; omega⟩
  obtain ⟨l', u', d', q⟩ := loop_Q mu ok tr hR (e := e) (2 * v.E + 2) 0 0 r l ⟨fun n t a b => (p.root n t a).elim (.inl <| fm_mono u ·)
    (·.elim (.inr <| fm_mono u ·) fun c => .inl (g n t c.1 c.2 b)),
    fun n t a _ x => fm_mono u (p.a n t a ((Nat.div_lt_iff_lt_mul ok.pos).2 x)), by omega, by omega⟩
  obtain ⟨_, x⟩ := unit_eq (S := S) (s := s) mu e
  rw [x, er]
  have uu := u.trans u'
  refine ⟨l', fun n t a => ?_, fun n t a b => q.a n t a (by omega) (by have := lt t (by omega); omega), fun n t j a b c => ?_⟩
  · by_cases y : t / v.E = e
    · exact (q.root n t a y).imp_right .inl
    · exact (p.root n t a).imp (fm_mono uu ·) (·.imp (fm_mono uu ·) fun c => ⟨c.1, d' ▸ d.elim (· ▸ c.2) fun z => Nat.le_trans z.2
        ((Nat.le_div_iff_mul_le ok.pos).1 (by have := (Nat.le_div_iff_mul_le ok.pos).2 (Nat.le_trans z.1 c.2); omega))⟩)
  · by_cases y : j = e
    · subst y
      have k := q.c n t a b (by omega) (by have := lt t b; omega)
      exact ⟨k, fun o => (q.b n t a b (by omega) (by have := lt t b; omega) o).elim .inl
        (·.elim .inr fun m => let ⟨_, m⟩ := mem_mems.1 m; .inl (k (l'.1 _ m)))⟩
    · exact (p.done n t j a b (by omega)).imp (marked_mono uu <| · ·) fun z o => (z o).imp (marked_mono uu) (fm_mono uu ·)
omit hR
/-- SCAN. True servers, any cache whose surviving facts are true: the session ends, with no void or failure, at the closure of
    what the cache held and the receipts from Disc's cursor on; marks are exact; every file out has its row. -/
theorem session_scan (T : AllT v w (load v s).F) : let z := session v S s
    let R := fun n t => (n, t) ∈ founds (load v s).F ∨ (n, t) ∈ creds (load v s).F ∨ (w.Rd n t ∧ (load v s).dc ≤ t)
    Live v w z ∧ (∀ n t, (n, t) ∈ creds z.F ↔ Scan v w R n t) ∧ ∀ n t, (n, t) ∈ creds z.F → (marked v z.F n = true ↔ ∃ u y, w.Sp n u y) ∧
      ∀ e, t / v.E ≤ e → v.out e = true → marked v z.F n = true ∨ (n, e) ∈ rows z.F := by
  intro z R
  have ld := load_F (s := s) mu
  have hR : ∀ n t, R n t → w.Lf n t := fun n t h => h.elim (fun a => let ⟨_, a⟩ := mem_founds.1 a; ok.rc (T _ a)) (·.elim (cred_lf T) (ok.rc <| ok.rd ·.1))
  have cl := fun e (h : e < (load v s).a) => clean mu T (fall_cur mu h)
  have a0 : ∀ n t, Scan v w R n t → t / v.E < (load v s).a → (n, t) ∈ creds (load v s).F := fun n t h => by
    induction h with
    | root h => exact fun l => h.elim ((cl _ l).2.2.1 _ _ · rfl) (·.elim id fun c =>
        absurd (Nat.le_trans (cl _ l).2.1 c.2) (Nat.not_le.2 ((Nat.div_lt_iff_lt_mul ok.pos).1 (Nat.lt_succ_self _))))
    | chg h sp m ih =>
      intro l
      have lf := scan_lf ok hR h; have := Nat.div_le_div_right (c := v.E) (Nat.le_of_lt (ok.sp sp lf).1)
      exact mark_chg ok T lf (((cl _ l).2.2.2 _ _ (ih (by omega)) this).1 ⟨_, _, sp, rfl⟩) sp _ m
  have all : ∀ k e r, Pre v w R e r → Pre v w R (e + k) ((range' e k).foldl (unit v S) r) := fun k => by
    induction k with
    | zero => exact fun _ _ p => p
    | succ k ih => intro e r p; rw [show e + (k+1) = e + 1 + k by omega]; exact ih _ _ (unit_Pre mu ok tr hR p)
  have p := all ((v.b - 1) / v.E + 1 - (load v s).a) _ _ ⟨⟨T, ld.2.2.2.2.2⟩, fun n t h => h, a0,
    fun n t j a b c => (cl j c).2.2.2 n t (a0 n t a (by omega)) b⟩
  obtain ⟨a, e⟩ : ∃ a, z = { units v S (load v s).a (load v s) with a := a } := ⟨_, by simp only [z, session, fall, mu]; rfl⟩
  have sub := ((keeps (S := S) (d0 := (load v s).dc) mu (J := fun F _ _ => AllT v w F → Sub v w R F) fun u qs i l T =>
    pass_Sub mu (fun _ _ _ _ h _ x => .inr (.inr ⟨tr.only _ _ _ _ _ h, x⟩)) l T (i fun f m => T f (pass_sub mu qs m))).units mu (load v s).a
    ⟨Nat.le_refl _, fun _ => ⟨fun _ _ => .inl, fun _ _ m => .root (.inr (.inl m)), ld.2.2.1⟩⟩).2
  have lv : Live v w z := e ▸ p.live
  replace sub := (sub lv.1).cred
  have top : ∀ t, t < v.b → t / v.E < (load v s).a + ((v.b - 1) / v.E + 1 - (load v s).a) := fun t h => by
    have := Nat.div_le_div_right (c := v.E) (show t ≤ v.b - 1 by omega); omega
  have dn : ∀ n t j, (n, t) ∈ creds z.F → t / v.E ≤ j → j * v.E < v.b → Done v w z.F j n := fun n t j m x y =>
    e ▸ p.done n t j (sub n t m) x (by have := top _ y; rwa [Nat.mul_div_cancel _ ok.pos] at this)
  refine ⟨lv, fun n t => ⟨sub n t, fun h => e ▸ p.a n t h (top _ (ok.lt (scan_lf ok hR h)))⟩, fun n t m =>
    ⟨⟨((session_safe mu ok S s).2 lv.1).mark n, fun ⟨u, y, sp⟩ => ?_⟩, fun j x o => (dn n t j m x ?_).2 o⟩⟩
  · have := ok.sp sp (cred_lf lv.1 m)
    exact (dn n t _ m (Nat.div_le_div_right (by omega)) (Nat.lt_of_le_of_lt (Nat.div_mul_le_self ..) this.2)).1 ⟨u, y, sp, rfl⟩
  · have := ok.out o; have := ok.pos; rw [Nat.add_mul] at *; omega
end LedgerRules.ReadSession
#print axioms LedgerRules.ReadSession.session_safe
#print axioms LedgerRules.ReadSession.session_scan
