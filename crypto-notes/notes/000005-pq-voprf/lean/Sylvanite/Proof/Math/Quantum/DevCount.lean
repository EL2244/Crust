import Sylvanite.Proof.Math.Quantum.GuessCount
import Sylvanite.Proof.Math.Final.DevCount
/-! The expected number of sessions that accept a deviation, in the quantum random-oracle model. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Scheme.Kept
open Model Quantum Privacy
open _root_.Sylvanite.Comp hiding pure bind
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α Dg B : Type} (dg : ∀ q, R q → Option Dg) {p κ ε : ℝ≥0∞}
  {Leak : Type} {S : Scheme Q R Leak} (X : S.ClientSim)

abbrev Sess := (Bytes × Bytes × List Bytes) × (S.CK × Bytes × List Bytes) × X.St × Option (List X.Dev)

noncomputable def afterFinish (j : ℕ) (s : KeptClients X) (x : Sess X)
    (o : (Leak × Option (List X.Dev)) × X.St) :
    Comp Q R ((List Leak × Option (List Bytes)) × KeptClients X) :=
  (fun out => (([o.1.1], out), { s with
    sessions := s.sessions.set j (some (x.1, x.2.1, o.2, x.2.2.2.or o.1.2))
    accepted := s.accepted ++ out.toList.map fun y => ⟨x.1.1, x.1.2.1, x.1.2.2, y⟩
    rejected := s.rejected + if out.isSome then 0 else 1 })) <$>
  o.1.2.elim (pure none) fun d => some <$> (x.2.1.2.2.zip d).mapM fun xd =>
    (·.getD []) <$> X.fn x.2.1.1 xd.2 x.2.1.2.1 xd.1

theorem clients_finish (lim : ℕ∞) {j r} {s : KeptClients X} {x} (h : s.sessions[j]? = some (some x))
    (hl : ¬ lim ≤ s.rejected) : (S.simulated X.kept false).clients lim (.finish j r) s =
      X.finish x.2.2.1 r >>= afterFinish X j s x := by
  obtain ⟨a, b, st, m⟩ := x
  rw [clients]; erw [h]
  simp only [hl, if_false, simulated, ClientSim.kept, bind_assoc, bind_map_left]
  congr 1; funext ⟨⟨l, d⟩, st'⟩
  cases d <;> simp [afterFinish, map_def] <;> rfl

theorem clients_finish_skip (lim : ℕ∞) {j r} {s : KeptClients X}
    (h : ¬ ∃ x, s.sessions[j]? = some (some x) ∧ ¬ lim ≤ s.rejected) :
    (S.simulated X.kept false).clients lim (.finish j r) s = pure (([], none), s) := by
  simp only [clients]
  split
  · next e => rw [if_pos (by by_contra c; exact h ⟨_, e, c⟩)]
  · rfl

variable {X} {I : X.St → Prop}

theorem afterFinish_cost (H : Checks dg X B I p) (j s x o) :
    (afterFinish X j s x o).Cost (wDig dg) 0 := by
  refine Cost.map ?_ _
  rcases o with ⟨⟨l, _ | d⟩, st⟩
  · exact Cost.pure _ _
  refine Cost.map ?_ _
  induction x.2.1.2.2.zip d with
  | nil => exact Cost.pure _ _
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((H.fn ..).map _).bind (m := 0) fun _ => ih.bind (m := 0) fun _ => Cost.pure _ _

theorem clients_cost (H : Checks dg X B I p) (lim : ℕ∞) (q) (s : KeptClients X) :
    ((S.simulated X.kept false).clients lim q s).Cost (wDig dg) q.wFinish := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (H.validate ..).bind (m := 0) fun _ => Cost.pure _ _
  · simp only [clients]
    split_ifs
    · exact (H.stored ..).bind (m := 0) fun _ => Cost.pure _ _
    · exact Cost.pure _ _
  · simp only [clients]
    split
    · exact (((H.cstart ..).map _).map _).bind (m := 0) fun _ => Cost.pure _ _
    · exact Cost.pure _ _
  · by_cases h : ∃ x, s.sessions[j]? = some (some x) ∧ ¬ lim ≤ s.rejected
    · obtain ⟨x, h, hl⟩ := h
      rw [clients_finish X lim h hl]
      exact (H.cfinish ..).bind (m := 0) fun _ => afterFinish_cost dg H ..
    · rw [clients_finish_skip X lim h]; exact Cost.pure _ _

variable (I) in
/-- Sessions are in `I`, and at most `b` are marked. -/
def Sound (s : KeptClients X) (b : ℕ) : Prop :=
  (∀ x, some x ∈ s.sessions → I x.2.2.1) ∧ devMarks (kepts s.sessions) ≤ b

theorem clients_keep (H : Checks dg X B I p) (lim : ℕ∞) (q) (hq : q.wFinish = 0) {s : KeptClients X}
    {b} (hs : Sound I s b) :
    ((S.simulated X.kept false).clients lim q s).Sure fun o => Sound I o.2 b := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact (Sure.triv _).bind fun _ _ => hs
  · simp only [clients]
    split_ifs
    · exact (Sure.triv _).bind fun _ _ => hs
    · exact hs
  · have snoc : ∀ y : Option (_ × (S.simulated X.kept false).St), (∀ a ∈ y, I a.2.2.1 ∧ a.2.2.2 = none) →
        Sound I { s with sessions := s.sessions ++ [y] } b := fun y hy =>
      ⟨fun x hx => (List.mem_append.1 hx).elim (hs.1 x) fun m =>
        (hy x (List.mem_singleton.1 m).symm).1,
      (congrArg devMarks (kepts_snoc _ y)).trans_le ((marks_snoc _ fun a ha => by
        obtain ⟨c, rfl, rfl⟩ := Option.map_eq_some_iff.1 ha
        exact (hy c rfl).2).trans_le hs.2)⟩
    simp only [clients]
    split
    · refine Sure.bind (P := fun o => ∀ r ∈ o.2, I r.2.2.1 ∧ r.2.2.2 = none)
        (Sure.map (Sure.map ((H.start ..).mono fun o h r hr => ?_))) fun o ho => snoc _ fun x hx => ?_
      · obtain ⟨l, _ | a⟩ := o
        · cases hr
        · cases hr; exact ⟨h a rfl, rfl⟩
      · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hx
        exact ho r hr
    · exact snoc none fun _ h => by cases h
  · cases hq

theorem afterFinish_ends (j s x o) : (afterFinish X j s x o).Ends fun r =>
    r.2.sessions = s.sessions.set j (some (x.1, x.2.1, o.2, x.2.2.2.or o.1.2)) ∧
    s.rejected + (if o.1.2.isSome then 0 else 1) ≤ r.2.rejected := by
  rcases o with ⟨⟨l, _ | d⟩, st⟩
  · exact .pure _ ⟨rfl, le_rfl⟩
  · exact Ends.bind' _ fun _ => .pure _ ⟨rfl, by simp⟩

theorem clients_rejected (lim : ℕ∞) (q) (s : KeptClients X) :
    ((S.simulated X.kept false).clients lim q s).Ends fun o => s.rejected ≤ o.2.rejected := by
  rcases q with (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, t, xs⟩ | ⟨j, r⟩
  · exact Ends.bind' _ fun _ => .pure _ le_rfl
  · simp only [clients]
    split_ifs
    · exact Ends.bind' _ fun _ => .pure _ le_rfl
    · exact .pure _ le_rfl
  · simp only [clients]
    split
    · exact Ends.bind' _ fun _ => .pure _ le_rfl
    · exact .pure _ le_rfl
  · by_cases h : ∃ x, s.sessions[j]? = some (some x) ∧ ¬ lim ≤ s.rejected
    · obtain ⟨x, h, hl⟩ := h
      rw [clients_finish X lim h hl]
      exact Ends.bind' _ fun _ => (afterFinish_ends ..).mono fun _ h => le_self_add.trans h.2
    · rw [clients_finish_skip X lim h]; exact .pure _ le_rfl

variable (I p) in
/-- The call is a test followed by `K`. -/
def Tested (lim : ℕ) (q : Cli (List Bytes)) (s : KeptClients X) (t : Test Q Dg B p)
    (K : Bool → Comp Q R (q.Ans Leak × KeptClients X)) : Prop :=
  (S.simulated X.kept false).clients lim q s = runTest dg t >>= K ∧ q.wFinish = 1 ∧
  s.rejected < lim ∧ ∀ v, (K v).Cost (wDig dg) 0 ∧
    (K v).Ends fun o => s.rejected + (if v then 0 else 1) ≤ o.2.rejected ∧
      ∀ b, Sound I s b → Sound I o.2 (b + v.toNat)

theorem sound_set {s : KeptClients X} {b j} {x : Sess X} (h : Sound I s b)
    (e : s.sessions[j]? = some (some x)) {st d} (hI : I st) {v : Bool} (hv : OffOne X d → v = true)
    {s' : KeptClients X} (e' : s'.sessions = s.sessions.set j (some (x.1, x.2.1, st, x.2.2.2.or d))) :
    Sound I s' (b + v.toNat) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_or_eq_of_mem_set (e' ▸ hy) with hy | hy
    · exact h.1 y hy
    · cases hy; exact hI
  · have := marks_set (l := kepts s.sessions) (j := j) (x := x.2.2) (kepts_get e) (st, x.2.2.2.or d)
    rw [e']
    erw [kepts_set]
    cases v
    · exact (this.2.1 fun o => o.or.resolve_right fun c => by simpa using hv c).trans h.2
    · exact this.1.trans (Nat.add_le_add_right h.2 1)

theorem untested (H : Checks dg X B I p) {lim : ℕ} {q} {s : KeptClients X} {b} (hs : Sound I s b)
    (h : ¬ ∃ (t : Test Q Dg B p), ∃ K, Tested dg p I lim q s t K) :
    ((S.simulated X.kept false).clients lim q s).Sure fun o => Sound I o.2 b := by
  classical
  by_cases hq : q.wFinish = 0
  · exact clients_keep dg H _ q hq hs
  obtain ⟨j, r, rfl⟩ : ∃ j r, q = .finish j r := by cases q <;> simp_all [Cli.wFinish]
  by_cases e : ∃ x, s.sessions[j]? = some (some x) ∧ ¬ (lim : ℕ∞) ≤ s.rejected
  swap
  · rw [clients_finish_skip X _ e]; exact hs
  obtain ⟨x, e, hl⟩ := e
  have hx := hs.1 x (List.mem_of_getElem? e)
  rcases H.finish _ r hx with ⟨t, post, e₁, e₂, e₃⟩ | e'
  · refine (h ⟨t, fun v => afterFinish X j s x (post v), ?_, rfl, by simpa using hl, fun v =>
      ⟨afterFinish_cost dg H .., (afterFinish_ends ..).mono fun o ho => ⟨?_, fun b hb => ?_⟩⟩⟩).elim
    · rw [clients_finish X _ e hl, e₁, bind_map_left]
    · cases v
      · simpa [e₂] using ho.2
      · exact le_self_add.trans ho.2
    · refine sound_set hb e (e₃ v) (fun m => ?_) ho.1
      cases v
      · simp [OffOne, e₂] at m
      · rfl
  · rw [clients_finish X _ e hl]
    exact e'.bind fun o ho => (Ends.sure (afterFinish_ends ..)).mono fun r hr =>
      sound_set (v := false) hs e ho.2 (fun m => (ho.1 m).elim) hr.1

open Classical in
variable (B I p) in
/-- The clients, with their tests as calls. -/
noncomputable def viaTests (lim : ℕ) (q : Cli (List Bytes)) (s : KeptClients X) :
    (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) (q.Ans Leak × KeptClients X) :=
  if h : ∃ (t : Test Q Dg B p), ∃ K, Tested dg p I lim q s t K then
    call h.choose >>= fun v => alone (hon (h.choose_spec.choose v))
  else alone (hon ((S.simulated X.kept false).clients lim q s))

theorem serve_plain {β} (c : (qrom R M).Prog β) (b) :
    serve (counting dg (B := B) (p := p)) (alone c) b = (·, b) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    simp only [serve, alone] at ih ⊢
    simp only [subst_query, sim_bind, sim_ask, bind_map_left, ih]; rfl
  | sample p k ih => exact congrArg _ (funext ih)

theorem serve_viaTests (H : Checks dg X B I p) (lim : ℕ) (q) (s : KeptClients X) (b) :
    Prod.fst <$> serve (counting dg) (viaTests (M := M) B dg p I lim q s) b
      = hon ((S.simulated X.kept false).clients lim q s) ∧
    (Sound I s b → (serve (counting dg) (viaTests (M := M) B dg p I lim q s) b).Sure
      fun o => Sound I o.1.2 o.2) := by
  unfold viaTests
  split_ifs with h
  · obtain ⟨e, -, -, hK⟩ := h.choose_spec.choose_spec
    have : serve (counting dg) (call h.choose >>= fun v => alone (hon (h.choose_spec.choose v))) b
        = hon (runTest dg h.choose) >>= fun v =>
          (·, b + v.toNat) <$> hon (M := qrom R M) (h.choose_spec.choose v) := by
      simp only [← serve_plain dg (B := B) (p := p)]
      simp only [serve, call, sim_bind, sim_ask, counting, hon, subst_map, bind_map_left]
    rw [this, e]
    refine ⟨by simp [hon], fun hs => (Sure.triv _).bind fun v _ => Sure.map
      (((Ends.sure (hK v).2).mono fun o ho => ho.2 b hs).subst _)⟩
  · rw [serve_plain]
    exact ⟨by simp, fun hs => Sure.map ((untested dg H hs h).subst _)⟩

theorem viaTests_budget (lim : ℕ) (A : Env (qrom R M) Leak α) (s : KeptClients X) :
    (wrap (viaTests B dg p I lim) A s).Budget (onR fun _ v => if v then 0 else 1)
      (lim - s.rejected) := by
  induction A generalizing s with
  | pure a => trivial
  | sample P k ih => exact fun b => ih b s
  | query x k ih =>
    rcases x with x | q
    · exact fun r => ⟨Nat.zero_le _, ih r s⟩
    show Budget _ (viaTests B dg p I lim q s >>= fun o => wrap (viaTests B dg p I lim) (k o.1) o.2) _
    unfold viaTests
    split_ifs with h
    · obtain ⟨-, -, hl, hK⟩ := h.choose_spec.choose_spec
      rw [bind_assoc]
      refine fun v => ⟨?_, budget_plain (hK v).2 fun o ho => (ih _ _).mono ?_⟩
      · simp only [onR]; split_ifs <;> omega
      · have := ho.1; simp only [onR]; omega
    · exact budget_plain (clients_rejected _ q s) fun o ho => (ih _ _).mono (by omega)

theorem viaTests_cost (H : Checks dg X B I p) (lim : ℕ) (q) (s : KeptClients X) :
    (viaTests (M := M) B dg p I lim q s).Cost
      (Sum.elim (Sum.elim (qrom R M).cost (wDig dg)) fun _ => 1) q.wFinish := by
  have pl : ∀ {β} {c : Comp Q R β} {n}, c.Cost (wDig dg) n →
      (alone (hon c) : (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) β).Cost
        (Sum.elim (Sum.elim (qrom R M).cost (wDig dg)) fun _ => 1) n := fun h =>
    Cost.subst (fun _ => Cost.ask _) (Cost.subst (fun _ => Cost.ask _) h)
  unfold viaTests
  split_ifs with h
  · obtain ⟨-, e, -, hK⟩ := h.choose_spec.choose_spec
    rw [e]; exact (Cost.ask _).bind (m := 0) fun v => pl (hK v).1
  · exact pl (clients_cost dg H ..)

/-- **The counting core in the QROM**, if the two amplitudes add up to at most `ε'` and `δ`. -/
theorem countCore_qrom (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    (H : Checks dg X B I p) (hε : (1 + ε) * (rt p + rt (2 * κ)) ^ 2 ≤ ε) {ε'} {δ : ℕ → ℝ≥0∞}
    (h : ∀ (n T : ℕ) a, (rt (n * ε * a) + T * rt (8 * (T * κ))) ^ 2 ≤ n * ε' * a + δ T) :
    S.CountCore X (qrom R M) ε' fun qH qF => δ (qH + qF) := by
  intro α A lim qH qL qS qF a hA
  have key : ∀ (A : Env (qrom R M) Leak α) (s : KeptClients X) b,
      Prod.fst <$> serve (counting dg) (wrap (viaTests B dg p I lim) A s) b
        = serve ((S.simulated X.kept false).clients lim) A s ∧
      (Sound I s b → (serve (counting dg) (wrap (viaTests B dg p I lim) A s) b).Sure
        fun o => Sound I o.1.2 o.2) := fun A => by
    induction A with
    | pure a => exact fun s b => ⟨rfl, id⟩
    | sample P k ih =>
      exact fun s b => ⟨congrArg _ (funext fun x => (ih x s b).1), fun h x _ => (ih x s b).2 h⟩
    | query x k ih =>
      intro s b
      rcases x with x | q
      · exact ⟨congrArg _ (funext fun x => (ih x s b).1), fun h x => (ih x s b).2 h⟩
      obtain ⟨e, hS⟩ := serve_viaTests (M := M) dg H lim q s b
      have e' : serve (counting dg) (wrap (viaTests B dg p I lim) (.query (.inr q) k) s) b =
          serve (counting dg) (viaTests B dg p I lim q s) b >>= fun o =>
            serve (counting dg) (wrap (viaTests B dg p I lim) (k o.1.1) o.1.2) o.2 := sim_bind ..
      rw [e']
      refine ⟨?_, fun h => (hS h).bind fun o ho => (ih _ _ _).2 ho⟩
      show _ = hon _ >>= _
      rw [← e, map_bind, bind_map_left]
      exact congrArg _ (funext fun o => (ih _ _ _).1)
  obtain ⟨e, hS⟩ := key A {} 0
  refine le_trans ?_ ((count_qrom dg hκ hε (a := a) (c := wrap (viaTests B dg p I lim) A {}) (n := lim)
    (Cost.sim (w := fun x => Sum.elim (Sum.elim (qrom R M).cost fun _ => 1) (fun _ => 0) x +
      Sum.elim (fun _ => 0) Cli.wFinish x) (fun x s => ?_) (hA.hash.add hA.finish) _)
    (viaTests_budget dg lim A {})).trans (h ..))
  · rw [← e]
    simp only [Model.run, ex_bind, run_map, ex_map]
    refine ex_mono _ fun s _ => ex_mono _ fun o ho => ?_
    have := ((hS ⟨fun _ h => by simp at h, le_rfl⟩).run _ _ o ho).2
    gcongr
  · rcases x with x | q
    · refine Cost.map ((Cost.ask _).mono ?_) _
      rcases x with o | q
      · exact le_rfl
      · simp only [Sum.elim_inl, Sum.elim_inr, wDig]; split_ifs <;> simp
    · simpa using viaTests_cost dg H lim q s

end Sylvanite.Final.Scheme.Kept
