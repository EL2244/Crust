import Sylvanite.Proof.Math.Uc.QRealKeysInv
/-! Reference clashes, foreign keys under honest references, and undefined values are rare. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap.Keys
open Model Scheme Privacy
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {C : S.ClientSim}
  {L : S.Last} {K : Kit S O} {reply : C.St → Comp Q R Bytes} {setLens : List ℕ → C.St → C.St}
  {M : Model Q R} {cKey cLoad cBlind cEval cFin cVal : ℕ} {lim : ℕ∞} {α β : Type}
  {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF : ℕ}
  (h : Setting C L K reply setLens M cKey cLoad cBlind cEval cFin cVal)

theorem dummyRun_eq : dummyRun K C lim Z = M.run (dummyProg K C lim Z) := rfl

/-! ### Clashes -/

/-- Runs the clients and passes the servers' calls on. -/
noncomputable def inward : ∀ q : Both, Cls C → M.Adv Srv (Srv.Ans Leak) (BothR Leak q × Cls C)
  | .inl q, s => (·, s) <$> call (RG := Srv.Ans Leak) q
  | .inr q, s => alone (hon ((S.simulated C.marked false).clients ⊤ q s))

theorem serve_inward (A : M.Adv Both (BothR Leak) β) :
    serve S.servers (wrap inward A ({} : Cls C)) {} =
      (fun o => ((o.1, o.2.2), o.2.1)) <$> serve (par C) A ({}, {}) := by
  rw [serve_wrap_of _ _ (fun q s => (fun o => (o.1, o.2.2, o.2.1)) <$> par C q (s.2, s.1)) (by
    rintro (q | q) s <;> simp [inward, par, both, Functor.map_map]
    erw [hon_map, Functor.map_map])]
  have : ∀ (s : Par C), serve (M := M) (fun q (s : Cls C × S.Servers) => (fun o => (o.1, o.2.2, o.2.1)) <$>
      par C q (s.2, s.1)) A (s.2, s.1) = (fun o => (o.1, o.2.2, o.2.1)) <$> serve (par C) A s := by
    induction A with
    | pure a => exact fun _ => rfl
    | sample p k ih => exact fun s => congrArg (Comp.sample p) (funext fun b => ih b s)
    | query q k ih =>
      intro s
      rcases q with q | q
      · exact congrArg (Comp.query q) (funext fun r => ih r s)
      · change serve _ (call (RG := BothR Leak) q >>= k) _ = _ <$> serve _ (call (RG := BothR Leak) q >>= k) _
        simp only [serve_bind, serve_call, hon_map, bind_map_left, map_bind, ih]
  rw [this ({}, {}), Functor.map_map]

include h in
theorem _root_.Sylvanite.Final.Uc.Wrap.stale_le {εD εF} (hd : S.KdfCore M εD) (hf : S.FreshCore M εF) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (dummyRun K C lim Z) (fun o => o.1.2.m.stale ∧ o.1.2.m.alien = false) ≤ εD (tDummy S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) u + u ^ 2 * εF := by
  have := twins_le h.avg hd hf (A := wrap inward (midAdv K false lim Z) ({} : Cls C)) (n := (tDummy S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF)) (u := u) (by
      rw [wrap_eq]
      refine Cost.sim ?_ (cost_midAdv h hZ) _
      rintro (q | q | q) s
      · exact Cost.map (Cost.ask ..) _
      · exact ((Hashes.call _).map _).mono zero_le
      · exact Hashes.hon (qbound_clients _ (marked_costs h) ..))
    (Calls.wrap (w := wKeys) (by rintro (q | q) s; exacts [(Calls.call _ _).map _, .alone _ _])
      (calls_midAdv h (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => le_rfl)
        (fun q e => by simp only [wKeys]; omega) hZ.key) _)
  rw [serve_inward, run_map', Pr_map] at this
  refine le_trans (Cl.avg_le h.avg (c := dummyProg K C lim Z) (c' := dummyProg K C lim Z)
    (E' := fun o => Twins (o.2.1.keys.map (pub S))) fun H w τ e t => Pr_mono _ fun o ho a => ?_) this
  have i := inv_run (M := M) (e := e) (t₀ := t) (Z := Z) (lim := lim) w h.nonce o ho
  exact i.keys ▸ i.stale a.1 a.2

/-! ### Postconditions of served runs -/

theorem Out.leaves {G σ τ : Type} {RG : G → Type} {g : ∀ q, σ → Comp Q R (RG q × σ)} {A : M.Adv G RG β} {p}
    (hA : A.Leaves p) {H} {e : ∀ x : M.E, τ → PMF (M.RE x × τ)} {t s} :
    ∀ o ∈ ((M.at H e t).run (serve (M := M) g A s)).support, p o.1 := by
  intro o ho
  rw [at_run] at ho
  obtain ⟨o', ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
  exact (hA.of_sim _ s).run _ _ o' ho'

/-! ### Other keys -/

/-- Loads the keys in turn. -/
def loadAll : List Load → Scheme.Env M Leak Unit
  | [] => pure ()
  | l :: ls => call (RG := Cli.Ans Leak) (Cli.load (I := List Bytes) l) >>= fun _ => loadAll ls

variable (S) in
def loaded : List Load → S.Clients → Comp Q R S.Clients
  | [], s => pure s
  | l :: ls, s => S.clients ⊤ (.load l) s >>= fun o => loaded ls o.2

theorem serve_loadAll (ls : List Load) (s : S.Clients) :
    serve (S.clients ⊤) (loadAll (M := M) ls) s = ((), ·) <$> hon (loaded S ls s) := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih => simp [loadAll, loaded, ih]

theorem calls_loadAll {w : Cli (List Bytes) → ℕ} {c} (hw : ∀ l, w (.load l) ≤ c) (ls : List Load) :
    Calls (loadAll (M := M) (Leak := Leak) ls) w (ls.length * c) := by
  induction ls with
  | nil => exact .pure ..
  | cons l ls ih => exact (((Calls.call _ _).mono (hw l)).bind fun _ => ih).mono (by simp [add_mul, add_comm])

theorem hashes_loadAll (ls : List Load) : Model.Hashes (loadAll (M := M) (Leak := Leak) ls) 0 := by
  induction ls with
  | nil => exact .pure ..
  | cons l ls ih => exact (Hashes.call _).bind fun _ => ih

theorem may_loaded {H : ∀ q, R q} {ls} {s s' : S.Clients} (m : May H (loaded S ls s) s') :
    s.valid ⊆ s'.valid ∧ s.short ⊆ s'.short ∧
    (∀ pk r, .full pk none ∈ ls → Names S H pk r → (r, pk) ∈ s'.valid) ∧
    ∀ sh r l ck, .short sh r ∈ ls → r ∈ s.valid.map Prod.fst → Gives H (S.stored sh r) (l, some ck) →
      (S.cref ck, sh) ∈ s'.short := by
  induction ls generalizing s with
  | nil => cases (PMF.mem_support_pure_iff ..).1 m; simp
  | cons x ls ih =>
    simp only [loaded, May, eval_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨o, ho, m⟩ := m
    obtain ⟨a, b, c, d⟩ := ih m
    obtain ⟨-, g₁, g₂, -⟩ := clients_grow _ s o ho
    refine ⟨List.Subset.trans g₁.subset a, List.Subset.trans g₂.subset b, fun pk r z n => ?_, fun sh r l ck z v g => ?_⟩
    · rcases List.mem_cons.1 z with rfl | z
      · obtain ⟨l, ck, g, rfl⟩ := n
        simp [clients, show (S.validate pk none).eval H = _ from g] at ho
        subst ho; exact a (by simp)
      · exact c pk r z n
    · rcases List.mem_cons.1 z with rfl | z
      · simp only [clients, v, not_true, if_false] at ho
        simp [show (S.stored sh r).eval H = _ from g] at ho
        subst ho; exact b (by simp)
      · exact d sh r l ck z (List.map_subset _ g₁.subset v) g

theorem loaded_append (ls ls' : List Load) (s : S.Clients) :
    loaded S (ls ++ ls') s = loaded S ls s >>= loaded S ls' := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih => simp [loaded, ih]

/-- The honest keys, the validated keys, and the short keys. -/
def replay (s : Mid) (c : Cls C) : List Load :=
  (s.keys.reduceOption.map (.full ·.1 none) ++ c.valid.map (.full ·.2 none)) ++
    c.short.map fun v => .short v.2 v.1

include h in
theorem _root_.Sylvanite.Final.Uc.Wrap.other_le {εK good} (hk : S.KeyCore M good εK) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (dummyRun K C lim Z) (fun o => o.1.2.m.other ∧ o.1.2.m.alien = false ∧ o.1.2.m.stale = false) ≤
      εK (tDummy S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) (qL + u) := by
  let A : Scheme.Env M Leak Unit := alone (dummyProg K C lim Z) >>= fun o =>
    loadAll ((replay (C := C) o.1.2 o.2.2).take (qL + u))
  have c : ∀ {w : Cli (List Bytes) → ℕ} {a}, (∀ l, w (.load l) ≤ a) → Calls A w ((qL + u) * a) := fun hw =>
    ((Calls.alone _ _).bind fun _ => (calls_loadAll hw _).mono
      (Nat.mul_le_mul_right _ (List.length_take_le ..))).mono (by simp)
  refine le_trans ?_ (hk A _ _ ⟨(Hashes.alone (cost_dummyProg h hZ)).bind (m := 0) fun _ => hashes_loadAll _,
    by simpa using c (a := 1) fun _ => le_rfl, by simpa using c (a := 0) fun _ => le_rfl,
    by simpa using c (a := 0) fun _ => le_rfl⟩)
  have e : ∀ p : PMF Bool, p false = Pr p (· = false) := fun p => by
    rw [Pr_eq_tsum, tsum_eq_single false] <;> simp
  rw [keyAdv_eq, keyBad, e, dummyRun_eq]
  simp only [A, serve_bind, serve_alone, bind_map_left, serve_loadAll, bind_assoc, ← hon_bind]
  refine Cl.avg_le h.avg fun H w τ e t => ?_
  classical
  rw [at_run_bind_hon, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  split_ifs with a
  swap; · exact zero_le
  refine (Pr_true _).ge.trans (Pr_mono _ fun b hb _ => ?_)
  have i := inv_run (M := M) (e := e) (t₀ := t) (Z := Z) (lim := lim) w h.nonce o ho
  have z := Out.leaves (M := M) (H := H) (e := e) (t := t) (sizes (K := K) (lim := lim) hZ) o ho
  rw [List.take_of_length_le (by
    have := i.count; have := List.reduceOption_length_le o.1.2.keys
    simp [replay]; omega), eval_bind] at hb
  obtain ⟨s, hs, hb⟩ := (PMF.mem_support_bind_iff ..).1 hb
  refine Unbound.judge w.key.load good ?_ b hb
  unfold replay at hs
  rw [loaded_append, eval_bind] at hs
  obtain ⟨s₁, h₁, h₂⟩ := (PMF.mem_support_bind_iff ..).1 hs
  obtain ⟨-, -, f, -⟩ := may_loaded h₁
  obtain ⟨g₁, -, -, g⟩ := may_loaded h₂
  obtain ⟨k, hk, x⟩ := i.other a.1
  have m : (k.2, k.1) ∈ s₁.valid := by
    refine f _ _ (List.mem_append_left _ (List.mem_map.2 ⟨k, List.reduceOption_mem_iff.2 hk, rfl⟩)) ?_
    rw [i.keys] at hk
    obtain ⟨y, hy, z⟩ := List.mem_map.1 hk
    obtain ⟨y', rfl, rfl⟩ := Option.map_eq_some_iff.1 z
    exact names_made w (i.made _ hy)
  by_cases l : s.valid.lookup k.2 = some k.1
  swap; · exact .inr (.inl ⟨_, g₁ m, l⟩)
  rcases x with ⟨pk, x, y⟩ | ⟨sh, x, y⟩
  · exact .inr (.inl ⟨(k.2, pk), g₁ (f _ _ (List.mem_append_right _ (List.mem_map.2 ⟨_, x, rfl⟩))
      (i.valid _ x)), fun z => y (Option.some.inj (z.symm.trans l))⟩)
  · obtain ⟨l', ck, b, c⟩ := i.short _ x
    exact .inr (.inr ⟨(k.2, sh), (show S.cref ck = k.2 from c) ▸ g sh _ _ _ (List.mem_map.2 ⟨_, x, rfl⟩)
      (List.mem_map.2 ⟨_, m, rfl⟩) b, _, l, y⟩)

/-! ### Zeros -/

/-- The points at which sessions asked for values, by key. -/
def claims (s : Mid) : List ((Bytes × Bytes) × List (Bytes × Bytes)) :=
  (List.range s.keys.length).map fun i =>
    (s.keys[i]?.join.getD ([], []), (s.own.filter (·.1 = i)).map Prod.snd)

theorem sum_filter_le (l : List Triple) (n : ℕ) :
    ((List.range n).map fun i => (l.filter (·.1 = i)).length).sum ≤ l.length := by
  have : ∀ n, ((List.range n).map fun i => (l.filter (·.1 = i)).length).sum = (l.filter (·.1 < n)).length := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      clear ih
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.filter_cons, List.map_singleton, List.sum_singleton] at ih ⊢
        split_ifs <;> simp at * <;> omega
  rw [this]; exact List.length_filter_le ..

include h in
theorem _root_.Sylvanite.Final.Uc.Wrap.zero_le {εZ} (hz : S.ZeroCore M L εZ) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (dummyRun K C lim Z) (fun o => o.1.2.m.zero ∧ o.1.2.m.alien = false ∧ o.1.2.m.stale = false) ≤
      εZ (tDummy S.nOut cKey cLoad cBlind cEval cFin cVal qH u qU qE qV qL qS qF) u ((qS + qF) * S.nOut) := by
  have hc := hz (alone ((fun o => claims o.1.2) <$> dummyProg K C lim Z)) _ u ((qS + qF) * S.nOut)
    (Hashes.alone ((cost_dummyProg h hZ).map _))
  refine le_trans ?_ hc
  clear hc
  simp only [serve_alone, Functor.map_map, bind_map_left]
  have : ∀ (p : Prop) [Decidable p] (c : Comp Q R Bool), (if p then hon c else Pure.pure true : M.Prog Bool) =
    hon (if p then c else Pure.pure true) := fun p _ c => by split <;> rfl
  simp only [this, dummyRun_eq]
  refine Cl.avg_le h.avg fun H w τ e t => ?_
  classical
  rw [at_run_bind_hon, pr_bind_ex, pr_eq_ex]
  refine ex_mono _ fun o ho => ?_
  have i := inv_run (M := M) (e := e) (t₀ := t) (Z := Z) (lim := lim) w h.nonce o ho
  have z := Out.leaves (M := M) (H := H) (e := e) (t := t) (sizes (K := K) (lim := lim) hZ) o ho
  rw [if_pos (c := _ ≤ u ∧ _) ⟨by simpa [claims] using z.1, by
    simpa [claims, Function.comp_def] using (sum_filter_le _ _).trans z.2.2⟩]
  split_ifs with a
  swap; · exact _root_.zero_le
  obtain ⟨x, hx, ⟨k, hk, p⟩, v⟩ := i.zero a.1
  obtain ⟨l, v⟩ := v k hk
  obtain ⟨l₁, p⟩ := p _ (List.mem_singleton_self _)
  have lt : x.1 < o.1.2.keys.length := by simpa [i.keys] using (List.getElem?_eq_some_iff.1 hk).1
  refine (Pr_true _).ge.trans (Pr_mono _ fun b hb _ => every_false (List.mem_map.2 ⟨_, List.mem_map.2
    ⟨x.1, List.mem_range.2 lt, rfl⟩, rfl⟩) (fun b hb => ?_) b hb)
  obtain ⟨s, hs, l₂, m⟩ := i.made k (List.mem_of_getElem? hk)
  obtain ⟨l₃, ck, g, r⟩ := w.honest.loads s hs _ _ _ m
  have e₁ : o.1.2.keys[x.1]?.join.getD ([], []) = (k.2, S.ref k.1) := by simp [i.keys, hk, pub]
  simp only [May, undefined, e₁, eval_map, eval_bind, show (S.validate k.2 _).eval H = _ from g,
    PMF.pure_bind, PMF.mem_support_map_iff] at hb
  obtain ⟨_, ⟨b', hb', rfl⟩, rfl⟩ := hb
  rw [Bool.not_not]
  refine every_false (List.mem_map.2 ⟨x.2, List.mem_map.2 ⟨x, by simp [hx], rfl⟩, rfl⟩) (fun c hc => ?_) b' hb'
  obtain ⟨y, f⟩ := w.key.fn k.2 (S.ref k.1) x.2.1 x.2.2
  have : y = none := by
    have := w.honest.consistent s hs _ _ _ m x.2.1 x.2.2
    rw [show (S.fn _ _ _ _).eval H = _ from f] at this
    exact ((PMF.mem_support_pure_iff ..).1 (this ▸ (PMF.mem_support_map_iff ..).2 ⟨_, v, rfl⟩)).symm
  subst this
  simpa [May, r, show (L.permit _ _ _).eval H = _ from p, show (S.fn _ _ _ _).eval H = _ from f,
    PMF.pure_map] using hc

end Sylvanite.Final.Uc.Wrap.Keys
