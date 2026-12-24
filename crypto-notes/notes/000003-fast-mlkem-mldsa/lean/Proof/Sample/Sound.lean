import Proof.Sample.SoundCall
/-! # From the checks at all heads (cut points of the loops) to the statement about the sampler -/
namespace PQ.Sample
open Isa Isa.Core X86 Sym

structure Inv (env : Env) (g : Shape) (s0 : State) (h : Head) (k c : Int) (s : State) : Prop where
  rip : s.rip = env.sym (.code h.pc)
  fixed : ∀ e ∈ h.fixed, ∀ σ, (valSV e.2).Is ⟨env, betaOf env, σ, σ⟩ (s.reg e.1)
  lin : ∀ e ∈ h.lin, s.reg e.1 = BitVec.ofInt 64 (ev (base g (g.shown s0) k c) 0 e.2)
  kept : ∀ l, l ∈ kept g ∨ Loc.count ≤ l → s.reg l = s0.reg l
  same : (worldOf g s0).Same s.mem
  left : h.m * k + h.r + posOf g (g.shown s0) h k = totalOf g (g.shown s0)
  le : posOf g (g.shown s0) h k ≤ totalOf g (g.shown s0)
  t0 : g.stride * t0Of g (g.shown s0) h k = 8 * posOf g (g.shown s0) h k
  pos : Pos c (sofar (g.shown s0) (t0Of g (g.shown s0) h k))
  mem : MemOk g.entry (g.out s0) (tgtOf g s0) (sofar (g.shown s0) (t0Of g (g.shown s0) h k)) s.mem
  inK : In k h.k
  inC : In c h.c

def sigOf (env : Env) (s0 s : State) (h : Head) (B : Bld) : Nat → W :=
  (Fn.mk h.lin.length B.body []).nodes (reads (betaOf env) s0.mem).fn (h.lin.map fun e => s.reg e.1)

def sceneOf (env : Env) (g : Shape) (s0 s : State) (h : Head) (k c : Int) (B : Bld) (R : Run) (l : Leaf) : Scene :=
  ⟨sigOf env s0 s h B, gamOf g (g.shown s0) h k c l, betaOf env, worldOf g s0, g.inp s0, s0.reg g.sig.sp, g.back s0,
    totalOf g (g.shown s0), posOf g (g.shown s0) h k, t0Of g (g.shown s0) h k, verdictOf g s0, sofar (g.shown s0), tgtOf g s0,
    apply (sigOf env s0 s h B) R.stores s.mem, tellOf g (g.shown s0)⟩

def wayOf (g : Shape) (p : Program) (h : Head) (B : Bld) (R : Run) (l : Leaf) : Way :=
  ⟨g, ⟨cfgOf p (Trie.ofList p.code), SMem.init p.data, defsOf B.rev⟩, h, R, l, B.rev.reverse.map (·.1)⟩

variable {env : Env} {p : Program} {entry : Nat} {g : Shape} {s0 s : State} {h : Head} {k c : Int} {B : Bld}

theorem sig_in {i e} (he : h.lin[i]? = some e) : sigOf env s0 s h B i = s.reg e.1 := by
  rw [sigOf, Fn.nodes_in _ _ _ _ (List.getElem?_eq_some_iff.1 he).1]
  simp [List.getD_eq_getElem?_getD, he]

theorem plain_ok {F : Calls} (hF : ∀ f x, F.pre f x) {σ} : ∀ {l : List (Nat × Stmt)}, plainBody l = true → ∀ e ∈ l, e.2.Ok F σ
  | [], _, _, h => by cases h
  | (i, st) :: r, hp, e, he => by
    cases st <;> first
      | (cases hp; done)
      | exact (List.mem_cons.1 he).elim (fun x => by subst x; first | trivial | exact hF _ _) (plain_ok hF (l := r) hp e)

theorem sig_holds (b : B.base = h.lin.length) (pl : plainBody B.rev = true) (wf : wfBody h.lin.length B.body = true) :
    B.Holds (reads (betaOf env) s0.mem) (sigOf env s0 s h B) := by
  refine B.holds_of_sat (b ▸ Fn.nodes_sat _ ⟨h.lin.length, B.body, []⟩ _ wf) fun st hs => ?_
  simp only [Bld.body, List.mem_reverse, List.mem_map] at hs
  obtain ⟨e, he, rfl⟩ := hs
  exact plain_ok (fun _ _ => trivial) pl e he

theorem text_ok (T : g.tidy = true) (P : g.Pre env p entry s0) {σ R l} (H : B.Holds (reads (betaOf env) s0.mem) σ) :
    (wayOf g p h B R l).x.Ok (betaOf env) s0.mem σ :=
  ⟨fun _ _ e => (H _ (defsOf_mem e)).1, fun _ hc =>
    SMem.init_sound (c := bare) rfl (hc ▸ (world_ok (code := .nil) T P).data)⟩

theorem fixedRegs_get : ∀ {l : List (Loc × Val)} {x v}, (fixedRegs l).get x = some v → ∃ e ∈ l, e.1 = x ∧ v = valSV e.2
  | [], _, _, h => by simp [fixedRegs] at h
  | a :: r, x, v, h => by
    rw [fixedRegs, Trie.get_set] at h
    split at h
    · cases h; exact ⟨a, List.mem_cons_self .., by simp [*], rfl⟩
    · obtain ⟨e, he, h⟩ := fixedRegs_get h; exact ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem inputs_get : ∀ {l : List (Loc × Form)} {i T x v}, (inputs i l T).get x = some v →
    T.get x = some v ∨ ∃ j e, l[j]? = some e ∧ e.1 = x ∧ v = .n (i + j)
  | [], _, _, _, _, h => Or.inl h
  | a :: r, i, T, x, v, h => by
    rcases inputs_get (l := r) h with h | ⟨j, e, h1, h2, h3⟩
    · rw [Trie.get_set] at h
      split at h
      · cases h; exact Or.inr ⟨0, a, rfl, by simp [*], rfl⟩
      · exact Or.inl h
    · exact Or.inr ⟨j + 1, e, h1, h2, by rw [h3]; congr 1; omega⟩

theorem linForms_get : ∀ {l : List (Loc × Form)} {i j f}, (linForms i l).get j = some f → ∃ n e, l[n]? = some e ∧ j = i + n ∧ f = e.2
  | [], _, _, _, h => by simp [linForms] at h
  | a :: r, i, j, f, h => by
    rw [linForms, Trie.get_set] at h
    split at h
    · cases h; exact ⟨0, a, rfl, ‹_›, rfl⟩
    · obtain ⟨n, e, h1, h2, h3⟩ := linForms_get h; exact ⟨n + 1, e, h1, by omega, h3⟩

theorem head_tidy (t : h.tidy = true) : (∀ e ∈ h.fixed, e.1 < Loc.count) ∧ (∀ e ∈ h.lin, e.1 < Loc.count ∧ e.2.length ≤ 7) ∧ 0 ≤ h.k.1 := by
  simp only [Head.tidy, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at t
  exact ⟨t.1.1.1, t.1.1.2, t.1.2⟩

theorem rel_start (t : h.tidy = true) (I : Inv env g s0 h k c s) :
    Rel ⟨env, betaOf env, sigOf env s0 s h B, sigOf env s0 s h B⟩ s.reg s.mem h.run s := by
  have t := head_tidy t
  refine ⟨I.rip, ⟨fun l v e => ?_, fun _ _ => rfl⟩, rfl⟩
  rcases inputs_get e with e | ⟨j, x, h1, rfl, rfl⟩
  · obtain ⟨x, hx, rfl, rfl⟩ := fixedRegs_get e
    exact ⟨I.fixed x hx _, t.1 x hx⟩
  · exact ⟨by rw [Nat.zero_add]; exact (sig_in h1).symm, (t.2.1 x (List.mem_of_getElem? h1)).1⟩

theorem gamOf_base {sh l j} (hj : j < 7) : gamOf g sh h k c l j = base g sh k c j := gam_below hj

theorem total_le (T : g.tidy = true) (P : g.Pre env p entry s0) : totalOf g (g.shown s0) + g.over ≤ 2 ^ 14 := by
  have T := tidy_parts T
  have : g.block * g.many s0 ≤ g.block * max 1 g.blocks := Nat.mul_le_mul_left _ P.many.2
  simp only [totalOf, Shape.shown]; omega

theorem ev_left {γ : Nat → Int} (h1 : γ 0 = 1) : ev γ 0 h.left = h.m * γ 5 + h.r := by
  rw [Head.left, ev_fadd, ev_fmul, ev_var, ev_cst h1]

theorem scene_ok (T : g.tidy = true) (P : g.Pre env p entry s0) (I : Inv env g s0 h k c s) {R l}
    (H : B.Holds (reads (betaOf env) s0.mem) (sigOf env s0 s h B))
    (A : ∀ a ∈ R.asm, ∀ fl : List (Nat × Nat × Bool), (∀ f ∈ fl, f ∈ l.shown ∧ (sceneOf env g s0 s h k c B R l).FlagIs f) →
      (g.timed = true → a.1.isPub ((wayOf g p h B R l).pub fl) = true) → (a.1.eval (sigOf env s0 s h B) != 0) = a.2) :
    (sceneOf env g s0 s h k c B R l).Ok (wayOf g p h B R l) where
  text := text_ok T P H
  one := gamOf_base (by decide)
  out := gamOf_base (by decide)
  stop := gamOf_base (by decide)
  sp := gamOf_base (by decide)
  link := gamOf_base (by decide)
  left := by
    show ev (gamOf g _ h k c l) 0 h.left + _ = _
    rw [ev_left (gamOf_base (by decide)), gamOf_base (by decide)]; exact I.left
  t0 := I.t0
  cand := fun _ => verdict_cand (tidy_parts T).1 (tidy_parts T).2.1
  tellFlag := fun hk t b => by
    show tellOf g _ t b = W.ofBool ((verdictOf g s0 t).isSome != b)
    rw [verdict_pattern, tellOf, show g.known = false from hk]; rfl
  tellCand := fun hk _ b => tell_cand (tidy_parts T).1 (tidy_parts T).2.1 hk b
  step := fun t => by show sofar _ _ = sofar _ _ + (verdictOf g s0 t).isSome.toNat; rw [verdict_pattern]; rfl
  tgt := fun _ _ => tgt_sofar
  pop := fun v t n h7 e => by
    obtain ⟨δ, h1, _⟩ := gam_at (S := sofar (g.shown s0)) (t0 := t0Of g (g.shown s0) h k) (i := 7) (γ := base g (g.shown s0) k c) e
    rwa [show 7 + (v - 7) = v by omega] at h1
  clamp := fun v f top h7 e hl => by
    obtain ⟨δ, h1, h2⟩ := gam_at (S := sofar (g.shown s0)) (t0 := t0Of g (g.shown s0) h k) (i := 7) (γ := base g (g.shown s0) k c) e
    rw [show 7 + (v - 7) = v by omega] at h1 h2
    rw [Def.val, ev_congr f 0 fun j hj => h2 j (by omega)] at h1
    exact h1
  rdIn := fun _ _ h1 h2 => Or.inl ⟨h1, h2⟩
  rdBack := fun a => ⟨Or.inr ⟨a, rfl, rfl⟩, by
    show g.back s0 = _
    rw [Shape.back, show g.a64 = false from a]; rfl⟩
  size := rfl
  low := ⟨P.low.1, P.low.2.1, total_le T P⟩
  tidy := T
  asm := A

theorem know_ok (T : g.tidy = true) (P : g.Pre env p entry s0) (t : h.tidy = true) (I : Inv env g s0 h k c s) {R l} :
    KOk (sceneOf env g s0 s h k c B R l) (wayOf g p h B R l) (h.know R) := by
  have low := P.low
  have tl := total_le T P
  have lf := I.left
  have le := I.le
  have gb : ∀ j, j < 7 → (sceneOf env g s0 s h k c B R l).γ j = base g (g.shown s0) k c j := fun j => gamOf_base
  refine ⟨fun i f e => ?_, ?_, fun e he => ?_, fun _ _ _ e => by simp [Head.know] at e, fun f hf => ?_, ⟨s.mem, apply_fwd .., I.mem⟩,
    fun x hx => Or.inl (List.mem_reverse.2 hx), nofun, nofun, ?_, rfl⟩
  · obtain ⟨n, x, h1, rfl, rfl⟩ := linForms_get e
    have m := List.mem_of_getElem? h1
    rw [ev_congr x.2 0 fun j hj => gb j (by have := ((head_tidy t).2.1 x m).2; omega), ← I.lin x m, Nat.zero_add]
    exact sig_in h1
  · let Q : Nat → Span → Prop := fun i x => In ((sceneOf env g s0 s h k c B R l).γ i) x
    simp only [Head.know]
    refine set_case (P := Q) (set_case (P := Q) (set_case (P := Q) (set_case (P := Q) (set_case (P := Q) (set_case (P := Q) (T := .nil)
      (fun _ _ e => by simp at e) ?_) ?_) ?_) ?_) ?_) ?_ <;> show In _ _ <;> rw [gb _ (by decide)]
    · exact ⟨Int.le_refl _, Int.le_refl _⟩
    · show In (g.out s0).toNat _; simp only [In, top]; omega
    · show In ((g.inp s0).toNat + totalOf g (g.shown s0)) _; simp only [In, top]; omega
    · show In (s0.reg g.sig.sp).toNat _; simp only [In, top]; omega
    · exact I.inK
    · exact I.inC
  · rw [List.mem_singleton.1 he, ev_fsub, ev_var, ev_left (gb 0 (by decide)), gb 2 (by decide), gb 5 (by decide)]
    show In ((g.inp s0).toNat + totalOf g (g.shown s0) - (h.m * k + h.r)) _
    simp only [In, top]; omega
  · rw [List.mem_singleton.1 hf, ev_var, gb 6 (by decide)]; exact I.pos
  · show g.stride * t0Of g (g.shown s0) h k ≤ 8 * totalOf g (g.shown s0)
    have := I.t0; omega

theorem valSV_any {v σ τ x} (h : (valSV v).Is ⟨env, betaOf env, σ, σ⟩ x) : (valSV v).Is ⟨env, betaOf env, τ, τ⟩ x := by
  cases v <;> exact h

/-- The state after a path: at the next head, with progress made, or after the return. -/
def After (env : Env) (g : Shape) (heads : List Head) (s0 : State) (h : Head) (k : Int) (s' : State) : Option (Nat × Int × Int) → Prop
  | some (j, k', c') => ∃ h', heads[j]? = some h' ∧ Inv env g s0 h' k' c' s' ∧
      (posOf g (g.shown s0) h k < posOf g (g.shown s0) h' k' ∨ (posOf g (g.shown s0) h k = posOf g (g.shown s0) h' k' ∧ h'.rank < h.rank))
  | none => g.Post s0 s'

theorem after_of (T : g.tidy = true) (P : g.Pre env p entry s0) (I : Inv env g s0 h k c s) {heads : List Head}
    (tidy : ∀ (j : Nat) h, heads[j]? = some h → Head.tidy h = true) {R l nx s'}
    (Z : (sceneOf env g s0 s h k c B R l).Ok (wayOf g p h B R l)) (D : Done (sceneOf env g s0 s h k c B R l) (wayOf g p h B R l))
    (E : Ends (sceneOf env g s0 s h k c B R l) (wayOf g p h B R l) heads nx)
    (RR : Rel ⟨env, betaOf env, sigOf env s0 s h B, sigOf env s0 s h B⟩ s.reg s.mem R s') : After env g heads s0 h k s' nx := by
  have T0 := tidy_parts T
  have kp : ∀ x, x ∈ kept g ∨ Loc.count ≤ x → s'.reg x = s0.reg x := fun x hx => by
    rw [← I.kept x hx]
    refine RR.regs.none x ?_
    rcases hx with hx | hx
    · exact D.kept x hx
    · cases e : R.regs.get x with
      | none => rfl
      | some v => have := (RR.regs.some x v e).2; omega
  have sm : (worldOf g s0).Same s'.mem := RR.mem ▸ apply_same (world_ok (code := .nil) T P).top I.same D.fine.2
  have reg : ∀ {x y}, RegIs (sceneOf env g s0 s h k c B R l) (wayOf g p h B R l) x y → s'.reg x = y :=
    fun ⟨v, h1, h2⟩ => h2 _ _ rfl (RR.regs.some _ v h1).1
  have lf := I.left
  have le := I.le
  have t0 := I.t0
  match nx with
  | some (j, k', c') =>
    obtain ⟨h', t, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := E
    have zl := Z.left
    have k0 : 0 ≤ (h'.m : Int) * k' := Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_trans (head_tidy (tidy j h' e1)).2.2 e7.1)
    change ev _ 0 h.left + (posOf g (g.shown s0) h k : Int) = (totalOf g (g.shown s0) : Int) at zl
    change 8 * ev _ 0 h.left = _ + ((g.stride * t : Nat) : Int) at e9
    have ps : 8 * posOf g (g.shown s0) h' k' = 8 * posOf g (g.shown s0) h k + g.stride * t := by
      rw [posOf]; omega
    have tt : t0Of g (g.shown s0) h' k' = t0Of g (g.shown s0) h k + t := by
      rw [t0Of, ps, ← t0, ← Nat.mul_add, Nat.mul_div_cancel_left _ T0.1]
    refine ⟨h', e1, ⟨?_, fun e he σ => valSV_any (RR.regs.some _ _ (e3 e he)).1, fun e he => ?_, kp, sm, by omega, by omega,
      by rw [tt, Nat.mul_add]; omega, tt ▸ e5, ?_, e7, e8⟩, ?_⟩
    · have := RR.rip
      rwa [show R.rip = _ from e2] at this
    · rw [reg (e4 e he).2]
      congr 1
      refine ev_congr _ 0 fun i hi => ?_
      have := (e4 e he).1
      have gb : ∀ j, j < 7 → (sceneOf env g s0 s h k c B R l).γ j = base g (g.shown s0) k c j := fun j => gamOf_base
      match i, (show i < 7 by omega) with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact gb _ (by decide)
      | 5, _ | 6, _ => rfl
    · rw [tt, RR.mem]; exact e6
    · rcases e10 with e10 | e10
      · have : 0 < g.stride * t := Nat.mul_pos T0.1 e10
        omega
      · by_cases z : g.stride * t = 0
        · exact Or.inr ⟨by omega, e10⟩
        · omega
  | none =>
    obtain ⟨t, n, e1, e2, e3, e4, e5, e6, e7, e8⟩ := E
    have vn : (s'.reg g.sig.value).toNat = n := by
      rw [show s'.reg g.sig.value = _ from reg e4, BitVec.toNat_ofNat]; omega
    have sl := sofar_le (g := g) (s0 := s0) (t0Of g (g.shown s0) h k + t)
    change Pos n (sofar (g.shown s0) (t0Of g (g.shown s0) h k + t)) at e5
    change MemOk g.entry (g.out s0) (tgtOf g s0) (sofar (g.shown s0) (t0Of g (g.shown s0) h k + t)) _ at e6
    have nv : n = min 256 (g.count s0 + (g.accepted (g.bytes s0)).length) := by
      rcases e8 with e8 | e8
      · simp only [Pos] at e5; omega
      · have := sofar_all (s0 := s0) T0.1 e8
        change sofar _ (t0Of g (g.shown s0) h k + t) = _ at this
        simp only [Pos] at e5; omega
    refine ⟨e1 _ _ rfl RR.rip, reg e2, fun x hx => ?_, vn.trans nv, ?_, sm⟩
    · rcases hx with hx | hx | ⟨a, rfl⟩
      · exact kp x (Or.inl hx)
      · exact kp x (Or.inr hx)
      · rw [P.control a]; exact (RR.regs.some _ _ (e3 a)).1
    · rw [vn]
      apply List.ext_getElem
      · simp only [entries_length, List.length_take, List.length_append]; exact nv
      · intro j h1 h2
        rw [entries_length] at h1
        have := e6 j (by simp only [Pos] at e5; omega)
        simp only [Shape.entries, List.getElem_map, List.getElem_range, List.getElem_take]
        rw [RR.mem]
        refine this.trans ?_
        rw [tgtOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take] at h2; omega)]; rfl

theorem leaf_of {f : Run → Leaf → Bool} : ∀ {Rs ls}, leavesOk f Rs ls = true → ∀ R ∈ Rs, ∃ l, f R l = true
  | [], _, _, _, h => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | a :: r, l :: ls, h, R, hR => by
    simp only [leavesOk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hR with rfl | hR
    · exact ⟨l, h.1⟩
    · exact leaf_of h.2 R hR

theorem headOk_tidy {cf m heads pl ls} (e : headOk g cf m heads h pl ls = true) : h.tidy = true := by
  unfold headOk at e
  split at e
  · simp only [Bool.and_eq_true] at e; exact e.1.1.1
  · cases e

/-- One path from a head, with the same trace for all calls with the same leakage. -/
theorem one_way (L : Loaded env p) (T : g.tidy = true) {heads : List Head} (tidy : ∀ (j : Nat) h, heads[j]? = some h → Head.tidy h = true) {pl ls}
    (e : headOk g (cfgOf p (Trie.ofList p.code)) (SMem.init p.data) heads h pl ls = true)
    (P : g.Pre env p entry s0) (I : Inv env g s0 h k c s) :
    ∃ tr nx, ∀ s1 s2 u, g.Pre env p entry s1 → Inv env g s1 h k c s2 → (g.timed = true ∧ g.shown s1 = g.shown s0) ∨ (s1 = s0 ∧ s2 = s) →
      ∃ n s', run env n u s2 = some (s', tr) ∧ (∀ e ∈ tr, g.Safe env p s1 e) ∧ After env g heads s1 h k s' nx := by
  have ht := headOk_tidy e
  unfold headOk at e
  split at e
  case h_2 => cases e
  rename_i Rs B ex
  simp only [Bool.and_eq_true] at e
  obtain ⟨le, fol, cover⟩ := explore_sound (cfg_wf (F := reads (betaOf env) s0.mem) L) ex
  obtain ⟨R, hR, asm⟩ := cover (sigOf env s0 s h B) nofun
  obtain ⟨l, hl⟩ := leaf_of e.2 R hR
  obtain ⟨gr, Tr, only, fol⟩ := fol R hR
  have holds := fun s1 s2 => sig_holds (env := env) (s0 := s1) (s := s2) (h := h) le.1 e.1.1.2 e.1.2
  have Z0 := scene_ok T P I (R := R) (l := l) (holds s0 s) fun a ha _ _ _ => asm a ha
  obtain ⟨D0, _⟩ := acts_sound Z0 (know_ok T P ht I) hl
  refine ⟨Tr (betaOf env) (sigOf env s0 s h B), l.acts.next (gamOf g (g.shown s0) h k c l), fun s1 s2 u P1 I1 rel => ?_⟩
  have last : ∀ Z : (sceneOf env g s1 s2 h k c B R l).Ok (wayOf g p h B R l), g.shown s1 = g.shown s0 →
      (Done (sceneOf env g s1 s2 h k c B R l) (wayOf g p h B R l) → ∀ a ∈ R.leaks, a.eval (sigOf env s1 s2 h B) = a.eval (sigOf env s0 s h B)) →
      ∃ n s', run env n u s2 = some (s', Tr (betaOf env) (sigOf env s0 s h B)) ∧
        (∀ e ∈ Tr (betaOf env) (sigOf env s0 s h B), g.Safe env p s1 e) ∧
        After env g heads s1 h k s' (l.acts.next (gamOf g (g.shown s0) h k c l)) := by
    intro Z sh ag
    obtain ⟨D, E⟩ := acts_sound Z (know_ok T P1 ht I1) hl
    have ag := ag D
    obtain ⟨n, s', r, RR, sf⟩ := fol (worldOf g s1) ⟨env, betaOf env, sigOf env s1 s2 h B, sigOf env s1 s2 h B⟩ s2.reg s2.mem s2 u rfl
      (world_ok T P1) I1.same (holds s1 s2) D.fine
      (fun a ha => by
        rw [← asm a ha, ag a.1 ((gr.seen a ha).resolve_left List.not_mem_nil)]) (rel_start ht I1)
    simp only [only _ _ _ ag] at r sf
    exact ⟨n, s', r, fun e he => safe_of P1 (sf e he), sh ▸ after_of T P1 I1 tidy Z D E RR⟩
  rcases rel with ⟨tm, sh⟩ | ⟨rfl, rfl⟩
  case inr => exact last Z0 rfl fun _ _ _ => rfl
  have agree : ∀ fl : List (Nat × Nat × Bool), (∀ f ∈ fl, f ∈ l.shown ∧ (sceneOf env g s1 s2 h k c B R l).FlagIs f) →
      Agree ((wayOf g p h B R l).pub fl) (sigOf env s1 s2 h B) (sigOf env s0 s h B) := fun fl hf =>
    pub_agree (text_ok T P1 (holds s1 s2)) (text_ok T P (holds s0 s)) (fun i hi => by
      have m := List.getElem?_eq_getElem (l := h.lin) hi
      rw [sig_in m, sig_in m, I1.lin _ (List.mem_of_getElem? m), I.lin _ (List.mem_of_getElem? m), sh]) fun f m => by
      have a : sigOf env s1 s2 h B f.1 = tellOf g (g.shown s1) (t0Of g (g.shown s1) h k + f.2.1) f.2.2 := (hf f m).2
      have b : sigOf env s0 s h B f.1 = tellOf g (g.shown s0) (t0Of g (g.shown s0) h k + f.2.1) f.2.2 :=
        (D0.shown tm).1 f (hf f m).1
      rw [a, b, sh]
  refine last (scene_ok T P1 I1 (holds s1 s2) fun a ha fl hf pb => ?_) sh fun D a ha => ?_
  · rw [(agree fl hf).atom (pb tm)]; exact asm a ha
  · exact (agree l.shown fun f m => ⟨m, (D.shown tm).1 f m⟩).atom ((D.shown tm).2 a ha)

def Good (env : Env) (p : Program) (g : Shape) (s0 s : State) (u : Nat → Loc → W) (tr : List Event) : Prop :=
  ∃ n s', run env n u s = some (s', tr) ∧ g.Post s0 s' ∧ ∀ e ∈ tr, g.Safe env p s0 e

section
variable (L : Loaded env p) (T : g.tidy = true) {heads : List Head}
  (ok : ∀ (j : Nat) h, heads[j]? = some h → ∃ pl ls, headOk g (cfgOf p (Trie.ofList p.code)) (SMem.init p.data) heads h pl ls = true)
include L T ok

theorem all_ways (P : g.Pre env p entry s0) : ∀ (a r : Nat) {j : Nat} {h k c s}, heads[j]? = some h → Inv env g s0 h k c s →
    totalOf g (g.shown s0) - posOf g (g.shown s0) h k = a → h.rank = r → ∀ u, ∃ tr, Good env p g s0 s u tr := by
  have tidy : ∀ (j : Nat) h, heads[j]? = some h → Head.tidy h = true := fun j h e => let ⟨_, _, x⟩ := ok j h e; headOk_tidy x
  intro a
  induction a using Nat.strongRecOn with | _ a iha =>
  intro r
  induction r using Nat.strongRecOn with | _ r ihr =>
  intro j h k c s hj I ha hr u
  obtain ⟨pl, ls, e⟩ := ok j h hj
  obtain ⟨tr, nx, w⟩ := one_way L T tidy e P I
  obtain ⟨n, s', r1, sf, af⟩ := w s0 s u P I (Or.inr ⟨rfl, rfl⟩)
  match nx with
  | none => exact ⟨tr, n, s', r1, af, sf⟩
  | some (j', k', c') =>
    obtain ⟨h', hj', I', pr⟩ := af
    have le := I'.le
    have : ∃ tr', Good env p g s0 s' (fun t => u (t + n)) tr' := by
      rcases pr with pr | pr
      · exact iha _ (by omega) _ hj' I' rfl rfl _
      · exact ihr _ (by omega) hj' I' (by omega) rfl _
    obtain ⟨tr', m, s'', r2, ps, sf'⟩ := this
    exact ⟨tr ++ tr', m + n, s'', run_append env n m u s s' s'' _ _ r1 r2, ps, fun e he => (List.mem_append.1 he).elim (sf e) (sf' e)⟩

theorem all_timed (tm : g.timed = true) (P : g.Pre env p entry s0) : ∀ (a r : Nat) {j : Nat} {h k c s}, heads[j]? = some h → Inv env g s0 h k c s →
    totalOf g (g.shown s0) - posOf g (g.shown s0) h k = a → h.rank = r →
    ∃ tr, ∀ s1 s2 u, g.Pre env p entry s1 → Inv env g s1 h k c s2 → g.shown s1 = g.shown s0 → Good env p g s1 s2 u tr := by
  have tidy : ∀ (j : Nat) h, heads[j]? = some h → Head.tidy h = true := fun j h e => let ⟨_, _, x⟩ := ok j h e; headOk_tidy x
  intro a
  induction a using Nat.strongRecOn with | _ a iha =>
  intro r
  induction r using Nat.strongRecOn with | _ r ihr =>
  intro j h k c s hj I ha hr
  obtain ⟨pl, ls, e⟩ := ok j h hj
  obtain ⟨tr, nx, w⟩ := one_way L T tidy e P I
  match nx with
  | none =>
    refine ⟨tr, fun s1 s2 u P1 I1 sh => ?_⟩
    obtain ⟨n, s', r1, sf, af⟩ := w s1 s2 u P1 I1 (Or.inl ⟨tm, sh⟩)
    exact ⟨n, s', r1, af, sf⟩
  | some (j', k', c') =>
    obtain ⟨_, s', _, _, h', hj', I', pr⟩ := w s0 s (fun _ _ => 0) P I (Or.inr ⟨rfl, rfl⟩)
    have le := I'.le
    have : ∃ tr, ∀ s1 s2 u, g.Pre env p entry s1 → Inv env g s1 h' k' c' s2 → g.shown s1 = g.shown s0 → Good env p g s1 s2 u tr := by
      rcases pr with pr | pr
      · exact iha _ (by omega) _ hj' I' rfl rfl
      · exact ihr _ (by omega) hj' I' (by omega) rfl
    obtain ⟨tr', w'⟩ := this
    refine ⟨tr ++ tr', fun s1 s2 u P1 I1 sh => ?_⟩
    obtain ⟨n, s3, r1, sf, h3, hj3, I3, _⟩ := w s1 s2 u P1 I1 (Or.inl ⟨tm, sh⟩)
    rw [hj'] at hj3; cases hj3
    obtain ⟨m, s4, r2, ps, sf'⟩ := w' s1 s3 (fun t => u (t + n)) P1 I3 sh
    exact ⟨m + n, s4, run_append env n m u s2 s3 s4 _ _ r1 r2, ps, fun e he => (List.mem_append.1 he).elim (sf e) (sf' e)⟩
end

theorem word_ofInt (x : W) : x = BitVec.ofInt 64 (x.toNat : Int) := eq_ofInt (by simp)

theorem inv_start (P : g.Pre env p entry s0) (rank : Nat) : Inv env g s0 (start g entry (g.many s0) rank) 0 (g.count s0) s0 := by
  have ps : posOf g (g.shown s0) (start g entry (g.many s0) rank) 0 = 0 := by simp [posOf, start, totalOf, Shape.shown]
  have t0 : t0Of g (g.shown s0) (start g entry (g.many s0) rank) 0 = 0 := by simp [t0Of, ps]
  have cn := P.count
  refine ⟨P.rip, fun e he σ => ?_, fun e he => ?_, fun _ _ => rfl, fun _ _ => rfl, by rw [ps]; simp [start, totalOf, Shape.shown],
    by rw [ps]; exact Nat.zero_le _, by rw [t0, ps]; rfl, by rw [t0]; exact Or.inl rfl, fun j hj => ?_,
    ⟨Int.le_refl _, Int.le_refl _⟩, by simp only [In, start]; omega⟩
  · rcases List.mem_append.1 he with he | he <;> split at he
    · cases he
    · rename_i a
      rw [List.mem_singleton.1 he]; exact P.control (by simpa using a)
    · cases he
    · rename_i b
      rw [List.mem_singleton.1 he]
      show s0.reg _ = BitVec.ofNat 64 (g.many s0)
      simp [Shape.many, b]
  · rcases List.mem_append.1 he with he | he
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · rw [ev_var]; exact word_ofInt _
      · rw [ev_fsub, ev_var, ev_cst rfl, ← Int.natCast_mul]
        show s0.reg (g.sig.arg 1) = BitVec.ofInt 64 ((s0.reg (g.sig.arg 1)).toNat + (g.block * g.many s0 : Nat) - (g.block * g.many s0 : Nat))
        rw [Int.add_sub_cancel]; exact word_ofInt _
      · rw [ev_var]; exact word_ofInt _
      · rw [ev_var]; exact word_ofInt _
    · split at he
      · rename_i a
        rw [List.mem_singleton.1 he, ev_var]
        show s0.reg A64.link = BitVec.ofInt 64 (g.back s0).toNat
        rw [Shape.back, ite_eq_left a]; exact word_ofInt _
      · cases he
  · rw [t0] at hj
    change j < min (g.count s0) 256 at hj
    rw [tgtOf, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [entries_length]; omega)]
    simp [Shape.entries, show j < g.count s0 by omega]

/-- A sampler whose heads all pass the check satisfies its statement. -/
theorem Samples.intro {name : String} {code m} {heads : List Head} (hn : p.labels.lookup name = some entry)
    (hc : code = Trie.ofList p.code) (hm : m = SMem.init p.data) (T : g.tidy = true)
    (ok : ∀ (j : Nat) h, heads[j]? = some h → ∃ pl ls, headOk g (cfgOf p code) m heads h pl ls = true)
    (st : ∀ b, 1 ≤ b → b ≤ max 1 g.blocks → ∃ rank, start g entry b rank ∈ heads) : Samples p name g := by
  subst hc hm
  refine ⟨entry, hn, fun env L => ?_⟩
  cases tm : g.timed
  · refine ⟨fun _ => [], fun s u P => ?_⟩
    obtain ⟨rank, hr⟩ := st _ P.many.1 P.many.2
    obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
    obtain ⟨tr, n, s', r, ps, sf⟩ := all_ways L T ok P _ _ hj (inv_start P rank) rfl rfl u
    exact ⟨n, s', tr, r, ps, sf, nofun⟩
  · have : ∀ sh : Shown, ∃ tr, ∀ s u, g.Pre env p entry s → g.shown s = sh → Good env p g s s u tr := by
      intro sh
      by_cases ex : ∃ s, g.Pre env p entry s ∧ g.shown s = sh
      · obtain ⟨s0, P, rfl⟩ := ex
        obtain ⟨rank, hr⟩ := st _ P.many.1 P.many.2
        obtain ⟨j, hj⟩ := List.getElem?_of_mem hr
        obtain ⟨tr, w⟩ := all_timed L T ok tm P _ _ hj (inv_start P rank) rfl rfl
        refine ⟨tr, fun s u P1 sh => w s s u P1 ?_ sh⟩
        have e1 : g.many s0 = g.many s := (congrArg (·.2.1) sh).symm
        have e2 : g.count s0 = g.count s := (congrArg (·.2.2.1) sh).symm
        rw [e1, e2]; exact inv_start P1 rank
      · exact ⟨[], fun s _ P e => absurd ⟨s, P, e⟩ ex⟩
    obtain ⟨Tr, hT⟩ := Classical.axiomOfChoice this
    refine ⟨Tr, fun s u P => ?_⟩
    obtain ⟨n, s', r, ps, sf⟩ := hT _ s u P rfl
    exact ⟨n, s', _, r, ps, sf, fun _ => rfl⟩

/-! ### Variants for a command that proves each head separately -/

/-- Each head of the list passes the check. -/
def Each (g : Shape) (c : Cfg) (m : SMem) (heads : List Head) (l : List Head) : Prop := ∀ h ∈ l, ∃ pl ls, headOk g c m heads h pl ls = true

theorem Each.nil {c m heads} : Each g c m heads [] := nofun

theorem Each.cons {c m heads l pl ls} (e : headOk g c m heads h pl ls = true) (r : Each g c m heads l) : Each g c m heads (h :: l) :=
  fun x hx => (List.mem_cons.1 hx).elim (fun y => y ▸ ⟨pl, ls, e⟩) (r x)

def Head.is (a b : Head) : Bool :=
  decide (a.pc = b.pc ∧ a.fixed = b.fixed ∧ a.lin = b.lin ∧ a.m = b.m ∧ a.r = b.r ∧ a.k = b.k ∧ a.c = b.c ∧ a.rank = b.rank)

/-- The entry state for each number of blocks is among the heads. -/
def startsOk (g : Shape) (entry : Nat) (heads : List Head) : Bool :=
  (List.range' 1 (max 1 g.blocks)).all fun b => heads.any fun h => h.is (start g entry b h.rank)

theorem Samples.ofEach {name : String} {code m} {heads : List Head} (hn : p.labels.lookup name = some entry)
    (hc : code = Trie.ofList p.code) (hm : m = SMem.init p.data)
    (T : (g.tidy && startsOk g entry heads) = true) (ok : Each g (cfgOf p code) m heads heads) : Samples p name g := by
  rw [Bool.and_eq_true] at T
  refine Samples.intro hn hc hm T.1 (fun _ h e => ok h (List.mem_of_getElem? e)) fun b h1 h2 => ?_
  obtain ⟨h, hh, e⟩ := List.any_eq_true.1 (List.all_eq_true.1 T.2 b (List.mem_range'_1.2 ⟨h1, by omega⟩))
  refine ⟨h.rank, ?_⟩
  generalize start g entry b h.rank = x at e
  obtain ⟨⟩ := h
  obtain ⟨⟩ := x
  simp only [Head.is, decide_eq_true_eq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact hh

end PQ.Sample

