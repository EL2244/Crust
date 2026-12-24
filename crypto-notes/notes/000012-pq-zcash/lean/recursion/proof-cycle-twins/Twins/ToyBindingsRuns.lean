import Twins.ToyBothBindings
/-! The toy for SoundBoth: honest runs at any depth, a loop, a closed instance. -/
open Classical
noncomputable section
namespace LazyTwins
section
variable {T : Ty} {S : Sys T} {b : Com T} {B : T.C → Option T.V} {X : Log (Link T) (Rcd T)} {C V α β : Type}
/-- every stored record passes its visit -/
def Sys.FiledBoth (S : Sys T) (b : Com T) (B : T.C → Option T.V) (X : Log (Link T) (Rcd T)) : Prop := ∀ x ∈ X,
  run B (S.fit b x.1 x.2) = some () ∧ S.Opened B x.1.id (S.gw x.1.id x.2) ∧
    ∀ l ∈ S.links x.1.id (S.gw x.1.id x.2), ∃ y, (l, y) ∈ X
theorem Sys.visitBoth_ok (h : S.FiledBoth b B X) (A ls) (m : ∀ l ∈ ls, ∃ y, (l, y) ∈ X) :
    ∃ A', run B (S.visitBoth b (get X) A ls) = some A' := by
  induction A, ls using S.visitBoth_ind b with
  | nil A => exact ⟨A, by rw [Sys.visitBoth]; rfl⟩
  | cons A l ls ih1 ih2 =>
    obtain ⟨⟨y, m1⟩, m2⟩ := List.forall_mem_cons.1 m
    obtain ⟨x, e⟩ := Option.ne_none_iff_exists'.1 fun e => get_none e y m1
    obtain ⟨a1, a2, a3⟩ := h _ (get_mem e)
    by_cases q : b.key l ∈ A
    · obtain ⟨A', r⟩ := ih1 _ q fun j n => (List.mem_append.1 n).elim (a3 j) (m2 j)
      exact ⟨A', Sys.visitBoth_cons.2 ⟨x, e, a1, by rw [if_pos q]; exact ⟨a2, r⟩⟩⟩
    · obtain ⟨A', r⟩ := ih2 m2
      exact ⟨A', Sys.visitBoth_cons.2 ⟨x, e, a1, by rwa [if_neg q]⟩⟩
/-- **Completeness of TV**, for any answers -/
theorem Sys.accBoth_ok {D u o y} (h : S.FiledBoth b (get D) X) (a : S.Semi D u o) (m : (S.link u o.2, y) ∈ X) : S.AccBoth b D u :=
  let ⟨A', r⟩ := Sys.visitBoth_ok h _ [S.link u o.2] fun _ e => List.mem_singleton.1 e ▸ ⟨y, m⟩
  ⟨∅, X, _, .nil, run_bind_some.2 ⟨o, a.1, run_bind_some.2 ⟨(), run_test.2 a.2, run_bind_some.2 ⟨A', r, rfl⟩⟩⟩⟩
/-- never refuses, at most n calls -/
inductive Tot : Prog C V α → ℕ → Prop
  | ret {a n} : Tot (.ret a) n
  | call {c k n} : (∀ v, Tot (k v) n) → Tot (.call c k) (n + 1)
theorem Tot.bind {P : Prog C V α} {f : α → Prog C V β} {n m} (a : Tot P n) (c : ∀ x j, Tot (f x) (j + m)) (j) :
    Tot (P.bind f) (j + (m + n)) := by
  induction a with
  | @ret x n => exact (by omega : j + n + m = j + (m + n)) ▸ c x _
  | call _ ih => exact .call ih
theorem Tot.ends {P : Prog C V α} {n D r E} (a : Tot P n) (x : Ends P D r E) : r.isSome ∧ E.length ≤ D.length + n := by
  induction a generalizing D with
  | ret => cases x; simp
  | call _ ih =>
    cases x with
    | old _ y => exact (ih _ y).imp_right (by omega)
    | new _ y => exact (ih _ y).imp_right (by simp only [List.length_cons]; omega)
theorem get_of {B : C → Option V} {l : Log C V} (h : ∀ p ∈ l, B p.1 = some p.2) {p} (m : p ∈ l) : get l p.1 = some p.2 := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 fun e => get_none e p.2 m
  rw [e, ← h _ m, h _ (get_mem e)]
end
namespace BindingToy
open Sys
variable {K : Type} [Fintype K] [Inhabited K] (cm : ℕ → Prop)
/-- the prover's state: newest object, its verifier's output, its table, calls so far, records -/
structure St (K : Type) where
  (k : Kd K) (o : K × Ct (T K)) (w : ℕ) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K)))
/-- commit and prove: eight calls; the second table is junk -/
def prove (i : ℕ) (r : K) (x : K ⊕ K) (w y : ℕ) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  .call (6, [i, w], [], none) fun lam => .call (4, [y], [], none) fun v1 => .call (4, [1], [], none) fun sb =>
  .call (3, [0], [v1, sb], none) fun g => .call (2, [], [g, default], none) fun rt =>
  .call (0, [0], [default], some (.one i 0 x lam)) fun v4 => .call (0, [1], [v4], some (.com rt)) fun v5 =>
  .call (0, [2], [v5], some (.bit false)) fun v6 =>
  let t : Ct (T K) := [(.bit false, v6), (.com rt, v5), (.one i 0 x lam, v4)]
  .ret ⟨⟨i, r, lam, x, rt, g, sb, y, false⟩, (v6, t), w, ((4, [y], [], none), v1) :: ((3, [0], [v1, sb], none), g) ::
    ((2, [], [g, default], none), rt) :: ((0, [0], [default], some (.one i 0 x lam)), v4) ::
    ((0, [1], [v4], some (.com rt)), v5) :: ((0, [2], [v5], some (.bit false)), v6) :: cl,
    (⟨i, lam, t, True⟩, if cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) :: X⟩
/-- one node: fold, header, table, proof -/
def grow (i : ℕ) (r : K) (ks : List (St K)) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  let fm : Msg K := .fld (ks.map fun s => (s.k.id, 0, s.o.1))
  .call (1, [0], [default], some fm) fun f => .call (5, [i, 0], [r], none) fun h =>
  let cl := ((5, [i, 0], [r], none), h) :: ((1, [0], [default], some fm), f) :: cl
  let w := cd (r, ks.map (·.k), [fm], cl)
  prove cm i r (if i = 0 then .inr r else .inl h) w (if cm i then w else 0) cl X
/-- a payment over a history leaf, re-masked n times -/
def hon : ℕ → P (T K) (St K)
  | 0 => .call (9, [], [], none) fun r => (grow cm 0 r [] [((9, [], [], none), r)] []).bind fun s =>
      .call (9, [], [s.k.root], none) fun r' => grow cm 1 r' [s] (((9, [], [s.k.root], none), r') :: s.cl) s.X
  | n + 1 => (hon n).bind fun s => grow cm 2 s.k.root [s] s.cl s.X
def Inv (B : Cell K → Option K) (s : St K) : Prop := (∀ p ∈ s.cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6) ∧
  run (get s.cl) ((S cm).ver () (nd s.k)) = some s.o ∧ (S cm).FiledBoth (b cm) B s.X ∧
  ∃ y, ((S cm).link (nd s.k) s.o.2, y) ∈ s.X ∧ (S cm).gw s.k.id y = s.w
/-- a path of n slots in the extracted tables -/
def Down (D : L (T K)) : ℕ → Node (T K) → Prop
  | 0, _ => True
  | n + 1, u => ∃ c, (S cm).Child D u c ∧ Down D n c
variable {cm} {B : Cell K → Option K} {D : L (T K)}
theorem ver_weak {l k o} (a : run B ((S cm).ver () (nd k)) = some o) :
    run B ((mk cm l fun _ _ => True).ver () (nd k)) = some o ∧ (cm k.id → Chk cm ⟨k.id, 0, k.x⟩ k.col) :=
  let ⟨a0, v1, v4, v5, v6, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ver_nd.1 a
  ⟨ver_nd.2 ⟨a0, v1, v4, v5, v6, a1, a2, a3, a4, a5, a6, fun n => ⟨(a7 n).1, trivial⟩, a8⟩, fun n => (a7 n).2⟩
theorem chk_ok {i r h f} {ks : List (St K)} {cl : L (T K)} (c6 : ∀ p ∈ cl, p.1.1 ≠ 6) (ln : ks.length ≤ 1)
    (hk : ∀ s ∈ ks, run (get cl) ((S cm).ver () (nd s.k)) = some s.o) (al : (S cm : Sys (T K)).allow i (ks.map (·.k.id)))
    (ha : run (get cl) (ap i (ks.map (·.k.root))) = some r) (hh : get cl (5, [i, 0], [r], none) = some h)
    {fm} (e : fm = Msg.fld (ks.map fun s => (s.k.id, 0, s.o.1))) (hf : get cl (1, [0], [default], some fm) = some f)
    {w} (ew : w = cd (r, ks.map (·.k), [fm], cl)) : Chk cm ⟨i, 0, if i = 0 then .inr r else .inl h⟩ w ∧ prs w = cl ∧
      lks cm w = ks.map (fun s => (S cm).link (nd s.k) s.o.2) ∧ (fr w).kids = ks.map fun s => nd s.k := by
  have p : prs w = cl := by rw [ew, prs, dc_cd]; exact List.filter_eq_self.2 (by simpa using c6)
  have q : fr w = ⟨(), r, (), ks.map fun s => nd s.k, [fm], (), ()⟩ := by rw [ew, fr, dc_cd, List.map_map]; rfl
  have o : ∀ s ∈ ks, (run (get cl) ((S0 cm).ver () (nd s.k))).getD default = s.o := fun s m => by
    rw [S0, (ver_weak (hk s m)).1]; rfl
  refine ⟨.mk (out := fun c => (run (get cl) ((S0 cm).ver () c)).getD default) ?_ ?_ ?_, p, ?_, by rw [q]⟩
  · refine ⟨?_, ?_, ?_, ?_, p ▸ rfl, ?_⟩ <;> simp only [p, q]
    · by_cases z : i = 0 <;> simp [stm, mk, ask, z, hh]
    · intro z; rcases al with a | a | a <;> simp_all [mk]
    · rw [List.map_map]; exact al
    · intro c m'
      obtain ⟨s, m, rfl⟩ := List.mem_map.1 m'
      exact ⟨le_rfl, by rw [o s m]; exact (ver_weak (hk s m)).1⟩
    · rcases ks with _ | ⟨s, _ | _⟩
      · simp
      · have := o s List.mem_cons_self
        by_cases z : s.k.id = 0
        · simp [mk, nd, z]
        · rw [List.filter_eq_self.2 (by simp [mk, nd, z])]
          simp only [Sys.fold, List.map_cons, List.map_nil, this] at e ⊢
          simp [key, chain, pads, ask, named, mk, hf]
          simp [e, kidsIn, nd]
      · simp at ln
  · rw [p, q, List.map_map]; exact ha
  · rw [ew, dc_cd]
    intro k m'
    obtain ⟨s, m, rfl⟩ := List.mem_map.1 m'
    exact (ver_weak (l := lks cm) (hk s m)).2
  · rw [lks, p, q, List.map_map]
    exact List.map_congr_left fun s m => by simp only [Function.comp, o s m]; rfl
theorem grow_ok {i r ks cl X s'} (a : run B (grow cm i r ks cl X) = some s') (c6 : ∀ p ∈ cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6)
    (ln : ks.length ≤ 1) (hk : ∀ s ∈ ks, Inv cm B s ∧ s.cl ⊆ cl ∧ s.X = X) (F : (S cm).FiledBoth (b cm) B X)
    (al : (S cm : Sys (T K)).allow i (ks.map (·.k.id))) (ha : run (get cl) (ap i (ks.map (·.k.root))) = some r) :
    Inv cm B s' ∧ s'.k.id = i ∧ (fr s'.w).kids = ks.map fun s => nd s.k := by
  simp only [grow, run_call, Option.bind_eq_some_iff] at a
  obtain ⟨f, hf, h, hh, a⟩ := a
  generalize e : Msg.fld _ = fm at a hf
  generalize ec : _ :: _ :: cl = cl1 at a
  generalize ew : cd (K := K) _ = w at a
  obtain ⟨lam, h0, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨v1, h1, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨sb, h2, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨g, h3, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨rt, h4, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨v4, h5, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨v5, h6, a⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨v6, h7, a⟩ := Option.bind_eq_some_iff.1 a
  cases a
  have c1 : ∀ p ∈ cl1, B p.1 = some p.2 ∧ p.1.1 ≠ 6 := by simpa [← ec, hf, hh] using c6
  have up : ∀ {l : L (T K)}, l ⊆ cl → ∀ c v, get l c = some v → get cl1 c = some v := fun s c v e =>
    get_of (fun p m => (c1 p m).1) (p := (c, v)) (ec ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s (get_mem e))))
  obtain ⟨k1, k2, k3, k4⟩ := chk_ok (h := h) (f := f) (fun p m => (c1 p m).2) ln
    (fun s m => run_mono (up (hk s m).2.1) (hk s m).1.2.1) al (run_mono (up fun _ => id) ha)
    (by simp [← ec, LazyTwins.get]) e.symm (by simp [← ec, LazyTwins.get]) ew.symm
  have wb : w.bodd = false := by simp [← ew, cd]
  have gw : (S cm : Sys (T K)).gw i (if cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) = w := by
    split_ifs <;> rfl
  refine ⟨⟨by simpa [h1, h3, h4, h5, h6, h7] using c1, ver_nd.2 ⟨?_, v1, v4, v5, v6, ?_⟩, ?_, _, List.mem_cons_self, gw⟩, rfl, k4⟩
  · by_cases z : i = 0 <;> simp [stm, S0, mk, ask, z, ← ec, LazyTwins.get]
  · simp +contextual [LazyTwins.get, wb, k1]
  · refine List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_⟩, fun x m => ⟨(F x m).1, (F x m).2.1, fun l n =>
      ((F x m).2.2 l n).imp fun _ => List.mem_cons_of_mem _⟩⟩ <;> simp only [gw]
    · generalize (if i = 0 then Sum.inr r else Sum.inl h) = x at k1 ⊢
      by_cases z : cm i
      · rw [if_pos z] at h1 ⊢
        simp [fit, each, col, down, ask, b, S, mk, z, wb, bOf, nth, h1, h3, h4, test]
      · rw [if_neg z]
        simp [fit, ask, b, S, mk, z, h0, sOf, stOf, k1, test]
    · exact fun q m => ⟨q.2, (c1 q (k2 ▸ m)).1, rfl⟩
    · intro l m'
      obtain ⟨s, m, rfl⟩ := List.mem_map.1 (k3 ▸ show l ∈ lks cm w from m')
      obtain ⟨⟨-, -, -, y, j, -⟩, -, rfl⟩ := hk s m
      exact ⟨y, List.mem_cons_of_mem _ j⟩
theorem Inv.semi {s} (i : Inv cm (get D) s) : (S cm).Semi D (nd s.k) s.o :=
  ⟨run_mono (fun c v e => (i.1 _ (get_mem e)).1) i.2.1, nofun, fun _ => trivial⟩
theorem Inv.tab {s} (i : Inv cm (get D) s) (f : Free ((S cm).EvBoth (b cm)) D) : (S cm).tab D (nd s.k) = some s.w := by
  obtain ⟨y, m, e⟩ := i.2.2.2
  obtain ⟨W, _, _, _, t, -, -, l, -⟩ := (fit_tied sound keys (freeBoth f) i.semi (i.2.2.1 _ m).1).read sound keys f i.semi
  exact t.trans (congrArg _ (l.trans e))
theorem hon_ok {n s} (a : run (get D) (hon cm n) = some s) :
    Inv cm (get D) s ∧ s.k.id ≠ 0 ∧ (Free ((S cm).EvBoth (b cm)) D → Down cm D (n + 1) (nd s.k)) := by
  induction n generalizing s with
  | zero =>
    simp only [hon, run_call, run_bind, Option.bind_eq_some_iff] at a
    obtain ⟨r, e, s0, a, r', e', a'⟩ := a
    obtain ⟨i0, z, -⟩ := grow_ok a (by simp [e]) (by simp) (by simp) nofun (.inl ⟨rfl, rfl⟩) (by simp [ap, LazyTwins.get])
    obtain ⟨i1, z', q⟩ := grow_ok a' (List.forall_mem_cons.2 ⟨⟨e', by simp⟩, i0.1⟩) (by simp) (by simp [i0]) i0.2.2.1
      (.inr (.inl ⟨rfl, by simp [z]⟩)) (by simp [ap, LazyTwins.get])
    exact ⟨i1, by omega, fun f => ⟨nd s0.k, ⟨_, i1.tab f, q ▸ List.mem_cons_self⟩, trivial⟩⟩
  | succ n ih =>
    obtain ⟨s0, a, a'⟩ := run_bind_some.1 a
    obtain ⟨i0, z, d⟩ := ih a
    obtain ⟨i1, z', q⟩ := grow_ok a' i0.1 (by simp) (by simp [i0]) i0.2.2.1 (.inr (.inr ⟨rfl, _, z, rfl⟩)) rfl
    exact ⟨i1, by omega, fun f => ⟨nd s0.k, ⟨_, i1.tab f, q ▸ List.mem_cons_self⟩, d f⟩⟩
theorem hon_tot (n) : Tot (hon cm n : P (T K) _) (22 + 10 * n) := by
  have g : ∀ i r ks cl X j, Tot (grow cm i r ks cl X : P (T K) _) (j + 10) := fun _ _ _ _ _ _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  induction n with
  | zero => exact .call fun _ => (g _ _ _ _ _ 0).bind (m := 11) (fun _ j => .call fun _ => g _ _ _ _ _ j) 0
  | succ n ih => exact (by omega : 0 + (10 + (22 + 10 * n)) = 22 + 10 * (n + 1)) ▸ ih.bind (fun _ => g _ _ _ _ _) 0
theorem kap_le (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Unit => 0) (fun _ => 2) 0 1 Q + (2 : ℕ) * Q * (1 / Fintype.card K) ≤
    Q * (3 * Q + 5) / Fintype.card K := by
  have p : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have sq : (1 / (Fintype.card K : ℝ)) ^ 2 ≤ 1 / Fintype.card K := by field_simp; exact p
  have q : (0:ℝ) ≤ Q := by positivity
  have : (0:ℝ) ≤ Q ^ 2 * (1 / Fintype.card K) := by positivity
  simp only [kapRows, Fintype.sum_unique, div_eq_mul_one_div (Q * (3 * Q + 5) : ℝ)]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left sq q]
/-- **Honest runs**, any choice of committed ids, any depth: accepted always, and mostly with no event. -/
theorem honest (n) {Q : ℕ} (hQ : Q = 22 + 10 * n) : (∀ r E, Ends (hon cm n : P (T K) _) [] r E → ∃ u, (S cm).AccBoth (b cm) E u) ∧
    1 - (Q * (3 * Q + 5) : ℝ) / Fintype.card K ≤ pr (hon cm n : P (T K) _) [] fun E => Free ((S cm).EvBoth (b cm)) E ∧
      ∃ u, (S cm).AccBoth (b cm) E u ∧ (S cm).UnfBoth (b cm) E u ∧ Down cm E (n + 1) u := by
  have a : ∀ r E, Ends (hon cm n : P (T K) _) [] r E → ∃ u, (S cm).AccBoth (b cm) E u ∧
      (Free ((S cm).EvBoth (b cm)) E → Down cm E (n + 1) u) := fun r E x => by
    obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 ((hon_tot n).ends x).1
    obtain ⟨i, -, d⟩ := hon_ok x.ran
    obtain ⟨y, m, -⟩ := i.2.2.2
    exact ⟨_, accBoth_ok i.2.2.1 i.semi m, d⟩
  refine ⟨fun r E x => (a r E x).imp fun _ => And.left, le_trans ?_ (pr_mono (E := Free ((S cm).EvBoth (b cm))) fun r E x f =>
    ⟨f, (a r E x).imp fun u y => ⟨y.1, (y.1.accC sound keys f).unf sound keys f, y.2 f⟩⟩)⟩
  have := (eventBoth_le (P := hon cm n) (D0 := []) (Q := Q) (rare (K := K) (cm := cm)) (two (cm := cm)) trivial fun r E x D s _ =>
    (List.countP_le_length.trans s.length_le).trans (by simpa [hQ] using ((hon_tot n).ends x).2)).trans (kap_le Q)
  rw [pr_not] at this
  linarith
/-- **Closed instance** of the unfolding theorem for the four twins. -/
theorem closed {W : WorldMemo (T K)} {q n Q : ℕ} (w : W.Bound q n) (hQ : Q = q + n * 9) :
    pr (W.prog (S cm) (b cm) ∅) [] (fun E => ¬ (S cm).AlwaysBoth (b cm) ((S cm).AccBoth (b cm)) [] E) ≤
      Q * (3 * Q + 5) / Fintype.card K :=
  (four_any (D0 := []) sound rare two keys trivial (spentBoth sound keys adds8 w (by simp [size, hQ]))).trans (kap_le Q)
/-- **A loop.** With a hashed re-mask, TV passes an object on any root whose record links to itself;
each log that holds these calls has an event. -/
theorem loop (n : ¬ cm 2) (r : K) : ∃ (D : L (T K)) (u : Node (T K)), u.root = r ∧ ∀ E : L (T K),
    (∀ p ∈ D, get E p.1 = some p.2) → (S cm).AccBoth (b cm) E u ∧ ¬ Free ((S cm).EvBoth (b cm)) E := by
  let z : K := default
  let k : Kd K := ⟨2, r, z, .inl z, z, z, z, 0, false⟩
  let t : Ct (T K) := [(.bit false, z), (.com z, z), (.one 2 0 (.inl z) z, z)]
  let cl : L (T K) := [((4, [0], [], none), z), ((3, [0], [z, z], none), z), ((2, [], [z, z], none), z),
    ((0, [0], [z], some (.one 2 0 (.inl z) z)), z), ((0, [1], [z], some (.com z)), z), ((0, [2], [z], some (.bit false)), z),
    ((5, [2, 0], [r], none), z), ((1, [0], [z], some (.fld [(2, 0, z)])), z)]
  have v : run (get cl) ((S cm).ver () (nd k)) = some (z, t) :=
    ver_nd.2 ⟨by simp [stm, S0, mk, ask, k, cl, LazyTwins.get], z, z, z, z, by simp [k, cl, LazyTwins.get, n, z, t]⟩
  obtain ⟨w, ew⟩ : ∃ w, w = cd (r, [k], [Msg.fld [(2, 0, z)]], cl) := ⟨_, rfl⟩
  obtain ⟨k1, k2, k3, k4⟩ := chk_ok (cm := cm) (i := 2) (h := z) (f := z) (ks := [⟨k, (z, t), 0, [], []⟩]) (cl := cl)
    (by simp [cl]) le_rfl (by simpa using v) (.inr (.inr ⟨rfl, 2, nofun, rfl⟩)) rfl (by simp [cl, LazyTwins.get, k]) rfl
    (by simp [cl, LazyTwins.get, k, z]) ew
  refine ⟨((6, [2, w], [], none), z) :: cl, nd k, rfl, fun E e => ?_⟩
  obtain ⟨e1, e2⟩ := List.forall_mem_cons.1 e
  have i : Inv cm (get E) ⟨k, (z, t), w, cl, [(⟨2, z, t, True⟩, .inl w)]⟩ := by
    refine ⟨fun p m => ⟨e2 p m, by revert p; simp [cl]⟩, v, List.forall_mem_cons.2 ⟨⟨?_, fun q m => ⟨q.2, e2 q (k2 ▸ m), rfl⟩,
      fun l m => ⟨.inl w, by
        have : l ∈ lks cm w := m
        rw [k3] at this
        cases List.mem_singleton.1 this; exact List.mem_cons_self⟩⟩, nofun⟩, _, List.mem_cons_self, rfl⟩
    simp only at e1
    simp [fit, ask, b, S, mk, n, e1, sOf, stOf, t, test, show Chk cm ⟨2, 0, .inl z⟩ w from k1]
  have a := accBoth_ok i.2.2.1 i.semi List.mem_cons_self
  refine ⟨a, fun f => ?_⟩
  obtain ⟨⟨y, ay, -⟩, c, -⟩ := ((alwaysBoth (D0 := E) sound keys f E List.suffix_rfl List.suffix_rfl).1 _ a).2 _ .refl
  obtain ⟨x, g⟩ := Option.isSome_iff_exists.1 (c _ y y ⟨_, i.tab f, k4 ▸ List.mem_cons_self⟩ ay ay)
  exact (f.time_lt (get_mem g)).false
/-- the end has content: the root of an object that unfolds is the value of a logged ledger call -/
theorem unf_app {u} (h : (S cm).UnfBoth (b cm) D u) : ∃ p ∈ D, p.1.1 = 9 ∧ p.2 = u.root := by
  induction h with
  | @mk u W z f _ ih =>
    have a : run _ (ap u.id _) = _ := f.app
    unfold ap at a
    split at a
    · exact ⟨_, (older_suffix D z).subset (get_mem (by simpa using a)), rfl, rfl⟩
    · exact ⟨_, (older_suffix D z).subset (get_mem (by simpa using a)), rfl, rfl⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      exact Option.some.inj a ▸ ih c m
    · cases a
end BindingToy
end LazyTwins
