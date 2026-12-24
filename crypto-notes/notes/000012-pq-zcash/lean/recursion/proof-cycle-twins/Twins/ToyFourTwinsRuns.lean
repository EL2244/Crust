import Twins.ToyFourTwins
import Twins.ToyLastStep
/-! Honest runs and closed ends in the toy. -/
open Classical
noncomputable section
namespace LazyTwins
section
variable {T : Ty} {S : Sys T} {b : Com T} {B : T.C → Option T.V} {X : Log (Link T) (Rcd T)} {C V α β : Type}
/-- every stored record passes its visit -/
def Sys.FiledJoint (S : Sys T) (b : Com T) (B : T.C → Option T.V) (X : Log (Link T) (Rcd T)) : Prop := ∀ x ∈ X,
  run B (S.fit b x.1 x.2) = some () ∧ S.Opened B x.1.id (S.gw x.1.id x.2) ∧
    ∀ l ∈ S.links x.1.id (S.gw x.1.id x.2), ∃ y, (l, y) ∈ X
theorem Sys.visitJoint_ok (h : S.FiledJoint b B X) (A ls) (m : ∀ l ∈ ls, ∃ y, (l, y) ∈ X) :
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
theorem Sys.accJoint_ok {D u o y} (h : S.FiledJoint b (get D) X) (a : S.Semi D u o) (m : (S.link u o.2, y) ∈ X) : S.AccBoth b D u :=
  let ⟨A', r⟩ := Sys.visitJoint_ok h _ [S.link u o.2] fun _ e => List.mem_singleton.1 e ▸ ⟨y, m⟩
  ⟨∅, X, _, .nil, run_bind_some.2 ⟨o, a.1, run_bind_some.2 ⟨(), run_test.2 a.2, run_bind_some.2 ⟨A', r, rfl⟩⟩⟩⟩
/-- never refuses, at most n calls -/
inductive TotJoint : Prog C V α → ℕ → Prop
  | ret {a n} : TotJoint (.ret a) n
  | call {c k n} : (∀ v, TotJoint (k v) n) → TotJoint (.call c k) (n + 1)
theorem TotJoint.bind {P : Prog C V α} {f : α → Prog C V β} {n m} (a : TotJoint P n) (c : ∀ x j, TotJoint (f x) (j + m)) (j) :
    TotJoint (P.bind f) (j + (m + n)) := by
  induction a with
  | @ret x n => exact (by omega : j + n + m = j + (m + n)) ▸ c x _
  | call _ ih => exact .call ih
theorem TotJoint.ends {P : Prog C V α} {n D r E} (a : TotJoint P n) (x : Ends P D r E) : r.isSome ∧ E.length ≤ D.length + n := by
  induction a generalizing D with
  | ret => cases x; simp
  | call _ ih =>
    cases x with
    | old _ y => exact (ih _ y).imp_right (by omega)
    | new _ y => exact (ih _ y).imp_right (by simp only [List.length_cons]; omega)
theorem get_ofJoint {B : C → Option V} {l : Log C V} (h : ∀ p ∈ l, B p.1 = some p.2) {p} (m : p ∈ l) : get l p.1 = some p.2 := by
  obtain ⟨w, e⟩ := Option.ne_none_iff_exists'.1 fun e => get_none e p.2 m
  rw [e, ← h _ m, h _ (get_mem e)]
end

namespace Joint
open Sys
variable {K : Type} [Fintype K] [Inhabited K] (a : Par K)
structure St (K : Type) where
  (k : Kd K) (o : K × Ct (T K)) (w : ℕ) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K)))
def prove (sp : P (T K) K) (i : ℕ) (r h : K) (ac : List (C0 K)) (w : ℕ) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  .call (6, [i, w], [], none) fun lam => .call (4, [w], [], none) fun v1 => sp.bind fun sb =>
  .call (3, [0], [v1, sb], none) fun g => .call (2, [], [g, default], none) fun rt =>
  .call (0, [0], [default], some (.one i 0 (.inl h) lam)) fun v4 => .call (0, [1], [v4], some (.com rt)) fun v5 =>
  .call (0, [2], [v5], some (.bit false)) fun v6 =>
  let t : Ct (T K) := [(.bit false, v6), (.com rt, v5), (.one i 0 (.inl h) lam, v4)]
  .ret ⟨⟨i, r, lam, h, rt, g, sb, w, w, w, false, ac⟩, (v6, t), w, ((4, [w], [], none), v1) :: ((3, [0], [v1, sb], none), g) ::
    ((2, [], [g, default], none), rt) :: ((0, [0], [default], some (.one i 0 (.inl h) lam)), v4) ::
    ((0, [1], [v4], some (.com rt)), v5) :: ((0, [2], [v5], some (.bit false)), v6) :: [((5, [i, 0], [r], some (.acc ac)), h)],
    (⟨i, lam, t, w⟩, if a.cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) :: X⟩
def accOf (ks : List (St K)) : List (C0 K) := ks.flatMap fun s => s.k.acc ++ [(s.k.id, 0, .inl s.k.h, s.k.hint)]
/-- a node lists its own calls only: the child's verifier, fold, header, application -/
def grow (sp : P (T K) K) (i : ℕ) (r y : K) (ks : List (St K)) (cl : L (T K)) (X : Log (Link (T K)) (Rcd (T K))) : P (T K) (St K) :=
  let fm : Msg K := .fld (ks.map fun s => (s.k.id, 0, s.o.1, s.k.hint))
  .call (1, [0], [default], some fm) fun f => .call (5, [i, 0], [r], some (.acc (accOf ks))) fun h =>
  let cl := ((5, [i, 0], [r], some (.acc (accOf ks))), h) :: ((1, [0], [default], some fm), f) :: cl
  prove a sp i r h (accOf ks) (cd (r, y, accOf ks, ks.map (·.k), [fm], cl)) cl X
def sib : P (T K) K := .call (4, [1], [], none) .ret
def hon (y : K) : ℕ → P (T K) (St K)
  | 0 => .call (9, [], [y], none) fun r => grow a sib 1 (if a.ln then a.F y else r) y [] (if a.ln then [] else [((9, [], [y], none), r)]) []
  | n + 1 => (hon y n).bind fun s => grow a sib 2 s.k.root y [s] s.cl s.X
def Inv (B : Cell K → Option K) (s : St K) : Prop := (∀ p ∈ s.cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6) ∧
  run (get s.cl) ((S a).ver () (nd s.k)) = some s.o ∧ (S a).FiledJoint (b a) B s.X ∧
  (∃ y, ((S a).link (nd s.k) s.o.2, y) ∈ s.X ∧ (S a).gw s.k.id y = s.w) ∧ (S a).tru (accOf [s])
def Down (D : L (T K)) : ℕ → Node (T K) → Prop
  | 0, _ => True
  | n + 1, u => ∃ c, (S a).Child D u c ∧ Down D n c
variable {a} {B : Cell K → Option K} {D : L (T K)}
theorem ver_nd {k o} : run B ((S a).ver () (nd k)) = some o ↔ B (5, [k.id, 0], [k.root], some (.acc k.acc)) = some k.h ∧
    ∃ v1 v4 v5 v6, B (4, [k.col], [], none) = some v1 ∧
    B (3, [0], [if k.s then k.sib else v1, if k.s then v1 else k.sib], none) = some k.g ∧
    B (2, [], [k.g, default], none) = some k.rt ∧ B (0, [0], [default], some (.one k.id 0 (.inl k.h) k.lam)) = some v4 ∧
    B (0, [1], [v4], some (.com k.rt)) = some v5 ∧ B (0, [2], [v5], some (.bit k.s)) = some v6 ∧
    (v6 = default ∨ (k.col.bodd = k.s ∧ k.col = k.hint) ∧ (¬ a.cm k.id → k.v0 = k.hint)) ∧
    o = (v6, [(.bit k.s, v6), (.com k.rt, v5), (.one k.id 0 (.inl k.h) k.lam, v4)]) := by
  simp only [ver, run_bind_some, run_test, run_each]
  simp [key, stm, chain, opn, ask, S, mk, nd, stOf, nth, Option.bind_eq_some_iff, -Sum.exists]
  rintro -
  constructor
  · rintro ⟨v6, v4, v5, ⟨⟨a2, a3⟩, a4⟩, ⟨a5, a6⟩, a7, rfl⟩
    simp [bOf, path, ask, Option.bind_eq_some_iff] at a6
    obtain ⟨v1, a6, a8⟩ := a6
    exact ⟨v1, a6, a8, a5, _, a2, _, a3, _, a4, by simpa [sOf, stOf, bOf] using a7, rfl⟩
  · rintro ⟨v1, a6, a8, a5, _, a2, _, a3, _, a4, a7, rfl⟩
    exact ⟨_, _, _, ⟨⟨a2, a3⟩, a4⟩, ⟨a5, by simp [bOf, path, ask, a6]; exact a8⟩, by simpa [sOf, stOf, bOf] using a7, rfl⟩
theorem chk_ok {i r y h f ac} {ks : List (St K)} {cl : L (T K)} (c6 : ∀ p ∈ cl, p.1.1 ≠ 6) (ln : ks.length ≤ 1)
    (hk : ∀ s ∈ ks, run (get cl) ((S a).ver () (nd s.k)) = some s.o) (al : (S a : Sys (T K)).allow i (ks.map (·.k.id)))
    (ha : run (get cl) (ap a y i (ks.map (·.k.root))) = some r ∨ a.br y) (hh : get cl (5, [i, 0], [r], some (.acc ac)) = some h)
    {fm} (e : fm = Msg.fld (ks.map fun s => (s.k.id, 0, s.o.1, s.k.hint))) (hf : get cl (1, [0], [default], some fm) = some f)
    (hac : f = default ∨ ac = accOf ks)
    {w} (ew : w = cd (r, y, ac, ks.map (·.k), [fm], cl)) : Chk a ⟨i, 0, .inl h⟩ w ∧ prs w = cl ∧
      lks a w = ks.map (fun s => (S a).link (nd s.k) s.o.2) ∧ (fr w).kids = ks.map fun s => nd s.k := by
  have p : prs w = cl := by rw [ew, prs, dc_cd]; exact List.filter_eq_self.2 (by simpa using c6)
  have q : fr w = ⟨(), r, ac, ks.map fun s => nd s.k, [fm], (), ()⟩ := by rw [ew, fr, dc_cd, List.map_map]; rfl
  have wk : ∀ s ∈ ks, ∀ l c, run (get cl) ((mk a l c).ver () (nd s.k)) = some s.o := fun s m l c =>
    (congrArg _ (ver_eq ..)).trans (hk s m)
  have o : ∀ s ∈ ks, (run (get cl) ((S0 a).ver () (nd s.k))).getD default = s.o := fun s m => by
    rw [S0, wk s m]; rfl
  refine ⟨⟨⟨fun c => (run (get cl) ((S0 a).ver () c)).getD default, ?_⟩, ?_⟩, p, ?_, by rw [q]⟩
  · refine ⟨?_, nofun, ?_, ?_, by
      rcases al with ⟨rfl, e⟩ | ⟨rfl, -⟩
      · cases List.map_eq_nil_iff.1 e; rw [q]; rfl
      · exact p ▸ rfl, ?_⟩ <;> simp only [p, q]
    · simp [stm, mk, ask, hh]
    · rw [List.map_map]; exact al
    · intro c m'
      obtain ⟨s, m, rfl⟩ := List.mem_map.1 m'
      exact ⟨le_rfl, by rw [o s m]; exact wk s m _ _⟩
    · rcases ks with _ | ⟨s, _ | _⟩
      · simp
      · have := o s List.mem_cons_self
        obtain ⟨-, v1, v4, v5, v6, -, -, -, -, -, -, -, so⟩ := ver_nd.1 (hk s List.mem_cons_self)
        rw [List.filter_eq_self.2 (by simp [mk, nd])]
        simp only [Sys.fold, List.map_cons, List.map_nil, this] at e ⊢
        simp [key, chain, pads, ask, named, mk, hf]
        simpa [e, kidsIn, nd, fcl, so, sOf, stOf, accOf] using hac
      · simp at ln
  · rw [p, q, List.map_map]
    have : (dc w : Tb K).2.1 = y := by rw [ew, dc_cd]
    rw [this]; exact ha
  · rw [lks, p, q, List.map_map]
    exact List.map_congr_left fun s m => by simp only [Function.comp, o s m]; rfl
theorem grow_ok {sp i r y ks cl X s'} (x : run B (grow a sp i r y ks cl X) = some s') (c6 : ∀ p ∈ cl, B p.1 = some p.2 ∧ p.1.1 ≠ 6)
    (ln : ks.length ≤ 1) (hk : ∀ s ∈ ks, Inv a B s ∧ s.cl ⊆ cl ∧ s.X = X) (F : (S a).FiledJoint (b a) B X)
    (al : (S a : Sys (T K)).allow i (ks.map (·.k.id))) (ha : run (get cl) (ap a y i (ks.map (·.k.root))) = some r ∨ a.br y) :
    Inv a B s' ∧ (s'.k.id = i ∧ s'.k.root = r) ∧ (fr s'.w).kids = ks.map fun s => nd s.k := by
  simp only [grow, run_call, Option.bind_eq_some_iff] at x
  obtain ⟨f, hf, h, hh, x⟩ := x
  generalize e : Msg.fld _ = fm at x hf
  generalize ec : _ :: _ :: cl = cl1 at x
  generalize ew : cd (K := K) _ = w at x
  obtain ⟨lam, h0, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v1, h1, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨sb, h2, x⟩ := run_bind_some.1 x
  obtain ⟨g, h3, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨rt, h4, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v4, h5, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v5, h6, x⟩ := Option.bind_eq_some_iff.1 x
  obtain ⟨v6, h7, x⟩ := Option.bind_eq_some_iff.1 x
  cases x
  have c1 : ∀ p ∈ cl1, B p.1 = some p.2 ∧ p.1.1 ≠ 6 := by simpa [← ec, hf, hh] using c6
  have up : ∀ {l : L (T K)}, l ⊆ cl → ∀ c v, get l c = some v → get cl1 c = some v := fun s c v e =>
    get_ofJoint (fun p m => (c1 p m).1) (p := (c, v)) (ec ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (s (get_mem e))))
  obtain ⟨k1, k2, k3, k4⟩ := chk_ok (h := h) (f := f) (fun p m => (c1 p m).2) ln
    (fun s m => run_mono (up (hk s m).2.1) (hk s m).1.2.1) al (ha.imp_left (run_mono (up fun _ => id)))
    (by simp [← ec, LazyTwins.get]) e.symm (by simp [← ec, LazyTwins.get]) (.inr rfl) ew.symm
  have wb : w.bodd = false := by simp [← ew, cd]
  have gw : (S a : Sys (T K)).gw i (if a.cm i then .inr ⟨w, [g, default], [((0, [false]), w, [(v1, sb)])]⟩ else .inl w) = w := by
    split_ifs <;> rfl
  refine ⟨⟨by simp [h1, h3, h4, h5, h6, h7, hh], ver_nd.2 ⟨?_, v1, v4, v5, v6, ?_⟩, ?_, ⟨_, List.mem_cons_self, gw⟩, ?_⟩, ⟨rfl, rfl⟩, k4⟩
  · simp [LazyTwins.get]
  · simp +contextual [LazyTwins.get, wb]
  · refine List.forall_mem_cons.2 ⟨⟨?_, ?_, ?_⟩, fun x m => ⟨(F x m).1, (F x m).2.1, fun l n =>
      ((F x m).2.2 l n).imp fun _ => List.mem_cons_of_mem _⟩⟩ <;> simp only [gw]
    · by_cases z : a.cm i
      · rw [if_pos z]
        simp [fit, each, col, down, ask, b, S, mk, z, wb, bOf, nth, h1, h3, h4, test]
      · rw [if_neg z]
        simp [fit, ask, b, S, mk, z, h0, test]
    · exact fun q m => ⟨q.2, (c1 q (k2 ▸ m)).1, rfl⟩
    · intro l m'
      obtain ⟨s, m, rfl⟩ := List.mem_map.1 (k3 ▸ show l ∈ lks a w by
        change l ∈ (if _ then _ else _) at m'; split_ifs at m'; exacts [(nomatch m'), m'])
      obtain ⟨⟨-, -, -, ⟨y, j, -⟩, -⟩, -, rfl⟩ := hk s m
      exact ⟨y, List.mem_cons_of_mem _ j⟩
  · intro c m
    simp only [accOf, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_flatMap, List.mem_singleton] at m
    rcases m with ⟨s, m, n⟩ | rfl
    · exact (hk s m).1.2.2.2.2 c (by simpa [accOf] using n)
    · exact k1
theorem Inv.semi {s} (i : Inv a (get D) s) : (S a).Semi D (nd s.k) s.o := by
  obtain ⟨-, v1, v4, v5, v6, -, -, -, -, -, -, -, so⟩ := ver_nd.1 i.2.1
  refine ⟨run_mono (fun c v e => (i.1 _ (get_mem e)).1) i.2.1, fun c m y n => i.2.2.2.2 y ?_, fun _ y n => i.2.2.2.2 y ?_⟩
  · obtain rfl := List.mem_singleton.1 m
    obtain rfl := List.mem_singleton.1 n
    simp [accOf, so, sOf, stOf, nd]
  · simpa [accOf] using .inl n
theorem Inv.tab {s} (nb : ∀ y, a.br y → a.fd) (i : Inv a (get D) s) (f : Free (S a).EvLast D) : (S a).tab D (nd s.k) = some s.w := by
  obtain ⟨y, m, e⟩ := i.2.2.2.1
  obtain ⟨W, t, -, l⟩ := (fit_tied (sound nb) keys (freeLast f) i.semi (i.2.2.1 _ m).1).sat (sound nb) keys (freeLast f) i.semi
  exact t.trans (congrArg _ (l.trans e))
theorem hon_ok (nb : ∀ y, a.br y → a.fd) {y n s} (x : run (get D) (hon a y n) = some s) :
    Inv a (get D) s ∧ (Free (S a).EvLast D → Down a D n (nd s.k)) := by
  induction n generalizing s with
  | zero =>
    simp only [hon, run_call, Option.bind_eq_some_iff] at x
    obtain ⟨r, e, x⟩ := x
    refine ⟨(grow_ok x ?_ (by simp) (by simp) nofun (.inl ⟨rfl, rfl⟩) ?_).1, fun _ => trivial⟩ <;>
      by_cases z : a.ln <;> simp [z, e, ap, LazyTwins.get]
  | succ n ih =>
    obtain ⟨s0, x, x'⟩ := run_bind_some.1 x
    obtain ⟨i0, d⟩ := ih x
    obtain ⟨i1, z', q⟩ := grow_ok x' i0.1 (by simp) (by simp [i0]) i0.2.2.1 (.inr ⟨rfl, _, rfl⟩) (.inl rfl)
    exact ⟨i1, fun f => ⟨nd s0.k, ⟨_, i1.tab nb f, q ▸ List.mem_cons_self⟩, d f⟩⟩
theorem hon_tot (y n) : TotJoint (hon a y n : P (T K) _) (11 + 10 * n) := by
  have g : ∀ i r y ks cl X j, TotJoint (grow a sib i r y ks cl X : P (T K) _) (j + 10) := fun _ _ _ _ _ _ _ => by
    repeat (first | exact .ret | refine .call fun _ => ?_)
  induction n with
  | zero => exact .call fun _ => g _ _ _ _ _ _ 0
  | succ n ih => exact (by omega : 0 + (10 + (11 + 10 * n)) = 11 + 10 * (n + 1)) ▸ ih.bind (fun _ => g _ _ _ _ _ _) 0
/-- **All four twins, any depth**: the honest prover ends, with chance at least 1 - κ, on an event-free log where TVBoth accepts an object of depth n that unfolds. -/
theorem honest (nb : ∀ y, a.br y → a.fd) (y n) {Q : ℕ} (hQ : Q = 11 + 10 * n) :
    1 - (kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2) (1 / Fintype.card K) 1 Q + Q * (1 / Fintype.card K)) ≤
    pr (hon a y n : P (T K) _) [] fun E => Free (S a).EvLast E ∧
      ∃ u, (S a).AccBoth (b a) E u ∧ (S a).UnfLast E u ∧ Down a E n u := by
  have x : ∀ r E, Ends (hon a y n : P (T K) _) [] r E → ∃ u, (S a).AccBoth (b a) E u ∧
      (Free (S a).EvLast E → Down a E n u) := fun r E x => by
    obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.1 ((hon_tot y n).ends x).1
    obtain ⟨i, d⟩ := hon_ok nb x.ran
    obtain ⟨y, m, -⟩ := i.2.2.2.1
    exact ⟨_, accJoint_ok i.2.2.1 i.semi m, d⟩
  refine le_trans ?_ (pr_mono (E := Free (S a).EvLast) fun r E e f =>
    ⟨f, (x r E e).imp fun u y => ⟨y.1, (y.1.accG (sound nb) keys (freeLast f)).unf (sound nb).toBase keys f, y.2 f⟩⟩)
  have := eventLast_le (P := hon a y n) (D0 := []) (Q := Q) (rare (K := K) (a := a)) trivial fun r E x D s _ =>
    (List.countP_le_length.trans s.length_le).trans (by simpa [hQ] using ((hon_tot y n).ends x).2)
  rw [pr_not] at this
  linarith
/-- the end has content: light twins, an unfolded root is a value of the code F -/
theorem unf_light (h : a.ln) (nf : ¬ a.fd) {u} (x : (S a).UnfLast D u) : ∃ y, a.F y = u.root := by
  induction x with
  | @mk u W z f _ ih =>
    have x : run _ (if _ then _ else _) = _ := f.app
    rw [if_neg fun q => nf q.1] at x
    unfold ap at x
    split at x
    · rw [if_pos h] at x; exact ⟨_, Option.some.inj x⟩
    · rename_i e
      obtain ⟨c, m, rfl⟩ := List.mem_map.1 (e ▸ List.mem_cons_self)
      exact Option.some.inj x ▸ ih c m
    · cases x
/-- the trapdoor event is needed: with a word on the branch, every root is accepted, on any answers -/
theorem branch_any {sp r y s} (h : a.br y) (x : run (get D) (grow a sp 1 r y [] [] []) = some s) :
    (S a).AccBoth (b a) D (nd s.k) ∧ (nd s.k).root = r := by
  obtain ⟨i, e, -⟩ := grow_ok x nofun (by simp) nofun nofun (.inl ⟨rfl, rfl⟩) (.inr h)
  obtain ⟨y, m, -⟩ := i.2.2.2.1
  exact ⟨accJoint_ok i.2.2.1 i.semi m, e.2⟩
omit [Inhabited K] in
theorem kap_le [Nonempty K] (Q : ℕ) : kapRows (1 / Fintype.card K) (fun _ : Unit => 1 / Fintype.card K) (fun _ => 2)
    (1 / Fintype.card K) 1 Q + Q * (1 / Fintype.card K) ≤ Q * (3 * Q + 6) / Fintype.card K := by
  have p : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have : Q * (1 / (Fintype.card K : ℝ)) ^ 2 ≤ Q * (1 / Fintype.card K) := by gcongr; field_simp; exact p
  have : 0 ≤ (Q : ℝ) ^ 2 * (1 / Fintype.card K) := by positivity
  simp only [kapRows, Finset.univ_unique, Finset.sum_singleton]; push_cast
  rw [div_eq_mul_one_div (_ * _)]; linarith
theorem setUp : SetUp (.ret () : P (T K) Unit) fun _ => S a := ⟨fun _ _ x => by cases x; exact nofun, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
/-- **Closed**, all four twins, runs interleaved at will -/
theorem closed_verifier (nb : ∀ y, a.br y → a.fd) {W : WorldInterleaved (T K)} {q n : ℕ} (w : W.Bound q n) :
    pr (W.prog (S a) (b a) []) [] (fun E => ¬ (S a).AlwaysLast ((S a).AccBoth (b a)) [] E) ≤
      (q + n * 9 : ℕ) * (3 * (q + n * 9 : ℕ) + 6) / Fintype.card K := by
  have := twin_unfold_mix (k := 8) (s0 := 0) setUp (fun _ => b a) (fun _ => W) (fun _ => ⟨sound nb, rare,
    fun _ => len_verH fun _ => le_of_eq rfl, w⟩) (fun _ _ x => by cases x; rfl) rfl
  rw [pr_zero fun _ _ _ => not_not.2 keys, add_zero, zero_add] at this
  exact this.trans (kap_le _)
/-- **Closed**, all ids committed -/
theorem closed_judge (nb : ∀ y, a.br y → a.fd) (c : ∀ i, a.cm i) {W : World (T K)} {q n : ℕ} (w : W.Bound q n) :
    ex (fun r E => if (S a).Upheld [] r E then 0 else 1) (W.court (S a) ([], []) []) [] ≤
      (q + n * 9 : ℕ) * (3 * (q + n * 9 : ℕ) + 6) / Fintype.card K :=
  (judge_unfold (D0 := []) ((sound nb).soundL c) rare keys trivial adds8 w (by simp [size])).trans (kap_le _)
/-- **Light twins, closed**: τ uniform in K², the branch is G(y) = τ, either binding -/
theorem closed_light {U} (cm F) (G : K → K × K) (A : K × K → WorldMemo (T K)) {q n : ℕ} (w : ∀ τ, (A τ).Bound q n) :
    let c := fun τ => (⟨cm, True, F, (G · = τ), False⟩ : Par K)
    (avg fun τ => pr ((A τ).prog (S (c τ)) (b (c τ)) ∅) [] fun E =>
      ¬ (S (c τ)).EndL (U := U) (b (c τ)) [] (fun _ w => G (dc w : Tb K).2.1 = τ) [] E) ≤
      ((q + n * 9 : ℕ) * (3 * (q + n * 9 : ℕ) + 6) + 1) / Fintype.card K := by
  intro c
  have ch : ∀ {c} (W : WorldMemo (T K)), W.Cheap (S c) 8 := fun W => by
    induction W with
    | stop => trivial
    | call _ _ ih => exact ih
    | check _ _ _ ih => exact ⟨len_verH fun _ => le_of_eq rfl, ih⟩
  have := unfolding_light (U := U) (Hs := []) le_rfl G (fun _ => .ret ()) (fun τ _ => S (c τ)) (fun τ _ => b (c τ))
    (fun _ w => (dc w : Tb K).2.1) (fun τ _ => A τ) (fun τ _ => ⟨light trivial id, rare, ch _, w τ⟩) nofun
    fun _ _ _ x => by cases x; exact nofun
  simp only [pr_zero fun _ _ _ => not_not.2 keys, avg_const, add_zero] at this
  refine this.trans ?_
  have p : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [add_div]
  refine add_le_add (le_trans ?_ (kap_le _)) (le_of_eq (by simp))
  simp only [kapLt, kapRows, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
  generalize ((q + n * (8 + 1) : ℕ) : ℝ) = x, (Nat.cast_nonneg (q + n * (8 + 1)) : (0 : ℝ) ≤ _) = h
  have : 0 ≤ x ^ 2 / 2 * (1 / Fintype.card K) + x * (1 / Fintype.card K + (1 / Fintype.card K) ^ 2) := by positivity
  linarith
end Joint
end LazyTwins
