import Sylvanite.Spec.Tokens.Visit
import Sylvanite.Proof.Impl.Tokens.Served
import Sylvanite.Proof.Impl.Tokens.Redeem
import Sylvanite.Proof.Impl.Tokens.Machine
import Sylvanite.Proof.Impl.Tokens.Engine
import Sylvanite.Proof.Math.Tokens.Nonces
/-! Single steps of the loop of the untranslated code, read on the model of the machine. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Impl.Tok.Visit
open Final hiding Bytes
open Sylvanite.Tok Sylvanite.Tok.Engine Sylvanite.Tok.Visit Sylvanite.Tok.Client Cl Engine

section
variable {α β γ δ : Type}
theorem le_bind {p : PMF α} {k : α → PMF β} {x : ℝ≥0∞} {b} (h : ∀ a ∈ p.support, x ≤ k a b) : x ≤ p.bind k b := by
  rw [PMF.bind_apply]
  calc x = ∑' a, p a * x := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun a => by
      by_cases c : p a = 0
      · simp [c]
      · exact mul_le_mul_right (h a c) _

theorem bind_le_bind {p : PMF α} {k : α → PMF β} {k' : α → PMF γ} {b c} (h : ∀ a ∈ p.support, k a b ≤ k' a c) :
    p.bind k b ≤ p.bind k' c := by
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases e : p a = 0
  · simp [e]
  · exact mul_le_mul_right (h a e) _

theorem coupled_le {r : α → β → Prop} {p p'} (c : Coupled r p p') {k : α → PMF γ} {k' : β → PMF δ} {x y}
    (h : ∀ a b, r a b → k a x ≤ k' b y) : p.bind k x ≤ p'.bind k' y := by
  obtain ⟨j, rfl, rfl, g⟩ := c
  rw [PMF.bind_map, PMF.bind_map]
  exact bind_le_bind fun a m => h _ _ (g a m)

theorem le_bind_add {p : PMF α} {k : α → PMF β} {x e : ℝ≥0∞} {b} (h : ∀ a ∈ p.support, x ≤ k a b + e) :
    x ≤ p.bind k b + e := by
  rw [← tsub_le_iff_right]; exact le_bind fun a m => tsub_le_iff_right.2 (h a m)

theorem bind_le_add {p : PMF α} {k : α → PMF β} {k' : α → PMF γ} {b c e} (h : ∀ a ∈ p.support, k a b ≤ k' a c + e) :
    p.bind k b ≤ p.bind k' c + e := by
  rw [PMF.bind_apply, PMF.bind_apply, ← one_mul e, ← p.tsum_coe, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases q : p a = 0
  · simp [q]
  · rw [← mul_add]; exact mul_le_mul_right (h a q) _

theorem bind_le_bad {p : PMF α} {k : α → PMF β} {k' : α → PMF γ} {b c} (bad : α → Prop)
    (h : ∀ a ∈ p.support, ¬ bad a → k a b ≤ k' a c) : p.bind k b ≤ p.bind k' c + Pr p bad := by
  classical
  rw [PMF.bind_apply, PMF.bind_apply, Pr, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases q : p a = 0
  · simp [q]
  by_cases c : bad a
  · rw [Set.indicator_of_mem (by exact c)]; exact le_add_left (mul_le_of_le_one_right' (PMF.coe_le_one ..))
  · exact le_add_right (mul_le_mul_right (h a q c) _)

theorem le_false {p q : PMF Bool} (h : true ∉ q.support) : p false ≤ q false := by
  have : q false = 1 := (q.apply_eq_one_iff _).2 (Set.eq_singleton_iff_nonempty_unique_mem.2
    ⟨q.support_nonempty, fun b m => by cases b; exacts [rfl, absurd m h]⟩)
  rw [this]; exact p.coe_le_one _
end

theorem draw_len {n : Usize} {x} (h : x ∈ (draw n).support) : (vV x).length = n.val := by
  obtain ⟨f, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  rw [toVec, dif_pos (by simp; scalar_tac)]; simp [bytesV]

theorem draw_map (n : Usize) : (draw n).map vV = (PMF.uniformOfFintype (Fin n.val → Byte)).map List.ofFn := by
  rw [draw, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun f => ?_)
  simp only [Function.comp_apply]
  rw [toVec, dif_pos (by simp; scalar_tac)]; simp [bytesV, Function.comp_def]

theorem vV_inj' {a b : Cl.V} (h : vV a = vV b) : a = b :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (fun _ _ h => U8.bv_eq_imp_eq _ _ h) h)

variable {T K St Sk' E' T' K' St' Sk E : Type} {I : sylvanite_core.scheme.Scheme T K St Sk' E'}
  {J : sylvanite_core.scheme.Scheme T' K' St' Sk E} {z : Scene} {sk : Sk} {pk : Cl.V}
  {nx : Option Cl.V → Bool → (U8 → Cl.V) → PMF Bool} {lv : Bool}

/-- The object is where the model is, and unless the operation has ended its engine is `e`. -/
structure Here (z : Scene) (a : machine.Action) (c : engine.Client K St) (x : Next L Bytes Bytes Bytes)
    (e : engine.Engine K St) : Prop where
  cfg : c.config = z.cfg
  began : c.began = z.now
  sim : Sim z.cfg (c.at, a) c.memory x
  eng : x.2.2.ends = false → c.engine = e

theorem ends_eq {a : machine.Action} {x : Client.Action Bytes Bytes Bytes} (h : actionV a = x.bytes) :
    Shape.ends a = x.ends := by
  cases a <;> cases x <;> first | rfl | cases h

theorem Here.resume (hc : ConfigOk (cfgV z.cfg)) {a c x e} (h : Here (K := K) (St := St) z a c x e) (e' : engine.Engine K St) (ev) :
    ∃ a' c', engine.resume { c with engine := e' } ev z.now = .ok (a', c') ∧
      Here z a' c' (step (cfgV z.cfg) x.1 x.2.1 ((eventV ev).typed x.2.1)) e' := by
  obtain ⟨h1, h2, h3, h4, -, h5⟩ : c.config = z.cfg ∧ c.began = z.now ∧ Sim z.cfg (c.at, a) c.memory x :=
    ⟨h.cfg, h.began, h.sim⟩
  dsimp only at h4
  obtain ⟨⟨⟨pos, a'⟩, m⟩, e1, s⟩ := WP.spec_imp_exists (step_spec z.cfg hc c.memory c.at ev (h4 ▸ h5))
  rw [h3, h4] at s
  refine ⟨a', ⟨z.cfg, m, pos, c.began, if Shape.ends a' then { e' with states := .new _, next := 0#usize } else e'⟩, ?_, ?_⟩
  · rw [resume_eq, step_eq]
    simp only [h1, e1, bind_tc_ok, val_enter]
    rw [if_neg (by simp [Stale, h2])]
  · exact ⟨rfl, h2, s, fun n => by simp [ends_eq s.2.2.1, n]⟩

variable [sylvanite_core.Hasher] (hc : ConfigOk (cfgV z.cfg)) {a c x e} (h : Here (K := K) (St := St) z a c x e)
  (n : ℕ) (recs : U8 → Cl.V)
include hc h

/-- The result after the caller has answered with `ev`. -/
noncomputable abbrev After (z : Scene) (x : Next L Bytes Bytes Bytes) (ev : BEvent) := step (cfgV z.cfg) x.1 x.2.1 (ev.typed x.2.1)

theorem Here.outer (ne : x.2.2.ends = false) (ev) : ∃ a' c', engine.resume c ev z.now = .ok (a', c') ∧
    Here z a' c' (After z x (eventV ev)) e := by
  obtain rfl := h.eng ne
  exact h.resume hc _ ev

theorem Here.read (r : U8) (ha : x.2.2.bytes = .read r.val) : ∃ a' c',
    run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = run I J z sk pk nx lv n (.ok (a', c')) recs ∧
      Here z a' c' (After z x (.bytes (vV (recs r)))) e := by
  have s := h.sim.2.2.1
  obtain ⟨a', c', e1, g⟩ := h.outer hc (by revert ha; cases x.2.2 <;> simp [Client.Action.bytes, Client.Action.ends]) (.Bytes (recs r))
  rw [ha] at s
  obtain rfl : a = .Read r := by cases a <;> simp [actionV] at s; rw [UScalar.eq_of_val_eq s]
  exact ⟨a', c', by simp [run, isPost, val_ok, engine.coins, host, e1], g⟩

theorem Here.swap (r : U8) {new} (ha : x.2.2.bytes = .swap r.val (vV (recs r)) new) : ∃ a' c' v, vV v = new ∧
    run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = run I J z sk pk nx lv n (.ok (a', c')) (Function.update recs r v) ∧
      Here z a' c' (After z x (.flag true)) e := by
  have s := h.sim.2.2.1
  obtain ⟨a', c', e1, g⟩ := h.outer hc (by revert ha; cases x.2.2 <;> simp [Client.Action.bytes, Client.Action.ends]) (.Flag true)
  rw [ha] at s
  obtain ⟨v, rfl, hv⟩ : ∃ v, a = .Swap r (recs r) v ∧ vV v = new := by
    cases a <;> simp only [actionV, reduceCtorEq, BAction.swap.injEq] at s
    exact ⟨_, by rw [UScalar.eq_of_val_eq s.1, vV_inj' s.2.1], s.2.2⟩
  exact ⟨a', c', v, hv, by simp [run, isPost, val_ok, engine.coins, host, e1], g⟩

theorem Here.get {u l} (ha : x.2.2.bytes = .get u l) (hu : z.Serves u ∧ pk.length ≤ l) : ∃ a' c',
    run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = run I J z sk pk nx lv n (.ok (a', c')) recs ∧
      Here z a' c' (After z x (.bytes (vV pk))) e := by
  have s := h.sim.2.2.1
  obtain ⟨a', c', e1, g⟩ := h.outer hc (by revert ha; cases x.2.2 <;> simp [Client.Action.bytes, Client.Action.ends]) (.Bytes pk)
  rw [ha] at s
  obtain ⟨u, l, rfl, rfl, rfl⟩ : ∃ u' l', a = .Get u' l' ∧ bytesV u'.val = u ∧ l'.val = l := by
    cases a <;> simp [actionV] at s ⊢; exact s
  exact ⟨a', c', by simp [run, isPost, val_ok, engine.coins, host, if_pos hu, e1], g⟩

omit hc in
theorem Here.header {y} (ha : x.2.2.bytes = .header y) : ∃ v, vV v = y ∧
    run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = nx (some v) lv recs := by
  have s := h.sim.2.2.1
  rw [ha] at s
  obtain ⟨v, rfl, hv⟩ : ∃ v, a = .Header v ∧ vV v = y := by cases a <;> simp [actionV] at s ⊢; exact s
  exact ⟨v, hv, by simp [run, val_ok]⟩

omit hc in
theorem Here.count {y} (ha : x.2.2.bytes = .count y) : run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = nx none lv recs := by
  have s := h.sim.2.2.1
  rw [ha] at s
  obtain ⟨v, rfl⟩ : ∃ v, a = .Count v := by cases a <;> simp [actionV] at s ⊢
  simp [run, val_ok]

theorem Here.list (ha : x.2.2.bytes = .list) : ∃ a' c',
    run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = run I J z sk pk nx lv n (.ok (a', c')) recs ∧
      Here z a' c' (After z x (.bytes (vV z.list))) e := by
  have s := h.sim.2.2.1
  obtain ⟨a', c', e1, g⟩ := h.outer hc (by revert ha; cases x.2.2 <;> simp [Client.Action.bytes, Client.Action.ends]) (.Bytes z.list)
  rw [ha] at s
  obtain rfl : a = .List := by cases a <;> simp [actionV] at s ⊢
  exact ⟨a', c', by simp [run, isPost, val_ok, engine.coins, host, e1], g⟩

theorem Here.post {u f b l} (ha : x.2.2.bytes = .post u f b l) : ∃ form body lim, form.val = f ∧ vV body = b ∧ lim.val = l ∧
    ∃ g : machine.Event → machine.Action × engine.Client K St,
    run I J z sk pk nx true (n + 1) (.ok (a, c)) recs = (issue J z sk form body lim).bind (fun ev => run I J z sk pk nx false n (.ok (g ev)) recs) ∧
      ∀ ev, Here z (g ev).1 (g ev).2 (After z x (eventV ev)) e := by
  have s := h.sim.2.2.1
  choose a' c' e1 g using h.outer hc (by revert ha; cases x.2.2 <;> simp [Client.Action.bytes, Client.Action.ends])
  rw [ha] at s
  obtain ⟨_, form, body, lim, rfl, h1, h2, h3⟩ : ∃ u form body lim, a = .Post u form body lim ∧ form.val = f ∧ vV body = b ∧
      lim.val = l := by
    cases a <;> simp only [actionV, reduceCtorEq, BAction.post.injEq] at s
    exact ⟨_, _, _, _, rfl, s.2⟩
  exact ⟨form, body, lim, h1, h2, h3, fun ev => (a' ev, c' ev),
    by simp [run, isPost, val_ok, engine.coins, host, e1, PMF.bind_map, Function.comp_def], g⟩

omit hc h in
theorem inner_eq (c : engine.Client K St) (a y now) : engine.inner I c a (some y) now =
    engine.perform I (if asks (some a) then { c.engine with drawn := true } else c.engine) a y >>= fun o =>
      engine.resume { c with engine := o.2 } o.1 now := by
  cases a <;> simp [engine.inner, asks] <;> (congr 1; funext ⟨_, _⟩; exact bind_tc_ok ..)

/-- An action that engine.rs performs with `m` coins. -/
theorem Here.inner (ne : x.2.2.ends = false) {m} (hm : engine.coins I c a = .ok (some m)) :
    ∃ g : Cl.V → Result (machine.Action × engine.Client K St),
      run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = (draw m).bind (fun y => run I J z sk pk nx lv n (g y) recs) ∧
      ∀ y ev e', engine.perform I (if asks (some a) then { e with drawn := true } else e) a y = .ok (ev, e') →
        ∃ a' c', g y = .ok (a', c') ∧ Here z a' c' (After z x (eventV ev)) e' := by
  refine ⟨fun y => engine.inner I c a (some y) z.now, ?_, fun y ev e' p => ?_⟩
  · have := ends_eq h.sim.2.2.1
    rw [ne] at this
    cases a <;> first | (simp only [run, val_ok, hm]; done) | cases this
  · simp only [inner_eq, h.eng ne, p, bind_tc_ok]; exact h.resume hc e' ev

/-- The same for an action with one result. -/
theorem Here.fixed (ne : x.2.2.ends = false) (hm : engine.coins I c a = .ok (some 0#usize)) (na : asks (some a) = false)
    {ev e'} (p : ∀ y, engine.perform I e a y = .ok (ev, e')) : ∃ a' c',
      run I J z sk pk nx lv (n + 1) (.ok (a, c)) recs = run I J z sk pk nx lv n (.ok (a', c')) recs ∧
        Here z a' c' (After z x (eventV ev)) e' := by
  obtain ⟨a', c', e1, g⟩ := h.resume hc e' ev
  refine ⟨a', c', ?_, g⟩
  have := ends_eq h.sim.2.2.1
  rw [ne] at this
  have q : ∀ y, engine.inner I c a (some y) z.now = .ok (a', c') := fun y => by
    simp only [inner_eq, h.eng ne, na, Bool.false_eq_true, if_false, p, bind_tc_ok, e1]
  cases a <;> first | (simp only [run, val_ok, hm, q, PMF.bind_const]; done) | cases this

end Sylvanite.Impl.Tok.Visit
