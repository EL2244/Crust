import Sylvanite.Proof.Math.Uc.Absorb
import Sylvanite.Proof.Math.Uc.Fixed
import Sylvanite.Proof.Math.Final.ClientDev
/-! The first hybrid answers like real servers and simulated clients. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  {U : Aux P} {bytes : O → Bytes} {free : Q → Prop} {v : Bool} {lim : ℕ∞} {α β γ : Type}

set_option linter.unusedSectionVars false

namespace Fwd

/-- The world of keys under the function `H`, names ignored. -/
noncomputable def world (U : Aux P) (H : Q → A) (q : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point))
    (k : Keys P × P.L) := ((closeStep U q k).subst RQ.semA).eval H

/-- The environment's calls in the hybrid. -/
noncomputable def step (U : Aux P) (bytes : O → Bytes) (v : Bool) (lim : ℕ∞) :
    ∀ q : ((Rom Q A).E ⊕ Q) ⊕ Call free, Hyb C →
      HProg P (SumR (SumR (Rom Q A).RE fun _ => A) (Call.Ans (fun _ => A) Leak) q × Hyb C)
  | .inl (.inl e), _ => e.elim
  | .inl (.inr q), s => hybHash P q s
  | .inr q, s => hybCall U bytes v lim q s

omit [DecidableEq Q] [Fintype A] [Nonempty A] in
theorem traced_fst {N} (c : RProg Q N A α) (H : Q → A) :
    (((traced c).subst RQ.semA).eval H).map Prod.fst = (c.subst RQ.semA).eval H := by
  unfold traced
  generalize ([] : List (RQ Q N)) = u
  induction c generalizing u with
  | pure a => simp [PMF.pure_map]
  | query q k ih => cases q <;> simpa [RQ.semA, map_def] using ih _ _
  | sample p k ih => simp [PMF.map_bind, ih]

theorem closed_fst (Z : Env (Rom Q A) free Leak α) (H : Q → A) :
    (((closed U bytes v lim Z).subst RQ.semA).eval H).map Prod.fst =
      (Z.run (compose (step U bytes v lim) (world U H)) ({}, {}, [])).map
        fun o => ((o.1, o.2.1), o.2.2) := by
  rw [closed, traced_fst, subst_sim, eval_sim, ← run_sim]
  congr 1; unfold hyb; congr 1; funext q s; rcases q with (e | q) | q <;> rfl

omit [Field F] [DecidableEq F] [Fintype A] [Nonempty A] in
theorem logged_fst (c : Comp Q (fun _ => A) α) (L : P.L) (H : Q → A) :
    ((P.logged c L).eval H).map Prod.fst = c.eval H := by
  unfold Shape.logged
  induction c generalizing L with
  | pure a => simp [PMF.pure_map]
  | query q k ih => simpa [map_def] using ih _ _
  | sample p k ih => simp [PMF.map_bind, ih]

variable {H : Q → A} {k : Keys P × P.L}

theorem lift_logged {δ : Type} {c : Comp Q (fun _ => A) α} {p : PMF β} {Φ : α → β → Prop} {Ψ : γ → δ → Prop}
    (hc : Lift Φ 0 (c.eval H) p) (L : P.L) {f : α × P.L → PMF γ} {g : β → PMF δ}
    (h : ∀ a b L, Φ a b → Lift Ψ 0 (f (a, L)) (g b)) :
    Lift Ψ 0 (((P.logged c L).eval H).bind f) (p.bind g) := by
  simpa using ((Lift.of_map_eq (ε := 0) (logged_fst c L H)).trans hc).bind (δ := 0) (Ψ := Ψ)
    (k := f) (k' := g) fun a _ b _ ⟨_, e, x⟩ => h a.1 b a.2 (e ▸ x)

theorem world_inl (q) : world U H (.inl q) k = (keyStep U (.inl q) k).eval H := by
  simp only [world, closeStep, subst_subst]; exact congrArg _ (subst_ask_id _)

theorem world_kq (q) : world U H (.inr (.inl q)) k = (keyCall U q k).eval H := by
  simp only [world, closeStep, subst_subst]; exact congrArg _ (subst_ask_id _)

theorem run_kq (q) : (kq P q).run (world U H) k = (keyCall U q k).eval H :=
  (run_ask ..).trans (world_kq q)

theorem lift_kq {Ψ : β × Keys P × P.L → γ → Prop} (q) {f : q.Ans P → HProg P β} {g : PMF γ}
    (h : Lift Ψ 0 (((keyCall U q k).eval H).bind fun o => (f o.1).run (world U H) o.2) g) :
    Lift Ψ 0 ((kq P q >>= f).run (world U H) k) g := by rwa [run_bind, run_kq]

theorem run_named (q n) : (named P q n).run (world U H) k = PMF.pure (H q, k) :=
  (run_ask ..).trans (by simp [world, closeStep, RQ.semA, PMF.pure_map])

theorem run_plain (c : Comp Q (fun _ => A) α) :
    (plain P c).run (world U H) k = ((P.logged c k.2).eval H).map fun o => (o.1, k.1, o.2) := by
  obtain ⟨s, L⟩ := k
  unfold Shape.logged
  induction c generalizing L with
  | pure a => rw [sim_pure, eval_pure, PMF.pure_map]; rfl
  | query q c ih =>
    refine (congrArg (PMF.bind · _) (world_inl (.inr q))).trans ?_
    simp only [keyStep, Shape.logged, sim_ask, eval_map, eval_ask, PMF.pure_map, PMF.pure_bind,
      sim_query, eval_bind]
    exact ih _ _
  | sample p c ih =>
    simp only [sim_sample, eval_sample, PMF.map_bind]
    exact congrArg p.bind (funext fun b => ih b L)

/-- A plain program on both sides. -/
theorem lift_plain {Ψ : β × Keys P × P.L → γ → Prop} (c : Comp Q (fun _ => A) α)
    {f : α → HProg P β} {g : α → PMF γ}
    (h : ∀ a, May H c a → ∀ L, Lift Ψ 0 ((f a).run (world U H) (k.1, L)) (g a)) :
    Lift Ψ 0 ((plain P c >>= f).run (world U H) k) ((c.eval H).bind g) := by
  rw [run_bind, run_plain, ← logged_fst (P := P) c k.2, PMF.bind_map, PMF.bind_map]
  refine Lift.bind_same _ fun o ho => h _ ?_ _
  rw [May, ← logged_fst (P := P) c k.2]
  exact (PMF.mem_support_map_iff ..).2 ⟨o, ho, rfl⟩

/-- A plain program with one result, on the left only. -/
theorem lift_gives {Ψ : β × Keys P × P.L → γ → Prop} {c : Comp Q (fun _ => A) α} {a}
    (hc : Gives H c a) {f : α → HProg P β} {g : PMF γ}
    (h : ∀ L, Lift Ψ 0 ((f a).run (world U H) (k.1, L)) g) :
    Lift Ψ 0 ((plain P c >>= f).run (world U H) k) g := by
  have := lift_plain (k := k) (Ψ := Ψ) c (f := f) (g := fun _ => g) fun b hb L => by
    rw [May, hc, PMF.mem_support_pure_iff] at hb; exact hb ▸ h L
  rwa [PMF.bind_const] at this

/-- The value that `output` returns. -/
def outOf (P : Shape S C O F) (bytes : O → Bytes) (H : Q → A) (r t x : Bytes) (δ : F) (o : Option F) :
    Option Bytes := o.map fun c => bytes (P.split (H (P.last (r, t, x, δ * c)))).1

theorem lift_output {Ψ : β × Keys P × P.L → γ → Prop} {κ r t x δ n o}
    (hc : Gives H (P.symbol κ r t x) o) {f : Option Bytes → HProg P β} {g : PMF γ}
    (h : ∀ L, Lift Ψ 0 ((f (outOf P bytes H r t x δ o)).run (world U H) (k.1, L)) g) :
    Lift Ψ 0 ((output bytes κ r t x δ n >>= f).run (world U H) k) g := by
  rw [output, bind_assoc']
  refine lift_gives hc fun L => ?_
  cases o with
  | none => exact h L
  | some c => simpa [run_named, PMF.pure_map, outOf] using h L

theorem lift_outputs (hl : Laws U bytes H) {Ψ : β × Keys P × P.L → γ → Prop} (ck : S.CK) (t : Bytes)
    (n : Bytes × C.Dev → Index) (l : List (Bytes × C.Dev)) {f : List (Option Bytes) → HProg P β}
    {g : List Bytes → PMF γ}
    (h : ∀ ys L, Lift Ψ 0 ((f ys).run (world U H) (k.1, L)) (g (ys.map (·.getD [])))) :
    Lift Ψ 0 ((l.mapM (fun xd => output bytes (U.keyOf ck) (S.cref ck) t xd.1 (P.dev xd.2) (n xd))
      >>= f).run (world U H) k)
      (((l.mapM fun xd => (·.getD []) <$> C.fn ck xd.2 t xd.1).eval H).bind g) := by
  induction l generalizing f g k with
  | nil => simpa using h [] k.2
  | cons a l ih =>
    obtain ⟨o, ho, -⟩ := hl.symbol (U.keyOf ck) (S.cref ck) t a.1
    have e : (C.fn ck a.2 t a.1).eval H = _ := hl.fn ck a.2 t a.1 o ho
    simp only [List.mapM_cons, bind_assoc, eval_bind, eval_map, e, PMF.pure_map, PMF.pure_bind,
      PMF.bind_bind, pure_def, pure_bind', eval_pure]
    exact lift_output ho fun L => ih (k := (k.1, L)) fun ys L => h (_ :: ys) L

/-! ### The relation -/

/-- The sessions of simulated clients that remember accepted deviations. -/
abbrev MSt (C : S.ClientSim) := (S.CK × Bytes × List Bytes) × C.St × Bool
abbrev MCl (C : S.ClientSim) := Final.Clients S.CK (MSt C)

structure Rel (v : Bool) (s : Hyb C × Keys P × P.L) (r : S.Servers × MCl C) : Prop where
  servers : s.2.1.servers = r.1
  keys : s.2.1.clients.keys = r.2.keys
  valid : s.2.1.clients.valid = r.2.valid
  cks : s.1.cks = r.2.keys
  len : s.1.f.sessions.length = r.2.sessions.length
  sess : ∀ j, (r.2.sessions[j]?.join.map fun x => (x.1, x.2.1, x.2.2.1)) =
    s.1.f.sessions[j]?.join.bind fun e => (s.1.sessions j).map fun p =>
      ((e.ref, e.tag, e.inputs), (p.1, e.tag, e.inputs), p.2)
  ref : ∀ x, some x ∈ r.2.sessions → x.1.1 = S.cref x.2.1.1
  rej : s.1.f.rejected = r.2.rejected
  dev : s.1.flags.dev → v ∧ ∃ (j : ℕ) (x : _ × MSt C), r.2.sessions[j]? = some (some x) ∧ x.2.2.2 = true

noncomputable abbrev marked (S : Scheme Q (fun _ => A) Leak) (C : S.ClientSim) (lim : ℕ∞) :=
  mixed S (free := free) (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize) lim

theorem spend_same {f g : Fn} {i t n} (h : f.spend i t n = some g) :
    g.sessions = f.sessions ∧ g.rejected = f.rejected := by
  unfold Fn.spend at h; split_ifs at h <;> cases h <;> exact ⟨rfl, rfl⟩

theorem grant_same (f : Fn) (pre n i t r) : (f.grant pre n i t r).sessions = f.sessions ∧
    (f.grant pre n i t r).rejected = f.rejected := by
  unfold Fn.grant; split_ifs <;> exact ⟨rfl, rfl⟩

theorem settle_same (f : Fn) (pre v e r ls) :
    ((f.settle pre v e r ls).elim f Prod.snd).sessions = f.sessions ∧
    ((f.settle pre v e r ls).elim f Prod.snd).rejected = f.rejected := by
  cases h : f.settle pre v e r ls with
  | none => exact ⟨rfl, rfl⟩
  | some g =>
    simp only [Fn.settle, Option.bind_eq_bind, Option.pure_def] at h
    split_ifs at h <;> simp only [Option.bind_eq_some_iff] at h <;> obtain ⟨ls, -, -, -, hg⟩ := h <;>
      split at hg <;> (try split_ifs at hg) <;> simp only [Option.bind_eq_some_iff] at hg <;>
      obtain ⟨g', hg, e⟩ := hg <;> cases e <;>
      first | exact spend_same hg | (cases hg; exact ⟨rfl, rfl⟩)

theorem Rel.of {s s' : Hyb C × Keys P × P.L} {r r'} (h : Rel v s r) (e1 : s'.2.1.servers = r'.1)
    (e0 : r'.2 = r.2) (e2 : s'.2.1.clients = s.2.1.clients) (e3 : s'.1.cks = s.1.cks)
    (e4 : s'.1.f.sessions = s.1.f.sessions) (e5 : s'.1.sessions = s.1.sessions)
    (e6 : s'.1.f.rejected = s.1.f.rejected) (e7 : s'.1.flags.dev = s.1.flags.dev) : Rel v s' r' := by
  refine ⟨e1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [e0, e2, e3, e4, e5, e6, e7]
  exacts [h.keys, h.valid, h.cks, h.len, h.sess, h.ref, h.rej, h.dev]

abbrev Good (v : Bool) {β} (o : (β × Hyb C) × Keys P × P.L) (o' : β × S.Servers × MCl C) : Prop :=
  o.1.2.flags.zero ∨ (o.1.1 = o'.1 ∧ Rel v (o.1.2, o.2) o'.2)

theorem hash_step (hl : Laws U bytes H) (q : Q) {s : Hyb C} {r} (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybHash P q s).run (world U H) k) (PMF.pure (H q, r)) := by
  have pl : ∀ k' : Keys P × P.L, k'.1.servers = k.1.servers → k'.1.clients = k.1.clients →
      Lift (Good v) 0 (((·, s) <$> plain P (ask q)).run (world U H) k') (PMF.pure (H q, r)) :=
    fun k' e e' => lift_gives (a := H q) rfl fun L => Lift.pure
      (.inr ⟨rfl, h.of (e.trans h.servers) rfl e' rfl rfl rfl rfl rfl⟩)
  unfold hybHash
  rcases P.read q with _ | ⟨ref, t, x, w⟩
  · exact pl k rfl rfl
  refine lift_kq (.probe ref) ?_
  simp only [keyCall, eval_map, PMF.bind_map]
  refine Lift.bind_left ?_
  rintro ⟨⟨i, _ | κ⟩, L⟩ - <;> dsimp only [Function.comp]
  · exact pl _ rfl rfl
  obtain ⟨o, ho, -⟩ := hl.symbol κ ref t x
  refine lift_gives ho fun L => ?_
  cases o with
  | none => exact pl _ rfl rfl
  | some c =>
    dsimp only
    split <;> simp only [run_map, run_named, PMF.pure_map] <;> refine Lift.pure (.inr ⟨rfl, ?_⟩)
    · split_ifs
      · exact h.of h.servers rfl rfl rfl rfl rfl rfl rfl
      split
      · next e => exact h.of h.servers rfl rfl rfl (spend_same e).1 rfl (spend_same e).2 rfl
      · exact h.of h.servers rfl rfl rfl rfl rfl rfl rfl
    · exact h.of h.servers rfl rfl rfl rfl rfl rfl rfl

theorem srv_step (q : Srv) (hq : ∀ src, q ≠ .key src) (f : q.Ans Leak → β × Hyb C) {r}
    {g : q.Ans Leak → β} {s : Hyb C} (h : Rel v (s, k) r) (hf : ∀ a, (f a).1 = g a ∧ (f a).2.cks = s.cks ∧
      (f a).2.f.sessions = s.f.sessions ∧ (f a).2.sessions = s.sessions ∧
      (f a).2.f.rejected = s.f.rejected ∧ (f a).2.flags.dev = s.flags.dev) :
    Lift (Good v) 0 ((f <$> kq P (.srv q)).run (world U H) k)
      (((fun o => (g o.1, o.2, r.2)) <$> S.servers q r.1).eval H) := by
  have : keyCall U (.srv q) k = (fun o => (o.1.1, { k.1 with servers := o.1.2 }, o.2)) <$>
      P.logged (S.servers q k.1.servers) k.2 := by
    cases q <;> first | rfl | exact absurd rfl (hq _)
  rw [run_map, run_kq, this, eval_map, eval_map, ← h.servers, PMF.map_comp]
  refine lift_logged (Lift.of_eq rfl) _ ?_
  rintro o _ L rfl
  refine Lift.pure (.inr ?_)
  obtain ⟨a, b, c, d, e, g⟩ := hf o.1
  exact ⟨a, h.of rfl rfl rfl b c d e g⟩

theorem value_step (hl : Laws U bytes H) (sk i t x) {s : Hyb C} {Ψ : β × Keys P × P.L → γ → Prop}
    {f : (Leak × Option Bytes) × Hyb C → HProg P β} {g : PMF γ}
    (h : ∀ l ok o L, Gives H (P.permit (S.ref sk) t x.length) (l, ok) →
      Gives H (P.point sk t x) o → Lift Ψ 0 ((f ((l, o.map fun q => P.out q (H q)),
        { s with flags.zero := s.flags.zero ∨ ok ≠ o.isSome })).run (world U H) (k.1, L)) g)
    (hs : Static U bytes free) :
    Lift Ψ 0 ((hybValue bytes sk i t x s >>= f).run (world U H) k) g := by
  obtain ⟨o, ho, -⟩ := hl.symbol (P.key sk) (S.ref sk) t x
  obtain ⟨_, -, -, _, l, ok, -, hp, -⟩ := hl.last.point sk t x
  simp only [hybValue, bind_assoc, pure_def, pure_bind']
  refine lift_gives hp fun L => lift_output (k := (k.1, L)) ho fun L => ?_
  have := h l ok _ L hp (hl.point sk t x o ho)
  cases o <;> simpa [outOf, hs.out] using this

theorem gives_eq {c : Comp Q (fun _ => A) α} {a b} (h : Gives H c a) (h' : Gives H c b) : a = b := by
  have := h.symm.trans h'
  simpa using (PMF.mem_support_pure_iff a b).1 (this ▸ by simp) |>.symm

theorem load_congr (ld : Load) (c : S.Clients) (c' : MCl C) (e : c.keys = c'.keys)
    (e' : c.valid = c'.valid) :
    Lift (fun o o' => o.1 = o'.1 ∧ o.2.keys = o'.2.keys ∧ o.2.valid = o'.2.valid ∧
      o'.2.keys = c'.keys ++ [o.2.keys.getLast?.join] ∧ o'.2.sessions = c'.sessions ∧
      o'.2.rejected = c'.rejected) 0 ((S.clients ⊤ (.load ld) c).eval H)
      (((S.simulated C.marked false).clients lim (.load ld) c').eval H) := by
  rcases ld with ⟨pk, r⟩ | ⟨sh, r⟩ <;> simp only [clients, e, e']
  · simp only [eval_bind, pure_def, eval_pure]
    exact Lift.bind_same _ fun o _ => Lift.pure ⟨rfl, rfl, rfl, by simp; rfl, rfl, rfl⟩
  · split_ifs
    · simp only [eval_bind, pure_def, eval_pure]
      exact Lift.bind_same _ fun o _ => Lift.pure ⟨rfl, rfl, rfl, by simp; rfl, rfl, rfl⟩
    · exact Lift.pure ⟨rfl, rfl, rfl, by simp; rfl, rfl, rfl⟩

theorem key_step (src) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim (.key src) s).run (world U H) k)
      ((marked (free := free) S C lim (.key src) r).eval H) := by
  refine lift_kq (.srv (.key src)) ?_
  simp only [marked, mixed, keyCall, eval_bind, ← h.servers, PMF.bind_bind]
  erw [eval_map]
  refine lift_logged (Lift.of_eq rfl) _ ?_
  rintro o _ L rfl
  refine Lift.bind_left fun ck _ => ?_
  simp only [pure_def, eval_pure, PMF.pure_bind]
  exact Lift.pure (.inr ⟨rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩)

theorem value_call (hl : Laws U bytes H) (hs : Static U bytes free) (i t x) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim (.value i t x) s).run (world U H) k)
      ((marked (free := free) S C lim (.value i t x) r).eval H) := by
  refine lift_kq .keys ?_
  simp only [marked, mixed, servers, onKey, keyCall, pure_def, eval_pure, PMF.pure_bind,
    ← h.servers]
  rcases k.1.servers.keys[i]? with _ | _ | ⟨sk, pk⟩
  · exact Lift.pure (.inr ⟨rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  · exact Lift.pure (.inr ⟨rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  refine value_step hl sk i t x (fun l ok o L hp ho => ?_) hs
  obtain ⟨o', ho', -, l₁, l₂, ok', he, hp', -, hz, -⟩ := hl.last.point sk t x
  obtain rfl := gives_eq ho ho'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (gives_eq hp hp')
  erw [eval_map, eval_map, eval_map, he, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine Lift.pure ?_
  by_cases e : ok = o.isSome
  · exact .inr ⟨by rw [← hz e]; rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩
  · exact .inl (.inr e)

theorem check_call (hl : Laws U bytes H) (hs : Static U bytes free) (i t x y) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim (.check i t x y) s).run (world U H) k)
      ((marked (free := free) S C lim (.check i t x y) r).eval H) := by
  refine lift_kq .keys ?_
  simp only [marked, mixed, servers, onKey, keyCall, pure_def, eval_pure, PMF.pure_bind,
    ← h.servers]
  rcases k.1.servers.keys[i]? with _ | _ | ⟨sk, pk⟩
  · exact Lift.pure (.inr ⟨rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  · exact Lift.pure (.inr ⟨rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  refine value_step hl sk i t x (fun l ok o L hp ho => ?_) hs
  obtain ⟨o', ho', -, l₁, l₂, ok', -, hp', -, -, hv⟩ := hl.last.point sk t x
  obtain rfl := gives_eq ho ho'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (gives_eq hp hp')
  obtain ⟨l₃, hv, hw⟩ := hv y
  erw [eval_map, eval_map, eval_map, hv, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  by_cases e : ok = o.isSome
  · exact lift_gives (hw e) fun L => Lift.pure (.inr ⟨rfl, h.of rfl rfl rfl rfl rfl rfl rfl rfl⟩)
  · exact Lift.of_forall fun a ha b _ => .inl
      ((Leaves.map (p := fun o : _ × Hyb C => o.2.flags.zero) _ fun _ => by exact Or.inr e).run _ _ a ha)

theorem load_step (ld) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim (.cli (.load ld)) s).run (world U H) k)
      ((marked (free := free) S C lim (.cli (.load ld)) r).eval H) := by
  refine lift_kq (.load ld) ?_
  simp only [marked, mixed, keyCall, eval_bind, pure_def, eval_pure, PMF.bind_bind,
    PMF.pure_bind]
  erw [eval_map]
  refine lift_logged (load_congr ld k.1.clients r.2 h.keys h.valid) _ ?_
  rintro o o' L ⟨e1, e2, e3, e4, e5, e6⟩
  refine Lift.pure (.inr ⟨e1, h.servers, e2, e3, ?_, ?_, ?_, ?_, ?_, ?_⟩) <;>
    simp only [e4, e5, e6]
  exacts [congrArg (· ++ _) h.cks, h.len, h.sess, h.ref, h.rej, h.dev]

theorem start_step (j t xs) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim (.cli (.start j t xs)) s).run (world U H) k)
      ((marked (free := free) S C lim (.cli (.start j t xs)) r).eval H) := by
  have app : ∀ (e : Option Session) (y : Option (_ × MSt C)) ss,
      (∀ i, i ≠ s.f.sessions.length → ss i = s.sessions i) →
      y.map (fun x => (x.1, x.2.1, x.2.2.1)) = (e.bind fun e =>
        (ss s.f.sessions.length).map fun p : S.CK × C.St =>
        ((e.ref, e.tag, e.inputs), (p.1, e.tag, e.inputs), p.2)) →
      (∀ x, y = some x → x.1.1 = S.cref x.2.1.1) → ∀ (s' : Hyb C) k' (r' : _ × MCl C),
      s'.f.sessions = s.f.sessions ++ [e] → s'.sessions = ss →
      r'.2.sessions = r.2.sessions ++ [y] → k'.1 = k.1 → r'.1 = r.1 → r'.2.keys = r.2.keys →
      r'.2.valid = r.2.valid → s'.cks = s.cks → s'.f.rejected = s.f.rejected →
      r'.2.rejected = r.2.rejected → s'.flags.dev = s.flags.dev → Rel v (s', k') r' := by
    intro e y ss h1 h2 h3 s' k' r' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    have len : s.f.sessions.length = r.2.sessions.length := h.len
    refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_, fun x hx => ?_, ?_, fun d => ?_⟩ <;>
      simp only [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11] at *
    iterate 4 first | exact h.servers | exact h.keys | exact h.valid | exact h.cks
    · simp [len]
    rotate_left 2
    · exact h.rej
    rotate_right 2
    rotate_left 1
    rotate_right 1
    · rcases lt_trichotomy i s.f.sessions.length with c | c | c
      · rw [List.getElem?_append_left c, List.getElem?_append_left (len ▸ c), h1 i c.ne]
        exact h.sess i
      · subst c; simpa [len] using h2
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]; rfl
    · rcases List.mem_append.1 hx with c | c
      exacts [h.ref x c, h3 x (by simpa [eq_comm] using c)]
    · obtain ⟨a, i, x, b, c⟩ := h.dev d
      exact ⟨a, i, x, by rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1], c⟩
  have ck : s.cks = r.2.keys := h.cks
  simp only [hybCall, marked, mixed, clients, ck]
  rcases r.2.keys[j]? with _ | _ | ck
  · exact Lift.pure (.inr ⟨rfl, app none none _ (fun _ _ => rfl) rfl (by simp) _ _ _
      rfl rfl rfl rfl rfl rfl rfl ck.symm rfl rfl rfl⟩)
  · exact Lift.pure (.inr ⟨rfl, app none none _ (fun _ _ => rfl) rfl (by simp) _ _ _
      rfl rfl rfl rfl rfl rfl rfl ck.symm rfl rfl rfl⟩)
  simp only [simulated, ClientSim.marked, map_bind, bind_map_left, eval_bind, Option.join_some]
  refine lift_plain _ fun o _ L => Lift.pure (.inr ?_)
  refine ⟨by rcases o with ⟨l, _ | o⟩ <;> rfl, app _ _ _
    (fun _ c => Function.update_of_ne c ..) ?_ ?_ _ _ _ rfl rfl rfl rfl rfl rfl rfl (by
      exact h.cks.symm) rfl rfl rfl⟩ <;> rcases o with ⟨l, _ | o⟩ <;> simp

theorem finish_step (hl : Laws U bytes H) (j resp) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim (.cli (.finish j resp)) s).run (world U H) k)
      ((marked (free := free) S C lim (.cli (.finish j resp)) r).eval H) := by
  have hj := h.sess j
  simp only [hybCall, marked, mixed, clients]
  rcases e : r.2.sessions[j]? with _ | _ | ⟨a, b, st, m⟩ <;> erw [e] <;> dsimp only
  rotate_left 2
  · simp only [e, Option.join_some, Option.map_some] at hj
    obtain ⟨x, hx, hj⟩ := Option.bind_eq_some_iff.1 hj.symm
    obtain ⟨⟨ck, st'⟩, hp, hj⟩ := Option.map_eq_some_iff.1 hj
    cases hj
    have hr : x.ref = S.cref ck := h.ref _ (List.mem_of_getElem? e)
    have rj : s.f.rejected = r.2.rejected := h.rej
    have lt := (List.getElem?_eq_some_iff.1 e).1
    have upd : ∀ st₁ m₁ (s' : Hyb C) k' (r' : _ × MCl C),
        s'.f.sessions = s.f.sessions.set j (some { x with isOpen := false }) →
        s'.sessions = Function.update s.sessions j (some (ck, st₁)) →
        r'.2.sessions = r.2.sessions.set j
          (some ((x.ref, x.tag, x.inputs), (ck, x.tag, x.inputs), st₁, m₁)) →
        k'.1 = k.1 → r'.1 = r.1 → r'.2.keys = r.2.keys →
        r'.2.valid = r.2.valid → s'.cks = s.cks → s'.f.rejected = r'.2.rejected →
        (m = true → m₁ = true) → (s'.flags.dev → s.flags.dev ∨ (v ∧ m₁ = true)) →
        Rel v (s', k') r' := by
      intro st₁ m₁ s' k' r' a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      have len : s.f.sessions.length = r.2.sessions.length := h.len
      refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ?_, fun y hy => ?_, a9, fun d => ?_⟩ <;>
        simp only [a1, a2, a3, a4, a5, a6, a7, a8] at *
      iterate 4 first | exact h.servers | exact h.keys | exact h.valid | exact h.cks
      · simp [len]
      · by_cases c : j = i
        · subst c; simp [lt, len]
        · rw [List.getElem?_set_ne c, List.getElem?_set_ne c, Function.update_of_ne (Ne.symm c)]
          exact h.sess i
      · rcases List.mem_or_eq_of_mem_set hy with c | c
        exacts [h.ref y c, by cases c; exact hr]
      · rcases a11 d with d | d
        · obtain ⟨a, i, y, b, c⟩ := h.dev d
          by_cases c' : j = i
          · subst c'; cases e.symm.trans b
            exact ⟨a, j, _, List.getElem?_set_self lt, a10 c⟩
          · exact ⟨a, i, y, by rwa [List.getElem?_set_ne c'], c⟩
        · exact ⟨d.1, j, _, List.getElem?_set_self lt, d.2⟩
    simp only [hx, hp, rj]
    split_ifs
    · exact Lift.pure (.inr ⟨rfl, h⟩)
    simp only [simulated, ClientSim.marked, map_bind, bind_map_left, bind_assoc]
    erw [eval_bind]
    refine lift_plain _ ?_
    rintro ⟨⟨l, _ | d⟩, st₁⟩ - L
    · exact Lift.pure (.inr ⟨rfl, upd _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun c => by simp [c]) .inl⟩)
    simp only [hr, bind_assoc, pure_def, pure_bind', Bool.false_eq_true, if_false]
    erw [eval_bind]
    refine lift_outputs (k := (k.1, L)) hl ck x.tag _ _ fun ys L => Lift.pure (.inr ⟨rfl, ?_⟩)
    rw [← hr]
    refine upd _ _ _ _ _ (settle_same ..).1 rfl rfl rfl rfl rfl rfl rfl (settle_same ..).2
      (fun c => by simp [c]) (Or.imp_right fun c => ⟨c.1, by simpa using Or.inr c.2⟩)
  all_goals
    simp only [e, Option.join_none, Option.join_some, Option.map_none] at hj
    split
    · next e1 e2 => simp [e1, e2] at hj
    · exact Lift.pure (.inr ⟨rfl, h⟩)

theorem call_step (hl : Laws U bytes H) (hs : Static U bytes free) (q : Call free) {s : Hyb C} {r}
    (h : Rel v (s, k) r) :
    Lift (Good v) 0 ((hybCall (free := free) U bytes v lim q s).run (world U H) k)
      ((marked (free := free) S C lim q r).eval H) := by
  cases q with
  | hash q _ =>
    simp only [hybCall, marked, mixed]
    erw [eval_map, eval_ask, PMF.pure_map]
    exact lift_gives (a := H q) rfl fun L => Lift.pure
      (.inr ⟨rfl, h.of h.servers rfl rfl rfl rfl rfl rfl rfl⟩)
  | key src => exact key_step src h
  | corrupt i =>
    exact srv_step (.corrupt i) (by simp) _ (g := id) h fun a => by
      dsimp only; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | upkeep i => exact srv_step (.upkeep i) (by simp) _ (g := id) h fun a => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | eval i t req =>
    exact srv_step (.eval i t req) (by simp) _ (g := id) h fun ⟨l, a⟩ => by
      cases a
      exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, (grant_same ..).1, rfl, (grant_same ..).2, rfl⟩]
  | value i t x => exact value_call hl hs i t x h
  | check i t x y => exact check_call hl hs i t x y h
  | cli q =>
    cases q
    exacts [load_step _ h, start_step _ _ _ h, finish_step hl _ _ h]

theorem zero_stays (q : ((Rom Q A).E ⊕ Q) ⊕ Call free) {s : Hyb C} (z : s.flags.zero) :
    (step U bytes v lim q s).Leaves fun o => o.2.flags.zero := by
  have hv : ∀ {β} sk i t x (f : _ → HProg P (β × Hyb C)),
      (∀ a (s' : Hyb C), s'.flags.zero → (f (a, s')).Leaves fun o => o.2.flags.zero) →
      (hybValue bytes sk i t x s >>= f).Leaves fun o => o.2.flags.zero := fun sk i t x f hf => by
    simp only [hybValue, bind_assoc, pure_def, pure_bind']
    exact .bind _ fun _ => .bind _ fun _ => hf _ _ (.inl z)
  rcases q with (e | q) | q
  · exact e.elim
  · simp only [step, hybHash]
    split
    swap
    · exact .map _ fun _ => z
    refine .bind _ ?_
    rintro ⟨i, _ | κ⟩
    · exact .map _ fun _ => z
    refine .bind _ ?_
    rintro (_ | c)
    · exact .map _ fun _ => z
    dsimp only
    split
    · refine .map _ fun _ => ?_
      dsimp only
      split_ifs
      · exact z
      · split <;> exact z
    · exact .map _ fun _ => z
  rcases q with _ | _ | _ | _ | _ | ⟨i, t, x⟩ | ⟨i, t, x, y⟩ | (_ | ⟨j, t, xs⟩ | ⟨j, r⟩)
  · exact .map _ fun _ => z
  · exact .map _ fun _ => z
  · exact .map _ fun _ => by dsimp only; split_ifs <;> exact z
  · exact .map _ fun _ => z
  · exact .map _ fun ⟨_, a⟩ => by cases a <;> exact z
  · refine .bind _ fun ks => ?_
    split
    · exact hv _ _ _ _ _ fun _ _ z => .pure z
    · exact .pure z
  · refine .bind _ fun ks => ?_
    split
    · exact hv _ _ _ _ _ fun _ _ z => .map _ fun _ => z
    · exact .pure z
  · exact .map _ fun _ => z
  · simp only [step, hybCall]
    split
    · exact .pure z
    · exact .map _ fun _ => z
  · simp only [step, hybCall]
    split
    · split_ifs
      · exact .pure z
      refine .bind _ ?_
      rintro ⟨⟨l, _ | d⟩, st⟩
      · exact .pure z
      · exact .bind _ fun _ => .pure (.inl z)
    · exact .pure z

/-- The hybrid against real servers and marked clients. -/
theorem hybA_marked (hl : ∀ H, Laws U bytes H) (hs : Static U bytes free)
    (Z : Env (Rom Q A) free Leak α) :
    Lift (fun x y => Good v x.1 y) 0 (hybA U bytes v lim Z)
      ((Rom Q A).run (serve (marked S C lim) Z ({}, {}))) := by
  refine rom_lift fun H => ?_
  rw [plain_hon]
  have e : (Model.plain (serve (marked (free := free) S C lim) Z ({}, {}))).eval H =
      Z.run (fun q s => (Model.plain (driveH (M := Rom Q A)
        (fun q s => hon (marked S C lim q s)) q s)).eval H) ({}, {}) := by
    rw [serve_eq_drive, drive]
    exact (congrArg _ (subst_sim ..)).trans (eval_sim ..)
  have := run_until_bad (h := compose (step U bytes v lim) (world U H))
    (h' := fun q s => (Model.plain (driveH (M := Rom Q A)
        (fun q s => hon (marked (free := free) S C lim q s)) q s)).eval H)
    (Rel v) (fun s => s.1.flags.zero) (fun _ => False) ?_ (by simp) ?_ Z (s := ({}, {}, []))
    (t := ({}, {})) ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ x => (List.not_mem_nil x).elim, rfl,
      fun x => x.elim⟩
  · have l := Lift.of_map_eq (ε := 0) (closed_fst (U := U) (bytes := bytes) (v := v) (lim := lim) Z H)
    erw [e]
    refine (l.trans (Lift.map_left (Φ := Good v) (this.mono ?_ le_rfl))).mono ?_ (by simp)
    · rintro a b (x | x | x)
      exacts [.inl x, x.elim, .inr x]
    · rintro a b ⟨_, rfl, x⟩; exact x
  · intro q s z o ho
    obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact (zero_stays q z).run _ _ o ho'
  · rintro ((e | q) | q) ⟨s, k⟩ r h - -
    · exact e.elim
    · exact Lift.map_left ((hash_step (hl H) q h).mono (fun _ _ x => x.imp_right .inr) le_rfl)
    · refine Lift.map_left ((call_step (lim := lim) (hl H) hs q h).trans (Lift.of_eq (ε := 0) ?_)
        |>.mono ?_ (by simp))
      · exact congrArg _ (plain_hon _).symm
      · rintro a b ⟨_, x, rfl⟩; exact x.imp_right .inr

theorem marked_eq (S : Scheme Q (fun _ => A) Leak) (C : S.ClientSim) (Z : Scheme.Env (Rom Q A) Leak α) :
    (S.simulated C.marked false).withClients lim Z = (S.simulated C false).withClients lim Z := by
  refine Cl.map_eq Pointwise.rom (fun _ s s' => s' = S.unmark C s) (fun H _ q s _ e => e ▸ ?_) Z
    (fun _ _ => rfl) fun _ _ _ _ _ _ => rfl
  refine (S.client_step (S.simulated C.marked false).blind (S.simulated C.marked false).finalize
    (S.simulated C false).blind (S.simulated C false).finalize (fun o => (o.1, o.2.1))
    (fun _ => False) H lim ?_ ?_ q s).mono (fun _ _ x => x.resolve_left (by simp)) le_rfl
  · intro k t x
    simp only [simulated, ClientSim.marked, Functor.map_map]
    congr 1; funext o; rcases o with ⟨l, _ | o⟩ <;> rfl
  · rintro ⟨b, st, fl⟩ r
    simp only [simulated, ClientSim.marked, bind_map_left, eval_bind]
    refine Lift.bind_same _ ?_
    rintro ⟨⟨l, _ | d⟩, st'⟩ -
    · exact Lift.pure (.inr ⟨rfl, rfl⟩)
    · simp only [eval_bind]
      exact Lift.bind_same _ fun _ _ => Lift.pure (.inr ⟨rfl, rfl⟩)

end Fwd
open Fwd
variable {cKey cLoad cBlind cEval cFin cVal cExt : ℕ}
  (h : Setting U bytes free cKey cLoad cBlind cEval cFin cVal cExt)
  {Z : Env (Rom Q A) free Leak α} {qH u qU qE qV qL qS qF : ℕ}
include h

theorem real_close {ε} (hs : SimFull S C ε) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Close (ε (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF) (real S lim Z)
      (real (S.simulated C false) lim Z) :=
  real_close_of (fun A => hs A lim) h.costs hZ

theorem hybA_real (Z : Env (Rom Q A) free Leak α) :
    Lift (fun x y => x.1.1.2.flags.zero ∨ x.1.1.1 = y) 0 (hybA U bytes v lim Z)
      (real (S.simulated C false) lim Z) ∧
    Lift (fun y x => x.1.1.2.flags.zero ∨ x.1.1.1 = y) 0 (real (S.simulated C false) lim Z)
      (hybA U bytes v lim Z) := by
  refine (fun l => ⟨l, l.symm⟩) ?_
  rw [simulated_asClientEnv, ← Fwd.marked_eq, ← simulated_asClientEnv]
  refine (real_mixed S (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize) lim Z).symm ▸ ?_
  rw [run_map']
  exact Lift.map_right ((hybA_marked h.laws h.static Z).mono (fun _ _ x => x.imp_right And.left) le_rfl)

theorem dev_le {ε} (hd : v = true → DevFull S C lim ε) (hZ : Bound Z qH u qU qE qV qL qS qF) :
    Pr (hybA U bytes v lim Z) (fun x => x.1.1.2.flags.dev ∧ ¬ x.1.1.2.flags.zero) ≤
      if v then ε (tSrv cKey cEval cVal qH u qU qE qV) qL qS qF else 0 := by
  have := (hybA_marked (v := v) (lim := lim) h.laws h.static Z).pr_le
    (E := fun x => x.1.1.2.flags.dev ∧ ¬ x.1.1.2.flags.zero)
    (E' := fun y => v = true ∧ S.Deviated C y.2.2) fun a b x y => by
      obtain ⟨c, j, w, d, e⟩ := (x.resolve_left y.2).2.dev y.1
      exact ⟨c, w, List.mem_of_getElem? d, e⟩
  rw [add_zero] at this
  refine this.trans ?_
  cases v
  · simp [pr_eq_zero]
  refine le_trans (le_of_eq ?_) (hd rfl _ _ _ _ _ (asClientEnv_bound h.costs hZ))
  unfold devAdv
  erw [serve_asClientEnv S (b := (S.simulated C.marked false).blind)
    (f := (S.simulated C.marked false).finalize), run_map', Privacy.Pr_map]
  simp only [true_and]; rfl

end Sylvanite.Final.Uc
