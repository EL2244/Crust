import Sylvanite.Spec.Lemmas.Math.Uc.IdealTools
import Sylvanite.Proof.Math.Uc.Defs
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Proof.Math.Final.AverageRom
/-! Tools for comparing the hybrid with the ideal world under fixed oracles. -/
set_option linter.unusedSectionVars false
open ENNReal MeasureTheory
namespace Sylvanite.Final.Uc.Idl
open Model
open Sylvanite.Comp hiding pure

section avg
variable {Q : Type} {R : Q → Type} {α β : Type}

/-- A coin that is true with probability `min x 1`. -/
noncomputable def bern (x : ℝ≥0∞) : PMF Bool :=
  PMF.ofFintype (fun b => if b then min x 1 else 1 - min x 1) (by
    simp [add_tsub_cancel_of_le (min_le_right x 1)])

theorem pr_bern (p : PMF α) (f : α → ℝ≥0∞) :
    Pr (p.bind fun a => bern (f a)) (· = true) = Ex p fun a => min (f a) 1 := by
  rw [pr_bind_ex]; exact ex_congr _ fun a _ => by rw [pr_true_eq]; simp [bern]

theorem lift_out [DecidableEq Q] [∀ q, Countable (R q)] (D : ∀ q, PMF (R q)) {Φ : α → β → Prop}
    {c : Comp Q R α} {c' : Comp Q R β} (h : ∀ H, Lift Φ 0 (c.eval H) (c'.eval H)) :
    Lift Φ 0 (out D c []) (out D c' []) := by
  intro f g hf hfg
  let : ∀ q, MeasurableSpace (R q) := fun _ => ⊤
  have e : ∀ {γ : Type} (c : Comp Q R γ) (f : γ → ℝ≥0∞), Ex (out D c []) (fun a => min (f a) 1) =
      ∫⁻ H, Ex (c.eval (Log.overlay [] (clip D H))) (fun a => min (f a) 1) ∂fnLaw D := by
    intro γ c f
    have := lintegral_out D (c >>= fun a => coin (bern (f a))) (· = true) []
    simp only [eval_bind, eval_coin, pr_bern] at this
    rw [← this, ← pr_bern]
    congr 1
    simp only [out, run_bind, run_coin, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    exact congrArg _ (funext fun a => (PMF.map_id _).symm)
  have h1 : Ex (out D c []) f = Ex (out D c []) fun a => min (f a) 1 :=
    ex_congr _ fun a _ => (min_eq_left (hf a)).symm
  rw [h1, e, add_zero]
  refine le_trans ?_ (ex_mono (out D c' []) (f := fun a => min (g a) 1) fun a _ => min_le_left _ _)
  rw [e]
  refine lintegral_mono fun H => ?_
  simpa using h _ (fun a => min (f a) 1) (fun a => min (g a) 1) (fun _ => min_le_right _ _)
    fun a b hab => min_le_min (hfg a b hab) le_rfl

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

/-- A program of the classical model as a program on the hash function. -/
noncomputable def strip (c : (rom Q R).Prog α) : Comp Q R α :=
  c.subst fun | .inl e => e.elim | .inr q => ask q

theorem rom_run (c : (rom Q R).Prog α) : (rom Q R).run c = out (unif R) (strip c) [] := by
  rw [run_def, out, strip, run_subst]
  refine (PMF.pure_bind ..).trans ?_
  congr 2; funext q s
  rcases q with e | q
  · exact e.elim
  · exact (run_ask ..).symm

theorem strip_hon (c : Comp Q R α) : strip (hon c) = c := by
  rw [strip, hon, subst_subst]; exact subst_ask_id c

theorem lift_rom {Φ : α → β → Prop} {c : (rom Q R).Prog α} {c' : (rom Q R).Prog β}
    (h : ∀ H, Lift Φ 0 ((strip c).eval H) ((strip c').eval H)) :
    Lift Φ 0 ((rom Q R).run c) ((rom Q R).run c') := by
  rw [rom_run, rom_run]; exact lift_out _ h
end avg

/-- Lifting in both directions. -/
def Two {α β : Type} (Φ : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop :=
  Lift Φ 0 p p' ∧ Lift (fun b a => Φ a b) 0 p' p

namespace Two
variable {α β γ α' β' : Type} {Φ : α → β → Prop}
theorem pure {a b} (h : Φ a b) : Two Φ (PMF.pure a) (PMF.pure b) := ⟨.pure h, .pure (Φ := fun b a => Φ a b) h⟩
theorem bind_same (p : PMF γ) {k : γ → PMF α} {k' : γ → PMF β}
    (h : ∀ c ∈ p.support, Two Φ (k c) (k' c)) : Two Φ (p.bind k) (p.bind k') :=
  ⟨.bind_same p fun c hc => (h c hc).1, .bind_same p fun c hc => (h c hc).2⟩
theorem bind_left {p : PMF γ} {k : γ → PMF α} {p'} (h : ∀ c ∈ p.support, Two Φ (k c) p') :
    Two Φ (p.bind k) p' :=
  ⟨.bind_left fun c hc => (h c hc).1, .bind_right fun c hc => (h c hc).2⟩
theorem of_forall {p p'} (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, Φ a b) : Two Φ p p' :=
  ⟨.of_forall h, .of_forall fun b hb a ha => h a ha b hb⟩
theorem map_iff {u : α' → α} {v : β' → β} {μ ν} (h : Two (fun a b => Φ (u a) (v b)) μ ν) :
    Two Φ (μ.map u) (ν.map v) := ⟨.map_iff h.1, .map_iff h.2⟩
end Two

variable {Q A O F Leak : Type} [DecidableEq Q]
  {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} (P : Shape S C O F) {α β : Type}

@[simp] theorem logged_bind (c : Comp Q (fun _ => A) α) (f : α → Comp Q (fun _ => A) β) (L : P.L) :
    P.logged (c >>= f) L = P.logged c L >>= fun o => P.logged (f o.1) o.2 := sim_bind ..
@[simp] theorem logged_map (f : α → β) (c : Comp Q (fun _ => A) α) (L : P.L) :
    P.logged (f <$> c) L = (fun o => (f o.1, o.2)) <$> P.logged c L := sim_map ..

theorem logged_avoid {c : Comp Q (fun _ => A) α} {p : Q → Prop} (h : Avoids c p)
    (hp : ∀ q, P.keep q → p q) (L : P.L) : P.logged c L = (·, L) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    obtain ⟨h1, h2⟩ := Cost.of_query h
    have : ¬ p q := fun e => by simp [e] at h1
    have hk : P.keep q = false := by simpa using fun e => this (hp q e)
    rw [Shape.logged, sim_query]
    simp only [hk, Bool.false_eq_true, false_and, if_false]
    refine congrArg (Comp.query q) (funext fun r => ih r ?_)
    simpa [Avoids, this] using h2 r
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (Cost.of_sample h b))

theorem logged_ask {q : Q} (h : P.keep q = false) (L : P.L) :
    P.logged (ask q) L = (·, L) <$> ask q := by
  rw [Shape.logged, sim_ask]; simp [h]

theorem may_of_logged {H : Q → A} {c : Comp Q (fun _ => A) α} {L : P.L} {o}
    (h : o ∈ ((P.logged c L).eval H).support) : May H c o.1 := by
  have : ((P.logged c L).eval H).map Prod.fst = c.eval H := by
    clear h
    induction c generalizing L with
    | pure a => simp [PMF.pure_map]
    | query q k ih => exact ih _
    | sample p k ih => rw [Shape.logged, sim_sample]; simp only [eval_sample, PMF.map_bind]; exact congrArg _ (funext fun b => ih b)
  rw [May, ← this]; exact (PMF.mem_support_map_iff ..).2 ⟨o, h, rfl⟩

/-! ### Both worlds as programs on the hash function, for fixed random functions `G` -/

variable [Field F] [DecidableEq F] [Fintype A] [Nonempty A] [Fintype O] [Nonempty O] {P} (U : Aux P)
  (bytes : O → Bytes) (G : Point → O)

noncomputable abbrev Wd (Q A : Type) [DecidableEq Q] [Fintype A] [Nonempty A] (bytes : O → Bytes) :=
  World.rom Q (fun _ => A) bytes

noncomputable def den (c : (Wd Q A bytes).M.Prog α) : Comp Q (fun _ => A) α :=
  c.subst fun
    | .inl e => e.elim
    | .inr (.inl q) => ask q
    | .inr (.inr p) => .pure (G p)

@[simp] theorem den_pure (a : α) : den (Q := Q) (A := A) bytes G (.pure a) = .pure a := rfl
@[simp] theorem den_bind (c : (Wd Q A bytes).M.Prog α) (f : α → (Wd Q A bytes).M.Prog β) :
    den bytes G (c >>= f) = den bytes G c >>= fun a => den bytes G (f a) := subst_bind ..
@[simp] theorem den_map (f : α → β) (c : (Wd Q A bytes).M.Prog α) :
    den bytes G (f <$> c) = f <$> den bytes G c := subst_map ..
@[simp] theorem den_read (p : Point) :
    den bytes G (read (W := Wd Q A bytes) p) = .pure (G p) := rfl
@[simp] theorem den_hash (q : Q) : den bytes G (hash (W := Wd Q A bytes) q) = ask q := rfl

theorem den_reads (t : Bytes) (l : List (Index × Bytes)) :
    den bytes G (l.mapM fun p => (Wd Q A bytes).bytes <$> read (W := Wd Q A bytes) (p.1, t, p.2)) =
      .pure (l.map fun p => bytes (G (p.1, t, p.2))) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, den_bind]; simp only [den_bind, ih]; rfl

/-- A program of the simulator under the functionality's access rules. -/
noncomputable def sden (c : Shape.Prog (Q := Q) (A := A) bytes α) (f : Fn) :
    Comp Q (fun _ => A) (α × Fn) := den bytes G (c.sim access f)

@[simp] theorem sden_pure (a : α) (f : Fn) :
    sden (Q := Q) (A := A) bytes G (.pure a) f = .pure (a, f) := rfl
@[simp] theorem sden_bind (c : Shape.Prog (Q := Q) (A := A) bytes α) (k : α → Shape.Prog bytes β) (f : Fn) :
    sden bytes G (c >>= k) f = sden bytes G c f >>= fun o => sden bytes G (k o.1) o.2 := by
  rw [sden, sim_bind, den_bind]; rfl
@[simp] theorem sden_map (g : α → β) (c : Shape.Prog (Q := Q) (A := A) bytes α) (f : Fn) :
    sden bytes G (g <$> c) f = (fun o => (g o.1, o.2)) <$> sden bytes G c f := by
  rw [sden, sim_map, den_map]; rfl
@[simp] theorem sden_lift (c : Comp Q (fun _ => A) α) (f : Fn) :
    sden bytes G (Shape.lift bytes c) f = (·, f) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
@[simp] theorem sden_other (r l t x) (f : Fn) :
    sden (Q := Q) (A := A) bytes G (alone (read (W := Wd Q A bytes) (.other r l, t, x))) f =
      .pure (G (.other r l, t, x), f) := rfl
theorem sden_call (i t x) (f : Fn) :
    sden (Q := Q) (A := A) bytes G (call (RG := fun _ => Option O) (i, t, x)) f =
      .pure ((f.spend i t 1).elim (none, f) fun g => (some (G (.own i, t, x)), g)) := by
  rw [sden, call, sim_ask, access]; cases f.spend i t 1 <;> rfl

theorem den_sim (q : SimQ) (s : P.State) (L : P.L) (f : Fn) :
    den bytes G (sim (P.simulator bytes) (.inr q) ((s, L), f)) =
      (fun o => (o.1.1, (o.1.2, o.2), f)) <$> P.logged (P.answer q s) L := by
  rw [sim, den_map]
  have : sden bytes G ((fun o => (o.1.1, o.1.2, o.2)) <$> Shape.lift bytes (P.logged (P.answer q s) L)) f =
      (fun o => ((o.1.1, o.1.2, o.2), f)) <$> P.logged (P.answer q s) L := by simp
  exact (congrArg _ this).trans (Functor.map_map ..)

theorem den_hashCall (q : Q) (s : P.State × P.L) (f : Fn) :
    den bytes G (sim (P.simulator bytes) (.inl (.inr q)) (s, f)) =
      (fun o => (o.1.1, o.1.2, o.2)) <$> sden bytes G (P.hashCall bytes q s) f := by
  rw [sim, den_map]; rfl

variable (P) in
/-- A step of the simulator on a call of the functionality. -/
noncomputable def sm (q : SimQ) (s : P.State) (L : P.L) : Comp Q (fun _ => A) ((q.Ans Leak × P.State) × P.L) :=
  P.logged (P.answer q s) L

variable (P) in
/-- The functionality with this simulator. -/
noncomputable def fden {free : Q → Prop} (v : Bool) (lim : ℕ∞) : ∀ q : Call free, P.State → P.L → Fn →
    Comp Q (fun _ => A) (q.Ans (fun _ => A) Leak × (P.State × P.L) × Fn)
  | .hash q _, s, L, f => (·, (s, L), f) <$> ask q
  | .key src, s, L, f => (fun o =>
    let k := o.1.1.2.filter fun k => some k.2 ∉ f.keys ∧ some k.2 ∉ f.held ∧ f.named.lookup k.1 = none
    ((o.1.1.1, k), (o.1.2, o.2),
      { f with keys := f.keys ++ [k.map Prod.snd], named := k.toList ++ f.named })) <$> sm P (.key src) s L
  | .corrupt i, s, L, f => if f.keys[i]?.join = none then .pure (none, (s, L), f) else
    (fun o => (o.1.1, (o.1.2, o.2), { f with corrupt := i :: f.corrupt })) <$> sm P (.corrupt i) s L
  | .upkeep i, s, L, f => if f.keys[i]?.join = none then .pure (([], none), (s, L), f) else
    (fun o => (o.1.1, (o.1.2, o.2), f)) <$> sm P (.upkeep i) s L
  | .eval i tag req, s, L, f => if f.keys[i]?.join = none then .pure (([], none), (s, L), f) else
    (fun o => if !o.1.1.2 then ((o.1.1.1, none), (o.1.2, o.2), f) else
      let g := f.grant S.reqId S.nOut i tag req
      ((o.1.1.1, some o.1.2.resp), (o.1.2, o.2),
        { g with answers := ((i, tag, req), o.1.2.resp) :: g.answers })) <$> sm P (.accept i tag req) s L
  | .value i tag x, s, L, f => if f.keys[i]?.join = none then .pure (([], none), (s, L), f) else
    (fun o => ((o.1.1.1, if !o.1.1.2 then none else some (bytes (G (.own i, tag, x)))), (o.1.2, o.2), f)) <$>
      sm P (.permit i tag x.length) s L
  | .check i tag x y, s, L, f => if f.keys[i]?.join = none then .pure (([], false), (s, L), f) else
    sm P (.permit i tag x.length) s L >>= fun o =>
    let b := if o.1.1.2 then decide (bytes (G (.own i, tag, x)) = y) else false
    (fun o => ((o.1.1, b), (o.1.2, o.2), f)) <$> sm P (.verdict i tag x.length y.length b) o.1.2 o.2
  | .cli (.load ld), s, L, f => (fun o =>
    let r := o.1.1.2.filter fun r => (f.wanted ld).all (· = r)
    ((o.1.1.1, r), (o.1.2, o.2), { f with held := f.held ++ [r], named := naming ld r ++ f.named })) <$>
    sm P (.load ld) s L
  | .cli (.start k tag xs), s, L, f =>
    match f.held[k]?.join with
    | none => .pure (([], none), (s, L), { f with sessions := f.sessions ++ [none] })
    | some ref => (fun o =>
      let req := o.1.1.2.filter fun req => f.fresh S.reqId ref tag req ∧ xs.length = S.nOut
      ((o.1.1.1, req), (o.1.2, o.2),
        { f with sessions := f.sessions ++ [req.map (⟨ref, tag, ·, xs, true⟩)] })) <$>
      sm P (.start f.sessions.length k tag (xs.map List.length)) s L
  | .cli (.finish j resp), s, L, f =>
    match f.sessions[j]?.join with
    | none => .pure (([], none), (s, L), f)
    | some e => if lim ≤ f.rejected then .pure (([], none), (s, L), f) else (fun o =>
      let f := { f with sessions := f.sessions.set j (some { e with isOpen := false }) }
      match if e.isOpen then f.settle S.reqId v e resp o.1.1.2 else none with
      | none => ((o.1.1.1, none), (o.1.2, o.2), { f with rejected := f.rejected + 1 })
      | some (is, f) => ((o.1.1.1, some ((is.zip e.inputs).map fun p => bytes (G (p.1, e.tag, p.2)))),
          (o.1.2, o.2), f)) <$> sm P (.finish j resp) s L

theorem den_sim_bind (q : SimQ) (s : P.State) (L : P.L) (f : Fn) (k) :
    den (α := β) bytes G (sim (P.simulator bytes) (.inr q) ((s, L), f) >>= k) =
      sm P q s L >>= fun o => den bytes G (k (o.1.1, (o.1.2, o.2), f)) :=
  (den_bind ..).trans ((congrArg (· >>= _) (den_sim bytes G q s L f)).trans (bind_map_left ..))

theorem den_functionality {free : Q → Prop} (v : Bool) (lim : ℕ∞) (q : Call free) (s L f) :
    den bytes G (functionality S (P.simulator bytes) v lim q ((s, L), f)) = fden P bytes G v lim q s L f := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rw [fden] <;> simp only [functionality]
  · rfl
  · exact den_sim_bind ..
  · split_ifs; exacts [rfl, den_sim ..]
  · split_ifs; exacts [rfl, den_sim ..]
  · split_ifs; · rfl
    refine (den_sim_bind ..).trans (congrArg _ (funext fun o => ?_))
    rcases o with ⟨⟨⟨l, _ | _⟩, _⟩, _⟩
    · rfl
    · exact den_sim_bind ..
  · split_ifs; · rfl
    refine (den_sim_bind ..).trans (congrArg _ (funext fun o => ?_))
    rcases o with ⟨⟨⟨l, _ | _⟩, _⟩, _⟩ <;> rfl
  · split_ifs; · rfl
    refine (den_sim_bind ..).trans (congrArg _ (funext fun o => ?_))
    rcases o with ⟨⟨⟨l, _ | _⟩, _⟩, _⟩ <;> exact den_sim_bind ..
  · exact den_sim_bind ..
  · cases f.held[(_ : ℕ)]?.join; exacts [rfl, den_sim_bind ..]
  · rcases f.sessions[(_ : ℕ)]?.join with _ | e; · rfl
    dsimp only
    by_cases h : lim ≤ f.rejected
    · rw [if_pos h, if_pos h]; rfl
    rw [if_neg h, if_neg h]
    refine (den_sim_bind ..).trans (congrArg _ (funext fun o => ?_))
    dsimp only [Function.comp_def]
    generalize (if e.isOpen = true then _ else none : Option (List Index × Fn)) = g
    rcases g with _ | ⟨is, g⟩
    · rfl
    · exact (den_map ..).trans (congrArg _ (den_reads ..))

noncomputable def kstep : ∀ q : ((Rom Q A).E ⊕ Q) ⊕ (KQ ⊕ Q × Point), Keys P × P.L →
    Comp Q (fun _ => A) (SumR (SumR (Rom Q A).RE fun _ => A) (SumR (KQ.Ans P) fun _ => A) q × (Keys P × P.L))
  | .inl q, s => keyStep U (.inl q) s
  | .inr (.inl q), s => keyStep U (.inr q) s
  | .inr (.inr (q, n)), s => (fun a => (P.split.symm (G n, (P.split a).2), s)) <$> ask q

/-- A program of the hybrid over the world of keys. -/
noncomputable def hden (c : HProg P α) (k : Keys P × P.L) : Comp Q (fun _ => A) (α × (Keys P × P.L)) :=
  c.sim (kstep U G) k

@[simp] theorem hden_pure (a : α) (k) : hden U G (.pure a) k = .pure (a, k) := rfl
@[simp] theorem hden_bind (c : HProg P α) (f : α → HProg P β) (k) :
    hden U G (c >>= f) k = hden U G c k >>= fun o => hden U G (f o.1) o.2 := sim_bind ..
@[simp] theorem hden_map (f : α → β) (c : HProg P α) (k) :
    hden U G (f <$> c) k = (fun o => (f o.1, o.2)) <$> hden U G c k := sim_map ..
@[simp] theorem hden_kq (q : KQ) (k) :
    hden (α := no_index (q.Ans P)) U G (kq P q) k = keyCall U q k := sim_ask ..
@[simp] theorem hden_named (q n) (k) : hden U G (named P q n) k =
    (fun a => (P.split.symm (G n, (P.split a).2), k)) <$> ask q := sim_ask ..
@[simp] theorem hden_plain (c : Comp Q (fun _ => A) α) (k : Keys P) (L : P.L) :
    hden U G (plain P c) (k, L) = (fun o => (o.1, k, o.2)) <$> P.logged c L := by
  induction c generalizing L with
  | pure a => rfl
  | query q c ih => exact congrArg (Comp.query q) (funext fun r => ih r _)
  | sample p c ih => exact congrArg (Comp.sample p) (funext fun b => ih b _)

/-- Without its trace, the closed hybrid under fixed oracles is `hden`. -/
theorem eval_closedB (H' : ∀ q : Q ⊕ Point, SumR (fun _ => A) (fun _ => O) q) (c : HProg P α) (k) :
    (((traced (c.sim (closeStep U) k)).subst (RQ.semB P.split)).eval H').map Prod.fst =
      (hden U (fun p => H' (.inr p)) c k).eval fun q => H' (.inl q) := by
  have tr : ∀ {γ : Type} (d : RProg Q Point A γ) u,
      (((d.sim (fun x u => (·, x :: u) <$> Comp.ask x) u).subst (RQ.semB P.split)).eval H').map Prod.fst =
      (d.subst (RQ.semB P.split)).eval H' := by
    intro γ d u
    induction d generalizing u with
    | pure a => simp [PMF.pure_map]
    | query q k ih => simp [PMF.map_bind, ih]
    | sample p k ih => simp [PMF.map_bind, ih]
  rw [traced, tr, subst_sim, eval_sim, hden, eval_sim]
  congr 2; funext q s
  have pl : ∀ {γ : Type} (d : Comp Q (fun _ => A) γ),
      ((d.subst fun q => Comp.ask (R := fun _ => A) (RQ.plain (N := Point) q)).subst (RQ.semB P.split)).eval H' =
      d.eval fun q => H' (.inl q) := fun d => by
    rw [subst_subst]; exact eval_subst_of _ _ _ (fun _ => rfl) d
  rcases q with q | q | ⟨q, n⟩
  · exact pl _
  · exact pl _
  · rfl

theorem eval_den (H' : ∀ q : Q ⊕ Point, SumR (fun _ => A) (fun _ => O) q)
    (c : (Wd Q A bytes).M.Prog α) {g} (hg : ∀ q, g (.inr q) = ask q) :
    (c.subst (R' := SumR (fun _ => A) fun _ => O) g).eval H' =
      (den bytes (fun p => H' (.inr p)) c).eval fun q => H' (.inl q) := by
  induction c with
  | pure a => rfl
  | query q k ih =>
    rcases q with e | q | p
    · exact e.elim
    · rw [subst_query, hg]; exact ih _
    · rw [subst_query, hg]; exact ih _
  | sample p k ih => exact congrArg (PMF.bind p) (funext ih)

end Sylvanite.Final.Uc.Idl
