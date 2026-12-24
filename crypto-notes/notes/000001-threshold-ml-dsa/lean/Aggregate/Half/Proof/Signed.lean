import Aggregate.Half.Proof.QuantumJoin

/-! # The classical bounds by the digest, on the mean over SHAKE256 -/

noncomputable section
namespace Aggregate.Half
open Classical Common MeasureTheory Aggregate.Form Function Finset Digest.Family _root_.Quantum Aggregate.Quantum Aggregate.Proof
open Aggregate.Quantum.Tables hiding forger
open Quantum.Extract (Ends)
open Fips204 (real Bound Long xofOf world tables)
open Aggregate.Flat (addr Addr)
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
variable {U : ℕ} {Place : Type} [Fintype Place] {D : DigestScheme Place} (P : Shape D) (names : Shown → List Place) (b : Bound)
  (A : Looker U D)
/-- A classical program as a tree on empty registers. -/
def bareTree {I Q α : Type} {R : Q → Type} (p : I → Prog Q R α) : Attacker I Q R α :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun i => after (p i) .ret⟩
theorem bare_shadow {I Q α : Type} {R : Q → Type} (p : I → Prog Q R α) : (bareTree p).shadow = p :=
  funext fun _ => (_root_.Quantum.shadow_after ..).trans (bind_ret _)
theorem bare_meets {I Q α : Type} {R : Q → Type} {p : I → Prog Q R α} {o ok n} (h : ∀ i, (p i).Calls o n) :
    (bareTree p).Meets o ok 0 0 n :=
  ⟨by simp [bareTree, mass]; rfl, fun i => caps_after.2 (Law.spends_of_calls (law_calls (h i)) le_rfl fun _ _ _ => trivial)⟩
theorem bare_ends {S : Regs} {Q α : Type} {R : Q → Type} {p : Prog Q R α} {X : α → Prop} (h : Leaves X p) :
    Extract.Ends X (after p .ret : Quantum.Tree S Q R α) := by
  induction p with
  | ret a => exact h
  | draw μ k ih => exact fun c _ => ih c (h c)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {p : Prog Q R α} {X : α → Prop}
    (h : Leaves X p) : Leaves X (p.via g) := by
  induction p with
  | ret a => exact h
  | draw μ k ih => exact fun c => ih c (h c)
  | ask x k ih => exact Lazy.Proof.leaves_bind _ fun r => ih r (h r)
theorem leaves_then {Q α β : Type} {R : Q → Type} {p : Prog Q R α} {f : α → Prog Q R β} {X : α → Prop} {Y : β → Prop}
    (h : Leaves X p) (hf : ∀ a, X a → Leaves Y (f a)) : Leaves Y (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw μ k ih => exact fun c => ih c (h c)
  | ask x k ih => exact fun r => ih r (h r)
/-- The adversary at the table `T`, given the digest's table whole. -/
abbrev wholeAt (T : Bytes → Long) := (Lazy.Reader.whole (F := formAt P b T) fun pk _ => (A pk).via (routeOn T (formAt P b T)))
theorem opened_plays (T) (hL : (layoutAt P names b T).Local) (pk t s) : (wholeAt P b A T).machine pk t s =
    ((opened P names A pk).via (answer P b T)).via (Tables.side ((layoutAt P names b T).both t s)) := by
  refine Eq.trans ?_ ((Common.via_via ..).trans (Common.via_bind ..)).symm
  refine congrArg₂ (· >>= ·) ((serve_via ..).trans ((serve_via ..).trans ((congrArg (fun h => Prog.serve h (A pk) _)
    (funext₂ fun c l => ?_)).trans ((Common.via_via ..).trans (via_serve ..)).symm))) (funext fun r => ?_)
  · rcases c with ((y | r | u) | β) | c
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (serve_call ..).trans ((serve_call ..).trans (oracle_via _ c l).symm)
  · obtain ⟨⟨o, π⟩, log⟩ := r
    refine (tail_form P (shakeAt T) t s o π log).trans (Eq.symm ?_)
    refine (bind_known (Tables.look_via (X := (layoutAt P names b T).both t s) _ (by rintro (β | y) <;> rfl) _) _).trans ?_
    refine (bind_known (seen_via _ T (fun _ => rfl) o) _).trans ((via_map ..).trans (congrArg (_ <$> ·) ?_))
    exact (finish_via ..).trans ((finish_eq (agrees T o) ..).trans
      (congrArg (finish (shakeAt T) · π log) (local_only hL t s o).1))
variable {names A} {qH qS t : ℕ} (hA : A.Counts qH qS) (ht : ∀ pk, (A pk).Calls (Sum.elim Sum.isRight fun _ => false) t)
  (hn : ∀ x : Shown, #x.signers ≤ 1024 → (names x).length ≤ 1024)
include hA ht hn
theorem opened_reads (pk) : (opened P names A pk).Calls Sum.isRight (t + 1025) ∧
    Leaves (fun r => #r.1.signers ≤ 1024) (opened P names A pk) := by
  have lv := leaves_via (fun | .inl c => call (R := Open U D) (Sum.inl c) | .inr β => call (R := Open U D) (Sum.inr (Sum.inl β)))
    (Lazy.Proof.leaves_serve (keeps fun _ => unif system.Out) (hA pk).2.2 fun _ => none)
  refine ⟨Lazy.Proof.calls_bind' (calls_mono (Lazy.Proof.calls_via (c := 1) (o := Sum.isRight) (by
      rintro (c | β) <;> exact once_calls _ (by simp)) (calls_serve (fun x s => ?_) (ht pk) _)) (by omega)) lv fun r hr =>
    calls_mono (calls_bind (calls_look (c := 1) (fun _ => once_calls _ le_rfl) _) fun _ => calls_bind
      (seen_calls (c := 0) (fun _ => once_calls _ le_rfl) hr) fun _ => Prog.Calls.map (a := 0) ?_) ?_,
    leaves_then lv fun r hr => Lazy.Proof.leaves_bind _ fun _ => Lazy.Proof.leaves_bind _ fun _ =>
      Lazy.Proof.leaves_bind _ fun _ => hr⟩
  · rcases x with (c | β) | i
    · exact ⟨le_rfl, fun _ => trivial⟩
    · exact ⟨le_rfl, fun _ => trivial⟩
    · simp only [keeps]; split <;> first | trivial | exact fun _ => trivial
  · exact finish_via (Q := Empty) (R := fun _ => Unit) (·.elim) _ _ _ _ ▸ calls_inside _ _
  · have := hn _ hr
    rw [List.length_cons, List.length_map]; omega
variable (Wp : Lazy.Pointwise D) (aim : (Fin U → Bytes) → Place) (u : Fin U)
theorem opened_chance (T) (hP : Wp.Lawful) (hL : (layoutAt P names b T).Local) (strict : Prop) (T₀) :
    wp (Form.tester (wholeAt P b A T).machine aim (· = u) (fun x w => strict → (formAt P b T).proof.rel x w) T₀) ind =
      wp (((openTesting P names b Wp aim u strict).run (opened P names A) ()).via (tabled T₀ T)) ind := by
  have c := bare_meets (ok := (Law.Plain isOracle · 1)) fun pk => none_calls (opened P names A pk)
  have r := opened_reads P hA ht hn
  refine (tester_chance P b Wp aim u c T (RT := bareTree fun pk => (opened P names A pk).via (answer P b T)) (L := 1025)
    (fun pk => (congrFun (bare_shadow _) pk).trans (congrArg (Prog.via _) (congrFun (bare_shadow _) pk).symm))
    ⟨bare_meets (n := 1 * (t + 1025)) fun pk => Lazy.Proof.calls_via (c := 1) (fun x => ?_) (r pk).1, fun pk => ends_mono (fun y hy => ?_)
      (bare_ends (leaves_via _ (r pk).2))⟩ (fun pk t s => ?_) hP hL strict T₀).trans
    (Same.wp' (Same.via' ((open_same c _ (testing_point P b Wp aim u strict) ()).trans (by rw [bare_shadow]; exact .refl _)) _) _)
  · rcases x with (y | r | i) | z <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · have := hn _ hy
    show (named names y.1).length ≤ _
    rw [List.length_cons, List.length_map]; omega
  · refine Prog.Same.of_eq ((opened_plays P names b A T hL pk t s).trans (Eq.trans ?_ (fixSide_via ..).symm))
    exact congrArg (Prog.via _) (congrFun (bare_shadow fun pk => (opened P names A pk).via (answer P b T)) pk).symm
theorem opened_calls (strict) : ((openTesting P names b Wp aim u strict).run (opened P names A) ()).Calls Sum.isLeft (t + 2050) := by
  have lo {α : Type} (p : Fips204.Derived.LongProg α) :
      (p.via fun y => call (R := Two (fun _ : Place => D.Entry) fun _ => Long) (Sum.inr y)).Calls Sum.isLeft 0 :=
    calls_mono (Lazy.Proof.calls_via (c := 0) (o := fun _ => false) (fun _ => once_calls _ le_rfl) (none_calls p)) (by omega)
  have r := opened_reads P hA ht hn
  refine calls_mono (calls_bind (Prog.Calls.map (lo _)) fun y => Lazy.Proof.calls_bind' (b := 1025) (calls_serve ?_ (r _).1 _)
    (Lazy.Proof.leaves_serve _ (r _).2 _) fun x hx => calls_mono (calls_bind (calls_look (c := 1) ?_ _) fun _ =>
      Prog.Calls.map (seen_calls (c := 0) (fun _ => once_calls _ le_rfl) hx)) ?_) (by omega)
  · rintro ((c | r | i) | β | y) v
    exacts [⟨le_rfl, fun _ => trivial⟩, Prog.Calls.map (lo _), trivial, ⟨le_rfl, fun _ => trivial⟩, trivial]
  · rintro (β | y')
    exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
  · have := hn _ hx
    rw [List.length_cons, List.length_map]; omega
theorem classical_means (hP : Wp.Lawful) (hl : ∀ T, Lazy.Local (F := formAt P b T) names) {addr : Bytes → Place}
    (hp : ∀ o e, P.place o e = addr e.1) (hd : ∀ o w w' e, P.digest o w e = P.digest o w' e) {narrow wide}
    (hbd : D.Binds narrow) (hw : D.wide narrow ≤ wide) (hf : ∀ T, (formAt P b T).Faithful) {ε n}
    (hE : ∀ T t s', ((formAt P b T).at t s').Extracts ε) (hh : ∀ pk, (A pk).Calls (·.isRight) n) {x : Fin U → ℝ} {q} {B : Fin U → Caller}
    (J : ∀ u, Reduces b q qS (B u) fun T => Lazy.forger (F := formAt P b T) Wp names
      (fun pk _ => (A pk).via (routeOn T (formAt P b T))) (fun pk => addr (pk u)) (· = u) u)
    :
    let test strict u := (openTesting P names b Wp (fun pk => addr (pk u)) u strict).run (opened P names A) ()
    let adv T := advantage (wholeAt P b A T).machine
    let gap strict u := Lazy.gap Wp.make (aside (fun _ => unif Long) (test strict u))
    (∀ u, (∫⁻ T, ENNReal.ofReal ((relaxedAt (xofOf T real.G) b).euf .closed (Lazy.forger (F := formAt P b T) Wp names
      (fun pk _ => (A pk).via (routeOn T (formAt P b T))) (fun pk => addr (pk u)) (· = u) u)) ∂tables).toReal ≤ x u) →
    MeanUnder adv (ε n + ∑ u, (gap True u + (x u + wide))) ∧ MeanUnder adv (U * ε n + ∑ u, (gap False u + (x u + wide))) := by
  intro test adv gap hx'
  have hL T : (layoutAt P names b T).Local := short _ _ (hl T)
  have tab T := Aggregate.tabled (wholeAt P b A T) n ε (hE T) fun pk t s => calls_mono (Lazy.Proof.calls_via (c := 1) (o := (·.isRight))
    (by rintro ((_ | _) | _) <;> first | trivial | exact once_calls _ (by simp)) (Lazy.Proof.calls_via (c := 1) (by
      rintro (((_ | _ | _) | _) | _) <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩) (hh pk))) (by omega)
  have uf T u := ((Lazy.Proof.same (P := Wp) (names := names) (fun pk _ => (A pk).via (routeOn T (formAt P b T))) hP (hl T)
    (fun pk => addr (pk u)) (· = u) ⊤ u).1.2.1).trans (ENNReal.toReal_ofReal (by exact ENNReal.toReal_nonneg)).symm
  have fin {c : ℝ} (strict) := fun H => mean_under (adv := adv) (c := c) (w := fun _ => wide)
    (x := fun u => gap strict u + (x u + wide)) (fun u => (chanceAt_mean (test strict u) (unif D.Table) id).1)
    (fun u => (chanceAt_mean (test strict u) (unif _) (plantedBy Wp)).1) (fun u => ⟨(J u).2.2.1, fun T => euf_one _⟩)
    (fun _ => advantage_nonneg _) H fun u => (add_assoc ..).le.trans (add_le_add (tilt_mean Wp _) (add_le_add (hx' u) le_rfl))
  have e T u strict := tilt_eq Wp hP (opened_chance P b hA ht hn Wp (fun pk => addr (pk u)) u T hP (hL T) strict)
  refine ⟨fin True fun T => ?_, fin False fun T => ?_⟩
  · refine (signed_once (F := formAt P b T) _ hp hbd (hf T) _ (fun x w => True → (formAt P b T).proof.rel x w)
      (funext₂ fun _ _ => propext ⟨(· trivial), fun v _ => v⟩) fun _ _ => rfl).trans (add_le_add (tab T).1 (sum_le_sum fun u _ => ?_))
    exact add_le_add (le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· - ·) (e T u True).1 (e T u True).2) (uf T u))) hw
  · refine (signed_each (F := formAt P b T) _ hp hbd (hf T) hd).trans ?_
    rw [show (U : ℝ) * ε n = ∑ _u : Fin U, ε n by simp, ← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    have top : (⊤ : _ → _ → Prop) = fun x w => False → (formAt P b T).proof.rel x w :=
      funext₂ fun _ _ => propext ⟨fun _ v => v.elim, fun _ => trivial⟩
    have e₁ := (congrArg (fun g => onUniform (Form.tester _ _ _ g)) top).trans (e T u False).1
    have e₂ := (congrArg (fun g => onPlanted (Form.tester _ _ _ g)) top).trans (e T u False).2
    exact (add_le_add (le_of_eq (congrArg₂ (· + ·) (congrArg₂ (· - ·) e₁ e₂) (uf T u))) (add_le_add ((tab T).2 _) hw)).trans
      (le_of_eq (by ring))
omit hA ht hn
attribute [local irreducible] Flat.Ring.source in
theorem Proof.averagedByDigest : AveragedByDigest := by
  intro b U qH qS n t A hb hA hc P aim q adv solver Wd F rest
  have J u := (joined b U qH qS u hb.1 hb.2.1 hb.2.2).2.2 A hA
  have r := classical_means P b hA (fun pk => (hc pk).2) places_le planted Flat.carried.2.2.2.1
    (fun T => @digest_local (shakeAt T) b) (addr := addr) (fun _ _ => rfl) (fun _ _ _ _ => rfl) binds Flat.tails.2
    (fun T => @digest_faithful (shakeAt T) b) (ε := Flat3.error)
    (fun T t _ => Flat.on_mono (@under_stmt (shakeAt T) b t) (@extracts (shakeAt T) _).1) (fun pk => (hc pk).1) J
    fun u => (J u).2.2.2
  exact ⟨r.1.mono (add_le_add le_rfl (sum_le_sum fun u _ => add_le_add (Flat.carried.2.2.2.2 _).1 le_rfl)),
    r.2.mono (add_le_add le_rfl (sum_le_sum fun u _ => add_le_add (Flat.carried.2.2.2.2 _).1 le_rfl)),
    fun strict u r => calls_mono ((Flat.carried.2.2.2.2 _).2 r _ (Lazy.Proof.calls_aside _
      (opened_calls P b hA (fun pk => (hc pk).2) places_le planted (aim u) u strict))) (one_mul _).le⟩
end Aggregate.Half
