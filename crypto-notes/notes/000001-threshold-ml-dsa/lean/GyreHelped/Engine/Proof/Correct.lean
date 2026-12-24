import GyreHelped.Engine.Proof.LowDegree
import GyreHelped.Engine.Proof.Shape
import GyreHelped.Engine.Proof.Steps
/-! # Towards `Correct`: a passed batch is true, but for luck

Groundwork: the polynomials of a list at the honest helpers' points, what a process holds at a prefix of its view, and two
polynomials that agree at the honest helpers. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
open scoped BigOperators

variable {p : Setup} {L : Layer.LockField}

/-- The polynomial through all helpers' points takes each helper's value at its point. -/
theorem throughPts_eval {M : ℕ} (hM : Injective (helperPt : Fin M → Fq)) (v : Fin M → Fq) (c : Fin M) :
    (throughPts v).eval (helperPt c) = v c := by
  unfold throughPts
  rw [Polynomial.eval_finset_sum, Finset.sum_eq_single c]
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.prod_congr rfl fun b hb => inv_mul_cancel₀ (sub_ne_zero.2 fun e => (Finset.mem_erase.1 hb).1 (hM e).symm)]
    simp
  · intro a _ hac
    have : (∏ b ∈ univ.erase a, (X - C (helperPt b))).eval (helperPt c) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hac, Finset.mem_univ c⟩) (by simp)
    rw [Polynomial.eval_mul, this, mul_zero]
  · simp

/-- The polynomials of a list take each helper's entry at its point. -/
theorem polysOf_eval {M n : ℕ} (hM : Injective (helperPt : Fin M → Fq)) (Ls : Fin M → List Fq) {i : ℕ} (hi : i < n)
    (c : Fin M) : ((polysOf M n Ls).getD i 0).eval (helperPt c) = (Ls c).getD i 0 := by
  unfold polysOf
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  exact throughPts_eval hM _ c

theorem takesIn_mono {κ : ℕ} {V W : List (Input κ)} (h : V <+: W) : takesIn V ≤ takesIn W := by
  obtain ⟨U, rfl⟩ := h
  simp [takesIn, List.filter_append]

/-- What a process holds from a take it has made by the prefix `V` is what it holds at any longer view. -/
theorem Proc.held_prefix {κ : ℕ} (ω : Table p L) (x : Proc p κ) (d : Dealing p) {V W : List (Input κ)} (h : V <+: W) {k : ℕ}
    (hk : k < takesIn V) : x.held ω d V k = x.held ω d W k := by
  unfold Proc.held
  split
  · rw [if_pos hk, if_pos (lt_of_lt_of_le hk (takesIn_mono h))]
  · rfl

theorem throughPts_natDegree_lt {M : ℕ} (hM : 0 < M) (v : Fin M → Fq) : (throughPts v).natDegree < M := by
  unfold throughPts
  refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := M - 1) fun a _ => ?_) (by omega)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  have h1 : ∀ b ∈ (univ : Finset (Fin M)).erase a, (X - C (helperPt b)).natDegree ≤ 1 :=
    fun b _ => Polynomial.natDegree_X_sub_C_le _
  refine (Finset.sum_le_sum h1).trans ?_
  simp [Finset.card_erase_of_mem]

/-- A column that fits degree `d < M` at all helpers gives a list polynomial of degree at most `d`. -/
theorem throughPts_natDegree_le {M : ℕ} (hM : Injective (helperPt : Fin M → Fq)) {d : ℕ} (hd : d < M) {v : Fin M → Fq}
    (h : FitsOn univ d v) : (throughPts v).natDegree ≤ d := by
  obtain ⟨P, hP, hv⟩ := h
  have e : throughPts v = P := Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hM
    (fun c => by rw [throughPts_eval hM, hv c (mem_univ c)])
    (by rw [Fintype.card_fin]; exact max_lt (throughPts_natDegree_lt (by omega) v) (by omega))
  exact e ▸ hP

theorem Plan.map_map {κ : ℕ} {S S' S'' α β γ : Type} (f : S → S') (g : α → β) (f' : S' → S'') (g' : β → γ)
    (c : Plan κ S α) : (c.map f g).map f' g' = c.map (f' ∘ f) (g' ∘ g) := by
  induction c with
  | deal r n k ih => simp only [Plan.map, ih]
  | «show» v k ih =>
    simp only [Plan.map, ih, List.map_map]
    congr 1
    exact List.map_congr_left fun y _ => by simp [Show.map, List.map_map]
  | echo k ih => simp only [Plan.map, ih]
  | take k ih => simp only [Plan.map, ih]
  | list v k ih => simp only [Plan.map, ih, List.map_map]; rfl
  | coin t k ih => simp only [Plan.map, ih]
  | sealed v k ih => simp only [Plan.map, ih, List.map_map]; rfl
  | pass a => rfl
  | stop => rfl

theorem State.member_spec {s : State p L} {rid : Rid p} {b : Fin p.M} {y : Proc p p.κ} (h : s.member rid b = some y) :
    s.batches[(rid.nonces b).val]? = some y ∧ y.party = .inl b ∧ y.nonces = some rid.nonces ∧ y.run = rid.run ∧
      y.task = rid.task := by
  unfold State.member at h
  rcases hb : s.batches[(rid.nonces b).val]? with _ | y'
  · rw [hb] at h; cases h
  · rw [hb, Option.filter_some] at h
    split_ifs at h with hc
    obtain rfl := Option.some.inj h
    exact ⟨rfl, by simpa using hc⟩

section Sign
variable (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (rid : Rid p)

/-- What the truth of a signing batch needs of the state: for the batch `rid` and its honest member `x` of helper `j`, every echo of
`x`'s view was made by every honest member on a prefix of its view; each list that an honest member accepted was accepted by
`Opens` on its plan's values at that view; and every honest member holds `x`'s key. -/
structure SignFacts (x : Proc p p.κ) (j : Fin p.M) : Prop where
  mem : s.member rid j = some x
  echo : ∀ V, V ++ [.echoed] <+: x.view → ∀ b, b ∉ p.Ch → ∃ y ∈ s.member rid b, V <+: y.view
  lists : ∀ b y V ps, b ∉ p.Ch → s.member rid b = some y → V ++ [.listed ps] <+: y.view → ∃ v k Ls,
    y.signAt expandA ω V = .list v k ∧ Opens b v Ls ∧ ps = polysOf p.M v.length Ls
  key : ∀ b y, b ∉ p.Ch → s.member rid b = some y → y.pk = x.pk

variable {expandA ω s rid}

/-- The polynomial tapes of a signing batch: through the honest helpers' points. -/
def polyTapes (ω : Table p L) (s : State p L) (rid : Rid p) : (ℕ → Fq[X]) × (ℕ → Fq[X]) :=
  (fun i => honestPoly fun a => (signTapes ω s rid a).1 i, fun i => honestPoly fun a => (signTapes ω s rid a).2 i)

/-- Each honest member's plan at a prefix of its view with both takes is the plan on the polynomial tapes read at its point. -/
theorem SignFacts.plan (hK : Check.Natural) (hC : Circuit.Natural) (hp : p.Ok) {x : Proc p p.κ} {j : Fin p.M}
    (hf : SignFacts expandA ω s rid x j) {b : Fin p.M} {y : Proc p p.κ} (hb : b ∉ p.Ch) (hy : s.member rid b = some y)
    {V : List (Input p.κ)} (hV : V <+: y.view) (h2 : 2 ≤ takesIn V) :
    (y.signPlan expandA ω V).map id (fun _ => ()) = (signOn (lanePoly p.κ) rid.task (expandA x.pk.1) (polyTapes ω s rid).1
      (polyTapes ω s rid).2).map (evalAt (helperPt b)) fun _ => () := by
  obtain ⟨-, hpa, hn, -, ht⟩ := State.member_spec hy
  have key := hf.key b y hb hy
  have h0 : ∀ i, ((polyTapes ω s rid).1 i).eval (helperPt b) = (y.held ω (.inl (y.task, rid.nonces)) V 0).1 i := by
    intro i
    simp only [polyTapes]
    rw [honestPoly_eval hp _ hb, signTapes, hy, Option.map_some, Option.getD_some, ht,
      Proc.held_prefix ω y _ hV (by omega)]
  have h1 : ∀ i, ((polyTapes ω s rid).2 i).eval (helperPt b) = (y.held ω (.inl (y.task, rid.nonces)) V 1).1 i := by
    intro i
    simp only [polyTapes]
    rw [honestPoly_eval hp _ hb, signTapes, hy, Option.map_some, Option.getD_some, ht,
      Proc.held_prefix ω y _ hV (by omega)]
  rw [signPlan_eq_map hK hC expandA ω hpa hn V h0 h1, Plan.map_map, key]
  rw [ht]
  rfl

/-- A plan of a signing batch at a prefix with both takes is the plan at the longer view. -/
theorem Proc.signPlan_prefix (y : Proc p p.κ) {V W : List (Input p.κ)} (h : V <+: W) (h2 : 2 ≤ takesIn V) :
    y.signPlan expandA ω V = y.signPlan expandA ω W := by
  unfold Proc.signPlan
  split
  · rw [Proc.held_prefix ω y _ h (by omega : 0 < takesIn V), Proc.held_prefix ω y _ h (by omega : 1 < takesIn V)]
  · rfl

/-- A member's plan is a batch. -/
theorem Proc.signPlan_eq {y : Proc p p.κ} {b : Fin p.M} {ns : Fin p.M → Nonce p} (ha : y.party = .inl b)
    (hn : y.nonces = some ns) (V : List (Input p.κ)) :
    y.signPlan expandA ω V = batch p.toGeometry (pubAt b) (y.task.val * Circuit.size p.κ) (y.task.val * Circuit.shows p.κ)
      (y.held ω (.inl (y.task, ns)) V 0).1 (y.held ω (.inl (y.task, ns)) V 1).1
      (Circuit.groups (pubAt b) y.task.val (expandA y.pk.1) (y.held ω (.inl (y.task, ns)) V 0).1) := by
  simp only [Proc.signPlan, ha, hn]

/-- A prefix that ends before the last input of a longer view lies within the view without its last input. -/
theorem prefix_dropLast {κ : ℕ} {V W : List (Input κ)} {e e' : Input κ} (h : V ++ [e] <+: W ++ [e']) (he : e ≠ e') :
    V ++ [e] <+: W := by
  obtain ⟨U, hU⟩ := h
  rcases List.eq_nil_or_concat U with rfl | ⟨U', u, rfl⟩
  · simp only [List.append_nil] at hU
    exact absurd (List.singleton_inj.1 (List.append_inj' hU rfl).2) he
  · have h2 : (V ++ [e] ++ U') ++ [u] = W ++ [e'] := by simpa [List.concat_eq_append, List.append_assoc] using hU
    exact ⟨U', (List.append_inj' h2 rfl).1⟩

/-- A plan that reaches a pass at a view reached each prefix at a node that the next input fits. -/
theorem Plan.run_after_ne_stop {κ : ℕ} {S α : Type} {c : Plan κ S α} {V : List (Input κ)} {e : Input κ} {W : List (Input κ)}
    (h : V ++ [e] <+: W) (hp : (c.run W).Passed) : (c.run V).after e ≠ .stop := by
  intro hs
  obtain ⟨U, rfl⟩ := h
  have : c.run (V ++ [e] ++ U) = .stop := by
    rw [Plan.run, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change Plan.run ((c.run V).after e) U = .stop
    rw [hs]; exact Shape.run_stop U
  rw [this] at hp
  exact hp

/-- The run of a plan through one more input. -/
theorem Plan.run_concat {κ : ℕ} {S α : Type} (c : Plan κ S α) (V : List (Input κ)) (e : Input κ) :
    c.run (V ++ [e]) = (c.run V).after e := by
  simp [Plan.run, List.foldl_append]

/-- Lists of a passing helper's view are true at each honest member: accepted by `Opens`, and each column takes at the member's
point the value that its plan sends. -/
theorem SignFacts.lists_true {x : Proc p p.κ} {j : Fin p.M} (hf : SignFacts expandA ω s rid x j) (hp : p.Ok)
    {W' : List (Input p.κ)} (hW : W' ++ [.echoed] <+: x.view) {V : List (Input p.κ)} {ps : List Fq[X]}
    (hV : V ++ [.listed ps] <+: W') {b : Fin p.M} (hb : b ∉ p.Ch) :
    ∃ y ∈ s.member rid b, V ++ [.listed ps] <+: y.view ∧ ∃ v k Ls, y.signAt expandA ω V = .list v k ∧ Opens b v Ls ∧
      ps = polysOf p.M v.length Ls ∧ ∀ i < v.length, (ps.getD i 0).eval (helperPt b) = (v.getD i (0, 0)).1 := by
  obtain ⟨y, hy, hWy⟩ := hf.echo W' hW b hb
  obtain ⟨v, k, Ls, h1, h2, h3⟩ := hf.lists b y V ps hb hy (hV.trans hWy)
  refine ⟨y, hy, hV.trans hWy, v, k, Ls, h1, h2, h3, fun i hi => ?_⟩
  rw [h3, polysOf_eval hp.helperPt_injective Ls hi b, h2.2.1]
  simp [List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases v[i]? with _ | ⟨a, d⟩ <;> simp

/-- The polynomial plan of a batch with its tapes through the honest points. -/
abbrev polyPlan (expandA : Rho → Mat) (ω : Table p L) (s : State p L) (rid : Rid p) (x : Proc p p.κ) :=
  signOn (lanePoly p.κ) rid.task (expandA x.pk.1) (polyTapes ω s rid).1 (polyTapes ω s rid).2

/-- A member's list at a prefix of its view is the polynomial plan's list read at its point. -/
theorem SignFacts.member_list (hK : Check.Natural) (hC : Circuit.Natural) (hp : p.Ok) {x : Proc p p.κ} {j : Fin p.M}
    (hf : SignFacts expandA ω s rid x j) {b : Fin p.M} {y : Proc p p.κ} (hb : b ∉ p.Ch) (hy : s.member rid b = some y)
    {V : List (Input p.κ)} (hV : V <+: y.view) {v : List (Fq × ℕ)} {k : List Fq[X] → Plan p.κ Fq (Fin y.task.val → Circuit.Out p.κ Fq)}
    (hl : y.signAt expandA ω V = .list v k) :
    ∃ vP kP, (polyPlan expandA ω s rid x).run V = .list vP kP ∧ v = vP.map (Prod.map (evalAt (helperPt b)) id) := by
  obtain ⟨-, hpa, hn, -, -⟩ := State.member_spec hy
  have h2 : 2 ≤ takesIn V := by
    have := hl
    unfold Proc.signAt at this
    rw [Proc.signPlan_eq hpa hn] at this
    exact Shape.batch_list_takes _ _ _ _ _ _ _ this
  have e := congrArg (fun c => Plan.run c V) (hf.plan hK hC hp hb hy hV h2)
  simp only [Plan.run_map] at e
  unfold Proc.signAt at hl
  rw [hl] at e
  obtain ⟨vP, kP, h1, h2', -⟩ := Plan.map_eq_list e.symm
  refine ⟨vP, kP, h1, ?_⟩
  simpa [Plan.map] using h2'

/-- Two polynomials of degree below the count of honest helpers that agree at the honest helpers are one. -/
theorem eq_of_honest (hp : p.Ok) {P Q : Fq[X]} (hP : P.natDegree < #p.honest) (hQ : Q.natDegree < #p.honest)
    (h : ∀ a, a ∉ p.Ch → P.eval (helperPt a) = Q.eval (helperPt a)) : P = Q := by
  rw [← honestPoly_eval_self hp hP, ← honestPoly_eval_self hp hQ]
  exact honestPoly_congr h

/-- A list of a passing view, as accepted: its polynomials are the polynomial plan's values. -/
theorem SignFacts.list_eq (hK : Check.Natural) (hC : Circuit.Natural) (hp : p.Ok) {x : Proc p p.κ} {j : Fin p.M}
    (hf : SignFacts expandA ω s rid x j) (hj : j ∉ p.Ch) {W' : List (Input p.κ)} (hW : W' ++ [.echoed] <+: x.view)
    {V : List (Input p.κ)} {ps : List Fq[X]} (hV : V ++ [.listed ps] <+: W') :
    ∃ vP kP, (polyPlan expandA ω s rid x).run V = .list vP kP ∧ ps.length = vP.length ∧
      ∀ i < vP.length, ps.getD i 0 = (vP.getD i (0, 0)).1 := by
  obtain ⟨y, hy, -, v, k, Ls, hl, hO, hps, -⟩ := hf.lists_true hp hW hV hj
  obtain rfl : x = y := Option.some.inj (hf.mem.symm.trans hy)
  have hVx : V <+: x.view := (List.prefix_append V [.listed ps]).trans (hV.trans ((List.prefix_append _ _).trans hW))
  obtain ⟨vP, kP, hP, hv⟩ := hf.member_list hK hC hp hj hf.mem hVx hl
  have hlen : v.length = vP.length := by rw [hv, List.length_map]
  refine ⟨vP, kP, hP, by rw [hps, ← hlen]; simp [polysOf], fun i hi => ?_⟩
  obtain ⟨-, hpa, hn, -, -⟩ := State.member_spec hf.mem
  have hdeg : ∀ e ∈ v, e.2 = p.D₀ := by
    have := hl
    unfold Proc.signAt at this
    rw [Proc.signPlan_eq hpa hn] at this
    exact Shape.batch_list_degree _ _ _ _ _ _ _ this
  have hi' : i < v.length := by omega
  have hfit := hO.2.2 i hi'
  have hmem : v.getD i (0, 0) ∈ v := by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
  rw [hdeg _ hmem] at hfit
  have hDM : p.D₀ < p.M := by have := hp.1.2.2.1; omega
  have hpsi : ps.getD i 0 = throughPts (fun a => (Ls a).getD i 0) := by
    rw [hps, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi')]
    simp [polysOf]
  have hd1 : (ps.getD i 0).natDegree < #p.honest := by
    rw [hpsi]; exact lt_of_le_of_lt (throughPts_natDegree_le hp.helperPt_injective hDM hfit) hp.D₀_lt_honest
  have hκ : p.κ ≤ #p.honest := by have := hp.D₀_lt_honest; unfold Geometry.D₀ at this; omega
  have hd2 : (vP.getD i (0, 0)).1.natDegree < #p.honest :=
    signOn_list_low hK hC rid.task (expandA x.pk.1) _ _ hκ (by omega) (fun _ => honestPoly_natDegree_lt hp _)
      (fun _ => honestPoly_natDegree_lt hp _) V hP _ (by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _)
  refine eq_of_honest hp hd1 hd2 fun b hb => ?_
  obtain ⟨yb, hyb, hVb, vb, kb, Lsb, hlb, -, -, hev⟩ := hf.lists_true hp hW hV hb
  obtain ⟨vP', kP', hP', hvb⟩ := hf.member_list hK hC hp hb hyb ((List.prefix_append _ _).trans hVb) hlb
  rw [hP] at hP'
  simp only [Plan.list.injEq] at hP'
  obtain ⟨rfl, -⟩ := hP'
  have hib : i < vb.length := by rw [hvb, List.length_map]; exact hi
  rw [hev i hib, hvb, List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi]
  simp

/-- The lists of a passing view are true at every prefix before its last echo (`ListsTrue`). -/
theorem SignFacts.listsTrue (hp : p.Ok) {x : Proc p p.κ} {j : Fin p.M} (hf : SignFacts expandA ω s rid x j)
    {W' : List (Input p.κ)} (hW : W' ++ [.echoed] <+: x.view) {V₂ : List (Input p.κ)} (hV₂ : V₂ <+: W') :
    ListsTrue (fun b => (s.member rid b).map fun y V' => (y.signAt expandA ω V').map id fun _ => ()) V₂ := by
  intro V₀ ps hV₀ b hb f hf'
  obtain ⟨y, hy, -, v, k, Ls, hl', -, -, hev⟩ := hf.lists_true hp hW (hV₀.trans hV₂) hb
  dsimp only at hf'
  rw [Option.mem_def] at hy
  rw [hy, Option.mem_def, Option.map_some, Option.some.injEq] at hf'
  subst hf'
  refine ⟨v.map (Prod.map id id), fun ps' => (k ps').map id fun _ => (), by dsimp only; rw [hl']; rfl, fun i hi => ?_⟩
  simp only [Prod.map_id, List.map_id, List.map_id'] at hi ⊢
  exact hev i hi

/-- Each polynomial of a list of a passing view, as accepted, has degree at most `D₀`. -/
theorem SignFacts.list_deg (hp : p.Ok) {x : Proc p p.κ} {j : Fin p.M} (hf : SignFacts expandA ω s rid x j) (hj : j ∉ p.Ch)
    {W' : List (Input p.κ)} (hW : W' ++ [.echoed] <+: x.view) {V : List (Input p.κ)} {ps : List Fq[X]}
    (hV : V ++ [.listed ps] <+: W') {i : ℕ} (hi : i < ps.length) : (ps.getD i 0).natDegree ≤ p.D₀ := by
  obtain ⟨y, hy, -, v, k, Ls, hl, hO, hps, -⟩ := hf.lists_true hp hW hV hj
  obtain ⟨-, hpa, hn, -, -⟩ := State.member_spec hy
  have hdeg : ∀ e ∈ v, e.2 = p.D₀ := by
    have := hl
    unfold Proc.signAt at this
    rw [Proc.signPlan_eq hpa hn] at this
    exact Shape.batch_list_degree _ _ _ _ _ _ _ this
  have hi' : i < v.length := by rw [hps] at hi; simpa [polysOf] using hi
  have hfit := hO.2.2 i hi'
  have hmem : v.getD i (0, 0) ∈ v := by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
  rw [hdeg _ hmem] at hfit
  have hDM : p.D₀ < p.M := by have := hp.1.2.2.1; omega
  rw [hps, List.getD_eq_getElem _ _ (by simpa [polysOf] using hi')]
  simp only [polysOf, List.getElem_map, List.getElem_range]
  exact throughPts_natDegree_le hp.helperPt_injective hDM hfit

/-- The bad sets that `soundBad` chooses have `Check.Sound`'s property. -/
theorem soundBad_spec (hS : Check.Sound) (g : Geometry) (n nC : ℕ) (τ τ' : ℕ → Fin g.κ → Fq) {α : Type}
    (c : Circ g.κ (Fin g.κ → Fq) α) :
    (∀ V, #(soundBad g n nC τ τ' c V) ≤ ((batch g LinearMap.id n nC τ τ' c).run V).budget (showCount V)) ∧
    ∀ V a, (batch g LinearMap.id n nC τ τ' c).run V = .pass a →
      (∀ V₀ ps, V₀ ++ [.listed ps] <+: V → ((batch g LinearMap.id n nC τ τ' c).run V₀).ListTrue ps) →
      (∀ V₀ r, V₀ ++ [.coin r] <+: V → r ∉ soundBad g n nC τ τ' c V₀) →
      a = c.run.2 ∧ ∀ V₀ o, V₀ ++ [.shown o] <+: V → Input.echoed ∉ V₀ →
        ((batch g LinearMap.id n nC τ τ' c).run V₀).ShowTrue o :=
  Classical.epsilon_spec (hS g n nC τ τ' c)

/-- **A passed signing batch is true, but for luck.** -/
theorem SignFacts.batchTrue (hp : p.Ok) (hK : Check.Natural) (hC : Circuit.Natural) (hS : Check.Sound) {sl : Key.Slots L}
    {x : Proc p p.κ} {j : Fin p.M} (hf : SignFacts expandA ω s rid x j) (hj : j ∉ p.Ch)
    (hpass : (x.signAt expandA ω x.view).Passed) (hl : ¬ Lucky expandA sl ω s) :
    BatchTrue ω s rid (expandA x.pk.1) x.view := by
  obtain ⟨-, hpa, hn, -, ht⟩ := State.member_spec hf.mem
  have hx := Proc.signPlan_eq (expandA := expandA) (ω := ω) hpa hn x.view
  obtain ⟨outs, hout⟩ : ∃ outs, (x.signPlan expandA ω x.view).run x.view = .pass outs := by
    revert hpass; unfold Proc.signAt; cases (x.signPlan expandA ω x.view).run x.view <;> simp [Plan.Passed]
  have hout' := hout
  rw [hx] at hout'
  obtain ⟨W', hWW, -⟩ := Shape.batch_pass_echo _ _ _ _ _ _ _ hout'
  have hWe : W' ++ [.echoed] <+: x.view := by rw [hWW]
  obtain ⟨V₁, δ, ps, i, F, G, H, hW1, ⟨kd, hkd⟩, kl, hkl⟩ := Shape.batch_pass_degree _ _ _ _ _ _ _ hout'
  have h2V₁ : 2 ≤ takesIn V₁ := Shape.batch_coin_takes _ _ _ _ _ _ _ hkd
  have hV₁W : V₁ <+: x.view := by rw [hW1]; exact List.prefix_append _ _
  have h2W : 2 ≤ takesIn x.view := le_trans h2V₁ (takesIn_mono hV₁W)
  set P := polyPlan expandA ω s rid x with hPdef
  -- the polynomial plan passes
  obtain ⟨aP, hPW⟩ : ∃ aP, P.run x.view = .pass aP := by
    have e := congrArg (fun c => Plan.run c x.view) (hf.plan hK hC hp hj hf.mem List.prefix_rfl h2W)
    simp only [Plan.run_map, hout] at e
    obtain ⟨aP, h1, -⟩ := Plan.map_eq_pass (show (P.run x.view).map _ _ = _ from e.symm)
    exact ⟨aP, h1⟩
  -- the plan in the clear
  have hPc := signOn_toLanes hK hC hp rid.task (expandA x.pk.1) (polyTapes ω s rid).1 (polyTapes ω s rid).2
  have hPcrun : ∀ V, (signOn LinearMap.id rid.task (expandA x.pk.1) (toLanes p.κ ∘ (polyTapes ω s rid).1)
      (toLanes p.κ ∘ (polyTapes ω s rid).2)).run V = (P.run V).map (toLanes p.κ) fun o g => (o g).map (toLanes p.κ) := by
    intro V; rw [← hPc, Plan.run_map]
  have hPcrun' : ∀ V, (batch p.toGeometry LinearMap.id (rid.task.val * Circuit.size p.κ) (rid.task.val * Circuit.shows p.κ)
      (toLanes p.κ ∘ (polyTapes ω s rid).1) (toLanes p.κ ∘ (polyTapes ω s rid).2)
      (Circuit.groups LinearMap.id rid.task.val (expandA x.pk.1) (toLanes p.κ ∘ (polyTapes ω s rid).1))).run V =
      (P.run V).map (toLanes p.κ) fun o g => (o g).map (toLanes p.κ) := hPcrun
  have hPcW := hPcrun x.view
  rw [hPW] at hPcW
  have hsb := soundBad_spec hS p.toGeometry (rid.task.val * Circuit.size p.κ) (rid.task.val * Circuit.shows p.κ)
    (toLanes p.κ ∘ (polyTapes ω s rid).1) (toLanes p.κ ∘ (polyTapes ω s rid).2)
    (Circuit.groups LinearMap.id rid.task.val (expandA x.pk.1) (toLanes p.κ ∘ (polyTapes ω s rid).1))
  -- lists are true in the clear
  have hLT : ∀ V₀ ps', V₀ ++ [.listed ps'] <+: x.view → ((signOn LinearMap.id rid.task (expandA x.pk.1)
      (toLanes p.κ ∘ (polyTapes ω s rid).1) (toLanes p.κ ∘ (polyTapes ω s rid).2)).run V₀).ListTrue ps' := by
    intro V₀ ps' hV
    have hV' : V₀ ++ [.listed ps'] <+: W' := prefix_dropLast (hWW ▸ hV) (by simp)
    obtain ⟨vP, kP, hP, hlen, heq⟩ := hf.list_eq hK hC hp hj hWe hV'
    rw [hPcrun, hP]
    refine ⟨by simpa using hlen, fun i hi s' => ?_⟩
    simp only [List.length_map] at hi
    rw [heq i hi]
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, toLanes, List.getElem?_eq_getElem hi]
  -- no coin is bad
  have hCoin : ∀ V₂ r, V₂ ++ [.coin r] <+: x.view → r ∉ soundBad p.toGeometry (rid.task.val * Circuit.size p.κ)
      (rid.task.val * Circuit.shows p.κ) (toLanes p.κ ∘ (polyTapes ω s rid).1) (toLanes p.κ ∘ (polyTapes ω s rid).2)
      (Circuit.groups LinearMap.id rid.task.val (expandA x.pk.1) (toLanes p.κ ∘ (polyTapes ω s rid).1)) V₂ := by
    intro V₂ r hV hbad
    have hV' : V₂ ++ [.coin r] <+: W' := prefix_dropLast (hWW ▸ hV) (by simp)
    exact hl (Or.inl ⟨rid, j, x, V₂, r, hj, hf.mem, hV,
      hf.listsTrue hp hWe ((List.prefix_append _ _).trans hV'), Or.inl hbad⟩)
  obtain ⟨ha, hshows⟩ := hsb.2 x.view _ hPcW hLT hCoin
  refine ⟨fun V hV b hb => hf.echo V hV b hb, ?_, ?_, ?_⟩
  · intro u hu
    by_contra hdeg
    have hmis : ¬ FitsOn p.honest p.D₀ (fun b => (signTapes ω s rid b).1 u) := by
      rw [fitsOn_honest_iff hp hp.D₀_lt_honest]; exact hdeg
    have hW'eq : W' = V₁ ++ [.coin δ, .listed ps] := by
      rw [hWW] at hW1
      have : W' ++ [Input.echoed] = (V₁ ++ [.coin δ, .listed ps]) ++ [.echoed] := by rw [hW1]; simp
      exact (List.append_inj' this rfl).1
    have hlist' : V₁ ++ [.coin δ] ++ [.listed ps] <+: W' := by rw [hW'eq]; simp
    have hV₁W' : V₁ <+: W' := by rw [hW'eq]; exact List.prefix_append _ _
    -- the accepted list of the degree test has the test's 64 entries
    have h2c : 2 ≤ takesIn (V₁ ++ [.coin δ]) := le_trans h2V₁ (takesIn_mono (List.prefix_append _ _))
    have hxl : x.signAt expandA ω (V₁ ++ [.coin δ]) = (x.signPlan expandA ω x.view).run (V₁ ++ [.coin δ]) := by
      unfold Proc.signAt
      rw [Proc.signPlan_prefix (expandA := expandA) (ω := ω) x (W := x.view) (by rw [hW1]; simp) h2c]
    rw [hx, hkl] at hxl
    obtain ⟨y₀, hy₀, -, v₀, k₀, Ls₀, hl₀, -, hps₀, -⟩ := hf.lists_true hp hWe hlist' hj
    obtain rfl : x = y₀ := Option.some.inj (hf.mem.symm.trans hy₀)
    rw [hxl] at hl₀
    simp only [Plan.list.injEq] at hl₀
    obtain ⟨rfl, -⟩ := hl₀
    have hlen : ps.length = 64 := by rw [hps₀]; simp [polysOf]
    apply hl
    refine Or.inl ⟨rid, j, x, V₁, δ, hj, hf.mem, by rw [hW1]; simp, hf.listsTrue hp hWe hV₁W', Or.inr ⟨?_, ?_⟩⟩
    · refine ⟨kd, ?_⟩
      unfold Proc.signAt
      rw [Proc.signPlan_prefix (expandA := expandA) (ω := ω) x hV₁W h2V₁, hx, hkd]
    · unfold degreeBad
      rw [if_pos ⟨u, hu, hmis⟩]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i' hi'
      refine ⟨ps.getD (48 + i') 0, hf.list_deg hp hj hWe hlist' (by omega), fun a ha => ?_⟩
      have ha' : a ∉ p.Ch := Setup.mem_honest.1 ha
      obtain ⟨ya, hya, hpre, va, ka, Lsa, hla, -, -, heva⟩ := hf.lists_true hp hWe hlist' ha'
      obtain ⟨vP, kP, hP1, hva⟩ := hf.member_list hK hC hp ha' hya ((List.prefix_append _ _).trans hpre) hla
      obtain ⟨vP', kP', hP2, hvx⟩ := hf.member_list hK hC hp hj hf.mem
        ((List.prefix_append _ _).trans (hlist'.trans ((List.prefix_append _ _).trans hWe))) hxl
      rw [hP1] at hP2
      simp only [Plan.list.injEq] at hP2
      obtain ⟨rfl, -⟩ := hP2
      have h64 : vP.length = 64 := by
        have := congrArg List.length hvx
        simp at this
        omega
      have hva64 : va.length = 64 := by rw [hva, List.length_map, h64]
      have hat : sentAfter (fun b V' => ((s.member rid b).map fun y => (y.signAt expandA ω V').map id fun _ => ()).getD .stop)
          V₁ δ a = va.map (·.1) := by
        unfold sentAfter
        rw [Option.mem_def] at hya
        simp only [hya, Option.map_some, Option.getD_some, hla, Plan.map, List.map_map]
        rfl
      beta_reduce
      rw [hat, heva (48 + i') (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
  · intro V₀ o hV hne
    have hst := hshows V₀ o hV hne
    have hne' := Plan.run_after_ne_stop hV (c := signOn LinearMap.id rid.task (expandA x.pk.1)
      (toLanes p.κ ∘ (polyTapes ω s rid).1) (toLanes p.κ ∘ (polyTapes ω s rid).2)) (by rw [hPcW]; trivial)
    rw [hPcrun'] at hst
    rw [hPcrun] at hne'
    change ∃ v k, P.run V₀ = .show v k ∧ _
    cases hPV : P.run V₀ with
    | «show» vP kP =>
      refine ⟨vP, kP, rfl, ?_⟩
      rw [hPV] at hst
      simp only [Plan.map, Plan.ShowTrue] at hst
      rw [hst, List.map_map]
      exact List.map_congr_left fun y _ => Show.value_toLanes p.κ y
    | _ => rw [hPV] at hne'; simp [Plan.map, Plan.after] at hne'
  · change (signOn LinearMap.id rid.task (expandA x.pk.1) (toLanes p.κ ∘ (polyTapes ω s rid).1)
      (toLanes p.κ ∘ (polyTapes ω s rid).2)).run x.view =
        .pass (Circuit.groups LinearMap.id rid.task.val (expandA x.pk.1) (toLanes p.κ ∘ (polyTapes ω s rid).1)).run.2
    rw [hPcW]
    simp only [Plan.map]
    exact congrArg Plan.pass ha

/-- A joined batch process of an honest helper is that helper's member of its batch. -/
theorem Basic.member_self {sl : Key.Slots L} (hb : Basic expandA sl ω s) {x : Proc p p.κ} (hx : x ∈ s.batches) {j : Fin p.M}
    {ns : Fin p.M → Nonce p} (hpa : x.party = .inl j) (hn : x.nonces = some ns) :
    s.member ⟨x.run, x.task, ns⟩ j = some x := by
  obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨j', hj', -, -, hown, -⟩ := hb.batches n x hn'
  rw [hpa] at hj'
  obtain rfl := Sum.inl.inj hj'
  have : (ns j).val = n := hown ns hn
  unfold State.member
  simp only [this, hn', Option.filter_some, hpa, hn, and_self, decide_true, if_true]

/-- The facts that a signing batch's truth needs follow from `Basic` and from one key among the honest helpers of its run. -/
theorem Basic.signFacts {sl : Key.Slots L} (hb : Basic expandA sl ω s) {x : Proc p p.κ} (hx : x ∈ s.batches) {j : Fin p.M}
    {ns : Fin p.M → Nonce p} (hpa : x.party = .inl j) (hn : x.nonces = some ns)
    (hkey : ∀ b o, b ∉ p.Ch → helperKey expandA sl ω s b x.run = some o → (o.rho, o.t) = x.pk) :
    SignFacts expandA ω s ⟨x.run, x.task, ns⟩ x j := by
  refine ⟨hb.member_self hx hpa hn, fun V hV b hb' => ?_, fun b y V ps _ hy hV => hb.listed _ b y V ps hy hV,
    fun b y hb' hy => ?_⟩
  · have he := hb.echoed _ j x V (hb.member_self hx hpa hn) hV b hb'
    obtain ⟨-, y, hy, hVy, -⟩ := hb.said b _ he
    exact ⟨y, hy, hVy⟩
  · obtain ⟨hyb, hyp, -, hyr, -⟩ := State.member_spec hy
    obtain ⟨n, hn'⟩ : ∃ n, s.batches[n]? = some y := ⟨_, hyb⟩
    obtain ⟨j', hj', -, -, -, -, o, ho, hpk⟩ := hb.batches n y hn'
    rw [hyp] at hj'
    obtain rfl := Sum.inl.inj hj'
    rw [hyr] at ho
    rw [hpk, ← hkey b o hb' ho]
end Sign
end GyreHelped.Engine
