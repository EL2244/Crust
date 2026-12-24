import Gyre.Reshare.Proof.Needs
import Gyre.Reshare.Proof.Guard
/-! # A member's program is the program on sharings, read at its point -/
noncomputable section
namespace Gyre.Reshare
open Common Gyre.Circuit Classical Finset Polynomial
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header opensOf Valid Twin walk together)
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s : State p}

/-- Member j passed the test of each corrupt dealer of D, and the points that pass lie on the committee's degree. It reads no coins. -/
def Passed (sid : Sid p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (j : Party p) : Prop :=
  sid.1.com.Ok ∧ (∀ i, (sid.2 i).isSome → i ∈ sid.1.com.members) ∧ ∀ i ∈ D, ∃ k ∈ h i,
    k.points = none ∨ ∃ v ∈ k.points, j ∈ passing sid k v ∧ sid.1.com.OnDegree (passing sid k v) v
theorem rowPoly_at (ω : Coins p) {sid : Sid p} {D h j} (hj : Passed sid D h j) {i} (hi : i ∈ D) (t) :
    (rowPoly ω sid h i t).natDegree ≤ sid.1.com.f ∧ (rowPoly ω sid h i t).eval (sid.1.com.point j) = pointsOf ω sid h i j t := by
  obtain ⟨k, hk, hv⟩ := hj.2.2 i hi
  have hk : h i = some k := hk
  rcases hv with hv | ⟨v, hv, hpass, hγ⟩
  · simp only [rowPoly, pointsOf, hk, hv, Option.bind_some, Option.map_none]
    exact ⟨n_degree (n_cut_trim _ _ _ _), n_eval _ _ _⟩
  · have hv : k.points = some v := hv
    have := n_deal ω hj.1 hj.2.1 hk hv hγ t
    refine ⟨this.1, ?_⟩
    rw [this.2 j hpass]
    simp only [pointsOf, hk, hv, Option.bind_some]
theorem tapePoly_at (ω : Coins p) {sid : Sid p} {D h j} (hj : Passed sid D h j) (x : ℕ) :
    (tapePoly ω sid D h x).natDegree ≤ sid.1.com.f ∧
      (tapePoly ω sid D h x).eval (sid.1.com.point j) = tape sid.1.com D (fun i => pointsOf ω sid h i j) x := by
  have one : ∀ i ∈ D, ∀ y, (nth (rowPoly ω sid h i) y).natDegree ≤ sid.1.com.f ∧
      (nth (rowPoly ω sid h i) y).eval (sid.1.com.point j) = nth (pointsOf ω sid h i j) y := by
    intro i hi y
    unfold nth
    split
    · exact rowPoly_at ω hj hi _
    · simp
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans (one i hi _).1, ?_⟩
  simp only [tapePoly, tape, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun i hi => by rw [(one i hi _).2]
theorem run_at (G : Γ.Good) (n : ℕ) (K : Vec 5 Fq[X]) (τ : ℕ → Fq[X]) (kind : Kind p) (x : Fq) (V : View p) :
    (program Γ H E n (fun i => (K i).eval x) (fun y => (τ y).eval x) kind).run V =
      (((program Γ H E n K τ kind).run V).1.map (eval x), ((program Γ H E n K τ kind).run V).2) := by
  have := n_map (H := H) (E := E) G (aeval x : Fq[X] →ₐ[Fq] Fq) n K τ kind
  rw [coe_aeval_eq_eval] at this
  rw [← Plan.run_map, ← this]; rfl
/-- The core, for any coins, state and polynomials of the key. -/
theorem node_eq (G : Γ.Good) (ω : Coins p) (s : State p) (sid : Sid p) {D h j} (hj : Passed sid D h j) (K : Vec 5 Fq[X])
    (hK : ∀ i, (K i).natDegree ≤ sid.1.com.f)
    (hs : (sid.1.name.bind (s.stored j)).getD 0 = fun i => (K i).eval (sid.1.com.point j)) (V : View p) :
    let c := (program Γ H E (size sid D) K (tapePoly ω sid D h) sid.1.kind).run V
    node Γ H E ω s sid j (.dealt D h :: V) = (c.1.map (eval (sid.1.com.point j)), c.2) ∧ c.1.Low sid.1.com.f := by
  refine ⟨?_, (n_low G _ _ K _ hK (fun x => (tapePoly_at ω hj x).1) _).run V⟩
  have e₁ : (tape sid.1.com D fun i => pointsOf ω sid h i j) = fun x => (tapePoly ω sid D h x).eval (sid.1.com.point j) :=
    funext fun x => (tapePoly_at ω hj x).2.symm
  simp only [node]
  rw [hs, e₁, run_at G]
theorem member_spec {sid : Sid p} {j : Party p} {x : Proc p} (h : s.member sid j = some x) :
    ∃ n, sid.2 j = some n ∧ s.procs[n]? = some x ∧ x.party = j ∧ x.task = sid.1 ∧ x.members = some sid.2 := by
  simp only [State.member, Option.filter_eq_some_iff, Option.bind_eq_some_iff, decide_eq_true_eq] at h
  obtain ⟨⟨n, hn, hx⟩, h⟩ := h
  exact ⟨n, hn, hx, h⟩
theorem Basic.listed (B : Basic Γ H E ω s) {sid : Sid p} {j x} (hx : s.member sid j = some x) :
    sid.1.Ok ∧ (∀ i, (sid.2 i).isSome → i ∈ sid.1.com.members) ∧ #{i | (sid.2 i).isSome} ≤ sid.1.com.T + sid.1.com.f ∧
      j ∉ p.C ∧ j ∈ sid.1.com.members := by
  obtain ⟨n, -, hn, hj, ht, hM⟩ := member_spec hx
  obtain ⟨a, -, b, c, -, d⟩ := B.honest n x hn
  obtain ⟨-, -, e, -, f, -⟩ := d _ hM
  rw [ht] at b c e f
  exact ⟨b, e, f, hj ▸ a, hj ▸ c⟩
theorem Basic.passed (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid : Sid p} (fit : sid.1.com.Fit) {j x D h V}
    (hx : s.member sid j = some x) (hV : x.view = .dealt D h :: V) : Passed sid D h j := by
  obtain ⟨n, -, hn, -, ht, hM⟩ := member_spec hx
  obtain ⟨D', h', V', e₁, -, -, htest⟩ := B.tested sid j x hx (by simp [hV])
  rw [hV] at e₁
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D = D' ∧ h = h') ∧ V = V' := by simpa using e₁
  refine ⟨(B.listed hx).1.1, (B.listed hx).2.1, fun i hi => ?_⟩
  have := htest i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, hc⟩ := this
  refine ⟨k, hk, ?_⟩
  split at hc
  · obtain ⟨hcut, v, hv, hp⟩ := hc
    refine .inr ⟨v, hv, hp, by_contra fun off => hL ⟨x, List.mem_of_getElem? hn, ht ▸ fit, _, hM, D, h, V, hV,
      .inl ⟨i, k, hk, v, hv, ?_, by rw [ht]; exact off⟩⟩⟩
    rw [ht]
    exact by_contra fun hb => off (onDegree_of_not_bad (B.listed hx).1.1 (B.listed hx).2.1 hcut hb)
  · exact .inl (by rw [hc.2]; rfl)
theorem head_eq {x : Proc p} {V : View p} {D h W} (hx : x.view = .dealt D h :: W) (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    ∃ U, V = .dealt D h :: U := by
  cases V with
  | nil => exact (h₀ rfl).elim
  | cons e U => rw [hx] at hV; exact ⟨U, by simpa using hV⟩
theorem stored_mem {j name v} (h : s.stored j name = some v) : (j, name, v) ∈ s.disk := by
  simp only [State.stored, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b, c⟩, hf, rfl⟩ := h
  have := List.find?_some hf
  simp only [decide_eq_true_eq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact List.mem_of_find?_eq_some hf
theorem mem_stored {j name v} (h : (j, name, v) ∈ s.disk) : (s.stored j name).isSome := by
  simp only [State.stored, Option.isSome_map, List.find?_isSome]
  exact ⟨_, h, by simp⟩
theorem stored_map (s : State p) (g : Party p → Name p → Vec 5 Fq → Vec 5 Fq) (j : Party p) (name : Name p) :
    ({ s with disk := s.disk.map fun x => (x.1, x.2.1, g x.1 x.2.1 x.2.2) } : State p).stored j name =
      (s.stored j name).map (g j name) := by
  simp only [State.stored, List.find?_map, Option.map_map]
  cases h : s.disk.find? (fun x => decide (x.1 = j ∧ x.2.1 = name)) with
  | none =>
    have : s.disk.find? ((fun x : Party p × Name p × Vec 5 Fq => decide (x.1 = j ∧ x.2.1 = name)) ∘
      fun x => (x.1, x.2.1, g x.1 x.2.1 x.2.2)) = none := h
    rw [this]; rfl
  | some x =>
    have : s.disk.find? ((fun x : Party p × Name p × Vec 5 Fq => decide (x.1 = j ∧ x.2.1 = name)) ∘
      fun x => (x.1, x.2.1, g x.1 x.2.1 x.2.2)) = some x := h
    rw [this]
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simp [this.1, this.2]

/-! ## Skeletons -/
def bare (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (sid : Sid p) (D : Finset (Party p)) : Plan PUnit :=
  program Γ H E (size sid D) 0 0 sid.1.kind
theorem guarded_bare (sid : Sid p) (D) : Guarded (bare Γ H E sid D) := guarded_program ..
theorem skeleton_dealt (sid : Sid p) (D h) (V : View p) : skeleton Γ H E sid (.dealt D h :: V) = (bare Γ H E sid D).run V := rfl
theorem bare_run (G : Γ.Good) {S : Type} [CommRing S] [Algebra Fq S] (sid : Sid p) (D) (s1 : Vec 5 S) (τ : ℕ → S) (V : View p) :
    (bare Γ H E sid D).run V = (((program Γ H E (size sid D) s1 τ sid.1.kind).run V).1.map fun _ => PUnit.unit,
      ((program Γ H E (size sid D) s1 τ sid.1.kind).run V).2) := by
  rw [← Plan.run_map]
  exact congrArg (·.run V) (n_map (H := H) (E := E) G (Engine.forget S) (size sid D) s1 τ sid.1.kind)
theorem skeleton_bare (G : Γ.Good) (ω : Coins p) (sid : Sid p) (V : View p) : skeleton Γ H E sid V =
    ((sharing Γ H E ω sid V).1.map fun _ => PUnit.unit, (sharing Γ H E ω sid V).2) := by
  cases V with
  | nil => rfl
  | cons e V => cases e <;> first | rfl | exact bare_run G ..
theorem skeleton_at (G : Γ.Good) (ω : Coins p) (s : State p) (sid : Sid p) (j) (V : View p) : skeleton Γ H E sid V =
    ((node Γ H E ω s sid j V).1.map fun _ => PUnit.unit, (node Γ H E ω s sid j V).2) := by
  cases V with
  | nil => rfl
  | cons e V => cases e <;> first | rfl | exact bare_run G ..
theorem clear_eq (G : Γ.Good) (ω : Coins p) (sid : Sid p) (D h) (V : View p) :
    (clear Γ H E ω sid D h fun i => (sid.1.name.elim 0 (keyPoly Γ H E ω) i).eval 0).run V =
    ((sharing Γ H E ω sid (.dealt D h :: V)).1.map (eval 0), (sharing Γ H E ω sid (.dealt D h :: V)).2) :=
  run_at G _ _ _ _ 0 V
theorem kind_eq (G : Γ.Good) (ω : Coins p) (sid : Sid p) (V : View p) :
    (skeleton Γ H E sid V).1.front.1 = (sharing Γ H E ω sid V).1.front.1 := by
  rw [skeleton_bare G ω, Plan.front_map]
theorem ne_nil_of_kind {sid : Sid p} {V : View p} (h : (skeleton Γ H E sid V).1.front.1 ≠ 8) : ∃ D h W, V = .dealt D h :: W := by
  cases V with
  | nil => exact (h rfl).elim
  | cons e V => cases e <;> first | exact (h rfl).elim | exact ⟨_, _, _, rfl⟩
theorem head_of_prefix {V W : View p} (h : V <+: W) (h₀ : V ≠ []) : V.head? = W.head? := by
  obtain ⟨U, rfl⟩ := h
  cases V <;> simp_all
end Gyre.Reshare
