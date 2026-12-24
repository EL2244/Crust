import Gyre.Engine.Proof.Basic
import Gyre.Engine.Proof.Deal
import Gyre.Engine.Proof.Run
/-! # A member's program is the program on sharings, read at its point -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {Γ : Suite} (H : Bytes → Out) (E : Rho → Mat)

/-- Member `j` passed the test of each corrupt dealer of `D` at a value of `γ` that is not bad. It reads no coins. -/
def Passed (M : Members p) (D : Finset (Party p)) (h : Party p → Option (Header p)) (j : Party p) : Prop :=
  #{i | (M i).isSome} ≤ p.T + p.f ∧ ∀ i ∈ D, ∃ k ∈ h i,
    k.points = none ∨ ∃ v ∈ k.points, j ∈ passing M k v ∧ (k.gamma ∉ badDeal M v ∨ Fit (passing M k v) v)

theorem Poly.natDegree_poly (c : Poly p) : c.poly.natDegree ≤ p.f := by
  unfold Poly.poly
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 k.2)

theorem rowPoly_at (hp : p.Ok) (ω : Coins p) {M D h j} (hj : Passed (p := p) M D h j) {i} (hi : i ∈ D) (t) :
    (rowPoly ω M h i t).natDegree ≤ p.f ∧ (rowPoly ω M h i t).eval (point j) = pointsOf ω M h i j t := by
  obtain ⟨k, hk, hv⟩ := hj.2 i hi
  have hk : h i = some k := hk
  rcases hv with hv | ⟨v, hv, hpass, hγ⟩
  · simp only [rowPoly, pointsOf, hk, hv, Option.bind_some]
    exact ⟨Poly.natDegree_poly _, Poly.eval_poly _ _⟩
  · have hv : k.points = some v := hv
    have : (rowPoly ω M h i t).natDegree ≤ p.f ∧ ∀ j ∈ passing M k v, (rowPoly ω M h i t).eval (point j) = v j t := by
      rcases hγ with hγ | hγ
      · exact (dealSound p hp).2 ω M h i k v hk hv hj.1 hγ t
      · simp only [rowPoly, hk, hv]
        exact interpolate_meets hp.1 _ (v · t) (hγ t)
    refine ⟨this.1, ?_⟩
    rw [this.2 j hpass]
    simp only [pointsOf, hk, hv, Option.bind_some]

theorem tapePoly_at (hp : p.Ok) (ω : Coins p) {M D h j} (hj : Passed (p := p) M D h j) (x : ℕ) :
    (tapePoly ω M D h x).natDegree ≤ p.f ∧ (tapePoly ω M D h x).eval (point j) = tape D (fun i => pointsOf ω M h i j) x := by
  have one : ∀ i ∈ D, ∀ y, (nth (rowPoly ω M h i) y).natDegree ≤ p.f ∧
      (nth (rowPoly ω M h i) y).eval (point j) = nth (pointsOf ω M h i j) y := by
    intro i hi y
    unfold nth
    split
    · exact rowPoly_at hp ω hj hi _
    · simp
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans (one i hi _).1, ?_⟩
  simp only [tapePoly, tape, eval_finsetSum, eval_mul, eval_C]
  exact sum_congr rfl fun i hi => by rw [(one i hi _).2]

theorem Plan.Low.after {f : ℕ} {c : Plan Fq[X]} (h : c.Low f) (e : Event p) : (c.after e).1.Low f := by
  have : (c.pre e).Low f := by
    cases c <;> cases e <;> first | exact True.intro | exact h.2 _ | exact h _ | exact h | exact h.2
  rw [Plan.after_eq]
  cases hc : c.pre e <;> rw [hc] at this <;> exact this
theorem Plan.Low.run {f : ℕ} {c : Plan Fq[X]} (h : c.Low f) (V : View p) : (c.run V).1.Low f := by
  induction V generalizing c with
  | nil => exact h
  | cons e V ih => rw [Plan.run_cons]; exact ih (h.after e)

/-- The stored share that a member reads for its task. -/
def State.shareOf (s : State p) (j : Party p) : Task p → Vec 5 Fq | .sign name .. => (s.stored j name).getD 0 | _ => 0
theorem node_dealt (ω : Coins p) (s : State p) (sid : Sid p) (j D h) (V : View p) : node Γ H E ω s sid j (.dealt D h :: V) =
    (programIn Γ H E (size sid D) (s.shareOf j sid.1) (tape D fun i => pointsOf ω sid.2 h i j) sid.1).run V := by
  obtain ⟨task, M⟩ := sid
  cases task <;> rfl
/-- The core, for any coins, state and polynomials of the key. -/
theorem node_eq (hN : Natural) (G : Γ.Good) (hp : p.Ok) (ω : Coins p) (s : State p) (sid : Sid p) {D h j}
    (hj : Passed sid.2 D h j) (K : Vec 5 Fq[X]) (hK : ∀ i, (K i).natDegree ≤ p.f)
    (hs : s.shareOf j sid.1 = fun i => (K i).eval (point j)) (V : View p) :
    let c := (programIn Γ H E (size sid D) K (tapePoly ω sid.2 D h) sid.1).run V
    node Γ H E ω s sid j (.dealt D h :: V) = (c.1.map (eval (point j)), c.2) ∧ c.1.Low p.f := by
  obtain ⟨h₁, h₂, -⟩ := hN p Γ G H E (size sid D) sid.1
  refine ⟨?_, (h₂ p.f K _ hK fun x => (tapePoly_at hp ω hj x).1).run V⟩
  have := h₁ Fq[X] Fq (aeval (point j)) K (tapePoly ω sid.2 D h)
  rw [coe_aeval_eq_eval] at this
  have e₁ : (tape D fun i => pointsOf ω sid.2 h i j) = eval (point j) ∘ tapePoly ω sid.2 D h :=
    funext fun x => (tapePoly_at hp ω hj x).2.symm
  rw [node_dealt, hs, e₁, ← Plan.run_map, ← this]
  rfl

theorem member_spec {s : State p} {sid : Sid p} {j : Party p} {x : Proc p} (h : s.member sid j = some x) :
    ∃ n, sid.2 j = some n ∧ s.procs[n]? = some x ∧ x.party = j ∧ x.task = sid.1 ∧ x.members = some sid.2 := by
  simp only [State.member, Option.filter_eq_some_iff, Option.bind_eq_some_iff, decide_eq_true_eq] at h
  obtain ⟨⟨n, hn, hx⟩, h⟩ := h
  exact ⟨n, hn, hx, h⟩

variable {H E} {ω : Coins p} {s : State p}
theorem Basic.passed (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid j x D h V} (hx : s.member sid j = some x)
    (hV : x.view = .dealt D h :: V) : Passed sid.2 D h j := by
  obtain ⟨n, -, hn, -, -, hM⟩ := member_spec hx
  obtain ⟨D', h', V', e₁, -, -, ht⟩ := B.tested sid j x hx (by simp [hV])
  rw [hV] at e₁
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (D = D' ∧ h = h') ∧ V = V' := by simpa using e₁
  refine ⟨((B.honest n x hn).2.2.2 _ hM).2.2.2.1, fun i hi => ?_⟩
  have := ht i
  rw [if_pos hi] at this
  obtain ⟨-, k, hk, hc⟩ := this
  refine ⟨k, hk, ?_⟩
  split at hc
  · obtain ⟨v, hv, hp⟩ := hc
    exact .inr ⟨v, hv, hp, or_iff_not_imp_right.2 fun hf hb =>
      hL ⟨x, List.mem_of_getElem? hn, _, hM, D, h, V, hV, .inl ⟨i, k, hk, v, hv, hb, hf⟩⟩⟩
  · exact .inl (by rw [hc.2]; rfl)

theorem head_eq {x : Proc p} {V : View p} {D h W} (hx : x.view = .dealt D h :: W) (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    ∃ U, V = .dealt D h :: U := by
  cases V with
  | nil => exact (h₀ rfl).elim
  | cons e U => rw [hx] at hV; exact ⟨U, by simpa using hV⟩

theorem stored_mem {s : State p} {j name v} (h : s.stored j name = some v) : (j, name, v) ∈ s.disk := by
  simp only [State.stored, Option.map_eq_some_iff] at h
  obtain ⟨⟨a, b, c⟩, hf, rfl⟩ := h
  have := List.find?_some hf
  simp only [decide_eq_true_eq] at this
  obtain ⟨rfl, rfl⟩ := this
  exact List.mem_of_find?_eq_some hf

/-- The polynomials of a stored key have degree at most `f`, on any coins, and the key generation's program stores them. -/
theorem Basic.keyPoly_spec (hN : Natural) (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {j name v}
    (hd : (j, name, v) ∈ s.disk) (ω' : Coins p) : (∀ i, (keyPoly Γ H E ω' name i).natDegree ≤ p.f) ∧
      (sharing Γ H E ω' (.keygen, name.members) name.view).1 = .store name.rho name.t (keyPoly Γ H E ω' name) ∧
      (ω' = ω → v = fun i => (keyPoly Γ H E ω' name i).eval (point j)) := by
  obtain ⟨-, x, hx, hv, hn⟩ := B.stored j name v hd
  have hne : x.view ≠ [] := by
    intro h; rw [← hv, h] at hn; cases hn
  obtain ⟨D, h, V, e₁, -⟩ := B.tested _ j x hx hne
  have hj := B.passed hL hx e₁
  rw [hv] at e₁
  have c₁ := node_eq H E hN G hp ω s (.keygen, name.members) hj 0 (by simp) (by funext; simp [State.shareOf]) V
  have c₂ := node_eq H E hN G hp ω' s (.keygen, name.members) hj 0 (by simp) (by funext; simp [State.shareOf]) V
  obtain ⟨h₁, -, -⟩ := hN p Γ G H E (size (.keygen, name.members) D) .keygen
  let φ : Fq[X] →ₐ[Fq] PUnit := default
  have sk (ω : Coins p) : (programIn (S := PUnit) Γ H E (size (.keygen, name.members) D) 0 0 (.keygen : Task p)).run V =
      (((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).1.map φ,
        ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).2) := by
    rw [← Plan.run_map, ← h₁]; rfl
  rw [e₁, c₁.1] at hn
  have e₂ := (congrArg Prod.fst (sk ω)).symm.trans (congrArg Prod.fst (sk ω'))
  simp only [keyPoly, sharing, Task.keyPoly, e₁]
  dsimp only at hn c₁ c₂ e₂
  have low := c₂.2
  generalize hc : ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω name.members D h) (.keygen : Task p)).run V).1 = c at hn e₂
  generalize hc' : ((programIn Γ H E (size (.keygen, name.members) D) 0 (tapePoly ω' name.members D h) (.keygen : Task p)).run V).1 = c'
    at low e₂
  cases c <;> simp only [Plan.map, reduceCtorEq] at hn
  cases c' <;> simp only [Plan.map, reduceCtorEq] at e₂
  injection hn with a₁ a₂ a₃
  injection e₂ with b₁ b₂ b₃
  refine ⟨low, by rw [← b₁, ← b₂, a₁, a₂], ?_⟩
  rintro rfl
  rw [hc] at hc'
  injection hc' with _ _ d₃
  rw [← a₃, d₃]; rfl

theorem stored_map (s : State p) (g : Party p → Name p → Vec 5 Fq) (j : Party p) (name : Name p) :
    ({ s with disk := s.disk.map fun x => (x.1, x.2.1, g x.1 x.2.1) } : State p).stored j name =
      (s.stored j name).map fun _ => g j name := by
  simp only [State.stored, List.find?_map, Option.map_map]
  cases h : s.disk.find? (fun x => decide (x.1 = j ∧ x.2.1 = name)) with
  | none =>
    have : s.disk.find? ((fun x : Party p × Name p × Vec 5 Fq => decide (x.1 = j ∧ x.2.1 = name)) ∘
      fun x => (x.1, x.2.1, g x.1 x.2.1)) = none := h
    rw [this]; rfl
  | some x =>
    have : s.disk.find? ((fun x : Party p × Name p × Vec 5 Fq => decide (x.1 = j ∧ x.2.1 = name)) ∘
      fun x => (x.1, x.2.1, g x.1 x.2.1)) = some x := h
    rw [this]
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simp [this.1, this.2]

/-- For any coins `ω'` and any state whose share for the member's task is the point of the key's polynomials on `ω'`. -/
theorem Basic.onPoly' (hN : Natural) (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) (ω' : Coins p)
    (s' : State p) {sid j x} (hx : s.member sid j = some x)
    (hs : ∀ name w b v, sid.1 = .sign name w b → s.stored j name = some v →
      s'.stored j name = some fun i => (keyPoly Γ H E ω' name i).eval (point j))
    {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω' s' sid j V = ((sharing Γ H E ω' sid V).1.map (eval (point j)), (sharing Γ H E ω' sid V).2) ∧
    (sharing Γ H E ω' sid V).1.Low p.f := by
  have hne : x.view ≠ [] := by
    intro h; rw [h] at hV; cases V <;> simp_all
  obtain ⟨D, h, W, e₁, -⟩ := B.tested sid j x hx hne
  obtain ⟨U, rfl⟩ := head_eq e₁ h₀ hV
  obtain ⟨n, -, hn, hj, ht, -⟩ := member_spec hx
  obtain ⟨task, M⟩ := sid
  cases task with
  | keygen => exact node_eq H E hN G hp ω' s' _ (B.passed hL hx e₁) 0 (by simp) (by funext; simp [State.shareOf]) U
  | sign name w b =>
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (B.holds x (List.mem_of_getElem? hn) name w b ht)
    rw [hj] at hv
    exact node_eq H E hN G hp ω' s' _ (B.passed hL hx e₁) (keyPoly Γ H E ω' name)
      (B.keyPoly_spec hN G hp hL (stored_mem hv) ω').1 (by simp [State.shareOf, hs name w b v rfl hv]) U

theorem Basic.onPoly (hN : Natural) (G : Γ.Good) (hp : p.Ok) (B : Basic Γ H E ω s) (hL : ¬ Lucky Γ H E ω s) {sid j x}
    (hx : s.member sid j = some x) {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω s sid j V = ((sharing Γ H E ω sid V).1.map (eval (point j)), (sharing Γ H E ω sid V).2) ∧
    (sharing Γ H E ω sid V).1.Low p.f :=
  B.onPoly' hN G hp hL ω s hx (fun _ _ _ _ _ hv => by
    rw [hv, ((B.keyPoly_spec hN G hp hL (stored_mem hv) ω).2.2 rfl)]) h₀ hV

/-- The same in the middle game, on any coins. -/
theorem midOnPoly (hN : Natural) (hR : Reaches) (G : Γ.Good) (hp : p.Ok) {ω₁ : Coins p} (ω₂ : Coins p) {s s' : State p}
    (hs : Reached Γ H E ω₁ s) (hL : ¬ Lucky Γ H E ω₁ s)
    (hs' : s' = { s with disk := s.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (point x.1)) })
    {sid j x} (hx : s.member sid j = some x) {V : View p} (h₀ : V ≠ []) (hV : V.head? = x.view.head?) :
    node Γ H E ω₂ s' sid j V = ((sharing Γ H E ω₂ sid V).1.map (eval (point j)), (sharing Γ H E ω₂ sid V).2) ∧
    (sharing Γ H E ω₂ sid V).1.Low p.f :=
  ((hR p Γ G H E ω₁ hp).2 s hs).onPoly' hN G hp hL ω₂ s' hx (fun name _ _ v _ hv => by
    rw [hs', stored_map s (fun j name i => (keyPoly Γ H E ω₂ name i).eval (point j)), hv]; rfl) h₀ hV
end Gyre.Engine
