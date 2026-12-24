import Gyre.Engine.Witness.Mixed
/-! # Control: without the test of `Σ`, honest members release shares that fit no polynomial -/
noncomputable section
namespace Gyre.Engine.Witness
open Common Gyre.Circuit Classical Finset Polynomial
variable {p : Setup} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- A batch with no attempt goes through one challenge, one round of sums, a second challenge and the echo to its ends. With the
second challenge 1, the first value of the ends is the value at place 2,912 of the tape. -/
theorem empty_batch {n : ℕ} (hn : 2944 ≤ n) (name : Name p) (s1 : Vec 5 Fq) (τ : ℕ → Fq) (o : List Fq) :
    let c := programIn gyre H E n s1 τ (.sign name 0 0)
    (∃ k, c.run ([] : View p) = (.coin k, false)) ∧ (∃ v k, c.run ([.coin 0] : View p) = (.sum v k, false) ∧ v.length = 32) ∧
    (∃ k, c.run ([.coin 0, .sums o] : View p) = (.coin k, false)) ∧
    (∃ k, c.run ([.coin 0, .sums o, .coin (.of 1)] : View p) = (.echo k, false)) ∧
    ∃ v k, c.run ([.coin 0, .sums o, .coin (.of 1), .echoed] : View p) = (.show (τ 2912 :: v) [] k, false) := by
  intro c
  have one : Ext.of (1 : Fq) ≠ 0 := fun x => by simpa [Ext.of] using congrFun x 0
  obtain ⟨K, X, Y, Z, e⟩ : ∃ (K : Plan Fq) (X Y : Ext Fq → ℕ → Ext Fq) (Z : Ext Fq → Ext Fq),
      c = .coin fun γ => lastFold τ K (X γ) (Y γ) (Z γ) := by
    simp only [c, programIn, if_pos hn, Nat.zero_min, sign_eq, batch, prepareAll, List.range_zero, List.map_nil,
      together_ended true _ (cs := []) (by simp), bySums, check, List.length_nil]
    rw [if_neg (by norm_num)]
    exact ⟨_, _, _, _, congrArg Plan.coin (funext fun γ => folds_last _ _ _ _ (.inr (by omega)) _ _ _ _)⟩
  rw [e]
  refine ⟨⟨_, rfl⟩, ⟨_, _, rfl, by simp⟩, ⟨_, rfl⟩, ?_, ?_⟩
  · simp only [Plan.run_cons, Plan.run_nil, Plan.after_eq, Plan.pre, Plan.settle, lastFold, fold, ends, if_neg one]
    exact ⟨_, rfl⟩
  · simp only [Plan.run_cons, Plan.run_nil, Plan.after_eq, Plan.pre, Plan.settle, lastFold, fold, ends, if_neg one]
    have := interpolate_node (n := 2) (j := 1) (by unfold q; omega) (by omega)
      fun j => if j + 2 * 0 = 0 then X 0 0 else Ext.read τ 2912
    rw [Nat.cast_one] at this
    rw [this, List.ofFn_succ]
    exact ⟨_, _, rfl⟩
/-- A test that leaves out the check of `Σ`. -/
def Lax (s s' : State p) : Prop := ∃ n x M D h, Acts s n x M ∧ x.halted = false ∧ x.view = [] ∧ x.party ∈ D ∧ p.T ≤ #D ∧
  (∀ i, if i ∈ D then (M i).isSome ∧ ∃ k ∈ h i, if i ∈ p.C then k.points.isSome = true else
    ∃ m ∈ M i, ∃ y ∈ s.procs[m]?, y.members = some M ∧ y.own = some k else h i = none) ∧ s' = s.next n x (.dealt D h)
/-- The event that `Fits` bounds. -/
def Misfit (s : State p) : Prop := ∃ sid V, ¬ ∃ P : List (Poly p), ∀ j v, (j, sid, .shares V v) ∈ s.said → v = P.map (·.at j)
/-- Twin: but for luck, the game never reaches this event. -/
theorem never_misfit (hp : p.Ok) {s} (h : Reached gyre H E ω s) (hL : ¬ Lucky gyre H E ω s) : ¬ Misfit s :=
  fun ⟨sid, V, no⟩ => no (shares_fit gyreGood hp h hL sid V)
variable (H E)
/-- Control: if members skip the check of `Σ`, a corrupt dealer gives one member a point off the polynomial, and the ends misfit. -/
theorem no_test : ∃ (ω : Coins four) (s : State four),
    Relation.ReflTransGen (fun s s' => Next gyre H E ω s s' ∨ Lax s s') ⟨[], [], [], [], []⟩ s ∧ Misfit s := by
  have hp := roomy_four
  obtain ⟨o, k, hk, ho⟩ := key_fits
  obtain ⟨c, hc⟩ := realize hp.ok.1 fun _ => low
  obtain ⟨ω, hω⟩ := two_batches hp c 0 {3}
  obtain ⟨s₀, name, l₀, n₀, -, -, -, kd⟩ := makes_key (H := H) (E := E) (ω := ω) hp ho (k := k) (by
    refine (congrArg (fun κ => (keyPrepare κ).run) (funext fun i => ?_)).trans hk
    exact hc ω _ _ (fun i hi => (hω i hi).1) _ (lt_of_lt_of_le (by have := i.2; omega) (hp.key _)))
  have h3 : (3 : Party four) ∉ honest four := by decide
  let v : Party four → Rows four Fq := fun j _ => if j = 0 then 1 else 0
  let Nx := fun s s' => Next gyre H E ω s s' ∨ Lax s s'
  obtain ⟨s₁, l₁, m₁, a₁⟩ := begin_with (Γ := gyre) (H := H) (E := E) (ω := ω) (s := s₀) (Nx := Nx) (fun _ _ h => .inl h) (.sign name 0 0)
    (c := 3) (by decide) v hp.quorum (by have := hp.procs; omega) (fun _ _ _ e i hi => by rw [((kd 0 0) _ _ _ e).2 i hi]; rfl)
    ((card_le_univ _).trans (by decide)) fun s' n y A h0 hv hj hf => .inr ⟨n, y, _, _, _, A, h0, hv, mem_insert_of_mem hj,
      hp.quorum.trans (card_le_card (subset_insert _ _)), fun i => by
      split
      · rename_i hi
        rcases mem_insert.1 hi with rfl | hi
        · exact ⟨by simp [listing, h3], _, if_pos rfl, by rw [if_pos (by decide)]; rfl⟩
        · exact ⟨by simp [listing, hi], (hf i hi).imp fun k x => ⟨x.1, x.2.1⟩⟩
      · rename_i hi
        rw [mem_insert, not_or] at hi
        exact (if_neg hi.1).trans (if_neg hi.2), rfl⟩
  rw [n₀] at a₁
  set M : Members four := listing #(honest four) {3}
  set h := headers ω (.sign name 0 0) M 3 v
  set D : Finset (Party four) := insert 3 (honest four)
  let pr (U : View four) (j : Party four) : Proc four := ⟨j, .sign name 0 0, some M, .dealt D h :: U, false, (whole ω (.sign name 0 0) M).own j⟩
  have hD : #D = 4 := by decide
  have hn : 2944 ≤ size (.sign name 0 0, M) D := by simp [size, rowsOf, hD]
  have nd (s : State four) (j) := fun U => node_dealt (Γ := gyre) (H := H) (E := E) ω s (.sign name 0 0, M) j D h U
  have fact (s : State four) (j) := empty_batch (H := H) (E := E) hn name (s.shareOf j (.sign name 0 0))
    (tape D fun i => pointsOf ω M h i j) (List.replicate 32 0)
  have move {s U} (e : Event four) (a : At M s (honest four) (pr U)) (st : ∀ s' j n, Mono gyre H E ω s s' → j ∈ honest four →
      Acts s' n (pr U j) M → Next gyre H E ω s' (s'.next n (pr U j) e)) :
      ∃ s', Relation.ReflTransGen Nx s s' ∧ Mono gyre H E ω s s' ∧ At M s' (honest four) (pr (U ++ [e])) := by
    obtain ⟨s', l, m, -, t, -⟩ := each_member (Nx := Nx) (Q := fun _ _ => True) (b := pr (U ++ [e])) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
      (fun s' j hj n m _ _ hn => ⟨_, .single (.inl (st s' j n m hj ⟨hn, rfl⟩)), mono_of (fun _ h => h) rfl (fun _ h => h) rfl, trivial, rfl⟩) a
    exact ⟨s', l, m, t⟩
  have say {s U} (y : Party four → Statement four → Prop) (a : At M s (honest four) (pr U)) (st : ∀ s' j n, j ∈ honest four →
      Acts s' n (pr U j) M → ∃ z, y j z ∧ Next gyre H E ω s' (s'.say j (.sign name 0 0, M) z)) :
      ∃ s', Relation.ReflTransGen Nx s s' ∧ At M s' (honest four) (pr U) ∧
        ∀ j ∈ honest four, ∃ z, y j z ∧ (j, (Task.sign name 0 0, M), z) ∈ s'.said := by
    obtain ⟨s', l, -, -, t, q⟩ := each_member (Γ := gyre) (H := H) (E := E) (ω := ω) (Nx := Nx)
      (Q := fun j s => ∃ z, y j z ∧ (j, (Task.sign name 0 0, M), z) ∈ s.said) (b := pr U) (fun _ => rfl)
      (fun _ _ _ m h => h.imp fun _ x => ⟨x.1, m.said x.2⟩) (fun s' j hj n m _ _ hn => by
        obtain ⟨z, hz, nx⟩ := st s' j n hj ⟨hn, rfl⟩
        exact ⟨_, .single (.inl nx), mono_of (List.subset_cons_self ..) rfl (fun _ h => h) rfl, ⟨z, hz, List.mem_cons_self ..⟩, set_same hn⟩) a
    exact ⟨s', l, t, q⟩
  obtain ⟨s₂, l₂, -, a₂⟩ := move (U := []) (.coin 0) a₁ fun s' j n _ _ A => by
    obtain ⟨x, e⟩ := (fact s' j).1; exact next_coin A rfl _ ((nd s' j _).trans e)
  obtain ⟨s₃, l₃, -, a₃⟩ := move (.sums (List.replicate 32 0)) a₂ fun s' j n _ _ A => by
    obtain ⟨x, y, e, hl⟩ := (fact s' j).2.1; exact next_sums A rfl _ ((nd s' j _).trans e) (by simp [hl])
  obtain ⟨s₄, l₄, -, a₄⟩ := move (.coin (.of 1)) a₃ fun s' j n _ _ A => by
    obtain ⟨x, e⟩ := (fact s' j).2.2.1; exact next_coin A rfl _ ((nd s' j _).trans e)
  obtain ⟨s₅, l₅, a₅, q₅⟩ := say (fun j z => z = .vouch (pr _ j).view) a₄ fun s' j n _ A => by
    obtain ⟨x, e⟩ := (fact s' j).2.2.2.1; exact ⟨_, rfl, next_vouch A rfl ((nd s' j _).trans e)⟩
  obtain ⟨s₆, l₆, -, a₆⟩ := move .echoed a₅ fun s' j n m hj A => by
    obtain ⟨x, e⟩ := (fact s' j).2.2.2.1
    have sd {i} (hi : i ∈ honest four) := (q₅ i hi).elim fun z x => m.said (x.1 ▸ x.2)
    exact next_pass A rfl ((nd s' j _).trans e) (sd hj) (hp.quorum.trans (card_le_card fun i hi =>
      mem_filter.2 ⟨mem_univ _, by simp [M, listing, hi], .inr (sd hi)⟩))
  obtain ⟨s₇, l₇, -, q₇⟩ := say (fun j z => ∃ u, z = .shares (pr _ j).view (tape D (fun i => pointsOf ω M h i j) 2912 :: u)) a₆
    fun s' j n _ A => by
      obtain ⟨u, x, e⟩ := (fact s' j).2.2.2.2
      exact ⟨_, ⟨u, rfl⟩, next_show A rfl ((nd s' j _).trans e)⟩
  refine ⟨ω, s₇, (Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ l₀).trans (l₁.trans (l₂.trans (l₃.trans (l₄.trans (l₅.trans (l₆.trans l₇)))))),
    (.sign name 0 0, M), (pr ([] ++ [.coin 0] ++ [.sums (List.replicate 32 0)] ++ [.coin (.of 1)] ++ [.echoed]) 0).view, ?_⟩
  rintro ⟨P, hP⟩
  have val (j : Party four) : tape D (fun i => pointsOf ω M h i j) 2912 = if j = 0 then point (3 : Party four) ^ (2912 % (#D - four.f)) else 0 := by
    rw [tape, sum_insert h3, sum_eq_zero fun i hi => ?_, add_zero, nth_lt _ (by rw [hD]; decide)]
    · simp only [pointsOf, h, headers, if_true, crooked, Option.bind_some, v]; split <;> simp
    · have hi3 : i ≠ 3 := fun e => h3 (e ▸ hi)
      rw [nth_lt _ (by rw [hD]; decide)]
      simp only [pointsOf, h, headers, if_neg hi3, whole, if_pos hi, header, Option.bind_some, (hω i hi).2, M, trim]
      split <;> simp [Poly.at]
  have at' {j} (hj : j ∈ honest four) : ∃ c ∈ P.head?, c.at j = tape D (fun i => pointsOf ω M h i j) 2912 := by
    obtain ⟨z, ⟨u, rfl⟩, x⟩ := q₇ j hj
    have := hP j _ x
    cases P with
    | nil => cases this
    | cons c P => exact ⟨c, rfl, (List.cons.inj this).1.symm⟩
  obtain ⟨c₀, e₀, f₀⟩ := at' (j := 0) (by decide)
  obtain ⟨c₁, e₁, f₁⟩ := at' (j := 1) (by decide)
  obtain ⟨c₂, e₂, f₂⟩ := at' (j := 2) (by decide)
  obtain rfl : c₀ = c₁ := Option.some.inj ((Option.mem_def.1 e₀).symm.trans e₁)
  obtain rfl : c₀ = c₂ := Option.some.inj ((Option.mem_def.1 e₀).symm.trans e₂)
  rw [val, if_pos rfl] at f₀
  rw [val, if_neg (by decide)] at f₁ f₂
  simp only [Poly.at, Fin.sum_univ_succ, Fin.sum_univ_zero, point] at f₀ f₁ f₂
  refine pow_ne_zero _ (point_ne_zero hp.ok.1 3) (f₀.symm.trans ?_)
  simp at f₁ f₂ ⊢
  linear_combination 2 * f₁ - f₂
end Gyre.Engine.Witness
