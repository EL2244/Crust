import NistP.Small.Net
/-! # Runs, one after the other, over one state -/
namespace NistP.Small
open Isa (W Calls Fn Stmt)
open NistP.SmallBase NistP.SmallBase.Trace
variable {p : ℕ} (X : Format p) (D : Ideal) (k : ℕ)

/-- The step leads from the state x to the state y, over units that mean their lanes; σ: its nodes. -/
def Step.Leads (a : Step) (x y : List W) (σ : ℕ → W) : Prop :=
  ∃ F z, (∀ i < k, z.getD i 0 = x.getD i 0) ∧ (∀ g args n, .app g args n ∈ a.f.body → Means X D (F.fn g) n (a.means g)) ∧
    y = (a.f.eval F z).drop 1 ∧ σ = a.f.nodes F.fn z

/-- ys are the states after the steps. -/
def Ran : List Step → List W → List (List W) → Prop
  | [], _, ys => ys = []
  | a :: r, x, ys => ∃ y t σ, ys = y :: t ∧ a.Leads X D k x y σ ∧ Ran r y t

/-- Each state holds its part of r in the groups that its step wants. -/
def ShowAll : List Step → List (List W) → List (List ℕ) → Prop
  | a :: l, y :: ys, r => Shows X y a.want (r.take a.want.length) ∧ ShowAll l ys (r.drop a.want.length)
  | _, _, _ => True

def RanWith (σ : ℕ → ℕ → W) : List Step → ℕ → List W → List (List W) → Prop
  | [], _, _, ys => ys = []
  | a :: r, j, x, ys => ∃ y t, ys = y :: t ∧ a.Leads X D k x y (σ j) ∧ RanWith σ r (j + 1) y t

variable {X D k}

theorem RanWith.congr {σ τ} : ∀ {l j x ys}, (∀ i, j ≤ i → τ i = σ i) → RanWith X D k σ l j x ys → RanWith X D k τ l j x ys
  | [], _, _, _, _, h => h
  | _ :: _, j, _, _, e, ⟨y, t, a, b, c⟩ => ⟨y, t, a, e j le_rfl ▸ b, c.congr fun i hi => e i (by omega)⟩

theorem Ran.with : ∀ {l x ys} (j : ℕ), Ran X D k l x ys → ∃ σ, RanWith X D k σ l j x ys
  | [], _, _, _, h => ⟨fun _ _ => 0, h⟩
  | _ :: _, _, _, j, ⟨y, t, σ, a, b, c⟩ => by
    obtain ⟨τ, h⟩ := c.with (j + 1)
    exact ⟨Function.update τ j σ, y, t, a, by simpa using b, h.congr fun i hi => Function.update_of_ne (by omega) ..⟩

variable [NeZero p] {A : Atoms} {ι : ℕ → List ℕ} {ρ : ℕ → ZMod p}

omit [NeZero p] in
theorem carried_holds {c : Arg} {v f} {y : List W} {σ : ℕ → W} (u : c.under k) (e : carried c v = some f) (h : c.Holds X y (valueOf D ι ρ v))
    (s : ∀ i < k, σ i = y.getD i 0) : f.Holds X D ι ρ σ := by
  have w {pos : List ℕ} (k : pos.all (· < k)) : (pos.map Isa.Atom.n).map (·.eval σ) = words y pos := by
    simp only [List.map_map, words]
    exact List.map_congr_left fun i hi => s i (by simpa using List.all_eq_true.1 k i hi)
  unfold carried at e
  split at e <;> cases e
  · simp only [Fact.Holds, w u]; exact h.1
  · simp only [Fact.Holds, w u]; exact h

theorem flow_sound (B : Basic D) (H : Agrees D ι ρ A) {tag carry σ} (u : ∀ c ∈ carry, c.under k) : ∀ {l : List Step} {j gs needs t x ys},
    flow A.look A.back X.le tag carry l j gs needs = some t → RanWith X D k σ l j x ys →
    (∀ a ∈ l, Isa.wfBody a.f.nIn a.f.body ∧ k ≤ a.f.nIn) → (∀ j' i, j' < j + l.length → ι (tag j' i) = [(σ j' i).toNat]) → Met D ι ρ t.1 →
    Met D ι ρ needs ∧ ((∀ τ : ℕ → W, (∀ i < k, τ i = x.getD i 0) → ∀ g ∈ gs, g.Holds X D ι ρ τ) → ShowAll X l ys (t.2.map (·.eval D ι ρ)))
  | [], _, _, _, _, _, _, e, _, _, _, N => by cases e; exact ⟨N, fun _ => trivial⟩
  | a :: l, j, gs, needs, t, x, _, e, ⟨y, ys, rfl, ⟨F, z, hz, M, hy, hσ⟩, rest⟩, W, R, N => by
    simp only [flow, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨s, es, e⟩ := e
    split at e
    · cases e
    rename_i vs ev
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨ds, ed, t', et, rfl⟩ := e
    have ih := flow_sound B H u et rest (fun b hb => W b (List.mem_cons_of_mem _ hb)) (fun j' i h => R j' i (by simp only [List.length_cons]; omega)) N
    have Rj : ∀ i, ι (tag j i) = [(σ j i).toNat] := fun i => R j i (by simp)
    have wf := W a List.mem_cons_self
    have bs := body_sound B Rj H es (hσ ▸ a.f.nodes_sat F z wf.1) M ih.1
    refine ⟨by simpa only [needs_adds] using bs.1, fun G => ?_⟩
    have ok := bs.2 (Net.Ok.adds (fun i g hg => by cases hg) (G _ fun i hi => by rw [hσ, a.f.nodes_in F z i (by omega), hz i hi]))
    have ey : Sees (σ j) (nodesOf (a.f.outs.drop 1)) y := by rw [hy, Fn.eval, ← List.map_drop, ← hσ]; exact sees_nodesOf _
    have len : ds.length = a.want.length := by rw [← (each_some ed).length_eq, ← (each_some ev).length_eq]
    refine ⟨⟨_, ok.args B Rj ey ev, ?_⟩, ?_⟩
    · rw [← asData_eval H ed, ← len, ← List.map_take, List.take_left']; rfl
    · rw [← len, ← List.map_drop, List.drop_left' rfl]
      refine ih.2 fun τ hτ g hg => ?_
      obtain ⟨c, hc, e⟩ := List.mem_filterMap.1 hg
      obtain ⟨v, e1, e2⟩ := Option.bind_eq_some_iff.1 e
      exact carried_holds (u c hc) e2 (ok.arg B Rj ey e1) hτ

/-- STATUS: `netCheck_sound` for runs that follow one another over one state: the states show what the expected tree gives. -/
theorem flowCheck_sound {base : ℕ} (B : Basic D) {given carry steps x ys free} {E : Expected} (N : E.Natural)
    (fr : ∀ f, free f → ∀ a, D.pre f a) (c : flowCheck X.le base k given carry steps free E = true)
    (run : Ran X D k steps x ys) (G : ∀ g ∈ given, g.Holds X ι x)
    {r} (h : ∀ ι', (∀ i < base, ι' i = ι i) → (E (real p D ι')).Holds D r) : ShowAll X steps ys r := by
  obtain ⟨A, c⟩ := Isa.foundOk_elim c
  simp only [Bool.and_eq_true, Option.any_eq_true, List.all_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, T, e, ft⟩ := c
  obtain ⟨σ, run⟩ := run.with 0
  let ι' (h : ℕ) := if h < base then ι h else [(σ ((h - base) % steps.length) ((h - base) / steps.length)).toNat]
  have same : ∀ i < base, ι' i = ι i := fun i hi => if_pos hi
  obtain ⟨ρ, H⟩ := exists_agrees (p := p) D ι' _ c3
  simp only [flowTree, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨gs, eg, t, et, rfl⟩ := e
  have := fits_real B.toBasic H N fr ft (h ι' same)
  refine this.2 ▸ (flow_sound B H c2 et run c0 (fun j i hj => ?_)
    fun a ha => this.1 _ (List.mem_map_of_mem (f := fun x => (x.1, x.2.map (·.eval D ι' ρ))) ha)).2 fun τ hτ g hg => ?_
  · rw [zero_add] at hj
    show (if _ < base then _ else _) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj, Nat.add_mul_div_left _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, zero_add]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have all := each_some eg
    have m : given[i]'(all.length_eq ▸ hi) ∈ given := List.getElem_mem _
    refine Given.fact_holds B H hτ (c1 _ m).1 (all.get (i := i) (all.length_eq ▸ hi) hi) ?_
    have := G _ m
    have s := same _ (c1 _ m).2
    revert this s
    generalize given[i]'_ = g
    intro this s
    cases g <;> first | exact this | simpa only [Given.Holds, Given.input] using (show ι' _ = ι _ from s) ▸ this

end NistP.Small
