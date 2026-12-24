import Sylvanite.Proof.Math.Uc.QMixEarlyDefs
/-! A client rarely accepts the reference of a key that does not exist yet. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc.Early
open Quantum Model Scheme Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak α τ : Type} {free : Q → Prop} {S : Scheme Q R Leak}
  {M : Model Q R} {H : ∀ q, R q} (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ)

theorem run_count {σ : Type} {h : ∀ q, σ → PMF (R q × σ)} {w : Q → ℕ} (μ : σ → ℕ)
    (hμ : ∀ q s, ∀ o ∈ (h q s).support, μ o.2 ≤ μ s + w q) {c : Comp Q R α} {n} (hc : c.Cost w n) (s) :
    ∀ o ∈ (c.run h s).support, μ o.2 ≤ μ s + n := by
  induction hc generalizing s with
  | pure a n => simp +contextual
  | query q k n _ ih =>
    simp only [run_query, PMF.mem_support_bind_iff]
    rintro o ⟨x, hx, ho⟩
    have := ih _ _ o ho; have := hμ q s x hx; omega
  | sample p k n _ ih =>
    simp only [run_sample, PMF.mem_support_bind_iff]
    rintro o ⟨x, -, ho⟩
    exact ih _ _ o ho

theorem serve_count {G σ : Type} {RG : G → Type} {h : ∀ q, σ → Comp Q R (RG q × σ)} {w : G → ℕ}
    (μ : σ → ℕ) (hμ : ∀ q s, ∀ o ∈ ((h q s).eval H).support, μ o.2 ≤ μ s + w q)
    {A : M.Adv G RG α} {n} (hA : Calls A w n) (s) :
    ∀ o ∈ ((M.at H e t).run (serve h A s)).support, μ o.2 ≤ μ s + n := by
  intro o ho
  rw [serve_eq_drive, at_run, run_drive (M := M.at H e t)] at ho
  obtain ⟨_, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
  refine run_count (fun s => μ s.1) ?_ hA _ y hy
  rintro (q | q) s o ho <;> obtain ⟨o, ho', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho
  · exact Nat.le_add_right ..
  · rw [at_hon'] at ho'
    obtain ⟨o, ho'', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 ho'
    exact hμ q _ o ho''

def wK : Call free → ℕ | .key _ => 1 | _ => 0
def wL : Call free → ℕ | .cli q => q.wLoad | _ => 0

theorem left_step {ks : List S.Minted} {lim q s o}
    (ho : o ∈ ((left (free := free) S (pre S ks) lim q s).eval H).support) :
    o.2.1.2 = note q o.1 s.1.2 ∧ o.2.2.keys.length = s.2.keys.length + wK q := by
  cases q <;> simp only [left] at ho <;> erw [eval_map, PMF.mem_support_map_iff] at ho <;> obtain ⟨x, hx, rfl⟩ := ho
  case hash | cli => exact ⟨rfl, rfl⟩
  all_goals exact ⟨rfl, early_length (S := S.fresh) hx⟩

theorem note_cases (q : Call free) (r : q.Ans R Leak) (g : Ghost) :
    ∃ a b, note q r g = (g.1 ++ a, b ++ g.2) ∧ a.length = wK q ∧ b.length ≤ wL q ∧
      ∀ x ∈ b, x.2 = g.1 := by
  rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  case key => exact ⟨[_], [], rfl, rfl, le_rfl, by simp⟩
  case cli.load =>
    refine ⟨[], r.2.toList.map (·, g.1), by simp only [note, List.append_nil], rfl, ?_, by simp +contextual [eq_comm]⟩
    rcases r with ⟨_, _ | _⟩ <;> simp [wL, Cli.wLoad]
  all_goals exact ⟨[], [], by simp [note], rfl, Nat.zero_le _, by simp⟩

/-- Before key i exists, nothing depends on it. -/
theorem swap_le (lim : ℕ∞) (Z : Env M free Leak α) (ks : List S.Minted) {i : ℕ} (hi : i < ks.length)
    {x : S.Minted} (hx : x.2.isSome) (r : Bytes) :
    Pr ((M.at H e t).run (serve (left S (pre S (ks.set i x)) lim) Z (({}, [], []), {})))
        (fun o => Named i r o.2.1.2) ≤
      Pr ((M.at H e t).run (serve (left S (pre S ks) lim) Z (({}, [], []), {})))
        fun o => Named i r o.2.1.2 := by
  have len : ∀ {ks : List S.Minted} {q s o}, s.1.2.1.length = s.2.keys.length →
      o ∈ ((left (free := free) S (pre S ks) lim q s).eval H).support →
      o.2.1.2.1.length = o.2.2.keys.length := fun {ks q s o} h ho => by
    obtain ⟨a, b, e1, e2, -⟩ := note_cases q o.1 s.1.2
    rw [(left_step ho).1, (left_step ho).2, e1, List.length_append, h, e2]
  refine ((serve_until_bad e t (fun s s' : Left S => s = s' ∧ s.1.2.1.length = s.2.keys.length)
    (fun s => s.1.2.1[i]? = some true ∧ ¬ Named i r s.1.2) (fun s => Named i r s.1.2) ?_ ?_ ?_ Z
    ⟨rfl, rfl⟩).pr_le ?_).trans_eq (add_zero _)
  · rintro q s ⟨h1, h2⟩ o ho
    obtain ⟨a, b, e1, -, -, e2⟩ := note_cases q o.1 s.1.2
    rw [(left_step ho).1, e1]
    refine ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h1).1, h1], ?_⟩
    rintro ⟨y, hy, h3, h4⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact h4 (e2 y hy ▸ h1)
    · exact h2 ⟨y, hy, h3, h4⟩
  · rintro q s ⟨y, hy, h⟩ o ho
    obtain ⟨a, b, e1, -⟩ := note_cases q o.1 s.1.2
    rw [(left_step ho).1, e1]
    exact ⟨y, List.mem_append_right _ hy, h⟩
  · rintro q s _ ⟨rfl, hl⟩ - hn
    have same : left (free := free) S (pre S (ks.set i x)) lim q s = left S (pre S ks) lim q s →
        Lift (fun o o' => (o.2.1.2.1[i]? = some true ∧ ¬ Named i r o.2.1.2) ∨ Named i r o'.2.1.2 ∨
          (o.1 = o'.1 ∧ o.2 = o'.2 ∧ o.2.1.2.1.length = o.2.2.keys.length)) 0
        ((left (free := free) S (pre S (ks.set i x)) lim q s).eval H)
        ((left S (pre S ks) lim q s).eval H) := fun h => by
      rw [h]; exact .refl _ fun o ho => .inr (.inr ⟨rfl, rfl, len hl ho⟩)
    cases q with
    | key src =>
      by_cases h : s.2.keys.length = i
      swap
      · exact same (by simp only [left, pre, preset]; erw [List.getElem?_set_ne (Ne.symm h)]; rfl)
      simp only [left, pre, preset]
      erw [map_bind, map_bind, eval_bind, eval_bind]
      refine .bind_same _ ?_
      rintro ⟨_ | seed, s'⟩ hs
      · refine .refl _ fun o ho => .inr (.inr ⟨rfl, rfl, ?_⟩)
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
        exact (List.length_append.trans (congrArg (· + 1)
          (hl.trans (congrArg List.length (newSeed_keys hs).1.symm)))).trans List.length_append.symm
      · refine .of_forall fun o ho _ _ => .inl ?_
        erw [h, List.getElem?_set_self hi] at ho
        obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
        exact ⟨by simp [note, ← h, ← hl]; exact hx, hn⟩
    | _ => exact same rfl
  · rintro a b (h | h | h) ha
    exacts [absurd ha h.2, h, h.2.1 ▸ ha]

theorem ex_swap {β γ} (p : PMF β) (q : PMF γ) (f : β → γ → ℝ≥0∞) :
    (Ex p fun a => Ex q (f a)) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

theorem ex_resample {u i : ℕ} (hi : i < u) (F : List S.Minted → ℝ≥0∞) :
    Ex ((S.keys u).eval H) F =
      Ex ((S.keys u).eval H) fun ks => Ex (S.make.eval H) fun x => F (ks.set i x) := by
  induction u generalizing F with
  | zero => omega
  | succ n ih =>
    simp only [keys, eval_bind, ex_bind, pure_def, eval_pure, ex_pure]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · rw [ih h]
      refine ex_congr _ fun ks hk => ?_
      rw [ex_swap]
      simp only [List.set_append_left _ _ (keys_length hk ▸ h)]
    · refine ex_congr _ fun ks hk => ?_
      have : ∀ k x : S.Minted, (ks ++ [k]).set i x = ks ++ [x] := fun k x => by
        rw [← keys_length hk]; simp
      simp only [this, ex_const]

theorem pr_named {p : ℝ≥0∞}
    (hp : ∀ r, Pr (S.make.eval H) (fun x => ∃ k, x.2 = some k ∧ S.ref k.1 = r) ≤ p) (i : ℕ) (g : Ghost) :
    Pr (S.make.eval H) (fun x => ∃ k, x.2 = some k ∧ Named i (S.ref k.1) g) ≤ g.2.length * p := by
  obtain ⟨a, l⟩ := g
  refine (Pr_mono _ (F := fun x => ∃ y ∈ l, ∃ k, x.2 = some k ∧ S.ref k.1 = y.1)
    fun x _ ⟨k, h, y, hy, h', _⟩ => ⟨y, hy, k, h, h'.symm⟩).trans ?_
  induction l with
  | nil => simp [Pr_false]
  | cons y l ih =>
    simp only [List.mem_cons, exists_eq_or_imp, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact (Pr_or ..).trans ((add_le_add (hp _) ih).trans_eq (add_comm ..))

theorem bad_le {u qL : ℕ} (lim : ℕ∞) {Z : Env M free Leak α}
    (hu : Calls Z (fun | .key _ => 1 | _ => 0) u) (hL : Calls Z (fun | .cli q => q.wLoad | _ => 0) qL)
    {p : ℝ≥0∞} (hp : ∀ r, Pr (S.make.eval H) (fun x => ∃ k, x.2 = some k ∧ S.ref k.1 = r) ≤ p) :
    Ex ((S.keys u).eval H) (fun ks =>
      Pr ((M.at H e t).run (serve (left S (pre S ks) lim) Z (({}, [], []), {}))) fun o => Bad S u ks o.2)
      ≤ u * qL * p := by
  classical
  set run := fun ks : List S.Minted =>
    (M.at H e t).run (serve (left S (pre S ks) lim) Z (({}, [], []), {})) with hr
  let B (i : ℕ) (ks : List S.Minted) (o : α × Left S) : Prop :=
    ∃ x k, ks[i]? = some x ∧ x.2 = some k ∧ Named i (S.ref k.1) o.2.1.2
  have one : ∀ i < u, Ex ((S.keys u).eval H) (fun ks => Pr (run ks) (B i ks)) ≤ qL * p := fun i hi => by
    rw [ex_resample hi]
    refine ex_le_of_le _ fun ks hk => ?_
    have hi' : i < ks.length := keys_length hk ▸ hi
    refine (ex_mono _ (g := fun x => Pr (run ks) fun o => ∃ k, x.2 = some k ∧ Named i (S.ref k.1) o.2.1.2)
      fun x _ => ?_).trans ?_
    · simp only [B, List.getElem?_set_self hi', Option.some.injEq, exists_and_left, exists_eq_left']
      rcases hx : x.2 with _ | k
      · simp [Pr_false]
      · simpa using swap_le e t lim Z ks hi' (x := x) (by simp [hx]) (S.ref k.1)
    · simp only [pr_eq_ex (run ks)]
      rw [ex_swap]
      refine ex_le_of_le _ fun o ho => ?_
      rw [← pr_eq_ex]
      refine (pr_named hp i _).trans (mul_le_mul_left (Nat.cast_le.2 ?_) _)
      simpa using serve_count e t (w := wL) (fun s : Left S => s.1.2.2.length) (fun q s o ho => by
        obtain ⟨a, b, e1, -, e2, -⟩ := note_cases q o.1 s.1.2
        simp only [(left_step ho).1, e1, List.length_append]; omega)
        (hL.mono_weight fun q => by cases q <;> exact le_rfl) _ o ho
  refine (ex_mono _ (g := fun ks => ∑ i : Fin u, Pr (run ks) (B i ks)) fun ks hk => ?_).trans ?_
  · refine (Pr_mono _ fun o ho h => ?_).trans (Pr_exists_le _ _)
    rcases h with h | ⟨i, x, k, h⟩
    · have := serve_count e t (h := left S (pre S ks) lim) (w := wK) (fun s : Left S => s.2.keys.length)
        (fun q s o ho => (left_step ho).2.le)
        (A := Z) (hu.mono_weight fun q => by cases q <;> exact le_rfl) (({}, [], []), {}) o ho
      simp at this; omega
    · exact ⟨⟨i, keys_length hk ▸ (List.getElem?_eq_some_iff.1 h.1).1⟩, x, k, h⟩
  · have : (Ex ((S.keys u).eval H) fun ks => ∑ i : Fin u, Pr (run ks) (B i ks)) =
        ∑ i : Fin u, Ex ((S.keys u).eval H) fun ks => Pr (run ks) (B i ks) := by
      simp only [Ex, Finset.mul_sum]
      exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    rw [this, mul_assoc]
    exact (Finset.sum_le_sum fun (i : Fin u) _ => one i i.2).trans (by simp)

end Sylvanite.Final.Uc.Early
