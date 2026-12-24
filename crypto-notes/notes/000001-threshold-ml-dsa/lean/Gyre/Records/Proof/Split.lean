import Gyre.Records.Proof.SplitHost
import Gyre.Records.Proof.SplitApart
/-! # The real parties on the ideal service play game 0 -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} (z : Seeds p.N π) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

abbrev Keys (p : Setup) := Fin p.procs → Party p → Key
/-- The keys of process `n`, read from the draw at the start. -/
def keyAt (κ : Keys p) (n : ℕ) : Code p π (Party p → Key) := if h : n < p.procs then pure (κ ⟨n, h⟩) else sample (unif _)
abbrev St (p : Setup) (π : Primitives) := (State p π × Book p.N π) × Tab (In.Out (p := p) (π := π))
def hostOn (key : ℕ → Code p π (Party p → Key)) := under (ro In.law) (hostWith z enc Γ H E key)
theorem hostOn_support {key x} {u : St p π} {r} (h : r ∈ (hostOn z enc Γ H E key x u).support) {P : _ → Prop}
    (l : Leaves P (answerWith enc Γ H E key x u.1.1)) : P (r.1, r.2.1.1) := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hy
  exact lawWith_leaves (lv_serve l _ _) _ w hw
/-- The mean of a test over one move that deals, in three parts. -/
theorem hostOn_deal (key n M e a b) (u : St p π) {x} (hx : u.1.1.procs[n]? = some x) (φ) :
    mean (hostOn z enc Γ H E key (.inr (.deal n M e a b)) u) φ =
      mean (unif (Party p → Key)) fun c => mean (lawWith (ro In.law) (within z u.1.2 (checkList enc u.1.1.seeds n x M e a b c)) u.2) fun o => o.1.1.elim
        (φ ({}, ({ u.1.1 with procs := u.1.1.procs.set n x }, o.1.2), o.2)) fun links =>
          mean (lawWith (ro In.law) (within z o.1.2 (key n)) o.2) fun k =>
            mean (lawWith (ro In.law) (within z k.1.2 (dealRest enc x M e links c k.1.1)) k.2) fun y =>
              φ (y.1.1.1, ({ u.1.1 with procs := u.1.1.procs.set n y.1.1.2 }, y.1.2), y.2) := by
  simp only [hostOn, under, hostWith, answerWith, hx, Option.elim, dealWith, within, mean_map, mean_lawWith_map, serve_map,
    serve_seq, mean_lawWith_seq, serve_sample, mean_lawWith_sample]
  refine mean_congr _ fun c _ => mean_congr _ fun o _ => ?_
  rcases o with ⟨⟨_ | l, _⟩, _⟩
  · simp [lawWith_pure]
  · simp only [serve_seq, mean_lawWith_seq]
theorem hostOn_other (key key' x) (u : St p π) (h : ∀ n M e a b y, x = .inr (.deal n M e a b) → u.1.1.procs[n]? ≠ some y) :
    hostOn z enc Γ H E key x u = hostOn z enc Γ H E key' x u := by
  have : answerWith enc Γ H E key x u.1.1 = answerWith enc Γ H E key' x u.1.1 := by
    rcases x with x | mv
    · rfl
    · cases mv with
      | deal n M e a b =>
        cases hx : u.1.1.procs[n]? with
        | none => simp only [answerWith, hx]; rfl
        | some y => exact (h _ _ _ _ _ _ rfl hx).elim
      | _ => rfl
  simp only [hostOn, under, hostWith, this]
theorem keys_late (𝒜 : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (u : St p π) (F) :
    mean (lawWith (hostOn z enc Γ H E fun _ => sample (unif _)) 𝒜 u) F =
      mean (unif (Keys p)) fun κ => mean (lawWith (hostOn z enc Γ H E (keyAt κ)) 𝒜 u) F := by
  have split (x : In p π ⊕ Move p π) (u : St p π) : (∃ n M e a b y, x = .inr (.deal n M e a b) ∧ u.1.1.procs[n]? = some y) ∨
      ∀ n M e a b y, x = .inr (.deal n M e a b) → u.1.1.procs[n]? ≠ some y := by
    by_contra h; push Not at h; obtain ⟨h1, n, M, e, a, b, y, h2, h3⟩ := h; exact h1 n M e a b y h2 h3
  refine drawn_late (fun κ => hostOn z enc Γ H E (keyAt κ)) (fun u => {n | Busy u.1.1 n}) _ (fun κ x u r hr n => ?_)
    (fun κ κ' x u h => ?_) (fun κ κ' x u r h => ?_) (fun x u => ?_) F 𝒜 u
  · exact (hostOn_support z enc Γ H E hr (answerWith_keeps enc Γ H E _ x _)).1 n
  · rcases split x u with ⟨n, M, e, a, b, y, rfl, hy⟩ | o
    · refine ext_mean fun φ => ?_
      rw [hostOn_deal z enc Γ H E _ _ _ _ _ _ _ hy, hostOn_deal z enc Γ H E _ _ _ _ _ _ _ hy]
      refine mean_congr _ fun c _ => mean_congr _ fun o ho => ?_
      have := lawWith_leaves (lv_serve (admit_idle enc _ n y M e a b c) _ _) _ o ho
      rcases o with ⟨⟨_ | l, _⟩, _⟩
      · rfl
      · have : keyAt (π := π) κ n = keyAt κ' n := by
          unfold keyAt; split
          · rw [h ⟨n, ‹_›⟩ fun ⟨w, hw, hb⟩ => by simp_all]
          · rfl
        simp only [Option.elim, this]
    · exact hostOn_other z enc Γ H E _ _ x u o
  · rcases split x u with ⟨n, M, e, a, b, y, rfl, hy⟩ | o
    · rw [← mean_ind_eq, ← mean_ind_eq, hostOn_deal z enc Γ H E _ _ _ _ _ _ _ hy, hostOn_deal z enc Γ H E _ _ _ _ _ _ _ hy]
      refine mean_congr _ fun c _ => mean_congr _ fun o _ => ?_
      rcases o with ⟨⟨_ | l, bk⟩, T⟩
      · rfl
      by_cases hk : keyAt (π := π) κ n = keyAt κ' n
      · simp only [Option.elim, hk]
      have hn : n < p.procs := by by_contra hn; simp [keyAt, hn] at hk
      have nb : ¬ Busy r.2.1.1 n := fun hb => hk (by simp only [keyAt, dif_pos hn, h ⟨n, hn⟩ hb])
      have zero (k bk T) : mean (lawWith (ro In.law) (within z bk (dealRest enc y M e l c k)) T) (fun w =>
          ind ((w.1.1.1, ({ u.1.1 with procs := u.1.1.procs.set n w.1.1.2 }, w.1.2), w.2) = r)) = 0 :=
        (mean_ind_eq_zero ..).2 fun w hw e => nb (e ▸ ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hy).1,
          lawWith_leaves (lv_serve (rest_busy enc y M _ l c k) _ _) _ w hw⟩)
      simp only [Option.elim, zero, mean_const]
    · rw [hostOn_other z enc Γ H E _ _ x u o]
  · rcases split x u with ⟨n, M, e, a, b, y, rfl, hy⟩ | o
    · refine ext_mean fun φ => ?_
      simp only [mean_bind, hostOn_deal z enc Γ H E _ _ _ _ _ _ _ hy]
      rw [mean_comm]
      refine mean_congr _ fun c _ => ?_
      rw [mean_comm]
      refine mean_congr _ fun o _ => ?_
      rcases o with ⟨⟨_ | l, bk⟩, T⟩
      · simp
      by_cases hn : n < p.procs
      · simp only [Option.elim, keyAt, dif_pos hn, within, serve_sample, serve_pure, mean_lawWith_map, mean_lawWith_sample,
          mean_lawWith_pure]
        rw [← mean_unif_congr (Equiv.piSplitAt ⟨n, hn⟩ fun _ => Party p → Key).symm, mean_unif_prod]
        simp
      · simp only [keyAt, dif_neg hn, mean_const]
    · simp only [fun κ => hostOn_other z enc Γ H E (keyAt κ) (fun _ => sample (unif _)) x u o, PMF.bind_const]

theorem inside_zero (keys) (b : Prop) (m m' : Mem p π) : look 0 z keys b m = look 0 z keys True m' := by
  funext x; cases x <;> simp [look]
theorem within_via' (b) (c : Code p π α) (h : (x : In p π) → Tabs p π x.Out) : (within z b c).via h = c.serve (fun
    | .inl x, b => service p.C True True z x b
    | .inr x, b => (·, b) <$> h x) b := by
  rw [within, via_serve]
  congr 1
  funext x b
  cases x <;> simp only [service_via, via_map, via_call]
/-- On two tables, the parties with their keys from the start are game 0. -/
theorem host_zero (κ : Keys p) (ω m₀) (x) (m : Mem p π) (hm : m.state.procs.length ≤ p.procs) :
    ((fun r => (r.1, r.2.state, r.2.book)) <$> host 0 z (nth κ) ω enc Γ H E x m).Same
      ((hostWith z enc Γ H E (keyAt κ) x (m.state, m.book)).via (look 0 z (nth κ) True m₀)) := by
  have ins {α : Type} (m : Mem p π) (c : Code p π α) :
      inside 0 z (nth κ) m c = (within z m.book c).via (look 0 z (nth κ) True m₀) := by
    rw [← within_via, inside_zero z _ True m m₀]
  have other (mv : Move p π) (h : answerWith enc Γ H E (keyAt κ) (.inr mv) m.state = drive enc Γ H E mv m.state)
      (o : (Sent p π × State p π) × Book p.N π → List ℕ) (gifts) :
      ((fun r => (r.1, r.2.state, r.2.book)) <$>
        (fun y => (y.1.1, ({ m with gifts, state := y.1.2, book := y.2, opened := o y } : Mem p π))) <$>
        inside 0 z (nth κ) { m with gifts } (drive enc Γ H E (strict 0 { m with gifts } mv) m.state)).Same
      ((hostWith z enc Γ H E (keyAt κ) (.inr mv) (m.state, m.book)).via (look 0 z (nth κ) True m₀)) :=
    .of_eq (by simp only [hostWith, h, via_map, ins, strict, Functor.map_map]; rfl)
  rcases x with x | mv
  · refine .of_eq ?_
    simp only [host, hostWith, answerWith, answer, within, ask, serve_map, serve_call, via_map, via_call, Functor.map_map,
      inside_zero z _ False m m₀]
  · cases mv with
    | deal n M e a b =>
      cases hx : m.state.procs[n]? with
      | none =>
        simp only [host, Move.proc, hx]
        exact other _ (by simp only [answerWith, drive, Move.proc, hx]; rfl) _ _
      | some x =>
        have hn : n < p.procs := (List.getElem?_eq_some_iff.1 hx).1.trans_le hm
        have e1 : m.state.procs.set n x = m.state.procs := by
          obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 hx; simp
        simp only [host, Move.proc, hx, dealAt, hostWith, answerWith, Option.elim, dealWith, keyAt, dif_pos hn, pure_bind, ins,
          within, serve_map, serve_seq, via_map, via_bind, map_bind, Functor.map_map]
        simp only [serve_sample, via_map, via_sample, bind_map_left]
        refine .right _ fun c => .right _ fun o => ?_
        rcases o with ⟨_ | l, bk⟩
        · exact .of_eq (by simp [e1])
        · dsimp only
          rw [map_bind]
          refine .trans (.right _ fun u => .of_eq ?_) (.sample_const (unif (Party p → Rows p Fq)) _)
          have hk : nth κ n = κ ⟨n, hn⟩ := dif_pos hn
          rw [hk]
          simp only [dealRest, serve_seq, via_bind, map_eq_pure_bind, bind_assoc, pure_bind]
    | _ => simp only [host]; apply other; rfl
theorem accepts_pure (k m s) : ∃ P, accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 k m s = pure P := by
  simp only [accepts, verify, recompute, digest, pure_bind]
  exact ⟨_, rfl⟩
theorem client_value (NG N) (𝒜 : Adversary p π) : mean (lawWith Env.closed.answer (Prod.fst <$> (client enc Γ H E NG N 𝒜 z.public).serve
    (service p.C True True z) .empty) ()) (fun r => ind r.1) = mean (Env.closed.law ((((𝒜 z.public).serve
      (answer enc Γ H E) ⟨[], [], [], []⟩).serve (keeps In.law) fun _ => none).serve (service p.C True True z) .empty))
      fun r => ind (Wins H E NG N r.1.1.1 r.1.1.2) := by
  rw [Env.mean_law]
  simp only [client, aside, serve_seq, serve_map, mean_lawWith_map, mean_lawWith_seq, Env.closed, Env.fixed, mean_pure]
  refine mean_congr _ fun r _ => ?_
  obtain ⟨P, hP⟩ := accepts_pure H (.of (r.1.1.1.1.1.bare.key.1, E r.1.1.1.1.1.bare.key.1) r.1.1.1.1.1.bare.key.2) r.1.1.1.1.2.1 r.1.1.1.1.2.2
  simp only [Wins, hP, closed, via_pure, serve_pure, mean_lawWith_pure, Env.Pr, Env.law_pure]
  congr 2
  by_cases h : P <;> simp [h]
theorem two_tables (κ : Keys p) (ω) (𝒜 : Prog (In p π ⊕ Move p π) (Two In.Out fun _ => Sent p π) α) (φ : α → State p π → ℝ≥0∞) :
    mean (lawWith (hostOn z enc Γ H E (keyAt κ)) 𝒜 ((⟨[], [], [], []⟩, .empty), fun _ => none)) (fun r => φ r.1 r.2.1.1) =
      mean (lawWith (ro law₂) (𝒜.serve (host 0 z (nth κ) ω enc Γ H E) ⟨⟨[], [], [], []⟩, .empty, [], 0, 0⟩) fun _ => none)
        fun r => φ r.1.1 r.1.2.state := by
  let m₀ : Mem p π := ⟨⟨[], [], [], []⟩, .empty, [], 0, 0⟩
  rw [hostOn, ← mean_lawWith_serve (ro In.law) (hostWith z enc Γ H E (keyAt κ)) 𝒜 _ _ fun r => φ r.1.1 r.1.2.1,
    ← route (z := z) (keys := nth κ) m₀ _ fun r : α × State p π × Book p.N π => φ r.1 r.2.1, via_serve, mean_lawWith_serve,
    mean_lawWith_serve]
  refine (abs_inv (fun u : Mem p π × Tab₂ p π => ((u.1.state, u.1.book), u.2)) (Inv := fun u => u.1.state.procs.length ≤ p.procs)
    (fun x u hu => ?_) (fun x u hu r hr => ?_) 𝒜 (s := (m₀, fun _ => none)) (Nat.zero_le _) fun r => φ r.1 r.2.1.1).symm
  · rw [under, under, ← host_zero z enc Γ H E κ ω m₀ x u.1 hu, lawWith_map, PMF.map_comp, PMF.map_comp]
    rfl
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have : ((y.1.1, y.1.2.state, y.1.2.book), y.2) ∈ (lawWith (ro law₂) ((hostWith z enc Γ H E (keyAt κ) x
        (u.1.state, u.1.book)).via (look 0 z (nth κ) True m₀)) u.2).support := by
      rw [← host_zero z enc Γ H E κ ω m₀ x u.1 hu]
      exact mem_lawWith_map.2 ⟨y, hy, rfl⟩
    rw [hostWith, via_map, within_via'] at this
    obtain ⟨w, hw, e⟩ := mem_lawWith_map.1 this
    have := (lawWith_leaves (lv_serve (answerWith_keeps enc Γ H E (keyAt κ) x u.1.state) _ _) _ w hw).2 hu
    simp only [Prod.mk.injEq] at e
    exact e.1.2.1 ▸ this
/-- On given seeds, the parties on one table and game 0 have the same chance of a win. -/
theorem splits_at (NG N) (𝒜 : Adversary p π) :
    mean (lawWith Env.closed.answer (Prod.fst <$> (client enc Γ H E NG N 𝒜 z.public).serve (service p.C True True z) .empty) ())
      (fun r => ind r.1) = mean (unif (Keys p)) fun κ => mean (unif (Coins p)) fun ω =>
        mean ((Env.random (R := Two In.Out In.Out) law₂).law
          ((𝒜 z.public).serve (host 0 z (nth κ) ω enc Γ H E) ⟨⟨[], [], [], []⟩, .empty, [], 0, 0⟩)) fun y =>
            ind (Wins H E NG N y.1 y.2.state) := by
  refine (client_value z enc Γ H E NG N 𝒜).trans ?_
  rw [keeps_service z _ _ _ fun y : (Label p π × Bytes × Sig) × State p π => ind (Wins H E NG N y.1 y.2), within,
    ((Prog.Same.serve_host _ (answer_eq enc Γ H E) _).serve _ _) _ _ _, serve_serve_pair, mean_lawWith_map]
  refine (mean_lawWith_serve _ (hostWith z enc Γ H E _) _ _ _ fun r => ind (Wins H E NG N r.1.1 r.1.2.1)).trans ?_
  refine (keys_late z enc Γ H E _ _ _).trans ?_
  refine mean_congr _ fun κ _ => ?_
  refine (mean_const (unif (Coins p)) _).symm.trans (mean_congr _ fun ω _ => ?_)
  rw [Env.mean_law]
  refine (two_tables z enc Γ H E κ ω _ fun a s => ind (Wins H E NG N a s)).trans ?_
  simp only [Env.random, mean_pure]
  rfl
theorem splits_any (NG N) (𝒜 : Adversary p π) :
    chance p.C True (client enc Γ H E NG N 𝒜) ≤ wins 0 enc Γ H E NG N 𝒜 + π.slots ^ 2 * π.clash := by
  have c : 0 ≤ (π.slots : ℝ) ^ 2 * π.clash := mul_nonneg (by positivity) (Env.pr_nonneg _ _)
  refine Env.pr_le_ofReal _ (add_nonneg (Env.pr_nonneg _ _) c) ?_
  rw [wins, ENNReal.ofReal_add (Env.pr_nonneg _ _) c, Env.ofReal_pr]
  refine le_trans ?_ (add_le_add le_rfl (seeds_apart p π))
  rw [← mean_ind_true, ← mean_ind_true, Env.mean_law, Env.mean_law, Env.mean_law, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [mean_lawWith_seq, mean_lawWith_seq, ← mean_add]
  refine mean_mono _ fun ⟨z, _⟩ _ => (splits_at z enc Γ H E NG N 𝒜).trans_le ?_
  by_cases hz : z.Apart
  · refine le_add_right (le_of_eq ?_)
    simp only [mean_lawWith_sample_seq, mean_lawWith_pure, hz, true_and]
    rfl
  · refine le_add_left (le_trans ?_ (ind_pos hz).ge)
    exact mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _
theorem splits (Γ : Suite) : Splits Γ := fun _ _ enc H E 𝒜 NG N _ _ _ => splits_any enc Γ H E NG N 𝒜
end Gyre.Records
