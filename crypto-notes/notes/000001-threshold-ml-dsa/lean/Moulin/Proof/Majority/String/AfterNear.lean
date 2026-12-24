import Moulin.Proof.Majority.String.AfterBase
open MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.CheckKeys
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys ComKey Value Bits com sigma fit gap gaps)
open MoulinUnaided.Whole.CheckLayer (Reading up Reply Low Log net look ran held retag Inner Notes takes Quads Made Calm Before real loose Pay mean mean_call mean_pure mean_ret mean_draw mean_ask mean_bind mean_map val_mono val_same val_add val_avg more Pend Kept fill fill_congr fill_set fill_erase Lists)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_map val_sample avg_comm avg_add avg_const avg_mono avg_map avg_bind')
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q ι : Type} {R : Q → Type} {g : (x : Q) → υ → PMF (R x × υ)} {h : CheckLayer.Inner G τ R}
  {K : ℕ → ComKeys (eng G)} {β : ℕ → Reading G} {N : ℕ}
variable {c : ℝ≥0∞} {s s' : Box.State G}
variable (c K) in
def owed (s : Box.State G) : ℝ≥0∞ := spare s * c +
  ∑ r ∈ range s.runs.length, ∑ j ∈ univ \ G.C, more (s.place r j).stage * ENNReal.ofReal (gap (K r j))
theorem owed_le (e : Sits s s') : owed K c s' ≤ owed K c s := by
  rw [owed, owed, e.1, e.2.1]
  exact add_le_add le_rfl (sum_le_sum fun r _ => sum_le_sum fun j _ => mul_le_mul' (Nat.cast_le.2 (e.2.2 r j).1) le_rfl)
theorem owed_lt (e : Sits s s') {r j} (hj : j ∉ G.C) (p : ¬ Pend s r j) (p' : Pend s' r j) :
    owed K c s' + .ofReal (gap (K r j)) ≤ owed K c s := by
  have hr : r < s.runs.length := e.1 ▸ p'.1
  have l := ((e.2.2 r j).2 p'.2).resolve_left fun w => p ⟨hr, w⟩
  have m : j ∈ univ \ G.C := mem_sdiff.2 ⟨mem_univ _, hj⟩
  have m' := mem_range.2 hr
  have one (r j) : (more (s'.place r j).stage : ℝ≥0∞) * ENNReal.ofReal (gap (K r j)) ≤
    more (s.place r j).stage * ENNReal.ofReal (gap (K r j)) := mul_le_mul' (Nat.cast_le.2 (e.2.2 r j).1) le_rfl
  rw [owed, owed, e.1, e.2.1, add_assoc, ← add_sum_erase _ _ m', ← add_sum_erase _ _ m', add_right_comm]
  refine add_le_add le_rfl (add_le_add ?_ (sum_le_sum fun r _ => sum_le_sum fun j _ => one r j))
  rw [← add_sum_erase _ _ m, ← add_sum_erase _ _ m, add_right_comm, ← add_one_mul]
  exact add_le_add (mul_le_mul' (by exact_mod_cast l) le_rfl) (sum_le_sum fun j _ => one r j)
theorem owed_start {P K'} (e : Starts P s s') (old : ∀ r < s.runs.length, K' r = K r)
    (new : ∀ ρ, P ⊆ G.on ρ → ∑ j ∈ P \ G.C, .ofReal (gap (K' s.runs.length j)) ≤ c) : owed K' c s' ≤ owed K c s := by
  obtain ⟨u, ρ, n, -, hρ, h1, l, h2, h3⟩ := e
  have a : ∑ j ∈ univ \ G.C, (more (s'.place s.runs.length j).stage : ℝ≥0∞) * ENNReal.ofReal (gap (K' s.runs.length j)) ≤
      n * c := by
    rw [← sum_subset (sdiff_subset_sdiff (subset_univ P) subset_rfl) fun j m m' => ?_]
    · refine (sum_le_sum fun j _ => mul_le_mul' (Nat.cast_le.2 (h3 j).1) le_rfl).trans ?_
      rw [← mul_sum]; exact mul_le_mul' le_rfl (new ρ hρ)
    · rw [show more _ = 0 from by_contra fun b => m' (mem_sdiff.2 ⟨(h3 j).2 (.inl b), (mem_sdiff.1 m).2⟩), Nat.cast_zero, zero_mul]
  rw [owed, owed, h1, List.length_append, List.length_singleton, sum_range_succ,
    sum_congr rfl fun r hr => by rw [h2 r (mem_range.1 hr).ne, old r (mem_range.1 hr)], add_comm (∑ _ ∈ _, _), ← add_assoc]
  refine add_le_add ((add_le_add le_rfl a).trans ?_) le_rfl
  rw [← add_mul]; exact mul_le_mul' (by exact_mod_cast l) le_rfl
theorem Keyless.sits {x : Ask G} (hx : Keyless x) {m} (e : Moved x m s s') : Sits s s' := by
  rcases x with _ | _ | _ <;> first | exact e | exact hx.elim
variable {mk mk' : ComKey → Quads → PMF (Value × Bits)} (hh : h.Fits) (hm : Moves h)
variable (h K c N) in
def Close (F F' : Pay G τ υ γ) : Prop :=
  ∀ a z t, (h.get z.2).runs.length = N → F a z t ≤ F' a z t + owed K c (h.get z.2)
theorem pass_le {x : Ask G} {P : PadLayer.Reply x × τ → Prop} {F F' : Pay G τ υ (PadLayer.Reply x)} {n w t d} (hP : Yields P (h.answer x w))
    (hF : ∀ o n t, P o → F o.1 (n, o.2) t ≤ F' o.1 (n, o.2) t + d) :
    CheckLayer.mean (γ := PadLayer.Reply x) g (making h K mk) F (call (Low.pass x)) (n, w) t ≤
      CheckLayer.mean (γ := PadLayer.Reply x) g (making h K mk') F' (call (Low.pass x)) (n, w) t + d := by
  rw [mk_pass, mk_pass, ← val_add]
  exact val_mono g hP (fun o t e => hF o _ t e) t
theorem Close.sits {F F' : Pay G τ υ γ} (hF : Close h K N c F F') {w w'} (hI : (h.get w).runs.length = N)
    (e : Sits (h.get w) (h.get w')) (a n t) : F a (n, w') t ≤ F' a (n, w') t + owed K c (h.get w) :=
  (hF a (n, w') t (e.1 ▸ hI :)).trans (add_le_add le_rfl (owed_le e))
include hm
theorem plain_le {F F' : Pay G τ υ γ} (hF : Close h K N c F F') {p : Prog (Low G) Low.Reply γ} (hp : Plain p) :
    Close h K N c (fun (_ : Unit) z t => CheckLayer.mean g (making h K mk) F p z t) fun _ z t => CheckLayer.mean g (making h K mk') F' p z t := by
  rintro _ ⟨n, w⟩ t hI
  induction p generalizing n w t with
  | ret a => simp only [mean_ret]; exact hF a _ t hI
  | draw q k ih => simp only [mean_draw]; rw [← avg_const q (owed ..), ← avg_add]; exact avg_mono _ fun b => ih b (hp b) n w t hI
  | ask x k ih =>
    cases x with
    | pass x =>
      have := pass_le (g := g) (K := K) (mk := mk) (mk' := mk') (n := n) (t := t) (hm x w)
        (F := fun a z t => CheckLayer.mean g (making h K mk) F (k a) z t) (F' := fun a z t => CheckLayer.mean g (making h K mk') F' (k a) z t)
        fun o n t e => (ih o.1 (hp.2 _) n o.2 t ((hp.1.2.sits e).1 ▸ hI :)).trans (add_le_add le_rfl (owed_le (hp.1.2.sits e)))
      exact (CheckLayer.mean_bind g _ F _ t (call (Low.pass x)) k).trans_le
        (this.trans_eq (congrArg (· + _) (CheckLayer.mean_bind g _ F' _ t (call (Low.pass x)) k).symm))
    | seats r => simp only [mean_ask, making, commits, val_pure]; exact ih _ (hp.2 _) _ _ _ hI
    | waive r j l => simp only [mean_ask, making, commits, val_pure]; exact ih _ (hp.2 _) _ _ _ hI
    | _ => exact hp.1.elim
variable (close : ∀ k x (φ : Value × Bits → ℝ≥0∞), (∀ o, φ o ≤ 1) → avg (mk k x) φ ≤ avg (mk' k x) φ + .ofReal (gap k))
include hh close
theorem layer_le (x : Ask G) (hx : Keyless x) (log : Log G)
    {F F' : Pay G τ υ (CheckLayer.Reply x × Log G)} (hF : Close h K N c F F') (h1 : ∀ a z t, F a z t ≤ 1) :
    Close h K N c (fun (_ : Unit) z t => CheckLayer.mean g (making h K mk) F (layer β K x log) z t)
      fun _ z t => CheckLayer.mean g (making h K mk') F' (layer β K x log) z t := by
  rcases layer_cases K β x hx log with hp | ⟨r, j, y, rfl, hj, e⟩
  · exact plain_le hm hF hp
  rintro _ ⟨n, w⟩ t hI
  simp only [e, CheckLayer.mean_bind]
  refine plain_le (g := g) (p := call (Low.pass look)) hm (fun v z t => plain_le (g := g) (p := call (Low.seats r)) hm
    (fun P ⟨n, w⟩ t hI => ?_) ⟨trivial, fun _ => trivial⟩ () z t) ⟨⟨trivial, trivial⟩, fun _ => trivial⟩ () (n, w) t hI
  rcases takes_cases (K r) (β r) r j y (v.1.1 r j) P log with hp | ⟨hy, e⟩ | ⟨l, f, f', e, hp, hf⟩
  · exact plain_le hm hF hp () _ t hI
  · simp only [e, CheckLayer.mean_bind]
    refine pass_le (x := net r j y) (yields_both (hh.second r j y w hy) (hm (net r j y) w)) fun o ⟨S, κ⟩ t ⟨e, i⟩ => ?_
    replace i : Sits (h.get w) (h.get o.2) := i
    split_ifs at e ⊢
    · simp only [CheckLayer.mean_map, mk_commit]
      rw [← avg_const (h.due ..) (owed ..), ← avg_add]
      refine avg_mono _ fun σ => (close _ _ _ fun _ => h1 ..).trans ?_
      refine (add_le_add (avg_mono _ fun _ => hF _ _ _ (i.1 ▸ hI :)) le_rfl).trans ?_
      dsimp only
      rw [avg_add, avg_const, add_assoc]
      exact add_le_add le_rfl (owed_lt i hj e.1 e.2.1)
    · simp only [CheckLayer.mean_pure]; exact hF.sits hI i ..
  · simp only [e, CheckLayer.mean_bind]
    rcases hh.third r j l w with e | ⟨-, φ, e, hφ, -⟩
    · refine pass_le (x := net r j (.coms l)) (P := (· = ((none, none), w))) (by rw [e]; rfl) ?_
      rintro _ n t rfl
      exact plain_le hm hF hp () _ t hI
    · refine pass_le (x := net r j (.coms l)) (yields_both e.yields (hm (net r j (.coms l)) w)) ?_
      rintro _ ⟨S, κ⟩ t ⟨⟨σ, rfl⟩, i⟩
      replace i : Sits (h.get w) (h.get (φ (κ r j).1)) := by rw [← hφ σ, hh.get]; exact i
      simp only [hf, CheckLayer.mean_map, mk_opening, hφ]
      exact hF.sits hI i ..
theorem making_le {key : ι → ComKeys (eng G)} (hc : ∀ i ρ, ∑ j ∈ G.on ρ \ G.C, .ofReal (gap (key i j)) ≤ c)
    {β : Rings G ι → ℕ → Reading G} {fin : α → Notes G × τ → υ → ℝ≥0∞} (h1 : ∀ a z t, fin a z t ≤ 1) (B) (l : Rings G ι)
    (log : Log G) (z t) (hI : (h.get z.2).runs.length = l.length) : worth g (making h · mk) β key fin B l log z t ≤
      worth g (making h · mk') β key fin B l log z t + owed (l.keys key) c (h.get z.2) := by
  induction B generalizing l log z t with
  | ret a => rw [worth_ret, worth_ret]; exact le_self_add
  | draw q k ih =>
    rw [worth_draw, worth_draw, ← avg_const q (owed ..), ← avg_add]; exact avg_mono _ fun b => ih b l log z t hI
  | ask x k ih =>
    obtain ⟨x, o⟩ := x
    by_cases hx : Keyless x
    · rw [worth_keyless _ _ _ _ _ _ _ _ _ hx, worth_keyless _ _ _ _ _ _ _ _ _ hx]
      exact layer_le hh hm close x hx log (fun r z t i => ih r.1 l r.2 z t i)
        (fun _ _ _ => worth_le_one _ _ _ _ _ _ _ _ _ h1 _) () z t hI
    rcases x with _ | _ | ⟨rid, a, u, out⟩
    iterate 2 exact (hx trivial).elim
    rcases o with _ | i
    · rw [worth_none, worth_none]; exact ih _ l log z t hI
    rw [worth_gate, worth_gate]
    refine pass_le (hm (.gate rid a u out) z.2) fun ⟨m, w⟩ n t e => ?_
    cases m with
    | none => exact (ih _ l log (n, w) t ((Sits.trans (sits_refl _) e).1 ▸ hI :)).trans (add_le_add le_rfl (owed_le e))
    | some m =>
      replace e : Starts a.t.old (h.get z.2) (h.get w) := e
      refine (ih _ (l ++ [(a.t.old, i)]) log (n, w) t ?_).trans (add_le_add le_rfl (owed_start e (fun r hr => ?_) fun ρ hρ => ?_))
      · obtain ⟨_, _, _, -, -, e, -⟩ := e
        simp only [e, List.length_append, List.length_singleton, hI]
      · funext j
        rw [Rings.keys, Rings.keys, List.getElem?_append_left (hI ▸ hr)]
      · refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_)
          ((sum_le_sum_of_subset (sdiff_subset_sdiff hρ subset_rfl)).trans (hc i ρ))
        rw [Rings.keys, hI, List.getElem?_concat_length, Option.elim_some, if_pos (mem_sdiff.1 hj).1]
end MoulinUnaided.Whole.CheckKeys
