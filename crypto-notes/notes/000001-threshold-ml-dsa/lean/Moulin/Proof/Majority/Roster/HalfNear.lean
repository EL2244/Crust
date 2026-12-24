import Common.Hops.Proof.LawVia
import Moulin.Proof.Majority.Roster.Half
import Moulin.Proof.Majority.String.AfterNear
open Common.Hop MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Half
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.LatticeCommit (ComKeys ComKey Value Bits sigma gap)
open MoulinUnaided.Whole.CheckLayer (Reading Reply Low Log net look ran retag Inner takes Quads real Pay mean_call val_mono val_add more Pend)
open MoulinUnaided.Whole.CheckKeys (Rings Keyless Plain Moves Sits Starts spare commits layer layer_cases takes_cases yields_both worth worth_ret worth_draw worth_keyless worth_none worth_gate worth_le_one sets_gate)
open Common.Hop (val)
open Shared.Gauss.Tool.Hyb (val_pure val_bind val_map val_sample avg_add avg_const avg_mono)
open scoped ENNReal
variable {G : Setup} {α γ τ υ Q ι : Type} {R : Q → Type} {g : (x : Q) → υ → PMF (R x × υ)} {h : MoulinUnaided.Whole.CheckLayer.Inner G τ R}
  {K : ℕ → ComKeys (eng G)} {β : ℕ → Reading G} {S₀ : List (Finset (Party G))}

variable (h K) in
def making (mk : ComKey → Quads → PMF (Value × Bits)) (x : Low G) (z : MoulinUnaided.Whole.CheckLayer.Notes G × τ) : Prog Q R (x.Reply × MoulinUnaided.Whole.CheckLayer.Notes G × τ) :=
  MoulinUnaided.Whole.CheckKeys.making h K (match x with | .commit r j => if lead (z.1.1.getD r ∅) = some j then mk else real | _ => mk) x z
section
variable (mk : ComKey → Quads → PMF (Value × Bits)) (S : List (Finset (Party G))) (w : τ) (t : υ) (r : ℕ) (j : Party G)
theorem mk_pass (x : Ask G) (F : Pay G τ υ (MoulinUnaided.Whole.PadLayer.Reply x)) (κ) : MoulinUnaided.Whole.CheckLayer.mean (γ := MoulinUnaided.Whole.PadLayer.Reply x) g (making h K mk) F (call (Low.pass x))
    ((S, κ), w) t = Hop.val g (fun o t => F o.1 ((ran x o.1 S, κ), o.2) t) (h.answer x w) t :=
  (mean_call g (making h K mk) _ _ (Low.pass x) F).trans (val_map ..)
theorem mk_commit (F : Pay G τ υ Value) (κ) : MoulinUnaided.Whole.CheckLayer.mean (γ := Value) g (making h K mk) F (call (Low.commit r j)) ((S, κ), w) t =
    avg (h.due w r j) fun σ => avg ((if lead (S.getD r ∅) = some j then mk else real) (K r j) (sigma (coords σ))) fun o =>
      F o.1 ((S, update κ r (update (κ r) j (σ, o.2))), w) t :=
  (mean_call g (making h K mk) _ _ (Low.commit r j) F).trans (by simp only [making, MoulinUnaided.Whole.CheckKeys.making, val_bind, val_map, val_sample])
theorem mk_opening (F : Pay G τ υ (Moulin.F × Bits)) (κ σ) : MoulinUnaided.Whole.CheckLayer.mean (γ := Moulin.F × Bits) g (making h K mk) F (call (Low.opening r j σ))
    ((S, κ), w) t = F (κ r j) ((S, κ), h.put w (retag (h.get w) (κ r j).1)) t :=
  (mean_call g (making h K mk) _ _ (Low.opening r j σ) F).trans (val_pure ..)
end

variable {c : ℝ≥0∞} {s s' : MoulinUnaided.Box.State G} {e e' : ℕ → Party G → ℝ≥0∞}
variable (c e) in
def owed (s : MoulinUnaided.Box.State G) : ℝ≥0∞ := spare s * c + ∑ r ∈ range s.runs.length, ∑ j ∈ univ \ G.C, more (s.place r j).stage * e r j
theorem owed_le (i : Sits s s') : owed c e s' ≤ owed c e s := by
  rw [owed, owed, i.1, i.2.1]
  exact add_le_add le_rfl (sum_le_sum fun r _ => sum_le_sum fun j _ => mul_le_mul' (Nat.cast_le.2 (i.2.2 r j).1) le_rfl)
theorem owed_lt (i : Sits s s') {r j} (hj : j ∉ G.C) (p : ¬ Pend s r j) (p' : Pend s' r j) : owed c e s' + e r j ≤ owed c e s := by
  have hr : r < s.runs.length := i.1 ▸ p'.1
  have l := ((i.2.2 r j).2 p'.2).resolve_left fun w => p ⟨hr, w⟩
  have m : j ∈ univ \ G.C := mem_sdiff.2 ⟨mem_univ _, hj⟩
  have m' := mem_range.2 hr
  have one (r j) : (more (s'.place r j).stage : ℝ≥0∞) * e r j ≤ more (s.place r j).stage * e r j :=
    mul_le_mul' (Nat.cast_le.2 (i.2.2 r j).1) le_rfl
  rw [owed, owed, i.1, i.2.1, add_assoc, ← add_sum_erase _ _ m', ← add_sum_erase _ _ m', add_right_comm]
  refine add_le_add le_rfl (add_le_add ?_ (sum_le_sum fun r _ => sum_le_sum fun j _ => one r j))
  rw [← add_sum_erase _ _ m, ← add_sum_erase _ _ m, add_right_comm, ← add_one_mul]
  exact add_le_add (mul_le_mul' (by exact_mod_cast l) le_rfl) (sum_le_sum fun j _ => one r j)
theorem owed_start {P} (i : Starts P s s') (old : ∀ r < s.runs.length, e' r = e r) (new : ∑ j ∈ univ \ G.C, e' s.runs.length j ≤ c) :
    owed c e' s' ≤ owed c e s := by
  obtain ⟨u, ρ, n, -, -, h1, l, h2, h3⟩ := i
  have a : ∑ j ∈ univ \ G.C, (more (s'.place s.runs.length j).stage : ℝ≥0∞) * e' s.runs.length j ≤ n * c := by
    refine (sum_le_sum fun j _ => mul_le_mul' (Nat.cast_le.2 (h3 j).1) le_rfl).trans ?_
    rw [← mul_sum]; exact mul_le_mul' le_rfl new
  rw [owed, owed, h1, List.length_append, List.length_singleton, sum_range_succ,
    sum_congr rfl fun r hr => by rw [h2 r (mem_range.1 hr).ne, old r (mem_range.1 hr)], add_comm (∑ _ ∈ _, _), ← add_assoc]
  refine add_le_add ((add_le_add le_rfl a).trans ?_) le_rfl
  rw [← add_mul]; exact mul_le_mul' (by exact_mod_cast l) le_rfl
def cost (S : List (Finset (Party G))) (K : ℕ → ComKeys (eng G)) (r : ℕ) (j : Party G) : ℝ≥0∞ :=
  if lead (S.getD r ∅) = some j then .ofReal (gap (K r j)) else 0
variable {mk mk' : ComKey → Quads → PMF (Value × Bits)} (hh : h.Fits) (hm : Moves h)
variable (h K c S₀) in
def Close (F F' : Pay G τ υ γ) : Prop := ∀ a κ w t, (h.get w).runs.length = S₀.length →
  F a ((S₀, κ), w) t ≤ F' a ((S₀, κ), w) t + owed c (cost S₀ K) (h.get w)
theorem pass_le {x : Ask G} {P : MoulinUnaided.Whole.PadLayer.Reply x × τ → Prop} {F F' : Pay G τ υ (MoulinUnaided.Whole.PadLayer.Reply x)} {S κ w t d} (hP : Yields P (h.answer x w))
    (hF : ∀ o t, P o → F o.1 ((ran x o.1 S, κ), o.2) t ≤ F' o.1 ((ran x o.1 S, κ), o.2) t + d) :
    MoulinUnaided.Whole.CheckLayer.mean (γ := MoulinUnaided.Whole.PadLayer.Reply x) g (making h K mk) F (call (Low.pass x)) ((S, κ), w) t ≤
      MoulinUnaided.Whole.CheckLayer.mean (γ := MoulinUnaided.Whole.PadLayer.Reply x) g (making h K mk') F' (call (Low.pass x)) ((S, κ), w) t + d := by
  rw [mk_pass, mk_pass, ← val_add]
  exact val_mono g hP hF t
theorem Close.sits {F F' : Pay G τ υ γ} (hF : Close h K S₀ c F F') {w w'} (hI : (h.get w).runs.length = S₀.length)
    (i : Sits (h.get w) (h.get w')) (a κ t) : F a ((S₀, κ), w') t ≤ F' a ((S₀, κ), w') t + owed c (cost S₀ K) (h.get w) :=
  (hF a κ w' t (i.1 ▸ hI :)).trans (add_le_add le_rfl (owed_le i))
include hm
theorem plain_le {F F' : Pay G τ υ γ} (hF : Close h K S₀ c F F') {p : Prog (Low G) Low.Reply γ} (hp : MoulinUnaided.Whole.CheckKeys.Plain p) :
    Close h K S₀ c (fun (_ : Unit) z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K mk) F p z t) fun _ z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K mk') F' p z t := by
  rintro _ κ w t hI
  induction p generalizing w t with
  | ret a => simp only [mean_ret]; exact hF a _ _ t hI
  | draw q k ih => simp only [mean_draw]; rw [← Shared.Gauss.Tool.Hyb.avg_const q (owed ..), ← avg_add]; exact avg_mono _ fun b => ih b (hp b) w t hI
  | ask x k ih =>
    cases x with
    | pass x =>
      have := pass_le (g := g) (K := K) (mk := mk) (mk' := mk') (S := S₀) (κ := κ) (t := t) (hm x w)
        (F := fun a z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K mk) F (k a) z t) (F' := fun a z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K mk') F' (k a) z t)
        fun o t i => by
          rw [hp.1.2.ran]
          exact (ih o.1 (hp.2 _) o.2 t ((hp.1.2.sits i).1 ▸ hI :)).trans (add_le_add le_rfl (owed_le (hp.1.2.sits i)))
      exact (MoulinUnaided.Whole.CheckLayer.mean_bind g _ F _ t (call (Low.pass x)) k).trans_le
        (this.trans_eq (congrArg (· + _) (MoulinUnaided.Whole.CheckLayer.mean_bind g _ F' _ t (call (Low.pass x)) k).symm))
    | seats r => simp only [mean_ask, making, MoulinUnaided.Whole.CheckKeys.making, MoulinUnaided.Whole.CheckKeys.commits, val_pure]; exact ih _ (hp.2 _) _ _ hI
    | waive r j l => simp only [mean_ask, making, MoulinUnaided.Whole.CheckKeys.making, MoulinUnaided.Whole.CheckKeys.commits, val_pure]; exact ih _ (hp.2 _) _ _ hI
    | _ => exact hp.1.elim
variable (close : ∀ k x (φ : Value × Bits → ℝ≥0∞), (∀ o, φ o ≤ 1) → avg (mk k x) φ ≤ avg (mk' k x) φ + .ofReal (gap k))
include hh close
theorem layer_le (x : Ask G) (hx : Keyless x) (log : Log G)
    {F F' : Pay G τ υ (MoulinUnaided.Whole.CheckLayer.Reply x × Log G)} (hF : Close h K S₀ c F F') (h1 : ∀ a z t, F a z t ≤ 1) :
    Close h K S₀ c (fun (_ : Unit) z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K mk) F (MoulinUnaided.Whole.CheckKeys.layer β K x log) z t)
      fun _ z t => MoulinUnaided.Whole.CheckLayer.mean g (making h K mk') F' (MoulinUnaided.Whole.CheckKeys.layer β K x log) z t := by
  rcases layer_cases K β x hx log with hp | ⟨r, j, y, rfl, hj, e⟩
  · exact plain_le hm hF hp
  simp only [e, MoulinUnaided.Whole.CheckLayer.mean_bind]
  refine plain_le (g := g) (p := call (Low.pass look)) hm (fun v => plain_le (g := g) (p := call (Low.seats r)) hm
    (fun P κ w t hI => ?_) ⟨trivial, fun _ => trivial⟩ ()) ⟨⟨trivial, trivial⟩, fun _ => trivial⟩
  rcases takes_cases (K r) (β r) r j y (v.1.1 r j) P log with hp | ⟨hy, e⟩ | ⟨l, f, f', e, hp, hf⟩
  · exact plain_le hm hF hp () _ _ t hI
  · simp only [e, MoulinUnaided.Whole.CheckLayer.mean_bind]
    refine pass_le (x := net r j y) (yields_both (hh.second r j y w hy) (hm (net r j y) w)) fun o t ⟨e, i⟩ => ?_
    replace i : Sits (h.get w) (h.get o.2) := i
    rw [show ran (net r j y) o.1 S₀ = S₀ from rfl]
    split_ifs at e ⊢
    · simp only [MoulinUnaided.Whole.CheckLayer.mean_map, mk_commit]
      rw [← Shared.Gauss.Tool.Hyb.avg_const (h.due ..) (owed ..), ← avg_add]
      have one (x) (φ : Value × Bits → ℝ≥0∞) (hφ : ∀ o, φ o ≤ 1) : avg ((if lead (S₀.getD r ∅) = some j then mk else real) (K r j) x) φ ≤
          avg ((if lead (S₀.getD r ∅) = some j then mk' else real) (K r j) x) φ + cost S₀ K r j := by
        unfold cost
        split_ifs
        exacts [close _ _ _ hφ, le_self_add]
      refine avg_mono _ fun σ => (one _ _ fun _ => h1 ..).trans ?_
      refine (add_le_add (avg_mono _ fun _ => hF _ _ _ _ (i.1 ▸ hI :)) le_rfl).trans ?_
      rw [avg_add, Shared.Gauss.Tool.Hyb.avg_const, add_assoc]
      exact add_le_add le_rfl (owed_lt i hj e.1 e.2.1)
    · simp only [MoulinUnaided.Whole.CheckLayer.mean_pure]; exact hF.sits hI i ..
  · simp only [e, MoulinUnaided.Whole.CheckLayer.mean_bind]
    rcases hh.third r j l w with e | ⟨-, φ, e, hφ, -⟩
    · refine pass_le (x := net r j (.coms l)) (P := (· = ((none, none), w))) (by rw [e]; rfl) ?_
      rintro _ t rfl
      exact plain_le hm hF hp () _ _ t hI
    · refine pass_le (x := net r j (.coms l)) (yields_both e.yields (hm (net r j (.coms l)) w)) ?_
      rintro _ t ⟨⟨σ, rfl⟩, i⟩
      replace i : Sits (h.get w) (h.get (φ (κ r j).1)) := by rw [← hφ σ, hh.get]; exact i
      simp only [hf, MoulinUnaided.Whole.CheckLayer.mean_map, mk_opening, hφ]
      exact hF.sits hI i ..
theorem making_le {key : ι → ComKeys (eng G)} {Hides : ι → Party G → Prop} (hc : ∀ i j, Hides i j → .ofReal (gap (key i j)) ≤ c)
    {β : Rings G ι → ℕ → Reading G} {fin : α → MoulinUnaided.Whole.CheckLayer.Notes G × τ → υ → ℝ≥0∞} (h1 : ∀ a z t, fin a z t ≤ 1) (B)
    (hB : Law.Calls (bare Hides) B 0) (l : Rings G ι) (log : Log G) : Close h (l.keys key) (l.map (·.1)) c
      (fun (_ : Unit) => worth g (making h · mk) β key fin B l log) fun _ => worth g (making h · mk') β key fin B l log := by
  induction B generalizing l log with
  | ret a => intro _ κ w t _; beta_reduce; rw [worth_ret, worth_ret]; exact le_self_add
  | draw q k ih =>
    intro _ κ w t hI
    beta_reduce
    rw [worth_draw, worth_draw, ← Shared.Gauss.Tool.Hyb.avg_const q (owed ..), ← avg_add]
    exact avg_le_avg fun b m => ih b (hB b m) l log () κ w t hI
  | ask x k ih =>
    intro _ κ w t hI
    beta_reduce
    obtain ⟨x, o⟩ := x
    replace ih (r) := ih r (by simpa using hB.2 r)
    by_cases hx : Keyless x
    · rw [worth_keyless _ _ _ _ _ _ _ _ _ hx, worth_keyless _ _ _ _ _ _ _ _ _ hx]
      exact layer_le hh hm close x hx log (fun r => ih r.1 l r.2 ()) (fun _ _ _ => worth_le_one _ _ _ _ _ _ _ _ _ h1 _) () κ w t hI
    rcases x with _ | _ | ⟨rid, a, u, out⟩
    iterate 2 exact (hx trivial).elim
    rcases o with _ | i
    · rw [worth_none, worth_none]; exact ih _ l log () κ w t hI
    rw [worth_gate, worth_gate]
    refine pass_le (hm (.gate rid a u out) w) fun ⟨m, w'⟩ t e => ?_
    cases m with
    | none => exact (ih _ l log).sits hI e () κ t
    | some m =>
      replace e : Starts a.t.old (h.get w) (h.get w') := e
      rw [List.length_map] at hI
      rw [← sets_gate l rid a u out i]
      refine (ih _ (l ++ [(a.t.old, i)]) log () κ w' t ?_).trans (add_le_add le_rfl (owed_start e (fun r hr => ?_) ?_))
      · obtain ⟨_, _, _, -, -, e, -⟩ := e
        simp only [e, List.length_append, List.length_singleton, List.length_map, hI]
      · funext j
        simp only [cost, Rings.keys, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_append_left (hI ▸ hr)]
      · have b : ∀ j ∈ lead a.t.old, Hides i j := by simpa [bare] using hB.1
        simp only [cost, Rings.keys, hI, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_concat_length, Option.map_some,
          Option.getD_some, Option.elim_some]
        cases q : lead a.t.old with
        | none => simp
        | some j =>
          simp only [Option.some.injEq, sum_ite_eq, if_pos (mem_sdiff.1 (lead_mem q)).1]
          split_ifs
          exacts [hc i j (b j q), zero_le]
end Moulin.Proof.Half
