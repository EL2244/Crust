import Moulin.Proof.Chain.OneSplit
import Moulin.Proof.Signer.U.Plan
import Moulin.Proof.Signer.U.UpBase
noncomputable section
namespace Moulin.Proof.Firm.Above
open Classical Function Common Moulin.Proof.Box Moulin.Proof.Chain Moulin.Proof.OneKey
open Shared.Games
open Common (Game Layer Nothing)
open Common.Hop (Tools val play)
open Shared.Gauss (Chal Key)
open scoped ENNReal
variable {α : Type} (C : Caps) (κ : ℕ)

def alone (o : Plea) : Plea := ⟨o.pair.bind fun f => if f.1 = κ then some (0, f.2) else none,
  (o.guesses.filter (·.1 = κ)).map fun g => (0, g.2)⟩
theorem verdict_le (g : (z : Ora) → z.Ans) (o : Plea) (l : List KeyState) (b : ℕ → Log) (hl : l.length ≤ C.keys) :
    fixed g (verdict o l b) true ≤
      ∑ κ ∈ Finset.range C.keys, fixed g (verdict (alone κ o) l[κ]?.toList fun _ => b κ) true := by
  have one (κ : ℕ) (k : KeyState) (hk : l[κ]? = some k) : fixed g (verdict (alone κ o) [k] fun _ => b κ) true ≤
      ∑ κ ∈ Finset.range C.keys, fixed g (verdict (alone κ o) l[κ]?.toList fun _ => b κ) true := by
    have hκ : κ < C.keys := (List.getElem?_eq_some_iff.1 hk).1.trans_le hl
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum
      (f := fun κ => fixed g (verdict (alone κ o) l[κ]?.toList fun _ => b κ) true) (fun _ _ => zero_le) (Finset.mem_range.2 hκ))
    simp only [hk, Option.toList_some]
  rw [fixed_verdict]
  split_ifs with hG
  · obtain ⟨gu, hg, k, hk, x, hx, hf⟩ := hG
    refine le_trans (le_of_eq ?_) (one gu.1 k hk)
    rw [fixed_verdict, if_pos]
    exact ⟨(0, gu.2), List.mem_map.2 ⟨gu, List.mem_filter.2 ⟨hg, by simp⟩, rfl⟩, k, rfl, x, hx, hf⟩
  · obtain ⟨_ | ⟨κ, f⟩, gs⟩ := o
    · simp [won, Hop.fixed_pure]
    rcases hk : l[κ]? with _ | ⟨cls, s, runs, shown, _ | ⟨pk, T⟩, t⟩
    · simp [won, hk, Hop.fixed_pure]
    · simp [won, hk, Hop.fixed_pure]
    refine le_trans ?_ (one κ _ hk)
    rw [fixed_verdict]
    split_ifs
    · exact PMF.coe_le_one ..
    · simp [won, hk, alone]
theorem verdict_alone (o : Plea) (l : List KeyState) {b b' : ℕ → Log} (e : b 0 = b' 0) :
    verdict (alone κ o) l b = verdict (alone κ o) l b' := by
  rw [verdict_eq, verdict_eq]
  refine congrArg (· >>= _) ?_
  obtain ⟨_ | ⟨j, f⟩, gs⟩ := o
  · rfl
  by_cases c : j = κ <;> simp only [won, alone, Option.bind_some, c, if_true, if_false, e]
def loud : Call ⊕ Empty → Bool | .inl (.under ..) => true | _ => false
theorem calls_below (p : X α) : (below p).Calls loud 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask z k ih => exact ⟨le_rfl, ih⟩
theorem adds_off {j : ℕ} (h : j ≠ κ) (y : Step) (v) (l : Log) : adds κ (.under j y) v l = l := by
  cases y <;> cases v <;> first | rfl | exact if_neg h
theorem adds_on (y : Step) (v) (l : Log) : adds 0 (.under 0 y) v l = adds κ (.under κ y) v l := by
  cases y <;> cases v <;> first | rfl | simp only [adds, if_true]
theorem nest_one (G : (z : Empty ⊕ Ora) → Two Nothing Ora.Ans z) (h : (x : Call) → List KeyState → X (x.Reply × List KeyState))
    (x : Call) (l m : List KeyState) (b : ℕ → Log) : ∃ φ : x.Reply → ℕ → Log, (∀ v, φ v 0 = adds κ x v (b 0)) ∧
      fixed G (Law.nest (oneHost C κ) (Hop.under Nothing (listing h fun x v _ => logged x v)) x (l, m, b)) =
        (fixed G (Law.nest (oneHost C κ) (Hop.under Nothing h) x (l, m))).map fun r => (r.1, r.2.1, r.2.2, φ r.1) := by
  have quiet (c : (oneHost C κ x l).Calls loud 0) :
      fixed G (Law.nest (oneHost C κ) (Hop.under Nothing (listing h fun x v _ => logged x v)) x (l, m, b)) =
        (fixed G (Law.nest (oneHost C κ) (Hop.under Nothing h) x (l, m))).map fun r => (r.1, r.2.1, r.2.2, b) := by
    rw [Law.nest, Law.nest]; dsimp only
    rw [serve_quiet h _ loud (by rintro (_ | _ | _) e <;> first | exact fun _ _ _ => rfl | cases e) _ c]
    simp only [Hop.fixed_map, PMF.map_comp]; rfl
  rcases x with z | cls | ⟨j, y⟩
  · exact ⟨fun _ => b, fun _ => rfl, quiet ⟨le_rfl, fun _ => trivial⟩⟩
  · refine ⟨fun _ => b, fun _ => rfl, quiet ?_⟩
    rw [oneHost_key]; split_ifs
    exacts [⟨le_rfl, fun _ => trivial⟩, calls_below _]
  by_cases e : j = κ
  · subst e
    refine ⟨fun v => logged (.under 0 y) v b, fun v => (logged_at ..).trans (adds_on ..), ?_⟩
    rw [Law.nest, Law.nest, Hop.fixed_map, Hop.fixed_map]; dsimp only
    rw [oneHost_under, if_pos rfl, fixed_below_ask, fixed_below_ask, listing]
    simp only [Hop.fixed_map, PMF.map_comp]; rfl
  · refine ⟨fun _ => b, fun v => (adds_off κ e ..).symm, quiet ?_⟩
    rw [oneHost_under, if_neg e]; exact calls_below _
theorem _root_.Moulin.Proof.Firm.splits (T : Tools) : Splits := by
  intro C B
  let ν : (z : Empty ⊕ Ora) → PMF (Two Nothing Ora.Ans z) := laws (fun e => e.elim) Ora.law
  let box (D : Caps) := listing (answer D (step C)) fun x v (_ : List KeyState) => logged x v
  let run (κ : ℕ) : Prog (Empty ⊕ Ora) (Two Nothing Ora.Ans) Bool := play (pure ((), [], [], fun _ => []))
    (Law.nest (oneHost C κ) (Hop.under Nothing (box (one C)))) (fun o s => Hop.second (verdict (alone κ o) s.2.1 s.2.2)) B
  have right (κ : ℕ) : (firm (one C)).chance ((toOne C κ).run B) = (lazy ν (run κ) (fun _ => none) true).toReal :=
    (Hop.comp_on ..).trans (Hop.chance_on ..)
  simp only [right]
  rw [firm, Hop.chance_on, ← lazy_second T (V₀ := Nothing) (fun e => e.elim),
    ← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) (lazy_le_sum ν _ fun G => ?_)
  simp only [run, fixed_second', fixed_play, Hop.fixed_pure, avg_pure]
  refine (Hop.val_le_rel (fun s t => s = t ∧ s.1.length ≤ C.keys)
    (h' := fun x s => fixed (fun z => G (.inr z)) (box C x s)) (fin' := fun o s => ∑ κ ∈ Finset.range C.keys,
    fixed (fun z => G (.inr z)) (verdict (alone κ o) s.1[κ]?.toList fun _ => s.2 κ) true) ?_ ?_ _ _ _ ⟨rfl, Nat.zero_le _⟩).trans ?_
  · rintro o s _ ⟨rfl, hl⟩; exact verdict_le C _ o s.1 s.2 hl
  · rintro x s _ F F' ⟨rfl, hl⟩ hF
    simp only [box, listing, Hop.fixed_map, Hop.avg_map]
    exact Hop.avg_le_avg fun r hr => hF _ _ _ ⟨rfl, answer_length C _ _ x s.1 hl r hr⟩
  rw [val_fsum]
  refine Finset.sum_le_sum fun κ _ => Hop.val_le_rel (fun s t => Apart' κ s.1 (t.1, t.2.1) ∧ s.2 κ = t.2.2 0) ?_ ?_ _ _ _
    ⟨⟨rfl, fun _ _ => rfl, rfl⟩, rfl⟩
  · rintro o ⟨l, b⟩ ⟨l', m, b'⟩ ⟨⟨-, -, rfl⟩, e⟩
    exact le_of_eq (congrArg (fixed _ · true) (verdict_alone κ o _ e))
  · rintro x ⟨l, b⟩ ⟨l', m, b'⟩ F F' ⟨r, e⟩ hF
    obtain ⟨φ, hφ, eq⟩ := nest_one C κ G (answer (one C) (step C)) x l' m b'
    simp only [box]
    rw [eq, listing, Hop.fixed_map, Hop.avg_map, Hop.avg_map]
    exact split_step C κ G x l (l', m) _ _ r fun v s t k => hF _ _ _ ⟨k, (logged_at ..).trans (e ▸ (hφ v).symm)⟩
end Moulin.Proof.Firm.Above
