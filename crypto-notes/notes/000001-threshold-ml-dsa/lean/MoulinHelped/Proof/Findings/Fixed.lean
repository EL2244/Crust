import MoulinHelped.Proof.Findings.DrawsHit
import MoulinHelped.Proof.Packed.FindShift
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

theorem z_curve (ρ : ℕ) (V : Vals) : ∃ c : ℕ → Vals, (∀ e : ℕ, zAt G ρ e • V = curve #(G.members ρ ∩ G.corrupt) c e) ∧ c 0 = V := by
  let P : Polynomial Twin := ∏ c ∈ G.members ρ ∩ G.corrupt, (1 - Polynomial.X * Polynomial.C ((G.point c : Twin)⁻¹))
  have hP : P.natDegree ≤ #(G.members ρ ∩ G.corrupt) := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => ?_).trans (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  let Q : Polynomial Vals := P.map (algebraMap Twin Vals) * Polynomial.C V
  have hQ : Q.natDegree < #(G.members ρ ∩ G.corrupt) + 1 := by
    refine Nat.lt_succ_of_le (Polynomial.natDegree_mul_le.trans ?_)
    rw [Polynomial.natDegree_C, add_zero]
    exact (Polynomial.natDegree_map_le).trans hP
  have ev : ∀ e : ℕ, Q.eval (fun _ => (e : Twin)) = zAt G ρ e • V := by
    intro e
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, P, zAt]
    funext n
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Polynomial.eval₂_finsetProd, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C, Finset.prod_apply, Pi.sub_apply,
      Pi.one_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨Q.coeff, fun e => by rw [← ev, eval_curve Q hQ], ?_⟩
  rw [Polynomial.coeff_zero_eq_eval_zero]
  have h0 := ev 0
  rw [zAt_zero, one_smul] at h0
  rw [show (0 : Vals) = fun _ => ((0 : ℕ) : Twin) by funext; simp]
  exact h0

theorem z_through (hG : G.Ok) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) (b : Bool) (V : Vals) :
    through G.point (t.core b) (fun j => vanishing (t.land b) j • V) 0 = V := by
  obtain ⟨c, hc, hc0⟩ := z_curve (G := G) (t.land b) V
  have sub : ∀ j ∈ t.core b, j ∈ t.dealtTo b := fun j hj => by
    unfold Task.core at hj
    exact (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hj))).1
  have nodes : Nodes (t.core b) := ⟨((hG.2 t.committee).1.injOn).mono (fun j hj =>
    ht.1 ((seats_facts hG ht hn).2.2.2.2 b |>.2.2.2.1 j (sub j hj))), fun i _ => hG.1 i⟩
  have hD : #(G.members (t.land b) ∩ G.corrupt) < #(t.core b) := by
    rw [core_card hG ht hn b]
    have hf : #(G.members (t.land b) ∩ G.corrupt) ≤ t.f := by
      cases t with
      | reshare S key ρ =>
        cases b
        · exact (hG.2 _).2.1
        · simp only [Task.receivers] at hn
          simp [Task.land, hn]
      | _ => exact (hG.2 _).2.1
    omega
  rw [through_congr (v' := fun j => curve #(G.members (t.land b) ∩ G.corrupt) c (G.point j)) (fun j _ => by rw [Z_eq, hc]) 0,
    through_curve nodes hD, curve_zero, hc0]

theorem lookup_bump {V : Type} [Add V] (l : List (SessionId G × V)) (I : SessionId G) (D : V) (T : V) (h : l.lookup I = some T) :
    (l.map fun y => if y.1 = I then (y.1, y.2 + D) else y).lookup I = some (T + D) := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    obtain ⟨k, b⟩ := y
    by_cases e : k = I
    · subst e
      have e' : (k == k) = true := beq_self_eq_true k
      rw [List.lookup, e'] at h
      cases h
      rw [List.map_cons, if_pos rfl, List.lookup, e']
    · have e' : (I == k) = false := beq_false_of_ne fun h' => e h'.symm
      rw [List.lookup, e'] at h
      rw [List.map_cons, if_neg e, List.lookup, e']
      exact ih h

theorem plain_shift (shifts : Shifts) (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅)
    (hk : t.slots = 0) : ∃ shift : Vals → Table G, ∀ δ, Blind t (shift δ) ∧ ∀ S : SessionView G, S.Keyed t.parties t.parties → ∀ T n,
      totalsOf t (S.holds (T + shift δ)) false n = totalsOf t (S.holds T) false n + (cut (t.plan.count t false) δ n).1 := by
  obtain ⟨shift, off, spec⟩ := shifts G t false hG ht
  have sub : t.dealers.toFinset ⊆ t.parties := fun j hj => dealers_old t j (List.mem_toFinset.1 hj)
  have key (S : SessionView G) (hS : S.Keyed t.parties t.parties) (T δ) := (spec ⟨t, t.plan, S.own⟩ rfl (hρ t ht hk) (fun i hi j hj e =>
    hS i (Finset.sdiff_subset_sdiff sub subset_rfl hi) j (Finset.sdiff_subset_sdiff sub subset_rfl hj) e) T δ).1
  refine ⟨shift, fun δ => ⟨fun S hS T i hi => ?_, fun S hS T n => ?_⟩⟩
  · have hoff : ∀ (j : Party G) (u : Use), u ≠ .point false → u ≠ .deal false →
        ((S.holds (T + shift δ) i).streams j).1 u = ((S.holds T i).streams j).1 u := by
      intro j u h1 h2
      simp only [SessionView.holds]
      rcases (S.own i).1.named j with _ | arc
      · simp only [Option.getD_none]
        split_ifs
        · rfl
        · simp [off δ i j u h1 h2]
      · rfl
    have hbody : ∀ b, t.plan.entry t i (S.holds (T + shift δ) i) b = t.plan.entry t i (S.holds T i) b := by
      intro b
      cases b
      · exact (key S hS T δ i (Finset.mem_sdiff.1 hi).2).1
      · funext j
        simp only [Plan.entry, PartyState.curve, hoff _ (.point true) (by decide) (by decide), hoff _ (.deal true) (by decide) (by decide)]
    simp only [dealSent, hk, if_true, hbody]
  · simp only [totalsOf, hk, if_true, totals]
    rw [through_congr (v := fun j => t.plan.points t j (S.holds (T + shift δ) j) false)
      (v' := fun j => t.plan.points t j (S.holds T j) false + vanishing (t.land false) j • cut (t.plan.count t false) δ)
      (fun j hj => (key S hS T δ j (Finset.mem_sdiff.1 (core_plain hn hj).2).2).2 (core_plain hn hj).1), through_add',
      z_through hG ht hn false]
    rfl

def SafeMove (I : SessionId G) (w : World G) : Move G → Prop
  | .reply c r _ => ∀ a ∈ w.runs[c]?, (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I →
      a.transcript.past = [] ∧ (w.tables.lookup I).isSome
  | .abort c => ∀ a ∈ w.runs[c]?, a.transcript.sid ≠ some I
  | _ => True

def fixedMean (g : Oracles) (B : Cheaters G) (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (m : CoordRuns G) (b : B.σ)
    (z : St (later G g)) (bad : Dealt → Prop) : ℝ≥0∞ :=
  Hop.val (step Task.plan (realMode G g)) (fun y z' => if ∃ (p : PreCommit G (PrepResult G)) (h : RoundLog G) (v : View G) (c : Party G → ℕ),
      y.1.1 = .inr (p, h, v, c) ∧ bad (fixedTotals z'.1 (batchTask S key K) c v) then 1 else 0)
    (runsBeside B (earlyTo (batchTask S key K) key 2 ((batchTask S key K).plan.party (batchTask S key K) i) {} {} 0) m b) z

theorem avg_finset_sum {β ι : Type} (p : PMF β) (s : Finset ι) (f : ι → β → ℝ≥0∞) :
    avg p (fun a => ∑ n ∈ s, f n a) = ∑ n ∈ s, avg p (f n) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

variable {g : Oracles} {B : Cheaters G} {S : List (Party G)} {i : Party G} {key : KeyInfo} {K : Size} {m : CoordRuns G} {b : B.σ} {z : St (later G g)}
theorem fixedMean_any {ι : Type} (s : Finset ι) (bad : Dealt → Prop) (part : ι → Dealt → Prop) (h : ∀ d, bad d → ∃ n ∈ s, part n d) :
    fixedMean g B S i key K m b z bad ≤ ∑ n ∈ s, fixedMean g B S i key K m b z (part n) := by
  unfold fixedMean Hop.val
  rw [← avg_finset_sum]
  refine Shared.Gauss.Tool.Hyb.avg_mono _ fun r => ?_
  dsimp only
  split_ifs with h1
  · obtain ⟨p, h', v, c, e, hb⟩ := h1
    obtain ⟨n, hn, h0⟩ := h _ hb
    refine le_trans ?_ (Finset.single_le_sum (f := fun n => if ∃ (p : PreCommit G (PrepResult G)) (h : RoundLog G)
      (v : View G) (c : Party G → ℕ), r.1.1.1 = .inr (p, h, v, c) ∧
      part n (fixedTotals r.2.1 (batchTask S key K) c v) then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hn)
    show (1 : ℝ≥0∞) ≤ if _ then 1 else 0
    rw [if_pos ⟨p, h', v, c, e, h0⟩]
  · exact zero_le
theorem fixedMean_or (bad x y : Dealt → Prop) (h : ∀ d, bad d → x d ∨ y d) :
    fixedMean g B S i key K m b z bad ≤ fixedMean g B S i key K m b z x + fixedMean g B S i key K m b z y := by
  have := fixedMean_any (g := g) (B := B) (S := S) (i := i) (key := key) (K := K) (m := m) (b := b) (z := z) Finset.univ bad
    (fun e : Bool => if e then x else y) fun d hd => (h d hd).elim (fun e => ⟨true, by simp, e⟩) fun e => ⟨false, by simp, e⟩
  simpa using this

end MoulinHelped.Find
