import Aggregate.Flat.Proof.Hashed.Vr
import Aggregate.Honest.Proof.Front
open Aggregate.Hashed.OnVr Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Levels Aggregate.Reader

/-! # The prover for the outer check, and the length of its proof -/

noncomputable section
namespace Aggregate.Honest
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Reader Aggregate.Hashed Aggregate.Hashed.OnVr
open Aggregate.Iop.Fields (K E2 E4)
open Aggregate.Outer (keyCell)

/-! ## Words of paths -/

theorem sibs_length (T : ℕ → Dig) : ∀ Q : List ℕ, (sibs T Q).length + 4 * Q.length = 8 * (ups Q).length
  | [] => rfl
  | [_] => by simp [sibs, ups]
  | a :: b :: l => by
    have h1 := sibs_length T l
    have h2 := sibs_length T (b :: l)
    rw [sibs, ups]
    split_ifs <;> simp only [List.length_cons, List.length_append, List.length_ofFn] at * <;> omega
theorem ups_length : ∀ Q : List ℕ, (ups Q).length ≤ Q.length
  | [] => le_rfl
  | [_] => le_rfl
  | a :: b :: l => by
    have h1 := ups_length l
    have h2 := ups_length (b :: l)
    rw [ups]
    split_ifs <;> simp only [List.length_cons] at * <;> omega
theorem sorted_length {Q : List ℕ} {n : ℕ} (h : Q.Pairwise (· < ·)) (hn : ∀ x ∈ Q, x < n) : Q.length ≤ n := by
  rw [← List.toFinset_card_of_nodup (h.imp ne_of_lt), ← card_range n]
  exact card_le_card fun x hx => mem_range.2 (hn x (List.mem_toFinset.1 hx))
/-- The nodes above t rows in a tree of depth d. -/
def above' (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => above' t d + min t (2 ^ d)
theorem climb_length (T : ℕ → ℕ → Dig) {t : ℕ} : ∀ (n k : ℕ) {Q : List ℕ}, Q.Pairwise (· < ·) → (∀ x ∈ Q, x < 2 ^ n) →
    Q.length ≤ t → (climbWordsT T k n Q).length + 4 * Q.length ≤ 4 * (above' t n + 1)
  | 0, _, Q, h, hn, _ => by simpa [climbWordsT, above'] using sorted_length h hn
  | n + 1, k, Q, h, hn, ht => by
    have lt : ∀ x ∈ ups Q, x < 2 ^ n := fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_ups hx
      have := hn y hy
      omega
    have a := climb_length T n (k + 1) (ups_sorted h) lt ((ups_length Q).trans ht)
    have b := sibs_length (T k) Q
    have c := le_min ((ups_length Q).trans ht) (sorted_length (ups_sorted h) lt)
    rw [climbWordsT, above', List.length_append]
    omega
theorem opened_length (T : ℕ → ℕ → Dig) {t d w : ℕ} (hw : 4 ≤ w) (q : Fin t → Fin (2 ^ d)) {r : ℕ → List Word}
    (hr : ∀ x, (r x).length = w) : ((distinct q).flatMap r).length + (climbWordsT T 0 d (distinct q)).length ≤
      t * (w - 4) + 4 * (above' t d + 1) := by
  have ht : (distinct q).length ≤ t := by
    rw [distinct, length_sort]; exact card_image_le.trans (by simp)
  have a := climb_length T d 0 (Finset.sortedLT_sort _).pairwise
    (fun x hx => by obtain ⟨h, rfl⟩ := OnVr.mem_distinct.1 hx; exact (q h).2) ht
  have b : ((distinct q).flatMap r).length = (distinct q).length * (w - 4) + 4 * (distinct q).length := by
    simp only [List.length_flatMap, hr, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [mul_comm 4, ← mul_add, Nat.sub_add_cancel hw]
  have := Nat.mul_le_mul_right (w - 4) ht
  change _ + 4 * (distinct q).length ≤ _ at a
  change (climbWordsT T 0 d (distinct q)).length + _ ≤ _ at a
  omega

/-! ## The length of the proof -/

variable {O : Type} {P : O → Prop} {key : Fin 8 → Word}
/-- Each proof that the plan reaches meets P. -/
def Safe (P : O → Prop) (p : VPlan O) : Prop := ∀ L π, p.Reaches L π → P π

theorem safe_none : Safe P (.done none) := fun _ _ h => by cases h
theorem draw_safe {C : Type} {gv : ℕ} {d : Decode C} {δ : ℚ} {good : C → Prop} {k : C → OnVr.Acc → VPlan O} {acc : OnVr.Acc}
    (hk : ∀ c acc', acc'.body = acc.body → Safe P (k c acc')) : Safe P (drawPlan key acc gv d δ good k) := by
  rw [drawPlan]
  split
  · exact fun L π ⟨_, _, _, _, _, h⟩ => hk _ _ (by rfl) L π h
  · exact safe_none
theorem tree_safe {tree rowsOf depth} {k : (ℕ → ℕ → Dig) → VPlan O} (hk : ∀ tab, Safe P (k tab)) :
    Safe P (treePlan key tree rowsOf depth k) := fun L π h => let ⟨tab, h, _⟩ := treePlan_reaches h; hk tab L π h
theorem walk_safe {A : Type} {R : A → Prop} {k : A → OnVr.Acc → VPlan O} {B : ℕ}
    (hk : ∀ a acc', acc'.body.length ≤ B → Safe P (k a acc')) : ∀ {p : Prot A} {ss gs ks} {acc : OnVr.Acc},
    acc.body.length + msgWords ss ≤ B → Safe P (walkPlan key R k p ss gs ks acc)
  | .done (some a), _, _, _, acc, h => by rw [walkPlan]; exact hk a acc (by omega)
  | .done none, _, _, _, _, _ => by simp only [walkPlan]; exact safe_none
  | .send _ q, .msg d :: ss, _, _, acc, h => by
    rw [walkPlan]
    split
    · exact walk_safe hk (by simp only [Acc.sent, List.length_append, length_wordsFor, msgWords] at h ⊢; omega)
    · exact safe_none
  | .send .., [], _, _, _, _ => by simp only [walkPlan]; exact safe_none
  | .send .., .draw _ :: _, _, _, _, _ => by simp only [walkPlan]; exact safe_none
  | .chal _ _ q, .draw d :: ss, _ :: _, _ :: _, acc, h => by
    rw [walkPlan]
    split
    · exact draw_safe fun c acc' e => walk_safe hk (by rw [e]; exact h)
    · exact safe_none
  | .chal .., [], _, _, _, _ => by simp only [walkPlan]; exact safe_none
  | .chal .., .msg _ :: _, _, _, _, _ => by simp only [walkPlan]; exact safe_none
  | .chal .., .draw _ :: _, [], _, _, _ => by simp only [walkPlan]; exact safe_none
  | .chal .., .draw _ :: _, _ :: _, [], _, _ => by simp only [walkPlan]; exact safe_none

/-- The most words of rows and paths, from a level with rows of w words on. -/
def hints : ℕ → ℕ → List Lv → ℕ
  | _, _, [] => 0
  | w, before, [lv] => lv.t * (w - 2 - 4) + 4 * (above' lv.t (before - lv.k + lv.rate) + 1)
  | w, before, lv :: lv' :: more => lv.t * (w - 4) + 4 * (above' lv.t (before - lv.k + lv.rate) + 1) +
      hints (2 * 2 ^ lv'.k) (before - lv.k) (lv' :: more)

theorem levels_safe {om0 : (ℕ → E2) → E2} {fin : OnVr.Acc → VPlan O} {B : ℕ} (hf : ∀ acc, acc.body.length ≤ B → Safe P (fin acc)) :
    ∀ {lvs : List Lv} {i before w : ℕ} {f rowsOf tab st ks} {acc : OnVr.Acc} {lv : Lv}, (∀ l ∈ lvs, 2 ≤ l.k) → 6 ≤ w →
    (∀ x, (rowsOf x).length = w) → acc.body.length + msgWords (levelSteps e2 5 before (lv :: lvs)) +
      hints w before (lv :: lvs) ≤ B → Safe P (levelsPlan key om0 fin i before (lv :: lvs) f rowsOf tab st ks acc)
  | [], i, before, w, f, rowsOf, tab, st, ks, acc, lv, _, hw, hr, h => by
    simp only [levelSteps, msgWords_append, msgWords, hints] at h
    rw [levelsPlan]
    refine walk_safe (B := acc.body.length + msgWords (foldSteps e2 5 (lv.k - 1))) (fun st acc₁ h1 => ?_) le_rfl
    split
    swap
    · exact safe_none
    refine draw_safe fun c acc₂ e => walk_safe (fun _ acc₃ h3 => hf acc₃ h3) ?_
    have := opened_length tab (w := w - 2) (by omega) c.2.1 (r := fun x => (rowsOf x).drop 2) fun x => by simp [hr]
    simp only [Acc.hinted, Acc.sent, e, List.length_append, length_wordsFor] at this ⊢
    omega
  | lv' :: rest, i, before, w, f, rowsOf, tab, st, ks, acc, lv, hk, hw, hr, h => by
    simp only [levelSteps, msgWords_append, msgWords, hints] at h
    rw [levelsPlan]
    refine walk_safe (B := acc.body.length + msgWords (foldSteps e2 5 (lv.k - 1))) (fun st acc₁ h1 => ?_) le_rfl
    split
    swap
    · exact safe_none
    refine tree_safe fun tab' => draw_safe fun pt acc₂ e₂ => ?_
    split
    swap
    · exact safe_none
    refine draw_safe fun c acc₃ e₃ => levels_safe hf (fun l hl => hk l (.tail _ hl)) ?_ (length_rowE _ _) ?_
    · have := Nat.pow_le_pow_right two_pos (hk lv' (.head _))
      omega
    · have := opened_length tab (w := w) (by omega) c.2.1 hr
      have e : (WordReading.map (quad.pair (reads e2 lv.k)) fun x => pt0 x.2).w = (quad.pair (reads e2 lv.k)).w := rfl
      simp only [Acc.hinted, Acc.sent, e₂, e₃, List.length_append, length_wordsFor] at this ⊢
      omega

theorem sent_length {M : Type} (acc : OnVr.Acc) (d : Decode M) (m : M) : (acc.sent (wordsFor d m)).body.length = acc.body.length + d.w :=
  List.length_append.trans (congrArg _ (length_wordsFor d m))
theorem run_safe {front ss gs mu cols m lv lvs f ks l} (hk : ∀ l ∈ lvs, 2 ≤ l.k) (hc : 6 ≤ cols) :
    Safe (fun π => π.length ≤ m + 25 + msgWords ss + msgWords (levelSteps e2 5 mu (lv :: lvs)) + hints cols mu (lv :: lvs))
      (runPlan key front ss gs mu cols m lv lvs f ks l) := by
  rw [runPlan]
  refine tree_safe fun tab => draw_safe fun pt acc e => ?_
  split
  swap
  · exact safe_none
  refine walk_safe (B := 25 + msgWords ss) (fun o acc₁ h1 => levels_safe (w := cols)
    (B := 25 + msgWords ss + msgWords (levelSteps e2 5 mu (lv :: lvs)) + hints cols mu (lv :: lvs))
    (fun acc h L π hr => ?_) hk hc (fun x => by rw [row0, List.length_map, List.length_range]) (by omega)) ?_
  · obtain rfl := Option.some.inj hr
    rw [List.length_append, length_block]
    omega
  · rw [sent_length, e, sent_length, sent_length]
    exact le_rfl

/-! ## The prover -/

/-- The most words of a proof. -/
def longest (x : Pin × Kind) : ℕ := (nonceBits x.1.ly x.2 + 63) / 64 + 25 + msgWords (frontSteps e2 e4 x.1.ly) +
  msgWords (levelSteps e2 5 x.2.mu x.2.levels) + hints x.1.cols x.2.mu x.2.levels

/-- The counts that the prover needs of a system. -/
def Counts (x : Pin × Kind) : Prop := let mu := x.2.mu; let lvs := x.2.levels; let gs := frontGrinds x.1.ly x.2.gm
  let all := gs ++ levelGrinds mu lvs; let ks := honestCheck (2 ^ 128) 5 ⟨mu, 0, 0, lvs⟩ (gs.map Iop.pass)
  (gs.length = rounds (frontSteps e2 e4 x.1.ly) ∧ (∀ l ∈ lvs, 0 < l.t ∧ 2 ≤ l.k) ∧ (∀ g ∈ all, width g ≤ 64) ∧ 6 ≤ x.1.cols ∧
    nonceBits x.1.ly x.2 = (gs.map width).sum + ((levelGrinds mu lvs).map width).sum) ∧
  msgWords (frontSteps e2 e4 x.1.ly) + msgWords (levelSteps e2 5 mu lvs) ≤ 100000 ∧
  (∀ l ∈ lvs.head?, 2 ^ (mu - l.k + l.rate + 1) + (1 + (triesAll gs + (triesAll (levelGrinds mu lvs) +
    treeCalls mu lvs))) + 2 ≤ 2 ^ 34) ∧ (∀ δ ∈ ks, 0 ≤ δ ∧ δ ≤ 1) ∧ caps (0 :: all) ks ≤ 1 / 2 ^ 35
instance (x : Pin × Kind) : Decidable (Counts x) := by unfold Counts; infer_instance

theorem zero_above {ly : Layout} (hcut : 64 * 2 ^ ly.lu ∣ ly.top) {W : ℕ → K} (h : ∀ y, ly.top ≤ y → W (ly.phys y) = 0)
    {z : ℕ} (hz : ly.top ≤ z) : W z = 0 := by
  obtain ⟨t, ht⟩ := hcut
  have hU : 0 < 2 ^ ly.lu := by positivity
  generalize hu : 2 ^ ly.lu = U at ht hU
  have ht' : t ≤ z / U / 64 := by
    rw [Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity), mul_comm U, mul_comm t, ← ht]
    exact hz
  have e : ly.phys (z / U % 64 + 64 * (z % U + U * (z / U / 64))) = z := by
    have a : (z / U % 64 + 64 * (z % U + U * (z / U / 64))) / 64 = z % U + U * (z / U / 64) := by omega
    have b : (z / U % 64 + 64 * (z % U + U * (z / U / 64))) % 64 = z / U % 64 := by omega
    rw [Layout.phys, hu, a, b, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ hU,
      Nat.div_eq_of_lt (Nat.mod_lt _ hU), Nat.zero_add, Nat.mod_add_div, Nat.mod_add_div]
  rw [← e]
  refine h _ ?_
  have := Nat.mul_le_mul_left U ht'
  rw [ht, mul_assoc]
  omega

/-- **The prover serves the check** under each key, with fresh cells, counted calls and a proof of bounded length. -/
theorem serves {x : Pin × Kind} (hp : PinOk target x.1 x.2) (hc : ClassOk (2 ^ 128) 5 target x.2)
    (hn : Counts x) (lf : levelsFit x.2.mu x.2.levels = true)
    (fit : AllFit 1280 102 (checkSteps e2 5 x.2 (frontSteps e2 e4 x.1.ly)) ∧
      rounds (checkSteps e2 5 x.2 (frontSteps e2 e4 x.1.ly)) ≤ 241)
    (small : x.1.cols ≤ 64 ∧ 2 ≤ x.2.levels.length ∧ x.2.levels.length ≤ 3 ∧ ∀ l ∈ x.2.levels, 1 ≤ l.k ∧ l.k ≤ 10)
    {Ms} {st id : List Word} (hst : st.length ≤ 2 ^ x.2.sl) (hid : id.length + st.length ≤ 2000) {W : ℕ → K}
    (hW : (x.1.sys x.2.gm Ms (st.map fun w => Fields.word w.val)).Witness W) (b : Cls) (key : Fin 8 → Word) :
    ∃ p : VPlan (List Word), (∀ used, Clear key used 0 0 → p.Fresh used) ∧ p.Cost (2 ^ 34 - 2) ∧ p.Risk (1 / 2 ^ 35) ∧
      ∀ L π, p.Reaches L π → π.length ≤ longest x ∧ ∃ t, t.link.past ≠ none ∧
        (Reader.outerCheck b (x.1.sys x.2.gm Ms (st.map fun w => Fields.word w.val)) x.2 x.1.cols id st π).Ends
          (fun c => L (keyCell key c)) (some t) := by
  obtain ⟨⟨c1, c2, c3, c0, c4⟩, c5, c6, c7, c8⟩ := hn
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, -⟩ := hp
  obtain ⟨pn, mu, sl, gm, _ | ⟨lv, lvs⟩⟩ := x
  · cases small.2.1
  dsimp only at *
  subst h1 h2
  set S := pn.sys gm Ms (st.map fun w => Fields.word w.val) with hS
  have ok : S.Ok := ⟨partsL_eq_zero, h3, h4, h5, h6, h7, h8, by simpa [hS, Pin.sys] using hst, Nat.two_pow_pos _, h9, h10⟩
  have top : pn.cols * 2 ^ (pn.ly.mu - lv.k) = pn.ly.top := h12.1
  have zero : ∀ z, pn.ly.top ≤ z → W z = 0 := fun z => zero_above (Nat.dvd_sub (by
    rw [show 64 * 2 ^ pn.ly.lu = 2 ^ (pn.ly.lu + 6) by ring]; exact pow_dvd_pow 2 h7) h12.2) hW.1
  let f : ℕ → ℕ → K := fun r t => enc (pn.ly.mu - lv.k) (fun j => W (t * 2 ^ (pn.ly.mu - lv.k) + j)) (Fields.cm r)
  have h0 : ∀ r t, pn.cols ≤ t → f r t = 0 := fun r t ht => sum_eq_zero fun j _ => by
    beta_reduce
    rw [zero _ (top ▸ (Nat.mul_le_mul_right _ ht).trans (Nat.le_add_right _ _)), zero_mul]
  have sv := open_each_complete K E2 5 target Fields.cm ⟨pn.ly.mu, 0, 0, lv :: lvs⟩ lv lvs _ _ W f rfl
    (by rw [fintypeCard_E2]; exact hc.2) ⟨fun y hy => zero y ((Nat.sub_le _ _).trans hy), fun _ _ _ _ => rfl⟩
    (front_sv S ok h11 hW)
  rw [fintypeCard_E2] at sv
  have hf : Follows (S.front (Keccak.step3 S.ly)) (frontSteps e2 e4 pn.ly) := follows_front e2 e4 S
  have fit' := fit
  simp only [checkSteps, allFit_append, rounds_append, rounds, List.length_cons] at fit' small
  have ne : lvs ≠ [] := by rintro rfl; simp at small
  let l₀ : Link := ⟨b, none, 0, 0, id ++ 0 :: st.tail⟩
  have td := run_tidy (key := key) (cols := pn.cols) (f := f) (l := l₀) (m := (nonceBits pn.ly ⟨pn.ly.mu, pn.ly.sl, gm, lv :: lvs⟩ + 63) / 64)
    (ks := honestCheck (2 ^ 128) 5 ⟨pn.ly.mu, 0, 0, lv :: lvs⟩ ((frontGrinds pn.ly gm).map Iop.pass))
    hf (fit_levels e2 _ _ lf).1 (by omega) c3 (show 0 + _ < _ by have := fit'.2; omega)
    (by simp only [l₀, List.length_append, List.length_cons, List.length_tail]; unfold Nw; omega)
  refine ⟨_, td.1, cost_mono td.2 (Nat.le_sub_of_add_le (c6 lv rfl)), risk_mono (run_risk hf fit'.1.1.2 c1 lf c7 sv)
    ((riskOf_le _ _ c7).trans (((Rat.cast_le (K := ℝ)).2 c8).trans_eq (by norm_num))), fun L π hr => ⟨?_, ?_⟩⟩
  · exact (run_safe (fun l hl => (c2 l (.tail _ hl)).2) c0 L π hr).trans_eq (by simp only [longest])
  · obtain ⟨a, t, ht⟩ := run_ends hf c1 (fun l hl => (c2 l hl).1) ne h0 c4 (by omega) hr
    replace ht : Yields _ (afterStatement S ⟨pn.ly.mu, pn.ly.sl, gm, lv :: lvs⟩ pn.cols) _ () t := ht
    obtain ⟨_, _, _, a0, -⟩ := after_sound ht rfl (fun _ => ⟨fun _ => rfl, fun _ _ => rfl⟩)
      (small.1.trans (by unfold Nw; omega)) (fit_levels e2 _ _ lf).1 fit.1 small.2.2.2
      ⟨small.2.1, small.2.2.1.trans (by omega)⟩
    refine ⟨t, fun e => by simp [hist, e] at a0, ?_⟩
    rw [Reader.outerCheck, if_pos (by exact a)]
    exact Calls.ends_bind.2 ⟨_, ht, rfl⟩

end Aggregate.Honest
