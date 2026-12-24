import LowerBounds.Generic.Dispersed.Proof.Hit
import LowerBounds.Generic.Dispersed.Proof.Tables
/-! # The games of the reductions as means over one run -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ : Type} (A : ω.Opener)

/-- The law of the signer on uniform coins. -/
def coinLaw (sk : S.Γ.SK) (mu : Bytes) : PMF (Option S.Γ.Sig) := (unif S.Coins).map fun c => S.signMu sk c mu
abbrev Test (ω : Wrap S F) := S.Γ.PK × S.Γ.SK → (Bytes × S.Γ.Sig) × ω.Book → ℝ≥0∞
/-- The mean of a test of the final pair and the book, over keys and one run. -/
def avg (hide : Option ℕ) (bl : Blocks F τ) (t : τ) (φ : ω.Test) : ℝ≥0∞ :=
  mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta => mean (unif (Fin ω.N → Key F)) fun ks =>
    mean (lawWith (ω.top A.corrupt ks (drawn k.1 (coinLaw k.2)) bl (fresh _ _) hide k.1) (A.run (k.1, eta, ω.held A.corrupt ks))
      (ω.start, fun _ => none, t)) fun r => φ k (r.1, r.2.1)
variable (hide : Option ℕ) (bl : Blocks F τ) (t : τ)
theorem avg_add (φ φ' : ω.Test) : (ω.avg A hide bl t fun k r => φ k r + φ' k r) = ω.avg A hide bl t φ + ω.avg A hide bl t φ' := by
  simp only [avg, mean_add]
theorem avg_mul (c : ℝ≥0∞) (φ : ω.Test) : (ω.avg A hide bl t fun k r => c * φ k r) = c * ω.avg A hide bl t φ := by
  simp only [avg, mean_mul]
theorem avg_const (c : ℝ≥0∞) : (ω.avg A hide bl t fun _ _ => c) = c := by simp only [avg, mean_const]
theorem avg_sum {ι : Type} (s : Finset ι) (φ : ι → ω.Test) :
    (ω.avg A hide bl t fun k r => ∑ i ∈ s, φ i k r) = ∑ i ∈ s, ω.avg A hide bl t (φ i) := by simp only [avg, mean_sum]

/-- Each entry holds a message in the format. -/
def Entered {ω : Wrap S F} (bk : ω.Book) : Prop := ∀ mu e, bk.kept mu = some e → ω.formed e.msg
theorem Move.entered {ω : Wrap S F} {C pk} {bk bk' : ω.Book} {x} (m : ω.Move C pk bk x bk') (h : Entered bk) : Entered bk' := by
  cases m with
  | enter t e a x => intro mu e he; rcases kept_record he with ⟨-, rfl⟩ | ⟨-, he⟩; exacts [t.1, h _ _ he]
  | _ => exact h
theorem avg_mono {n : ℕ} (hA : ω.Values A n) {φ φ' : ω.Test}
    (h : ∀ k r, ω.Sound r.2 → Entered r.2 → r.2.count ≤ n → φ k r ≤ φ' k r) : ω.avg A hide bl t φ ≤ ω.avg A hide bl t φ' := by
  refine mean_mono _ fun k _ => mean_mono _ fun eta _ => mean_mono _ fun ks _ => mean_mono _ fun r hr => ?_
  have := lawWith_inv (Inv := fun s : ω.St τ => ω.Sound s.1 ∧ Entered s.1) (fun x s hs r hr =>
    have m := ω.top_move A.corrupt ks _ bl _ hide k.1 x s r hr
    ⟨m.sound hs.1, m.entered hs.2⟩) _ ⟨ω.sound_start, by simp [Entered, start]⟩ r hr
  exact h k _ this.1 this.2 (count_le (ω.top_move A.corrupt ks _ bl _ hide k.1) _ (hA (k.1, eta, _)) (by simp [start]) r hr)
theorem avg_le_one {φ : ω.Test} (h : ∀ k r, φ k r ≤ 1) : ω.avg A hide bl t φ ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => h _ _
theorem avg_ne_top {φ : ω.Test} (h : ∀ k r, φ k r ≤ 1) : ω.avg A hide bl t φ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (ω.avg_le_one A hide bl t h)

theorem toReal_avg_sum {ι : Type} (s : Finset ι) {φ : ι → ω.Test} (h : ∀ i k r, φ i k r ≤ 1) :
    ∑ i ∈ s, (ω.avg A hide bl t (φ i)).toReal = (ω.avg A hide bl t fun k r => ∑ i ∈ s, φ i k r).toReal := by
  rw [avg_sum, ENNReal.toReal_sum fun i _ => ω.avg_ne_top A hide bl t (h i)]

theorem signs_eq (hS : S.Hedged) {k} (hk : k ∈ (law S.Γ.keygen).support) :
    (fun m => lawWith nil (S.Γ.sign k.2 m)) = drawn k.1 (coinLaw k.2) := by
  funext m u; rw [lawWith_nil, hS k hk]; rfl
/-- A closed game that makes a key and runs G5. -/
theorem closed_mean (hS : S.Hedged) {β : Type} (f : S.Γ.PK × S.Γ.SK → (Bytes × S.Γ.Sig) × ω.Book → Game β) (ψ : β → ℝ≥0∞) :
    (mean (lawWith nil (do
      let k ← S.Γ.keygen
      let r ← ω.ideal (S.Γ.sign k.2) (fun _ => pure 0) none A k.1
      f k r) ()) fun r => ψ r.1) = ω.avg A none noBlocks () fun k r => mean (law (f k r)) ψ := by
  rw [mean_lawWith_seq, lawWith_nil, mean_map]
  refine mean_congr _ fun k hk => ?_
  rw [mean_lawWith_seq, ideal_mean, signs_eq hS hk]
  refine congrArg _ (funext fun eta => congrArg _ (funext fun ks => congrArg _ (funext fun r => ?_)))
  exact (congrArg (mean · _) (lawWith_nil _)).trans (mean_map _ _ _)

variable (Λ : Stock S)
/-- The pair that the forger outputs. -/
def forge {ω : Wrap S F} (pk : S.Γ.PK) (r : (Bytes × S.Γ.Sig) × ω.Book) : Bytes × S.Γ.Sig :=
  if ∃ j, r.2.Holds pk r.1.1 j (some r.1.2) then
    ((r.2.seen.find? fun m => m ≠ r.1.1 ∧ S.rep pk m = S.rep pk r.1.1).getD r.1.1, r.1.2) else r.1
/-- This pair is valid, and is in no entry. -/
def Forged {ω : Wrap S F} (pk : S.Γ.PK) (r : (Bytes × S.Γ.Sig) × ω.Book) : Prop :=
  Λ.valid pk (S.rep pk (forge pk r).1) (forge pk r).2 ∧ ω.formed (forge pk r).1 ∧
    ¬ ∃ j, r.2.Holds pk (forge pk r).1 j (some (forge pk r).2)

theorem forged_le (hΛ : Λ.Fits) :
    (ω.avg A none noBlocks () fun k r => ind (Forged Λ k.1 r)).toReal ≤ (only S ω.formed).suf .closed (ω.toSigner A) := by
  let orc : S.Γ.SK → (x : Empty ⊕ Bytes) → List (Bytes × Option S.Γ.Sig) →
      Game (Two (fun _ : Empty => Unit) (fun _ => Option S.Γ.Sig) x × List (Bytes × Option S.Γ.Sig)) := (only S ω.formed).oracle
  have e0 : (only S ω.formed).suf .closed (ω.toSigner A) = Env.closed.Pr (do
      let k ← S.Γ.keygen
      let r ← (ω.ideal (fun msg => call (R := Two (fun _ : Empty => Unit) fun _ => Option S.Γ.Sig) (.inr msg))
        (fun _ => pure 0) none A k.1 >>= fun r => pure (forge k.1 r)).serve (orc k.2) []
      let v ← (· ∧ ω.formed r.1.1) <$> S.Γ.verify k.1 r.1.1 r.1.2
      pure (v ∧ (r.1.1, some r.1.2) ∉ r.2)) := rfl
  rw [e0, pr_closed]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => ind_le_one _) ?_
  rw [mean_lawWith_seq, lawWith_nil, mean_map]
  refine mean_mono _ fun k hk => ?_
  rw [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_seq, ideal_mean]
  refine mean_mono _ fun eta _ => mean_mono _ fun ks _ => ?_
  refine mean_rel_le (fun (s : ω.St Unit) (s' : ω.St (List (Bytes × Option S.Γ.Sig) × Unit)) => s.1 = s'.1 ∧ s.2.1 = s'.2.1 ∧
    ∀ m a, (m, a) ∈ s'.2.2.1 → ∃ j, s.1.Holds k.1 m j a) ?_ ?_ _ ⟨rfl, rfl, by simp⟩
  · rintro c ⟨bk, T, _⟩ ⟨_, _, log, _⟩ ⟨rfl, rfl, hl⟩ ψ ψ' hψ
    dsimp only at hl
    rcases c with ⟨m, B⟩ | y
    · by_cases h : ω.formed m ∧ ω.Names B
      · have n1 : ¬ (none : Option ℕ) = some (num bk (S.rep k.1 m)) := by simp
        rw [mean_top_out _ _ _ _ _ _ _ _ h, mean_top_out _ _ _ _ _ _ _ _ h]
        refine mean_mono _ fun d _ => ?_
        rcases e : bk.kept (S.rep k.1 m) with _ | en
        · have es : lawWith (under nil (orc k.2))
              (call (R := Two (fun _ : Empty => Unit) fun _ => Option S.Γ.Sig) (.inr m)) (log, ()) =
              (coinLaw k.2 (S.rep k.1 m)).map fun a => (a, (m, a) :: log, ()) := by
            have : orc k.2 (.inr m) log = (fun s => (s, (m, s) :: log)) <$> S.Γ.sign k.2 m := by
              exact congrArg (fun p : Game (Option S.Γ.Sig) => (fun s => (s, (m, s) :: log)) <$> p) (if_pos h.1)
            rw [lawWith_call, under, this, lawWith_map]
            simp only [lawWith_nil, hΛ.1 k hk m, PMF.map_comp, coinLaw]
            rfl
          simp only [ω.blocks_off _ n1, drawn, mean_map, mean_pure]
          rw [es, mean_map]
          refine mean_mono _ fun a _ => hψ _ _ _ ⟨rfl, rfl, fun m' a' hm => ?_⟩
          rcases List.mem_cons.1 hm with hm | hm
          · cases hm; exact ⟨bk.count, _, update_self ..⟩
          · obtain ⟨j, x, hx⟩ := hl m' a' hm
            exact ⟨j, x, (Move.enter (C := ∅) h e _ _).kept hx⟩
        · exact hψ _ _ _ ⟨rfl, rfl, hl⟩
      · rw [top_refuse _ _ _ _ _ _ _ _ h, top_refuse _ _ _ _ _ _ _ _ h, mean_pure, mean_pure]
        exact hψ _ _ _ ⟨rfl, rfl, hl⟩
    · by_cases h : ω.Gives A.corrupt y
      · rw [top_token _ _ _ _ _ _ _ _ h, top_token _ _ _ _ _ _ _ _ h, mean_map, mean_map]
        exact mean_mono _ fun d _ => hψ _ _ _ ⟨rfl, rfl, hl⟩
      · rw [top_deny _ _ _ _ _ _ _ _ h, top_deny _ _ _ _ _ _ _ _ h, mean_pure, mean_pure]
        exact hψ _ _ _ ⟨rfl, rfl, hl⟩
  · rintro out ⟨bk, T, _⟩ ⟨_, _, log, _⟩ ⟨rfl, rfl, hl⟩
    simp only [hΛ.2.1, prog_map_eq, prog_pure_bind, mean_lawWith_pure]
    exact ind_mono fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun hm => h3 (hl _ _ hm)⟩

theorem sum_ind_le {ι : Type} (s : Finset ι) {P : ι → Prop} {Q : Prop} (one : ∀ i j, P i → P j → i = j) (h : ∀ i, P i → Q) :
    ∑ i ∈ s, ind (P i) ≤ ind Q := by
  by_cases e : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hp⟩ := e
    rw [sum_eq_single i (fun j _ hj => ind_neg fun hq => hj (one _ _ hq hp)) (fun h => absurd hi h)]
    exact ind_mono (h i)
  · rw [sum_eq_zero fun i hi => ind_neg fun hp => e ⟨i, hi, hp⟩]; exact zero_le
variable {ω}
theorem event_one {C pk i j} {r : (Bytes × S.Γ.Sig) × ω.Book} (h : Event Λ C pk i r) (h' : Event Λ C pk j r) : i = j := by
  obtain ⟨-, ⟨a, x, hx⟩, -⟩ := h
  obtain ⟨-, ⟨a', x', hx'⟩, -⟩ := h'
  rw [hx] at hx'; cases hx'; rfl
theorem other_forged {C pk j} {r : (Bytes × S.Γ.Sig) × ω.Book} (he : Entered r.2)
    (h : Event Λ C pk j r ∧ ¬ r.2.Holds pk r.1.1 j (some r.1.2)) : Forged Λ pk r := by
  obtain ⟨⟨hv, ⟨a, x, hx⟩, -⟩, hn⟩ := h
  have no : ¬ ∃ j, r.2.Holds pk r.1.1 j (some r.1.2) := by
    rintro ⟨j', x', hx'⟩
    rw [hx] at hx'; cases hx'; exact hn ⟨x, hx⟩
  simp only [Forged, forge, if_neg no]
  exact ⟨hv, he _ _ hx, no⟩
theorem win_cases {C pk n} {r : (Bytes × S.Γ.Sig) × ω.Book} (hs : ω.Sound r.2) (hc : r.2.count ≤ n) {a : Option S.Γ.Sig}
    (ha : ∀ e, r.2.kept (S.rep pk r.1.1) = some e → a = e.sig)
    (h : (Λ.valid pk (S.rep pk r.1.1) r.1.2 ∧ ω.formed r.1.1) ∧ ¬ (ω.Signed C r.2.given r.1.1 ∧ a = some r.1.2)) :
    Forged Λ pk r ∨ ∃ j ∈ range n, Event Λ C pk j r ∧ r.2.Holds pk r.1.1 j (some r.1.2) := by
  by_cases e : ∃ j, r.2.Holds pk r.1.1 j (some r.1.2)
  · obtain ⟨j, x, hx⟩ := id e
    rcases ho : r.2.seen.find? fun m => m ≠ r.1.1 ∧ S.rep pk m = S.rep pk r.1.1 with _ | m
    · refine .inr ⟨j, mem_range.2 ((hs.below _ _ hx).trans_le hc), ⟨h.1.1, ⟨_, x, hx⟩, fun m hm hr => ?_,
        fun hg => h.2 ⟨hg, ha _ hx⟩⟩, x, hx⟩
      by_contra hne
      simpa [hne, hr] using List.find?_eq_none.1 ho m hm
    · have hm := List.find?_some ho
      simp only [decide_eq_true_eq] at hm
      left
      simp only [Forged, forge, if_pos e, ho, Option.getD_some, hm.2]
      refine ⟨h.1.1, hs.formed m (List.mem_of_find?_eq_some ho), ?_⟩
      rintro ⟨j', x', hx'⟩
      rw [hm.2, hx] at hx'; cases hx'; exact hm.1 rfl
  · left
    simp only [Forged, forge, if_neg e]
    exact ⟨h.1.1, h.1.2, e⟩
variable (ω)

/-- A win in G5 is a forgery or one of the events `Same_j`. -/
theorem last_le (hΛ : Λ.Fits) {n : ℕ} (hA : ω.Values A n) : Env.closed.Pr (ω.last A) ≤
    (ω.avg A none noBlocks () fun k r => ind (Forged Λ k.1 r)).toReal +
      ∑ j ∈ range n, (ω.avg A none noBlocks () fun k => same A.corrupt k.1 Λ j).toReal := by
  rw [pr_closed, ω.toReal_avg_sum A _ _ _ _ (φ := fun j k => same A.corrupt k.1 Λ j) fun _ _ _ => ind_le_one _]
  refine Common.toReal_le_add (ω.avg_ne_top A _ _ _ fun _ _ => ind_le_one _) ?_ ?_
  · rw [avg_sum]; exact ENNReal.sum_ne_top.2 fun j _ => ω.avg_ne_top A _ _ _ fun _ _ => ind_le_one _
  rw [← avg_add]
  refine (ω.closed_mean A hΛ.1 (fun k r => (r.2.kept (S.rep k.1 r.1.1)).elim (S.Γ.sign k.2 r.1.1) (fun e => pure e.sig) >>= fun sg =>
    ω.wins k.1 A.corrupt r.2.given r.1 sg) ind).trans_le (ω.avg_mono A _ _ _ hA fun k r hs _ hc => ?_)
  rw [law_bind, mean_bind]
  refine mean_le _ fun a ha => ?_
  simp only [wins, only, hΛ.2.1, prog_map_eq, prog_pure_bind, law_pure, mean_pure]
  refine (ind_mono (win_cases Λ hs hc fun e he => ?_)).trans ((ind_or_le _ _).trans (add_le_add le_rfl (ind_exists_mem_le _ _)))
  simpa [he] using ha
theorem other_le {n : ℕ} (hA : ω.Values A n) : ∑ j ∈ range n, (ω.avg A none noBlocks () fun k => other A.corrupt k.1 Λ j).toReal ≤
    (ω.avg A none noBlocks () fun k r => ind (Forged Λ k.1 r)).toReal := by
  rw [ω.toReal_avg_sum A _ _ _ _ (φ := fun j k => other A.corrupt k.1 Λ j) fun _ _ _ => ind_le_one _]
  exact ENNReal.toReal_mono (ω.avg_ne_top A _ _ _ fun _ _ => ind_le_one _) (ω.avg_mono A _ _ _ hA fun k r _ he _ =>
    sum_ind_le _ (fun i j h h' => event_one Λ h.1 h'.1) fun _ => other_forged Λ he)

theorem clash_finds {hash : Bytes → Bytes} {l : List Bytes} (h : ∃ x ∈ l, ∃ x' ∈ l, x ≠ x' ∧ hash x = hash x') :
    (clash hash l).1 ≠ (clash hash l).2 ∧ hash (clash hash l).1 = hash (clash hash l).2 := by
  unfold clash
  generalize e : List.find? _ (l ×ˢ l) = o
  rcases o with _ | p
  · obtain ⟨x, hx, x', hx', h⟩ := h
    simpa [h] using List.find?_eq_none.1 e (x, x') (List.pair_mem_product.2 ⟨hx, hx'⟩)
  · simpa using List.find?_some e
theorem hit_sq (sk : S.Γ.SK) (mu : Bytes) (σ : S.Γ.Sig) : (mean (coinLaw sk mu) fun a => ind (a = some σ)) ^ 2 =
    mean (unif S.Coins) fun c => mean (unif S.Coins) fun c' => ind (S.signMu sk c mu = some σ ∧ S.signMu sk c' mu = some σ) := by
  simp only [coinLaw, mean_map, ind_and, mean_mul, mean_mul_const, sq]
theorem twice_le_one {C pk l j} (r : (Bytes × S.Γ.Sig) × ω.Book) : twice C pk l Λ j r ≤ 1 :=
  mul_le_one' (ind_le_one _) (pow_le_one' (mean_ind_le_one _ _) 2)
theorem twice_le (hΛ : Λ.Fits) {n : ℕ} (hA : ω.Values A n) :
    ∑ j ∈ range n, (ω.avg A none noBlocks () fun k => twice A.corrupt k.1 (coinLaw k.2) Λ j).toReal ≤
      collision .closed (fun x => pure (Λ.hash x)) (ω.toClash Λ A) + 1 / 2 ^ 256 := by
  have card : (Fintype.card S.Coins : ℝ≥0∞)⁻¹ = .ofReal (1 / 2 ^ 256) := by
    rw [← Fintype.card_congr ω.coins, Fintype.card_fun, Fintype.card_congr ω.byte, Fintype.card_fin, Fintype.card_fin, one_div,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [ω.toReal_avg_sum A _ _ _ _ (φ := fun j k => twice A.corrupt k.1 (coinLaw k.2) Λ j) fun _ _ _ => ω.twice_le_one Λ _,
    collision, pr_closed]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) (by positivity) ?_
  simp only [toClash, prog_bind_assoc, prog_pure_bind]
  rw [ω.closed_mean A hΛ.1 _ ind, ← ω.avg_const A none noBlocks () (.ofReal _), ← avg_add]
  refine ω.avg_mono A _ _ _ hA fun k r _ _ _ => ?_
  simp only [twice, ← sum_mul]
  refine (mul_le_of_le_one_left' ((sum_ind_le (Q := True) _ (fun i j => event_one Λ) fun _ _ => trivial).trans (ind_le_one _))).trans ?_
  simp only [hit_sq, law_bind, law_sample, law_pure, mean_bind, mean_pure]
  rw [← mean_add_const]
  refine mean_mono _ fun c _ => ?_
  rw [← card, ← unif_apply c, ← mean_ind_eq, ← mean_add]
  refine mean_mono _ fun c' _ => (ind_mono fun h => ?_).trans (ind_or_le _ _)
  by_cases hc : c' = c
  · exact .inr hc
  · exact .inl (clash_finds (hΛ.2.2 _ _ _ _ _ (Ne.symm hc) h.1 h.2))
end Wrap

end LowerBounds.Generic.Dispersed
