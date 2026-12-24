import SeedEngine.Specified.Proof.HopsBookSteps
/-! Pages under uniform keys against pages of their own, which are laid out under the keys when these are asked. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Book
open St Keyed.Proof
variable {O P K No Page α σ : Type} {RO : O → Type} [Fintype P] [Fintype K] [Nonempty K] [Fintype No] [Fintype Page] [Nonempty Page]
  {r : P → Reach No} [Fintype ((i : P) → Fin (r i).keys → K)] [Fintype ((i : P) → (r i).Pages Page)] [Fintype (K × No → Page)]

/-- The mean over the keys and pages that are still free, on good keys. -/
def avg (s : St K Page r) (F : ((i : P) → Fin (r i).keys → K) → (K × No → Page) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif ((i : P) → Fin (r i).keys → K)) fun d => mean (unif (K × No → Page)) fun g =>
    ind (s.Good (s.keys d)) * F (s.keys d) (s.pages (s.keys d) g)

variable {s : St K Page r} {F F' : ((i : P) → Fin (r i).keys → K) → (K × No → Page) → ℝ≥0∞}

theorem avg_congr (e : ∀ d g, s.Good (s.keys d) → F (s.keys d) (s.pages (s.keys d) g) = F' (s.keys d) (s.pages (s.keys d) g)) :
    avg s F = avg s F' :=
  mean_congr _ fun d _ => mean_congr _ fun g _ => by
    by_cases h : s.Good (s.keys d)
    · rw [e d g h]
    · rw [ind_neg h, zero_mul, zero_mul]

theorem avg_mean {β : Type} (p : PMF β) (F : β → ((i : P) → Fin (r i).keys → K) → (K × No → Page) → ℝ≥0∞) :
    avg s (fun d g => mean p fun b => F b d g) = mean p fun b => avg s (F b) := by
  simp only [avg, ← mean_mul]
  rw [mean_comm p]
  exact mean_congr _ fun d _ => mean_comm _ _ _

/-- One step: off the event E on keys, some pages are drawn afresh. -/
theorem avg_step (h1 : ∀ d g, F d g ≤ 1) {β : Type} (μ : PMF β) (E : ((i : P) → Fin (r i).keys → K) → Prop) {s' : β → St K Page r}
    (tw : ((i : P) → Fin (r i).keys → K) → β → (K × No → Page) → K × No → Page) (same : ∀ v d, (s' v).keys d = s.keys d)
    {ε : ℝ≥0∞} (rare : mean (unif ((i : P) → Fin (r i).keys → K)) (fun d => ind (E (s.keys d))) ≤ ε)
    (off : ∀ d, s.Good d → ¬ E d → (∀ φ : (K × No → Page) → ℝ≥0∞,
      mean (unif (K × No → Page)) φ = mean μ fun v => mean (unif (K × No → Page)) fun g => φ (tw d v g)) ∧
      ∀ v, (s' v).Good d ∧ ∀ g, s.pages d (tw d v g) = (s' v).pages d g) :
    avg s F ≤ mean μ (fun v => avg (s' v) F) + ε := by
  simp only [avg, same]
  rw [mean_comm μ]
  refine le_trans ?_ (add_le_add_right rare _)
  rw [← mean_add]
  refine mean_mono _ fun d _ => ?_
  by_cases e : E (s.keys d)
  · rw [ind_pos e]
    exact le_add_left (mean_le_one _ fun g => mul_le_one' (ind_le_one _) (h1 _ _))
  by_cases g : s.Good (s.keys d)
  · refine le_add_right (le_of_eq ?_)
    rw [(off _ g e).1]
    refine mean_congr _ fun v _ => mean_congr _ fun t _ => ?_
    rw [ind_pos g, ind_pos ((off _ g e).2 v).1, ((off _ g e).2 v).2]
  · simp only [ind_neg g, zero_mul, mean_const, zero_le]

theorem avg_touch (h1 : ∀ d g, F d g ≤ 1) {i : P} (a : i ∉ s.asked) (a' : i ∉ s.hid) :
    avg s F ≤ mean (unif ((r i).Pages Page)) (fun v => avg (s.touch i v) F) +
      (r i).keys * (((s.size + (r i).keys : ℕ) : ℝ≥0∞) / Fintype.card K) := by
  refine avg_step (s' := s.touch i) h1 (unif ((r i).Pages Page)) (fun d => ¬ (Injective (d i) ∧ ∀ k, d i k ∉ s.taken d))
    (fun d v g => bookLay (r i) (d i) v g) (fun _ _ => rfl) ?_ fun d g e => ?_
  swap
  · have new := not_not.1 e
    exact ⟨mean_lay new.1, fun v => ⟨good_touch g new v, pages_touch g a' new v⟩⟩
  rw [mean_unif_update (Y := fun j => Fin (r j).keys → K) i, mean_comm]
  refine mean_le _ fun d _ => ?_
  have e (κ) : s.taken (s.keys (update d i κ)) = s.taken (s.keys d) := by
    refine congrArg (s.seen ∪ ·) (biUnion_congr rfl fun j hj => ?_)
    have : j ≠ i := fun c => a' (c ▸ hj)
    simp only [keys, update_of_ne this]
  simp only [e, keys_free a, update_self]
  refine (keys_rare _).trans ?_
  rw [Fintype.card_fin]
  gcongr
  exact card_taken

theorem avg_see (h1 : ∀ d g, F d g ≤ 1) (ok : s.Ok) (κ : K) :
    avg s F ≤ mean (unif (K × No → Page)) (fun g => avg (s.see κ g) F) + (s.size : ℝ≥0∞) / Fintype.card K := by
  refine avg_step (s' := s.see κ) h1 (unif (K × No → Page)) (fun d => ∃ i ∈ s.hid, ∃ k ∈ (univ : Finset (Fin (r i).keys)), d i k = κ)
    (fun _ v g => mix {κ} v g) (fun _ _ => rfl) ?_ fun d g e => ⟨mean_mix {κ}, fun v => ?_⟩
  · refine (mean_ind_exists_le _ _ _).trans ((sum_le_sum (g := fun i => ((r i).keys : ℝ≥0∞) / Fintype.card K) fun i hi => ?_).trans ?_)
    · refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ ((1 : ℕ) / (Fintype.card K : ℝ≥0∞)) fun k _ => ?_).trans_eq ?_)
      · rw [mean_unif_update (Y := fun j => Fin (r j).keys → K) i, mean_comm]
        refine mean_le _ fun d _ => ?_
        simp only [keys_free fun c => (ok i c).1 hi, update_self]
        exact one_rare k (fun _ => {κ}) (fun _ _ => rfl) fun _ => (Set.encard_singleton κ).le
      · rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, mul_one_div]
    · simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum]
      gcongr
      exact Nat.le_add_right _ _
  · have new (i) (hi : i ∈ s.hid) (k) : d i k ≠ κ := fun c => e ⟨i, hi, k, mem_univ _, c⟩
    exact ⟨good_see g new v, pages_see new v⟩

theorem avg_ask (ok : s.Ok) {i : P} (a : i ∈ s.hid) : avg s F ≤ mean (unif (Fin (r i).keys → K)) fun κ =>
    mean (unif (K × No → Page)) fun g => if Injective κ ∧ ∀ k, κ k ∉ s.seen then avg (s.ask i κ g) F else 0 := by
  have n : i ∉ s.asked := fun c => (ok i c).1 a
  unfold avg
  rw [mean_unif_update (Y := fun j => Fin (r j).keys → K) i]
  refine mean_mono _ fun κ _ => ?_
  have at' (d) : s.keys (update d i κ) i = κ := (keys_free n).trans (update_self ..)
  split_ifs with new
  · rw [mean_comm (unif (K × No → Page))]
    refine mean_mono _ fun d _ => ?_
    rw [mean_mix (univ.image κ)]
    refine mean_mono _ fun g _ => mean_mono _ fun g' _ => ?_
    rw [← keys_ask n g]
    have := at' d
    generalize s.keys (update d i κ) = d' at this
    subst this
    by_cases c : s.Good d'
    · rw [ind_pos c, ind_pos (good_ask c a g), pages_ask c a]
    · simp only [ind_neg c, zero_mul, zero_le]
  · have bad (d) : ¬ s.Good (s.keys (update d i κ)) := fun c => new ⟨at' d ▸ c.one a, fun k => at' d ▸ c.2 i a k⟩
    simp only [ind_neg (bad _), zero_mul, mean_const, zero_le]

variable (h : (c : O) → σ → PMF (RO c × σ)) (φ : α → ℝ≥0∞)

/-- The value of a run on keys and pages. -/
def left (D : Prog (O ⊕ BookAsk P K) (Two RO (BookAsk.Ans Page r)) α) (u : σ) (d : (i : P) → Fin (r i).keys → K)
    (τ : K × No → Page) : ℝ≥0∞ := mean (lawWith h (D.via (bookChained r d τ)) u) fun a => φ a.1

/-- The value of a run on pages of their own, with what is fixed so far. -/
def right (D : Prog (O ⊕ BookAsk P K) (Two RO (BookAsk.Ans Page r)) α) (u : σ) (s : St K Page r) : ℝ≥0∞ :=
  mean (unif ((i : P) → Fin (r i).keys → K)) fun d => mean (unif (K × No → Page)) fun g =>
    mean (unif ((i : P) → (r i).Pages Page)) fun t =>
      mean (lawWith h (D.serve (bookApart r (s.keys d) (s.tails t)) (s.book g)) u) fun a => φ a.1.1

variable {h φ} {D : Prog (O ⊕ BookAsk P K) (Two RO (BookAsk.Ans Page r)) α} {u : σ}

theorem right_touch {i : P} (a : i ∉ s.asked) (a' : i ∉ s.hid) :
    right h φ D u s = mean (unif ((r i).Pages Page)) fun v => right h φ D u (s.touch i v) := by
  unfold right
  rw [mean_comm (unif ((r i).Pages Page))]
  refine mean_congr _ fun d _ => ?_
  rw [mean_comm (unif ((r i).Pages Page))]
  refine mean_congr _ fun g _ => ?_
  rw [mean_unif_update (Y := fun j => (r j).Pages Page) i]
  simp only [tails_touch a a']
  rfl

theorem right_see (κ : K) : right h φ D u s = mean (unif (K × No → Page)) fun g => right h φ D u (s.see κ g) := by
  unfold right
  rw [mean_comm (unif (K × No → Page))]
  refine mean_congr _ fun d _ => ?_
  rw [mean_mix {κ}]
  simp only [book_see]
  rfl

theorem right_ask (ok : s.Ok) {i : P} (a : i ∈ s.hid)
    (f : BookAsk.Ans Page r (.keys i) → Prog (O ⊕ BookAsk P K) (Two RO (BookAsk.Ans Page r)) α) :
    right h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr (.keys i)) >>= f) u s = mean (unif (Fin (r i).keys → K)) fun κ =>
      mean (unif (K × No → Page)) fun g => right h φ (f (κ, fun k no => (s.ask i κ g).b (κ k, no))) u (s.ask i κ g) := by
  have n : i ∉ s.asked := fun c => (ok i c).1 a
  unfold right
  rw [mean_unif_update (Y := fun j => Fin (r j).keys → K) i]
  refine mean_congr _ fun κ _ => ?_
  rw [mean_comm (unif (K × No → Page))]
  refine mean_congr _ fun d _ => ?_
  rw [mean_mix (univ.image κ)]
  refine mean_congr _ fun g _ => mean_congr _ fun g' _ => mean_congr _ fun t _ => ?_
  have e₁ : s.keys (update d i κ) i = κ := (keys_free n).trans (update_self ..)
  have e₂ : s.tails t i = s.w i := if_pos (.inr a)
  have e₃ (k no) : (s.ask i κ g).book g' (κ k, no) = (s.ask i κ g).b (κ k, no) := book_seen (y := (κ k, no)) (seen_ask g k) g'
  simp only [serve_seq, serve_call, bookApart, pure_bind, e₁, e₂, book_ask, e₃]
  rw [keys_ask n g, tails_ask (κ := κ) a g]

theorem step_le {a b : ℝ≥0∞} {n q m c : ℕ} (pos : c ≤ n) (hm : m ≤ q)
    (e : a ≤ b + (n - c : ℕ) * (q / Fintype.card K) + c * (m / Fintype.card K)) : a ≤ b + n * (q / Fintype.card K) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' pos
  refine e.trans ?_
  rw [Nat.add_sub_cancel, Nat.cast_add, add_mul, add_assoc]
  gcongr

theorem run_tables (hφ : ∀ a, φ a ≤ 1) {n q : ℕ} (hn : D.Spent (bookWeight r) n) (size : s.size + n ≤ q) (ok : s.Ok) :
    avg s (left h φ D u) ≤ right h φ D u s + n * (q / Fintype.card K) := by
  induction D using Prog.induction_do generalizing n u s with
  | hp a =>
    refine le_add_right ?_
    simp only [avg, left, right, via_pure, serve_pure, mean_lawWith_pure, mean_const]
    exact mean_le _ fun _ _ => mul_le_of_le_one_left' (ind_le_one _)
  | hs β p f ih =>
    have l : left h φ (sample p >>= f) u = fun d g => mean p fun b => left h φ (f b) u d g := by
      funext d g; simp only [left, via_bind, via_sample, mean_lawWith_sample_seq]
    have r' : right h φ (sample p >>= f) u s = mean p fun b => right h φ (f b) u s := by
      simp only [right, serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq, mean_comm p]
    rw [l, r', avg_mean, ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hn b) size ok
  | hc x f ih =>
    have one (D : Prog (O ⊕ BookAsk P K) (Two RO (BookAsk.Ans Page r)) α) d g : left h φ D u d g ≤ 1 := mean_le_one _ fun _ => hφ _
    rcases x with y | x
    · have l : left h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inl y) >>= f) u =
          fun d g => mean (h y u) fun a => left h φ (f a.1) a.2 d g := by
        funext d g; simp only [left, via_bind, via_call, bookChained, mean_lawWith_call_seq]
      have r' : right h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inl y) >>= f) u s =
          mean (h y u) fun a => right h φ (f a.1) a.2 s := by
        simp only [right, serve_seq, serve_call, bookApart, bind_map_left, mean_lawWith_call_seq, mean_comm (h y u)]
      rw [l, r', avg_mean, ← mean_add_const]
      exact mean_mono _ fun a _ => ih a.1 (hn.2 a.1) size ok
    have pos : bookWeight (O := O) r (.inr x) ≤ n := hn.1
    have hk (a) : (f a).Spent (bookWeight r) (n - bookWeight (O := O) r (.inr x)) := hn.2 a
    -- a call at a point may take the point as one whose pages are fixed
    have touch (i : P) (w : bookWeight (O := O) r (.inr x) = (r i).keys)
        (k : ∀ s : St K Page r, s.size + (n - (r i).keys) ≤ q → s.Ok → i ∈ s.asked ∨ i ∈ s.hid →
          avg s (left h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr x) >>= f) u) ≤
            right h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr x) >>= f) u s + (n - (r i).keys : ℕ) * (q / Fintype.card K)) :
        avg s (left h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr x) >>= f) u) ≤
          right h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr x) >>= f) u s + n * (q / Fintype.card K) := by
      rw [w] at pos
      by_cases hi : i ∈ s.asked ∨ i ∈ s.hid
      · exact step_le pos (m := 0) (Nat.zero_le _) (le_add_right (k s (by omega) ok hi))
      · obtain ⟨a, a'⟩ := not_or.1 hi
        refine step_le pos (m := s.size + (r i).keys) (by omega) ((avg_touch (one _) a a').trans ?_)
        rw [right_touch a a', ← mean_add_const (unif ((r i).Pages Page)) _ ((n - (r i).keys : ℕ) * _)]
        exact add_le_add_left (mean_mono _ fun v _ => k (s.touch i v) (by rw [size_touch a']; omega) (ok_touch ok a v)
          (.inr (mem_insert_self ..))) _
    rcases x with i | i | κ
    · refine touch i rfl fun s size ok hi => ?_
      rw [avg_congr (F' := left h φ (f (s.w i)) u) fun d g e => by
        have : (fun k p => s.pages (s.keys d) g (s.keys d i k, (r i).number k p)) = s.w i := by
          funext k p
          rcases hi with a | a
          · rw [keys_asked a]
            exact (pages_seen (y := (s.e i k, _)) ((ok i a).2.1 k) g).trans ((ok i a).2.2 k p)
          · exact pages_hid e a g k p
        simp only [left, via_bind, via_call, bookChained, pure_bind, this]]
      refine (ih (s.w i) (hk _) size ok).trans_eq ?_
      have e (t) : s.tails t i = s.w i := if_pos hi
      simp only [right, serve_seq, serve_call, bookApart, pure_bind, e, bookWeight]
    · refine touch i rfl fun s size ok hi => ?_
      have key (s : St K Page r) (size : s.size + (n - (r i).keys) ≤ q) (ok : s.Ok) (a : i ∈ s.asked) :
          avg s (left h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr (.keys i)) >>= f) u) ≤
            right h φ (f (s.e i, fun k no => s.b (s.e i k, no))) u s + (n - (r i).keys : ℕ) * (q / Fintype.card K) := by
        rw [avg_congr (F' := left h φ (f (s.e i, fun k no => s.b (s.e i k, no))) u) fun d g _ => by
          have e (k no) : s.pages (s.keys d) g (s.e i k, no) = s.b (s.e i k, no) := pages_seen (y := (s.e i k, no)) ((ok i a).2.1 k) g
          simp only [left, via_bind, via_call, bookChained, pure_bind, keys_asked a, e]]
        exact ih _ (hk _) size ok
      rcases hi with a | a
      · refine (key s size ok a).trans_eq ?_
        have e (t) : s.tails t i = s.w i := if_pos (.inl a)
        have e' (g k no) : s.book g (s.e i k, no) = s.b (s.e i k, no) := book_seen (y := (s.e i k, no)) ((ok i a).2.1 k) g
        simp only [right, serve_seq, serve_call, bookApart, pure_bind, keys_asked a, e, lay_asked ok a, e']
      · refine (avg_ask ok a).trans ?_
        rw [right_ask ok a, ← mean_add_const]
        refine mean_mono _ fun κ _ => ?_
        rw [← mean_add_const]
        refine mean_mono _ fun g _ => ?_
        split_ifs with new
        · have := key (s.ask i κ g) (by have := size_ask (κ := κ) a g; omega) (ok_ask ok new g) (mem_insert_self ..)
          rwa [show (s.ask i κ g).e i = κ by simp only [St.ask, update_self]] at this
        · exact zero_le
    have key (s : St K Page r) (size : s.size + (n - 1) ≤ q) (ok : s.Ok) (a : κ ∈ s.seen) :
        avg s (left h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr (.column κ)) >>= f) u) ≤
          right h φ (call (R := Two RO (BookAsk.Ans Page r)) (.inr (.column κ)) >>= f) u s + (n - 1 : ℕ) * (q / Fintype.card K) := by
      rw [avg_congr (F' := left h φ (f fun no => s.b (κ, no)) u) fun d g _ => by
        have e (no) : s.pages (s.keys d) g (κ, no) = s.b (κ, no) := pages_seen (y := (κ, no)) a g
        simp only [left, via_bind, via_call, bookChained, pure_bind, e]]
      refine (ih _ (hk _) size ok).trans_eq ?_
      have e (g no) : s.book g (κ, no) = s.b (κ, no) := book_seen (y := (κ, no)) a g
      simp only [right, serve_seq, serve_call, bookApart, pure_bind, e, bookWeight]
    replace pos : 1 ≤ n := pos
    refine step_le pos (m := s.size) (by omega) ((avg_see (one _) ok κ).trans ?_)
    rw [right_see κ, ← mean_add_const (unif (K × No → Page)) _ ((n - 1 : ℕ) * _), Nat.cast_one, one_mul]
    exact add_le_add_left (mean_mono _ fun g _ => key (s.see κ g) (by have := size_see (s := s) κ g; omega) (ok_see ok κ g)
      (mem_insert_self ..)) _
end Book

theorem hopsBook : HopsBook := by
  intro O P K No Page α σ RO _ _ _ _ _ _ r _ _ _ h u φ hφ D n hn
  let s : Book.St K Page r := ⟨∅, ∅, ∅, Classical.arbitrary _, Classical.arbitrary _, Classical.arbitrary _⟩
  have k (d) : s.keys d = d := funext fun i => if_neg (notMem_empty i)
  have t (t) : s.tails t = t := funext fun i => if_neg fun c => c.elim (notMem_empty i) (notMem_empty i)
  have b (g) : s.book g = g := funext fun y => Book.mix_not (notMem_empty _)
  have p (d g) : s.pages d g = g := funext fun y => (Book.St.pages_off (fun x c => absurd c (notMem_empty _)) g).trans (congrFun (b g) y)
  have good (d) : s.Good d := ⟨fun i c => absurd c (notMem_empty _), fun i c => absurd c (notMem_empty _)⟩
  have := Book.run_tables (h := h) (u := u) (s := s) (q := n) hφ hn (by simp [s, Book.St.size]) fun i c => absurd c (notMem_empty _)
  simpa only [Book.avg, Book.left, Book.right, k, t, b, p, ind_pos (good _), one_mul] using this

end SeedEngine.Specified.Proof
