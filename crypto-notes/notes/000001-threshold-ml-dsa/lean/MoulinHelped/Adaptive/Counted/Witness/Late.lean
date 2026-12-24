import MoulinHelped.Adaptive.Counted.Witness.Short
/-! # The messages after the commit point are short -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Moulin.Engine (nth)
open Front
variable {G : Setup} {α β : Type} {t : Task G} {N B : ℕ} (hs : (participants t).length ≤ 256) (i : Party G)

theorem next {P : α → Prop} {P' : β → Prop} {p : PostCommit G α} {f : α → PostCommit G β} (h : FinePost t N B P p)
    (hf : ∀ a, P a → FinePost t N B P' (f a)) : FinePost t N B P' (p >>= f) := h.bind hf
theorem fine_ask {x : Ask} (h : Asks N B x := by trivial) : FinePost t N B (Served x) (ask x) := ⟨h, fun _ hy => hy⟩
theorem past_byAttempt {V : Type} [Zero V] {l : List ℕ} {n m : ℕ} (x : ℕ → ℕ → V) (h : l.length ≤ 32) (hn : 0 < n := by norm_num)
    (hm : 32 * n ≤ m := by norm_num) : Past m 0 (byAttempt l n x) := fun k hk => by
  rw [byAttempt, List.getElem?_eq_none ((Nat.le_div_iff_mul_le hn).2 ((Nat.mul_le_mul_right _ h).trans (hm.trans hk)))]; rfl
theorem ceilDiv_le (n f : ℕ) : Check.ceilDiv n (f + 1) ≤ n := by
  rcases n with _ | n
  · exact (Nat.div_eq_of_lt (by omega)).le
  · exact Nat.div_le_of_le_mul (by simp only [mul_add, add_mul]; omega)
include hs
theorem fine_plain {a b : OutputShares → Vals} {e : Finset (Party G)} (ha : ∀ o, Short (a o)) (hb : ∀ o, Short (b o)) :
    FinePost t N B (fun _ => True) (exchange { body := fun o => { sum := a o, toCoordinator := b o }, echo := e }) :=
  fine_exchange fun o _ => said_plain hs (ha o) (hb o) past_zero fun _ _ => rfl
theorem fine_openChecked {x : OutputShares → Vals} (h : ∀ o, Outs o → Short (x o)) {y : Step} (hy : Stepped y := by trivial) :
    FinePost t N B (fun _ => True) (openChecked t i x y) :=
  next (fine_listing hs i _ _ h hy) fun _ _ => next (fine_fitted ..) fun _ _ => trivial
theorem fine_openBatched {n : ℕ × ℕ} (h₁ : n.1 ≤ 2 ^ 20) (h₂ : n.2 ≤ 2 ^ 20) (x : OutputShares → Vals) {more : OutputShares → Vals}
    (h : ∀ o, Past (2 ^ 20) 0 (more o)) {y : Step} (hy : Stepped y := by trivial) : FinePost t N B (fun _ => True) (openBatched t i n x more y) := by
  have c (o) : Short (cut n (x o)) := past_cut _ (by omega) (by omega)
  have w (o e) : Short (codeword t.f (cut n (x o)) e) := by
    unfold codeword curve
    exact .sum fun k _ => .smul _ fun g hg => c o _ (hg.trans (by nlinarith))
  have := ceilDiv_le n.1 t.f; have := ceilDiv_le n.2 t.f
  refine next (fine_exchange (fun o _ => ⟨hs, ⟨past_zero, c o, past_zero, fun _ _ => rfl⟩, fun j => ⟨.ite (w o _) past_zero, fun _ => past_zero⟩,
    fun j hj => .inl (if_neg fun u => hj (mem_participants.2 (.inl u))), fun _ _ _ => rfl⟩) hy) fun _ _ => next (fine_fitted ..) fun own _ => ?_
  exact next (fine_listing hs i _ _ fun o _ => .cat _ (h o) (by dsimp only; omega) (by dsimp only; omega)) fun _ _ => next (fine_fitted ..) fun _ _ => trivial
theorem fine_storing (s : Finset (Party G)) {key : KeyInfo} {n : ℕ × ℕ} {x : OutputShares → Vals} (h : key.runNo < N) (h' : key.keyNo < N)
    (h₁ : n.1 ≤ 2 ^ 22 := by norm_num) (h₂ : n.2 ≤ 2 ^ 22 := by norm_num) : FinePost t N B (fun _ => True) (storing s key fun o => cut n (x o)) :=
  next (fine_ask ⟨fun _ => past_cut _ h₁ h₂, h, h'⟩) fun _ _ => next (fine_plain hs (fun _ => past_zero) fun _ => past_zero) fun _ _ =>
    ⟨trivial, fun _ _ => trivial⟩
theorem fine_tagTest (of n : ℕ) (x s) {more : _ → OutputShares → Vals} (h : ∀ r o, Past 16 0 (more r o)) :
    FinePost t N B (fun _ => True) (tagTest t i of n x s more) := by
  have l (k) {y : OutputShares → Vals} (hy : ∀ o, Short (y o)) : FinePost t N B (fun _ => True) (do
      pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0)) :=
    next (fine_listing hs i _ _ fun o _ => hy o) fun _ _ => next (fine_fitted ..) fun _ _ => trivial
  have w (v) : Short (narrow v) := past_narrow _ (by norm_num)
  refine next (l 2 fun _ => w _) fun _ _ => next (l 3 fun o => .cat (n := 32) _ (.cat _ (h _ o) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)) fun _ _ => ?_
  exact next (l 4 fun _ => w _) fun _ _ => next (l 5 fun _ => w _) fun _ _ => by unfold require; split_ifs <;> trivial
theorem fine_keygenFinish (sid : Dig) {no of : ℕ} (h : no < N) (h' : of < N) : FinePost t N B (fun _ => True) (keygenFinish t i sid no of) := by
  refine next (fine_plain hs (fun _ => past_cut _ (by norm_num) (by norm_num)) fun _ => past_zero) fun _ _ => ?_
  refine next (fine_openChecked hs i fun o ho => (ho _).1) fun _ _ => next fine_ask fun _ _ => next fine_ask fun _ _ => ?_
  refine next (fine_openBatched hs i (by norm_num) (by norm_num) _ fun o => .cat (n := 21) _ (past_cut _ le_rfl le_rfl) (by norm_num) (by norm_num)) fun _ _ => ?_
  exact next (fine_require _) fun _ _ => next (fine_require _) fun _ _ =>
    next (fine_tagTest hs i _ _ _ _ fun _ _ => past_zero) fun _ _ => fine_storing hs _ (n := (5912, 2608)) h h'
theorem fine_openMaskedKey (key word told) : FinePost t N B (fun _ => True) (openMaskedKey t i key word told) :=
  next (fine_openBatched hs i (by norm_num) (by norm_num) _ fun _ => past_zero) fun _ _ => next fine_ask fun _ _ => trivial
theorem fine_signing (p : ReadyBatch) {ts : List ℕ} {m : Bytes} (h : ts.length ≤ 32) (h' : ∀ τ ∈ ts, τ < 32) (hm : (code m).size ≤ B) :
    FinePost t N B (fun _ => True) (Adaptive.signing t i p ts m) := by
  have le (q : ℕ → Bool) := (List.length_filter_le q ts).trans h
  refine next (fine_ask hm) fun _ _ => next (fine_plain hs (fun _ => past_zero) fun _ => past_zero) fun _ _ => ?_
  refine next (fine_openBatched hs i (by norm_num) (by dsimp only; omega) _ (fun _ => past_zero) fun τ hτ => if_neg fun u => (h' τ u).not_ge hτ)
    fun _ _ => next fine_ask fun pick hp => next (fine_require _) fun _ _ => ?_
  refine next (fine_openChecked hs i (fun _ _ => past_ofP (past_byAttempt _ (le _))) fun τ hτ => congrArg (Option.map _) (hp τ hτ)) fun _ _ => ?_
  refine next (fine_openChecked hs i (fun _ _ => past_ofP (past_byAttempt _ (le _))) fun τ hτ => ?_) fun _ _ => next (fine_require _) fun _ _ =>
    ⟨fun _ _ => said_plain hs past_zero (past_ofQ (past_byAttempt _ ((List.length_filter_le ..).trans (le _)))) past_zero fun _ _ => rfl, trivial, fun _ _ => trivial⟩
  exact Option.map_eq_none_iff.2 (List.idxOf?_eq_none_iff.2 fun u => (h' τ (List.mem_of_mem_filter u)).not_ge hτ)
theorem fine_resharing {key : KeyInfo} (ρ : ℕ) {no : ℕ} (h : no < N) (h' : key.keyNo < N) : FinePost t N B (fun _ => True) (resharing t i key ρ no) := by
  refine next (fine_plain hs (fun _ => .ite (past_cut _ (by norm_num) (by norm_num))
    (.cat (n := 32) _ (past_cut _ (by norm_num) le_rfl) (by norm_num) (by norm_num))) fun _ => past_zero) fun _ _ => ?_
  exact next (fine_require _) fun _ _ => next (fine_tagTest hs i _ _ _ _ fun _ _ => past_fitSum _ _ _ le_rfl) fun _ _ => fine_storing hs _ h h'
omit hs

/-- Steps of four rounds: each sum and each part that leaves is short, and no share is stored. -/
def Fast (B : ℕ) : PostCommit G α → (α → Prop) → Prop
  | .done b, post => post b | .fail, _ => True
  | .send m k, post => (∀ o, Short (m.body o).sum) ∧ (∀ v, Short (m.shown v)) ∧ Stepped m.step ∧ ∀ r l, Fast B (k r l) post
  | .ask x k, post => Asks 0 B x ∧ ∀ y, Served x y → Fast B (k y) post
theorem Fast.bind {P : α → Prop} {P' : β → Prop} {f : α → PostCommit G β} : ∀ {p : PostCommit G α}, Fast B p P → (∀ a, P a → Fast B (f a) P') → Fast B (p >>= f) P'
  | .done a, h, hf => hf a h
  | .fail, _, _ => trivial
  | .send _ _, h, hf => ⟨h.1, h.2.1, h.2.2.1, fun r l => (h.2.2.2 r l).bind hf⟩
  | .ask _ _, h, hf => ⟨h.1, fun y hy => (h.2 y hy).bind hf⟩
theorem fast_ask {x : Ask} (h : Asks 0 B x) : Fast B (ask (G := G) x) (Served x) := ⟨h, fun _ hy => hy⟩
theorem fast_summed {l : List ℕ} (h : l.length ≤ 32) {n : ℕ × ℕ} (h₁ : n.1 ≤ 2 ^ 17) (h₂ : n.2 ≤ 2 ^ 17) {x own holds} {y : Step} (hy : Stepped y) :
    Fast B (summed (G := G) l n x y own holds) fun _ => True :=
  have c (v) : Short (MoulinMajority.cut (n.1 * l.length, n.2 * l.length) v) := past_cut _ ((Nat.mul_le_mul h₁ h).trans (by norm_num)) ((Nat.mul_le_mul h₂ h).trans (by norm_num))
  ⟨fun _ => c _, fun _ => c _, hy, fun _ _ => trivial⟩
theorem fast_signing (hs : #t.signers ≤ 256) (p : ReadyBatch) {ts : List ℕ} {m : Bytes} (h : ts.length ≤ 32) (h' : ∀ τ ∈ ts, τ < 32) (hm : (code m).size ≤ B) :
    Fast B (fastSigning t i p ts m) fun _ => True := by
  have le (q : ℕ → Bool) := (List.length_filter_le q ts).trans h
  have late (q : ℕ → Bool) (f : ℕ → Moulin.Fp) : Past 32 none fun τ => ((ts.filter q).idxOf? τ).map f := fun τ hτ =>
    Option.map_eq_none_iff.2 (List.idxOf?_eq_none_iff.2 fun u => (h' τ (List.mem_of_mem_filter u)).not_ge hτ)
  refine .bind (fast_ask hm) fun _ _ => .bind (fast_summed h (by norm_num) (by norm_num) fun τ hτ => if_neg fun u => (h' τ u).not_ge hτ) fun _ _ => ?_
  refine .bind (fast_ask trivial) fun pick hp => .bind (P := fun _ => True) (by unfold require; split_ifs <;> trivial) fun _ _ => ?_
  refine .bind (fast_summed (le _) (by norm_num) (by norm_num) fun τ hτ => congrArg (Option.map _) (hp τ hτ)) fun _ _ => ?_
  exact .bind (fast_summed (le _) (by norm_num) (by dsimp only; omega) (late _ _)) fun _ _ =>
    .bind (fast_summed (le _) (by norm_num) (by norm_num) (late _ _)) fun _ _ => trivial
end MoulinHelped.Adaptive.Counted.Witness
