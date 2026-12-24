-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.LateWave`.
import MoulinHelped.Adaptive.Counted.Proof.Code.AlgKeep
import MoulinHelped.Adaptive.Counted.Proof.Code.LateShort
import MoulinHelped.Adaptive.Counted.Proof.Code.LateStub
open Common Cost MoulinHelped.Adaptive.Code.Late
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' d : Code} {a b j m m' m'' n N β π : ℕ}
namespace Late
theorem inner (i j : ℕ) {x : α} {r : _root_.Cost.Rep α} {u u' : Val} (g : place i w = u) (h : r x u') (e : place j u = u' := by rfl) :
    Var w x r (.comp (placeCode j) (placeCode i)) (2 * i + 1 + (2 * j + 1) + 1) :=
  ⟨fun E => ((var i (r := fun _ u => u = place i w) (x := ()) rfl).out E).place j fun _ e' => by rw [e', g, e]; exact h⟩
theorem tried_of {l : List ℕ} : ∀ {n w}, many (sized 9) n l w → (∀ τ ∈ l, τ < 32) → many (upto 31) n l w := by
  induction l with
  | nil => exact fun h _ => many_nil.2 (many_nil.1 h)
  | cons x l ih =>
    intro n w h e
    obtain ⟨_, _, rfl, g, g'⟩ := h.split
    exact (many.cons ⟨g.1, Nat.le_of_lt_succ (e x (by simp))⟩ (ih g' fun τ u => e τ (by simp [u]))).le h.1
end Late
open MoulinHelped.Adaptive.Code.Late

theorem term_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (p : ReadyBatch) (o : OutputShares)
    (wt wp wo : Val), task t wt → i ∈ seats t → pool p wp → keep o wo →
    Ev E (tuple [wt, code i, wp, wo]) (depositShare t i p o) vals c (14 * 2 ^ 37 + 400 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i p o wt wp wo ht _ hp ho => ?_, ?_⟩
  · have h0 := var (w := tuple [wt, code i, wp, wo]) 0 ht; have h1 := var (w := tuple [wt, code i, wp, wo]) 1 (r := seat) (x := i) ⟨rfl, seat_size i⟩
    have h2 := var (w := tuple [wt, code i, wp, wo]) 2 hp; have h3 := var (w := tuple [wt, code i, wp, wo]) 3 ho
    rw [term_eq t i p o (tries_le ht.2.1)]
    apply Ev.le
    · apply evHave (Late.calls (products_made.spec E G t p o)); intro _
      apply evHave ((Ev.want (e := (t.dealers.toFinset, i)) (r := _root_.Cost.both seatSet seat)).comp ((Late.weight_made k).spec E β π _ i)); intro _
      exact Late.calls (termAt_made.spec E _ _ _ _ _)
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem shares_eq (t : Task G) (i : Party G) (o : OutputShares) : additiveShares t i o = Function.update (weightIn t.signers i • o) .part (o .part) := by
  funext x; rw [additiveShares, Function.update_apply]; split_ifs with e; exacts [by rw [e], rfl]
theorem shares_made (k : Kit G) : Made (2 ^ 15) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (wt wo : Val), task t wt → i ∈ seats t → keep o wo →
    Ev E (tuple [wt, code i, wo]) (additiveShares t i o) keep c (2 ^ 42 + 2 ^ 27 + 400 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o wt wo ht _ ho => ?_, ?_⟩
  · have h0 := var (w := tuple [wt, code i, wo]) 0 ht; have h1 := var (w := tuple [wt, code i, wo]) 1 (r := seat) (x := i) ⟨rfl, seat_size i⟩
    have h2 := var (w := tuple [wt, code i, wo]) 2 ho
    rw [shares_eq]
    apply Ev.le
    · apply evHave ((Ev.want (e := (t.signers, i)) (r := _root_.Cost.both seatSet seat)).comp ((Late.weight_made k).spec E β π _ i)); intro _
      exact Ev.want
    · exact Lin.le π (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem short_made (k : Kit G) : Made (2 ^ 19) fun c => ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (t : Task G) (i : Party G) (o : OutputShares)
    (p : ReadyBatch) (ts : List ℕ) (m : Bytes) (wt wo wp wts wm : Val), task t wt → i ∈ seats t → keep o wo → pool p wp → tries ts wts → sized β m wm →
    PlaysLate β E t o (tuple [wt, code i, wo, tuple [wp, wts, wm]]) (fastSigning t i p ts m) any c (12 * 2 ^ 37 + 140 * π) := by
  apply Exists.intro
  refine ⟨fun E β π _ t i o p ts m wt wo wp wts wm ht _ ho hp hts hm => ?_, ?_⟩
  · let V := tuple [wt, code i, wo, tuple [wp, wts, wm]]
    have h0 := var (w := V) 0 ht; have h1 := var (w := V) 1 (r := seat) (x := i) ⟨rfl, seat_size i⟩; have h2 := var (w := V) 2 ho
    have h3 := Late.inner (w := V) 3 0 rfl hp; have h4 := Late.inner (w := V) 3 1 rfl (tried_of hts.1 hts.2); have h5 := Late.inner (w := V) 3 2 rfl hm
    have h6 : Ev E V ((t.signers.sort (· ≤ ·)).idxOf i) (upto 128) _ _ :=
      Ev.wantCode.upto (List.idxOf_le_length.trans (by simpa using (card_signers' ht.2.1).2))
    exact (Late.playOn (shortOn_made.spec G E β t i o _ _ p ts m rfl rfl)).le (Lin.le π (by decide +kernel))
  · exact Sized.out.trans (by decide +kernel)
end MoulinHelped.Adaptive.Code
