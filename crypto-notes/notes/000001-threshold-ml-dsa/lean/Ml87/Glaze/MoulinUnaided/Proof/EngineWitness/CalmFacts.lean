import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.OwnSent
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.SumKo
-- A copy of `MoulinUnaided.Proof.EngineWitness.CalmFacts`, cut to what is used here, with no constant changed.
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Calm
open Classical Finset
variable {G : Setup} (X : Crew G) (D : Scene G)

theorem old_nonempty (hG : G.Ok) {t : Moulin.Engine.Task G} (ht : t.Ok) : t.old.Nonempty := by
  exact card_pos.1 (lt_of_lt_of_le two_pos (Sum.card_old (D := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩, t, ⟨0, [], 0, fun _ _ => False, fun _ _ => .done none⟩,
    0, 0, 0, 0⟩) hG ht).1)

def early : Scene G := { X.after (X.after D 0 1) 0 2 with c1 := (X.coins D).1 }
def laned : Scene G :=
  let lane (l : Fin 3) : Form × Fq :=
    ∑ x : Fin 192 × Cell with (X.after (early X D) 0 3).L.Shown (X.after (early X D) 0 3).t x.1 x.2,
      (X.coins D).2.1.2 l (.inl x) • (one (.inr x), X.shown D x.1 x.2) +
    ∑ i : Fin 2097152, (X.coins D).2.1.2 l (.inr i) • (X.ran D).2.2.getD i 0
  { X.after (early X D) 0 3 with c2 := (X.coins D).2.1, lane := lane }
theorem late_eq : X.late D = X.after (laned X D) 0 6 := rfl
def chal : O := challenge (X.coins D).2.2
def last : Scene G := X.after (X.late D) (chal X D) 8
def msg (j : Party G) : Moulin.Engine.Field G → O := (X.τ j).sent (last X D) j (chal X D)
def keys (j : Party G) : Keys := ⟨(X.τ j).w .sk, (X.τ j).w .uk, fun e => (X.τ j).w (.rk j e)⟩
theorem after_alike (γ : O) (n : ℕ) {m : ℕ} (h : m ≤ n) : Alike m D (X.after D γ n) :=
  ⟨rfl, rfl, rfl, fun f hf => (if_neg (by omega)).symm, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
theorem alike_trans {n : ℕ} {A B C : Scene G} (h : Alike n A B) (h' : Alike n B C) : Alike n A C :=
  ⟨h.s.trans h'.s, h.t.trans h'.t, h.L.trans h'.L, fun f hf => (h.V f hf).trans (h'.V f hf),
    fun hn => (h.c1 hn).trans (h'.c1 hn), fun hn => ⟨(h.c2 hn).1.trans (h'.c2 hn).1, (h.c2 hn).2.trans (h'.c2 hn).2⟩⟩
theorem alike_late : Alike 8 (X.late D) (last X D) := after_alike X _ _ _ le_rfl
theorem alike_laned : Alike 6 (laned X D) (last X D) :=
  alike_trans (after_alike X _ 0 6 le_rfl) ((alike_late X D).mono (by omega))
theorem alike_third : Alike 4 (X.after (early X D) 0 3) (last X D) :=
  alike_trans (B := laned X D) ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => by omega, fun h => by omega⟩
    ((alike_laned X D).mono (by omega))
theorem alike_early : Alike 3 (early X D) (last X D) :=
  alike_trans (after_alike X _ 0 3 le_rfl) ((alike_third X D).mono (by omega))
theorem alike_second : Alike 3 (X.after (X.after D 0 1) 0 2) (last X D) :=
  alike_trans (B := early X D) ⟨rfl, rfl, rfl, fun _ _ => rfl, fun h => by omega, fun h => by omega⟩ (alike_early X D)
theorem alike_first : Alike 2 (X.after D 0 1) (last X D) :=
  alike_trans (after_alike X _ 0 2 le_rfl) ((alike_second X D).mono (by omega))
theorem alike_start : Alike 1 D (last X D) :=
  alike_trans (after_alike X _ 0 1 le_rfl) ((alike_first X D).mono (by omega))
theorem after_sum {A : Scene G} {n : ℕ} (hA : Alike n A (last X D)) {γ : O} (hγ : n = 8 → γ = chal X D) {f : Moulin.Engine.Field G}
    (hf : f.step = n) : (X.after A γ n).V f = ∑ j ∈ D.t.old, msg X D j f := by
  show (if f.step = n then ∑ j ∈ A.t.old, _ else _) = _
  rw [if_pos hf, hA.t]
  refine sum_congr rfl fun j _ => ?_
  rw [sent_congr _ _ hA _ hf.le]
  by_cases h8 : n = 8
  · rw [hγ h8]
    rfl
  · exact sent_gamma _ _ _ _ _ (by omega)
theorem summed (f : Moulin.Engine.Field G) : (last X D).V f = ∑ j ∈ D.t.old, msg X D j f := by
  rcases step_cases f with h | h | h | h | h
  · rw [← (alike_first X D).V f (by omega), after_sum X D (alike_start X D) (by omega) h]
  · rw [← (alike_second X D).V f (by omega), after_sum X D (alike_first X D) (by omega) h]
  · rw [← (alike_third X D).V f (by omega), after_sum X D (alike_early X D) (by omega) h]
  · rw [← (alike_late X D).V f (by omega), late_eq, after_sum X D (alike_laned X D) (by omega) h]
  · exact after_sum X D (alike_late X D) (fun _ => rfl) h

def read3 (p : Fin 192) : Cell → Fq := cell (products #D.t.old (∑ j ∈ D.t.old, (X.τ j).sent (early X D) j 0 (.x p)))
def shares (j : Party G) : Var → Fq := Sum.elim (fun y => cell (D.phase (X.τ j).x y.1) y.2) fun y =>
  (if y.1.val % #D.t.old = #{i ∈ D.t.old | i < j} ∧ ¬ D.L.Shown D.t y.1 y.2 then read3 X D y.1 y.2 else 0) -
    cell ((X.τ j).hm D y.1) y.2
theorem sum_rank {S : Finset (Party G)} {r : ℕ} (hr : r < #S) (a : Fq) :
    ∑ j ∈ S, (if r = #{i ∈ S | i < j} then a else 0) = a := by
  have mono {j k : Party G} (hj : j ∈ S) (h : j < k) : #{i ∈ S | i < j} < #{i ∈ S | i < k} :=
    card_lt_card ⟨fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, (mem_filter.1 hi).2.trans h⟩,
      fun hs => lt_irrefl j (mem_filter.1 (hs (mem_filter.2 ⟨hj, h⟩))).2⟩
  have inj : Set.InjOn (fun j => #{i ∈ S | i < j}) S := fun j hj k hk e => by
    rcases lt_trichotomy j k with h | h | h
    exacts [absurd e (mono hj h).ne, h, absurd e (mono hk h).ne']
  have hi : S.image (fun j => #{i ∈ S | i < j}) = range #S := by
    refine eq_of_subset_of_card_le (fun r hr => ?_) (by rw [card_image_of_injOn inj, card_range])
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hr
    exact mem_range.2 (card_lt_card ⟨filter_subset _ _, fun hs => lt_irrefl j (mem_filter.1 (hs hj)).2⟩)
  rw [← sum_image (f := fun n => if r = n then a else 0) inj, hi, sum_ite_eq, if_pos (mem_range.2 hr)]
theorem on_congr {f : Form} {σ σ' : Var → Fq} (h : ∀ v, f.1 v ≠ 0 → σ v = σ' v) : f.on σ = f.on σ' :=
  sum_congr rfl fun v _ => by
    by_cases e : f.1 v = 0
    · rw [e, zero_mul, zero_mul]
    · rw [h v e]
end MoulinUnaided.Engine.Witness.Calm
