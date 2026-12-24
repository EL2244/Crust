import Refine.Glaze.Proof.Chunks.Top
/-! # The counts, and the bound -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Common.Law (calls_mono)
open Common.Hop (calls_add calls_le calls_each)
variable {Y : Setup} {α σ Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {o : Q' → Bool} {cost : Q → ℕ}

theorem costs_serve {h : (x : Q) → σ → Prog Q' A' (A x × σ)} (hh : ∀ x s, Common.Law.Calls o (h x s) (cost x)) (p : Prog Q A α) :
    ∀ n s, CostsAtMost cost p n → Common.Law.Calls o (p.serve h s) n := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun n s c b hb => ih b n s (c b hb)
  | ask x k ih => exact fun n s c => calls_le (hh x s) (fun r => ih r.1 _ r.2 (c.2 r.1)) (by have := c.1; omega)
theorem costs_via {h : (x : Q) → Prog Q' A' (A x)} (hh : ∀ x, Common.Law.Calls o (h x) (cost x)) (p : Prog Q A α) :
    ∀ n, CostsAtMost cost p n → Common.Law.Calls o (p.via h) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw l k ih => exact fun n c b hb => ih b n (c b hb)
  | ask x k ih => exact fun n c => calls_le (hh x) (fun r => ih r _ (c.2 r)) (by have := c.1; omega)
theorem costs_of {m : Q → Bool} {p : Prog Q A α} : ∀ {n}, Common.Law.Calls m p n → CostsAtMost (fun x => (m x).toNat) p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun c b hb => ih b (c b hb)
  | ask x k ih => exact fun c => ⟨c.1, fun r => ih r (c.2 r)⟩
theorem chunk_calls (o : Y.Point ⊕ Move Y → Bool) (k : ℕ) (ho : ∀ z, (o (.inl z)).toNat ≤ k) (s c v) : Common.Law.Calls o ((chunksOf Y.L s c).serve
    (fun p u => (fun b => (b, update u p (some b))) <$> (u p).elim (p.drawn (Y := Y)) pure) v) (k * (c + 1)) := by
  refine calls_serve (o := fun p : Piece => p.2.isSome) (fun p u => Common.Law.calls_map.2 ?_) _ _ _ ?_
  · cases u p
    swap; · trivial
    rcases p with ⟨s, _ | n⟩
    · exact fun _ _ => trivial
    · exact ⟨(ho _).trans (Nat.mul_one _).ge, fun _ _ _ => trivial⟩
  · refine calls_le (m := 0) (calls_each fun n => Common.Hop.calls_one _) (fun _ => ?_) (by omega)
    split
    · exact ⟨le_rfl, fun _ => trivial⟩
    · trivial
theorem thin_adv [Ear Y] (a : Apart₆ Y) (K : Funs Y) (A : Chunker Y) :
    Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (toModel K (heeding K (filled A.wide))) =
      Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (toModel K (heeding K (thinned A))) := by
  unfold Common.Threshold.Model.adv Common.Env.Pr
  rw [Common.Env.law_random, Common.Env.law_random, around, around]
  have := thin_eq (β := (Public × Pair) × (Party Y.ρ → Y.S.State) × Ideal Y.G) (σ := Kept₆ Y) a (fun d => world K.φ d.1.1)
    (fun d z u => world_oracle K.φ d.1.1 z u) Y.S.setup (fun d => inputOf (S := Y.S) Y.C d) A starting ending True
  rw [this]
theorem chunked (a : ∀ Y : Setup, Y.ρ ∈ rows → Apart₆ Y) : Chunked := fun Y K A row => by
  refine ⟨?_, fun q M x c m => ⟨⟨costs_via ?_ _ _ c, costs_via ?_ _ _ (costs_of m)⟩, calls_add (m := 0) (costs_serve ?_ _ _ _ c) fun _ => trivial,
    calls_add (m := 0) (costs_serve ?_ _ _ _ (costs_of m)) fun _ => trivial⟩⟩
  · exact @thin_adv Y ⟨recoding, fun _ _ _ _ => rfl⟩ (a Y row) K A
  · rintro (y | ⟨s, c⟩)
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Nat.le_add_left .., fun _ => trivial⟩]
  · rintro (y | ⟨s, c⟩)
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  · rintro (y | ⟨s, c⟩) t <;> refine calls_add (m := 0) ?_ fun _ => trivial
    · have := fill_calls (Y := Y) Sum.isLeft (fun y => y.isLeft.toNat + if ∃ s, y = .inl (.inr (coefficientsAt s)) then 2 ^ 16 else 0)
        (fun _ => Nat.le_add_right ..) (fun _ _ _ => Nat.le_add_right ..) (fun s => .inr (by rw [if_pos ⟨s, rfl⟩]; omega)) (fun _ => Nat.zero_le _) y.1 t.1
      rwa [if_neg fun ⟨s, e⟩ => y.2 s e] at this
    · exact calls_mono (chunk_calls Sum.isLeft 1 (fun _ => le_rfl) s c t.2) (Nat.one_mul _).le
  · rintro (y | ⟨s, c⟩) t <;> refine calls_add (m := 0) ?_ fun _ => trivial
    · exact fill_calls (Y := Y) Sum.isRight (fun y => y.isRight.toNat) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => .inl fun _ => rfl)
        (fun _ => le_rfl) y.1 t.1
    · exact calls_mono (chunk_calls Sum.isRight 0 (fun _ => le_rfl) s c t.2) (Nat.zero_mul _).le
theorem weight_calls {p : Prog (Asked Y) (Shown₆ Y) α} : ∀ {n}, Common.Law.Calls Sum.isLeft p n → Common.Law.Calls Asked.isWeight p n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun c b hb => ih b (c b hb)
  | ask y k ih =>
    intro n h
    have : y.isWeight.toNat ≤ y.isLeft.toNat := by rcases y with (_ | _) | _ <;> first | exact Bool.toNat_le _ | exact le_rfl
    exact ⟨this.trans h.1, fun r => calls_mono (ih r (h.2 r)) (by omega)⟩

end Refine.Glaze.Play
