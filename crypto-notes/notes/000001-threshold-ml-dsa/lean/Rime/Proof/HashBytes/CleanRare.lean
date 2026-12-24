import Rime.Proof.HashBytes.Plan
import Rime.Proof.Recorded.Zero
open Common.Hop Rime.Recorded
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Encoding
variable {G : Setting} {T : Signer G} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool}
theorem spends_left {p : Prog Q R α} {P : α → ℕ → Prop} {k n : ℕ} (h : Law.Calls c p k)
    (l : Leaves (fun a => ∀ m, n ≤ m + k → P a m) p) (hk : k ≤ n) : Law.Spends c p n P := by
  induction p generalizing k n with
  | ret a => exact l n (by omega)
  | draw p f ih => exact fun b hb => ih b (h b hb) (l b) hk
  | ask x f ih =>
    have := h.1
    refine ⟨by omega, fun r => ih r (h.2 r) ?_ (by omega)⟩
    have mono {q : Prog Q R α} {A B : α → Prop} (u : Leaves A q) (i : ∀ a, A a → B a) : Leaves B q := by
      simpa using leaves_bind (P' := B) (f := pure) u i
    exact mono (l r) fun a ha m hm => ha m (by omega)
theorem leaves_of {A B : α → Prop} {q : Prog Q R α} (u : Leaves A q) (i : ∀ a, A a → B a) : Leaves B q := by
  simpa using leaves_bind (P' := B) (f := pure) u i
theorem leaves_fmap {A : α → Prop} {B : β → Prop} {q : Prog Q R α} {f : α → β} (u : Leaves A q) (i : ∀ a, A a → B (f a)) :
    Leaves B (f <$> q) := leaves_bind u i
theorem leaves_through {A : α → Prop} {q : Prog Q R α} (u : Leaves A q) (r : (x : Q) → Prog Q' R' (R x)) : Leaves A (q.via r) := by
  induction q with
  | ret a => exact u
  | draw p k ih => exact fun b => ih b (u b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun y _ => ih y (u y)
theorem leaves_if {P : α → Prop} {b : Prop} [Decidable b] {p q : Prog Q R α} (x : Leaves P p) (y : Leaves P q) :
    Leaves P (if b then p else q) := by split <;> assumption
theorem leaves_after {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  leaves_bind (leaves_true p) fun a _ => h a

theorem give_le {i : Party G} {ct pts} {k : ℕ} (h : List.length pts ≤ k) :
    (points (List.map (fun x => (i, x)) [Note.answer ct pts])).length ≤ k := by simpa [points] using h
theorem calls_all {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls c p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    have := h.1; have := Bool.toNat_le (c x)
    exact ⟨by simp at *; omega, fun r => Law.calls_mono (ih r (h.2 r)) (by simp; omega)⟩
theorem fewOpen (ℓ : Line) (W : World ℓ.n) : Few (Open.signer ℓ W) ℓ.K := fun g a room x s => by
  cases x <;> simp only [Open.step] <;> repeat' first
    | exact Nat.zero_le _ | apply leaves_if | apply leaves_after | intro _ | split
  all_goals first
    | exact Nat.zero_le _
    | exact give_le ((List.length_filterMap_le ..).trans (List.length_finRange (n := ℓ.K)).le)
    | (show (points _).length ≤ _; cases W.identity.sign _ _ _ _ <;> exact Nat.zero_le _)
theorem fewMasked (ρ : Row) (W : World ρ.n) : Few (Masked.signer ρ W) ρ.K := fun g a room x s => by
  cases x <;> simp only [Masked.step] <;> repeat' first
    | exact Nat.zero_le _ | apply leaves_if | apply leaves_after | intro _ | split
  all_goals first
    | exact Nat.zero_le _
    | exact give_le ((List.length_filterMap_le ..).trans (List.length_finRange (n := ρ.K)).le)
def kept (s : State T) : ℕ := (points (s.log.map (·.2))).length
theorem kept_under (s : State T) (gid : Dig) : (points (under s.log gid)).length ≤ kept s :=
  ((List.filter_sublist.map _).flatMap _).length_le
theorem kept_answer {w : ℕ} (h : Few T w) (x : Call T) (s : State T) : Leaves (fun r => kept r.2 ≤ kept s + w) (Rime.answer x s) := by
  have k : kept s ≤ kept s + w := Nat.le_add_right ..
  cases x with
  | request n l x =>
    rw [Rime.answer]; split
    · refine leaves_fmap (leaves_through (h ..) _) fun r hr => ?_
      simp only [kept, points, List.map_append, List.map_map, List.flatMap_append, List.length_append] at hr ⊢
      exact (add_comm ..).trans_le (Nat.add_le_add_left hr _)
    · exact k
  | name p => rw [Rime.answer]; show kept _ ≤ _; split <;> exact k
  | ora z => exact leaves_map _ fun _ => k
  | _ => rw [Rime.answer]; repeat' first | exact k | exact leaves_map _ fun _ => k | exact leaves_after fun _ => leaves_map _ fun _ => k | apply leaves_if | split
theorem calls_heads {hash : Bytes → Prog Q R Out} (h : ∀ y, Law.Calls c (hash y) 1) (l : List Bytes) :
    Law.Calls c (Recorded.heads hash l) l.length := by
  induction l with
  | nil => trivial
  | cons x l ih => exact calls_le (h x) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
theorem calls_last {l : Last T} (e : Ending l) (f : Forgery G) (s : State T) : Law.Calls (onSide isF) (l f s) (kept s + 14) := by
  have one (y) : Law.Calls isF (call (Ora.f y) : X T Out) 1 := calls_one _
  rcases e with ⟨c, rfl⟩ | ⟨E, rfl⟩ <;> refine calls_lower ?_ <;> cases s.description <;>
    first | exact calls_pure _ | refine no_then (dry_check ..) fun | none => calls_pure _ | some g => ?_
  · exact calls_le (calls_pointOf one ..) (fun _ => calls_add (m := 0) (calls_pointOf one ..) fun _ => trivial) (by omega)
  · exact calls_le (calls_pointOf one ..) (fun _ => calls_add (m := 0) (calls_heads one _) fun _ => trivial)
      (by have := kept_under s g.gid; omega)
theorem rare_le (z : Ora T) (h : fips z) : z.law.toOuterMeasure {o | Rare z o} ≤ .ofReal (72 / 2 ^ 512) := by
  cases z <;> try cases h
  have := mean_take_set 64 (by norm_num) ((tags.map padded).toFinset : Set Bytes) 72 (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (by simp [tags, Encoding.heads]))
  rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_trans (le_of_eq (tsum_congr fun o => ?_)) (this.trans (by simp))
  have e : Headed (B.bytes o) ↔ take 64 o ∈ ((tags.map padded).toFinset : Set Bytes) := by
    simp only [Headed, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨s, a, b⟩ => ⟨s, a, b.symm⟩, fun ⟨s, a, b⟩ => ⟨s, a, b.symm⟩⟩
  by_cases y : Headed (B.bytes o) <;> simp only [Set.indicator, Set.mem_ofPred_eq, Rare, ← e, y, Ora.law] <;> simp
theorem rares (tl : Tools) : Rares := ⟨fewOpen, fewMasked, fun G T C' ld w l B v N fit few e b m => by
  have same : (fips : Ora T → Bool) = isF := funext fun z => by cases z <;> rfl
  have steps (g a room x s) : Law.Calls askF (T.step g a room x s) w := calls_all (fit.work g a room x s).1
  have own : (typed l).Own Call.isOra (onSide fips) B (2 * Keygen.calls G w N) := by
    rw [same]
    refine (tl.owns _ _ _ _ _ _ _ _ _ _ _ B N m).2.1 (fun s k => 2 * w * k + kept s + 14) _ ⟨fun _ => ?_, fun x s k hx => ?_, fun f s k => ?_⟩
    · refine spends_left (k := 0) (calls_lower (no_then (calls_sample _) fun _ => no_then
        (no_each fun _ => calls_ite (dry_H _) (calls_pure _)) fun _ => calls_pure _))
        (leaves_through (leaves_after fun _ => leaves_after fun _ m hm => ?_) _) (Nat.zero_le _)
      show 2 * w * N + 0 + 14 ≤ m
      simp only [Keygen.calls, Keygen.work] at hm; nlinarith [Nat.zero_le (G.width * N), sq_nonneg (G.width), Nat.one_le_pow 2 (G.width + 1) (by omega)]
    · refine spends_left (calls_lower (calls_answer steps x s hx))
        (leaves_through (leaves_of (kept_answer few x s) fun r hr m hm => ?_) _) (by nlinarith)
      show 2 * w * k + kept r.2 + 14 ≤ m
      nlinarith
    · exact Law.calls_mono (calls_last e f s) (by omega)
  have pro : (typed l).Profile Call.isOra (fun _ => false) fun _ => 1 := by
    intro x s hx
    cases x <;> try cases hx
    exact ⟨lower (call _), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ((tl.collides _ _ _ _ (typed l) Call.isOra fips B).2 v 1 _ pro b).2 (fun z => {o | Rare z o}) _ (by positivity) rare_le own⟩
end Rime.Whole
