import Common.Hops.Proof.LawVia
import Common.Tools.Mean
import Rime.Mldsa87.Proof.HashBytes.OneBase
import Rime.Mldsa87.Proof.HashBytes.Plan
import Rime.Mldsa87.Proof.KeyGeneration.CountGame
import Shared.Games.Base.MeanRime
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Whole
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Encoding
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
def kept (s : State T) : ℕ := (points (s.log.map (·.2))).length
theorem kept_under (s : State T) (gid : Dig) : (points (under s.log gid)).length ≤ kept s :=
  ((List.filter_sublist.map _).flatMap _).length_le
theorem kept_answer {w : ℕ} (h : Few T w) (x : Call T) (s : State T) : Leaves (fun r => kept r.2 ≤ kept s + w) (Mldsa87.answer x s) := by
  have k : kept s ≤ kept s + w := Nat.le_add_right ..
  cases x with
  | request n l x =>
    rw [Mldsa87.answer]; split
    · refine leaves_fmap (leaves_through (h ..) _) fun r hr => ?_
      simp only [kept, points, List.map_append, List.map_map, List.flatMap_append, List.length_append] at hr ⊢
      exact (add_comm ..).trans_le (Nat.add_le_add_left hr _)
    · exact k
  | name p => rw [Mldsa87.answer]; show kept _ ≤ _; split <;> exact k
  | ora z => exact leaves_map _ fun _ => k
  | _ => rw [Mldsa87.answer]; repeat' first | exact k | exact leaves_map _ fun _ => k | exact leaves_after fun _ => leaves_map _ fun _ => k | apply leaves_if | split
theorem calls_lower {Z : Type} {V : Z → Type} {p : Prog Z V α} {n : ℕ} (c : Empty ⊕ Z → Bool) (h : Keygen.Cost p n) :
    Law.Calls c (lower p) n :=
  ((Keygen.cost_via (k := 1) (r := fun z => (call (Sum.inr z) : Prog (Empty ⊕ Z) (Two Nothing V) _)) h fun _ =>
    Keygen.cost_call _).le (one_mul n).le).any c
theorem cost_found (f : Forgery G) (s : State T) : Keygen.Cost (found f s) (G.width + 4) :=
  (Keygen.cost_elim (Keygen.cost_pure _) fun _ => Keygen.cost_check ..).le (by omega)
theorem calls_last {l : Last T} (e : Ending l) (f : Forgery G) (s : State T) (c) : Law.Calls c (l f s) (kept s + (G.width + 18)) := by
  obtain ⟨v, e₁, -, e₃⟩ := e
  rw [← lower_raise (l f s), e₁]
  have tail (o : Option (Group G)) : Keygen.Cost (o.elim (pure false) fun g =>
      (v g.pk (under s.log g.gid) f).via fun y => (call (Ora.f y) : X T Out)) (kept s + 14) := by
    cases o with
    | none => exact (Keygen.cost_pure _).le (Nat.zero_le _)
    | some g =>
      refine (Keygen.cost_via (k := 1) (e₃ g.pk (under s.log g.gid) f) fun _ => Keygen.cost_call _).le ?_
      have := kept_under s g.gid; omega
  exact calls_lower c ((Keygen.cost_bind (cost_found f s) tail).le (by omega))
theorem rare_le (z : Ora T) (h : fips z) : z.law.toOuterMeasure {o | Rare z o} ≤ .ofReal (72 / 2 ^ 512) := by
  cases z <;> try cases h
  have := mean_take_set 64 (by norm_num) ((tags.map padded).toFinset : Set Bytes) 72 (by
    rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast (List.toFinset_card_le _).trans (by simp [tags, heads]))
  rw [PMF.toOuterMeasure_apply, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  refine le_trans (le_of_eq (tsum_congr fun o => ?_)) (this.trans (by simp))
  have e : Headed (B.bytes o) ↔ take 64 o ∈ ((tags.map padded).toFinset : Set Bytes) := by
    simp only [Headed, Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨_, s, a, b⟩ => ⟨s, a, b.symm⟩, fun ⟨s, a, b⟩ => ⟨by simp, s, a, b.symm⟩⟩
  by_cases y : Headed (B.bytes o) <;> simp only [Set.indicator, Set.mem_ofPred_eq, Rare, ← e, y, Ora.law] <;> simp
theorem rares (tl : Tools) : Rares := fun G T C' ld w l B v N fit few e b m => by
  have own : (typed l).Own Call.isOra (onSide fips) B (2 * Keygen.calls G w N) := by
    have big : G.width + 1 ≤ (G.width + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    refine (tl.owns _ _ _ _ _ _ _ _ _ _ _ B N m).2.1 (fun s k => Keygen.work G w * k + kept s + (G.width + 18)) _
      ⟨fun _ => ?_, fun x s k hx => ?_, fun f s k => ?_⟩
    · refine spends_left (k := 0 + (G.n * 1 + 0)) (calls_lower _ (Keygen.cost_bind (Keygen.cost_sample _) fun _ => Keygen.cost_bind
        (Keygen.cost_each fun _ => (Keygen.cost_ite (n := 1) (m := 0) (Keygen.cost_H _) (Keygen.cost_pure _)).le le_rfl)
        fun _ => Keygen.cost_pure _))
        (leaves_through (leaves_after fun _ => leaves_after fun _ m hm => ?_) _) ?_
      · show Keygen.work G w * N + 0 + (G.width + 18) ≤ m
        have : G.n ≤ G.width := Nat.le_add_right ..
        simp only [Keygen.calls] at hm
        have : 200 * (G.width + 1) ≤ Keygen.work G w := by unfold Keygen.work; omega
        nlinarith
      · have : G.n ≤ G.width := Nat.le_add_right ..
        have : 200 * (G.width + 1) ≤ Keygen.work G w := by unfold Keygen.work; omega
        simp only [Keygen.calls]; nlinarith
    · have : 100 * (G.width + 1) ^ 2 + w + w ≤ Keygen.work G w := by unfold Keygen.work; omega
      refine spends_left (calls_lower _ (Keygen.cost_answer fit x s))
        (leaves_through (leaves_of (kept_answer few x s) fun r hr m hm => ?_) _) (by nlinarith)
      show Keygen.work G w * k + kept r.2 + (G.width + 18) ≤ m
      nlinarith
    · exact Law.calls_mono (calls_last e f s _) (by omega)
  have pro : (typed l).Profile Call.isOra (fun _ => false) fun _ => 1 := by
    intro x s hx
    cases x <;> try cases hx
    exact ⟨lower (call _), rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  exact ((tl.collides _ _ _ _ (typed l) Call.isOra fips B).2 v 1 _ pro b).2 (fun z => {o | Rare z o}) _ (by positivity) rare_le own
end Rime.Mldsa87.Whole
