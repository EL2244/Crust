import Graupel.LockHides.Proof.Layer
import Graupel.LockHides.Proof.Plant
import Common.Hops.Proof.PassTop
import Common.Hops.Proof.BoxRedraw
/-! # Counts of calls, and the cost of reprogramming -/
noncomputable section
namespace Graupel.Lock
open Classical Function Common Common.Hop
open scoped ENNReal
variable {S : Setting} {Q Z α σ E : Type} {R : Q → Type} {V : Z → Type} {c : Q → Bool}
theorem calls_none {r : (z : Z) → Prog Q R (V z)} (h : ∀ z, Law.Calls c (r z) 0) (p : Prog Z V α) : Law.Calls c (p.via r) 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b
  | ask z k ih => exact calls_add (p := r z) (m := 0) (h z) ih
variable (C : Rules S (Prog Q R) σ E)
theorem calls_moment {a b d : ℕ} (ha : ∀ τ s, Law.Calls c (C.opens τ s) a) (hb : ∀ x w, Law.Calls c (C.select x w) b)
    (hd : ∀ k y s, Law.Calls c (C.picked k y s) d) (t τ x s) :
    Law.Calls c (C.opens τ s >>= fun w => C.select x w.1 >>= C.after t τ w) (a + (b + d)) :=
  calls_add (ha τ s) fun _ => calls_add (hb ..) fun | none => trivial | some _ => Law.calls_map.2 (hd ..)
theorem serve_spends {w : ℕ} (hm : ∀ t τ x s, Law.Calls c (C.opens τ s >>= fun w => C.select x w.1 >>= C.after t τ w) w)
    (hl : ∀ k a e q s, Law.Calls c (C.answer k a e q s) 0) (x : Call S) (s : Attempts S E × σ) (k : ℕ) (hx : ¬ x.isOracle)
    (h : (S.cap - s.1.count) * w ≤ k) : Law.Spends c (C.serve x s) k fun r m => (S.cap - r.2.1.count) * w ≤ m := by
  obtain ⟨t, s⟩ := s
  rcases x with z | ⟨τ, x⟩ | ⟨τ, q⟩
  · exact (hx rfl).elim
  · by_cases o : t.Opens τ
    swap; · rw [serve_late _ o]; exact h
    rw [serve_opens _ o]
    have e : (S.cap - t.count) * w = w + (S.cap - (t.count + 1)) * w := by
      rw [show S.cap - t.count = 1 + (S.cap - (t.count + 1)) by have := o.2; omega, add_mul, one_mul]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (e ▸ Nat.le_add_right ..) h : w ≤ k)
    refine ((spends_of (P := fun r => r.2.1.count = t.count + 1) (hm t τ x s) ?_).add d).imp fun r m ⟨j, a, b⟩ => ?_
    · exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun
        | none, _ => rfl | some _, _ => leaves_map _ fun _ => rfl
    · rw [a]; dsimp only at h; omega
  · by_cases o : t.Waits τ
    swap; · rw [serve_idle _ o]; exact h
    obtain ⟨_, _, _, o⟩ := o
    rw [serve_ready _ o]
    exact Law.spends_map.2 (Law.spends_of_calls (hl ..) (Nat.zero_le _) fun _ _ l => h.trans l)
theorem own_of {I Q' I' α' : Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool)
    (left : L.σ → ℕ) (n : ℕ) (first : ∀ i, Law.Spends c (L.first i) n fun y m => left y.2 ≤ m)
    (step : ∀ x s k, ¬ o x → left s ≤ k → Law.Spends c (L.host x s) k fun r m => left r.2 ≤ m)
    (last : ∀ a s k, Law.Calls c (L.last a s) k) (A : I → Prog Q R α) : L.Own o c A n := by
  have mine (p : Prog Q R α) : ∀ s k, left s ≤ k → L.Mine o c p s k := by
    induction p with
    | ret a => exact fun s k _ => last a s k
    | draw q f ih => exact fun s k u b _ => ih b s k u
    | ask x f ih =>
      intro s k u; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k u
      · exact (if_neg hx).mpr ((step x s k hx u).imp fun r j l => ih r.1 r.2 j l)
  exact fun i => (first i).imp fun y m l => mine _ _ _ l
def isAsk : Redraw.Call (Label S) (Fin 16 → S.Value) → Bool | .ask _ => true | .set _ => false
theorem near (start : PMF σ) (ans : Answer σ) (new : Bool) (B : Caller (Call.Reply S)) (v : Gains)
    (bounds : v.Bounds Call.isOracle B) :
    Near ((Redraw.game Family new S.cap mass).chance ((layer start ans).run B))
      ((Redraw.game Family (!new) S.cap mass).chance ((layer start ans).run B))
      (v.freshX 1 S.cap S.cap mass) (v.freshE 1 S.cap S.cap mass) := by
  have prof : (layer (S := S) start ans).Profile Call.isOracle isAsk (max · 1) := fun x s hx => by
    rcases x with (z | k) | _ | _
    · exact ⟨_, rfl, fun _ => weigh_side z (le_max_right ..)⟩
    · exact ⟨_, rfl, fun _ => weigh_map _ (weigh_below rfl (le_max_left ..))⟩
    all_goals cases hx
  have own : (layer (S := S) start ans).Own Call.isOracle (onBelow isAsk) B S.cap := by
    refine own_of (layer start ans) _ _ (fun s => (S.cap - s.1.count) * 1) _ (fun _ _ _ => (mul_one _).le)
      (serve_spends (asking ans) (calls_moment _ (a := 0) (b := 0) (d := 1) ?_ ?_ ?_) ?_) (fun _ _ _ => trivial) B
    · exact fun _ _ => ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
    · exact fun _ _ _ => Law.calls_map.2 (calls_one _)
    · exact fun _ _ _ _ _ => calls_sample _
  have pass := (Pass.passes _ _ _ _ _ _ _ _ (layer start ans) Call.isOracle isAsk _ prof).1
    ⟨(.start, start.support_nonempty.some)⟩ B v S.cap own bounds
  have := Rule.redraws fixes (Label S) (Fin 16 → S.Value) Family ((layer start ans).run B) (v.under (max · 1) S.cap) S.cap mass new
    (by unfold mass; positivity) (by convert pass using 2 with x; cases x <;> rfl)
  simpa [Gains.under] using this
theorem put_keys (T : Written S) (k : Fin 16 → Label S) (o) : {x | T.put k o x ≠ none} ⊆ {x | T x ≠ none} ∪ Set.range k := by
  unfold Written.put
  induction List.finRange 16 generalizing T with
  | nil => exact Set.subset_union_left
  | cons j L ih =>
    refine fun x hx => (ih _ hx).elim (fun h => ?_) .inr
    by_cases e : x = k j
    · exact .inr ⟨j, e.symm⟩
    · exact .inl (by simpa only [Set.mem_ofPred_eq, update_of_ne e] using h)
theorem few_step {T T' : Written S} {n : ℕ} (k : Fin 16 → Label S) (h : {x | T x ≠ none}.encard ≤ (16 * n : ℕ))
    (sub : {x | T' x ≠ none} ⊆ {x | T x ≠ none} ∪ Set.range k) : {x | T' x ≠ none}.encard ≤ (16 * (n + 1) : ℕ) := by
  refine (Set.encard_le_encard sub).trans ((Set.encard_union_le ..).trans ?_)
  have : (Set.range k).encard ≤ 16 := by
    rw [← Set.image_univ]; exact (Set.encard_image_le ..).trans (by simp)
  exact (add_le_add h this).trans (by push_cast; rw [mul_add, mul_one])
end Graupel.Lock
