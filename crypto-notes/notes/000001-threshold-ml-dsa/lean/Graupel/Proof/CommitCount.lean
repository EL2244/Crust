import Graupel.Proof.CommitVia
noncomputable section
namespace Graupel.Proof.Commit
open Classical Function Graupel.Proof.Games Common
open Common (Game Layer)
open Common.Hop (Weigh lower)
variable {Q Q' Z Z' α I' α' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {S : Setup}

theorem own_of_calls (L : Layer Unit R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool) (mark : Q → Bool)
    (first : ∀ i, Law.Calls c (L.first i) 0) (step : ∀ x s, ¬ o x → Law.Calls c (L.host x s) (mark x).toNat)
    (last : ∀ a s, Law.Calls c (L.last a s) 0) {B : Unit → Prog Q R α} {n : ℕ} (h : Law.Calls mark (B ()) n) : L.Own o c B n := by
  have mine (p : Prog Q R α) : ∀ s k, Law.Calls mark p k → L.Mine o c p s k := by
    induction p with
    | ret a => exact fun s k _ => Law.calls_mono (last a s) (Nat.zero_le _)
    | draw q f ih => exact fun s k u b hb => ih b s k (u b hb)
    | ask x f ih =>
      intro s k u; by_cases hx : o x = true
      · exact (if_pos hx).mpr fun r => ih r s k (Law.calls_mono (u.2 r) (Nat.sub_le ..))
      · exact (if_neg hx).mpr (Law.spends_of_calls (step x s hx) u.1 fun r m l => ih r.1 r.2 m (Law.calls_mono (u.2 _) l))
  exact fun i => Law.spends_of_calls (first i) (Nat.zero_le _) fun y m l => mine _ _ _ (Law.calls_mono h l)
theorem late_calls {c : Z → Bool} {w : ℕ} (other : (z : S.O) → Prog Z V (S.VO z)) {cell : Cell S → Prog Z V (Value S)}
    (h : ∀ k, Law.Calls c (cell k) w) (first g) (x : Call S) (s : Late S) (hx : ¬ x.isOra) :
    Law.Calls c (lateHost other cell first g x s) (x.tests.toNat * w) := by
  rcases x with z | ⟨k, st, v⟩ | k | ⟨st, y, n⟩
  · exact (hx rfl).elim
  · refine Law.calls_map.2 ?_
    by_cases ok : s.1.stage k = .new ∧ S.kind st = k.1
    · rw [lot_new ok.1 ok.2]; exact fun _ _ _ _ => trivial
    · rw [lot_no ok]; trivial
  · have one (x : S.Stream) : Law.Calls c ((fun r => (r.1, r.2, s.2)) <$> s.1.opens k x : Prog Z V _) 0 := by
      refine Law.calls_map.2 ?_
      unfold State.opens; split
      · exact fun _ _ => trivial
      · trivial
    simp only [lateHost, Call.tests, Bool.toNat_false, zero_mul]
    cases s.2 k
    exacts [fun x _ => one x, one _]
  · refine Law.calls_map.2 ?_
    unfold State.test State.read; split_ifs
    · trivial
    · refine Law.calls_map.2 ?_
      cases s.1.place st n
      · trivial
      · exact (one_mul w).symm ▸ h _
theorem late_profile {o' : Q' → Bool} {m : ℕ → ℕ} {other : (z : S.O) → Prog (Q' ⊕ Z) (Two R' V) (S.VO z)}
    {cell : Cell S → Prog (Q' ⊕ Z) (Two R' V) (Value S)} (h : ∀ z k, Weigh o' k (other z) (m k))
    (h' : ∀ c k, Weigh o' k (cell c) (m k)) (first g) (x : Call S) (s : Late S) (hx : x.isOra) :
    ∃ f, lateHost other cell first g x s = (·, s) <$> f ∧ ∀ k, Weigh o' k f (m k) := by
  rcases x with (z | c) | _ | _ | _ <;> try cases hx
  · exact ⟨_, rfl, h z⟩
  · refine ⟨_, rfl, fun k => ?_⟩
    unfold State.read; cases s.1.place c.1 c.2
    exacts [trivial, h' _ k]
end Graupel.Proof.Commit
