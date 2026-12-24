import Refine.Pingo.Proof.Bound.Name
/-! # The rules of the text -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} {β δ : Type}

theorem bind_ok {p : P β} {f : β → P δ} {s r} (e : ((p >>= f) s).run = some (.ok r)) :
    ∃ a s', (p s).run = some (.ok (a, s')) ∧ (f a s').run = some (.ok r) := by
  rw [run_bind] at e
  obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases y with _ | y
  · cases e
  · exact ⟨_, _, e1, e⟩
theorem takes (k : ℕ) : ∀ (l : List ℕ) {s a s'}, ((l.mapM fun _ => take k : P _) s).run = some (.ok (a, s')) → s' = s.drop (k * l.length)
  | [], _, _, _, e => by cases e; rfl
  | _ :: l, s, _, _, e => by
    rw [List.mapM_cons] at e
    obtain ⟨_, s1, e1, e⟩ := bind_ok e
    obtain ⟨_, s2, e2, e⟩ := bind_ok e
    cases e
    rw [takes k l e2, (take_length e1).2.2.1, List.drop_drop, List.length_cons, Nat.mul_succ, Nat.add_comm]
theorem run_catch (p : P β) (h : Abort → P β) (s : Bytes) : (tryCatch p h s).run = (p s).run >>= fun
    | .ok a => some (.ok a) | .error e => (h e s).run := by
  show (p s).run >>= _ = _
  congr; funext y; cases y <;> rfl

theorem answer_used (K : Signer Γ) (O x tr m b y) : Yields (answer K O x tr m b y) fun r => r.2 = .used ∧ y.rank = 4 := by
  unfold answer
  refine .bind fun _ => .bind fun _ => ?_
  cases y <;> first
    | exact fun s r e => by cases e
    | (repeat' first | exact .throw | exact .pure ⟨rfl, rfl⟩ | refine .bind fun _ => ?_ | split)
theorem steps_rank (K : Signer Γ) (O u v) : ∀ i : ℕ, ∀ f ∈ (steps K O u v)[i]?, ∀ x tr m b y,
    Yields (f x tr m b y) fun r => y.rank ≤ i ∧ i < r.2.rank := by
  rintro (_ | _ | _ | _ | _ | i) f ⟨⟩ <;> intro x tr m b y
  · cases y <;> first | exact .throw | (unfold commit; repeat' first | exact .pure (by simp [Held.rank]) | refine .bind fun _ => ?_)
  · unfold reveal
    cases y <;> repeat' first | exact .throw | exact .pure (by simp [Held.rank]) | refine .bind fun _ => ?_
  · cases y <;> first | exact .throw | (unfold score; repeat' first | exact .pure (by simp [Held.rank]) | refine .bind fun _ => ?_)
  · cases y <;> first | exact .throw | (unfold prove; repeat' first | exact .pure (by simp [Held.rank]) | refine .bind fun _ => ?_)
  · exact fun s r e => by obtain ⟨h1, h2⟩ := answer_used K O x tr m b y s r e; rw [h1, h2]; exact ⟨le_rfl, by simp [Held.rank]⟩

theorem rules : Rules := by
  intro Γ K O u v x tr m
  refine ⟨fun i f hf request h r s => ?_, fun b y s r => ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩⟩
  · intro b e
    simp only [blocking] at e
    split_ifs at e with c1 c2
    · cases e; exact .inl ⟨rfl, .inl c1, by simp [Except.isOk, Except.toBool]⟩
    · cases e; exact .inl ⟨rfl, .inr c2, by simp [Except.isOk, Except.toBool]⟩
    · obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | ⟨y, _⟩ <;> cases e2
      · exact .inr ⟨_, _, rfl, by simp [Except.isOk, Except.toBool]⟩
      · exact .inr ⟨_, _, rfl, by simpa [Except.isOk, Except.toBool] using steps_rank K O u v i f hf _ _ _ _ _ _ _ e1⟩
  · cases y <;> first | cases e | skip
    refine ⟨_, _, _, _, _, _, rfl, ?_⟩
    obtain ⟨_, s1, e1, e⟩ := bind_ok e
    obtain ⟨_, s2, e2, e⟩ := bind_ok e
    obtain ⟨_, s3, e3, e⟩ := bind_ok e
    obtain ⟨_, s4, e4, e⟩ := bind_ok e
    obtain ⟨_, s5, e5, -⟩ := bind_ok e
    obtain rfl : s1 = s := by rw [run_orElse] at e1; revert e1; cases K.part (b % Γ.turns) <;> rintro ⟨⟩; rfl
    obtain rfl : s3 = [] := by
      rw [run_done] at e4
      by_contra g
      rw [if_neg g] at e4; cases e4
    have t := take_length e3
    have := takes 48 _ e2
    rw [List.length_range] at this
    rw [← needs _ _ _ _ e5, t.2.1, ← this, List.take_of_length_le (by have := congrArg List.length t.2.2.1; simp at this; omega)]
  · cases y <;> first | cases e | skip
    · obtain ⟨k, _, e1, e⟩ := bind_ok e
      obtain ⟨_, _, -, e⟩ := bind_ok e
      cases e
      exact .inl ⟨_, k, rfl, (show Yields K.attempt (· < K.size) from .bind fun _ => .then (needs _ _) fun _ g => .pure g) _ _ e1, rfl⟩
    · obtain ⟨_, _, e0, e⟩ := bind_ok e
      cases e0
      obtain ⟨⟨proof, good⟩, _, e1, e⟩ := bind_ok e
      obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, -, e⟩ := bind_ok e
      cases e
      refine .inr ⟨_, _, _, _, _, _, _, rfl, rfl, ?_⟩
      rw [run_catch, run_map] at e1
      revert e1
      generalize ExceptT.run (K.prove O x tr b _ s) = z
      rcases z with _ | a | z
      · nofun
      · intro e1
        simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some] at e1
        split at e1 <;> cases e1
        simp
      · rintro ⟨⟩; simp
  · obtain ⟨_, _, e0, e⟩ := bind_ok e
    cases e0
    obtain ⟨k, _, e1, e⟩ := bind_ok e
    have ek : k = number (s.take 2) := by rw [run_num] at e1; split at e1 <;> cases e1; rfl
    cases y <;> first | cases e | skip
    · obtain ⟨_, _, e2, -⟩ := bind_ok e
      exact .inl ⟨_, by rw [← ek, needs _ _ _ _ e2]⟩
    · obtain ⟨_, _, -, e⟩ := bind_ok e
      obtain ⟨_, _, e2, -⟩ := bind_ok e
      obtain ⟨w, hw, g⟩ := needs _ _ _ _ e2
      cases hw
      exact .inr ⟨_, _, _, rfl, g⟩

end Bound
end Refine.Pingo
