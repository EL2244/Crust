import Refine.PingoHelped.Statement.Rules
import Refine.Pingo.Proof.Rules
/-! # A block serves once, and Reveal fixes the role -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
variable {Γ : Family} {β : Type}

theorem answer_used (K : Signer Γ) (O x tr m b y) : Yields (K.answer O x tr m b y) fun r => r.2 = .used ∧ y.rank < 5 := by
  unfold Signer.answer
  cases y <;> first
    | exact fun s r e => by cases e
    | (repeat' first | exact .pure ⟨rfl, by simp [Block.rank]⟩ | refine .bind fun _ => ?_ | split)
theorem steps_rank (K : Signer Γ) (O u a own) : ∀ i : ℕ, ∀ f ∈ (K.steps O u a own)[i]?, ∀ x tr m b y,
    Yields (f x tr m b y) fun r => y.rank ≤ i ∧ i < r.2.rank := by
  rintro (_ | _ | _ | _ | _ | i) f ⟨⟩ <;> intro x tr m b y
  · cases y <;> first | exact .throw | (unfold Signer.commit; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · unfold Signer.reveal
    cases y <;> repeat' first | exact .throw | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_
  · cases y <;> first | exact .throw | (unfold Signer.score; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · cases y <;> first | exact .throw | (unfold Signer.prove; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · exact fun s r e => by obtain ⟨h1, h2⟩ := answer_used K O x tr m b y s r e; rw [h1]; exact ⟨by omega, by simp [Block.rank]⟩

theorem once : Once := by
  intro Γ K O u a own x tr m request r s b
  have key (f : Pool → Bytes → List Roots → ℕ → Block → P (Bytes × Block)) (Q : Block → Prop)
      (h : Yields (f x tr m b x.blocks[b]!) fun r => Q r.2) (e : blocking f request (.ready x tr m) = some (r, s)) :
      s = .ready x tr m ∧ (request.length < 2 ∨ x.blocks.length ≤ b) ∧ ¬ r.isOk ∨
      ∃ y, s = .ready { x with blocks := x.blocks.set b y } tr m ∧ if r.isOk then Q y else y = .used := by
    simp only [Refine.Pingo.blocking] at e
    split_ifs at e with c1 c2
    · cases e; exact .inl ⟨rfl, .inl c1, by simp [Except.isOk, Except.toBool]⟩
    · cases e; exact .inl ⟨rfl, .inr c2, by simp [Except.isOk, Except.toBool]⟩
    · obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | y <;> cases e2
      · exact .inr ⟨_, rfl, by simp [Except.isOk, Except.toBool]⟩
      · exact .inr ⟨_, rfl, by simpa [Except.isOk, Except.toBool] using h _ _ e1⟩
  refine ⟨fun i f hf => key f (fun y => _ ≤ i ∧ i < y.rank) (steps_rank K O u a own i f hf _ _ _ _ _), fun e ok => ?_⟩
  rcases key _ (· = .used) (fun s r e => (answer_used K O x tr m b _ s r e).1) e with ⟨-, -, h⟩ | ⟨y, h1, h2⟩
  · exact absurd ok h
  · rw [if_pos ok] at h2; rw [h1, h2]

theorem bind_ok {δ} {p : P β} {f : β → P δ} {s z} (e : ((p >>= f) s).run = some (.ok z)) :
    ∃ a s', (p s).run = some (.ok (a, s')) ∧ (f a s').run = some (.ok z) := by
  rw [run_bind] at e
  obtain ⟨y, e1, e⟩ := Option.bind_eq_some_iff.1 e
  rcases y with _ | y
  · cases e
  · exact ⟨_, _, e1, e⟩
theorem take_ok {n s a s'} (e : (take n s).run = some (.ok (a, s'))) : a = s.take n ∧ s' = s.drop n := by
  rw [run_take] at e
  split at e <;> cases e
  exact ⟨rfl, rfl⟩
theorem message_ok {a own s mu s'} (e : (Signer.message a own s).run = some (.ok (mu, s'))) : if a then own = some mu else mu = s := by
  unfold Signer.message at e
  cases a
  · obtain ⟨_, _, e1, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ := take_ok e1
    obtain ⟨_, _, e2, e⟩ := bind_ok e
    rw [run_done] at e2
    have h : List.drop 64 s = [] := by by_contra c; rw [if_neg c] at e2; cases e2
    cases e
    simpa using List.take_of_length_le (List.drop_eq_nil_iff.1 h)
  · obtain ⟨_, _, e1, e⟩ := bind_ok e
    obtain ⟨_, _, -, e⟩ := bind_ok e
    cases e
    rw [run_orElse] at e1
    cases own <;> cases e1
    simp
theorem roles : Roles := by
  intro Γ K O x tr m b y request z
  refine ⟨fun a own e => ?_, fun u e => ?_, fun u e => ?_, fun e => ?_, fun e => ?_⟩
  · unfold Signer.reveal at e
    obtain ⟨V, s1, e1, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ : V = number (request.take 8) ∧ s1 = request.drop 8 := by
      rw [run_map, run_take] at e1
      split at e1 <;> cases e1
      exact ⟨rfl, rfl⟩
    obtain ⟨_, s2, e2, e⟩ := bind_ok e
    obtain ⟨ad, rfl⟩ : (K.Admits (number (request.take 8)) ∧ (number (request.take 8)).testBit (K.party K.j) = a) ∧ s2 = request.drop 8 := by
      rw [run_need] at e2
      split at e2 <;> cases e2
      exact ⟨‹_›, rfl⟩
    obtain ⟨cms, s3, e3, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ := take_ok e3
    refine ⟨ad.1, ad.2, ?_⟩
    cases y <;> try cases e
    · obtain ⟨sum, s4, e4, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e4
      obtain ⟨mu, s5, e5, e⟩ := bind_ok e
      cases e
      exact .inl ⟨mu, message_ok e5, rfl, rfl⟩
    · obtain ⟨padded, s4, e4, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e4
      obtain ⟨mu, s5, e5, e⟩ := bind_ok e
      obtain ⟨o, s6, e6, e⟩ := bind_ok e
      obtain ⟨_, s7, e7, e⟩ := bind_ok e
      cases e
      rw [run_orElse] at e6
      rw [run_need] at e7
      refine .inr ⟨mu, _, _, _, _, o, ?_, message_ok e5, rfl, ?_, rfl⟩
      · rcases q : K.slot b with _ | o' <;> rw [q] at e6 <;> cases e6
        rfl
      · by_contra c; rw [if_neg c] at e7; cases e7
  · cases y <;> try cases e
    rename_i seed l
    have : Yields (K.commit O x tr b u (.rooted seed l)) fun r => (K.slot b).isSome ∧
        ∃ t sd, r.2 = .committed l t sd (commitment (input x.pid [b, K.party K.j]) sd) := by
      unfold Signer.commit
      refine .bind fun _ => .bind fun _ => .then (R := fun _ => (K.slot b).isSome) (fun s r e => ?_) fun _ h => ?_
      · rw [run_orElse] at e
        cases q : K.slot b <;> rw [q] at e <;> cases e
        rfl
      · repeat' first | exact .pure ⟨h, _, _, rfl⟩ | refine .bind fun _ => ?_
    obtain ⟨h1, _, _, h⟩ := this _ _ e
    exact ⟨h1, _, _, _, _, rfl, h⟩
  · cases y <;> try cases e
    rename_i l t ct mu cms padded
    have : Yields (K.score O x b u (.bound l t ct mu cms padded)) fun r => ∃ picks sent, r.2 = .scored l t ct picks sent := by
      unfold Signer.score; repeat' first | exact .pure ⟨_, _, rfl⟩ | refine .bind fun _ => ?_
    obtain ⟨_, _, h⟩ := this _ _ e
    exact ⟨_, _, _, _, _, _, _, _, rfl, h⟩
  · cases y <;> try cases e
    rename_i l t ct picks sent
    have : Yields (K.prove O x tr b (.scored l t ct picks sent)) fun r => ∃ p, p.ct = ct ∧ r.2 = .proved p := by
      unfold Signer.prove; repeat' first | exact .pure ⟨_, rfl, rfl⟩ | refine .bind fun _ => ?_
    obtain ⟨p, rfl, h⟩ := this _ _ e
    exact ⟨_, _, _, _, p, rfl, h⟩
  · unfold Signer.answer at e
    cases y <;> first | exact .inl ⟨_, rfl⟩ | exact .inr ⟨_, rfl⟩ | cases e

end Refine.PingoHelped
