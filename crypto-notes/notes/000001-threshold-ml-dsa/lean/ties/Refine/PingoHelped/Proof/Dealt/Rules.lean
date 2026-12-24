import Refine.PingoHelped.Statement.DealtRules
import Refine.PingoHelped.Proof.Rules
/-! # A block on dealt masks serves once, and Reveal fixes the role -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)

theorem steps_rank (S : Signer) (O u a own) : ∀ i : ℕ, ∀ f ∈ (S.steps O u a own)[i]?, ∀ x tr l v b y,
    Yields (f x tr l v b y) fun r => y.rank = i ∧ r.2.rank = i + 1 := by
  rintro (_ | _ | _ | _ | _ | i) f ⟨⟩ <;> intro x tr l v b y
  · cases y <;> first | exact .throw | (unfold Signer.commit; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · unfold Signer.reveal
    cases y <;> cases a <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
      repeat' first | exact .throw | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_
  · cases y <;> first | exact .throw | (unfold Signer.score; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · cases y <;> first | exact .throw | (unfold Signer.prove; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)
  · cases y <;> first | exact .throw | (unfold Signer.answer; repeat' first | exact .pure (by simp [Block.rank]) | refine .bind fun _ => ?_)

theorem once : Once := by
  refine fun S O u a own x tr l v request => ⟨fun r s => ?_, fun b y e => ?_, fun b => ?_, fun w f hf s hs => ?_, fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩
  · intro b i f hf e
    have h := steps_rank S O u a own i f hf x tr l v b x.blocks[b]!
    simp only [Signer.blocking] at e
    split_ifs at e with c1 c2
    · cases e; exact .inl ⟨rfl, .inl c1, by simp [Except.isOk, Except.toBool]⟩
    · cases e; exact .inl ⟨rfl, .inr c2, by simp [Except.isOk, Except.toBool]⟩
    · obtain ⟨y, e1, e2⟩ := Option.map_eq_some_iff.1 e
      rcases y with _ | y <;> cases e2
      · exact .inr ⟨.used, by simp [Except.isOk, Except.toBool, b], by simp [Except.isOk, Except.toBool]⟩
      · have q := h _ _ e1
        have : y.1.2 = .used ↔ i = 4 := by
          rcases c : y.1.2 <;> simp only [c, Block.rank] at q <;> simp <;> omega
        exact .inr ⟨y.1.2, by simp [Except.isOk, Except.toBool, this, b], by simpa [Except.isOk, Except.toBool] using q⟩
  · simp only [Signer.ahead] at e
    split at e
    · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨_, rfl⟩
    · cases e; exact ⟨_, rfl⟩
  · simp only [Signer.close]
    split <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf hs
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> rfl

theorem roles : Roles := by
  refine fun S O x tr l b y request z => ⟨fun a own e => ?_, fun u e => ?_, fun u e => ?_⟩
  · unfold Signer.reveal at e
    obtain ⟨V, s1, e1, e⟩ := bind_ok e
    obtain ⟨rfl, rfl⟩ : V = number (request.take 8) ∧ s1 = request.drop 8 := by
      rw [run_map, run_take] at e1
      split at e1 <;> cases e1
      exact ⟨rfl, rfl⟩
    obtain ⟨_, s2, e2, e⟩ := bind_ok e
    obtain ⟨ad, rfl⟩ : (S.Admits (number (request.take 8)) ∧ (number (request.take 8)).testBit S.j = a) ∧ s2 = request.drop 8 := by
      rw [run_need] at e2
      split at e2 <;> cases e2
      exact ⟨‹_›, rfl⟩
    refine ⟨ad.1, ad.2, ?_⟩
    have last {e t sd cm c w s z} (h : ((do need c .Refused; pure w : P (Bytes × Block)) s).run = some (.ok z)) :
        Block.committed e t sd cm = .committed e t sd cm ∧ c ∧ z.1 = w := by
      obtain ⟨_, _, e7, h⟩ := bind_ok h
      cases h
      rw [run_need] at e7
      exact ⟨rfl, (by by_contra q; rw [if_neg q] at e7; cases e7), rfl⟩
    cases a
    · simp only [Bool.false_eq_true, if_false, pure_bind] at e ⊢
      obtain ⟨_, _, e3, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e3
      obtain ⟨_, _, e4, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e4
      obtain ⟨_, _, e5, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e5
      obtain ⟨_, _, e6, e⟩ := bind_ok e
      rw [run_done] at e6
      split at e6 <;> cases e6
      cases y <;> try cases e
      exact ⟨_, _, _, _, _, List.take_of_length_le (List.drop_eq_nil_iff.1 ‹_›), last e⟩
    · simp only [if_true, pure_bind] at e ⊢
      obtain ⟨mu, _, e3, e⟩ := bind_ok e
      rw [run_orElse] at e3
      cases own <;> cases e3
      obtain ⟨_, _, e4, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e4
      obtain ⟨_, _, e5, e⟩ := bind_ok e
      obtain ⟨rfl, rfl⟩ := take_ok e5
      obtain ⟨_, _, -, e⟩ := bind_ok e
      cases y <;> try cases e
      exact ⟨_, _, _, _, _, rfl, last e⟩
  · cases y <;> try cases e
    rename_i w t ct mu cms padded
    have : Yields (S.score O x b u (.bound w t ct mu cms padded)) fun r => ∃ picks sent, r.2 = .scored w t ct picks sent := by
      unfold Signer.score; repeat' first | exact .pure ⟨_, _, rfl⟩ | refine .bind fun _ => ?_
    obtain ⟨_, _, h⟩ := this _ _ e
    exact ⟨_, _, _, _, _, _, _, _, rfl, h⟩
  · cases y <;> try cases e
    rename_i w t ct picks sent
    have : Yields (S.prove O x tr b u (.scored w t ct picks sent)) fun r => ∃ p, p.ct = ct ∧ r.2 = .proved p := by
      unfold Signer.prove; repeat' first | exact .pure ⟨_, rfl, rfl⟩ | refine .bind fun _ => ?_
    obtain ⟨p, rfl, h⟩ := this _ _ e
    exact ⟨_, _, _, _, p, rfl, h⟩

end Refine.PingoHelped.Dealt
