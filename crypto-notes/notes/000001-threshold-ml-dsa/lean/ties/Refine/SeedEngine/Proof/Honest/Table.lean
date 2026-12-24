import Refine.SeedEngine.Statement.HonestRun
import Refine.SeedEngine.Proof.Honest.Draw
import Refine.SeedEngine.Proof.Honest.Forms
import Refine.SeedEngine.Proof.Honest.Local
import Refine.SeedEngine.Proof.Run.SafeReply
/-! # A table that follows the rules shares all wires -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
variable {P : Plan}

/-- A local wire holds bits. Its operands are earlier wires of bits, and its coefficients stand in time. -/
theorem local_more {w : ℕ} (h : NodeF P w) (l : Local (node P w).op) :
    (node P w).ring = .Bit ∧ (∀ a ∈ operands (node P w).op, Feeds P w a) ∧
    ∀ p ∈ coefficients (node P w).op, IsShown P p .Bit (node P w).count.val ∧ (shown P p).ready.val ≤ (node P w).ready.val := by
  obtain ⟨-, -, -, -, h⟩ := h
  cases e : (node P w).op <;> simp only [e, Local, operands, coefficients] at h l ⊢
  case Sum l _ => exact ⟨h.1, fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact (h.2.2 b hb).1, by simp⟩
  case Concat l => exact ⟨h.1, fun a ha => by obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha; exact (h.2.2 b hb).1, by simp⟩
  case OfSet => exact ⟨h.1, by simp, by simp⟩
  case Xor => exact ⟨h.1, by simp [h.2.1.1, h.2.2.1], by simp⟩
  case Not => exact ⟨h.1, by simp [h.2.1], by simp⟩
  case And => exact ⟨h.1, by simp [h.2.1.1], by simpa using h.2.2⟩
  case Flip => exact ⟨h.1, by simp [h.2.1.1], by simpa using h.2.2⟩
  case Zero => exact ⟨h, by simp, by simp⟩
theorem local_facts {w : ℕ} (h : NodeF P w) (l : Local (node P w).op) :
    (node P w).ring = .Bit ∧ ∀ a ∈ operands (node P w).op, a < w ∧ (node P a).ring = .Bit :=
  ⟨(local_more h l).1, fun a ha => ⟨((local_more h l).2.1 a ha).1, ((local_more h l).2.1 a ha).2.1⟩⟩

theorem tableShares_holds : TableShares := by
  intro T aes P setup seed k rid h pl A R given
  have drawn : ∀ w < P.nodes.val.length, ∀ r a, (node P w).op = .Drawn r a → T.Shares P w := fun w hw r a e => by
    obtain ⟨e1, e2⟩ := R.drawn w hw r a e
    exact ((drawShares_holds aes P setup seed k _ rid (fun _ => T.mem) h A w hw r a e rfl).1 _ h.preparers_lt).congr
      (fun j hj => (e2 j hj).symm) e1.symm
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
  intro hw ns
  by_cases l : Local (node P w).op
  · obtain ⟨hb, ho⟩ := local_facts (h.nodesF w hw) l
    obtain ⟨f1, f2, f3⟩ := R.formed w hw l
    obtain ⟨p1, p2, -⟩ := pl.sums w hw
    have L := localShares_holds P (fun j => ⟨T.points j, T.values, T.publics, T.handed, []⟩) T.values T.publics h _ h.preparers_lt w hw
    obtain ⟨j0, hj0⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h.preparers_card)
    unfold Table.Shares
    rw [hb]
    by_cases c : ∃ U, (node P w).op = .OfSet U
    · obtain ⟨U, e⟩ := c
      exact (L.1 U e (p2 U e) (f2 U e) fun _ _ _ => rfl).congr (fun j hj => (f1 j hj).1.symm) rfl
    · have c : ∀ U, (node P w).op ≠ .OfSet U := fun U e => c ⟨U, e⟩
      refine (L.2 l c (fun a ha => ?_) fun p hp => ⟨f3 p hp, fun _ _ => rfl⟩).congr (fun j hj => (f1 j hj).1.symm) ((f1 j0 hj0).2 c).symm
      have := ih a (ho a ha).1 ((ho a ha).1.trans hw) (p1 a ha).2
      unfold Table.Shares at this
      rwa [(ho a ha).2, (p1 a ha).1] at this
  · cases e : (node P w).op with
    | Drawn r a => exact drawn w hw r a e
    | Given => exact given w (by simp [givens, hw, e]) ns
    | Shown =>
      obtain ⟨s, hs, es⟩ := (pl.sums w hw).2.2.2 e
      obtain ⟨o, eo, rfl⟩ := Option.map_eq_some_iff.1 es
      obtain ⟨p, hp, rfl⟩ := Safe.exists_step hs
      have S := h.stepsF p hp
      obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (Safe.out_facts (h.steps p hp) eo).1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, hout, -⟩ := S
      obtain ⟨⟨a1, a2, a3⟩, r, i, ed⟩ := hm a ea
      obtain ⟨-, o2, o3⟩ := hout o eo
      obtain ⟨s1, s2⟩ := R.shown _ hs a ea o eo
      have D := drawn _ a1 r i ed
      unfold Table.Shares at D ⊢
      rw [a2, a3] at D
      rw [o2, o3, (pl.masks _ hs a ea).1 o eo]
      exact (D.add h.degree (.const h.degree (s1.sub h.degree (.inl rfl) D.1) ..)).congr (fun j hj => (s2 j hj).symm)
        (add_sub_self h.degree D.1 s1)
    | Second => simpa only [e] using (h.nodesF w hw).2.2.2.2
    | _ => exact absurd (by rw [e]; trivial) l

end Refine.SeedEngine.Batch.Proof
