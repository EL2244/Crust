import LateApproval.Statement.Wire
import LateApproval.Proof.Gate
import MoulinTables.Witness.Wire.Wins
import MoulinTables.Witness.Two.Wire.Wins

/-! # The games on messages can be won

A forger with no bound on its work asks for the key, finds a short key for `t` and signs the empty message. Nobody approves. It wins behind the gate, for each
notion, exactly as often as the key passes its test. So the claims on messages are no statements about games that cannot be won. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinCores.Wire.Witness.Wins (rob one_call)
open MoulinTables.Witness (shownKey keysPass)
open MoulinTables.Wire.Witness (ends pr_ends)

namespace Witness
open MoulinTables (Profile)
variable {p : Profile} {Q α : Type} {R : Q → Type}
/-- One move that the gate does not read, and then calls of the hash alone, leave the gate as it was. -/
theorem gated_one (d : Door p R) {x : Q} (ho : d.opens x = none) (hj : ∀ r, d.joins x r = none) (f : R x → P α) :
    d.gated (silent (call (R := Two (fun _ => Out) R) (.inr x) >>= fun r => (f r).via fun z => call (R := Two (fun _ => Out) R) (.inl z))) =
      call (R := Two (fun _ => Out) R) (.inr x) >>= fun r => ((·, {}) <$> f r).via fun z => call (R := Two (fun _ => Out) R) (.inl z) := by
  have tail (c : P α) (G : Gate p) : (silent (c.via fun z => call (R := Two (fun _ => Out) R) (.inl z))).serve d.step G =
      ((·, G) <$> c).via fun z => call (R := Two (fun _ => Out) R) (.inl z) := by
    rw [silent, via_via, serve_via, via_map, ← serve_still]
    exact congrArg (fun g => Prog.serve g c G) (funext₂ fun z B => by rw [via_call, serve_call]; rfl)
  rw [Door.gated, silent, via_bind, via_call, serve_seq, serve_call, d.step_open (by simp [ho]), bind_map_left]
  exact congrArg _ (funext fun r => by rw [hj]; exact tail _ _)
/-- With no approval, no message is approved. -/
theorem not_approved {C : Finset p.Party} (h : #p.preparers + #C < 2 * p.T) (msg : Bytes) : ¬ ({} : Gate p).Approved C msg := by
  rintro ⟨l, -, a, b, c⟩
  have := card_le_card a
  have := card_le_card (show l.signers ⊆ C from fun j m => by_contra fun n => c j (mem_sdiff.2 ⟨m, n⟩))
  omega
theorem pr_game {G : P Prop} (same : G.Same (sample (ideal Stock.key) >>= ends)) :
    Pr G = (Stock.key.toOuterMeasure {s | MoulinTables.KeyTest s}).toReal ∧ 0.66 ≤ Pr G := by
  have e : Pr G = (Stock.key.toOuterMeasure {s | MoulinTables.KeyTest s}).toReal := by
    rw [MoulinCores.Hash.pr_same same, MoulinCores.Hash.pr_sample, ← mean_ind,
      mean_congr (g' := fun key => ind (MoulinTables.KeyTest key.2)) _ fun key hkey => ?_]
    · simp only [ideal, mean_bind', mean_pure', mean_const]
    · have s : key.2 ∈ Stock.key.support := by
        simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hkey
        obtain ⟨_, -, s, hs, rfl⟩ := hkey; exact hs
      exact pr_ends (Stock.key_short s).1 (Stock.key_short s).2
  refine ⟨e, e ▸ (ENNReal.ofReal_le_iff_le_toReal ?_).1 keysPass⟩
  rw [← mean_ind]; exact mean_ind_ne_top _ _
end Witness
open Witness

namespace Three.Wire.Witness
open MoulinTables MoulinTables.Wire
open MoulinTables.Wire.Witness (thief)
variable {p : Profile}
/-- A book with no message sent and no complete list excuses nothing. -/
theorem blank_book {C : Finset p.Party} (h : #p.preparers + #C < 2 * p.T) {B : Book p} (a : B.called = fun _ => ∅) (b : B.records = fun _ => none)
    (msg ν) : ¬ Excused C B {} msg ν := by
  cases ν
  · rintro ⟨n, r, e, -⟩; simp [b] at e
  · rintro ⟨v, -, -, ⟨j, m⟩, e⟩; simpa [a] using e j m
  · exact not_approved h msg
/-- **The game on messages can be won,** for each notion, exactly as often as a stock key passes the key test. -/
theorem winnable (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (ok : p.Ok) (hC : #C ≤ p.f) :
    Pr (game C C' Q ν (silent (thief R))) = (Stock.key.toOuterMeasure {s | KeyTest s}).toReal ∧ 0.66 ≤ Pr (game C C' Q ν (silent (thief R))) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have e : (move (R := R) C C' Q key (.call .key fun _ => {}) ({}, {})).Same
      (pure ((shownKey key, none), { book := { key := shownKey key, keyed := True } }, {})) := by
    rw [move, if_pos (by trivial), booked, Book.step, if_neg not_false, serve_map, vault, serve_call]
    simp only [Stays, if_true, map_eq_pure_bind]
    exact (Prog.Same.sample_pure _ _).trans (.refl _)
  rw [thief, gated_one door rfl (fun _ => rfl), Clerk.played]
  refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R × Vault p) Table.law
    (h := fun | .inl z, s => (·, s) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s)
    (fun _ _ => rfl) e fun r => (·, ({} : Gate p)) <$> rob r.1).left _).trans (.of_eq ?_)
  have no (msg) := blank_book (B := { key := shownKey key, keyed := True }) (by have := ok.overlap; omega : #p.preparers + #C < 2 * p.T) rfl rfl msg ν
  rw [bind_map_left, bind_map_left, ends]
  refine congrArg _ (funext fun a => ?_)
  simp only [no, not_false_eq_true, List.not_mem_nil, bind_pure_comp]
end Three.Wire.Witness

namespace Two.Wire.Witness
open MoulinTables.Two MoulinTables.Two.Wire
open MoulinTables.Two.Wire.Witness (thief)
variable {p : Profile}
/-- A book with no message sent and no complete list excuses nothing. -/
theorem blank_book {C : Finset p.Party} (h : #p.preparers + #C < 2 * p.T) {B : Book p} (a : B.called = fun _ => ∅) (b : B.records = fun _ => none)
    (msg ν) : ¬ Excused C B {} msg ν := by
  cases ν
  · rintro ⟨n, r, e, -⟩; simp [b] at e
  · rintro ⟨v, -, -, ⟨j, m⟩, e⟩; simpa [a] using e j m
  · exact not_approved h msg
/-- **The game on messages in two rounds can be won,** for each notion, exactly as often as a stock key passes the key test. -/
theorem winnable (R : Rings p) (C C' : Finset p.Party) (Q : ℕ) (ν : Notion) (ok : p.Ok) (hC : #C ≤ p.f) :
    Pr (game C C' Q ν (silent (thief R))) = (Stock.key.toOuterMeasure {s | MoulinTables.KeyTest s}).toReal ∧
      0.66 ≤ Pr (game C C' Q ν (silent (thief R))) := by
  refine pr_game (Prog.Same.right _ fun key => ?_)
  have e : (move (R := R) C C' Q key (.call .key fun _ => {}) ({}, {})).Same
      (pure ((shownKey key, none), { book := { key := shownKey key, keyed := True } }, {})) := by
    rw [move, if_pos (by trivial), MoulinTables.Two.Wire.beside, Book.step, if_neg not_false, serve_map, vault, serve_call]
    simp only [Stays, if_true, map_eq_pure_bind]
    exact (Prog.Same.sample_pure _ _).trans (.refl _)
  rw [thief, gated_one door rfl (fun _ => rfl), Clerk.played]
  refine ((one_call (A := Move.Reply (R := R)) (σ := Desk R × Vault p) Table.law
    (h := fun | .inl z, s => (·, s) <$> call (R := Common.Two (fun _ => Out) Table.Val) (.inl z) | .inr x, s => move C C' Q key x s)
    (fun _ _ => rfl) e fun r => (·, ({} : Gate p.toProfile)) <$> rob r.1).left _).trans (.of_eq ?_)
  have no (msg) := blank_book (B := { key := shownKey key, keyed := True }) (by have := ok.overlap; omega : #p.preparers + #C < 2 * p.T) rfl rfl msg ν
  rw [bind_map_left, bind_map_left, ends]
  refine congrArg _ (funext fun a => ?_)
  simp only [no, not_false_eq_true, List.not_mem_nil, bind_pure_comp]
end Two.Wire.Witness

end LateApproval
