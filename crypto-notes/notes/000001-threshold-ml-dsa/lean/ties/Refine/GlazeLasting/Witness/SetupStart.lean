import Refine.GlazeLasting.Statement.SetupStart
import Refine.GlazeLasting.Witness.Setup
import Refine.GlazeLasting.Witness.Streams
import Refine.GlazeLasting.Proof.Session.Gate
import Refine.MoulinUnaided.Proof.Honest
import Refine.MoulinUnaided.Proof.Engine.Crs
/-! # A set-up starts -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Refine.MoulinUnaided.Wire (Engine calls encode)

theorem task_short : ∀ ps : List Bytes, (∀ p ∈ ps, p.length ≤ 100) → (encode ps).length ≤ 103 * ps.length
  | [], _ => le_rfl
  | p :: ps, h => by
    have := task_short ps fun q m => h q (by simp [m])
    have c : Nat.clog 256 (8 * p.length + 1) ≤ 2 := Nat.clog_le_of_le_pow (by have := h p (by simp); omega)
    have := h p (by simp)
    simp only [encode, List.flatMap_cons, List.length_append, MoulinUnaided.Wire.leftEncode, List.length_cons, List.length_reverse, MoulinUnaided.Wire.le,
      MoulinUnaided.Wire.pack, List.length_ofFn, List.length_nil] at *
    omega
/-- The coordinator takes 64 bytes from each party in round 0. -/
theorem first_taken {ε ω : Type} (En : Engine ε ω) (a : Ask) {i : ℕ} (hi : i < a.N) {y : Bytes} (hy : y.length = 64) : ∃ d, (Desk.start En a).1.take i y = .ok d := by
  have size (k) : (Desk.start En a).1.size i k = 0 := by
    have p (g : Prop) : ¬ 0 = proves g := by unfold proves; split <;> omega
    simp [Desk.size, Desk.part, Desk.start, Desk.opened, Ask.summed, linked, turnIn, p]
  have piece (c k) : (Desk.start En a).1.piece i c y k = [] := by simp [Desk.piece, size]
  have sent : ((a.fields En 0).flatMap (·.sent ⟨false, a.indices, 0⟩ i)) = [.bytes 64] := by
    simp [Ask.fields, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, MoulinUnaided.Wire.Field.sent, MoulinUnaided.Wire.Parties.places, MoulinUnaided.Wire.Field.entryOf, MoulinUnaided.Wire.Parties.IsNew, Ask.indices, hi]
  have none : (unpackZ 0 []).isSome := by simp [unpackZ, wordsZ, number]
  unfold Desk.take
  simp only [size, piece]
  simp only [Desk.start, Desk.opened, Ask.channel, sent, MoulinUnaided.Wire.Gather.take, MoulinUnaided.Wire.check]
  rw [need_pos hi, need_pos (by simp [hy, MoulinUnaided.Wire.len, MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.bytes]), need_pos (by simp [none]), need_pos (by simp), need_pos (by simp),
    if_pos ⟨by simp [MoulinUnaided.Wire.Gather.owing, Ask.fields, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, MoulinUnaided.Wire.senders, MoulinUnaided.Wire.Parties.places, Ask.indices, hi],
      MoulinUnaided.Wire.fits_bytes (by simp [hy, MoulinUnaided.Wire.len, MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.bytes])⟩]
  exact ⟨_, rfl⟩

theorem starts : Starts := fun w => by
  refine ⟨⟨⟨Array.repeat 64#usize 0#u8, params.Form.LATE, 2#usize, 4#usize⟩, ⟨_, 2, 4⟩, Streams.one, _, ⟨⟨rfl, rfl, rfl, by simp [Ask.Fits]⟩, rfl⟩,
    ⟨rfl, by simp [Member.Sized, Streams.one, Streams.four, Glaze.strs]⟩, rfl, rfl, by simp [Streams.one, Streams.four, Glaze.strs]⟩, ?_⟩
  intro q a m μ count fresh hq hm ⟨h1, h2, h3⟩ hc hf A σ
  have hp : μ.party < a.N := h3 ▸ hm.2.2.2.2.2
  obtain ⟨ε, ω, En, _, L, B, plan, e, rfl, st, ready⟩ := met w hq μ.party hp
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (MoulinUnaided.Engine.strings calls rfl).1
  have h₁ : MoulinUnaided.Engine.Expanded calls { c₀ with keys := .new _ } := (spec_ok _).1 ((MoulinUnaided.Engine.strings calls rfl).2 c₀ h₀).2.1
  obtain ⟨c, ec, ex, stock, -⟩ := spec_imp_exists (expands (wide_of w) q a L _ hq e h₁ (by simp))
  have few := hq.1.2.2.2.2.2.2
  have short : (encode a.task).length ≤ 103 * a.task.length := task_short _ (by
    have k : a.key.length = 64 := by rw [← hq.2]; simp
    have : (a.indices.flatMap (le 2)).length = a.N * 2 := by rw [Session.flat_length (n := 2) fun _ _ => by simp]; simp [Ask.indices]
    simp only [Ask.task, List.forall_mem_cons, List.length_append, this, k]
    simp [MoulinUnaided.Wire.ascii, Glaze.digest, Mldsa.read]; omega)
  have := Session.big_size
  let task : Slice U8 := .from (unbytes (encode a.task)) (by simp [Ask.task] at short ⊢; omega)
  have et : bytes task.val = encode a.task := by simp [task]
  obtain ⟨y, ey, y0, y64⟩ : ∃ y, Run'.start calls En (MoulinUnaided.Wire.Stocks c L σ.crs σ.signers) μ a (bytes task.val) count.val (bytes fresh.val) = .ok y ∧
      y.2.round = 0 ∧ y.1.length = 64 := by
    unfold Run'.start
    rw [need_pos ⟨et, hc, h1⟩, need_pos ⟨h2, h3⟩, need_pos stock, need_pos hf]
    refine ⟨_, rfl, rfl, ?_⟩
    simp [Run'.send, MoulinUnaided.Wire.Chan.message, Ask.fields, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, Ask.channel, MoulinUnaided.Wire.Parties.places, Ask.indices, hp,
      MoulinUnaided.Wire.Stream.first]
  refine ⟨ε, ω, En, L, B, _, c, task, y, e, h₁, ec, ready c ex stock, et, ey, y0, first_taken En a hp y64, fun G X P => ?_⟩
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((P _ ε ω A En σ q a L B plan c hq e rfl rfl st).1 m μ task count fresh hm rfl)
  rw [ey] at hr
  cases r with
  | Err _ => exact hr.elim
  | Ok x => obtain ⟨t, s, hs, h⟩ := hr; exact ⟨x, s, er, t, hs, h.1⟩

end Refine.GlazeLasting.Setup
