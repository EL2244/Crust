import Refine.GlazeSamples.Proof.Setup.Lattice
import Refine.GlazeLasting.Witness.SetupStart
/-! # A set-up starts -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical
open Common (Bytes)
open GlazeLasting (Member Member.Sized unpackZ wordsZ Streams.one Streams.four Session.flat_length Session.big_size)
open GlazeLasting.Setup (Ask Ask.Fits Ask.fields Ask.indices Ask.channel Ask.summed Ask.opened need_pos proves task_short)
open Refine.MoulinUnaided.Wire (Engine calls encode)

/-- The coordinator takes 64 bytes from each party in round 0. -/
theorem first_taken {ε ω : Type} (En : Engine ε ω) (a : Ask) {i : ℕ} (hi : i < a.N) {y : Bytes} (hy : y.length = 64) : ∃ d, take (start En a).1 i y = .ok d := by
  have p (g : Prop) : ¬ 0 = proves g := by unfold proves; split <;> omega
  have cut (k) : cuts (start En a).1 i 64 y k = some (.replicate k 64, 64) := by
    unfold cuts
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldlM_append, ih]
      simp [GlazeLasting.Setup.Desk.part, start, opened, GlazeLasting.Setup.Desk.opened, Ask.summed, Shape.span, Shape.linked, Shape.turn, p, hy, List.replicate_succ']
  have sent : ((Shape.fields a En 0).flatMap (·.sent ⟨false, a.indices, 0⟩ i)) = [.bytes 64] := by
    simp [Shape.fields, Ask.fields, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, MoulinUnaided.Wire.Field.sent, MoulinUnaided.Wire.Parties.places, MoulinUnaided.Wire.Field.entryOf, MoulinUnaided.Wire.Parties.IsNew, Ask.indices, hi]
  have l64 : MoulinUnaided.Wire.len [MoulinUnaided.Wire.Form.bytes 64] = 64 := by simp [MoulinUnaided.Wire.len, MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.bytes]
  have none : (unpackZ 0 []).isSome := by simp [unpackZ, wordsZ, number]
  have piece (n k) (h : k < n) : (y.take (List.replicate n 64 ++ [64])[k + 1]!).drop (List.replicate n 64)[k]! = [] := by
    rw [← List.replicate_succ', getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by simpa using h)]; simp
  unfold take
  simp only [start, opened, GlazeLasting.Setup.Desk.opened, channel, Ask.channel, sent, l64] at cut ⊢
  simp only [cut, MoulinUnaided.Wire.Gather.take, MoulinUnaided.Wire.check]
  rw [need_pos hi, need_pos hy, need_pos (fun k hk => by simp only [piece _ k (show k < 2 * (a.N - 1) by omega)]; rw [if_neg (by decide), if_pos trivial]; exact none), need_pos (by simp), need_pos (by simp), need_pos (by simp), sent,
    if_pos ⟨by simp [MoulinUnaided.Wire.Gather.owing, Shape.fields, Ask.fields, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, MoulinUnaided.Wire.senders, MoulinUnaided.Wire.Parties.places, Ask.indices, hi],
      MoulinUnaided.Wire.fits_bytes (by simp [hy, l64])⟩]
  exact ⟨_, rfl⟩

theorem starts : Starts := fun w => by
  refine ⟨⟨⟨Array.repeat 64#usize 0#u8, params.Form.SAMPLES, 2#usize, 4#usize⟩, ⟨_, 2, 4⟩, Streams.one, _, ⟨⟨rfl, rfl, rfl, by simp [Ask.Fits]⟩, rfl⟩,
    ⟨rfl, by simp [Member.Sized, Streams.one, Streams.four, Glaze.strs]⟩, rfl, rfl, by simp [Streams.one, Streams.four, Glaze.strs]⟩, ?_⟩
  intro q a m μ count fresh hq hm ⟨h1, h2, h3⟩ hc hf σ
  have hp : μ.party < a.N := h3 ▸ hm.2.2.2.2.2
  obtain ⟨L, e, -⟩ := spec_imp_exists (Shape.Own.layout_spec hq.1)
  obtain ⟨G, D, j, S⟩ := GlazeLasting.Setup.Engine.claim.1 a σ hq.1.2.2.2 rfl hp
  obtain ⟨B, ready, st⟩ := boxed (GlazeLasting.Setup.wide_of w) hq.1 e S
  generalize hE : MoulinUnaided.Engine.lattice calls j D Ask.opened a.held = En at B ready st
  obtain ⟨c₀, -, h₀⟩ := spec_imp_exists (MoulinUnaided.Engine.strings calls rfl).1
  have h₁ : MoulinUnaided.Engine.Expanded calls { c₀ with keys := .new _ } := (spec_ok _).1 ((MoulinUnaided.Engine.strings calls rfl).2 c₀ h₀).2.1
  obtain ⟨c, ec, ex, stock, -⟩ := spec_imp_exists (expands w q a L _ hq e h₁ (by simp))
  have few := hq.1.2.2.2.2.2.2
  have short : (encode (task a)).length ≤ 103 * (task a).length := task_short _ (by
    have k : a.key.length = 64 := by rw [← hq.2]; simp
    have : (a.indices.flatMap (le 2)).length = a.N * 2 := by rw [Session.flat_length (n := 2) fun _ _ => by simp]; simp [Ask.indices]
    simp only [task, List.forall_mem_cons, List.length_append, this, k]
    simp [MoulinUnaided.Wire.ascii, Glaze.digest, Mldsa.read]; omega)
  have := Session.big_size
  let y₀ : Slice U8 := .from (unbytes (encode (task a))) (by simp [task] at short ⊢; omega)
  have et : bytes y₀.val = encode (task a) := by simp [y₀]
  obtain ⟨y, ey, y0, y64⟩ : ∃ y, Run.start calls En (MoulinUnaided.Wire.Stocks c L σ.crs σ.signers) μ a (bytes y₀.val) count.val (bytes fresh.val) = .ok y ∧
      y.2.round = 0 ∧ y.1.length = 64 := by
    unfold Run.start
    rw [need_pos ⟨et, hc, h1⟩, need_pos ⟨h2, h3⟩, need_pos stock, need_pos hf]
    refine ⟨_, rfl, rfl, ?_⟩
    simp [Run.send, MoulinUnaided.Wire.Chan.message, Shape.fields, Ask.fields, MoulinUnaided.Wire.nonces, MoulinUnaided.Wire.plain, channel, Ask.channel, MoulinUnaided.Wire.Parties.places, Ask.indices, hp,
      MoulinUnaided.Wire.Stream.first]
  refine ⟨_, _, En, L, B, _, c, y₀, y, e, h₁, ec, ready c ex stock, et, ey, y0, first_taken En a hp y64, fun G X P => ?_⟩
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((P _ _ _ lattice En σ q a L B _ c hq e rfl rfl st).1 m μ y₀ count fresh hm rfl)
  rw [ey] at hr
  cases r with
  | Err _ => exact hr.elim
  | Ok x => obtain ⟨t, s, hs, h⟩ := hr; exact ⟨x, s, er, t, hs, h.1⟩

end Refine.GlazeSamples.Setup
