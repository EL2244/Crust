import Refine.ChainStreams.Main
/-! # Witnesses: the premises can be met, and a stream ends through losses -/
namespace Refine.ChainStreams.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP chain_prepared Refine.ChainStreams Spec
open Common (Bytes)

/-- Bytes as peers meet the premise on order and clone. -/
theorem lawful : Lawful core.clone.CloneU8 core.cmp.OrdU8 := by
  refine ⟨fun _ => rfl, fun a b => (reads_u8.cmp a b).trans (congrArg _ ?_)⟩
  rcases lt_trichotomy a.val b.val with h | h | h
  · rw [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 (show a < b from h)]
  · rw [UScalar.eq_of_val_eq h, compare_eq_iff_eq.2 rfl, compare_eq_iff_eq.2 rfl]
  · rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 (show b < a from h)]

/-- A reader wants a head of three chunks at most from peer 0. Chunks 0 and 2 are lost. Chunk 1 draws chunk 0 again, and
the end of this repeat draws chunk 2, which ends the stream. -/
def reader (d : Bytes) (a b c : Bytes) : List (Call U8) :=
  let total := 2 * chunk + c.length
  [.keep [(toLex (0#u8, toLex (0, d)), 0, 3 * chunk)], .take 0#u8 (toLex (0, d)) total chunk b,
    .take 0#u8 (toLex (128, d)) total 0 a, .take 0#u8 (toLex (128, d)) total (2 * chunk) c]

theorem reads (d a b c : Bytes) (ha : a.length = chunk) (hb : b.length = chunk) (hc : c.length = 5) :
    (run {} (reader d a b c)).2.map (·.2) =
      [([(0#u8, .want (toLex (0, d)) ⟨0, 3, 3⟩)], none), ([(0#u8, .want (toLex (0, d)) ⟨0, 3, 1⟩)], none),
        ([(0#u8, .want (toLex (0, d)) ⟨2 * chunk, 1, 1⟩)], none), ([], some (a ++ b ++ c))] := by
  simp only [chunk] at ha hb
  simp [reader, run, step, Streams.keep, Streams.each, Streams.want, Streams.take, Lane.want, Lane.fill, Lane.waiting,
    Lane.askAll, Lane.flying, Lane.take, Lane.note, Stream.ask, Stream.take, Stream.append, Stream.judge, Stream.Lost,
    Stream.flying, Stream.waiting, Stream.renew, Lane.renew, look, put, Name.lane, Name.piece, Name.kind, Name.as, chunk, chunks, ha, hb, hc, Option.filter]

/-- A holder serves two chunks, serves none again without leave, and one marked repeat with leave. -/
theorem serves (d x : Bytes) (hx : x.length = chunk + 5) :
    (run ({} : Streams U8) [.serve 0#u8 (toLex (0, d)) x ⟨0, 16, 0⟩, .serve 0#u8 (toLex (0, d)) x ⟨0, 16, 0⟩,
      .serve 0#u8 (toLex (0, d)) x ⟨chunk, 1, 1⟩]).2.map (·.2.1) =
      [[(0#u8, .chunk (toLex (0, d)) (chunk + 5) 0 (x.take chunk)), (0#u8, .chunk (toLex (0, d)) (chunk + 5) chunk (x.drop chunk))],
        [], [(0#u8, .chunk (toLex (128, d)) (chunk + 5) chunk (x.drop chunk))]] := by
  simp only [chunk] at hx
  have : (x.drop 65536).take 65536 = x.drop 65536 := List.take_of_length_le (by simp [hx])
  simp [run, step, Streams.serve, Streams.draw, Streams.mark, Streams.debt, Streams.earned, Streams.cost, look, put,
    Name.kind, Name.as, chunk, saved, refill, hx, this]

/-- Two requests are sent one tick apart and get no answer. The first is repeated at tick 4. The wait of the second ends
at tick 9, and it is held back until both are repeated at tick 12. -/
theorem together :
    let a : Name := toLex (0, [1])
    let b : Name := toLex (0, [2])
    let one : Wanted U8 := [(toLex (0#u8, a), 0, 9)]
    let both : Wanted U8 := [(toLex (0#u8, a), 0, 9), (toLex (0#u8, b), 0, 9)]
    (run ({} : Streams U8) ([.keep one, .tick, .keep both] ++ List.replicate 11 .tick)).2.map (·.2.1.map (·.2)) =
      [[.want a ⟨0, 1, 1⟩], [], [.want b ⟨0, 1, 1⟩], [], [], [.want a ⟨0, 1, 1⟩], [], [], [], [], [], [], [],
        [.want b ⟨0, 1, 1⟩, .want a ⟨0, 1, 1⟩]] := by
  decide +kernel

/-- Two requests for a full chunk get no answer, and the first is of a lower order. At three ends of the wait in a
row, the leave to send a chunk again goes to the first, the second and the first. -/
theorem turns :
    let a : Name := toLex (0, [1])
    let b : Name := toLex (0, [2])
    let one : Wanted U8 := [(toLex (0#u8, a), 0, chunk)]
    let both : Wanted U8 := [(toLex (0#u8, a), 0, chunk), (toLex (0#u8, b), 1, chunk)]
    ((run ({} : Streams U8) ([.keep one, .tick, .keep both] ++ List.replicate 27 .tick)).2.map (·.2.1.map (·.2))).filter (· ≠ []) =
      [[.want a ⟨0, 1, 1⟩], [.want b ⟨0, 1, 1⟩], [.want a ⟨0, 1, 1⟩], [.want a ⟨0, 1, 0⟩, .want b ⟨0, 1, 1⟩],
        [.want a ⟨0, 1, 1⟩, .want b ⟨0, 1, 0⟩]] := by
  decide +kernel

/-- The translated calls run the reader's sequence on any such bytes, send its three requests and give the whole head. -/
theorem reaches (w : Words64) (n : Array U8 48#usize) (a b c : Slice U8) (ha : a.val.length = chunk) (hb : b.val.length = chunk)
    (hc : c.val.length = 5) :
    (do let s ← streams.Streams.new core.clone.CloneU8 core.cmp.OrdU8
        calls core.clone.CloneU8 core.cmp.OrdU8 s
          [.keep ⟨[((0#u8, 0#u8, n), 0#u64, 196608#usize)]⟩, .take 0#u8 (0#u8, n) 131077#usize 65536#usize b,
            .take 0#u8 (128#u8, n) 131077#usize 0#usize a, .take 0#u8 (128#u8, n) 131077#usize 131072#usize c]) ⦃ r =>
      let ask (place count again : ℕ) := [(0#u8, some (Message.want (toName (0#u8, n)) ⟨place, count, again⟩))]
      r.1 = [(ask 0 3 3, none), (ask 0 3 1, none), (ask (2 * chunk) 1 1, none), ([], some (Rust.bytes (a.val ++ b.val ++ c.val)))] ⦄ := by
  refine spec_bind new_spec fun s hs => ?_
  have e : [Code.keep ⟨[((0#u8, 0#u8, n), 0#u64, 196608#usize)]⟩, .take 0#u8 (0#u8, n) 131077#usize 65536#usize b,
      .take 0#u8 (128#u8, n) 131077#usize 0#usize a, .take 0#u8 (128#u8, n) 131077#usize 131072#usize c].map toCall =
      reader (Rust.bytes n.val) (Rust.bytes a.val) (Rust.bytes b.val) (Rust.bytes c.val) := by
    simp [toCall, reader, toWanted, read, byName, toName, chunk, hc]
  refine spec_mono (calls_spec (B := 3 * chunk) lawful w (by decide) _ s (hs ▸ Streams.fresh_good) ?_ ?_ ?_ (by rw [hs]; simp)) ?_
  · rw [e]; simp +contextual [reader, Call.Fits, Rises, ha, hb, hc, chunk]
  · rw [e, hs]; simp [reader, Call.isTick]
  · rw [e, hs]; simp [reader, Call.adds, Streams.entries]
  · rintro r ⟨-, h, -⟩
    have := congrArg (List.map (·.gives)) (reads (Rust.bytes n.val) (Rust.bytes a.val) (Rust.bytes b.val) (Rust.bytes c.val)
      (by simpa using ha) (by simpa using hb) (by simpa using hc))
    rw [h, e, hs]
    simpa [Out.gives, Function.comp_def, toName] using this

end Refine.ChainStreams.Witness
