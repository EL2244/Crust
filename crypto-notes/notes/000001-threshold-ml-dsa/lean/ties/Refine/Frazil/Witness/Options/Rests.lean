import Refine.Frazil.Witness.Options.Sealed
import Refine.Frazil.Witness.Coordinator
import Refine.Frazil.Witness.Step
/-! # A holder that gives a rest, and a coordinator that waits for rests -/
noncomputable section
namespace Refine.Frazil.Honest.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Holder Classical
open Refine.Frazil.Witness Refine.Frazil.Witness.Stepping Desk
open Common (Bytes)
set_option maxRecDepth 100000

/-- The pick on the challenge 0. -/
def nothing : Chosen := ⟨0, ⟨0, List.replicate 48 0, 0⟩, 0⟩
theorem square_zero : Common.Negacyclic.mul (0 : Fin 256 → ℤ) (Common.Negacyclic.conj 0) = 0 := by
  funext i; simp [Common.Negacyclic.mul]
theorem fit_zero : MoulinTables.Fit (0 : Fin 256 → ℤ) := by
  refine ⟨?_, by simp, by simp⟩
  unfold MoulinTables.Admitted
  rw [square_zero]
  simp [MoulinCores.sideSquares]

theorem rest_met (s : list.Signer) (e : s.share.group.profile = pulled) (me : s.share.me.val = 0) : ∃ (m : Memory) (b y : Bytes),
    FitMemory pulled s.share.me.val m ∧ (m.rest s b).1 = .ok y ∧ y.length = restBytes pulled := by
  have f0 := fitHeld bare listed
  have three : Three pulled := rfl
  let h : stock.Held := { heldZ bare listed with kits := filled 1 (some (kitZ bare listed, .Masked)) (by omega) }
  let z : Ident := (List.replicate 64 0, 0)
  let y : Bytes := List.replicate (restBytes pulled) 0
  let o : Opened := ⟨z, [(z, z)], 7, [], [], [], 2, [], List.replicate 11 0, List.replicate 64 0, [nothing.taken], [0], [List.replicate 64 0],
    false, 0, true, [y]⟩
  have held : Store.held [h] (List.replicate 64 0) = some h := by
    have : (List.replicate 64 0 : Bytes) <+: bytes h.digest.val := by rw [show h.digest = zb from rfl, zb_eq]
    simp only [Store.held, Store.batch, List.findIdx?_cons, this, decide_true, if_true, Option.bind_some, List.getElem?_cons_zero]
  have fh : FitHeld pulled h := by
    refine ⟨f0.turn, ⟨f0.attempts.1, fun a ha => ?_⟩, ⟨by simp [h, filled_val, three], fun k hk => ?_⟩, f0.coins, f0.steps, f0.signers⟩
    · have x := f0.attempts.2 a ha
      exact ⟨⟨x.data.1, x.data.2, x.data.3, x.data.4⟩, by simpa [three, show Three bare from rfl] using x.kit, x.w⟩
    · obtain rfl : k = (kitZ bare listed, .Masked) := by simpa [h, filled_val] using hk
      have x := f0.kits.2 (kitZ bare listed, .Listed) (by simp [heldZ, filled_val, show Three bare from rfl])
      exact ⟨x.1, x.2, x.3⟩
  refine ⟨⟨[h], [o]⟩, List.replicate 43 0, y, ⟨⟨by simp, by simpa using fh⟩, ⟨by simp, ?_⟩, ?_, ?_, fun _ => ?_⟩, ?_, List.length_replicate⟩
  · simp only [List.forall_mem_singleton]
    refine ⟨me ▸ (⟨by decide, by decide, by decide, nofun⟩ : Signs pulled 0 7), rfl, ⟨by simp [o], by simp [o], ?_⟩, ⟨rfl, by simp [o, m₀, three]⟩, by simp [o, three],
      by simp [o], fun _ => pulls 4 (by omega), rfl⟩
    simp only [o, List.forall_mem_singleton]
    exact ⟨nothing, rfl, fit_zero⟩
  · simp only [o, List.forall_mem_singleton, z, List.length_replicate, and_self]
  · refine ⟨by simp [o], ?_⟩
    simp only [o, List.forall_mem_singleton, Store.attemptMark, Store.attempt, z, held, Option.bind_some]
    simp [h, heldZ, filled_val, readyZ]
  · refine ⟨by simp [o], ?_⟩
    simp only [o, List.forall_mem_singleton, List.zipIdx_singleton, Store.kitMark, Store.kit, z, held, Option.bind_some]
    simp [h, filled_val]
  · have fd : Memory.find ⟨[h], [o]⟩ (shortName (List.replicate 43 0)) = some 0 := by
      rw [Memory.find, show shortName (List.replicate 43 0) = (List.replicate 8 0, 0) by decide, List.findIdx?_cons,
        if_pos (decide_eq_true ⟨by decide, rfl⟩)]
    simp only [Memory.rest, e, fd, Option.bind_some, List.getElem?_cons_zero, Option.map_some, show byteAt (List.replicate 43 0) 10 = 0 by decide]
    rw [if_neg (by decide), if_neg (by simp [keyBytes, three, o]), if_pos ⟨_, rfl, by decide⟩]
    rfl

theorem board_met [X : Ext] {aes} (hX : Real X aes) {g : key.Group} (hg : GroupOn Loose g) (e : g.profile = pulled) {t} (serves : Serves t pulled) :
    ∃ c b, At c b ∧ c.group.profile = pulled ∧ Books c.group b ∧ ∃ f ∈ b.run, f.due ≠ [] := by
  let s : coordinator.Schedule := ⟨1#usize, 1#usize, 1#usize, 1#usize⟩
  obtain ⟨r, -, hr⟩ := spec_imp_exists ((Desk.Proof.fields_holds aes hX).1 g t s hg)
  rcases r with c | _
  swap
  · exact absurd ⟨e ▸ serves, by simp [Suits, s], e ▸ rfl⟩ hr.2
  obtain ⟨h, rfl, -⟩ := hr
  have three : Three c.group.profile := e ▸ rfl
  let k : coordinator.Kept := ⟨filled 1280 0#u32 (by omega), filled 1536 0#u16 (by omega), zb, none⟩
  let y : Held := ⟨0, 0, bytes zb.val, none⟩
  have hk : IsHeld k y := ⟨Desk.Witness.zeros 1280 0#u32 rfl (by omega), Desk.Witness.zeros 1536 0#u16 rfl (by omega), rfl, rfl⟩
  let x : view.Picked := ⟨filled 1280 0#u32 (by omega), 0#usize, filled 1536 0#u8 (by omega), .repeat 48#usize 0#u8, .repeat 256#usize 0#i64,
    .repeat 256#usize 0#i64⟩
  have ints : IntsAre (Array.repeat 256#usize 0#i64).val (0 : Fin 256 → ℤ) := by
    rw [IntsAre, Array.repeat_val, ints, List.map_replicate]; exact (List.ofFn_const _ _).symm
  have hx : IsChosen x nothing := ⟨Desk.Witness.zeros 1280 0#u32 rfl (by omega), rfl, Desk.Witness.zeros 1536 0#u8 rfl (by omega), zero_bytes _, ints,
    by rw [show nothing.pick.c = 0 from rfl, square_zero]; exact ints⟩
  let r : coordinator.Run := ⟨nm, filled 1 (nm, nm) (by omega), zb, zb, filled 64 0#u8 (by omega), filled 3 zb (by omega), filled 1 x (by omega),
    1#usize, 0#usize, 1#usize, (false, false), true, 8#usize, filled 3 (filled 32 0#u8 (by omega)) (by omega)⟩
  let f : Live := ⟨ident nm, [(ident nm, ident nm)], bytes zb.val, bytes zb.val, List.replicate 64 0, List.replicate 3 (bytes zb.val), [nothing],
    1, 0, 1, true, List.replicate 3 (List.replicate 32 0)⟩
  let b : Board := { fresh s c.group.profile.n.val with batches := [⟨(ident nm).1, [some y], 3⟩], task := some (7, bytes zb.val), run := some f }
  refine ⟨{ c with batches := filled 1 ⟨zb, filled 1 (some k) (by omega), 3#usize⟩ (by omega), task := some (7#u32, zb), run := some r }, b, ?_, e,
    ⟨by simp [Board.unspent, b, f, fresh, three], by simp [Board.unspent, b, f, fresh, three], by simp [Board.unspent, b, f, fresh, three, Board.kept, ident, nm],
      by show if _ then 0 = 0 else 0 < _; rw [e]; split <;> decide⟩, f, rfl, by simp [f]⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := h.plain
  refine ⟨h.fixed, ⟨p1, p2, p3, p4, p5, p6, rfl⟩, ⟨h.form.1, ?_⟩, ?_, .some ⟨?_, ?_⟩,
    { h.fit with batches := ?_, task := ?_, run := ?_, index := ⟨nofun, fun _ _ _ => e ▸ pulls 4 (by omega)⟩ }⟩
  · rintro _ ⟨⟩
    exact ⟨by simp [r, e, Guarded, pulled, Batch.Witness.row], rfl⟩
  · rw [filled_val]
    exact .cons ⟨rfl, by rw [filled_val]; exact .cons (.some hk) .nil, rfl⟩ .nil
  · rw [filled_val]; exact .cons hx .nil
  · simp [f, r, filled_val, pairs, owned, bytes]; rfl
  · intro t ht
    obtain rfl := List.mem_singleton.1 ht
    refine ⟨by simp, fun z hz => ?_⟩
    obtain rfl := Option.some.inj (List.mem_singleton.1 hz)
    exact (if_pos three).mpr rfl
  · rintro _ ⟨⟩
    rw [e]; decide
  · rintro _ ⟨⟩
    refine ⟨rfl, (if_neg (by simp [f])).mpr ⟨by simp [f, three], rfl, e ▸ rfl, ⟨rfl, List.length_replicate⟩, e ▸ rfl, fun z hz => ?_⟩⟩
    rw [List.eq_of_mem_replicate hz, keyBytes, if_pos three, List.length_replicate]

end Refine.Frazil.Honest.Witness
