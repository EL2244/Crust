import Refine.Frazil.Proof.Options
import Refine.Frazil.Witness.Options.Adders
import Refine.Frazil.Witness.Options.Rests
import Refine.SeedEngine.Proof.Rings.Lanes
/-! # The premises of the single steps under the options -/
noncomputable section
namespace Refine.Frazil.Honest.Witness
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Holder Classical Desk Batch
open Refine.Frazil.Witness Refine.Frazil.Witness.Stepping
open Common (Bytes)
open Script (word)
set_option maxRecDepth 100000

/-- The item 0 of the batch of zeros, and a list on it before its first step. -/
def item : Ident := (List.replicate 64 0, 0)
def begun (waits index : Bool) : Opened := ⟨item, [(item, item)], 7, [], [], [], 0, [], List.replicate 11 1, [], [], [], [], waits, 0, index, []⟩
def live : Live := ⟨item, [(item, item)], [], [], [], [], [], 1, 0, 0, false, []⟩
theorem begun_fits {p : profile.Profile} (three : Three p) (t : p.t.val = 3) (s : Signs p 0 7) {waits index} (h : index = true → Pulls p 4) :
    FitList p 0 (begun waits index) :=
  ⟨s, by rw [t]; rfl, by simp [begun], by simp [begun], by simp [begun, three], by simp [begun], h, (ite_self 0).symm⟩
theorem unpack_zeros (w n : ℕ) : unpack w n (List.replicate ((n * w + 7) / 8) 0) = some (List.replicate n 0) := by
  have : number (List.replicate ((n * w + 7) / 8) (0 : Fin 256)) = 0 := by simp [number, Nat.ofDigits_replicate_zero]
  simp [unpack, this, split]
theorem waits_met : ∃ m, FitMemory named 0 m ∧ ∃ o ∈ m.lists, o.waits ∧ o.positions ≠ [] := by
  have f0 := fitHeld bare listed
  have three : Three named := rfl
  have three' : Three bare := rfl
  let h : stock.Held := { heldZ bare listed with signers := 7#u32 }
  have held : Store.held [h] (List.replicate 64 0) = some h := by
    have : (List.replicate 64 0 : Bytes) <+: bytes h.digest.val := by rw [show h.digest = zb from rfl, zb_eq]
    simp only [Store.held, Store.batch, List.findIdx?_cons, this, decide_true, if_true, Option.bind_some, List.getElem?_cons_zero]
  refine ⟨⟨[h], [begun true false]⟩, ⟨⟨by simp, List.forall_mem_singleton.2 ⟨f0.turn, ⟨f0.attempts.1, fun a ha => ?_⟩, ⟨by simpa [three, three'] using f0.kits.1,
    fun k hk => let x := f0.kits.2 k hk; ⟨x.1, x.2, x.3⟩⟩, f0.coins, f0.steps, (if_pos ⟨_, rfl⟩).mpr (by unfold Quorum; decide)⟩⟩,
    ⟨by simp, List.forall_mem_singleton.2 (begun_fits three rfl ⟨by decide, by decide, by decide, nofun⟩ nofun)⟩,
    by simp only [begun, item, List.forall_mem_singleton, List.length_replicate, and_self],
    ⟨by simp [begun], ?_⟩, fun _ => ⟨by simp [begun], ?_⟩⟩, _, List.mem_singleton_self _, rfl, nofun⟩
  · have x := f0.attempts.2 a ha
    exact ⟨⟨x.data.1, x.data.2, x.data.3, by
      have := x.data.4
      rw [ifTwo, if_pos three'] at this
      rwa [ifTwo, if_pos three]⟩, by simpa [three, three'] using x.kit, x.w⟩
  · simp only [begun, List.forall_mem_singleton, Store.attemptMark, Store.attempt, item, held, Option.bind_some]
    simp [h, heldZ, filled_val, readyZ]
  · simp only [begun, List.forall_mem_singleton, List.zipIdx_singleton, Store.kitMark, Store.kit, item, held, Option.bind_some]
    simp [h, heldZ, filled_val, three']

theorem stepsMet_holds : StepsMet := fun W aes => by
  obtain ⟨X, hX⟩ := real_met W aes
  have valid : Valid ⟨4#usize, 1#usize, .repeat 64#usize 0#u8, .Aes, 2#usize⟩ := by unfold Valid; decide
  obtain ⟨_, _, P, e, -, -, -, -, fit, rfl, -, -, me, -⟩ := party_met hX pulled_loose ⟨rfl, rfl, valid⟩
  obtain ⟨_, _, Q, e', -, -, -, -, fit', rfl, -, -, me', -⟩ := party_met hX named_loose ⟨rfl, rfl, valid⟩
  have w (j : ℕ) (h : j < 4) : (word j).val = j := word_val (by omega)
  refine ⟨X, hX, ?_, ⟨P.signer, begun false true, live, List.replicate _ 0, fit.signer, ?_, rfl, List.length_replicate, rfl, rfl, by decide⟩, ?_, ?_,
    Q.signer, ?_⟩
  · choose k hk using fun j : ℕ => keys_at True valid (word (j % 4)) (by rw [w _ (by omega)]; show _ < 4; omega)
    let s (j : ℕ) : list.Signer := { Q.signer with share.me := word j, keys := k j }
    have low {j} (h : j ∈ members 7) : j < 3 := by revert j; decide
    have at' {j} (h : j ∈ members 7) : (k j).me.val = j := by have := low h; rw [(hk j).1.2.2.1, w _ (by omega)]; omega
    refine ⟨Q.signer.share.group, 7, s, fun l => { begun false false with own := ∑ j ∈ members 7, plainTerm (s j) (begun false false) l }, live,
      e' ▸ named_loose, by rw [e']; decide, e' ▸ nofun, by rw [e']; decide, rfl, by rw [e']; exact if_pos ⟨rfl, by simp [Live.bodies, live, show Three named from rfl]⟩,
      fun j hj => ⟨⟨(hk j).1.1, (hk j).1.2.2.2.2.1.1 trivial⟩, at' hj, rfl, w j (by have := low hj; omega), rfl, rfl,
        by have := low hj; show j < (k j).terms.n.val; rw [(hk j).1.2.1]; show j < 4; omega, fun l hl => ?_⟩, fun i l hl => ?_⟩
    · have := low hj; have := low hl
      have n := (hk j).2.1.trans (hk l).2.1.symm
      have t := (hk j).1.2.1.trans (hk l).1.2.1.symm
      have a := tags_holds.1 (k j) (k l) (bytes Q.signer.share.group.kid.val) n t
      rw [at' hj, at' hl, (hk j).1.2.1] at a
      have b (x y : ℕ) (h : y < 3) := (hk x).2.2 y (by show y < 4; omega)
      have pair := (b j l ‹_›).1.trans (b l j ‹_›).1.symm
      have mark := ((b j l ‹_›).2 trivial).trans ((b l j ‹_›).2 trivial).symm
      exact ⟨n, t, pair, mark, a (by show j < 4; omega) (by show l < 4; omega) pair mark⟩
    · rw [show rising 7 = List.range 3 by decide] at hl
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hl
      rw [List.getElem_range]; rfl
  · rw [e, me]; exact begun_fits (p := pulled) rfl rfl ⟨by decide, by decide, by decide, nofun⟩ fun _ => pulls 4 (by omega)
  · let z (a j : ℕ) := List.replicate (sentPlaces pulled a 0 j).length 0
    have cut := pulls 3 (by omega)
    have reads (j) (hj : j < 4) : readParts pulled 0 j ((List.range 4).map fun j => List.replicate (commitBytes pulled 0 j) 0)[j]! = some (z 0 j, z 1 j) := by
      have wide : wideBytes pulled 0 j = ((sentPlaces pulled 0 0 j).length * 8 + 7) / 8 := by rw [wideBytes, if_pos cut]; omega
      rw [getElem!_pos _ j (by simpa), List.getElem_map, List.getElem_range, readParts, if_pos List.length_replicate, if_pos cut, List.take_replicate,
        List.drop_replicate, commitBytes, Nat.add_sub_cancel_left, min_eq_left (Nat.le_add_right ..), wide, unpack_zeros, unpack_zeros]; rfl
    obtain ⟨y, add⟩ : ∃ y, addParts P.signer.share.group 0 ((List.range 4).map fun j => List.replicate (commitBytes pulled 0 j) 0) = .ok y := by
      unfold addParts
      simp only []
      rw [Commit.mapM_range (fun j => readParts _ 0 j _) (fun j => (z 0 j, z 1 j)) fun j hj => e ▸ reads j (by rw [e] at hj; exact List.mem_range.1 hj)]
      exact ⟨_, rfl⟩
    exact ⟨_, 0, z 0, z 1, _, y.1, y.2, e ▸ pulled_loose, e ▸ cut, fun j hj => ⟨fun x hx => List.eq_of_mem_replicate hx ▸ by decide, by
      rw [List.map_replicate, e]; exact reads j (by rwa [e] at hj)⟩, add⟩
  · let l : batch.Lift := ⟨0#usize, none, none⟩
    let r (j : ℕ) : seed_engine.run.Run := { Adders.run with me := word j }
    have lift (j m n c) : lifted (r j) m n c l 0 = 0 := SeedEngine.Batch.Words.Rings.laneG_zero fun x hx => by
      have : (r j).store.points.val = _ := toVec_val (by simp)
      rw [show numbers (r j).store.points l.drawn = (Batch.Witness.zeros 5120).val by simp [numbers, this, l], Batch.Witness.zeros,
        Batch.Witness.short 5120] at hx
      exact List.eq_of_mem_replicate hx
    have bits (v : alloc.vec.Vec seed_engine.store.Data) (u : Usize) (h : packedBits v u = (Batch.Witness.zeros 24).val) (m n) : bitIn m n v u 0 = 0 := by
      rw [bitIn, h, Batch.Witness.zeros, Batch.Witness.short 24, show SeedEngine.bit (List.replicate 24 0#u64) 0 = false by decide]; exact Nat.cast_zero
    have shown : Adders.run.store.publics.val = _ := toVec_val (by simp)
    have vals : Adders.run.store.values.val = _ := toVec_val (by simp)
    refine ⟨pulled, Adders.order, 0, 0, r, pulled_loose, pulls, by decide, by decide,
      ⟨{ Adders.nonces with lifts := .repeat _ (Adders.vec (List.replicate 5 l)), added := .repeat _ (Adders.added 0) }, List.replicate 4 l, l, 0, 0,
        Batch.Witness.short 0 _, Batch.Witness.short 5 _, rfl, by decide, fun c x hx => ?_, ?_⟩,
      { Adders.nonces with lifts := .repeat _ (Adders.vec (List.replicate 3 l)) }, List.replicate 5 0, List.replicate 20 0, List.replicate 3 0, ?_⟩
    · obtain rfl := List.eq_of_mem_replicate (List.mem_of_getElem? hx)
      simpa [lift, MoulinCores.Circuits.bitAt] using Shares.const _ _ _ _ 0
    · simpa [lift] using Shares.const _ _ _ _ 0
    have e1 : shownOf { Adders.nonces with lifts := .repeat _ (Adders.vec (List.replicate 3 l)) } 0 = List.replicate 5 2#usize := Batch.Witness.short 5 _
    have e2 : piecesOf { Adders.nonces with lifts := .repeat _ (Adders.vec (List.replicate 3 l)) } 0 = List.replicate 20 5#usize := Batch.Witness.short 20 _
    have e3 : ofNonces { Adders.nonces with lifts := .repeat _ (Adders.vec (List.replicate 3 l)) } 0 = List.replicate 3 l := Batch.Witness.short 3 _
    rw [e1, e2, e3]
    refine ⟨nofun, rfl, nofun, nofun, fun j hj => ⟨w j hj, ?_, fun c u hu _ => ?_⟩, ?_⟩
    · simp [List.replicate, bits (r j).store.publics 2#usize (by simp [r, packedBits, shown])]
    · obtain ⟨hc, rfl⟩ := List.getElem?_eq_some_iff.1 hu
      rw [List.getElem_replicate, getElem!_pos _ c (by simpa using hc), List.getElem_replicate,
        bits (r j).store.values 5#usize (by simp [r, packedBits, vals])]; simp
    · simpa [List.replicate, lift] using Shares.const _ _ _ _ 0
  · obtain ⟨m, hm⟩ := waits_met
    exact ⟨m, fit'.signer, e' ▸ nofun, e' ▸ rfl, e' ▸ me' ▸ hm⟩

end Refine.Frazil.Honest.Witness
