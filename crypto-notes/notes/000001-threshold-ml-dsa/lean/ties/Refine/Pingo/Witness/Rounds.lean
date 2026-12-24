import Refine.Pingo.Witness.Loaded
/-! # The translated rounds 4 and 5 give values -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn range replicate)
open Coin (Row)
namespace Witness
open Witness.Keys Rd

theorem vec_of (b : Bytes) (h : b.length < 2 ^ 31) : ∃ s : alloc.vec.Vec U8, bytes s.val = b :=
  ⟨.from (b.map fun x => ⟨BitVec.ofFin x⟩) (by have := usize_big; simp; omega), by
    rw [alloc.vec.Vec.from_val]; simp [bytes, List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)⟩
/-- Under the relation of the proof, the translated reply gives a message in round 4 and the three strings in round 5, on some values. -/
theorem reached (hw : Words64) : ∃ (_ : Keys) (C : Crypto), Obeys C ∧ ∃ (ρ : Row) (k3 k4 : keygen.KeyGen) (s3 s4 : Run ρ) (x3 x4 : Slice U8),
    Kg.Stands ρ k3 s3 ∧ s3.round = 3 ∧ (∃ k o, keygen.KeyGen.reply k3 x3 = ok (.Ok (.Send k o))) ∧
    Kg.Stands ρ k4 s4 ∧ s4.round = 4 ∧ ∃ a b c, keygen.KeyGen.reply k4 x4 = ok (.Ok (.Certify a b c)) := by
  let _ := calls
  obtain ⟨d, hd⟩ := slice_of desc (by rw [desc_length]; norm_num)
  have ends {α β} {R : α → β → Prop} {p : Result (core.result.Result α Abort)} {v} (h : Glaze.Runs p (some (.ok v)) (Res R)) :
      ∃ a, p = ok (.Ok a) ∧ R a v := by
    obtain ⟨_ | _, e, h⟩ := spec_imp_exists h
    exacts [⟨_, e, h⟩, h.elim]
  let z : Digest := .repeat _ 0#u8
  obtain ⟨⟨ρ, s, out⟩, hy⟩ := begins (bytes z.val) (bytes z.val)
  obtain ⟨served, hv⟩ := digest_of (didOf desc) (Rl.hashed_length ..)
  have b := Kg.start_runs obeys hw z served 0#usize d z
  have hy := hy []
  rw [List.append_nil] at hy
  rw [hd, hv, show (0#usize).val = 0 from rfl, hy] at b
  obtain ⟨⟨k, o⟩, -, h, -⟩ := ends b
  have h : Kg.Stands ρ k s := h
  have hN : ρ.N ≤ 25 := h.toFixed.n.2
  have ol : s.own.length = 64 := by rw [← h.own, bytes_length]; simp
  obtain ⟨v3, hv3⟩ := vec_of (replicate (64 * ρ.N) 0) (by rw [List.length_replicate]; omega)
  obtain ⟨p, hp⟩ := vec_of (replicate 7936 0) (by rw [List.length_replicate]; omega)
  generalize hP : replicate 7936 (0 : Fin 256) = pt at hp
  have pl : pt.length = 7936 := by rw [← hP, List.length_replicate]
  let s3 : Run ρ := { s with round := 3, listed := replicate (64 * ρ.N) 0, k := { s.k with sid := bytes k.sid.val, salt := bytes k.salt.val }, part := pt, sd := bytes k.sd.val.val, rho := bytes k.rho.val }
  let k3 : keygen.KeyGen := { k with round := 3#u8, listed := v3, part := ⟨p⟩ }
  have h3 : Kg.Stands ρ k3 s3 := ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨rfl, show 1 ≤ 3 by decide, show 3 ≤ 4 by decide⟩,
    fun _ => ⟨hv3, by rw [if_neg (show ¬ s3.round = 4 from (by decide : ¬ (3 : ℕ) = 4))]; exact List.length_replicate, rfl⟩, by rw [if_neg (show ¬ s3.round ≤ 2 from (by decide : ¬ (3 : ℕ) ≤ 2))]; exact ⟨⟨hp, rfl⟩, rfl, rfl⟩⟩
  have el (a : ℕ) (_ : a ∈ range ρ.N) : (s.own ++ pt).length = 8000 := by rw [List.length_append, ol, pl]
  have ll : ((range ρ.N).flatMap fun _ => s.own ++ pt).length = 8000 * ρ.N := by rw [Rl.flat_length _ 8000 _ el, List.length_range]
  obtain ⟨x3, hx3⟩ := slice_of ((range ρ.N).flatMap fun _ => s.own ++ pt) (by omega)
  have o3 := Rd.opened s3 _ ll (Rl.slice_flat (fun _ => s.own ++ pt) 8000 (range ρ.N) s.k.i (by simpa using s.k.i.2) el)
  have r3 := Kg.reply_runs obeys hw tabulates h3 x3
  rw [hx3, Run.reply, if_pos (show s3.round < 4 from (by decide : (3 : ℕ) < 4)), run_map, if_neg (show ¬ s3.round = 1 from (by decide : ¬ (3 : ℕ) = 1)), if_neg (show ¬ s3.round = 2 from (by decide : ¬ (3 : ℕ) = 2)), o3] at r3
  obtain ⟨n3, e3, q3⟩ := ends r3
  have z0 (n b : ℕ) (h : 0 < b) : (replicate n 0).length = n ∧ ∀ v ∈ replicate n 0, v < b :=
    ⟨List.length_replicate, fun v hv => List.eq_of_mem_replicate hv ▸ h⟩
  have fm : Form (replicate 2816 0) (replicate 1536 0) := ⟨z0 _ _ (by norm_num), z0 _ _ (by norm_num [Common.q])⟩
  generalize replicate 2816 0 = u at fm
  generalize replicate 1536 0 = w at fm
  have l4 : ((range ρ.N).flatMap fun j => entryOf (s3.sealing j (replicate 64 0)) u w).length = 8000 * ρ.N := by
    rw [Rl.flat_length _ 8000 _ fun _ _ => entry_length .., List.length_range]
  obtain ⟨v4, hv4⟩ := vec_of ((range ρ.N).flatMap fun j => entryOf (s3.sealing j (replicate 64 0)) u w) (by omega)
  let s4 : Run ρ := { s3 with round := 4, listed := (range ρ.N).flatMap fun j => entryOf (s3.sealing j (replicate 64 0)) u w }
  let k4 : keygen.KeyGen := { k3 with round := 4#u8, listed := v4 }
  have h4 : Kg.Stands ρ k4 s4 := ⟨⟨h.setup, h.i, h.lasting, h.held, h.seeds⟩, h.sent, h.own, ⟨rfl, show 1 ≤ 4 by decide, show 4 ≤ 4 by decide⟩,
    fun _ => ⟨hv4, by rw [if_pos (show s4.round = 4 from rfl)]; exact l4, rfl⟩, by rw [if_neg (show ¬ s4.round ≤ 2 from (by decide : ¬ (4 : ℕ) ≤ 2))]; exact ⟨⟨hp, rfl⟩, rfl, rfl⟩⟩
  obtain ⟨st, sg, o4⟩ := (Rd.opens crypto s4 (fun _ => replicate 64 0) (fun _ => u) (fun _ => w)
    (fun _ _ => List.length_replicate) (fun _ _ => fm) rfl).resolve_right fun h => h.2 rfl
  obtain ⟨x4, hx4⟩ := slice_of ((range ρ.N).flatMap fun _ => replicate 64 0) (by
    rw [Rl.flat_length _ 64 _ fun _ _ => List.length_replicate, List.length_range]; omega)
  have r4 := Kg.reply_runs obeys hw tabulates h4 x4
  rw [hx4, Run.reply, if_neg (show ¬ s4.round < 4 from (by decide : ¬ (4 : ℕ) < 4)), run_map, o4] at r4
  obtain ⟨n4, e4, q4⟩ := ends r4
  refine ⟨calls, crypto, obeys, ρ, k3, k4, s3, s4, x3, x4, h3, rfl, ?_, h4, rfl, ?_⟩
  · cases n3 with
    | Send a b => exact ⟨a, b, e3⟩
    | Certify => exact q3.elim
  · cases n4 with
    | Send => exact q4.elim
    | Certify a b c => exact ⟨a, b, c, e4⟩
end Witness

end Refine.Pingo
