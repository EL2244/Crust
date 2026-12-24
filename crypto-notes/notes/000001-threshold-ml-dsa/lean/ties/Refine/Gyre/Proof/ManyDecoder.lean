import Refine.Gyre.Proof.Code
import Refine.Gyre.Proof.ShadowDecode
import Refine.Gyre.Statement.Many
/-! # The decoder of the code, and a newcomer with it -/
noncomputable section
namespace Refine.Gyre.Many
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical Common gyre Rust
open _root_.Gyre

theorem got_ok {α : Type} (x : α) : got (ok x) = some x := by
  obtain ⟨y, e, rfl⟩ := got_spec (r := ok x) (P := (x = ·)) ((spec_ok _).2 rfl)
  exact e
theorem read_back {v : List field.Shares} {g : List (ℕ × List Fq)} (h : List.Forall₂ (fun (s : field.Shares) a => Holds s.val a.2) v g) :
    v.map (·.val.map fun x => (x.val : Fq)) = g.map (·.2) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih, (holds_of_bound fun _ => h.bound).unique h]
theorem vectors_of {n : ℕ} {p : alloc.vec.Vec U32} {v : alloc.vec.Vec field.Shares} {l : List (ℕ × List Fq)} (h1 : nats p.val = l.map (·.1))
    (h2 : List.Forall₂ (fun (s : field.Shares) c => Holds s.val c.2) v.val l) (h3 : ∀ a ∈ l, a.2.length = n) : Vectors n p v l :=
  ⟨h1.symm, List.forall₂_iff_zip.2 ⟨h2.length_eq, fun h => ⟨(List.forall₂_iff_zip.1 h2).2 h, h3 _ (List.of_mem_zip h).2⟩⟩⟩
theorem decoder_spec {points : alloc.vec.Vec U32} {vectors : alloc.vec.Vec field.Shares} {f n : Usize} {l} (h : Vectors n.val points vectors l)
    (hd : (nats points.val).Nodup) (hq : ∀ p ∈ nats points.val, p < q) (hf : f.val ≤ 64) (hm : points.val.length ≤ 256) (hn : n.val < 2 ^ 31) :
    poly.decode points vectors f n ⦃ r => Party.Decodes f.val n.val l (decoder f.val n.val l) ∧ Decoded r (decoder f.val n.val l) ⦄ := by
  obtain ⟨r, e, d, h1, h2⟩ := spec_imp_exists (decode_spec points vectors f n l h.1 h.2 hd hq hf hm hn)
  suffices decoder f.val n.val l = d by rw [e, spec_ok, this]; exact ⟨h1, h2⟩
  obtain ⟨⟨p, v, f', n'⟩, ea, a1, a2, a3, a4⟩ := pick_some (P := fun a : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares × Usize × Usize =>
    nats a.1.val = l.map (·.1) ∧ List.Forall₂ (fun s c => Holds s.val c.2) a.2.1.val l ∧ a.2.2.1.val = f.val ∧ a.2.2.2.val = n.val)
    ⟨(points, vectors, f, n), h.1.symm, h.2.imp fun _ _ c => c.1, rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := h.unique (vectors_of a1 a2 fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    exact (List.Forall₂.get h.2 (h.2.length_eq ▸ hi) hi).2)
  obtain rfl := UScalar.eq_of_val_eq a3
  obtain rfl := UScalar.eq_of_val_eq a4
  simp only [decoder, ea, Option.bind_eq_bind, Option.bind_some, e, got_ok, Option.join_some]
  cases h2 with
  | none => rfl
  | some c => simp only [Option.bind_some, c.1, read_back c.2, List.zip_map', Option.pure_def, List.map_id']
theorem decodes : Decodes := by
  intro f l hd ha hf
  by_cases hp : ∃ a : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares × Usize × Usize,
      nats a.1.val = l.map (·.1) ∧ List.Forall₂ (fun s c => Holds s.val c.2) a.2.1.val l ∧ a.2.2.1.val = f ∧ a.2.2.2.val = 1280
  · obtain ⟨⟨p, v, f', n'⟩, a1, a2, rfl, a4⟩ := hp
    dsimp only at a1 a2 a4 hf ⊢
    have hl : l.length ≤ 256 := by
      simpa using (List.Nodup.subperm hd (l₂ := List.range 256) fun i hi => by
        obtain ⟨a, h, rfl⟩ := List.mem_map.1 hi; exact List.mem_range.2 (ha a h).1).length_le
    obtain ⟨r, -, h, -⟩ := spec_imp_exists (decoder_spec (f := f') (vectors_of a1 a2 fun a h => (ha a h).2.trans a4.symm) (a1 ▸ hd)
      (fun x h => by rw [a1] at h; obtain ⟨a, h', rfl⟩ := List.mem_map.1 h; exact (ha a h').1.trans (by decide)) hf
      (by rwa [← nats_length, a1, List.length_map]) (by omega))
    rwa [a4] at h
  · have h := decoder_decodes f 1280 l hd ha hf (by decide)
    rw [Refine.Gyre.decoder, dif_neg fun ⟨_, _, p, v, f', n', _, c, e1, e2, _⟩ => hp ⟨(p, v, f', n'), c.1.symm, c.2.imp fun _ _ c => c.1, e1, e2⟩] at h
    rwa [decoder, pick, dif_neg hp]
theorem receives [Ext] {O : Party.Oracles} (hW : Words64) (hA : Answers O) : Receives O := fun me task m i link held h b fresh hx hh => by
  rw [receive_heldAs]
  refine spec_mono (newcomer_receive_by (D := fun f l d => d = decoder f 1280 l) (fun ps vs f len l h1 h2 h3 h4 h5 h6 e =>
    spec_mono (decoder_spec ⟨h1, h2⟩ h3 h4 h5 h6 (by omega)) fun _ c => ⟨_, ⟨e ▸ c.1, by rw [e]⟩, c.2⟩)
    hW hA me task m hx i link held h hh b fresh) fun r ⟨s, h1, h2⟩ => ?_
  suffices Party.Many.receive O decoder (identity me (bytes fresh.val)) m i.val (bytes link.val) h (bytes b.val) = s by
    rw [this]; cases r <;> cases s <;> exact h2
  unfold ReceivesBy at h1
  unfold Party.Many.receive
  split at h1
  · rename_i e; rw [e, h1]; rfl
  · rename_i e1 e2 e3
    obtain ⟨_, rfl, rfl⟩ := h1
    rw [e1, e2, e3]
    simp only [Bind.bind, Except.bind]
    cases decoder m.who.f 1280 _ <;> rfl
  · exact h1.elim
end Refine.Gyre.Many
