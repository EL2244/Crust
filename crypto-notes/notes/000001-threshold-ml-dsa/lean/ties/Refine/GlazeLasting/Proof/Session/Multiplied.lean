import Refine.GlazeLasting.Proof.Session.Gate
import Refine.GlazeLasting.Proof.Session.Products
/-! # The reply to Multiply -/
noncomputable section
namespace Refine.GlazeLasting.Session
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open _root_.Moulin (P)
open Glaze (Runs Words64)
open MoulinUnaided.Wire (Holding Came Fits)

variable [glaze_lasting.Ext] (w : Words64) {s : session.Session} {σ : Sess}
include w
theorem multiplied_law [Streams.Laws] {Y y} (i : Usize) (h : SessionIs s σ) (hy : Came Y y σ.size i.val (σ.plan.fields σ.size .multiply))
    (own : Fits [.mod P (σ.plan.hidden σ.pairs.place σ.size).length] (y.own.getD i.val [])) :
    Runs (s.multiplied Y i) (multiplied σ y i.val).run fun r => Goes σ 8 (fun v x => Holding v.val x ∧ x.length = σ.plan.shown.length) r.1 r.2 := by
  have f := h.fine; have sz := f.size; have W := wide_of w; have n := f.plan.2.2.1
  obtain ⟨e, fit⟩ := hy.fits 0 _ rfl
  have lt : i.val < y.fields.length := (List.getElem?_eq_some_iff.1 e).1
  have fit : Fits [.mod P σ.plan.shown.length] (y.common.getD i.val []) := fit
  have few (q : ℕ → Bool) : ((List.range σ.plan.n).filter q).length ≤ 16384 := (List.length_filter_le ..).trans (by simpa using n)
  have len {k x} (hx : Fits [.mod P k] x) (hk : k ≤ 16384) : x.length < 2 ^ 20 := by
    have := hx.1; simp only [MoulinUnaided.Wire.len, List.map_singleton, List.sum_singleton, MoulinUnaided.Wire.Form.len, MoulinUnaided.Wire.Form.mod, MoulinUnaided.Wire.clog_p] at this; omega
  have count (k : ℕ) : 8 * ((k * MoulinUnaided.Wire.bitsOf P + 7) / 8) / MoulinUnaided.Wire.bitsOf P = k := by rw [MoulinUnaided.Wire.clog_p]; omega
  unfold session.Session.multiplied multiplied
  refine turn_gate h.numbers.2.1 7#u8 (fun e => by simp [residual_err, stopped h.plan, ended]) fun st => Runs.some ?_
  have st : σ.stage = 7 := st
  simp only [ended]
  refine spec_bind (Streams.Laws.len h.pairs) fun k hk => spec_bind (hidden_spec (h.plan ▸ f.plan) _ k (by unfold Sess.size at sz; omega)) fun hid hh => ?_
  rw [h.plan, (PairsIs.at h.pairs).2.1, hk] at hh
  refine spec_bind (MoulinUnaided.Wire.private_spec W hy.landed lt) fun x hx => ?_
  have lx : x.val.length < 2 ^ 20 := by rw [← bytes_length, hx]; exact len own (few _)
  refine spec_bind (MoulinUnaided.Wire.read_into_p x (v := []) rfl (by rw [W]; omega) (by rw [W]; simp; omega)) fun v hv => ?_
  rw [List.nil_append, hx] at hv
  have sq := f.squares (by omega)
  refine spec_bind (gains_loop _ _ _ _ h.slots.2 hv hh (List.nodup_range.filter _) (fun k hk => ?_) (by simpa using nats_length hh)
    (MoulinUnaided.Wire.pack_read count own).1.ge) fun u hu => ?_
  · rw [sq]; exact List.mem_range.1 (List.mem_of_mem_filter hk)
  refine spec_bind (MoulinUnaided.Wire.values_p W hy.landed lt ((len fit (few _)).trans (by norm_num))) fun o ho => (spec_ok _).2 ?_
  exact went ⟨ho, (MoulinUnaided.Wire.pack_read count fit).1⟩
    { h with numbers := ⟨h.numbers.1, by simp [session.READY], h.numbers.2.2⟩, slots := ⟨h.slots.1, hu⟩, fine :=
      { f with keys := by simpa [st, Sess.size] using f.keys, phase := nofun, z := by simpa [st] using f.z, verdict := nofun, squares := fun _ => by simpa using sq } }
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Refine.GlazeLasting.Session
