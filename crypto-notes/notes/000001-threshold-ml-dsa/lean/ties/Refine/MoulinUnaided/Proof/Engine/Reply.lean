import Refine.MoulinUnaided.Proof.Engine.Bridge
import Refine.MoulinUnaided.Proof.Landed
/-! # What the engine reads of a reply, and long vectors -/
noncomputable section
namespace Refine.MoulinUnaided.Engine
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Landed LandedIs Fits fieldOf formOf EngineStep Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
variable {G : Setup}
variable [X : Ext] {L : channel.Landed} {l : Landed} (h : LandedIs L l) {i : Usize} {f : Wire.Field}
include h
omit X in
theorem field_at (hf : l.fields[i.val]? = some f) : i.val < L.fields.val.length ∧ fieldOf L.fields.val[i.val]! = f ∧ f.Fine l.parties := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 hf
  have len : L.fields.val.length = l.fields.length := by rw [← h.fields.eq, List.length_map]
  refine ⟨len ▸ lt, ?_, h.fields.fine _ (e ▸ List.getElem_mem lt)⟩
  rw [← e, getElem!_pos L.fields.val _ (len ▸ lt), List.getElem_of_eq h.fields.eq.symm, List.getElem_map]
theorem senders_spec (hf : l.fields[i.val]? = some f) :
    channel.Landed.senders L i ⦃ n => n.val = (l.parties.places f.src).length ⦄ := by
  obtain ⟨lt, rfl, -⟩ := field_at h hf
  exact spec_bind (At.vec _ lt) fun _ e => e ▸ Wire.size_spec ⟨h.parties, h.fine⟩ _
theorem forms_spec (hf : l.fields[i.val]? = some f) :
    channel.Landed.forms L i ⦃ v => Wire.formsOf v.val = f.common l.parties ⦄ := by
  obtain ⟨lt, rfl, fine⟩ := field_at h hf
  exact spec_bind (At.vec _ lt) fun _ e => by rw [e]; exact Wire.common_in_spec ⟨h.parties, h.fine⟩ fine
omit h
/-- An entry of a listed field has the form of the entry. -/
theorem entry_fits {fs p} (hf : l.fields[i.val]? = some (field .listed fs))
    (fit : Fits ((field .listed fs).common l.parties) (l.common.getD i [])) (hp : p < l.parties.signers.length) :
    Fits fs (l.entry i p) := by
  have all (fs : List Wire.Form) : ∀ (n p : ℕ) (y : Bytes), Fits (List.replicate n fs).flatten y → p < n →
      Fits fs ((Wire.cut (List.replicate n (Wire.len fs)) y).getD p []) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro p y h hp
      rw [List.replicate_succ, List.flatten_cons, Wire.fits_append] at h
      cases p with
      | zero => exact h.1
      | succ p => exact ih p _ h.2 (by omega)
  have same (k) : (field .listed fs).entryOf l.parties k = fs := ite_self _
  have at' : (List.range l.parties.signers.length).idxOf p = p := by
    have := (List.nodup_range (n := l.parties.signers.length)).idxOf_getElem p (by simpa using hp)
    rwa [List.getElem_range] at this
  rw [Landed.entry, hf]
  simp only [Wire.Field.common, field, Wire.Parties.places] at fit ⊢
  rw [at']
  change Fits (List.flatMap ((field .listed fs).entryOf l.parties) _) _ at fit
  change Fits fs ((Wire.cut (List.map (fun k => Wire.len ((field .listed fs).entryOf l.parties k)) _) _).getD p [])
  simp only [funext same, List.flatMap_def, List.map_const', List.length_range] at fit ⊢
  exact all fs _ p _ fit hp
theorem write_long_spec (v : moulin_core.pack.Vector) {b n : ℕ} (hv : formOf v = ⟨n, b, 0⟩) (hb : 0 < b ∧ b ≤ 120 ∧ n ≤ 2 ^ 20)
    (out : alloc.vec.Vec U8) (ho : out.val = []) (x : Slice U128) {y : ℕ → ℤ} (hx : x.val.length = n)
    (hy : ∀ i < n, ((x.val[i]!).val : ℤ) = y i ∧ y i < 2 ^ b) : wire.write_long v out x ⦃ r => bytes r.val = packed b n y ⦄ := by
  have := usize_big
  obtain ⟨hn, hbits, hm⟩ : v.count.val = n ∧ v.bits.val = b ∧ v.modulus.val = 0 := by simpa [formOf] using hv
  have nb : n * b ≤ 2 ^ 20 * 120 := Nat.mul_le_mul hb.2.2 hb.2.1
  have fine : (formOf v).Fine := hv ▸ ⟨by dsimp only; omega, by dsimp only; omega, fun h => absurd rfl h⟩
  have room : out.val.length + (formOf v).len ≤ Usize.max := by rw [ho, hv, Wire.Form.len]; simp; omega
  have vals : nats x.val = List.ofFn fun i : Fin n => (y i).toNat := List.ext_getElem (by simp [nats, hx]) fun i h1 h2 => by
    have hi : i < n := by simpa using h2
    simp only [nats, List.getElem_map, List.getElem_ofFn, ← (hy i hi).1, getElem!_pos x.val i (hx ▸ hi), Int.toNat_natCast]
  have small : ∀ a ∈ nats x.val, a < 2 ^ v.bits.val := fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (vals ▸ ha)
    obtain ⟨e, lt⟩ := hy i i.isLt
    rw [← e, Int.toNat_natCast, hbits]; exact_mod_cast e ▸ lt
  unfold wire.write_long
  split
  · rename_i wide
    exact spec_mono (Wire.write_wide fine wide out (hx.trans hn.symm) small room) fun r hr => by rw [hr, ho, vals, hbits]; rfl
  rename_i narrow
  have narrow : v.bits.val ≤ 64 := not_lt.1 narrow
  unfold wire.write_long_loop
  refine spec_bind (index_loop _ (fun j (s : alloc.vec.Vec U64 × U128) => nats s.1.val = (nats x.val).take j ∧ s.2 = 0#u128)
    (fun s => nats s.1.val = nats x.val ∧ s.2 = 0#u128) _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
  · rintro j it it' ⟨w, _⟩ lt e ⟨hw, rfl⟩
    replace lt : j.val < x.val.length := by simpa using lt
    have len : w.val.length = j.val := by have := congrArg List.length hw; simp [nats] at this; omega
    have fits : x.val[j.val].val < 2 ^ 64 := (small _ (List.mem_map_of_mem (List.getElem_mem lt))).trans_le (Nat.pow_le_pow_right two_pos narrow)
    simp only [wire.write_long_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨w', hw'⟩
    step as ⟨a', ha'⟩
    step as ⟨s, hs, _⟩
    refine ⟨_, rfl, ?_, UScalar.eq_of_val_eq ?_⟩
    · rw [hw', nats, List.map_append, ← nats, hw, nats, List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem lt, ha]
      simpa [UScalar.cast_val_eq] using fits
    · rw [UScalar.val_or, hs, ha', Nat.shiftRight_eq_div_pow]; simp; omega
  · rintro it it' ⟨w, _⟩ e ⟨hw, rfl⟩
    simp only [wire.write_long_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hw, List.take_of_length_le (by simp [nats])], rfl⟩
  rintro ⟨w, _⟩ ⟨hw, rfl⟩
  dsimp only at hw
  show (massert (0#u128 = 0#u128) >>= fun _ => v.write_words out w.deref) ⦃ _ ⦄
  simp only [massert, if_true, bind_tc_ok]
  refine spec_mono (Wire.write_words fine narrow out (x := w.deref) ?_ (by simpa [hw] using small) room) fun r hr => ?_
  · have := congrArg List.length hw; simp [nats] at this; simp; omega
  · rw [hr, ho, show nats w.deref.val = nats x.val by simpa using hw, vals, hbits]; rfl
theorem read_long_spec (v : moulin_core.pack.Vector) {b n : ℕ} (hv : formOf v = ⟨n, b, 0⟩) (hb : 0 < b ∧ b ≤ 120 ∧ n ≤ 2 ^ 20)
    (y : Slice U8) (fit : Fits [⟨n, b, 0⟩] (bytes y.val)) :
    wire.read_long v y ⦃ r => nats r.val = Wire.unpack b n (bytes y.val) ⦄ := by
  have := usize_big
  obtain ⟨hn, hbits, hm⟩ : v.count.val = n ∧ v.bits.val = b ∧ v.modulus.val = 0 := by simpa [formOf] using hv
  have nb : n * b ≤ 2 ^ 20 * 120 := Nat.mul_le_mul hb.2.2 hb.2.1
  have fine : (formOf v).Fine := hv ▸ ⟨by dsimp only; omega, by dsimp only; omega, fun h => absurd rfl h⟩
  have len : y.val.length = (formOf v).len := by have := fit.1; rw [hv]; simpa [Wire.len] using this
  unfold wire.read_long
  split
  · rename_i wide
    exact spec_mono (Wire.read_wide fine wide len) fun r hr => by rw [hr, hv]; rfl
  rename_i narrow
  refine spec_bind (Wire.read_words fine (not_lt.1 narrow) len) fun w hw => ?_
  unfold wire.read_long_loop
  refine index_loop _ (fun j (s : alloc.vec.Vec U128) => nats s.val = (nats w.val).take j) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' s lt e hs
    replace lt : j.val < w.val.length := by simpa using lt
    have len : s.val.length = j.val := by have := congrArg List.length hs; simp [nats] at this; omega
    have := w.property
    simp only [wire.read_long_loop.body, e, bind_tc_ok, Std.lift]
    step as ⟨a, ha⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_⟩
    rw [hs', nats, List.map_append, ← nats, hs, nats, List.take_add_one, List.getElem?_map, List.getElem?_eq_getElem lt, ha]
    simp
  · rintro it it' s e hs
    simp only [wire.read_long_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, List.take_of_length_le (by simp [nats]), hw, hv]; rfl⟩
end Refine.MoulinUnaided.Engine
