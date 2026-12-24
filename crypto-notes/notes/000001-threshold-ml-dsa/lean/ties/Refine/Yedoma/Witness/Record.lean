import Refine.Yedoma.Witness.Holder
/-! # Keys meet a record -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Result Rust yedoma
open Refine.SeedEngine (Either digest dealtName)

/-- **For each dealer's key, and for a run, some keys of each kind fit a valid profile and meet a record** with different strings inside the caps. -/
theorem record_met (sealed : Bool) (dealer : Option (Slice U8)) : ∃ k kems, Either k ∧ (three sealed).Valid ∧ (three sealed).Fits k.terms ∧
    (three sealed).Kind k ∧ k.tag.digest.val = [] ∧ FewKeys kems ∧ (owned kems.val).Nodup ∧ Recorded k (keyBytes dealer) (owned kems.val) := by
  have := @usize_big
  obtain ⟨x, ex, one⟩ : ∃ x : U8 → alloc.vec.Vec U8, (∀ i, (x i).val.length = 1568) ∧ ∀ i, (bytes (x i).val).head? = some (byte i) :=
    ⟨fun i => vec (i :: .replicate 1567 0#u8), fun i => by rw [vec_val (by rw [List.length_cons, List.length_replicate]; omega), List.length_cons, List.length_replicate],
      fun i => by rw [vec_val (by rw [List.length_cons, List.length_replicate]; omega)]; rfl⟩
  let l := [x 0#u8, x 1#u8, x 2#u8, x 3#u8]
  have ev : (slice l).val = l := slice_val (by simp [l]; omega)
  let t : seed_engine.keys.Terms := ⟨4#usize, 1#usize, tagOf (digest "seed-engine/holders" (owned l).flatten), .Aes, 1#usize⟩
  have vt : SeedEngine.Valid t := by constructor <;> simp [t]
  have whole (s b) : bytes (tagOf (digest s b)).val = digest s b := by
    have : (digest s b).length = 64 := by simp [digest, Mldsa.read]
    rw [bytes_tagOf this.ge, List.take_of_length_le this.le]
  have serve : Serve t (owned (slice l).val) := by
    rw [ev]; exact ⟨rfl, by simp [owned, l, ex], whole _ _⟩
  have few : FewKeys (slice l) := by rw [FewKeys, ev]; simp [l, ex]
  have apart : (owned (slice l).val).Nodup := by
    refine List.Nodup.of_map (·.head?) ?_
    rw [ev]; simp only [owned, l, List.map_cons, List.map_nil, one]; decide
  obtain ⟨k, hk, et, -, kind, -⟩ := keys_met sealed t vt
  obtain ⟨o, eo⟩ : ∃ o : seed_engine.keys.Origin, o = (keyBytes dealer).elim .Run fun key => .Dealt (keyName key) := ⟨_, rfl⟩
  let k' : seed_engine.keys.Keys := match o with
    | .Run => { k with origin := .Run, salt := Array.repeat 64#usize 0#u8 }
    | .Dealt d => { k with origin := .Dealt d, «name» := tagOf (dealtName (bytes d.val) k.terms (bytes k.salt.val) (bytes k.tag.digest.val)) }
  have f := hk.fit
  have fit : Either k' ∧ k'.origin = o ∧ k'.terms = t ∧ k'.«seal» = k.«seal» := by
    cases o
    · exact ⟨⟨⟨f.valid, f.me, f.pairs, f.own, f.sets, f.seeds, f.crews, f.covers, f.tag, by simp [k', SeedEngine.NameFits, bytes]; rfl, rfl⟩, hk.marks⟩, rfl, et, rfl⟩
    · exact ⟨⟨⟨f.valid, f.me, f.pairs, f.own, f.sets, f.seeds, f.crews, f.covers, f.tag, whole _ _, rfl⟩, hk.marks⟩, rfl, et, rfl⟩
  exact ⟨k', _, fit.1, three_valid sealed, fit.2.2.1 ▸ ⟨vt, rfl, rfl, rfl⟩, by unfold Profile.Kind; rw [fit.2.2.2, kind]; cases sealed <;> simp [three],
    fit.1.fit.tag.1, few, apart, fit.2.1.trans eo, fit.2.2.1 ▸ serve⟩

end Refine.Yedoma.Witness
