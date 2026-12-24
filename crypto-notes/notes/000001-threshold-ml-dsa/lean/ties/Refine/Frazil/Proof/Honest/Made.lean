import Refine.Frazil.Proof.Honest.Lifts
/-! # What a batch has made is shared -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Refine.Frazil.Proof Classical Batch
open frazil.profile (Profile)
open seed_engine.keys (Keys)
open Common (Bytes Vec)
open Refine.Mldsa (read)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (scaled near)

theorem residues_get {m n i : ℕ} [NeZero m] (x : ℕ → ZMod m) (hi : i < n) : (((residues n x)[i]! : ℕ) : ZMod m) = x i := by
  rw [residues, getElem!_pos _ i (by simpa using hi), List.getElem_map, List.getElem_range, ZMod.natCast_zmod_val]
theorem drop_get (l : List U64) (a i : ℕ) : (nats (l.drop a))[i]! = (nats l)[a + i]! := by
  simp only [nats, List.map_drop, getElem!_def, List.getElem?_drop]
/-- A piece that reads the stream and the key of its set alone. -/
def Keyed (aes : Cipher) (form : seed_engine.keys.Long) (rid : Bytes) (x : Source → ℕ → ℕ) : Prop :=
  ∃ φ : Bytes → ℕ, ∀ k : Keys, k.terms.long = form → ∀ a, x (ofBatch aes k rid) a = φ (pieceKey k (digest "frazil/pieces" rid) a)
section
variable {aes : Cipher} {form : seed_engine.keys.Long} {rid : Bytes}
theorem keyed_residue (s : ℕ) : Keyed aes form rid (·.residue · s) := ⟨(residueAt aes form · s), fun _ e _ => e ▸ rfl⟩
theorem keyed_four (s : ℕ) : Keyed aes form rid (·.four · s) := ⟨fun κ => number (read (longTape aes form κ) (4 * s) 4), fun _ e _ => e ▸ rfl⟩
theorem keyed_value (m s : ℕ) : Keyed aes form rid (·.value m · s) :=
  ⟨fun κ => eightAt aes form κ m s % m, fun k e a => by simp only [← e, Source.value, eight_eq]; rfl⟩
theorem Keyed.two {x y : Source → ℕ → ℕ} (hx : Keyed aes form rid x) (hy : Keyed aes form rid y) (f : ℕ → ℕ → ℕ) :
    Keyed aes form rid fun σ a => f (x σ a) (y σ a) := by
  obtain ⟨φ, hφ⟩ := hx; obtain ⟨ψ, hψ⟩ := hy
  exact ⟨fun κ => f (φ κ) (ψ κ), fun k e a => by simp only [hφ k e, hψ k e]⟩
end
section
variable {aes : Cipher} {p : Profile} {all : Keys} {k : ℕ → Keys} {rid : Bytes} {x : Source → ℕ → ℕ} (fit : Serves all.terms p) (h : Dealt all k)
  (hx : Keyed aes all.terms.long rid x) {R : Type} [CommRing R]
include fit h hx
theorem Keyed.shares {π : ℕ → R} {z : R} (apart : Apart π z p.n.val) (owner : ℕ) :
    Shares π z p.f.val (everyone p) (fun j => (ofBatch aes (k j) rid).form π z owner fun a => x (ofBatch aes (k j) rid) a)
      ((ofBatch aes all rid).total owner fun a => x (ofBatch aes all rid) a) := by
  obtain ⟨φ, hφ⟩ := hx
  have := form_shares aes (digest "frazil/pieces" rid) (fun κ => (φ κ : R)) owner h (fit.1 ▸ apart)
  rw [fit.1, fit.2.1] at this
  refine this.congr (fun j hj => ?_) ?_
  · simp only [hφ (k j) (by rw [(h.held j (fit.1 ▸ members_all hj)).2.1])]; rfl
  · simp only [hφ all rfl]; rfl
theorem Keyed.signs {π : ℕ → R} {z : R} (apart : Apart π z p.n.val) (owner : ℕ) :
    Shares π z p.f.val (everyone p) (fun j => (ofBatch aes (k j) rid).signersForm π z owner fun a => x (ofBatch aes (k j) rid) a)
      ((ofBatch aes all rid).total owner fun a => x (ofBatch aes all rid) a) :=
  (hx.shares fit h apart owner).congr
    (fun j hj => (unsigned (σ := ofBatch aes (k j) rid) (h.held j (fit.1 ▸ members_all hj)).1 π z owner _).symm) rfl
theorem Keyed.own {l : ℕ} (hl : l < p.n.val) : ((ofBatch aes (k l) rid).total (2 ^ l) fun a => (x (ofBatch aes (k l) rid) a : R)) =
    (ofBatch aes all rid).total (2 ^ l) fun a => (x (ofBatch aes all rid) a : R) := by
  obtain ⟨φ, hφ⟩ := hx
  have := total_own aes (digest "frazil/pieces" rid) (fun κ => (φ κ : R)) h (fit.1 ▸ hl)
  simp only [hφ (k l) (by rw [(h.held l (fit.1 ▸ hl)).2.1]), hφ all rfl]
  exact this
end
theorem apartZero {p : Profile} (h : Listed p) : Apart (pointM (m₀ p)) 0 p.n.val := by
  by_cases c : Three p
  · rw [show m₀ p = P from if_pos c]; exact apartP h
  · rw [show m₀ p = M₀ p from if_neg c]; exact apartM h
/-- The places of bundle t, lane by lane. -/
theorem sum_bundle {R : Type} [AddCommMonoid R] {κ : ℕ} (h : 0 < κ) (t : ℕ) (f : ℕ → ℕ → R) :
    ∑ s ∈ Finset.range κ with κ * t + s < 1280, f s (κ * t + s) = ∑ i : Fin (5 * 256) with i.val / κ = t, f (i.val % κ) i := by
  refine Finset.sum_bij' (fun s hs => ⟨κ * t + s, (Finset.mem_filter.1 hs).2⟩) (fun i _ => i.val % κ) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have := Finset.mem_range.1 (Finset.mem_filter.1 hs).1
    simp [Nat.mul_add_div h, Nat.div_eq_of_lt this]
  · intro i hi
    have e := (Finset.mem_filter.1 hi).2
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ h), by rw [← e, Nat.div_add_mod]; exact i.2⟩
  · intro s hs
    simp [Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)]
  · intro i hi
    exact Fin.ext (by simp only [← (Finset.mem_filter.1 hi).2, Nat.div_add_mod])
  · intro s hs
    simp [Nat.mod_eq_of_lt (Finset.mem_range.1 (Finset.mem_filter.1 hs).1)]

theorem madeShared_holds : MadeShared := by
  intro aes p all k rid o L shown B m H σ f U n π
  obtain ⟨row, fit, ho, shape⟩ := H.row
  have h := H.keys
  have sz := row.sizes
  have : NeZero (m₀ p) := ⟨by have := m₀_le p; omega⟩
  have : NeZero (M₀ p) := ⟨by have := M₀_le p; omega⟩
  have me : ∀ j < n, (ofBatch aes (k j) rid).me = j := fun j hj => (h.held j (fit.1 ▸ hj)).2.2.2.1
  have label (block l c : ℕ) := (keyed_value (rid := rid) (aes := aes) (M₀ p) (4 * block + 2 * c)).signs fit h (apartM row) (2 ^ l)
  have own (block c : ℕ) {l : ℕ} (hl : l < n) : (ofBatch aes (k l) rid).ownLabel p block c = labelOf σ p block l c := by
    rw [Source.ownLabel, me l hl]; exact (keyed_value (M₀ p) (4 * block + 2 * c)).own (R := ZMod (M₀ p)) fit h hl
  refine ⟨fun y x z each => ?_, fun two l hl c hc => ?_, fun y x each l hl => ?_⟩
  · have facts : ∀ j < n, ∃ d, (ofBatch aes (k j) rid).DrewAttempt p o.turn.val y d ∧ MadeAttempt p (B j) (B j).run y d (x j) (z j) := fun j hj => by
      obtain ⟨eo, -, -, drew, γ, made⟩ := H.each j hj
      have hy : y < (B j).drawn.attempts.val.length := by
        have := (List.getElem?_eq_some_iff.1 (each j hj).1).1
        rwa [made.counts.1, eo, ← drew.attempts.1] at this
      exact ⟨_, drew.attempts.2 y hy, made.attempts y _ (List.getElem?_eq_getElem hy) _ (each j hj).1 _ (each j hj).2⟩
    choose! d drew made using facts
    have mask (s i : ℕ) (hs : s ≤ 32) := (keyed_residue (rid := rid) (aes := aes) (muString p y i)).signs fit h (apartQ row hs) 0
    refine ⟨fun i hi => ?_, ⟨fun j i => (ofBatch aes (k j) rid).signersQ (i.val % lanes p + 1) ((ofBatch aes (k j) rid).residue · (muString p y i)),
      fun i => mask _ _ (by have := Nat.mod_lt i.val (show 0 < lanes p by have := row.lanes_le; omega); have := row.lanes_le; omega),
      fun j hj t ht => ?_⟩, fun l hl i hi => ?_, fun two => ⟨fun g hg i hi => ?_, fun g hg c hc => ⟨?_, ?_⟩⟩⟩
    · have := mask 0 i (by omega)
      rw [Nat.cast_zero, neg_zero] at this
      refine this.congr (fun j hj => ?_) rfl
      have jn := members_all hj
      beta_reduce
      rw [(made j jn).moved.1, (drew j jn).mask, residues_get _ hi, Source.mask, Source.signersQ, Nat.cast_zero, neg_zero]
    · rw [(made j hj).moved.2.2.1, (drew j hj).packed, residues_get _ ht, Source.packed, me j hj]
      exact sum_bundle (by have := row.lanes_le; omega) t fun s i =>
        laneWeight p s j * (ofBatch aes (k j) rid).signersQ (s + 1) ((ofBatch aes (k j) rid).residue · (muString p y i))
    · have := (((keyed_four (rid := rid) (aes := aes) (4 * (attemptAt y + 320) + i)).two (keyed_four (4 * (attemptAt y + 384) + i)) fun a b =>
        if Three p then near P (a : ZMod (2 ^ ringBits p 0)) else scaled (M₀ p) ((a, b) : ZMod (2 ^ ringBits p 0) × ZMod (2 ^ ringBits p 0))).signs
        fit h (apartZero row) 0).add (Shares.const _ _ _ _
          ((near (m₀ p) ((nats (numbers shown l.shown))[256 * (y / p.slots.val) + i]! : ZMod (2 ^ ringBits p 0)) : ℕ) : ZMod (m₀ p)))
      refine this.congr (fun j hj => ?_) rfl
      have jn := members_all hj
      beta_reduce
      obtain ⟨-, eL, eS, -⟩ := H.each j jn
      rw [(made j jn).u l (eL ▸ hl), plusScaled, residues_get _ hi, Nat.cast_add, (drew j jn).u, residues_get _ hi, drop_get, eS]
      rfl
    · have := (((keyed_value (rid := rid) (aes := aes) P (4 * (attemptAt y + 448) + 2 * i)).two (keyed_value P (4 * (attemptAt y + 512) + 2 * i))
        fun a b => scaled (M₀ p) ((a, b) : ZMod P × ZMod P)).signs fit h (apartM row) 0).add
        (Shares.const _ _ _ _ ((near (M₀ p) ((nats (numbers shown g.2))[i]! : ZMod P) : ℕ) : ZMod (M₀ p)))
      refine this.congr (fun j hj => ?_) rfl
      have jn := members_all hj
      beta_reduce
      obtain ⟨-, eL, eS, -⟩ := H.each j jn
      rw [(made j jn).gamma, eL, hg, Option.elim_some, plusScaled, residues_get _ hi, Nat.cast_add, (drew j jn).scaled,
        residues_get _ (by rwa [ifTwo, if_neg two]), eS]
      rfl
    · refine (label _ _ c).congr (fun j hj => ?_) rfl
      have jn := members_all hj
      beta_reduce
      rw [(made j jn).moved.2.2.2.1, (drew j jn).labels, residues_get _ (by rw [ifTwo, if_neg two]; omega),
        show (52 * g + c) / 52 = g by omega, show (52 * g + c) % 52 = c by omega]
      rfl
    · have len := length_garblers row.toLoose o.turn.val y
      have lt : g < (rising (garblers p o.turn.val y)).length := by omega
      have mem := List.getElem_mem lt
      rw [getElem!_pos _ g lt]
      have ln : (rising (garblers p o.turn.val y))[g] < n := rising_lt (garblers_lt row.toLoose ..) mem
      rw [nth, (made _ ln).moved.2.1, (drew _ ln).own, me _ ln, if_pos (mem_rising.1 mem).2, residues_get _ (by rwa [ifTwo, if_neg two]),
        (rising_nodup _).idxOf_getElem, own _ _ ln]
  · refine ⟨(label _ _ c).congr (fun j hj => ?_) rfl, ?_⟩
    · obtain ⟨-, -, -, drew, γ, made⟩ := H.each j (members_all hj)
      beta_reduce
      rw [made.names.2.2.2.1, drew.steps, residues_get _ (by rw [ifTwo, if_neg two]; omega), show (52 * l + c) / 52 = l by omega,
        show (52 * l + c) % 52 = c by omega]
      rfl
    · obtain ⟨-, -, -, drew, γ, made⟩ := H.each l hl
      rw [nth, made.names.2.2.2.2, drew.ownStep, residues_get _ (by rwa [ifTwo, if_neg two]), me l hl, own _ _ hl]
  · have kit : ∀ j < n, MadeKit p (B j) (B j).run y l (x j) := fun j hj => by
      obtain ⟨-, eL, -, -, γ, made⟩ := H.each j hj
      exact made.kits y _ (each j hj) l (eL ▸ hl)
    refine ⟨?_, fun i w hw s b hb => hb.congr (fun j hj => ?_) rfl⟩
    · have := ((keyed_value (rid := rid) (aes := aes) (m₀ p) (4 * kitAt y)).signs fit h (apartZero row) 0).add
        (Shares.const _ _ _ _ ((near (m₀ p) ((nats (numbers shown l.shown))[y / p.slots.val]! : ZMod (2 ^ 22)) : ℕ) : ZMod (m₀ p)))
      refine this.congr (fun j hj => ?_) rfl
      have jn := members_all hj
      beta_reduce
      obtain ⟨eo, -, eS, drew, γ, made⟩ := H.each j jn
      have hy : y < madeKits p o := by
        have := (List.getElem?_eq_some_iff.1 (each j jn)).1
        rwa [made.counts.2.2, eo] at this
      rw [show (x j).mask.val = [(x j).mask.val][0]! from rfl, (kit j jn).mask, plusScaled, residues_get _ one_pos, Nat.cast_add, drop_get,
        drop_get, drew.masks, Nat.add_zero, residues_get _ hy, eS]
      rfl
    · have jn := members_all hj
      beta_reduce
      have bits := (kit j jn).bits
      obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hw
      have hi' : i < (x j).bits.val.length := bits.length_eq ▸ hi
      rw [getElem!_pos _ i (by simpa [nats] using hi'), ← (H.each j jn).1]
      simpa [nats] using ((List.forall₂_iff_get.1 bits).2 i hi' hi).2.symm

end Refine.Frazil.Honest
