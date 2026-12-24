import Refine.NunatakCores.Proof.Batch.Terms.Slots
/-! # The rounding g of new nonces -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin Layout Slot Fresh Piece)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open Terms
section
variable {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan} {v : ℕ → Vec}
/-- The step of rounded for slot s. -/
def roundedIn (p : Profile) (o : items.Order) (l : Layout) (P : Plan) (v : ℕ → Vec) (all : List ℕ) (s : ℕ) : Halts (List ℕ) :=
  match (slot l s).nonces with
  | none => pure all
  | some F => do
    let n := tally o 0 false * placesIn p 0 s
    let digits ← (nats F.g.val).mapM (shownBits P v · n)
    pure (fromSlot p 1280 s (weighed 1 digits (List.replicate n 0)) all)
theorem rounded_iff {g g' : List ℕ} : rounded p o l P v g = .ok g' ↔ ∃ new,
    each p.slots.val (List.replicate (tally o 0 false * 1280) 0) (roundedIn p o l P v) = .ok new ∧ placed (sideOf o 0) 1280 new g = g' := by
  simp only [rounded, bind_ok, pure_ok]; rfl
/-- The values of the new nonces have their length and lie under 8. -/
theorem rounded_new (h : Lays p o A l P) {new : List ℕ} (e : each p.slots.val (List.replicate (tally o 0 false * 1280) 0) (roundedIn p o l P v) = .ok new) :
    new.length = tally o 0 false * 1280 ∧ ∀ a ∈ new, a < 8 := by
  refine each_keeps (fun all => all.length = tally o 0 false * 1280 ∧ ∀ a ∈ all, a < 8) e
    ⟨by simp, fun a ha => by rw [List.eq_of_mem_replicate ha]; decide⟩ fun all s all' hs ⟨h1, h2⟩ e => ?_
  unfold roundedIn at e
  split at e
  · rw [pure_ok] at e; exact e ▸ ⟨h1, h2⟩
  · rename_i F hF
    simp only [bind_ok, pure_ok] at e
    obtain ⟨d, ed, rfl⟩ := e
    have hg : F.g.val.length = 3 := ((h.lower hs).nonces.2 F hF).g.1
    have := weighed_lt (mapM_all ed fun _ _ => shownBits_le) (tally o 0 false * placesIn p 0 s)
    rw [(mapM_ok ed).1, nats_length, hg] at this
    exact ⟨by simpa using h1, fromSlot_all_in (P := (· < 8)) (by decide) this h2⟩
theorem rounded_lt (h : Lays p o A l P) {g g' : List ℕ} (e : rounded p o l P v g = .ok g') (hg : ∀ a ∈ g, a < 8) :
    g'.length = g.length ∧ ∀ a ∈ g', a < 8 := by
  obtain ⟨new, en, rfl⟩ := rounded_iff.1 e
  exact ⟨by simp, placed_all (P := (· < 8)) (by decide) (rounded_new h en).2 hg⟩
/-- The three reads and the call of rounding in slot s, for any reader of public bits. -/
theorem rounding_slot (W : Words64) (h : Lays p o A l P) {m : ℕ} (read : Usize → Result (Slice U64))
    (hread : ∀ (u : Usize) c d, shownBits P v u.val c = .ok d → read u ⦃ s => HoldsBits m s.val d ∧ d.length = c ⦄)
    {s : ℕ} (hs : s < p.slots.val) {F : Fresh} (hF : (slot l s).nonces = some F) (count : Usize) (hc : count.val = tally o 0 false)
    (all : Slice U8) (ha : all.val.length = tally o 0 false * 1280) {new : List ℕ} (e : roundedIn p o l P v (nats all.val) s = .ok new)
    {β : Type} {f : Slice U8 → Result β} {post : β → Prop} (hf : ∀ z : Slice U8, nats z.val = new → f z ⦃ post ⦄) :
    (do let u ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) F.g 0#usize
        let low ← read u
        let u1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) F.g 1#usize
        let middle ← read u1
        let u2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) F.g 2#usize
        let high ← read u2
        let z ← batch.rounding (slot l s) count low middle high all
        f z) ⦃ post ⦄ := by
  have L := h.lower hs
  have hg : F.g.val.length = 3 := (L.nonces.2 F hF).g.1
  simp only [roundedIn, hF, bind_ok, pure_ok] at e
  obtain ⟨d, ed, rfl⟩ := e
  obtain ⟨ld, gd⟩ := mapM_ok ed
  rw [nats_length, hg] at ld gd
  have key (i : ℕ) (hi : i < 3) (u : Usize) (hu : u = F.g.val[i]) := hread u _ _ (by
    have := gd i hi; rwa [nats_get, getElem!_pos F.g.val i (by omega), ← hu] at this)
  step as ⟨u, hu⟩
  refine spec_bind (key 0 (by omega) u hu) fun low ⟨a1, a2⟩ => ?_
  step as ⟨u1, hu1⟩
  refine spec_bind (key 1 (by omega) u1 hu1) fun middle ⟨b1, b2⟩ => ?_
  step as ⟨u2, hu2⟩
  refine spec_bind (key 2 (by omega) u2 hu2) fun high ⟨c1, c2⟩ => ?_
  have hs0 := h.side (side := 0) (by omega)
  have hl := h.from_length
  have r0 : pairs (slot l s).runs.val[0]! = runs p 1280 s := by
    have := (slot l s).runs.property
    have e := List.getElem_of_eq L.runs.1 (i := 0) (by simp [this])
    rw [getElem!_pos _ 0 (by simp [this])]; simpa using e
  have c0 : ((slot l s).counts.val[0]!).val = (inSlot p 1280 s).length := by
    rw [← nats_get, L.runs.2]; simp [placesIn, size]
  refine spec_bind (rounding_spec W p s _ count low middle high all h.row hs r0 c0 (by simp at hs0; omega) (by rw [ha, hc]) a1 b1 c1
    (by rw [a2, hc]; rfl) (by rw [a2, b2]) (by rw [a2, c2])) fun z hz => hf z ?_
  have e3 : d = [d[0]!, d[1]!, d[2]!] := by
    match d, ld with
    | [_, _, _], _ => rfl
  rw [hz, a2, ← e3]
/-- The count of new nonces, and the call of place at the end. -/
theorem new_count (h : Lays p o A l P) : batch.new_nonces l ⦃ c => c.val = tally o 0 false ∧ c.val ≤ 64 ⦄ := by
  have hs0 := h.side (side := 0) (by omega)
  have hl := h.from_length
  refine spec_mono (new_nonces_spec l fun a ha => by rw [hl.2.2.2 a ha]; omega) fun c hc => ?_
  rw [hc, hs0.1, hs0.2.2.1]
  simp at hs0
  exact ⟨rfl, by omega⟩
theorem place_nonces (h : Lays p o A l P) (new g : Slice U8) (hn : new.val.length = tally o 0 false * 1280) (hg : g.val.length = attempts o * 1280) :
    batch.place core.marker.CopyU8 l.from.deref 0#usize profile.NONCE new g ⦃ z => nats z.val = placed (sideOf o 0) 1280 (nats new.val) (nats g.val) ⦄ := by
  have hs0 := h.side (side := 0) (by omega)
  have hl := h.from_length
  have hb := h.row.block_eq
  have e0 : originsOf (l.from.deref.val.map (·.val)) (0#usize : Usize).val = sideOf o 0 := by rw [deref_val]; exact hs0.1
  refine spec_mono (place_spec core.marker.CopyU8 (fun _ => rfl) l.from.deref 0#usize profile.NONCE new g p.stages.val (by simp)
    (by rw [deref_val]; omega) (by rw [deref_val]; omega) (by rw [deref_val]; exact hl.2.2.2) (by omega) (by rw [nonce_val]; omega)
    (by rw [e0, hs0.2.1, hg, nonce_val]; simp) fun x hx => ?_) fun z hz => ?_
  · have := hs0.2.2.2.2.1 x (e0 ▸ hx)
    rw [hn, nonce_val]; omega
  · rw [hz, e0, nonce_val]; exact placed_map (fun a : U8 => a.val) rfl ..
end

variable {sh : key.Share} {b : batch.Batch} {y y' : State} {r : seed_engine.run.Run} {x x' : Party}
theorem round_spec (W : Words64) (h : Prepares sh b y) (e : round sh.group.profile y = .ok y') :
    batch.Batch.round b ⦃ b' => Prepares sh b' y' ∧ Keeps y y' ⦄ := by
  simp only [round, bind_ok, pure_ok] at e
  obtain ⟨g', eg, rfl⟩ := e
  have L := h.layout.2
  have lt := rounded_lt L eg h.g.2.2
  obtain ⟨new, en, rfl⟩ := rounded_iff.1 eg
  have hs := L.slots.1
  have := @usize_big
  have := nonce_val
  unfold batch.Batch.round
  rw [h.layout.1]
  refine spec_bind (new_count L) fun count ⟨hc, hc'⟩ => ?_
  step as ⟨i, hi⟩
  refine spec_bind (Batch.Proof.fromElem_spec _ _ rfl i) fun all ha => ?_
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec U8 => nats z.val = new) ?_ fun all1 h1 => ?_
  · unfold batch.Batch.round_loop
    rw [← hs, ← vec_len_val] at en
    refine each_loop _ (fun _ (z : alloc.vec.Vec U8) a => nats z.val = a ∧ a.length = tally y.order 0 false * 1280) _ _ _ en
      ⟨by rw [ha, hi, hc, nonce_val]; simp [nats], by simp⟩ ?_ ?_
    · rintro s it it' z a a' hs' e ⟨rfl, ha⟩ ea
      rw [vec_len_val] at hs'
      unfold batch.Batch.round_loop.body
      simp only [e, bind_tc_ok]
      refine spec_bind (slot_at_in s hs') fun l hl => ?_
      subst hl
      have len : a'.length = tally y.order 0 false * 1280 := by
        unfold roundedIn at ea
        split at ea
        · exact pure_ok.1 ea ▸ ha
        · simp only [bind_ok, pure_ok] at ea; obtain ⟨_, _, rfl⟩ := ea; simpa using ha
      split
      · rename_i c
        simp only [roundedIn, c, pure_ok] at ea
        exact (spec_ok _).2 ⟨_, rfl, ea, len⟩
      · rename_i F c
        simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
        refine rounding_slot W L (seed_engine.run.Run.public_bits b.run) (fun u c d => shown_bits_spec (h.live W) u) (by omega) c count hc
          z.slice ((nats_length _).symm.trans ha) ea (f := fun s => ok (ControlFlow.cont (it', (⟨s⟩ : alloc.vec.Vec U8)))) fun z' hz' => ?_
        exact (spec_ok _).2 ⟨_, rfl, hz', len⟩
    · rintro it it' z e ⟨hz, -⟩
      unfold batch.Batch.round_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hz⟩
  · simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    refine spec_bind (place_nonces L all1.deref b.g.slice (by rw [deref_val, ← nats_length, h1, (rounded_new L en).1])
      ((nats_length _).symm.trans (h.g.1 ▸ h.g.2.1))) fun z hz => (spec_ok _).2 ⟨?_, .refl _⟩
    rw [deref_val, h1, show nats b.g.slice.val = y.g from h.g.1] at hz
    exact ⟨h.run, ⟨rfl, L⟩, h.rank, h.nonce, h.core, h.carried, ⟨hz, lt.1.trans h.g.2.1, lt.2⟩, h.own, h.masks, h.joint, h.difference⟩

end Refine.NunatakCores.Prep
