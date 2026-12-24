import Refine.NunatakCores.Proof.Batch.Pass.Fill
import Refine.NunatakCores.Proof.Batch.Deal.Base
/-! # The bits that a new item keeps -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)
variable {p : Profile} {y : State} {A : U32} {r : seed_engine.run.Run}

theorem read_vec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  rw [alloc.vec.Vec.index_slice_index]; exact SeedEngine.Batch.Proof.cell_spec v i h
theorem read_two {T : Type} [Inhabited T] (v : Array T 2#usize) (i : Usize) (h : i.val < 2) : Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos v.val _ (by simpa using h)]
theorem mapM_range {β : Type} [Inhabited β] {f : ℕ → Halts β} {n : ℕ} {r : List β} (h : (List.range n).mapM f = .ok r) :
    r.length = n ∧ ∀ i < n, f i = .ok r[i]! := by
  obtain ⟨a, b⟩ := mapM_ok h
  rw [List.length_range] at a b
  exact ⟨a, fun i hi => by have := b i hi; rwa [getElem!_pos (List.range n) i (by simpa using hi), List.getElem_range] at this⟩
theorem set_get {T : Type} [Inhabited T] (l : List T) (i e : ℕ) (v : T) (h : i < l.length) : (l.set i v)[e]! = if e = i then v else l[e]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  by_cases g : e = i
  · simp [g, h]
  · simp [g, Ne.symm g]
theorem news_spec (L : Slot) (side : Usize) : layout.Slot.new_items L side ⦃ o => o = fresh L side.val ⦄ := by
  unfold layout.Slot.new_items fresh
  by_cases h : side = 0#usize
  · simp [h]
  · have : side.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    simp [h, this]
theorem Lower.made {P o l s} (h : Lower P p o l.roles s (slot l s)) {side : ℕ} (hs : side < 2) (hx : 0 < tally o side false) :
    ∃ F, fresh (slot l s) side = some F ∧ Makes P p l.roles side s (tally o side false) F := by
  rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
  · obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 (h.nonces.1.2 hx); exact ⟨F, e, h.nonces.2 F e⟩
  · obtain ⟨F, e⟩ := Option.isSome_iff_exists.1 (h.blocks.1.2 hx); exact ⟨F, e, h.blocks.2 F e⟩
theorem size_words (h : Row p) (side : ℕ) : 64 * (size p side / 64) = size p side ∧ size p side / 64 ≤ 24 := by
  have := (sized_size p side).mem (.inl h); simp at this; omega
theorem tally_le {o l P} (h : Lays p o A l P) {side : ℕ} (hs : side < 2) : tally o side false ≤ 384 := by
  have a := h.side hs
  have b := h.from_length
  have c := h.row.block_eq
  have : attempts o * (if side = 0 then 1 else p.stages.val) ≤ 64 * 6 := Nat.mul_le_mul b.2.2.1 (by split <;> omega)
  omega

/-- All n vectors hold their points at the lanes D e. -/
def AllFilled (m a n : ℕ) (bits : List (List K)) (D : ℕ → ℕ → Prop) (z : List (alloc.vec.Vec U64)) : Prop :=
  z.length = n ∧ ∀ e < n, Filled m a bits[e]! (D e) z[e]!.val

theorem kept_slot (L : Live r y.x) (h : Lays p y.order A y.layout y.x.plan) (side x m s : Usize) (hs : side.val < 2) (hm : m.val = deg p)
    (hx : x.val < tally y.order side.val false) (hl : s.val < p.slots.val) {F : Fresh} (hF : F.places.val = placesIn p side.val s.val)
    {bits : List (List K)} (hb : ∀ e < F.kept.val.length, ∃ v, planes y.x (nats F.kept.val)[e]! (tally y.order side.val false * placesIn p side.val s.val) = .ok v ∧
      ∀ l ∈ inSlot p (size p side.val) s.val, (bits[e]!)[l]! = v[x.val * placesIn p side.val s.val + (inSlot p (size p side.val) s.val).idxOf l]!)
    (z : alloc.vec.Vec (alloc.vec.Vec U64))
    (hz : AllFilled m.val (size p side.val / 64) F.kept.val.length bits (fun _ k => slotOf p (size p side.val) k < s.val) z.val) :
    batch.kept_loop0_loop0 ⟨0#usize, F.kept.len⟩ r y.layout.slots side x m z s F.places F.kept ⦃ z' =>
      AllFilled m.val (size p side.val / 64) F.kept.val.length bits (fun _ k => slotOf p (size p side.val) k < s.val + 1) z'.val ⦄ := by
  have hp := h.row
  have sw := size_words hp side.val
  have tl := tally_le h hs
  have pl := (inSlot_length p (size p side.val) s.val).trans (size_pos hp side.val).2
  unfold batch.kept_loop0_loop0
  refine index_loop _ (fun i z => AllFilled m.val (size p side.val / 64) F.kept.val.length bits
    (fun e k => slotOf p (size p side.val) k < s.val ∨ e < i ∧ slotOf p (size p side.val) k = s.val) z.val) _ _ _ _ (by simp)
    ⟨hz.1, fun e he => (hz.2 e he).congr (by simp)⟩ ?_ ?_
  · intro i it it' z hi en hz
    have hi' : i.val < F.kept.val.length := by simpa using hi
    obtain ⟨v, e1, e2⟩ := hb i.val hi'
    unfold batch.kept_loop0_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (read_vec _ _ hi') fun w hw => ?_
    rw [nats_get, ← hw] at e1
    refine spec_bind (planes_spec' L w e1) fun part hpart => ?_
    refine spec_bind (read_vec _ _ (by rw [h.slots.1]; exact hl)) fun sl hsl => spec_bind (read_two _ _ hs) fun u hu => ?_
    have ru := (Lower.runs_at (h.lower hl) hs).1
    rw [slot, ← hsl, ← hu] at ru
    rw [alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec z i (by simpa [hz.1] using hi')) ?_
    rintro ⟨c, back⟩ ⟨hc, rfl⟩
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    have b1 : x.val * F.places.val + placesIn p side.val s.val ≤ tally y.order side.val false * placesIn p side.val s.val := by rw [hF]; nlinarith
    have b2 : tally y.order side.val false * placesIn p side.val s.val < 2 ^ 24 := by unfold placesIn; nlinarith
    step as ⟨j, hj⟩
    have fz := hz.2 i.val hi'
    rw [getElem!_pos z.val _ (hz.1 ▸ hi'), ← hc] at fz
    rw [h.deg_eq, ← hm] at hpart
    refine spec_bind (fill_slot (t := 0) L.W hp (sized_size p side.val) hl c.slice part 0#usize j m u hm ru fz hpart sw.2 b2 (by simp)
      (by omega) (by rw [hj]; exact b1) (fun l hl => by have := (mem_inSlot.1 hl).2; simp; omega)
      (fun l hl => by simpa [hj, hF] using e2 l hl)) fun c' hc' => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simpa using hz.1, fun e he => ?_⟩
    by_cases g : e = i.val
    · subst g
      rw [alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (hz.1 ▸ he), if_pos rfl]
      exact hc'.congr fun k hk => by simp only [mem_inSlot]; simp; omega
    · rw [alloc.vec.Vec.set_val_eq, set_get _ _ _ _ (hz.1 ▸ hi'), if_neg g]
      exact (hz.2 e he).congr fun k hk => by dsimp only; omega
  · intro it it' z en hz
    unfold batch.kept_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hz.1, fun e he => (hz.2 e he).congr fun k hk => by simp at he ⊢; omega⟩

theorem kept_spec (L : Live r y.x) (h : Lays p y.order A y.layout y.x.plan) (side x places : Usize) (hs : side.val < 2)
    (hp : places.val = size p side.val) (hx : x.val < tally y.order side.val false) {bits : List (List K)}
    (e : (List.range (if side.val = 0 then 3 * T p else keeps p)).mapM (fun e => byPlaces p y side.val 1 x.val
      (tally y.order side.val false * placesIn p side.val ·) fun s => ((fresh (slot y.layout s) side.val).elim [] (nats ·.kept.val))[e]!) = .ok bits) :
    batch.kept r p y.layout side x places ⦃ z => HoldPlanes (deg p) z.val bits ∧ ∀ v ∈ bits, v.length = size p side.val ⦄ := by
  have row := h.row
  have sw := size_words row side.val
  have d : deg p ≤ 8 := by have := row.degree.1; unfold Degree at this; omega
  obtain ⟨lb, eb⟩ := mapM_range e
  generalize hn : (if side.val = 0 then 3 * T p else keeps p) = n at lb eb
  have eb' := fun e (he : e < n) => byPlaces_ok row (sized_size p side.val) (eb e he)
  unfold batch.kept batch.kept_loop0
  refine spec_bind (small_spec row) fun sm hsm => ?_
  refine index_loop _ (fun s z => s = 0 ∧ z.val = [] ∨
    AllFilled sm.m.val (size p side.val / 64) n bits (fun _ k => slotOf p (size p side.val) k < s) z.val) _ _ _ _ (by simp) (.inl ⟨rfl, rfl⟩) ?_ ?_
  · intro s it it' z hl en hz
    obtain ⟨F, eF, M⟩ := Lower.made (h.lower hl) hs (by omega)
    have lk : F.kept.val.length = n := M.kept.1.trans hn
    unfold batch.kept_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (read_vec _ _ (by rw [h.slots.1]; exact hl)) fun sl hsl => spec_bind (news_spec sl side) fun o ho => ?_
    rw [hsl, ← slot, eF] at ho
    subst ho
    have : sm.m.val * places.val ≤ 8 * 1536 := Nat.mul_le_mul (by rw [hsm.2.1]; exact d) (by omega)
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    refine spec_bind (SeedEngine.Batch.Proof.fromElem_spec _ _ rfl i2) fun zero hzero => ?_
    refine spec_bind (alloc.vec.Vec.resize_spec _ z _ zero (SeedEngine.Batch.Proof.vecClone_eq _ (fun _ => rfl) zero)) fun z1 hz1 => ?_
    have w : i2.val = sm.m.val * (size p side.val / 64) := by
      rw [h2, h1, hp, ← sw.1, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega), Nat.mul_div_cancel_left _ (by omega)]
    refine spec_bind (kept_slot (bits := bits) L h side x sm.m s hs hsm.2.1 hx hl M.sizes.1 (fun e he => ?_) z1 ?_) fun z2 hz2 =>
      (spec_ok _).2 ⟨_, rfl, .inr (lk ▸ hz2)⟩
    · obtain ⟨a, -, c⟩ := eb' e (lk ▸ he)
      have a' := a s.val hl
      simp only [eF, Option.elim] at a'
      refine ⟨_, a', fun l hl => ?_⟩
      simpa [eF] using c 0 (by omega) s.val l hl
    · rw [hz1, lk]
      rcases hz with ⟨s0, hz⟩ | hz
      · refine ⟨by simp [hz, List.resize, lk], fun e he => ?_⟩
        rw [show (z.val.resize F.kept.len.val zero)[e]! = zero by simp [hz, List.resize, lk, he]]
        exact (Filled.zero _ _ _ (hzero.trans (by rw [w]))).congr fun k _ => by simp [s0]
      · rwa [show z.val.resize F.kept.len.val zero = z.val by simp [List.resize, lk, ← hz.1]]
  · intro it it' z en hz
    unfold batch.kept_loop0.body
    simp only [en, bind_tc_ok]
    have := row.slots_le
    obtain hz := hz.resolve_left (by omega)
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_of_length_eq_of_get (hz.1.trans lb.symm) fun e h1 h2 => ?_, fun v hv => ?_⟩
    · have he : e < n := lb ▸ h2
      have f := hz.2 e he
      have g := (eb' e he).2.1
      rw [getElem!_pos z.val e h1, getElem!_pos bits e h2, hsm.2.1] at f
      rw [getElem!_pos bits e h2] at g
      exact f.planes (by omega) fun k _ => row.slotOf_lt (sized_size p side.val) k
    · obtain ⟨e, he, rfl⟩ := List.getElem_of_mem hv
      rw [← getElem!_pos bits e he, (eb' e (lb ▸ he)).2.1, Nat.one_mul]

end Refine.NunatakCores.Prep
