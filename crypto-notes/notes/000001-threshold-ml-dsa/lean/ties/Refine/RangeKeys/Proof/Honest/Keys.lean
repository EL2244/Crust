import Refine.RangeKeys.Proof.Honest.Gathers
import Refine.RangeKeys.Proof.Game.Oracles
/-! # Rounds 8 and 9: the key opens, and the parties vouch -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Spec Bridge Classical
open Refine.Nilas (bodyBytes)
variable {R : Run}

theorem sum_range_get {ι M : Type} [Inhabited ι] [AddCommMonoid M] (L : List ι) (f : ι → M) :
    ∑ j ∈ Finset.range L.length, f L[j]! = (L.map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero, ih]
theorem image_list {ι : Type} (A : Mat) (L : List ι) (x : ι → Pair) :
    image A (L.map x).sum = (L.map fun e => image A (x e)).sum := by
  induction L with
  | nil => exact image_zero A
  | cons a L ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, image_add, ih]
theorem bodyOf_bodyBytes (v : Vec 6 Fq) : bodyOf (bodyBytes v) = v := funext fun i => by
  rw [bodyOf, bodyBytes, Code.field_bitPack _ (fun j => (ZMod.val_lt _).trans (by decide)) (by decide), ZMod.natCast_zmod_val]
theorem keyPlaces_eq : R.keyPlaces = R.makers.map fun i => (i, R.keyLot i) := List.map_prod_left_eq_zip.symm
theorem key_body (i : ℕ) {a : ℕ} (ha : a < R.sh.keyLots) : bodyOf (R.lot i a).body =
    (commitKey R.O R.sid i a (seedBytes (R.lot i a).op)).2 + image R.g.a.2 (R.lot i a).x := by
  unfold Run.lot form
  rw [if_pos ha]
  dsimp only
  rw [bodyOf_bodyBytes]
theorem expands (h : R.Fair) (t : Vec 6 Fq) : Expands (PK.of R.g.a t).encode := by
  obtain ⟨A, hA, -⟩ := h.std.a
  have e : (Fips204.pkDecode Fips204.ml65 (PK.of R.g.a t).encode).1 = List.ofFn R.g.a.1 := by
    rw [Fips204.pkDecode, PK.encode_form, Fips204.part, List.drop_zero]
    exact List.take_left' List.length_ofFn
  rw [Expands, e, Option.mem_def.1 hA]; rfl

theorem opens_key (h : R.Deals) (C : R.Checks) (L : R.Lays) (S : R.Gathers) :
    openKey R.O R.sid R.makers (R.makers.map R.keyLot) (R.keyPlaces.flatMap fun e => (R.lot e.1 e.2).cm) (R.ops R.keyPlaces) R.sum =
      .ok (image R.g.a.2 R.s) := by
  obtain ⟨o1, o2, o3⟩ := S.ops _ L.key.1
  have len := L.makers.1
  have at1 : ∀ j < R.makers.length, R.keyPlaces[j]! = (R.makers[j]!, R.keyLot R.makers[j]!) ∧
      (R.makers.map R.keyLot)[j]! = R.keyLot R.makers[j]! := fun j hj => by simp [keyPlaces_eq, hj]
  have mem : ∀ i ∈ R.makers, (i, R.keyLot i) ∈ R.keyPlaces := fun i hi => keyPlaces_eq ▸ List.mem_map_of_mem hi
  have cj : ∀ j < R.makers.length, commitKey R.O R.sid R.makers[j]! (R.makers.map R.keyLot)[j]! (cut (R.ops R.keyPlaces) (51 * j) 51) =
      commitKey R.O R.sid R.makers[j]! (R.keyLot R.makers[j]!) (seedBytes (R.lot R.makers[j]! (R.keyLot R.makers[j]!)).op) :=
    fun j hj => by rw [o3 j (len ▸ hj), (at1 j hj).1, (at1 j hj).2]
  have cms : ∀ j < R.makers.length, cut (R.keyPlaces.flatMap fun e => (R.lot e.1 e.2).cm) (64 * j) 64 = (commitKey R.O R.sid
      R.makers[j]! (R.makers.map R.keyLot)[j]! (cut (R.ops R.keyPlaces) (51 * j) 51)).1 := fun j hj => by
    have m := mem _ ((getElem!_pos R.makers j hj).symm ▸ List.getElem_mem hj : R.makers[j]! ∈ R.makers)
    rw [cut_flatMap (fun e he => (lot_lengths h.ok e.1 (L.key.1.2 e he).2).2.2) (by rw [L.key.1.1, ← len]; exact hj), cj j hj,
      (at1 j hj).1, lot_cm, if_pos (L.key.2 _ m)]
  unfold openKey
  dsimp only
  rw [if_neg (not_not.2 (len ▸ o1)), if_pos ⟨o2, cms⟩,
    Finset.sum_congr rfl fun j hj => congrArg Prod.snd (cj j (Finset.mem_range.1 hj)),
    sum_range_get R.makers fun i => (commitKey R.O R.sid i (R.keyLot i) (seedBytes (R.lot i (R.keyLot i)).op)).2, Run.sum,
    List.map_congr_left fun i hi => (congrArg bodyOf (C.parts i (L.makers.2.2 i hi) _ (L.key.1.2 _ (mem i hi)).2).2).trans
      (key_body i (L.key.2 _ (mem i hi))), List.sum_map_add, add_sub_cancel_left, Run.s, Run.total, image_list, keyPlaces_eq,
    List.map_map, Function.comp_def]

theorem keys (h : R.Deals) (G : R.Greets) (_I : R.Invites) (C : R.Checks) (L : R.Lays) (S : R.Gathers) : R.Keys := by
  have on : ∀ l, (R.session l).on R.g = .ok () := fun _ => if_pos rfl
  have ok := opens_key h C L S
  refine ⟨fun l hl => ?_, ?_, fun l hl => ?_⟩
  · unfold PlanEchoed.open
    dsimp only
    rw [show (R.planEchoed l).earlier.session = R.session l from rfl, on,
      show (R.session l).links.hold R.O R.g (R.planEchoed l).digest _ = _ from G.hold R.planDig l hl]
    rfl
  · have e : (R.keyPlaces.flatMap fun e => R.counted.cm R.g e.1 e.2) = R.keyPlaces.flatMap fun e => (R.lot e.1 e.2).cm :=
      List.flatMap_congr fun e he => (C.parts _ (L.key.1.2 e he).1 _ (L.key.1.2 e he).2).1
    have o := S.openings _ (R.seed 0 8) L.key.1
    show (match R.counted.openings R.O R.g R.keyPlaces _ _ with
      | (.error k, liars) => .error (k, liars)
      | (.ok ops, liars) => match openKey R.O R.sid R.makers (R.makers.map R.keyLot)
          (R.keyPlaces.flatMap fun e => R.counted.cm R.g e.1 e.2) ops R.sum with
        | .error _ => .error (.spoiled, liars)
        | .ok t => if Expands (PK.of R.g.a t).encode then
            .ok ((⟨R.counted, R.planDig, R.layout, (PK.of R.g.a t).encode, liars⟩ : Key), ops)
          else .error (.spoiled, liars) : Except Stop (Key × Bytes)) = _
    rw [o, e]
    simp only [ok, if_pos (expands h.toFair _)]
    rfl
  · have key : ¬ R.g.key (R.keyOpened l).session.links.me ≠ (R.id l).pub := not_not.2 (h.ids l hl).2.1.symm
    have ok' : openKey R.O (R.keyOpened l).session.sid (R.keyOpened l).plan.makers (R.keyOpened l).lots (R.keyOpened l).digests
        (R.ops R.keyPlaces) (R.keyOpened l).plan.sum = .ok (image R.g.a.2 R.s) := by
      rw [← ok, ← S.digests _ L.key.1 l]; rfl
    have sg : (R.id l).sign R.O "range-keys/vouch" (statement R.g (PK.of R.g.a (image R.g.a.2 R.s)).encode
        (R.keyOpened l).session.terms) (R.rnd l 9) = R.vouchSign l := rfl
    have on' : (R.keyOpened l).session.on R.g = .ok () := on l
    simp only [KeyOpened.vouch, on', if_neg key, ok', sg, bind, Except.bind]
    have : R.vouchSign l = .error .Identity ∨ ∃ σ, R.vouchSign l = .ok σ := by
      unfold Run.vouchSign Identity.sign
      split
      exacts [.inr ⟨_, rfl⟩, .inl rfl]
    rcases this with e | ⟨σ, e⟩ <;> rw [e]
    · exact (if_neg Bool.false_ne_true).symm
    · simp only [Except.toBool, if_true, got, Except.toOption, Option.getD_some, pure, Except.pure, Run.keyOpened, Run.signer, Run.pk]

end Refine.RangeKeys.Honest
