import Refine.SeedEngineFirm.Proof.HonestSearch.Posted
import Refine.SeedEngineFirm.Proof.HonestSearch.SightWide
import Refine.SeedEngineFirm.Proof.Desk.Homes
/-! # A message at a place with pads -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T}
open Refine.SeedEngineFirm.Honest.Rows (Lane Flat Point)
open SeedEngineFirm.Proof (Desk.home_exists)
variable {v : View R} {o : Own R} {log : ℕ → ℕ → Bytes} {len p i : ℕ} {y : Member} {ring : Ring} {S : Type} [CommRing S]

theorem no_list (hp : Padded v.P p i) : ¬ IsList (step v.P p) := fun ⟨j, c⟩ => by
  rcases hp.2.2 with e | e | e <;> rw [e] at c <;> simp at c
theorem no_bare (F : Facts v.toSeen len) (p : ℕ) : ¬ IsBare v.P p := (SeedEngineFirm.Proof.Safe.batch_of F.plan.2.2.2.2.2 F.plan.2.1).alone.2.1 p
/-- A place with pads or covers has its vector. -/
theorem carrier_there (F : Facts v.toSeen len) (hp : Padded v.P p i) : ∃ c, carrier v.P p = some c := by
  obtain ⟨r1, r2⟩ := round_facts F hp.1
  obtain ⟨k, hk, m⟩ := Desk.home_exists F.plan.1 r1 r2 ((F.plan.1.toFramed.mem_places r1 r2).2 ⟨hp.1, rfl⟩)
  rw [getElem!_pos (loads ..) k hk] at m
  refine Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨(_, k), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), ?_⟩)
  rcases SeedEngineFirm.Proof.Vectors.load_cases (SeedEngineFirm.Proof.Vectors.spaced F.plan.1) r1 r2 (List.getElem_mem hk) with ⟨s, _, B⟩ | ⟨q, ⟨-, -, w, e⟩, -⟩
  · simp only [SeedEngineFirm.Proof.Desk.keys, Load.places, B.carry, List.mem_map] at m ⊢
    simpa using m
  · rw [e, SeedEngineFirm.Proof.Desk.keys_single, List.mem_singleton] at m
    subst m
    simp [e, (SeedEngineFirm.Proof.Message.single_batch (no_list hp) (no_bare F _) F.plan.2.1).1]
theorem posted_told (F : Facts v.toSeen len) (h : Posted v.toSeen o log y) (hr : (step v.P p).round.val = y.done + 1) (hp : Padded v.P p i)
    (pk : (step v.P p).packed = none) (sd : Sends (step v.P p) o.me) : Wide.Told (deg v.P) (step v.P p).ring (step v.P p).count.val (y.part p) := by
  obtain ⟨s1, s2, -, -, s5⟩ := h.same
  have nl := no_list hp
  exact h.told p (List.mem_filter.2 ⟨by rw [s1]; exact (F.plan.1.toFramed.mem_places (by omega) s5).2 ⟨hp.1, hr⟩, decide_eq_true (by
    rw [s1, s2]; exact ⟨sd, pk, by rw [if_neg nl]; exact ⟨no_bare F p, by simp [F.plan.2.1]⟩⟩)⟩) fun j c => nl ⟨j, .inr c⟩
theorem pair_low {a b : ℕ} (h : b ≠ a) : (2 ^ a + 2 ^ b) % 2 ^ a ≠ 0 ↔ ¬ a < b := by
  rw [Nat.add_mod_left]
  rcases lt_or_gt_of_ne h with c | c
  · simp [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right one_lt_two c), c.le]
  · simp [c, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 c.le)]
theorem fold_pads (A : Lane ring S) {n} (l : List ℕ) (b : ℕ → Bool) {w : ℕ → Vec} (hw : ∀ j, (w j).Has ring n) {u f} (h : A.At n u f) :
    A.At n (l.foldl (fun v j => v.move (b j) (w j)) u) fun i => f i + (l.map fun j => (if b j then 1 else -1) * A.get (w j) i).sum := by
  induction l generalizing u f with
  | nil => simpa using h
  | cons j l ih =>
    have a := Lane.at_has (A := A) (hw j)
    refine (ih (f := fun i => f i + (if b j then 1 else -1) * A.get (w j) i) ?_).congr fun i _ => by simp [add_assoc]
    dsimp only
    cases b j
    exacts [(h.add a.neg).congr fun i _ => by simp, (h.add a).congr fun i _ => by simp]
/-- The message holds the part of the sender under its pads. -/
theorem plain_sent (V : Sight C v.P ring S) (F : Facts v.toSeen len) (hr : (step v.P p).round.val = y.done + 1) (hp : Padded v.P p i)
    (pk : (step v.P p).packed = none) (e : (step v.P p).ring = ring) {t} (h : Sends (step v.P p) o.me → Posted v.toSeen o log y ∧
      (V.A.get (y.part p) i, t) ∈ V.G ∧ ∀ j < (step v.P p).count.val, ∃ z, (V.A.get (y.part p) j, z) ∈ V.G) : Sent C v o log p i t := by
  obtain ⟨c, hc⟩ := carrier_there F hp
  obtain ⟨e1, -, e3, e4, -, e6, -⟩ := carrier_facts F hp.1 hc
  have np : ¬ c.load.Packed := by rw [e6, pk]; simp
  obtain ⟨-, ci, k⟩ := carrier_kinds F hp.1 hc
  obtain ⟨sg, cy, -⟩ := k.resolve_left fun ⟨s, _, _, B, _⟩ => np ⟨s, B.carry⟩
  refine ⟨hp, c, hc, fun sd => ?_⟩
  have sd' : Sends (step v.P p) o.me := by rw [e4] at sd; exact sd
  obtain ⟨h, ht, all⟩ := h sd'
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.same
  obtain ⟨k, hk, -, k2, -⟩ := h.crew
  obtain ⟨w, hw⟩ := h.cut
  have G := F.plan.2.2.2.2.2
  have hm := G.toFramed.degree
  have nl := no_list hp
  have T := posted_told F h hr hp pk sd'
  rw [hr] at e1
  let pad (l : ℕ) := padOf (o.pairs l) (padInput o.setup (y.done + 1) (v.views y.done) (classAt ring) (2 ^ o.me + 2 ^ l)) ring
    (step v.P p).count.val (padAt c.loads c.i (2 ^ o.me + 2 ^ l))
  have tp (l) : Wide.Told (deg v.P) ring (step v.P p).count.val (pad l) := Honest.Pair.told_pad (e ▸ Honest.Pair.placed G hp.1) ..
  have eM : y.padded c.loads c.i p = ((listed c.load.senders).erase o.me).foldl (fun u l => u.move (o.me < l) (pad l)) (y.part p) := by
    simp only [Member.padded, Option.mem_def.1 hk, Option.elim_some, s1, s2, s3, s4, k2, e, e4, pad]; rfl
  rw [e] at T
  have TM : Wide.Told (deg v.P) ring (step v.P p).count.val (y.padded c.loads c.i p) :=
    eM ▸ List.foldlRecOn _ _ T fun u hu l _ => Honest.Pair.told_move hm _ hu (tp l)
  have aM := eM ▸ fold_pads V.A ((listed c.load.senders).erase o.me) (o.me < ·) (fun l => (tp l).has hm) (Lane.at_has (T.has hm))
  have pads (j) (hj : j < (step v.P p).count.val) : ((((listed c.load.senders).erase o.me).map fun l =>
      (if decide (o.me < l) then 1 else -1) * V.A.get (pad l) j).sum, ((padKeys o c).map fun a => keyWeight C v c.load o.me a.1 *
        valueAt' C ring o.setup a.2 (spotAt v.P v.rid (v.views y.done) (y.done + 1) c j a.1)).sum) ∈ V.G := by
    rw [padKeys, if_neg np, List.map_map]
    refine pair_sum V.G fun l hl => ?_
    have ne : l ≠ o.me := ((listed_nodup _).mem_erase_iff.1 hl).1
    refine mul_mem (a := (_, _)) (b := (_, _)) ?_ (V.pad _ _ _ _ _ _ c _ j (e3.trans e) e np (plain_facts F.plan.2.1 sg cy).1 hj)
    show ((if decide (o.me < l) then 1 else -1), keyWeight C v c.load o.me (2 ^ o.me + 2 ^ l)) ∈ V.G
    rw [keyWeight, if_neg np]
    by_cases k : o.me < l
    · rw [if_pos (decide_eq_true k), if_neg (by rw [pair_low ne]; exact not_not.2 k)]; exact one_mem V.G
    · rw [if_neg (by simpa using k), if_pos ((pair_low ne).2 k)]; exact neg_mem (one_mem V.G)
  obtain ⟨-, -, u, eu⟩ := sg.place
  have ev : vectorOf log v.P p c o.me = some (y.padded c.loads c.i p) := by
    have := hw c.i (e1 ▸ ci) (e1 ▸ sd)
    rw [← e1] at this
    simp only [vectorOf, if_neg np, hr]
    rw [show c.load.bytes = c.loads[c.i]!.bytes from rfl, this, Member.vector]
    simp only [show c.loads[c.i]! = c.load from rfl, s2, sd, if_true, cy, s1, F.plan.2.1, Bool.false_eq_true, false_and, if_false,
      show c.load.word = none from eu ▸ (SeedEngineFirm.Proof.Message.single_batch nl (no_bare F p) F.plan.2.1).2.1, Option.elim_none, e3, e]
    exact TM.reads hm
  refine ⟨_, ev, ?_⟩
  have en (e) : entries v.P c.load e = [] := by simp [entries, cy]
  have m := V.inside aM (fun j hj => let ⟨_, a⟩ := all j hj; ⟨_, add_mem a (pads j hj)⟩) i hp.2.1
  have := V.same m (add_mem ht (pads i hp.2.1))
  simp only [en, List.not_mem_nil, false_imp_iff, implies_true, true_and, if_neg np, e]
  dsimp only at this
  rw [add_comm t] at this
  simp only [siteOf, hr, Nat.add_sub_cancel]
  exact this
theorem seen_at {Q : Prop} (L : Laws C v.P I) (F : Facts v.toSeen len) (hr : FirmRing (firmBits v.P) ring) (hc : classOf ring = C.cls)
    (k : ∀ (S : Type) [CommRing S] (V : Sight C v.P ring S), (LaneRing ring ∨ (∃ n, ring = .Z n) → ∃ B : Bundled C v.P ring S, B.toSight = V) → Q) : Q :=
  seen L F.plan.2.2.2.2.2 (SeedEngineFirm.Proof.Safe.batch_of F.plan.2.2.2.2.2 F.plan.2.1).alone.2.2.2 hr hc k
/-- At a place of whole values with pads, the message holds the part of the sender. -/
theorem plain_whole (L : Laws C v.P I) (F : Facts v.toSeen len) (h : Sends (step v.P p) o.me → Posted v.toSeen o log y)
    (hr : (step v.P p).round.val = y.done + 1) (hp : Padded v.P p i) (pk : (step v.P p).packed = none) (e : (step v.P p).ring = C.whole) :
    Sent C v o log p i (C.lane C.whole (y.part p) i) := by
  have w : IsWhole C.whole := by cases L.known <;> trivial
  refine seen_at L F (e ▸ F.rings p hp.1) rfl fun S _ V _ => plain_sent V F hr hp pk e fun sd => ⟨h sd, ?_, fun j _ => V.total w _⟩
  exact V.inside (Lane.at_has (e ▸ (posted_told F (h sd) hr hp pk sd).has F.plan.1.toFramed.degree)) (fun j _ => V.total w _) i hp.2.1

end Refine.SeedEngineFirm.Dispute
