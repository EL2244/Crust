import Refine.FrazilRobust.Proof.Safe.Served.Base
import Refine.FrazilRobust.Proof.Safe.Plans.Facts
import Refine.FrazilRobust.Proof.Batch
import Refine.FrazilRobust.Proof.Items.Source
import Refine.SeedEngineFirm.Statement.Disputes
import Refine.SeedEngine.Proof.Plan.Facts
import Refine.SeedEngine.Proof.Plan.Vecs
/-! # The replies of a batch, and what a search reads of its given wires -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open seed_engine.store (Data)
open Refine.SeedEngineFirm.Dispute (At atOf ReadOk IsOuter Seen)
variable {t : Terms} {s : items.Source} {L : Layout} {G : Plan} {d : alloc.vec.Vec Data} {x : ℕ → Batch.Vec} {u : Usize} {c : ℕ}

/-! ## Replies -/
section
variable (S : Shows G d.val x)
include S
theorem wide_of {n} (h : IsShown G u.val (.Z n) c) (k : (x u.val).There) :
    u.val < d.val.length ∧ Frazil.Sized c (2 ^ n.val) ((heardIn d).wide u.val) := by
  have lt : u.val < d.val.length := S.1 ▸ h.1
  have v := (S.2 u.val lt).resolve_right fun k => h.2.2.2 k.1
  rw [h.2.1, h.2.2.1] at v
  obtain ⟨a, k, e, -, ⟨-, -, -, ek⟩, l, under⟩ := v.z k
  obtain rfl := ek rfl
  simp only [heardIn, word_self, Batch.numbers, List.getElem?_eq_getElem lt, e]
  exact ⟨lt, by omega, under⟩
theorem bits_of (h : IsShown G u.val .Bit c) (k : (x u.val).There) : u.val < d.val.length ∧ c ≤ 64 * ((heardIn d).bits u.val).length := by
  have lt : u.val < d.val.length := S.1 ▸ h.1
  have v := (S.2 u.val lt).resolve_right fun k => h.2.2.2 k.1
  rw [h.2.1, h.2.2.1] at v
  obtain ⟨a, e, -, l, -⟩ := v.bit k
  simp only [heardIn, word_self, Batch.packedBits, List.getElem?_eq_getElem lt, e]
  exact ⟨lt, by omega⟩
theorem lifted_of {l} (h : OnPlan G c l) (k : ∀ u ∈ l.square.toList ++ l.kept.toList, (x u.val).There) : Lifted d.val.length (heardIn d) c l :=
  let ⟨⟨_, _, a⟩, b⟩ := h
  ⟨fun u m => (wide_of S (a u m) (k u (by simp [show l.square = some u from m]))).imp_right (·.1),
    fun u m => bits_of S (b u m) (k u (by simp [show l.kept = some u from m]))⟩
variable (B : BatchPlan t s L G) (all : ∀ u < G.publics.val.length, (x u).There)
include B all
theorem replied_of : Replied s L d.val.length (heardIn d) ∧ ∀ y, (toldOf (heardIn d) s L y).1 < 2 ^ 22 := by
  have lift {c l} (h : OnPlan G c l) : Lifted d.val.length (heardIn d) c l := lifted_of S h fun u m => all _ (by
    obtain ⟨⟨_, _, a⟩, b⟩ := h
    rcases List.mem_append.1 m with m | m
    exacts [(a u (by simpa using m)).1, (b u (by simpa using m)).1])
  refine ⟨⟨fun k hk a ha l m => lift (B.lifts k hk a ha l m), fun l m => ?_⟩, fun y => ?_⟩
  · obtain ⟨-, a, b, e⟩ := B.kits l m
    exact ⟨(wide_of S a (all _ a.1)).imp_right (·.1), fun z k => lift (b z k), fun u k => bits_of S (e u k) (all _ (e u k).1)⟩
  · unfold toldOf
    cases e : L.kits.val[slotOf s y]? with
    | none => simp [e]
    | some l =>
      have a := (B.kits (l, _) (List.mem_zipIdx_iff_getElem?.2 e)).2.1
      simp only [e, Option.elim_some]
      refine (Nat.mod_le ..).trans_lt ?_
      rw [List.getElem!_eq_getElem?_getD]
      cases q : (nats ((heardIn d).wide l.shown.val))[y / s.slots.val]? with
      | none => simp
      | some z => obtain ⟨b, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? q); exact (wide_of S a (all _ a.1)).2.2 b m
end

/-! ## Given wires -/
/-- What lane i of wire w reads. -/
def readsOf (A : dead.Aid) (w i : ℕ) : List (At × ℕ) × ℕ := let c := cutOf A (word w) (word i); (c.1.map fun a => (atOf a.1, a.2), c.2)
variable {g : Group} (B : BatchPlan t s L G) (sh : Shaped s L) (hp : Robust g.profile) (hs : IsSource g s) {n h} (R : Replied s L n h) {A : dead.Aid}
  (a : IsAid h s L A)
include B sh hp hs R a
theorem aid_facts : A.slots.val ≤ 9 ∧ A.covered.val.length ≤ 9 ∧ ∀ x ∈ A.covered.val, x.2.val.length = 37 ∧ ∃ c ≤ 512, IsWire G x.1.val (.Z 22#usize) c ∧
    ∀ y ∈ x.2.val, y.2.val.length = c ∧ ∃ k, IsWire G y.1.val (.Z k) c := by
  have sl := IsSource.slots hs hp
  have := Robust.numbers hp
  have len : A.covered.val.length = L.kits.val.length := by simpa using congrArg List.length a.2
  refine ⟨by rw [a.1]; omega, by rw [len, sh.slots.2]; omega, fun x m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have e := List.getElem_of_eq a.2 (i := i) (by simpa using hi)
  simp only [List.getElem_map, Prod.mk.injEq] at e
  have mem : (L.kits.val[i]'(len ▸ hi), i) ∈ L.kits.val.zipIdx := List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _)
  obtain ⟨b1, -, b2, -⟩ := B.kits _ mem
  obtain ⟨c1, c2, -⟩ := sh.kits _ (List.getElem_mem (len ▸ hi))
  refine ⟨by simpa [weighedLifts, c1, c2] using congrArg List.length e.2, _, ?_, e.1 ▸ b1.1, fun y k => ?_⟩
  · have := hs.body.1.2.1
    exact (Nat.div_le_iff_le_mul_add_pred sl.1).2 (by omega)
  · obtain ⟨z, mz, q⟩ := List.mem_map.1 (e.2 ▸ List.mem_map_of_mem k)
    obtain ⟨q1, q2⟩ := Prod.mk.inj q
    have : z.1 ∈ L.kits.val[i].circle.val ++ L.kits.val[i].low.val := by
      rcases List.mem_append.1 mz with k | k <;> obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 k <;> simp
    obtain ⟨⟨k, w, -⟩, -⟩ := b2 _ this
    exact ⟨by rw [← (R.kits _ mem).1.2]; simpa using (congrArg List.length q2).symm, k, q1 ▸ w⟩
theorem outer_of (W : Words64) {b : Seen} (e : b.P = G) (r : b.reads = readsOf A) : IsOuter dead.Aid.Insts.Seed_engineFirmDisputeOuter A b ∧
    ∀ w < G.own_wires.val, ∀ i < (node G w).count.val, (node G w).op = .Given → ¬ IsWhole (node G w).ring →
      (b.reads w i).1.length < cap ∧ ∀ a ∈ (.carried 0, (b.reads w i).2) :: (b.reads w i).1, ReadOk G (node G w).ring a := by
  obtain ⟨a1, a2, a3⟩ := aid_facts B sh hp hs R a
  have F := B.ok.1.toFramed
  have inside {w i} (hi : i < (node G w).count.val) : w < G.nodes.val.length ∧ i < 2 ^ 32 := by
    have lt : w < G.nodes.val.length := by
      by_contra c
      rw [node, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 c)] at hi
      exact Nat.not_lt_zero _ hi
    exact ⟨lt, hi.trans (F.nodes w lt).2.2.1⟩
  subst e
  rw [IsOuter, r]
  refine ⟨fun w i _ hi _ _ => spec_mono (cuts_holds W A w i (by omega) (inside hi).2 (by omega) fun x m => ?_).1 ?_, fun w _ i hi _ _ => ?_⟩
  · obtain ⟨l, c, -, q, k⟩ := a3 x m
    exact ⟨by omega, fun e y my => by rw [(k y my).1, ← q.2.2, e]; exact hi⟩
  · rintro ⟨l, c⟩ q
    rw [readsOf, word_self, word_self, ← show _ = cutOf A w i from q]
    simp [Function.comp_def]
  obtain ⟨lt, i32⟩ := inside hi
  have ew : (word w).val = w := word_val (lt.trans F.lengths.1)
  have ei : (word i).val = i := word_val i32
  have here : ∀ x ∈ A.covered.val.zipIdx.filter fun x => x.1.1 = word w ∧ x.1.2.val ≠ [], x.1.2.val.length = 37 ∧ x.2 < 9 ∧ i < 512 ∧
      classOf (node b.P w).ring = 3 ∧ ∀ y ∈ x.1.2.val, ∃ k, IsWire b.P y.1.val (.Z k) (node b.P w).count.val := fun x m => by
    obtain ⟨m, q⟩ := List.mem_filter.1 m
    have m := List.mem_zipIdx_iff_getElem?.1 m
    obtain ⟨l, c, c5, z, k⟩ := a3 _ (List.mem_of_getElem? m)
    rw [(of_decide_eq_true q).1, ew] at z
    exact ⟨l, (List.getElem?_eq_some_iff.1 m).1.trans_le a2, by rw [z.2.2] at hi; omega, by rw [z.2.1]; rfl, fun y my => z.2.2 ▸ (k y my).2⟩
  unfold readsOf cutOf
  dsimp only
  have nine : (A.covered.val.zipIdx.filter fun x => x.1.1 = word w ∧ x.1.2.val ≠ []).length ≤ 9 := (List.length_filter_le ..).trans (by simpa)
  generalize A.covered.val.zipIdx.filter _ = H at here nine ⊢
  have cls : 0 < [2, q, 1021, 2 ^ 32].getD (classOf (node b.P w).ring) 0 := by
    have := B.rings _ (List.getElem_mem lt)
    rw [Batch.Proof.node_eq lt] at this
    rcases this with k | k | ⟨_, k⟩ | k <;> simp [k, classOf]
  refine ⟨?_, fun a m => ?_⟩
  · rw [List.length_map, List.length_flatMap]
    refine (List.sum_le_card_nsmul _ 38 fun n m => ?_).trans_lt (by simp [cap]; omega)
    obtain ⟨x, k, rfl⟩ := List.mem_map.1 m
    simp [(here x k).1]
  rcases List.mem_cons.1 m with rfl | m
  · refine ⟨?_, by simp [cap]⟩
    cases H with
    | nil => simpa using cls
    | cons x H => rw [(here x (by simp)).2.2.2.1]; exact Nat.mod_lt _ (by norm_num)
  obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
  obtain ⟨x, k, m⟩ := List.mem_flatMap.1 mz
  obtain ⟨-, h1, h2, h3, h4⟩ := here x k
  rw [ReadOk, h3]
  rcases List.mem_append.1 m with m | m
  · obtain ⟨y, my, rfl⟩ := List.mem_map.1 m
    obtain ⟨_, z⟩ := h4 y my
    exact ⟨Nat.mod_lt _ (by norm_num), z.1, by rw [z.2.2, ei]; exact hi, by rw [z.2.1]; rfl⟩
  · obtain rfl := List.mem_singleton.1 m
    have : A.slots.val * i + x.2 < 2 ^ 32 := by nlinarith
    exact ⟨by simp, show (word _).val < _ by rwa [ei, word_val this]⟩

end Refine.FrazilRobust.Proof.Served
