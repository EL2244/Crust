import Rime.Correctness.Proof.Steps
import Rime.Witness.Honest.KeyAll
/-! # A key generation that ends leaves the parties in agreement

The values of a run follow the proof of Ceremony. Here the signatures are those that the run made, and each step is read
backwards from its success. -/
open Rime.Model Rime.Witness.Controls
noncomputable section
namespace Rime.Correctness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live Rime.Witness.Controls Rime.Control
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff path_bind_iff path_map_iff)
open Rime.Witness.Honest (must known drawn ceremony Made Agreed)
attribute [local irreducible] keyCheck gaussianSample
/-- A table, a description, the seeds, the fresh bytes and the pieces of one run. -/
structure Rite (ρ : Row) (W : World ρ.n) where
  (g : (z : Ora (signer ρ W)) → z.Ans) (p : Description (setting ρ W)) (seed r : Fin ρ.n → Key) (N : PieceSet (setting ρ W) → Fin 64 × Pair)
variable {ρ : Row} {W : World ρ.n}
namespace Rite
variable (d : Rite ρ W) (i j : Party (setting ρ W))
def pid : Dig := d.g (.h (.description d.p))
def run : Dig := d.g (.h (.run (d.seed i) d.pid (d.r i)))
def rs : Dig := d.g (.h (.draw (d.run i) d.pid .role))
def coin : Key := d.g (.h (.dealDraw (d.rs i) .coin))
def root : Key := d.g (.h (.dealDraw (d.rs i) .root))
def sp (C : PieceSet (setting ρ W)) : Key := d.g (.h (.dealDraw (d.rs i) (.seed C)))
def pay : List Key := (Rime.sent i j).map (d.sp i)
def e₁ : FirstEntry := ⟨d.g (.h (.draw (d.run i) d.pid .nonce)), d.g (.h (.coin d.pid i (d.coin i))),
  (above i).map fun j => d.g (.h (.dealDigest d.pid i j (d.pay i j)))⟩
def vw₁ : Dig := viewAt d.g d.pid 1 fun j => .one (d.e₁ j)
def kem : Dig := d.g (.h (.draw (d.run i) d.vw₁ .kem))
def m₂ : SecondEntry (setting ρ W) := ⟨(W.kem.gen (d.kem i)).1, d.coin i⟩
def e₂ (s : Party (setting ρ W) → W.identity.Sig) : SecondEntry (setting ρ W) × W.identity.Sig := (d.m₂ i, s i)
def vw₂ : Dig := viewAt d.g d.vw₁ 2 fun j => .two (d.m₂ j)
def toss : Key × Dig := d.g (.h (.rho d.vw₁ d.coin))
def A : Mat := d.g (.a d.toss.1)
def enc : W.kem.CT × Key := W.kem.enc (d.m₂ j).ek (d.g (.h (.draw (d.run i) d.vw₂ (.m (number j) (d.m₂ j).ek))))
def ps : Dig := d.g (.h (.pair (d.enc i j).2 d.vw₂ (number i) (number j) (d.enc i j).1))
def hidden : List Key := hide (d.pay i j) (d.g (.h (.pad (d.ps i j))))
def give : Dig := d.g (.h (.give (d.ps i j)))
def out : Parcel (setting ρ W) × Dig × Dig := (((d.enc i j).1, d.hidden i j), d.g (.h (.tag (d.ps i j) (d.hidden i j))), d.give i j)
def op : Seed := d.g (.h (.dealDraw (d.rs i) (.opening d.vw₂)))
def cover : Dig × (Fin (dealtBy i).length → Wide) := d.g (.h (.image d.vw₂ i (d.op i)))
def own : Key × Key := d.g (.h (.rootKey (d.root i)))
def im (C : PieceSet (setting ρ W)) : Vec 6 Fq := Common.image d.A (d.N C).2
def e₃ : ThirdEntry (setting ρ W) := ⟨(above i).map fun j => (d.out i j).2.1, idAt d.g (d.own i).1 d.toss.2 i i,
  (above i).map fun j => idAt d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j, none, if dealtBy i = [] then none else
    some ((d.cover i).1, List.zipWith Wide.xor ((dealtBy i).map fun C => Wide.of (d.im C)) (List.ofFn (d.cover i).2))⟩
def upper : Dig := (((above i).map (d.out i))[(above i).idxOf j]?.map (·.2.2)).getD 0
def a₁ : Rime.Run (setting ρ W) := .one (d.run i) (d.rs i) (d.e₁ i)
def a₂ (s : Party (setting ρ W) → W.identity.Sig) : Rime.Run (setting ρ W) := .two (d.run i) (d.rs i) d.vw₁ d.e₁ (d.e₂ i s)
def a₃ : Rime.Run (setting ρ W) := .three (d.run i) (d.rs i) d.vw₁ d.vw₂ d.e₁ d.toss.1 d.toss.2 (d.upper i) (d.e₃ i)
def Opens : Prop := ∀ i j, j < i → W.kem.dec (W.kem.gen (d.kem i)).2 (d.enc j i).1 = (d.enc j i).2
def Drawn : Prop := ∀ C j, dealer C = some j → Live.val d.g (piece (d.sp j C) d.toss.2 C) = some (d.N C)
theorem val_pay : Live.val d.g (dealSeeds (d.rs i) i j) = some (d.pay i j) := val_mapM _ _ _ _ fun _ _ => rfl
theorem lead_led {C : PieceSet (setting ρ W)} {i} (h : C ∈ dealtBy i) : dealer C = some i := by simpa using (List.mem_filter.1 h).2
theorem deal_eq {j k : Party (setting ρ W)} (h : j < k) : (d.e₁ j).deal j k = some (d.g (.h (.dealDigest d.pid j k (d.pay j k)))) :=
  map_idx (mem_above.2 h) _
theorem val_one (x) {y} (h : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₁ i) (.one d.e₁)) = some y) :
    ∃ s, y = (.two (d.e₂ i fun _ => s), some (d.a₂ i fun _ => s)) := by
  simp only [a₁, Model.round, val_bind, val_H, Option.bind_some, val_test, val_ite, val_all, val_viewAt, val_pure] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨s, (Option.some.inj h).symm⟩
  · obtain ⟨s, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨s, (Option.some.inj h).symm⟩
theorem val_two (n : d.Drawn) (e s) {y} (h : Live.val d.g (Model.round ⟨false, e⟩ d.p (d.seed i) i (d.a₂ i s) (.two (d.e₂ · s))) = some y) :
    y = (.three (d.e₃ i) ((above i).map fun j => (d.out i j).1), some (d.a₃ i)) := by
  simp only [a₂, Model.round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, val_expand] at h
  iterate 4 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  refine Option.some.inj (h.symm.trans ?_)
  rw [val_mapM d.g (dealtBy i) _ d.N fun C hC => by rw [val_bind, val_H]; exact n C i (lead_led hC), Option.bind_some,
    val_mapM d.g (above i) _ (d.out i) fun j _ => by
      simp only [val_bind, val_H, Option.bind_some, val_pay, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure]; rfl,
    Option.bind_some, val_mapM d.g _ _ (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2))) d.toss.2 i y.1) fun _ _ => rfl, Option.bind_some]
  have z : ((above i).zip ((above i).map (d.out i))).map (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2))) d.toss.2 i y.1) =
      (above i).map fun j => idAt d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]; rfl
  rw [z, a₃, e₃]
  by_cases h : dealtBy i = []
  · simp only [if_pos h, val_bind, val_pure, Option.bind_some, val_idAt, List.map_map]; rfl
  · simp only [if_neg h, val_bind, val_H, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure, Option.bind_some, val_idAt,
      List.map_map]; rfl
def parcel : Parcel (setting ρ W) := ((above j).map fun k => (d.out j k).1)[(above j).idxOf i]?.getD ((W.kem.enc (d.m₂ j).ek 0).1, [])
def taken : List (List Key × Dig) := (Rime.below i).map fun j => (d.pay j i, d.give j i)
def e₄ : Option Seed := if dealtBy i = [] then none else some (d.op i)
def vw₃ : Dig := viewAt d.g d.vw₂ 3 fun j => .three (d.e₃ j)
def kept : Dig := ((d.taken i)[j.val]?.map (·.2)).getD (d.upper i j)
def got : List Key := ((d.taken i)[j.val]?.map (·.1)).getD []
def a₄ : Rime.Run (setting ρ W) := .four (d.run i) (d.rs i) d.vw₂ d.vw₃ d.toss.1 d.toss.2 d.e₃ (d.kept i) (d.got i) (d.e₄ i)
def keyAt (y : Dig) : Key := d.g (.h (.pairKey y))
def key : Key := d.keyAt (if j < i then d.give j i else d.give i j)
def pub : Public (setting ρ W) := ⟨d.toss.1, d.toss.2, fun j => ((d.e₃ j).rootId, (d.e₃ j).pairIds, (d.e₃ j).sessionKey), d.im⟩
def vw₄ : Dig := viewAt d.g d.vw₃ 4 fun j => .four (d.e₄ j)
def gid : Dig := d.g (.h (.group d.pid d.vw₄ (d.g (.h (.publicValues d.pub)))))
def seedOf (C : PieceSet (setting ρ W)) : Key := (dealer C).elim 0 (d.sp · C)
def secret : List Key := d.root i :: (others i).map (d.key i) ++ (held i).map d.seedOf
def mac : Dig := d.g (.h (.mac (d.seed i) d.gid (number i) (flat (d.secret i))))
def box : Box := (xorBytes (flat (d.secret i)) (B.bytes (d.g (.h (.box (d.seed i) (d.mac i))))), d.mac i)
def record (s : Party (setting ρ W) → W.identity.Sig) : RecoveryData (setting ρ W) := ⟨d.vw₄, d.pub, fun i => (d.box i, s i)⟩
def group : Group (setting ρ W) := ⟨d.gid, d.toss.1, d.A, d.im, fun j => (d.e₃ j).sessionKey⟩
def share : Held (setting ρ W) := ⟨⟨i, (d.own i).2, fun C => (((held i).map d.N)[(held i).idxOf C]?.map (·.2)).getD 0⟩, (d.own i).1,
  fun j => if True ∧ j ≠ i then (d.secret i).getD (1 + (others i).idxOf j) 0 else 0⟩
def Checked : Prop := ∀ i (S : SignerSet (setting ρ W)), i ∈ S.1 → (setting ρ W).check i S.1 (shareOf (fun C => (d.N C).2) i S)
theorem pay_le : (d.pay i j).length ≤ (setting ρ W).width := (List.length_map _).trans_le (sent_le i j)
theorem shaped : (d.e₃ j).tags.length = (above j).length ∧ Rime.Listed j (d.e₃ j).pairIds (d.e₃ j).sessionKey ∧
    (d.e₃ j).images.map (·.2.length) = if dealtBy j = [] then none else some (dealtBy j).length := by
  refine ⟨List.length_map _, ⟨List.length_map _, by simp [e₃]⟩, ?_⟩
  unfold e₃; split <;> simp
variable {i j}
theorem parcel_eq (h : j < i) : d.parcel i j = (d.out j i).1 := by rw [parcel, map_idx (mem_above.2 h)]; rfl
theorem got_eq (h : j < i) : d.got i j = d.pay j i := by simp [got, taken, below_get h]
theorem kept_eq (h : j ≠ i) : d.keyAt (d.kept i j) = d.key i j := by
  refine congrArg d.keyAt ?_
  unfold kept taken; split
  · next l => simp [below_get l]
  · next l =>
    have a : i < j := lt_of_le_of_ne (not_lt.1 l) h.symm
    have n : (Rime.below i)[j.val]? = none := by
      by_contra c
      obtain ⟨k, e⟩ := Option.ne_none_iff_exists'.1 c
      have m := mem_below.1 (List.mem_of_getElem? e)
      have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 ((List.nodup_finRange _).filter _)).1 (e.trans (below_get m).symm)
      exact absurd (m.trans a) (by rw [Fin.lt_def, this]; exact lt_irrefl _)
    rw [List.getElem?_map, n, upper, map_idx (mem_above.2 a)]; rfl
theorem key_symm (h : j ≠ i) : d.key i j = d.key j i := by
  unfold key
  rcases lt_or_gt_of_ne h with l | l
  · rw [if_pos l, if_neg l.not_gt]
  · rw [if_neg l.not_gt, if_pos l]
theorem share_key (h : j ≠ i) : (d.share i).pairKeys j = d.key i j :=
  (if_pos ⟨trivial, h⟩).trans (secret_pair i j (mem_others.2 h) ..)
theorem share_piece {C : PieceSet (setting ρ W)} (h : i ∉ C.1) : (d.share i).E C = (d.N C).2 := by
  simp only [share, map_idx (mem_held.2 h)]; rfl
variable (i)
theorem val_three (opens : d.Opens) (x) : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₃ i) (.three d.e₃ (d.parcel i))) = some (.four (d.e₄ i), some (d.a₄ i)) := by
  simp only [a₃, Model.round, val_bind, val_H, Option.bind_some, val_test, val_viewAt, val_pure]
  refine Witness.Controls.step ⟨trivial, fun j hj => ?_, d.shaped⟩ ?_
  · rw [d.parcel_eq (mem_below.1 hj)]; exact (hide_length (d.pay_le ..) _).trans (List.length_map _)
  rw [val_mapM d.g _ _ (fun j => (d.pay j i, d.give j i)) fun j hj => ?_, Option.bind_some, a₄, e₄]
  · by_cases h : dealtBy i = []
    · simp only [if_pos h, val_bind, val_pure, Option.bind_some]; rfl
    · simp only [if_neg h, val_bind, val_map, val_H, val_pure, Option.map_some, Option.bind_some]; rfl
  have l := mem_below.1 hj
  have o : W.kem.dec (W.kem.gen (d.g (.h (.draw (d.run i) d.vw₁ .kem)))).2 (d.out j i).1.1 = (d.enc j i).2 := opens i j l
  rw [d.parcel_eq l, o]
  simp only [val_bind, val_H, Option.bind_some, val_test, val_pure]
  refine Witness.Controls.step (map_idx (mem_above.2 l) _) (Witness.Controls.step ?_ ?_)
  · exact (d.deal_eq l).trans (congrArg (fun y => some (d.g (.h (.dealDigest d.pid j i y)))) (hide_hide (d.pay_le j i) _).symm)
  · exact congrArg (fun y => some (y, d.give j i)) (hide_hide (d.pay_le j i) _)
theorem secret_length : (flat (d.secret i)).length = 32 * secretLength i := by
  rw [flat_length]; simp only [secret, secretLength, List.cons_append, List.length_cons, List.length_append, List.length_map,
    length_others, if_true]; omega
theorem secret_fits : (flat (d.secret i)).length ≤ 32 * (setting ρ W).width := d.secret_length i ▸ Nat.mul_le_mul_left _ (secret_le _)
variable (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n) (n : d.Drawn) (c : d.Checked)
include t n c
theorem val_load : Live.val d.g (load d.pub i (d.secret i)) = some (d.share i) := by
  have s₀ : (d.secret i).getD 0 0 = d.root i := rfl
  have s₁ := fun j hj => secret_pair i j hj (d.root i) (d.key i) ((held i).map d.seedOf)
  have s₂ (C) (h : C ∈ held i) : (d.secret i).getD (1 + (ρ.n - 1) + (held i).idxOf C) 0 = d.seedOf C := by
    have e : ((others i).map (d.key i)).length = ρ.n - 1 := by rw [List.length_map]; exact length_others i
    rw [secret, show 1 + (ρ.n - 1) + (held i).idxOf C = (ρ.n - 1 + (held i).idxOf C) + 1 by omega, List.cons_append, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), e, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, map_idx h]; rfl
  simp only [load, val_bind, val_H, val_expand, Option.bind_some, val_test, val_idAt, if_true, val_all, val_pure]
  refine Witness.Controls.step ⟨rfl, fun n => (n trivial).elim⟩ (Witness.Controls.step (fun j hj => if_pos ?_) ?_)
  · have ne := mem_others.1 hj
    rw [if_pos ⟨trivial, ne⟩]; erw [s₁ j hj]
    rcases lt_or_gt_of_ne ne with l | l
    · rw [min_eq_right l.le, max_eq_left l.le]
      refine (map_idx (mem_above.2 l) _).trans ?_
      rw [key, if_pos l, idAt, idAt, pairNumber, pairNumber, min_comm, max_comm]; rfl
    · rw [min_eq_left l.le, max_eq_right l.le]
      refine (map_idx (mem_above.2 l) _).trans ?_
      rw [key, if_neg l.not_gt]; rfl
  rw [val_mapM d.g (held i) _ d.N fun C hC => by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    rw [s₂ C hC, seedOf, hj]; exact n C j hj, Option.bind_some]
  refine Witness.Controls.step (fun C hC => congrArg (Common.image d.A) (d.share_piece (mem_held.1 hC))) (Witness.Controls.step (fun S hS => ?_) rfl)
  refine (congrArg _ ?_).trans (c i S hS)
  refine sum_congr rfl fun C _ => ?_
  by_cases h : i ∈ C.1
  · simp [h]
  · exact congrArg (fun y => _ • scaled y) (d.share_piece h)
omit n c in
theorem four_eq (e) : Live.val d.g (Model.round ⟨false, e⟩ d.p (d.seed i) i (d.a₄ i) (.four d.e₄)) =
    (Live.val d.g (load d.pub i (d.secret i))).bind fun _ => (Live.val d.g (Model.identitySign (d.seed i) "certify" (d.g (.h (.certify d.gid (number i) (d.box i)))) (d.g (.h (.draw (d.run i) d.vw₄ .sig))))).bind
      fun s => some (.certification d.vw₄ d.pub (d.box i, s), none) := by
  let pads (j : Party (setting ρ W)) : List Wide := if dealtBy j = [] then [] else List.ofFn (d.cover j).2
  have img (C : PieceSet (setting ρ W)) : (do
      let j ← dealer C; let k := (dealtBy j).idxOf C
      Wide.read (Wide.xor (← (← (d.e₃ j).images).2[k]?) (← (← ((parties (setting ρ W)).map pads)[j.val]?)[k]?))) = some (d.im C) := by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    have m := mem_led hj
    have l := List.idxOf_lt_length_of_mem m
    have q : ((parties (setting ρ W)).map pads)[j.val]? = some (pads j) := by rw [List.getElem?_map]; simp [parties]
    simp only [hj, Option.bind_eq_bind, Option.bind_some, q]
    simp [e₃, List.ne_nil_of_mem m, pads, l, wide_xor_xor, read_of]
  simp only [a₄, Model.round, val_bind, val_H, val_test, val_viewAt, Option.bind_some, val_pure]
  rw [if_pos ⟨trivial, fun j => by rw [e₄]; split <;> simp [*]⟩, Option.bind_some, val_mapM d.g _ _ pads fun j _ => by
    rw [e₄]; unfold pads; split
    · rfl
    · next h =>
      simp only [Option.elim_some, val_bind, val_H, Option.bind_some, val_test, e₃, if_neg h, Option.map_some, val_pure]
      exact Witness.Controls.step rfl rfl]
  have himg := funext fun C => congrArg (Option.getD · 0) (img C)
  beta_reduce at himg
  rw [Option.bind_some, himg]
  simp only [Option.bind_some, img, Option.isSome_some, implies_true, if_true, Option.getD_some]
  rw [val_mapM d.g (others i) _ (d.key i) fun j hj => by exact congrArg some (d.kept_eq (mem_others.1 hj)), Option.bind_some,
    val_mapM d.g (held _) _ d.seedOf fun C hC => ?_, Option.bind_some]
  · erw [Witness.Controls.val_unbox d.g (d.seed i) d.gid _ (d.secret_fits i), Option.bind_some, keys_flat, val_discard]
    cases q : Live.val d.g (load d.pub i (d.secret i)) <;> erw [q]
    exacts [rfl, Witness.Controls.step nofun rfl]
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  simp only [hj, seedOf, Option.elim_some]
  split
  · next e => subst e; rfl
  · next ne =>
    have out := mem_held.1 hC
    have l : j < i := by
      obtain ⟨-, k, hk, e', f⟩ := List.find?_eq_some_iff_getElem.1 hj
      have : k = j.val := by simpa using congrArg Fin.val e'
      by_contra q
      have := f i.val (this ▸ (lt_of_le_of_ne (not_lt.1 q) (Ne.symm ne) : i < j))
      simp [out] at this
    have m : C ∈ Rime.sent j i := List.mem_filter.2 ⟨mem_led hj, by simpa using out⟩
    rw [val_pure, d.got_eq l, pay, List.getD_eq_getElem?_getD, map_idx m]; rfl
theorem val_four (e) : Live.val d.g (Model.round ⟨false, e⟩ d.p (d.seed i) i (d.a₄ i) (.four d.e₄)) =
    (Live.val d.g (Model.identitySign (d.seed i) "certify" (d.g (.h (.certify d.gid (number i) (d.box i)))) (d.g (.h (.draw (d.run i) d.vw₄ .sig))))).bind
      fun s => some (.certification d.vw₄ d.pub (d.box i, s), none) := by
  rw [d.four_eq i t, d.val_load i t n c]; rfl
theorem val_recover (s) {y} (h : Live.val d.g (recover d.p (d.seed i) i (d.record s)) = some y) : y = (d.group, d.share i) := by
  rw [recover, val_bind] at h
  obtain ⟨g, k, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [check, val_bind, val_H, val_test, val_all, val_expand, val_pure, Option.bind_some] at k
  iterate 2 obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
  obtain rfl : d.group = g := Option.some.inj k
  refine Option.some.inj (h.symm.trans ?_)
  rw [val_bind]
  erw [Witness.Controls.val_unbox d.g (d.seed i) d.gid _ (d.secret_fits i), Option.bind_some, keys_flat, val_bind, d.val_load i t n c]
  rfl
omit t n c
def entry : Dig × Key := (d.g (.h (.round d.vw₁ 2 (number i) (d.g (.h (.entry (.two (d.m₂ i))))))), d.g (.h (.draw (d.run i) d.vw₁ .sig)))
def certified : Dig × Key := (d.g (.h (.certify d.gid (number i) (d.box i))), d.g (.h (.draw (d.run i) d.vw₄ .sig)))
def Signed (c : String) (m : Party (setting ρ W) → Dig × Key) (s : Party (setting ρ W) → W.identity.Sig) : Prop := ∀ i,
  Live.val d.g (Model.identitySign (d.seed i) c (m i).1 (m i).2) = some (s i) ∧ W.identity.verify (d.p.keys i) (context c) (m i).1.bytes (s i)
theorem val_verifies {c m} : Live.val d.g (verifies d.p d.seed c m) = some () ↔ ∃ s, d.Signed c m s := by
  simp only [verifies, val_all, val_bind, val_test, ite_eq_left_iff, reduceCtorEq, imp_false, not_not, Option.bind_eq_some_iff]
  exact ⟨fun h => by choose s a b using fun i => h i (List.mem_finRange i); exact ⟨s, fun i => ⟨a i, b i⟩⟩,
    fun ⟨s, h⟩ i _ => ⟨s i, (h i).1, (h i).2⟩⟩
theorem val_entered : Live.val d.g (entered i (d.a₁ i) d.vw₁) = some (d.entry i) := rfl
theorem one_eq (x) : Live.val d.g (Model.round x d.p (d.seed i) i (d.a₁ i) (.one d.e₁)) =
    (Live.val d.g (Model.identitySign (d.seed i) "round" (d.entry i).1 (d.entry i).2)).bind fun s =>
      some (.two (d.e₂ i fun _ => s), some (d.a₂ i fun _ => s)) := by
  simp only [a₁, Model.round, val_bind, val_H, Option.bind_some, val_test, val_ite, val_all, val_viewAt, val_pure]
  rw [if_pos ⟨trivial, fun j => List.length_map _⟩, Option.bind_some]
  split
  · rw [if_pos]; · rfl
    refine fun j _ => if_pos fun k hk => if_pos ((d.deal_eq (mem_above.1 (List.mem_of_mem_filter hk))).trans ?_)
    rw [pay, (by simpa using (List.mem_filter.1 hk).2 : Rime.sent j k = [])]; rfl
  · rfl
theorem two_checks (e s) {y} (h : Live.val d.g (Model.round ⟨false, e⟩ d.p (d.seed i) i (d.a₂ i s) (.two (d.e₂ · s))) = some y) :
    (∀ j, W.identity.verify (d.p.keys j) (context "round") (d.entry j).1.bytes (s j)) ∧ (∀ j, W.kem.valid (d.m₂ j).ek) ∧
      ∀ C ∈ dealtBy i, Live.val d.g (piece (d.sp i C) d.toss.2 C) ≠ none := by
  simp only [a₂, Model.round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, val_expand] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, u, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, v, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨fun j => (Option.ite_none_right_eq_some.1 ((Option.ite_none_right_eq_some.1 u).1 j (List.mem_finRange j))).1,
    (Option.ite_none_right_eq_some.1 v).1, fun C m q => ?_⟩
  rw [val_mapM_none _ _ _ C m (by rw [val_bind, val_H]; exact q)] at h
  cases h
theorem two_some (n : d.Drawn) (e) {s} (a : d.Signed "round" d.entry s) (b : ∀ j, W.kem.valid (d.m₂ j).ek) :
    Live.val d.g (Model.round ⟨false, e⟩ d.p (d.seed i) i (d.a₂ i s) (.two (d.e₂ · s))) =
      some (.three (d.e₃ i) ((above i).map fun j => (d.out i j).1), some (d.a₃ i)) := by
  simp only [a₂, Model.round, val_bind, val_H, Option.bind_some, val_test, val_all, val_viewAt, val_pure, if_true, val_expand, val_idAt]
  refine Witness.Controls.step (fun j _ => if_pos (a j).2) (Witness.Controls.step b (Witness.Controls.step (fun j _ => if_pos rfl) ?_))
  rw [val_mapM d.g (dealtBy i) _ d.N fun C hC => by rw [val_bind, val_H]; exact n C i (lead_led hC), Option.bind_some,
    val_mapM d.g (above i) _ (d.out i) fun j _ => by
      simp only [val_bind, val_H, Option.bind_some, val_pay, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure]; rfl,
    Option.bind_some, val_mapM d.g _ _ (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2))) d.toss.2 i y.1) fun _ _ => rfl, Option.bind_some]
  have z : ((above i).zip ((above i).map (d.out i))).map (fun y => idAt d.g (d.g (.h (.pairKey y.2.2.2))) d.toss.2 i y.1) =
      (above i).map fun j => idAt d.g (d.g (.h (.pairKey (d.give i j)))) d.toss.2 i j := by
    rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map, List.map_map]; rfl
  rw [z, a₃, e₃]
  by_cases h : dealtBy i = []
  · simp only [if_pos h, val_bind, val_pure, Option.bind_some, val_idAt, List.map_map]; rfl
  · simp only [if_neg h, val_bind, val_H, val_test, Bool.false_eq_true, false_imp_iff, if_true, val_pure, Option.bind_some, val_idAt,
      List.map_map]; rfl
theorem recover_checks (s) {y} (h : Live.val d.g (recover d.p (d.seed i) i (d.record s)) = some y) (j) :
    W.identity.verify (d.p.keys j) (context "certify") (d.certified j).1.bytes (s j) := by
  rw [recover, val_bind] at h
  obtain ⟨g, k, -⟩ := Option.bind_eq_some_iff.1 h
  simp only [check, val_bind, val_H, val_test, val_all, val_expand, val_pure, Option.bind_some] at k
  obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k
  obtain ⟨_, u, -⟩ := Option.bind_eq_some_iff.1 k
  exact (Option.ite_none_right_eq_some.1 ((Option.ite_none_right_eq_some.1 u).1 j (List.mem_finRange j))).1
include t
theorem seed_at (C) : Live.val d.g (do H (.dealDraw (d.rs (← need (dealer C))) (.seed C)) : Y (signer ρ W) Key) = some (d.seedOf C) := by
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  simp only [val_bind, val_need, hj, Rite.seedOf, Option.bind_some, val_H, Option.elim_some]; rfl
theorem val_sealed : Live.val d.g (sealed d.p (d.seed i) i d.rs (fun C => (d.N C).2) d.e₄ (some (d.a₄ i))) = some (d.certified i) := by
  simp only [a₄, sealed, val_bind, val_H, val_expand, val_viewAt, Option.bind_some, val_pure]
  rw [val_mapM d.g (others i) _ (d.key i) fun j hj => by exact congrArg some (d.kept_eq (mem_others.1 hj)), Option.bind_some,
    val_mapM d.g (held _) _ d.seedOf fun C _ => d.seed_at t C]
  rfl
include n
theorem load_checked {y} (h : Live.val d.g (load d.pub i (d.secret i)) = some y) (S : SignerSet (setting ρ W)) (hS : i ∈ S.1) :
    (setting ρ W).check i S.1 (shareOf (fun C => (d.N C).2) i S) := by
  have s₂ (C) (h : C ∈ held i) : (d.secret i).getD (1 + (ρ.n - 1) + (held i).idxOf C) 0 = d.seedOf C := by
    have e : ((others i).map (d.key i)).length = ρ.n - 1 := by rw [List.length_map]; exact length_others i
    rw [secret, show 1 + (ρ.n - 1) + (held i).idxOf C = (ρ.n - 1 + (held i).idxOf C) + 1 by omega, List.cons_append, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), e, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, map_idx h]; rfl
  simp only [load, val_bind, val_H, val_expand, Option.bind_some, val_test, val_idAt, if_true, val_all, val_pure] at h
  iterate 2 obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [val_mapM d.g (held i) _ d.N fun C hC => by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    rw [s₂ C hC, seedOf, hj]; exact n C j hj, Option.bind_some] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, e, -⟩ := Option.bind_eq_some_iff.1 h
  refine (congrArg _ ?_).trans ((Option.ite_none_right_eq_some.1 e).1 S hS)
  refine sum_congr rfl fun C _ => ?_
  by_cases h : i ∈ C.1
  · simp [h]
  · exact congrArg (fun y => _ • scaled y) (d.share_piece h).symm
include c
theorem recover_some {s} (a : d.Signed "certify" d.certified s) : Live.val d.g (recover d.p (d.seed i) i (d.record s)) = some (d.group, d.share i) := by
  have k : Live.val d.g (check d.p (d.record s)) = some d.group := by
    simp only [check, val_bind, val_H, val_test, val_all, val_expand, val_pure, Option.bind_some]
    exact Witness.Controls.step (fun j => ⟨(d.shaped j).2.1, (xorBytes_length (d.secret_fits j) _).trans (d.secret_length j)⟩)
      (Witness.Controls.step (fun j _ => if_pos (a j).2) rfl)
  rw [recover, val_bind, k, Option.bind_some, val_bind]
  erw [Witness.Controls.val_unbox d.g (d.seed i) d.gid _ (d.secret_fits i), Option.bind_some, keys_flat, val_bind, d.val_load i t n c]
  rfl
end Rite
theorem first_path (d : Rite ρ W) (i) {o} (c : Lifted.OneH.Live.Path d.g (round1 d.p (d.seed i) i).run o) :
    ∃ r, ∀ r' : Fin ρ.n → Key, r' i = r → o = some (.one (Rite.e₁ { d with r := r' } i), Rite.a₁ { d with r := r' } i) := by
  obtain ⟨r, -, c⟩ := c
  refine ⟨r, fun r' e => ?_⟩
  subst e
  let d' : Rite ρ W := { d with r := r' }
  have k : Live.val d.g ((above i).mapM fun j => do H (.dealDigest d'.pid i j (← dealSeeds (d'.rs i) i j))) = some (d'.e₁ i).deals :=
    val_mapM _ _ _ _ fun j _ => by rw [val_bind]; erw [d'.val_pay]; rfl
  have s : Sure (T := signer ρ W) ((above i).mapM fun j => do H (.dealDigest d'.pid i j (← dealSeeds (d'.rs i) i j))) :=
    Sure.mapM _ fun _ => Sure.bind (sure_payload _ _ _) fun _ => Sure.H _
  obtain ⟨u, c₁, c₂⟩ := path_bind_iff.1 (show Lifted.OneH.Live.Path d.g (OptionT.run ((above i).mapM fun j => do
    H (.dealDigest d'.pid i j (← dealSeeds (d'.rs i) i j))) >>= _) o from c)
  obtain rfl : u = _ := (path_sure s c₁).trans k
  exact Eq.symm c₂

/-! ## Reading a run backwards -/
variable {α β : Type} {τ : (z : Ora (signer ρ W)) → z.Ans}
theorem ok_bind {p : Witness.Honest.Run ρ W α} {f : α → Witness.Honest.Run ρ W β} {b} (h : May τ (p >>= f).run (.ok b)) :
    ∃ a, May τ p.run (.ok a) ∧ May τ (f a).run (.ok b) := by
  obtain ⟨_ | a, u, v⟩ := (may_bind (p := p.run)).1 h
  · cases may_pure.1 v
  · exact ⟨a, u, v⟩
theorem ok_each : ∀ {n : ℕ} {f : Fin n → Witness.Honest.Run ρ W α} {v}, May τ (each n f).run (.ok v) → ∀ i, May τ (f i).run (.ok (v i))
  | 0, _, _, _ => fun i => i.elim0
  | _ + 1, _, _, h => by
    obtain ⟨a, u, h⟩ := ok_bind h
    obtain ⟨b, v, h⟩ := ok_bind h
    cases may_pure.1 h
    exact Fin.cases u (ok_each v)
theorem ok_known {o : Option α} {a} (h : May τ (known o : Witness.Honest.Run ρ W α).run (.ok a)) : o = some a := by
  cases o <;> cases may_pure.1 h; rfl
theorem ok_must {b} {p : Y (signer ρ W) α} {a} (h : May τ (must b p).run (.ok a)) : May τ p.run (some a) := by
  obtain ⟨o, u, v⟩ := ok_bind h
  obtain ⟨o', u, e⟩ := may_bind.1 u
  cases may_pure.1 e
  cases o <;> cases may_pure.1 v
  exact u
theorem ok_sure {b} {p : Y (signer ρ W) α} {a} (s : Sure p) (h : May τ (must b p).run (.ok a)) : Live.val τ p = some a :=
  (path_sure s (path_iff.2 (ok_must h))).symm
theorem ok_turn {x p seed r v} {a : Fin ρ.n → Rime.Run (setting ρ W)} (h : May τ (Witness.Honest.turn x p seed (fun i => some (a i)) r).run (.ok v)) (i) :
    Live.val τ (Model.round x p (seed i) i (a i) (r i)) = some (v i) := by
  obtain ⟨_, u, h⟩ := ok_bind (ok_each h i)
  cases ok_known u
  exact ok_sure (Key.sure_round _ _ _ _ _ _) h

/-! ## Running forwards -/
theorem back {q : Witness.Honest.Run ρ W α} {f : α → Witness.Honest.Run ρ W β} {a b} (u : May τ q.run (.ok a))
    (v : May τ (f a).run (.ok b)) : May τ (q >>= f).run (.ok b) := (may_bind (p := q.run)).2 ⟨_, u, v⟩
theorem may_each : ∀ {n : ℕ} {f : Fin n → Witness.Honest.Run ρ W α} {v : Fin n → α}, (∀ i, May τ (f i).run (.ok (v i))) →
    May τ (each n f).run (.ok v)
  | 0, _, _, _ => may_pure.2 (congrArg _ (funext fun i => i.elim0))
  | _ + 1, _, v, h => back (h 0) (back (may_each fun i => h i.succ) (may_pure.2 (congrArg _ (Fin.cons_self_tail v).symm)))
theorem may_must {b} {q : Y (signer ρ W) α} {a} (s : Sure q) (e : Live.val τ q = some a) : May τ (must b q).run (.ok a) := by
  obtain ⟨o, run⟩ := (fixed τ q.run).support_nonempty
  obtain rfl : o = some a := (path_sure s (path_iff.2 run)).trans e
  exact (may_bind (p := (ExceptT.lift _ : Witness.Honest.Run ρ W _).run)).2 ⟨.ok (some a), may_bind.2 ⟨_, run, may_pure.2 rfl⟩, may_pure.2 rfl⟩
theorem sure_verifies (p seed c m) : Sure (verifies (W := W) p seed c m) :=
  Sure.all _ fun _ => (Key.sure_sign _ _ _ _).bind fun _ => Sure.test _
theorem sure_entered (i a vw) : Sure (entered (W := W) i a vw) :=
  (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => (Sure.H _).bind fun _ =>
    (Sure.H _).bind fun _ => Sure.pure _
attribute [local irreducible] Sure in
theorem sure_sealed (p seed i rs E e a) : Sure (sealed (W := W) p seed i rs E e a) := by
  unfold sealed; split
  repeat' first
    | exact Sure.H _ | exact Sure.expand _ | exact Sure.pure _ | exact Sure.failure | exact Sure.need _
    | exact sure_view .. | apply Sure.bind | apply Sure.mapM | intro _
theorem sure_drawn (rs sid) : Sure (drawn (W := W) rs sid) := Sure.bind (Sure.mapM _ fun _ => (Sure.need _).bind
  fun _ => (Sure.H _).bind fun _ => sure_piece _ _ _) fun _ => (Sure.test _).bind fun _ => Sure.pure _
theorem sure_only [Inhabited α] (w) {q : Y (signer ρ W) α} (s : Sure q) : Sure (only w q) := by
  cases w; exacts [Sure.pure _, s]
namespace Rite
variable (d : Rite ρ W)
/-- The step on the KEM. -/
def trial : Y (signer ρ W) Unit := do
  let vw₂ ← view d.vw₁ 2 fun j => .two (d.m₂ j)
  all (parties (setting ρ W)) fun i => all (below i) fun j => do
    let k := W.kem.gen (← H (.draw (d.run i) d.vw₁ .kem))
    let c := W.kem.enc k.1 (← H (.draw (d.run j) vw₂ (.m (number i) k.1)))
    test (W.kem.dec k.2 c.1 = c.2)
theorem sure_trial : Sure d.trial := (sure_view _ _ _).bind fun _ => Sure.all _ fun _ => Sure.all _ fun _ =>
  (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => Sure.test _
theorem opens_of (h : Live.val d.g d.trial = some ()) : d.Opens := fun i j l => by
  simp only [trial, val_bind, val_viewAt, Option.bind_some, val_all, val_H, val_test, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h
  exact h i (List.mem_finRange i) j (mem_below.2 l)
theorem val_view : Live.val d.g (do view (← H (.description d.p)) 1 fun j => .one (d.e₁ j) : Y (signer ρ W) Dig) = some d.vw₁ := by
  rw [val_bind]; exact val_viewAt ..
/-- The pieces N are those that the dealers' seeds give, where they give one. -/
def Read : Prop := ∀ C, d.N C = (Live.val d.g (piece (d.seedOf C) d.toss.2 C)).getD 0
variable (t : 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n)
include t
theorem one_piece (C) : Live.val d.g (do piece (← H (.dealDraw (d.rs (← need (dealer C))) (.seed C))) d.toss.2 C) =
    Live.val d.g (piece (d.seedOf C) d.toss.2 C) := by
  obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
  simp only [val_bind, val_need, hj, Rite.seedOf, Option.bind_some, val_H, Option.elim_some]; rfl
theorem val_drawn (n : d.Drawn) : Live.val d.g (drawn d.rs d.toss.2) = if d.Checked then some fun C => (d.N C).2 else none := by
  have eE : (fun C => (((pieceSets (setting ρ W)).map d.N)[(pieceSets _).idxOf C]?.map (·.2)).getD 0) = fun C => (d.N C).2 :=
    funext fun C => by rw [map_idx (mem_parts C)]; rfl
  rw [drawn, val_bind, val_mapM _ _ _ d.N fun C _ => (d.one_piece t C).trans (by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    rw [Rite.seedOf, hj]; exact n C j hj), Option.bind_some]
  simp only [eE, val_bind, val_test, val_pure, ite_bind]
  rfl
omit t in
theorem drawn_of (r : d.Read) (h : ∀ C, Live.val d.g (piece (d.seedOf C) d.toss.2 C) ≠ none) : d.Drawn := fun C j hj => by
  obtain ⟨y, q⟩ := Option.ne_none_iff_exists'.1 (h C)
  have := r C
  rw [q] at this
  rw [Rite.seedOf, hj] at q
  exact q.trans (congrArg some this.symm)
theorem named (r : d.Read) {E} (v : Live.val d.g (drawn d.rs d.toss.2) = some E) : d.Drawn ∧ d.Checked ∧ (fun C => (d.N C).2) = E := by
  have n := d.drawn_of r fun C q => by
    rw [drawn, val_bind, val_mapM_none _ _ _ C (mem_parts C) ((d.one_piece t C).trans q)] at v; cases v
  rw [d.val_drawn t n] at v
  exact ⟨n, (Option.ite_none_right_eq_some.1 v).imp_right Option.some.inj⟩
end Rite
/-- Each result of round 1 is that of a Rite. -/
theorem rite_of {p seed} {o₁ : Fin ρ.n → _} (u : May τ (each ρ.n fun i => must false (round1 p (seed i) i)).run (.ok o₁)) :
    ∃ r N, Rite.Read ⟨τ, p, seed, r, N⟩ ∧ o₁ = fun i => (.one (Rite.e₁ ⟨τ, p, seed, r, N⟩ i), Rite.a₁ ⟨τ, p, seed, r, N⟩ i) := by
  let d₀ : Rite ρ W := ⟨τ, p, seed, 0, 0⟩
  choose r k using fun i => first_path d₀ i (path_iff.2 (ok_must (ok_each u i)))
  let d₁ : Rite ρ W := { d₀ with r := r }
  exact ⟨r, fun C => (Live.val τ (piece (d₁.seedOf C) d₁.toss.2 C)).getD 0, fun _ => rfl, funext fun i => Option.some.inj (k i r rfl)⟩
theorem sized : ∀ ρ ∈ allowed, 1 ≤ ρ.t ∧ ρ.t ≤ ρ.n := by decide +kernel
theorem agrees : Agrees := by
  intro ρ hρ W g p seed m h
  have t := sized ρ hρ
  obtain ⟨o₁, u, h⟩ := ok_bind h
  obtain ⟨r, N, rd, rfl⟩ := rite_of u
  let d : Rite ρ W := ⟨g, p, seed, r, N⟩
  obtain ⟨e₁, u, h⟩ := ok_bind h
  obtain rfl : d.e₁ = e₁ := funext fun i => Option.some.inj (ok_known (ok_each u i))
  obtain ⟨vw₁, u, h⟩ := ok_bind h
  obtain rfl : d.vw₁ = vw₁ := Option.some.inj (d.val_view.symm.trans (ok_sure ((Sure.H _).bind fun _ => sure_view _ _ _) u))
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨o₂, u, h⟩ := ok_bind h
  choose s k₂ using fun i => d.val_one i _ (ok_turn u i)
  obtain rfl : o₂ = fun i => (.two (d.e₂ i s), some (d.a₂ i s)) := funext k₂
  obtain ⟨e₂, u, h⟩ := ok_bind h
  obtain rfl : (d.e₂ · s) = e₂ := funext fun i => Option.some.inj (ok_known (ok_each u i))
  obtain ⟨_, u, h⟩ := ok_bind h
  have opens := d.opens_of (ok_sure d.sure_trial u)
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨E, u, h⟩ := ok_bind h
  have v := ok_sure (sure_only _ ((Sure.H _).bind fun _ => sure_drawn _ _)) u
  obtain ⟨n, c, rfl⟩ := d.named t rd (E := E) v
  obtain ⟨o₃, u, h⟩ := ok_bind h
  obtain rfl : o₃ = _ := funext fun i => d.val_two i n _ s (ok_turn u i)
  obtain ⟨e₃, u, h⟩ := ok_bind h
  obtain rfl : _ = e₃ := funext fun i => Option.some.inj (ok_known (ok_each u i))
  obtain ⟨o₄, u, h⟩ := ok_bind h
  obtain rfl : _ = o₄ := funext fun i => Option.some.inj ((d.val_three i opens _).symm.trans (ok_turn u i))
  obtain ⟨e₄, u, h⟩ := ok_bind h
  obtain rfl : _ = e₄ := funext fun i => Option.some.inj (ok_known (ok_each u i))
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨o₅, u, h⟩ := ok_bind h
  choose s' _ k₅ using fun i => Option.bind_eq_some_iff.1 ((d.val_four i t n c _).symm.trans (ok_turn u i))
  obtain rfl : _ = o₅ := funext fun i => Option.some.inj (k₅ i)
  obtain ⟨e₅, u, h⟩ := ok_bind h
  obtain rfl : _ = e₅ := funext fun i => Option.some.inj (ok_known (ok_each u i))
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨a, u, h⟩ := ok_bind h
  obtain rfl : a = _ := funext fun i => d.val_recover i t n c s' (ok_sure (sure_recover _ _ _ _) (ok_each u i))
  cases may_pure.1 h
  exact ⟨d.group, fun _ => rfl, rfl, fun _ => rfl, fun i => ⟨rfl, fun C h => d.share_piece h, fun j h =>
    (d.share_key h).trans ((d.key_symm h).trans (d.share_key h.symm).symm)⟩⟩
theorem keygen_sub {p seed m} (h : May τ (keygen p seed).run (.ok m)) : May τ (ceremony ⟨false, true⟩ p seed).run (.ok m) := by
  obtain ⟨_, u₁, h⟩ := ok_bind h
  obtain ⟨_, u₂, h⟩ := ok_bind h
  obtain ⟨_, u₅, h⟩ := ok_bind h
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, u₃, h⟩ := ok_bind h
  obtain ⟨_, u₄, h⟩ := ok_bind h
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, u₆, h⟩ := ok_bind h
  obtain ⟨_, u₇, h⟩ := ok_bind h
  obtain ⟨_, u₈, h⟩ := ok_bind h
  obtain ⟨_, u₉, h⟩ := ok_bind h
  obtain ⟨_, v₁, h⟩ := ok_bind h
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  exact back u₁ (back u₂ (back u₃ (back u₄ (back u₅ (back u₆ (back u₇ (back u₈ (back u₉ (back v₁ h)))))))))
theorem idle [Inhabited α] {b} {q : Y (signer ρ W) α} : May τ (must b (only false q)).run (.ok default) := may_must (Sure.pure _) rfl
/-- If the KEM never fails, an end of ceremony is an end of the run that is not watched. -/
theorem ceremony_sub (w : Live.Sound W) {p seed m} (h : May τ (ceremony ⟨false, true⟩ p seed).run (.ok m)) :
    May τ (rounds false p seed).run (.ok ⟨default, m.got⟩) := by
  obtain ⟨_, u₁, h⟩ := ok_bind h
  obtain ⟨_, u₂, h⟩ := ok_bind h
  obtain ⟨_, u₃, h⟩ := ok_bind h
  obtain ⟨_, u₄, h⟩ := ok_bind h
  obtain ⟨_, u₅, h⟩ := ok_bind h
  obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨_, u₇, h⟩ := ok_bind h
  obtain ⟨_, u₈, h⟩ := ok_bind h
  obtain ⟨_, u₉, h⟩ := ok_bind h
  obtain ⟨_, v₁, h⟩ := ok_bind h
  obtain ⟨_, v₂, h⟩ := ok_bind h
  obtain ⟨_, v₃, h⟩ := ok_bind h
  obtain ⟨_, v₄, h⟩ := ok_bind h
  obtain ⟨_, v₅, h⟩ := ok_bind h
  cases may_pure.1 h
  refine back u₁ (back u₂ (back u₅ (back (may_each fun _ => idle) (back idle (back u₃ (back u₄ (back (a := ()) (may_must ?_ ?_) (back idle
    (back idle (back u₇ (back u₈ (back u₉ (back v₁ (back (may_each fun _ => idle) (back idle (back v₂ (back v₃ (back v₄ (back v₅
      (may_pure.2 rfl))))))))))))))))))))
  · exact (sure_view _ _ _).bind fun _ => Sure.all _ fun _ => Sure.all _ fun _ => (Sure.H _).bind fun _ =>
      (Sure.H _).bind fun _ => Sure.test _
  · simp only [val_bind, val_viewAt, Option.bind_some, val_all, val_H, val_test, w _ _, if_true, implies_true]

/-! ## Why a watched run stops -/
open Witness.Honest (Ends ends_bind ends_then ends_must ends_sure ends_known ends_some ends_each ends_turn) in
theorem stops_true (hρ : ρ ∈ allowed) (p seed) : ¬ May τ (keygen (W := W) p seed).run (.error false) := by
  have t := sized ρ hρ
  have gate {α β : Type} {q : Y (signer ρ W) α} {f : α → Witness.Honest.Run ρ W β} (s : Sure q)
      (k : ∀ a, Live.val τ q = some a → Ends τ (f a) (· ≠ .error false)) : Ends τ (must true q >>= f) (· ≠ .error false) :=
    ends_bind (ends_must fun o c => by
      have e := path_sure s c
      cases o; exacts [nofun, k _ e.symm])
  refine fun h => (?_ : Ends τ (keygen p seed) (· ≠ .error false)) _ (path_iff.2 h) rfl
  refine ends_bind fun v c => ?_
  obtain ⟨o₁, rfl, -⟩ := ends_some _ _ (fun _ _ => True) (fun i => ends_must fun o c => by
    obtain ⟨r, k⟩ := first_path ⟨τ, p, seed, 0, 0⟩ i c
    exact ⟨_, by rw [k (fun _ => r) rfl]; rfl, trivial⟩) v c
  obtain ⟨r, N, rd, rfl⟩ := rite_of (path_iff.1 c)
  let d : Rite ρ W := ⟨τ, p, seed, r, N⟩
  refine ends_then d.e₁ (ends_each _ fun _ => ends_known) (ends_then d.vw₁ (ends_sure ((Sure.H _).bind fun _ => sure_view _ _ _) d.val_view)
    (ends_then d.entry (ends_each _ fun i => ends_sure (sure_entered _ _ _) (d.val_entered i)) (gate (sure_verifies _ _ _ _) fun _ a => ?_)))
  obtain ⟨s, a⟩ := d.val_verifies.1 a
  refine ends_then (fun i => (.two (d.e₂ i s), some (d.a₂ i s))) (ends_turn fun i => (d.one_eq i _).trans (by rw [(a i).1]; rfl))
    (ends_then (d.e₂ · s) (ends_each _ fun _ => ends_known) (gate d.sure_trial fun _ b => gate (Sure.test _) fun _ v =>
      gate ((Sure.H _).bind fun _ => sure_drawn _ _) fun E e => ?_))
  obtain ⟨n, c, rfl⟩ := d.named t rd (E := E) e
  refine ends_then _ (ends_turn fun i => d.two_some i n _ a ((val_test_some _ _ _).1 v)) (ends_then _ (ends_each _ fun _ => ends_known)
    (ends_then _ (ends_turn fun i => d.val_three i (d.opens_of b) _) (ends_then d.e₄ (ends_each _ fun _ => ends_known)
    (ends_then d.certified (ends_each _ fun i => ends_sure (sure_only _ (sure_sealed _ _ _ _ _ _ _)) (d.val_sealed i t)) (gate (sure_verifies _ _ _ _) fun _ a' => ?_)))))
  obtain ⟨s', a'⟩ := d.val_verifies.1 a'
  refine ends_then (fun i => (.certification d.vw₄ d.pub (d.box i, s' i), none)) (ends_turn fun i => (d.val_four i t n c _).trans
    (by erw [(a' i).1]; rfl)) (ends_then _ (ends_each _ fun _ => ends_known) (ends_then () (ends_sure (Sure.test _)
    ((val_test_some _ _ _).2 fun _ => rfl)) (ends_then _ (ends_each _ fun i => ends_sure (sure_recover _ _ _ _) (d.recover_some i t n c a'))
    fun _ e => ?_)))
  cases e; exact nofun

/-! ## The steps that watch take no end away -/
theorem nd_bind {q : Witness.Honest.Run ρ W α} {f : α → Witness.Honest.Run ρ W β} (a : NoDraw q.run) (b : ∀ y, NoDraw (f y).run) :
    NoDraw (q >>= f).run := Hop.noDraw_bind (p := q.run) a fun | .ok y => b y | .error _ => trivial
theorem nd_each : ∀ {n : ℕ} {f : Fin n → Witness.Honest.Run ρ W α}, (∀ i, NoDraw (f i).run) → NoDraw (each n f).run
  | 0, _, _ => trivial
  | _ + 1, _, h => nd_bind (h 0) fun _ => nd_bind (nd_each fun i => h i.succ) fun _ => trivial
theorem nd_known {o : Option α} : NoDraw (known o : Witness.Honest.Run ρ W α).run := by cases o <;> trivial
theorem nd_must {b} {q : Y (signer ρ W) α} (s : Sure q) : NoDraw (must b q).run :=
  nd_bind (Hop.noDraw_bind s fun _ => trivial) fun o => by cases o <;> trivial
theorem nd_turn {x p seed a r} : NoDraw (Witness.Honest.turn (W := W) x p seed a r).run :=
  nd_each fun _ => nd_bind nd_known fun _ => nd_must (Key.sure_round _ _ _ _ _ _)
theorem ends_congr {q : Witness.Honest.Run ρ W α} {f f' : α → Witness.Honest.Run ρ W (Made ρ W)}
    (h : ∀ a, May τ q.run (.ok a) → fixed τ (ends (f a)) = fixed τ (ends (f' a))) : fixed τ (ends (q >>= f)) = fixed τ (ends (q >>= f')) := by
  have e (f : α → Witness.Honest.Run ρ W (Made ρ W)) : fixed τ (ends (q >>= f)) =
      (fixed τ q.run).bind fun o => match o with | .ok a => fixed τ (ends (f a)) | .error _ => PMF.pure none := by
    refine (fixed_bind (q >>= f).run _).trans ((congrArg (PMF.bind · _) (fixed_bind q.run _)).trans ((PMF.bind_bind ..).trans
      (congrArg _ (funext fun o => ?_))))
    cases o
    exacts [PMF.pure_bind .., (fixed_bind (f _).run _).symm]
  rw [e, e]
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun o => ?_
  by_cases z : fixed τ q.run o = 0
  · rw [z, zero_mul, zero_mul]
  · cases o
    exacts [rfl, congrArg (fun y : PMF _ => _ * y b) (h _ z)]
theorem ends_sure_eq {q q' : Witness.Honest.Run ρ W (Made ρ W)} (s : NoDraw q.run) (s' : NoDraw q'.run)
    (a : ∀ m, May τ q.run (.ok m) → ∃ E, May τ q'.run (.ok ⟨E, m.got⟩)) (b : ∀ m, May τ q'.run (.ok m) → ∃ E, May τ q.run (.ok ⟨E, m.got⟩)) :
    fixed τ (ends q) = fixed τ (ends q') := by
  simp only [may_sure s, may_sure s'] at a b
  rw [ends, ends, Hop.fixed_eval _ (Hop.noDraw_map _ s), Hop.fixed_eval _ (Hop.noDraw_map _ s'), Hop.eval_map, Hop.eval_map]
  rcases e : Hop.eval τ q.run with _ | m
  · rcases e' : Hop.eval τ q'.run with _ | m'
    · rfl
    · obtain ⟨_, u⟩ := b m' e'.symm
      cases e.symm.trans u.symm
  · obtain ⟨_, u⟩ := a m e.symm
    rw [← u]; rfl
theorem watch_eq (hρ : ρ ∈ allowed) (p seed) : fixed τ (ends (keygen (W := W) p seed)) = fixed τ (ends (rounds false p seed)) := by
  have t := sized ρ hρ
  refine ends_congr fun o₁ u₁ => ends_sure_eq ?_ ?_ (fun m h => ?_) fun m h => ?_
  iterate 2
    exact nd_bind (nd_each fun _ => nd_known) fun _ => nd_bind (nd_must ((Sure.H _).bind fun _ => sure_view _ _ _)) fun _ =>
      nd_bind (nd_each fun _ => nd_must (sure_only _ (sure_entered _ _ _))) fun _ => nd_bind (nd_must (sure_only _ (sure_verifies _ _ _ _))) fun _ =>
      nd_bind nd_turn fun _ => nd_bind (nd_each fun _ => nd_known) fun _ => nd_bind (nd_must ((sure_view _ _ _).bind fun _ =>
        Sure.all _ fun _ => Sure.all _ fun _ => (Sure.H _).bind fun _ => (Sure.H _).bind fun _ => Sure.test _)) fun _ =>
      nd_bind (nd_must (sure_only _ (Sure.test _))) fun _ =>
      nd_bind (nd_must (sure_only _ ((Sure.H _).bind fun _ => sure_drawn _ _))) fun _ => nd_bind nd_turn fun _ =>
      nd_bind (nd_each fun _ => nd_known) fun _ => nd_bind nd_turn fun _ => nd_bind (nd_each fun _ => nd_known) fun _ =>
      nd_bind (nd_each fun _ => nd_must (sure_only _ (sure_sealed _ _ _ _ _ _ _))) fun _ => nd_bind (nd_must (sure_only _ (sure_verifies _ _ _ _))) fun _ =>
      nd_bind nd_turn fun _ => nd_bind (nd_each fun _ => nd_known) fun _ => nd_bind (nd_must (Sure.test _)) fun _ =>
      nd_bind (nd_each fun _ => nd_must (sure_recover _ _ _ _)) fun _ => trivial
  · obtain ⟨_, u₂, h⟩ := ok_bind h
    obtain ⟨_, u₃, h⟩ := ok_bind h
    iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨_, u₄, h⟩ := ok_bind h
    obtain ⟨_, u₅, h⟩ := ok_bind h
    obtain ⟨_, u₆, h⟩ := ok_bind h
    iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨_, u₇, h⟩ := ok_bind h
    obtain ⟨_, u₈, h⟩ := ok_bind h
    obtain ⟨_, u₉, h⟩ := ok_bind h
    obtain ⟨_, v₁, h⟩ := ok_bind h
    iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
    obtain ⟨_, v₂, h⟩ := ok_bind h
    obtain ⟨_, v₃, h⟩ := ok_bind h
    obtain ⟨_, v₄, h⟩ := ok_bind h
    obtain ⟨_, v₅, h⟩ := ok_bind h
    cases may_pure.1 h
    exact ⟨default, back u₂ (back u₃ (back (may_each fun _ => idle) (back idle (back u₄ (back u₅ (back u₆ (back idle (back idle (back u₇
      (back u₈ (back u₉ (back v₁ (back (may_each fun _ => idle) (back idle (back v₂ (back v₃ (back v₄ (back v₅ (may_pure.2 rfl)))))))))))))))))))⟩
  obtain ⟨r, N, rd, rfl⟩ := rite_of u₁
  let d : Rite ρ W := ⟨τ, p, seed, r, N⟩
  obtain ⟨e₁, u₂, h⟩ := ok_bind h
  obtain rfl : d.e₁ = e₁ := funext fun i => Option.some.inj (ok_known (ok_each u₂ i))
  obtain ⟨vw₁, u₃, h⟩ := ok_bind h
  obtain rfl : d.vw₁ = vw₁ := Option.some.inj (d.val_view.symm.trans (ok_sure ((Sure.H _).bind fun _ => sure_view _ _ _) u₃))
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨o₂, u₄, h⟩ := ok_bind h
  choose s g₂ k₂ using fun i => Option.bind_eq_some_iff.1 ((d.one_eq i _).symm.trans (ok_turn u₄ i))
  obtain rfl : (fun i => (.two (d.e₂ i s), some (d.a₂ i s))) = o₂ := funext fun i => Option.some.inj (k₂ i)
  obtain ⟨e₂, u₅, h⟩ := ok_bind h
  obtain rfl : (d.e₂ · s) = e₂ := funext fun i => Option.some.inj (ok_known (ok_each u₅ i))
  obtain ⟨_, u₆, h⟩ := ok_bind h
  have opens := d.opens_of (ok_sure d.sure_trial u₆)
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨o₃, u₇, h⟩ := ok_bind h
  have two (i) := d.two_checks i _ s (ok_turn u₇ i)
  have n := d.drawn_of rd fun C q => by
    obtain ⟨j, hj⟩ := lead_some (G := setting ρ W) t.1 t.2 C
    rw [Rite.seedOf, hj] at q
    exact (two j).2.2 C (mem_led hj) q
  obtain rfl : o₃ = _ := funext fun i => d.val_two i n _ s (ok_turn u₇ i)
  obtain ⟨e₃, u₈, h⟩ := ok_bind h
  obtain rfl : _ = e₃ := funext fun i => Option.some.inj (ok_known (ok_each u₈ i))
  obtain ⟨o₄, u₉, h⟩ := ok_bind h
  obtain rfl : _ = o₄ := funext fun i => Option.some.inj ((d.val_three i opens _).symm.trans (ok_turn u₉ i))
  obtain ⟨e₄, v₁, h⟩ := ok_bind h
  obtain rfl : _ = e₄ := funext fun i => Option.some.inj (ok_known (ok_each v₁ i))
  iterate 2 obtain ⟨_, -, h⟩ := ok_bind h
  obtain ⟨o₅, v₂, h⟩ := ok_bind h
  choose a g₄ k₄ using fun i => Option.bind_eq_some_iff.1 ((d.four_eq i t _).symm.trans (ok_turn v₂ i))
  have c : d.Checked := fun i => d.load_checked i t n (g₄ i)
  choose s' g₅ k₅ using fun i => Option.bind_eq_some_iff.1 (k₄ i)
  obtain rfl : _ = o₅ := funext fun i => Option.some.inj (k₅ i)
  obtain ⟨e₅, v₃, h⟩ := ok_bind h
  obtain rfl : _ = e₅ := funext fun i => Option.some.inj (ok_known (ok_each v₃ i))
  obtain ⟨_, v₄, h⟩ := ok_bind h
  obtain ⟨got, v₅, h⟩ := ok_bind h
  cases may_pure.1 h
  have last := d.recover_checks W.h s' (ok_sure (sure_recover _ _ _ _) (ok_each v₅ W.h))
  exact ⟨fun C => (d.N C).2, back u₂ (back u₃ (back (may_each fun i => may_must (sure_entered _ _ _) (d.val_entered i))
    (back (may_must (sure_verifies _ _ _ _) (d.val_verifies.2 ⟨s, fun i => ⟨g₂ i, (two i).1 i⟩⟩)) (back u₄ (back u₅ (back u₆
    (back (a := ()) (may_must (Sure.test _) ((val_test_some _ _ _).2 (two W.h).2.1))
    (back (may_must ((Sure.H _).bind fun _ => sure_drawn _ _) ((d.val_drawn t n).trans (if_pos c))) (back u₇ (back u₈ (back u₉ (back v₁
    (back (may_each fun i => may_must (sure_only _ (sure_sealed _ _ _ _ _ _ _)) (d.val_sealed i t))
    (back (may_must (sure_verifies _ _ _ _) (d.val_verifies.2 ⟨s', fun i => ⟨g₅ i, last i⟩⟩)) (back v₂ (back v₃ (back v₄ (back v₅
    (may_pure.2 rfl)))))))))))))))))))⟩
/-- If the KEM never fails, an end of ceremony gives an end of keygen with the same groups and shares. -/
theorem keygen_of (hρ : ρ ∈ allowed) (w : Live.Sound W) {p seed m} (h : May τ (ceremony ⟨false, true⟩ p seed).run (.ok m)) :
    ∃ E, May τ (keygen p seed).run (.ok ⟨E, m.got⟩) := by
  have : May τ (ends (rounds false p seed)) (some m.got) := may_bind.2 ⟨_, ceremony_sub w h, may_pure.2 rfl⟩
  rw [May, ← watch_eq hρ] at this
  obtain ⟨_ | ⟨E, _⟩, u, e⟩ := may_bind.1 this <;> cases may_pure.1 e
  exact ⟨E, u⟩
theorem keygen_made (hρ : ρ ∈ allowed) (w : Live.Sound W) {p seed m₀} (h : May τ (ceremony ⟨false, true⟩ p seed).run (.ok m₀)) :
    ∃ (m : Made ρ W) (g : _), .ok ⟨m.E, fun i => (g, (m.got i).2)⟩ ∈ (fixed τ (keygen p seed).run).support ∧
      May τ (ceremony ⟨false, true⟩ p seed).run (.ok m) ∧ g.A = τ (.a g.rho) ∧ Agreed g m.E fun i => (m.got i).2 := by
  obtain ⟨E, u⟩ := keygen_of hρ w h
  obtain ⟨g, a, b, c⟩ := agrees ρ hρ W τ p seed _ u
  have : m₀.got = fun i => (g, (m₀.got i).2) := funext fun i => Prod.ext (a i) rfl
  exact ⟨⟨E, m₀.got⟩, g, this ▸ u, keygen_sub u, b, c⟩
open Witness.Honest (Ends ends_bind ends_then ends_must ends_sure ends_known ends_some ends_each ends_turn) in
theorem mute : Mute := by
  intro ρ hρ W τ p seed
  refine ⟨fun h o run => (?_ : Ends τ (rounds false p seed) (· = .error false)) o (path_iff.2 run), fun w _ => keygen_of hρ w⟩
  refine ends_bind fun v c => ?_
  obtain ⟨o₁, rfl, -⟩ := ends_some _ _ (fun _ _ => True) (fun i => ends_must fun o c => by
    obtain ⟨r, k⟩ := first_path ⟨τ, p, seed, 0, 0⟩ i c
    exact ⟨_, by rw [k (fun _ => r) rfl]; rfl, trivial⟩) v c
  obtain ⟨r, N, -, rfl⟩ := rite_of (path_iff.1 c)
  let d : Rite ρ W := ⟨τ, p, seed, r, N⟩
  refine ends_then d.e₁ (ends_each _ fun _ => ends_known) (ends_then d.vw₁ (ends_sure ((Sure.H _).bind fun _ => sure_view _ _ _) d.val_view)
    (ends_then (fun _ => default) (ends_each _ fun i => ends_sure (Sure.pure _) rfl) (ends_then () (ends_sure (Sure.pure _) rfl)
    (ends_bind fun v c => ?_))))
  have all : ∀ {α : Type} {n : ℕ} {f : Fin n → Witness.Honest.Run ρ W α}, 0 < n → (∀ i, Ends τ (f i) (· = .error false)) →
      Ends τ (each n f) (· = .error false) := fun {_ n _} p h => by
    cases n with
    | zero => cases p
    | succ n => exact ends_bind fun v c => by rw [h 0 v c]
  rw [all ((sized ρ hρ).1.trans (sized ρ hρ).2) (fun i => ends_then _ ends_known (ends_must fun o c => by
    obtain rfl : o = none := (path_sure (Key.sure_round _ _ _ _ _ _) c).trans ((d.one_eq i _).trans (by rw [Key.val_sign, h]; rfl))
    rfl)) v c]
end Rime.Correctness
