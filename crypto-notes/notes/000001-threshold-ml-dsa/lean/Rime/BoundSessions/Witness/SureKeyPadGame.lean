import Rime.BoundSessions.Witness.Live.Locks
import Rime.BoundSessions.Witness.SureKeyBase
open Common
namespace Rime.BoundSessions.Live
export Rime.Live (honest lead_some length_others mem_above mem_below mem_led mem_others secret_le sent_le)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model
export Rime.Witness (Controls.step)
export Rime.Model (setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Controls
export Rime.Witness.Controls (below_get flat_length hide_hide hide_length keys_flat map_idx mem_held read_of secret_pair step wide_xor_xor xorBytes_length)
end Rime.BoundSessions.Model.Controls
namespace Rime.BoundSessions.Wide
export Rime.Wide (read read_of taken xor)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live Rime.BoundSessions.Model.Controls
attribute [local irreducible] keyCheck gaussianSample
variable {ρ : Row} {W : World ρ.n}
namespace Rite
variable (d : Rite ρ W) (i j : Party (setting ρ W))
def parcel : Parcel (setting ρ W) := ((above j).map fun k => (d.out j k).1)[(above j).idxOf i]?.getD ((W.kem.enc (d.e₂ j).1.ek 0).1, [])
def taken : List (List Key × Dig × Dig) := (Rime.below i).map fun j => (d.pay j i, d.give j i, d.ps j i)
def vw₃ : Dig := viewAt d.g d.vw₂ 3 fun j => .three (d.e₃ j)
def lock : Seed := d.g (.h (.lock (d.ps i j) d.vw₃))
def e₄ : Party (setting ρ W) → List Seed := Locks.entry d.op d.lock
def both : Dig × Dig := ((d.taken i)[j.val]?.map (·.2)).getD (d.upper i j)
def kept : Dig := (d.both i j).1
def got : List Key := ((d.taken i)[j.val]?.map (·.1)).getD []
def a₄ : BoundSessions.Run (setting ρ W) := .four (d.run i) (d.rs i) d.vw₂ d.vw₃ d.toss.1 d.toss.2 d.e₃ (d.kept i) (d.got i) (d.e₄ i)
def keyAt (y : Dig) : Key := d.g (.h (.pairKey y))
def key : Key := d.keyAt (if j < i then d.give j i else d.give i j)
def pub : Public (setting ρ W) := ⟨d.toss.1, d.toss.2, fun j => ((d.e₃ j).rootId, (d.e₃ j).pairIds, (d.e₃ j).sessionKey), d.im⟩
def vw₄ : Dig := viewAt d.g d.vw₃ 4 fun j => .ofFour (d.e₄ j)
def gid : Dig := d.g (.h (.group d.pid d.vw₄ (d.g (.h (.publicValues d.pub)))))
def seedOf (C : PieceSet (setting ρ W)) : Key := (dealer C).elim 0 (d.sp · C)
def secret : List Key := d.root i :: (others i).map (d.key i) ++ (held i).map d.seedOf
def mac : Dig := d.g (.h (.mac (d.seed i) d.gid (number i) (flat (d.secret i))))
def box : Box := (xorBytes (flat (d.secret i)) (B.bytes (d.g (.h (.box (d.seed i) (d.mac i))))), d.mac i)
def closed : Box × W.identity.Sig := (d.box i, d.sg i "certify" (d.g (.h (.certify d.gid (number i) (d.box i)))) (d.g (.h (.draw (d.run i) d.vw₄ .sig))))
def record : RecoveryData (setting ρ W) := ⟨d.vw₄, d.pub, d.closed⟩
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
theorem both_eq (h : j ≠ i) : d.both i j = if j < i then (d.give j i, d.ps j i) else (d.give i j, d.ps i j) := by
  unfold both taken; split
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
theorem kept_eq (h : j ≠ i) : d.keyAt (d.kept i j) = d.key i j := by
  rw [kept, d.both_eq h, key]; split <;> rfl
theorem lock_up (h : i < j) : d.g (.h (.lock (d.both i j).2 d.vw₃)) = d.lock i j := by rw [d.both_eq h.ne', if_neg h.not_gt]; rfl
theorem lock_down (h : j < i) : d.g (.h (.lock (d.both i j).2 d.vw₃)) = d.lock j i := by rw [d.both_eq h.ne, if_pos h]; rfl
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
theorem val_three (x) : Live.val d.g (round x d.p (d.seed i) i (d.a₃ i) (.three d.e₃ (d.parcel i))) = some (.four (d.e₄ i), some (d.a₄ i)) := by
  simp only [a₃, round, val_bind, val_H, Option.bind_some, val_test, val_viewAt, val_pure]
  refine step ⟨trivial, fun j hj => ?_, d.shaped⟩ ?_
  · rw [d.parcel_eq (mem_below.1 hj)]; exact (hide_length (d.pay_le ..) _).trans (List.length_map _)
  rw [val_mapM d.g _ _ (fun j => (d.pay j i, d.give j i, d.ps j i)) fun j hj => ?_, Option.bind_some, a₄, e₄, Locks.entry]
  · have up : Live.val d.g ((above i).mapM fun j => H (.lock (d.both i j).2 d.vw₃)) = some ((above i).map (d.lock i)) :=
      val_mapM _ _ _ _ fun j hj => congrArg some (d.lock_up (mem_above.1 hj))
    have down : Live.val d.g ((dealers i).mapM fun j => H (.lock (d.both i j).2 d.vw₃)) = some ((dealers i).map (d.lock · i)) :=
      val_mapM _ _ _ _ fun j hj => congrArg some (d.lock_down (Locks.mem_dealers.1 hj).1)
    by_cases h : dealtBy i = []
    · simp only [if_pos h, val_bind, val_pure, Option.bind_some]; erw [down]; rfl
    · simp only [if_neg h, val_bind, val_H, val_pure, Option.bind_some]; erw [up, Option.bind_some, down]; rfl
  have l := mem_below.1 hj
  have o : W.kem.dec (W.kem.gen (d.g (.h (.draw (d.run i) d.vw₁ .kem)))).2 (d.out j i).1.1 = (d.enc j i).2 :=
    d.w.opens _ _ (.inr ⟨_, _, rfl⟩) (.inr (.inr ⟨_, _, _, _, rfl⟩))
  rw [d.parcel_eq l, o]
  simp only [val_bind, val_H, Option.bind_some, val_test, val_pure]
  refine step (map_idx (mem_above.2 l) _) (step ?_ ?_)
  · exact (d.deal_eq l).trans (congrArg (fun y => some (d.g (.h (.dealDigest d.pid j i y)))) (hide_hide (d.pay_le j i) _).symm)
  · exact congrArg (fun y => some (y, d.give j i, d.ps j i)) (hide_hide (d.pay_le j i) _)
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
  refine step ⟨rfl, fun n => (n trivial).elim⟩ (step (fun j hj => if_pos ?_) ?_)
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
  refine step (fun C hC => congrArg (Common.image d.A) (d.share_piece (mem_held.1 hC))) (step (fun S hS => ?_) rfl)
  refine (congrArg _ ?_).trans (c i S hS)
  refine sum_congr rfl fun C _ => ?_
  by_cases h : i ∈ C.1
  · simp [h]
  · exact congrArg (fun y => _ • scaled y) (d.share_piece h)
theorem val_four (e) : Live.val d.g (round ⟨false, e⟩ d.p (d.seed i) i (d.a₄ i) (.four d.e₄)) = some (.certification d.vw₄ d.pub (d.closed i), none) := by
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
  simp only [a₄, round, val_bind, val_H, val_test, val_viewAt, Option.bind_some, val_pure]
  rw [if_pos ⟨trivial, fun j => Locks.entry_length ..⟩, Option.bind_some, val_mapM d.g _ _ pads fun j _ => by
    rw [e₄, Locks.opening_entry]; unfold pads; split
    · rfl
    · next h =>
      simp only [Option.elim_some, val_bind, val_H, Option.bind_some, val_test, e₃, if_neg h, Option.map_some, val_pure]
      exact step rfl rfl]
  have himg := funext fun C => congrArg (Option.getD · 0) (img C)
  beta_reduce at himg
  rw [Option.bind_some, himg]
  simp only [Option.bind_some, img, Option.isSome_some, implies_true, if_true, Option.getD_some]
  rw [val_mapM d.g (others i) _ (d.key i) fun j hj => by exact congrArg some (d.kept_eq (mem_others.1 hj)), Option.bind_some,
    val_mapM d.g (held _) _ d.seedOf fun C hC => ?_, Option.bind_some]
  · erw [val_unbox d.g (d.seed i) d.gid _ (d.secret_fits i), Option.bind_some, keys_flat, val_discard, d.val_load i t n c, val_certify]
    exact step nofun rfl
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
theorem val_recover (l : d.Listed) : Live.val d.g (recover d.p (d.seed i) i d.record) = some (d.group, d.share i) := by
  have k : Live.val d.g (check d.p d.record) = some d.group := by
    simp only [check, val_bind, val_H, val_test, val_all, val_expand, val_pure, Option.bind_some]
    exact step (fun j => ⟨(d.shaped j).2.1, (xorBytes_length (d.secret_fits j) _).trans (d.secret_length j)⟩)
      (step (fun j _ => if_pos (d.certify_ok j l ..)) rfl)
  rw [recover, val_bind, k, Option.bind_some, val_bind]
  erw [val_unbox d.g (d.seed i) d.gid _ (d.secret_fits i), Option.bind_some, keys_flat, val_bind, d.val_load i t n c]
  rfl
end Rite
end Rime.BoundSessions.Model.Honest
