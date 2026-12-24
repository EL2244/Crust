import Glaze.Game.Quantum.Proof.Sessions.TiedFetch
/-! # Reveal: the stand-ins for the commitments of a list -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_off update_on Widens)
variable {F : Ctx Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v : RSt Γ}

/-- One pass of the translator over the list. -/
def pass (i : Party Γ.ρ) (id : B32) (b : ℕ) (S : Finset (Party Γ.ρ)) (cms : Party Γ.ρ → Dig)
    (c : (Party Γ.ρ → Dig) × Block Γ (Pad 10) × Notes Γ) (l : Party Γ.ρ) : Below Γ ((Party Γ.ρ → Dig) × Block Γ (Pad 10) × Notes Γ) :=
  if l ∈ S ∧ c.2.2.made (id, b, l) ≠ some (cms l) then do
    let (x, s) ← c.2.2.standIn i id b l (cms l)
    pure (update c.1 l x.2.1, c.2.1 + x.2.2 - (← mine (.pads id l b (cms l))), s)
  else pure c
/-- The state after the passes for the parties of `J`. The list and the twin of `i` count as noted. -/
structure Mid (F : Ctx Γ) (N : Notes Γ) (D : Late Γ) (R : Sess.Real Γ) (i : Party Γ.ρ) (id : B32) (b : ℕ) (S : Finset (Party Γ.ρ))
    (cms : Party Γ.ρ → Dig) (sums : Block Γ (Pad 10)) (J : Finset (Party Γ.ρ)) (c : (Party Γ.ρ → Dig) × Block Γ (Pad 10) × Notes Γ)
    (w : RSt Γ) : Prop where
  notes : c.2.2 = { N with stand := c.2.2.stand }
  real : w.1.1 = R
  ext : Ext N.made N.stand N.twin N.made c.2.2.stand N.twin
  seeds : Seeds F N.made N.opened c.2.2.stand (update N.twin (id, b, i) (some 0)) D.sealed D.shown (listAll D id b cms).listed
    (fun j => (R.vault j).seed) w.1.2.cm w.1.2.view w.1.2.seen w.2
  contents : Contents F N.made c.2.2.stand N.twin N.spare D.seen w.1.2.seen
  masks : Masks F N.twin D.masks w.2
  unused : ∀ l ∉ J, ∀ cm x, c.2.2.stand ((id, b, l), cm) = some x → x.1 0 ≠ .ofNat _ i
  known : ∀ l ∈ S ∩ J, Known N.made c.2.2.stand (id, b, l) (cms l) ∧ c.1 l = cmR c.2.2.stand (id, b, l) (cms l)
  sums : c.2.1 = sums + ∑ l ∈ S ∩ J, shift F c.2.2.stand (id, b, l) (cms l)
  rest : ∀ l, l ∉ S ∩ J → c.1 l = cms l
variable {i : Party Γ.ρ} {id : B32} {b : ℕ} {S : Finset (Party Γ.ρ)} {cms : Party Γ.ρ → Dig} {sums : Block Γ (Pad 10)}
theorem Mid.start (hN : Γ.ρ.N ≤ 256) (H : Good F N led u v) (free : N.twin (id, b, i) = none) :
    Mid F N u.2 v.1.1 i id b S cms sums ∅ (cms, sums, N) v := by
  refine ⟨rfl, rfl, .refl .., H.seeds.relist Set.subset_union_left fun a h => Sess.update_ne_none _ h, H.contents, H.masks,
    fun l _ cm x e k => ?_, by simp, by simp, fun _ _ => rfl⟩
  obtain ⟨j, h1, h2⟩ := (H.seeds.stand _ _ _ e).2.2.2.2.2
  have := congrArg Fin.val (k.symm.trans h1)
  simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (i.2.trans_le hN), Nat.mod_eq_of_lt (j.2.trans_le hN)] at this
  exact h2 (Fin.ext this ▸ free)
variable {D : Late Γ} {R : Sess.Real Γ} {J c} {w : RSt Γ} {l : Party Γ.ρ}
/-- The pass for `l` found the stand-in `x`, in the stand-ins `st`. -/
theorem Mid.found (h : Mid F N D R i id b S cms sums J c w) (hl : l ∉ J) (hS : l ∈ S) {st x w'} (e : st ((id, b, l), cms l) = some x)
    (E : Ext N.made c.2.2.stand N.twin N.made st N.twin) (real : w'.1.1 = R)
    (seeds : Seeds F N.made N.opened st (update N.twin (id, b, i) (some 0)) D.sealed D.shown (listAll D id b cms).listed
      (fun j => (R.vault j).seed) w'.1.2.cm w'.1.2.view w'.1.2.seen w'.2)
    (contents : Contents F N.made c.2.2.stand N.twin N.spare D.seen w'.1.2.seen) (masks : Masks F N.twin D.masks w'.2)
    (same : ∀ j cm, j ≠ l → st ((id, b, j), cm) = c.2.2.stand ((id, b, j), cm)) : Mid F N D R i id b S cms sums (insert l J)
      (update c.1 l x.2.1, c.2.1 + x.2.2 - F.M (.pads id l b (cms l)), { N with stand := st }) w' := by
  have out : l ∉ S ∩ J := fun k => hl (mem_inter.1 k).2
  refine ⟨rfl, real, h.ext.trans E, seeds, E.contents contents, masks, fun j hj cm y k => ?_, fun j hj => ?_, ?_, fun j hj => ?_⟩
  · rw [mem_insert, not_or] at hj; exact h.unused j hj.2 cm y ((same j cm hj.1).symm.trans k)
  · rw [inter_insert_of_mem hS, mem_insert] at hj
    rcases hj with rfl | hj
    · exact ⟨.inr (e.trans_ne (Option.some_ne_none _)), by simp only [update_self, cmR, e, Option.elim]⟩
    · have k := h.known j hj
      exact ⟨E.known k.1, (update_off fun q : j = l => out (q ▸ hj)).trans (k.2.trans (E.cmR k.1).symm)⟩
  · rw [inter_insert_of_mem hS, sum_insert out, sum_congr rfl fun j hj => E.shift (h.known j hj).1]
    simp only [h.sums, shift, e, Option.elim]; abel
  · rw [inter_insert_of_mem hS, mem_insert, not_or] at hj; exact (update_off hj.1).trans (h.rest j hj.2)
theorem Mid.step (h : Mid F N D R i id b S cms sums J c w) (hl : l ∉ J) : ∀ r ∈ (lawWith (side F) (pass i id b S cms c l) w).support,
    r.2.1.2.stop ≠ none ∨ Mid F N D R i id b S cms sums (insert l J) r.1 r.2 := by
  intro r hr
  have md : c.2.2.made = N.made := by rw [h.notes]
  unfold pass at hr
  split_ifs at hr with g
  · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨q, hq, hr⟩ := mem_lawWith_seq.1 hr
    rw [side_mine] at hq
    rw [mem_lawWith_pure.1 hr, (PMF.mem_support_pure_iff ..).1 hq]
    unfold Notes.standIn at hy
    rcases e : c.2.2.stand ((id, b, l), cms l) with _ | x <;> rw [e] at hy
    swap
    · rw [mem_lawWith_pure.1 hy, h.notes]
      exact .inr (h.found hl g.1 e (.refl ..) h.real h.seeds h.contents h.masks fun _ _ _ => rfl)
    obtain ⟨y, hy', rfl⟩ := mem_lawWith_map.1 hy
    refine (mem_fetch _ _ _ _ _ y hy').imp_right fun ⟨sd, rd, has, seen, secret, clash⟩ => ?_
    rw [← sd] at rd seen secret clash
    have named : y.1.1 0 = .ofNat _ i := by rw [sd]; rfl
    have fresh : w.1.2.seen (.padCommit id l b y.1.1) = none := by
      by_contra k
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 k
      rcases h.seeds.table (id, b, l) y.1.1 (.inl ((h.seeds.seen _ a ha).trans_ne (Option.some_ne_none _))) with ⟨c', x, k, k'⟩ | ⟨x, k, k'⟩
      · exact h.unused l hl c' x k (k' ▸ named)
      by_cases sh : (id, b, l) ∈ D.shown
      · have := congrFun (k'.trans sd) 1
        rw [h.notes] at this
        simp [h.seeds.opened, sh, k] at this
      · refine secret ⟨(h.seeds.sealed _ x k).1, ?_, (h.seeds.shown _).2 sh, h.real ▸ (h.seeds.sealed _ x k).2.1.trans k'⟩
        rw [h.seeds.watch, h.seeds.made]; simp [k]
    have E : Ext N.made c.2.2.stand N.twin N.made (update c.2.2.stand ((id, b, l), cms l) (some y.1)) N.twin :=
      ⟨fun _ _ k => k, fun a cm k => update_off fun q => by
        cases q; exact k.elim (fun k => g.2 (md ▸ k)) fun k => k e, fun _ _ k => k⟩
    have := h.found hl g.1 update_on E (rd.real.trans h.real) (h.seeds.stands rd has seen e (clash fresh) (md ▸ g.2)
      (fun k => .inr ⟨l, k, rfl⟩) ⟨i, named, update_on.trans_ne (Option.some_ne_none _)⟩) (h.contents.read rd) (h.masks.read rd)
      fun j cm k => update_off fun q => k (by cases q; rfl)
    rw [h.notes]; exact this
  · rw [mem_lawWith_pure.1 hr]
    suffices k : (∀ j ∈ S ∩ insert l J, Known N.made c.2.2.stand (id, b, j) (cms j) ∧ c.1 j = cmR c.2.2.stand (id, b, j) (cms j)) ∧
        c.2.1 = sums + ∑ j ∈ S ∩ insert l J, shift F c.2.2.stand (id, b, j) (cms j) ∧ ∀ j, j ∉ S ∩ insert l J → c.1 j = cms j from
      .inr ⟨h.notes, h.real, h.ext, h.seeds, h.contents, h.masks, fun j hj => h.unused j fun k => hj (mem_insert_of_mem k), k.1, k.2.1, k.2.2⟩
    by_cases hS : l ∈ S
    · have out : l ∉ S ∩ J := fun k => hl (mem_inter.1 k).2
      have m : N.made (id, b, l) = some (cms l) := md ▸ by_contra fun k => g ⟨hS, k⟩
      rw [inter_insert_of_mem hS, sum_insert out]
      refine ⟨fun j hj => ?_, ?_, fun j hj => h.rest j fun k => hj (mem_insert_of_mem k)⟩
      · rcases mem_insert.1 hj with rfl | hj
        · exact ⟨.inl m, by rw [h.rest _ out, cmR, h.seeds.free m]; rfl⟩
        · exact h.known j hj
      · rw [shift, h.seeds.free m, Option.elim_none, zero_add]; exact h.sums
    · rw [inter_insert_of_notMem hS]; exact ⟨h.known, h.sums, h.rest⟩
/-- All passes. -/
theorem mem_passes (hN : Γ.ρ.N ≤ 256) (H : Good F N led u v) (free : N.twin (id, b, i) = none) :
    ∀ r ∈ (lawWith (side F) ((List.finRange Γ.ρ.N).foldlM (pass i id b S cms) (cms, sums, N)) v).support,
      r.2.1.2.stop ≠ none ∨ Mid F N u.2 v.1.1 i id b S cms sums univ r.1 r.2 := fun r hr => by
  simpa using fold_inv _ (fun J c (w : RSt Γ) => w.1.2.stop ≠ none ∨ Mid F N u.2 v.1.1 i id b S cms sums J c w)
    (fun m J c w hm h => h.elim (fun s y hy => .inl (lawWith_inv (Inv := fun v : RSt Γ => v.1.2.stop ≠ none) (stop_side F) _ s y hy))
      fun h => h.step hm) _ (List.nodup_finRange _) (J := ∅) (by simp) (.inr (Mid.start hN H free)) r hr

end Glaze.Game.Quantum.Sessions.Pairing
