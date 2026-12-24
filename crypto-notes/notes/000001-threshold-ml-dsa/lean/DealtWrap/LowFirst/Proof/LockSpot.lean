import DealtWrap.LowFirst.Proof.Second
import DealtWrap.LowFirst.Proof.ReadHit
/-! # The lock of step 3 as a uniform value -/
noncomputable section
namespace DealtWrap.LowFirst.Lock
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check

variable {S : Setting} (g : Ctx S)
variable (p : Spot S) (i : Party S) (r : Request S) (rq : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M))
/-- The attempt after party `i` has sent `m` in step 3. -/
def judge (m : K) : Spot S :=
  { p with x := { p.x with sent := update p.x.sent i m }, recs := update p.recs i (some ⟨r, rq, .locked c psi⟩) }
/-- What party `i` sends. -/
def sends : K := lock (p.ring.vector i) rq r.dg c psi (p.ring.share g i) (p.share g i)
/-- The hidden value that masks this message: the party's share of `R`, or `κ` for the star. -/
def part (G : Group S) (t : TryHid S) : K := if i = G.star then t.1.1 else (t.2 i).2
def putPart (G : Group S) (t : TryHid S) (b : K) : TryHid S :=
  if i = G.star then ((b, t.1.2), t.2) else (t.1, update t.2 i ((t.2 i).1, b))
theorem part_back (G t b) : putPart i G (putPart i G t b) (part i G t) = t := by
  unfold putPart part
  split_ifs
  · rfl
  · simp only [update_idem, update_self, update_eq_self]
theorem part_got (G t b) : part i G (putPart i G t b) = b := by
  unfold putPart part
  split_ifs
  · rfl
  · simp only [update_self]
theorem putPart_coins (G t b) : (putPart i G t b).1.2 = t.1.2 := by unfold putPart; split_ifs <;> rfl
theorem putPart_key (G t b l) : ((putPart i G t b).2 l).1 = (t.2 l).1 := by
  unfold putPart
  split_ifs
  · rfl
  · by_cases e : l = i
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
/-- The rest of the message. -/
def known : K := if i = p.ring.G.star then lock (p.ring.vector i) rq r.dg c psi (p.ring.total g) (p.totalAt 0) -
    lock (p.ring.vector i) rq r.dg c psi (p.ring.others g) (p.others g)
  else lock (p.ring.vector i) rq r.dg c psi (p.ring.raw g i) (p.bare i)
def withPart (b : K) : Spot S := { p with ht := putPart i p.ring.G p.ht b }
variable {p i r rq} {k dgV w1}

theorem part_judge (rec : p.recs i = some ⟨r, rq, .picked k dgV w1 c⟩) (m : K) : (judge p i r rq c psi m).part = p.part := by
  funext l
  by_cases e : l = i
  · subst e; simp only [Spot.part, judge, update_self, rec, Option.isSome_some]
  · simp only [Spot.part, judge, update_of_ne e]
theorem part_part (b : K) : (withPart p i b).part = p.part := funext fun l => by simp only [Spot.part, withPart, putPart_key]
theorem raw_judge (rec : p.recs i = some ⟨r, rq, .picked k dgV w1 c⟩) (m : K) {l} (ne : l ≠ i) :
    (judge p i r rq c psi m).raw g l = p.raw g l := by
  simp only [Spot.raw, Spot.mask, Spot.bare, part_judge c psi rec]
  simp only [judge, update_of_ne ne]
theorem raw_part (b : K) {l} (ne : l ≠ i) : (withPart p i b).raw g l = p.raw g l := by
  simp only [Spot.raw, Spot.mask, Spot.bare, part_part]
  simp only [withPart, putPart]
  split_ifs <;> simp only [update_of_ne ne]
theorem totalAt_add (p : Spot S) (D) (κ : K) (σ) : lock D rq r.dg c psi σ (p.totalAt κ) = κ + lock D rq r.dg c psi σ (p.totalAt 0) := by
  rw [Spot.totalAt, Spot.totalAt, lock_mask, lock_mask _ _ _ _ _ _ _ (0 + _ + _)]; abel

theorem view_judge (rec : p.recs i = some ⟨r, rq, .picked k dgV w1 c⟩) (b : K) :
    sends g (withPart p i b) i r rq c psi = b + known g p i r rq c psi ∧
      (judge p i r rq c psi (b + known g p i r rq c psi)).view g = (withPart p i b).view g := by
  generalize hm : b + known g p i r rq c psi = m
  have kw : (judge p i r rq c psi m).kw = (withPart p i b).kw := by
    rw [Spot.kw, Spot.kw, part_judge c psi rec, part_part]; rfl
  have kw' : (withPart p i b).kw = p.kw := by rw [Spot.kw, Spot.kw, part_part]; rfl
  have tot : (judge p i r rq c psi m).totalAt = (withPart p i b).totalAt := funext fun κ => by
    rw [Spot.totalAt, Spot.totalAt, kw]; rfl
  have tot' : (withPart p i b).totalAt = p.totalAt := funext fun κ => by rw [Spot.totalAt, Spot.totalAt, kw']; rfl
  have close (oth : (judge p i r rq c psi m).others g = (withPart p i b).others g)
      (raw : ∀ l, l ≠ p.ring.G.star → (judge p i r rq c psi m).raw g l = (withPart p i b).raw g l)
      (key : (judge p i r rq c psi m).key g = (withPart p i b).key g) :
      (judge p i r rq c psi m).view g = (withPart p i b).view g := by
    have share : (judge p i r rq c psi m).share g = (withPart p i b).share g := funext fun l => by
      rw [Spot.share, Spot.share, tot, key, oth]
      by_cases e : l = p.ring.G.star
      · exact (if_pos e).trans (if_pos e).symm
      · exact (if_neg e).trans ((raw l e).trans (if_neg e).symm)
    refine view_of rfl rfl rfl share kw rfl rfl key rfl (fun _ _ => rfl) (free_congr rfl rfl rfl ?_)
    simp only [withPart, judge, putPart]
    split_ifs with e
    · rfl
    · exact (congrArg Prod.snd (update_of_ne (Ne.symm e) ..)).symm
  by_cases st : i = p.ring.G.star
  · have o1 : (judge p i r rq c psi m).others g = p.others g :=
      congrArg (p.x.outside + ·) (sum_congr rfl fun l hl => raw_judge g c psi rec m (st ▸ ne_of_mem_erase hl))
    have o2 : (withPart p i b).others g = p.others g :=
      congrArg (p.x.outside + ·) (sum_congr rfl fun l hl => raw_part g b (st ▸ ne_of_mem_erase hl))
    have k2 : (withPart p i b).key g = b := by
      have : (withPart p i b).recs (withPart p i b).ring.G.star = some ⟨r, rq, .picked k dgV w1 c⟩ := st ▸ rec
      rw [Spot.key, this]
      simp only [withPart, putPart, if_pos st]
    have k1 : (judge p i r rq c psi m).key g = b := by
      have a : (judge p i r rq c psi m).recs (judge p i r rq c psi m).ring.G.star = some ⟨r, rq, .locked c psi⟩ :=
        st ▸ update_self ..
      have a' : (judge p i r rq c psi m).x.sent (judge p i r rq c psi m).ring.G.star = m := st ▸ update_self ..
      rw [Spot.key, a]
      dsimp only
      rw [a', o1, tot, tot', ← hm, known, if_pos st, st]
      change b + (_ - _) + lock (p.ring.vector p.ring.G.star) rq r.dg c psi (p.ring.others g) (p.others g) -
        lock (p.ring.vector p.ring.G.star) rq r.dg c psi (p.ring.total g) (p.totalAt 0) = b
      abel
    refine ⟨?_, close (o1.trans o2.symm) (fun l e => (raw_judge g c psi rec m (st ▸ e)).trans (raw_part g b (st ▸ e)).symm)
      (k1.trans k2.symm)⟩
    have a : (withPart p i b).share g i = p.totalAt b - p.others g := (if_pos st).trans (by rw [k2, o2, tot'])
    have a' : (withPart p i b).ring.share g i = p.ring.total g - p.ring.others g := if_pos st
    rw [sends, a, a', lock_sub, totalAt_add, ← hm, known, if_pos st, add_sub_assoc]; rfl
  · have here : (withPart p i b).raw g i = ((p.part i, p.x.xi i), b) := by
      simp only [Spot.raw, Spot.mask, part_part]
      simp only [withPart, putPart, if_neg st, rec, update_self]
    have raw : (judge p i r rq c psi m).raw g = (withPart p i b).raw g := funext fun l => by
      by_cases e : l = i
      · subst e
        rw [here]
        simp only [Spot.raw, Spot.mask, Spot.bare, part_judge c psi rec]
        simp only [judge, update_self, ← hm, known, if_neg st]
        exact congrArg (fun z => ((p.part l, p.x.xi l), z)) (add_sub_cancel_right ..)
      · rw [raw_judge g c psi rec _ e, raw_part g _ e]
    have oth : (judge p i r rq c psi m).others g = (withPart p i b).others g := by rw [Spot.others, raw]; rfl
    refine ⟨?_, close oth (fun l _ => congrFun raw l) ?_⟩
    · have a : (withPart p i b).share g i = ((p.part i, p.x.xi i), b) := (if_neg st).trans here
      have a' : (withPart p i b).ring.share g i = p.ring.raw g i := if_neg st
      rw [sends, a, a', lock_mask, ← hm, known, if_neg st]; rfl
    · have s1 : (judge p i r rq c psi m).recs (judge p i r rq c psi m).ring.G.star = p.recs p.ring.G.star :=
        update_of_ne (Ne.symm st) ..
      have s2 : (judge p i r rq c psi m).x.sent (judge p i r rq c psi m).ring.G.star = p.x.sent p.ring.G.star :=
        update_of_ne (Ne.symm st) ..
      have one : (withPart p i b).ht.1 = p.ht.1 := by simp only [withPart, putPart, if_neg st]
      rw [Spot.key, Spot.key, s1, s2, oth, tot, one]; rfl

end DealtWrap.LowFirst.Lock
