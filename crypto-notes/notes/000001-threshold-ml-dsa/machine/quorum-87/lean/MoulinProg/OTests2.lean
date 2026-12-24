import MoulinProg.OTests0
import MoulinProg.OKeep
/-! The entry of a phase after a message. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
open MM.Share (sym groups)
open Threshold.Pf (Res Coefs Hats IsA IsC IsC8 Tern)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
variable (O : Oracle)
variable {o : Ops} {U : Setup} {P : SP} {V : List Nat} {k : Key} {w : Nat → Fq} {t : Nat} {φ : RPhase} {pub hd : Vec}

theorem move_run {a : Vec} {dst src : Nat} {b : Bytes} (h : Has a src b) (ba : Bnd a 256) (hx : dst + b.length ≤ src) (hs : a.size < 2 ^ 41)
    (d1 n1 : Nat) (e0 : d1 = dst) (e1 : n1 = b.length) :
    j_move.Does O [d1, src, n1] [a] fun _ out => Keeps a (out 0) dst (dst + b.length) ∧ Bnd (out 0) 256 ∧ Has (out 0) dst b := by
  subst e0 e1
  have := h.1
  exact move_spec O h ba (by omega) (.inl hx) hs
theorem vOf_len {I : List Nat} {L : List (Sig.NP Int)} {e : Nat} (_h : Ent U P V I pub e) (_hl : L.length = 2 * (nonces I).length) : (vOf o P V I L).Len (L.length, 0) := by
  refine ⟨?_, rfl⟩
  simp only [vOf, form, withKits, List.length_map, List.length_zipIdx]
/-- After round 2 has left: pub₂ holds the picks and the own entry. -/
theorem advance_one {pub₂ th : Vec} {y : RReply} {l : List (Sig.NP Int)} (c : PCtx U P k w pub hd) (h : Shown U P V pub)
    (hφ : P.phases[t]? = some φ ∧ φ.over = false ∧ φ.r = 1) (hl : phPicks o U P k w φ y = some l ∧ l.length = 2 * (nonces φ.I).length ∧ ∀ c ∈ l, Tern c.coeff)
    (hs : pub₂.size = pub.size) (h1 : Has pub₂ (data t) (l.flatMap encChal) ∧ Has pub₂ (data t + 1536) (body (vOf o P V φ.I l)))
    (e : ∀ z, z < 108800 → z < data t ∨ data t + 2048 ≤ z → rd pub₂ z = rd pub z) (ht : th.toList = bytesOf (phTh o φ y)) :
    Shown U { P with phases := P.phases.set t (phAfter o U P V k w φ y) } V (wr (splice pub₂ (entry t + 136) th) (entry t) 2) := by
  have hK : P.hd.K ≤ 32 := K_le c.ok c.batch.1
  have sz := c.size
  obtain ⟨_, t21, _, _, en⟩ := h.place hK ⟨by omega, c.bnd⟩ hφ.1
  have et : entry t = 18688 + 256 * t := rfl
  have dt : data t = 26880 + 2048 * t := rfl
  have st : th.size = 64 := by rw [size_of_toList ht]; simp [bytesOf]
  have pa := h.phases.2 t φ hφ.1
  have lv := pa.live hφ.2.1
  have z1 : (wr (splice pub₂ (entry t + 136) th) (entry t) 2).size = pub₂.size := by rw [size_wr, size_splice]
  have fr : ∀ z, z ≠ entry t → z < entry t + 136 ∨ entry t + 200 ≤ z → rd (wr (splice pub₂ (entry t + 136) th) (entry t) 2) z = rd pub₂ z :=
    fun z a b => by rw [rd_wr_ne a, rd_splice_out (by omega)]
  have y64 : ∀ z : Y, (bytesOf z).length = 64 := fun z => by simp [bytesOf]
  have vl := vOf_len (o := o) en hl.2.1
  have n4 := en.shape.2.2.1
  have bl : (body (vOf o P V φ.I l)).length ≤ 27 := by rw [length_body, vl.1, vl.2]; unfold lenP; have := hl.2.1; omega
  have ea : phAfter o U P V k w φ y = { φ with th := phTh o φ y, r := 2, sent := vOf o P V φ.I l, picks := l } := by
    simp only [phAfter, hl.1, hφ.2.2, if_true, Option.getD_some]
  rw [ea]
  refine h.set hK hφ.1 hφ.2.1 rfl ⟨by dsimp only; decide, by dsimp only; decide⟩ (z1.trans hs) (fun z a b c => (fr z (by omega) (by omega)).trans (e z a c))
    ⟨((fr _ (by omega) (by omega)).trans (e _ (by omega) (by omega))).trans pa.over,
      pa.same en.shape.1 (z1.trans hs) fun z _ _ => (fr z (by omega) (by omega)).trans (e z (by omega) (by omega)), fun _ => ?_⟩
  refine ⟨rd_wr_same (by rw [size_splice]; omega), lv.2.1.keep (z1.trans hs) fun z _ g => ?_, ?_, fun _ => ⟨hl.2.1, h1.1.keep z1 fun z _ _ => fr z (by omega) (by omega), hl.2.2⟩,
    fun _ => ⟨vl, h1.2.keep z1 fun z _ _ => fr z (by omega) (by omega)⟩, nofun⟩
  · rw [y64] at g; exact (fr z (by omega) (by omega)).trans (e z (by omega) (by omega))
  · show Has _ _ (bytesOf (phTh o φ y))
    rw [← ht]
    exact (Has.splice (by omega)).keep size_wr fun z _ _ => rd_wr_ne (by omega)
theorem advance_two {pub₂ : Vec} {y : RReply} (c : PCtx U P k w pub hd) (h : Shown U P V pub) (hφ : P.phases[t]? = some φ ∧ φ.over = false ∧ φ.r = 2)
    (hs : pub₂.size = pub.size) (e : ∀ z, z < 108800 → rd pub₂ z = rd pub z) :
    Shown U { P with phases := P.phases.set t (phAfter o U P V k w φ y) } V (wr pub₂ (entry t) 3) := by
  have hK : P.hd.K ≤ 32 := K_le c.ok c.batch.1
  have sz := c.size
  obtain ⟨_, t21, _, _, en⟩ := h.place hK ⟨by omega, c.bnd⟩ hφ.1
  have et : entry t = 18688 + 256 * t := rfl
  have dt : data t = 26880 + 2048 * t := rfl
  have pa := h.phases.2 t φ hφ.1
  have lv := pa.live hφ.2.1
  have z1 : (wr pub₂ (entry t) 3).size = pub.size := size_wr.trans hs
  have fr : ∀ z, z ≠ entry t → z < 108800 → rd (wr pub₂ (entry t) 3) z = rd pub z := fun z a b => (rd_wr_ne a).trans (e z b)
  have y64 : ∀ z : Y, (bytesOf z).length = 64 := fun z => by simp [bytesOf]
  have ea : phAfter o U P V k w φ y = { φ with r := 3 } := by
    simp only [phAfter, hφ.2.2, Nat.reduceEqDiff, if_false]
  obtain ⟨p1, p2, p3⟩ := lv.2.2.2.1 (by omega)
  have n4 := en.shape.2.2.1
  rw [ea]
  refine h.set hK hφ.1 hφ.2.1 rfl ⟨by dsimp only; decide, by dsimp only; decide⟩ z1 (fun z a b c => fr z (by omega) a)
    ⟨(fr _ (by omega) (by omega)).trans pa.over, pa.same en.shape.1 z1 fun z _ _ => fr z (by omega) (by omega), fun _ => ?_⟩
  exact ⟨rd_wr_same (by omega), lv.2.1.keep z1 fun z _ g => fr z (by omega) (by rw [y64] at g; omega),
    lv.2.2.1.keep z1 fun z _ g => fr z (by omega) (by rw [y64] at g; omega),
    fun _ => ⟨p1, p2.keep z1 fun z _ g => fr z (by omega) (by rw [length_chals] at g; omega), p3⟩, nofun, nofun⟩
end Threshold.JPf
