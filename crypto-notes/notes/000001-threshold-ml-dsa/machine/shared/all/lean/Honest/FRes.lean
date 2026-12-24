import Honest.FGen
import Model.PB.RaAlg
/-! An honest resharing. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
open Sig.Assemble (toq matVec)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section

theorem fit_down {F : Type} [Lean.Grind.Field F] {pt : Place → F} (hp : ∀ j, pt (j - 128) = pt j) {f : Nat} {N : List Place} {y : Place → F} {v : F}
    (h : Fit pt f N y v) : Fit pt f (N.map (· - 128)) (fun i => y (i + 128)) v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g, h1, fun i hi => ?_, h3⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
  have : j - 128 + 128 = j := by apply Fin.ext; rw [Fin.val_add, Fin.val_sub]; have := j.isLt; simp; omega
  show y (j - 128 + 128) = _
  rw [this, hp, h2 j hj]
theorem reshare_ok (eng : EngR) : Reshare := by
  intro o U C y k x snd hk ap kh nm R s kept _ kem
  obtain ⟨sh, kt, tt, F, fit, fs⟩ := kept
  have ok : R.Ok := snd.1.1
  have hk' : R.kind = .reshare := hk
  have old : ∀ i ∈ R.S, (C.start o U i).2.pk = (F i).pk := fun i hi => by
    show ((C.file i).map (·.pk)).getD _ = _
    rw [(fs i hi).1]; rfl
  have g : C.Good o U := ⟨snd, fun _ => ap, fun i hi j hj ne hn => by
    unfold keyPlaces at hn; rw [hk'] at hn; simp only [] at hn
    by_cases c : i ∈ R.S
    · rw [if_pos c] at hn
      have c' : j ∈ R.S := (List.mem_append.1 hj).resolve_right hn
      rw [old i c, old j c']; exact ((fs i c).2.2.2.2 j c' ne).1
    · rw [if_neg c] at hn; exact absurd (List.mem_filter.2 ⟨hj, by simpa using ne⟩) hn, kem⟩
  have key : ∀ i ∈ R.S, C.key o U i = (F i).share := fun i hi => by
    have m := start_me g (List.mem_append_left _ hi)
    show (if (C.start o U i).2.i ∈ R.S then ((C.file i).map (·.share)).getD .nil else .nil) = _
    rw [m, if_pos hi, (fs i hi).1]; rfl
  obtain ⟨dn, out⟩ := done_reshare eng g hk (κ := keySec x) (fun i hi => by rw [key i hi]; exact (fs i hi).2.2.2.1)
    ⟨fun n => (fit.1 n).congr fun i hi => by simp only [key i hi], fun n => (fit.2 n).congr fun i hi => by simp only [key i hi]⟩
  have i5 : inner R = 5 := (inner_vals ok).2.2 hk'
  have gN : grp R = R.N := by unfold grp; rw [if_pos hk']
  have r7 : rounds R = 7 := by unfold rounds; rw [hk']
  obtain ⟨P, hP⟩ := dn.pick
  have dcs := dn.cs; have drid := dn.rid
  rw [show inner (U.par C.hd) = 5 from i5] at hP dcs drid
  have W := fun j hj => write_step g (n := 6) (by have : inner (U.par C.hd) = 5 := i5; omega) (by have : rounds (U.par C.hd) = 7 := r7; omega) drid
    (by unfold post; rw [show (U.par C.hd).kind = .reshare from hk]) (P := P) (k := k) (d := ((session o U C 6).rs.cs.getD 2 .nil).sum) (Or.inl hk)
    (fun j hj => by
      obtain ⟨a, b, -, -, e⟩ := hP j hj
      refine ⟨a, b, e.trans ?_⟩
      unfold Spec.passed; rw [a.hd, hk]; simp only [kh]) (j := j) hj
  rw [show grp (U.par C.hd) = R.N from gN] at W hP
  have hi : ∀ j ∈ R.N, 128 ≤ j.val := (ok.N_ok hk').2.2.1
  have up : ∀ j : Place, j - 128 + 128 = j := fun j => by apply Fin.ext; rw [Fin.val_add, Fin.val_sub]; have := j.isLt; simp; omega
  have notS : ∀ j ∈ R.N, j ∉ R.S := fun j hj c => by have := ok.S_old j c; have := hi j hj; omega
  let d := ((session o U C 6).rs.cs.getD 2 .nil).sum
  have sto : ∀ j ∈ R.N, E2E.stored .reshare (P j).out d =
      E2E.stored .reshare (shr R (C.mat o) (C.om o U) (C.key o U) (C.side o U) j) ((C.play o U 5).cs.getD 2 .nil).sum := fun j hj => by
    rw [(hP j hj).2.2.1]
    have st : R.stop j = 5 := by unfold Par.stop; rw [if_pos hk', if_neg (notS j hj)]
    have : d = ((C.play o U 5).cs.getD 2 .nil).sum := by rw [← dcs]
    rw [this]; congr 1
    unfold shr Par.out; rw [st]; simp only [show (U.par C.hd).kind = .reshare from hk, hk']; rfl
  refine ⟨(session o U C 6).rs.th, ⟨sh, kt, tt, fun i => ⟨(session o U C 6).rs.th, k, E2E.stored .reshare (P (i + 128)).out d, fun l => C.pk o U (i + 128) (l + 128)⟩,
    ⟨fun n => fit_down (y := fun j => (E2E.stored .reshare (P j).out d).sec.p n) PB.Ra.pt_down ((out.1 n).congr fun j hj => by simp only [sto j hj]; rfl),
     fun n => fit_down (y := fun j => (E2E.stored .reshare (P j).out d).sec.q n) PB.Ra.pt_down ((out.2 n).congr fun j hj => by simp only [sto j hj]; rfl)⟩,
    fun i hi' => ?_⟩, fun j hj => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi'
    refine ⟨?_, rfl, rfl, by simp only []; exact PB.stored_len .reshare _ _, fun l hl ne => ?_⟩
    · show (session o U C (6 + 1)).file (j - 128 + 128) = _
      simp only [up]; rw [(W j hj).2.1, hk]; simp only [if_true]; rfl
    · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hl
      have ne' : j' ≠ j := fun e => ne (by rw [e])
      show C.pk o U (j - 128 + 128) (j' - 128 + 128) = C.pk o U (j' - 128 + 128) (j - 128 + 128) ∧ Octs 64 (C.pk o U (j - 128 + 128) (j' - 128 + 128))
      rw [up, up]
      refine ⟨pk_symm g (List.mem_append_right _ hj) (List.mem_append_right _ hj') ne', pk_new g (List.mem_append_right _ hj) ?_⟩
      unfold keyPlaces; rw [show (U.par C.hd).kind = .reshare from hk]; simp only []
      rw [if_neg (notS j hj)]; exact List.mem_filter.2 ⟨List.mem_append_right _ hj', by simpa using ne'⟩
  · show (session o U C (6 + 1)).out j = _
    rw [(W j hj).1, nm]
    unfold partyAt; rw [dif_neg (by have := hi j hj; omega)]
end
end Threshold.Moulin.Hon
