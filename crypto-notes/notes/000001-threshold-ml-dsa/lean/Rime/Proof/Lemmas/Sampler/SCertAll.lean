import Rime.Proof.Lemmas.Sampler.SCertLightS
import Rime.Proof.Lemmas.Sampler.SCertR00
import Rime.Proof.Lemmas.Sampler.SCertR01
import Rime.Proof.Lemmas.Sampler.SCertR02
import Rime.Proof.Lemmas.Sampler.SCertR03
import Rime.Proof.Lemmas.Sampler.SCertR04
import Rime.Proof.Lemmas.Sampler.SCertR05
import Rime.Proof.Lemmas.Sampler.SCertR06
import Rime.Proof.Lemmas.Sampler.SCertR07
import Rime.Proof.Lemmas.Sampler.SCertR08
import Rime.Proof.Lemmas.Sampler.SCertR09
import Rime.Proof.Lemmas.Sampler.SCertR10
import Rime.Proof.Lemmas.Sampler.SCertR11
import Rime.Proof.Lemmas.Sampler.SCertR12
import Rime.Proof.Lemmas.Sampler.SCertR13
import Rime.Proof.Lemmas.Sampler.SCertR14
import Rime.Proof.Lemmas.Sampler.SCertR15
import Rime.Proof.Lemmas.Sampler.SCertR16
import Rime.Proof.Lemmas.Sampler.SCertR17
import Rime.Proof.Lemmas.Sampler.SCertR18
import Rime.Proof.Lemmas.Sampler.SCertR19
import Rime.Proof.Lemmas.Sampler.SCertR20
import Rime.Proof.Lemmas.Sampler.SCertR21
import Rime.Proof.Lemmas.Sampler.SCertR22
import Rime.Proof.Lemmas.Sampler.SCertR23
import Rime.Proof.Lemmas.Sampler.SCertR24
import Rime.Proof.Lemmas.Sampler.SCertR25
import Rime.Proof.Lemmas.Sampler.SCertR26
import Rime.Proof.Lemmas.Sampler.SCertR27
import Rime.Proof.Lemmas.Sampler.SCertR28
import Rime.Proof.Lemmas.Sampler.SCertR29
import Rime.Proof.Lemmas.Sampler.SCertR30
import Rime.Proof.Lemmas.Sampler.SCertR31
import Rime.Proof.Lemmas.Sampler.SCertR32
import Rime.Proof.Lemmas.Sampler.SCertR33
import Rime.Proof.Lemmas.Sampler.SCertR34
import Rime.Proof.Lemmas.Sampler.SCertR35
import Rime.Proof.Lemmas.Sampler.SCertR36
import Rime.Proof.Lemmas.Sampler.SCertR37
import Rime.Proof.Lemmas.Sampler.SCertR38
import Rime.Proof.Lemmas.Sampler.SCertR39
import Rime.Proof.Lemmas.Sampler.SCertR40
import Rime.Proof.Lemmas.Sampler.SCertR41
import Rime.Proof.Lemmas.Sampler.SCertR42
import Rime.Proof.Lemmas.Sampler.SCertR43
import Rime.Proof.Lemmas.Sampler.SCertTable

namespace Rime.Lemmas.Sampler.S.Cert
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

def HeavySound : Prop := ∀ m : List ℕ, (S.K.heavy m).1 = true →
  SumsOK m (S.K.heavy m).2.1 (S.K.heavy m).2.2

theorem full_sound_of (hs : HeavySound) (m : List ℕ) (rows : List (ℕ × ℕ)) (h : full m rows = true) :
    ∀ p ∈ rows, CertAt m p.1 p.2 := by
  unfold full at h
  rw [Bool.and_eq_true] at h
  exact light_sound m _ _ rows (hs m h.1) h.2

def groups : List (List ℕ × List (ℕ × ℕ)) := grp00 ++ (grp01 ++ (grp02 ++ (grp03 ++ (grp04 ++ (grp05 ++ (grp06 ++ (grp07 ++ (grp08 ++ (grp09 ++ (grp10 ++ (grp11 ++ (grp12 ++ (grp13 ++ (grp14 ++ (grp15 ++ (grp16 ++ (grp17 ++ (grp18 ++ (grp19 ++ (grp20 ++ (grp21 ++ (grp22 ++ (grp23 ++ (grp24 ++ (grp25 ++ (grp26 ++ (grp27 ++ (grp28 ++ (grp29 ++ (grp30 ++ (grp31 ++ (grp32 ++ (grp33 ++ (grp34 ++ (grp35 ++ (grp36 ++ (grp37 ++ (grp38 ++ (grp39 ++ (grp40 ++ (grp41 ++ (grp42 ++ (grp43)))))))))))))))))))))))))))))))))))))))))))

theorem groups_ok : ∀ g ∈ groups, full g.1 g.2 = true := by
  intro g hg
  simp only [groups, List.mem_append] at hg
  rcases hg with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact grp00_ok g h
  · exact grp01_ok g h
  · exact grp02_ok g h
  · exact grp03_ok g h
  · exact grp04_ok g h
  · exact grp05_ok g h
  · exact grp06_ok g h
  · exact grp07_ok g h
  · exact grp08_ok g h
  · exact grp09_ok g h
  · exact grp10_ok g h
  · exact grp11_ok g h
  · exact grp12_ok g h
  · exact grp13_ok g h
  · exact grp14_ok g h
  · exact grp15_ok g h
  · exact grp16_ok g h
  · exact grp17_ok g h
  · exact grp18_ok g h
  · exact grp19_ok g h
  · exact grp20_ok g h
  · exact grp21_ok g h
  · exact grp22_ok g h
  · exact grp23_ok g h
  · exact grp24_ok g h
  · exact grp25_ok g h
  · exact grp26_ok g h
  · exact grp27_ok g h
  · exact grp28_ok g h
  · exact grp29_ok g h
  · exact grp30_ok g h
  · exact grp31_ok g h
  · exact grp32_ok g h
  · exact grp33_ok g h
  · exact grp34_ok g h
  · exact grp35_ok g h
  · exact grp36_ok g h
  · exact grp37_ok g h
  · exact grp38_ok g h
  · exact grp39_ok g h
  · exact grp40_ok g h
  · exact grp41_ok g h
  · exact grp42_ok g h
  · exact grp43_ok g h

theorem cover_bool : (table.all fun r => groups.any fun g =>
    (g.1 == r.1) && g.2.any fun p => p == (r.2.1, r.2.2)) = true := by decide +kernel

theorem cert_all_of (hs : HeavySound) : ∀ r ∈ table, CertAt r.1 r.2.1 r.2.2 := by
  intro r hr
  have h := cover_bool
  rw [List.all_eq_true] at h
  obtain ⟨g, hg, hgr⟩ := List.any_eq_true.1 (h r hr)
  rw [Bool.and_eq_true, beq_iff_eq] at hgr
  obtain ⟨h1, h2⟩ := hgr
  obtain ⟨p, hp, hpr⟩ := List.any_eq_true.1 h2
  rw [beq_iff_eq] at hpr
  have := full_sound_of hs g.1 g.2 (groups_ok g hg) p hp
  rw [h1, hpr] at this
  exact this

end Rime.Lemmas.Sampler.S.Cert
