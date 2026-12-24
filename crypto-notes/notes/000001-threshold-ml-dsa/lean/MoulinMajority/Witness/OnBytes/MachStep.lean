import MoulinMajority.Witness.OnBytes.MachArc
import MoulinMajority.Witness.OnBytes.MachSStep1
import MoulinMajority.Witness.OnBytes.MachSStepAll
import MoulinMajority.Witness.OnBytes.MachSWide
import MoulinMajority.Witness.OnBytes.MachV
noncomputable section
namespace MoulinMajority.ByteMove.Run
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit

theorem machv_step_inl (S : Streams) (g : Oracles) (h : Bytes → Dig) (T : Table Tri) (wd : Sit → Vals) (hP : Plain T)
    (hS : S.Serve T wd) (l : Link Tri) (r p m e y z) (he : l.runBelow = .inl e)
    (ht : l.task = .keygen 0 ∨ ∃ key, key.committee = 0 ∧ l.task = .batch univ key 4) (h2 : l.n = 2 → l.seeds = []) (hr : l.sid.length = 64)
    (hd : (y, z) ∈ (fixed g ((StepCall.reply e r { p with named := if l.n = 1 then namedOf T l.party else fun _ => none }
      0 (if l.n = 23 ∧ l.task matches .keygen _ then wd l.party else 0)).answer ((machLow S g h).core m))).support) :
    ∃ m', (machLow S g h).act (.step l r p) m y m' ∧ (machLow S g h).core m' = z ∧ (machLow S g h).Keeps 0 m m' := by
  have hT := machv_oraTab S g h
  by_cases h1 : l.n = 1
  · rw [if_pos h1, if_neg (by omega)] at hd
    obtain ⟨nl, w, hn⟩ := arc_all (g := g) (h := h) m.1.2 m.2 hP hS ht hr h1
    exact ⟨(((), z), m.2), machs_step_one _ g hT T l e he r p h1 m.1.2 m.2 nl w hn y z hd, rfl, le_refl _, le_rfl⟩
  · rw [if_neg h1] at hd
    by_cases h23 : l.n = 23 ∧ l.task matches .keygen _
    · rw [if_pos h23] at hd
      obtain ⟨lo, e1, e2, w⟩ := arc_wide (g := g) (h := h) m.1.2 m.2 hS l.party
      have mk : l.task = .keygen 0 := ht.resolve_right fun ⟨_, _, e⟩ => by simp [e] at h23
      refine ⟨(((), z), lo), machs_step_wide _ g hT l e he r p h23.1 0 mk m.1.2 m.2 lo _ w y z hd, rfl, ?_, fun n hn => ?_⟩
      · show kit.m - m.2.2.2.length ≤ kit.m - lo.2.2.length + 0
        rw [e1]
        exact le_rfl
      · show (lo.1.names.getD n []).length = 64
        rw [e2]
        exact hn
    · rw [if_neg h23] at hd
      exact ⟨(((), z), m.2), machs_step_inl _ g hT l e he r p h1 h2 h23 m.1.2 m.2 y z hd, rfl, le_refl _, le_rfl⟩
end MoulinMajority.ByteMove.Run
