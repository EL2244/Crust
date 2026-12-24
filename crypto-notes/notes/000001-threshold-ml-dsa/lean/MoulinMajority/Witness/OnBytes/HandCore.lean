import MoulinMajority.Witness.OnBytes.Low
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

theorem hand_look (k : Kit G) (m : (Mid G).σ) (lo : (Lows k).σ) :
    handler k .look (m, lo) = .ret ((m.2.2.runs.map (·.log.head?.elim .other (·.1.step)), m.2.2.stored.map fun y => (y.1, y.2.1)), m, lo) :=
  rfl

theorem hand_look_point (k : Kit G) (g : Tab k) (m : (Mid G).σ) (lo : (Lows k).σ) :
    ((m.2.2.runs.map (·.log.head?.elim .other (·.1.step)), m.2.2.stored.map fun y => (y.1, y.2.1)), (m, lo)) ∈
      (fixed g (Hop.raise (handler k .look (m, lo)))).support := by
  rw [hand_look]
  exact (PMF.mem_support_pure_iff _ _).2 rfl

theorem hand_vault_step (l : Link G) (e : ℕ) (he : l.runBelow = .inl e) (r : Broadcast G) (p : Private G) (h1 : l.n ≠ 1)
    (h2 : l.n = 2 → l.seeds = []) (h23 : l.n ≠ 23) :
    Vault.answer false (.step l r p) = bare (.reply e r { p with named := fun _ => none } (fun _ => 0) 0) := by
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he h1 h2 h23
  subst he
  by_cases hn : n = 2
  · subst hn
    have hs := h2 rfl
    subst hs
    simp only [Vault.answer, Sum.elim_inl, h1, h23, false_and, if_false, and_false, decide_false, List.filter_false,
      List.mapM_nil, pure_bind, List.zipIdx_nil, ite_self]
    rfl
  · simp only [Vault.answer, Sum.elim_inl, h1, hn, h23, false_and, if_false, and_false, decide_false, List.filter_false,
      List.mapM_nil, pure_bind]
    rfl
end MoulinMajority.ByteMove.Wit
