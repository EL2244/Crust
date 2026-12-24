import Nunatak.Engine.Proof.SimHop.A1Settle
/-! # The simulator and the compact simulator agree on live runs

The two hooks are tied (`hookTied`), so runs of the two hosts from their first states are matched, and on live ends the log of
signing and the count of slips agree (`compactAgree_of`), given the laws of the simulator's asks of the ideal preprocessing. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Links

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)

/-- The planted hook under the ideal preprocessing and the compact simulator's hook under the oracles are tied. -/
theorem hookTied (hP : PlantLaw) (hL : LateLaw) :
    HookTied c (TieA c a.2 (truePiece c s named) Fpr keys) (KnownAt c Fpr keys) (idealParties H E c a s named) (oracles H E)
      (Hook.planted (EW H E) c a Fpr keys named) (hookCompact H E Fpr c a s named keys) where
  congr := fun ⟨G, h⟩ z' e1 e2 e3 e4 => ⟨G, by rw [e1, e3, e4]; exact h.read_mono e2⟩
  hid := fun ⟨_, h⟩ => h.hiddenKeys.symm
  ora e y hy := tie_ora H E e y hy
  sid e hz rq := tie_sid H E hP e hz rq
  seeds e rq sd hn hr := tie_seeds H E e rq sd hn hr
  sign e x hx := tie_sign H E e x hx
  settle e seed rq sd hK hJ := tie_settle H E hL e seed rq sd hK hJ

theorem settles_compact : Settles (W := EW H E) c (hookCompact H E Fpr c a s named keys).settle := by
  intro seed rq sd z ps _ _ _ _ _
  simp only [hookCompact]
  split
  · exact Hosts.leaves_pure (by simp [ideal_eq])
  · exact fun ω => Hosts.leaves_pure (by simp [ideal_eq])

theorem tie_start : Tie c (TieA c a.2 (truePiece c s named) Fpr keys) (startPlanted : (RState F M × SimState F M) × _)
    startCompact := by
  refine ⟨rfl, rfl, RState.good_init c, ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => []⟩, rfl, rfl, rfl, rfl, rfl,
    ⟨List.nodup_nil, List.nodup_nil, nofun, nofun⟩, rfl, rfl, rfl, nofun, nofun, nofun, nofun, nofun, nofun,
    fun _ _ => ⟨rfl, rfl⟩⟩
end

/-- **Hop A1**, given the laws of the simulator's asks of the ideal preprocessing. -/
theorem compactAgree_of (hP : PlantLaw) (hL : LateLaw) : CompactAgree := by
  intro _ H E F M Fpr c a s named keys α p f hf
  refine ((hookTied H E Fpr c a s named keys hP hL).matchRun a.2 named (settles_compact H E Fpr c a s named keys) p
    (tie_start Fpr c a s named keys)).mean_eq fun r r' rr => ?_
  rcases rr with ⟨e1, e2, -, -, G, h⟩ | ⟨d, d'⟩
  · have hl : r'.2.1.2.proto.log = r.2.2.log := (congrArg Protocol.State.log h.proto :)
    have hs : r.2.1.1.slips = r'.2.1.1.slips := by rw [e2]; rfl
    simp only [seenPlanted, seenCompact, e1, hl, hs]
  · exact (hf _ _ _ (List.length_pos_iff.2 d)).trans (hf _ _ _ (List.length_pos_iff.2 d')).symm
end Nunatak.Engine.SimHop
