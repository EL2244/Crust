import MoulinMajority.Witness.OnBytes.HandStream
noncomputable section
namespace MoulinMajority.ByteMove.Wit
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Game Nothing)
variable {G : Setup}

def stepArcs (l : Link G) : Low G (List (Party G × PairStreams × PairStreams)) :=
  (((l.task.partyList ++ l.task.receiverList).erase l.party).filter fun j => l.n = 1 ∧ (¬ false = true ∨ j ∈ G.corrupt ∨ j ∈ l.apart)).mapM fun j =>
    (fun x y => (j, x, y)) <$> l.streamsFor j l.party j <*> l.streamsFor j j l.party

theorem hs_step (k : Kit G) (g : Tab k) (z z' : GameState G) (lo : (Lows k).σ) (l : Link G) (r : Broadcast G) (p : Private G) (e : ℕ)
    (he : l.runBelow = .inl e) (hn2 : l.n ≠ 2) (hn23 : ¬ (l.n = 23 ∧ l.task matches .keygen _)) (nl : List (Party G × PairStreams × PairStreams)) (said : Response G)
    (hnl : VWalk k g (z, lo) (stepArcs l) nl (z, lo))
    (hs : (said, z') ∈ (fixed (oraTab k g) ((StepCall.reply e r { p with named := (nl.lookup ·) } (fun c => ([] : List Pair).getD c 0) 0).answer z)).support) :
    (said, (((), z'), lo)) ∈ (fixed g (Hop.raise (handler k (.step l r p) (((), z), lo)))).support := by
  apply handler_of_vwalk
  obtain ⟨seat, t, parts, at', first, keys, nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he hn2 hn23
  subst he
  show VWalk k g (z, lo) (stepArcs _ >>= fun named => _) said (z', lo)
  refine hs_vwalk_bind k g hnl ?_
  simp only [hn2, false_and, if_false]
  simp only [pure_bind]
  rw [if_neg]
  · exact vwalk_ask k g (st' := (z', lo)) (r := said)
      (lowH_bare_point k g (StepCall.reply e r { p with named := (nl.lookup ·) } (fun c => ([] : List Pair).getD c 0) 0) z lo said z' hs)
      (vwalk_ret k g (z', lo) said)
  · exact fun hc => hn23 ⟨hc.1, hc.2.1⟩
end MoulinMajority.ByteMove.Wit
