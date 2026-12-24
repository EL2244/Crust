import MoulinMajority.Witness.PackedOnBytes.ReachWMachSStop
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.Approvals (Does)

theorem machs_vwalk_map {β γ : Type} (tab : Wit.Tab kit) {st st' : GameState Tri × (Lows kit).σ}
    {P : Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) β} (f : β → γ) {a : β} (h : VWalk kit tab st P a st') :
    VWalk kit tab st (f <$> P) (f a) st' := by
  rw [map_eq_bind_pure_comp]
  exact machs_vwalk_bind tab h (vwalk_ret kit tab _ _)

theorem machs_shows' {ι : Type} (tab : Wit.Tab kit) (z : GameState Tri) (lo : (Lows kit).σ) (f : ι → ℕ) (cs : List ι) :
    VWalk kit tab (z, lo) (cs.mapM fun c => safely (.disclose (f c) [])) (cs.map fun c => lo.1.names.getD (f c) []) (z, lo) := by
  induction cs with
  | nil => exact vwalk_ret kit tab _ _
  | cons c cs ih =>
    rw [List.mapM_cons]
    exact machs_vwalk_bind tab (machs_show tab z lo (f c)) (machs_vwalk_bind tab ih (vwalk_ret kit tab _ _))

theorem machs_stop (tab : Wit.Tab kit) (g : Oracles) (hT : oraTab kit tab = g) (l : Link Tri) (e : ℕ) (he : l.runBelow = .inl e)
    (z : GameState Tri) (lo : (Lows kit).σ) (keys : Sit → PairStreams × PairStreams) (d : ℕ → Pair) (z' : GameState Tri)
    (hd : Does g (.abort e) z (.disclosed keys d) z') :
    (some ((List.range l.seeds.length).flatMap (fun c => lo.1.names.getD (l.seeds.getD c 0) []) ++
      (l.task.partners l.party).flatMap fun j => lo.1.names.getD (l.runs j) []), (((), z'), lo)) ∈
      (fixed tab (Hop.raise (Wit.handler kit (.abort l) (((), z), lo)))).support := by
  apply handler_of_vwalk
  obtain ⟨seat, t, parts, at', first, keys', nonce, rid, dg, nu, seeds, sent, runs, apart, n, start, tries, live, taken, last,
    audited, open'⟩ := l
  dsimp only at he
  subst he
  refine vwalk_ask kit tab (y := Sum.inl (StepCall.move (Move.abort e))) (r := (Response.disclosed keys d : Response Tri)) (st' := (z', lo)) ?_ ?_
  · apply lowH_bare_point
    rw [hT]
    exact hd
  · show VWalk kit tab (z', lo) ((fun x y => some (x ++ y)) <$> Link.discloseSeeds false _ (List.range seeds.length) d <*>
      Link.discloseKeys false _ keys) _ _
    rw [seq_eq_bind_map]
    refine machs_vwalk_bind (st' := (z', lo))
      (a := fun y => some ((List.range seeds.length).flatMap (fun c => lo.1.names.getD (seeds.getD c 0) []) ++ y)) tab
      (machs_vwalk_map (st := (z', lo)) (st' := (z', lo)) tab _ ?_) (machs_vwalk_map (st := (z', lo)) (st' := (z', lo)) tab _ ?_)
    · exact machs_vwalk_map tab _ (machs_shows' tab z' lo (fun c => seeds.getD c 0) _)
    · exact machs_vwalk_map tab _ (machs_shows' tab z' lo runs _)
end MoulinMajority.ByteMove.PkWit.R5
