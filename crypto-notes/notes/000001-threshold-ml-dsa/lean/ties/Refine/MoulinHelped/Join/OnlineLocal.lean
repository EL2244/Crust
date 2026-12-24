import Refine.MoulinHelped.Join.OnlineWire
import Refine.MoulinHelped.Join.SettleLocal
open MoulinHelped
noncomputable section
namespace Refine.Helped
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} (X : Tables)

/-- The state in which an online phase begins. -/
def onlineHere (H : Here G) (ts' msg : Bytes) (kind : Fin 256) (d : ℕ → Moulin.Fp) : Here G :=
  { H with l := onlineLink H.l 0 (List.ofFn (X.fn (.hash (encode (label "sign" :: [H.l.digest, ts', msg, [kind]]))))) ts'.tail.length (decide (kind = 1)),
           full := 0, asked := ts'.tail, masked := d }
theorem online_local (K : Kem) (keep : OutputShares) (pool : ReadyBatch) (data : Bytes) (H : Here G) (L : Line)
    (sid ts' msg : Bytes) (kind : Fin 256) (hdec : decodeParts data = some [sid, ts', msg, [kind]])
    (hr : sid = H.l.sid ∧ ts' = counted (ts'.tail.map (·.val)) ∧ (kind = 1 ∨ kind = 2) ∧ (ts'.tail.map (·.val)).length ∈ Icc 1 32 ∧
      (ts'.tail.map (·.val)).Pairwise (· < ·) ∧ (∀ τ ∈ ts'.tail.map (·.val), pool.image τ ≠ none) ∧ (decide (kind = 1) → H.l.party ∈ H.l.task.signers)) :
    next X (Run.prog (onlineRun K keep pool data) H) L =
      next X (Run.prog (if decide (kind = 1) then (fun | Last.done _ => .done false | .last m => .last m) <$>
          lateShort K keep (serve keep) (fastSigning H.l.task H.l.party pool (ts'.tail.map (·.val)) msg)
        else late K keep (serve keep) (signingHere H.l.task H.l.party pool (ts'.tail.map (·.val)) msg)) (onlineHere X H ts' msg kind pool.maskedKey)) L := by
  unfold onlineRun
  rw [next_run_bind, (endsR_get (X := X) H L).2]
  try dsimp only
  simp only [hdec]
  rw [next_run_bind, (endsR_lift (X := X) (endsP_need_pos .refused L hr)).2]
  try dsimp only
  have hh : EndsP X (hashAt "sign" [H.l.digest, ts', msg, [kind]]) L (.ok (List.ofFn (X.fn (.hash (encode (label "sign" :: [H.l.digest, ts', msg, [kind]])))))) L :=
    by unfold hashAt; exact endsP_map (X := X) (endsP_query (X := X) (ends_fn (X := X) (.hash (encode (label "sign" :: [H.l.digest, ts', msg, [kind]]))) L)) List.ofFn
  rw [next_run_bind, (endsR_lift (X := X) hh).2]
  try dsimp only
  rw [next_run_bind, (endsR_set (X := X) H _ L).2]
  rfl

theorem online_head (K : Kem) (keep : OutputShares) (t : MoulinHelped.Task G) (i : Party G) (pool : ReadyBatch) (ts : List ℕ) (msg : Bytes)
    (s : State G) (a : OnlineRun G) (H : Here G) (L : Line)
    (Kw : (Ask.spend pool.key pool.A msg).Ans → Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G Bool)
    (hK : signingHere t i pool ts msg = .ask (.spend pool.key pool.A msg) (fun mu => .send { echo := t.parties } (Kw mu))) :
    next X (Run.prog (late K keep (serve keep) (signingHere t i pool ts msg)) H) L =
      next X (Run.prog (late K keep (serve keep) (.send { echo := t.parties } (Kw (Tables.valueOf X.ora (s.serve a (.spend pool.key pool.A msg))).1)) >>= pure) H) L := by
  rw [hK, bind_pure]
  have e : late K keep (serve keep) (.ask (.spend pool.key pool.A msg) (fun mu => .send { echo := t.parties } (Kw mu))) =
      serve keep (.spend pool.key pool.A msg) >>= fun y => late K keep (serve keep) (.send { echo := t.parties } (Kw y)) := rfl
  rw [e, next_run_bind, (serve_ends X keep s a _ (fun _ _ h => by cases h) H L).2]
end Refine.Helped
