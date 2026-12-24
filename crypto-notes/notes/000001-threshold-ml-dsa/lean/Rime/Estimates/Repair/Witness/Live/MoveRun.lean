import Rime.Estimates.Repair.Witness.Live.KeyRun
import Rime.Estimates.Repair.Witness.Live.MoveSteps
noncomputable section
namespace Rime.Estimates.Repair.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Rime.Estimates.Live (honest vk0 mem_honest goes_one)
variable [M : Caps] {y : Toy} (T : Signer y.G)
def mst (b : List (Group y.G × Held y.G)) (h : List (Home y.G)) (pr : List (ℕ × Dig × Party y.G))
    (sh : List (Dig × Party y.G × y.G.W.kem.EK)) (gf : List (Gift y.G)) (tk : ℕ) : State T :=
  ⟨toySeed y.n, vk0 y, some (p0 y), [], stage fun _ => none, b, fun _ => T.empty, [], more0, h, pr, sh, gf, tk⟩
variable {T} {sess : (x : T.P) → T.A x} {fips : Bytes → Out}
omit M in
theorem group0_gid : (group0 y).gid = 0 := rfl
omit M in
theorem val_def {α : Type} (g : (z : Ora T) → z.Ans) (p : Y T α) : ev g p.run = val g p := rfl
theorem ev_publish (k) (q : Party y.G) (hk : k < M.devices) (hq : Honest q) {pr pr'} (hp : addPair pr (k, 0, q) = some pr') (b h sh gf tk) :
    ev (toyTable T sess fips) (answer (.publish k (rec0 y) q) (mst T b h pr sh gf tk)) =
      (some (), mst T b h pr' ((0, q, ()) :: sh) gf tk) := by
  rw [answer.eq_def]
  simp only [ev_map, val_def, mst, val_bind, val_need, val_test, if_pos (And.intro hk hq), val_check, Option.bind_some,
    group0_gid, hp, val_pure]
  rfl
theorem ev_give (hy : y.Fit) (n : ℕ) (q : Party y.G) (hq : Honest q) {b h pr sh gf tk} (a : Held y.G) (hm : Home y.G)
    (hb : b[n]? = some (group0 y, a)) (hh : h[n]? = some hm) (hsh : (0, q, ()) ∈ sh)
    {gf'} (hg : addGift gf (hm, 0, a.i, q, ()) = some gf') (ha : a.seed = fun _ => 0) (hc : common a.i q ≠ []) :
    ev (toyTable T sess fips) (answer (.give n q ()) (mst T b h pr sh gf tk)) =
      (some (parcelOf a.i q), mst T b h pr sh gf' tk) := by
  rw [answer.eq_def]
  simp only [mst, hb, hh, if_pos hq, group0_gid, hg, Option.filter_some, hsh, decide_true, if_true, ev_map, val_def,
    val_give hy _ _ _ a ha hc]
def offer (q : Party y.G) (ps : List (Party y.G × Parcel y.G)) : List (PieceSet y.G × Key) :=
  (ps.filter fun b => b.2.2.length = (common b.1 q).length).flatMap fun b => (common b.1 q).zip (hide (G := y.G) b.2.2 (fun _ => padv b.1))
omit M in
theorem val_offer (hy : y.Fit) (gid) (q : Party y.G) (dk ps) : val (toyTable T sess fips) (offered gid q dk ps) = some (offer q ps) :=
  val_offered hy gid q dk ps
theorem ev_take (hy : y.Fit) (k : ℕ) (q : Party y.G) (ps) (hk : k < M.devices) (hq : Honest q) (hl : ps.length ≤ y.n)
    {b h pr sh gf tk} (ht : tk < M.restores) {pr'} (hp : addPair pr (k, 0, q) = some pr') :
    ev (toyTable T sess fips) (answer (.take k (rec0 y) q ps) (mst T b h pr sh gf tk)) =
      match found q (passed (offer q ps) ((offer q ps).map fun z => okv z.2)) with
      | some f => ((val (toyTable T sess fips) (rebox (more0 k) 0 q (pub0 y) f), (offer q ps).map fun z => okv z.2,
          if (val (toyTable T sess fips) (rebox (more0 k) 0 q (pub0 y) f)).isSome then [] else f), mst T b h pr' sh gf (tk + 1))
      | none => ((none, (offer q ps).map fun z => okv z.2, []), mst T b h pr' sh gf (tk + 1)) := by
  rw [answer.eq_def]
  simp only [ev_map, val_def, mst, val_bind, val_need, val_test, if_pos (And.intro hk hq), val_check, Option.bind_some,
    group0_gid, if_pos (And.intro hl ht), hp]
  rw [show (rec0 y).publicValues = pub0 y from rfl, show val (toyTable T sess fips) (repairKem (more0 k) 0 q) = some ((), ()) from rfl,
    Option.bind_some, val_offer hy, Option.bind_some, val_tested hy, Option.bind_some]
  cases found q (passed (offer q ps) ((offer q ps).map fun z => okv z.2)) with
  | none => rfl
  | some f => simp only [val_lift, ev_map, val_def, Option.getD_some]; rfl
theorem ev_reload (hy : y.Fit) (k : ℕ) (q : Party y.G) (hk : k < M.devices) (hq : Honest q) (hr : Ready T sess q) {b h pr sh gf tk} :
    ev (toyTable T sess fips) (answer (.reload k (rec0 y) q (cert0 y q).1) (mst T b h pr sh gf tk)) =
      ((true, []), mst T (b ++ [(group0 y, held0 y q)]) (h ++ [.inr k]) pr sh gf tk) := by
  rw [answer.eq_def]
  simp only [ev_map, val_def, mst, val_bind, val_need, val_test, if_pos (And.intro hk hq), Option.bind_some, val_reopen]
  rw [show (rec0 y).publicValues = pub0 y from rfl]
  simp only [val_lift, ev_map, val_def, keys_zero, val_load hy, if_pos hr, Option.getD_some, Option.isSome_some,
    Option.toList_some, List.map_cons, List.map_nil, if_true]
end Rime.Estimates.Repair.Live
