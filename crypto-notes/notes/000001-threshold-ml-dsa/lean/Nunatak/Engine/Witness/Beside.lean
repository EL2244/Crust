import Nunatak.Engine.Proof.Delivers.Top
/-! # Witnesses for a batch beside a corrupt signer

The honest signer can run each well-formed plan with no old nonce, and after a delivery a plan that names a nonce of that
batch (`runs_first`, `runs_again`). With one corrupt signer and one schedule, the honest run is not refused at the fifth level with
probability 1 if the signer flips no bit, and with probability at most `2^-256` over `2^256` elements if it flips one
(`control_beside`). A false tag on a true coin meets the premise of `FalseCoinRefused` under every key (`false_tag`). -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Finset Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section
variable {F : Field₂} {M : EtaMac} (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
theorem runs_first (z : RState F M) (st : Protocol.State M) {plan : Plan} (ok : plan.Ok) (old : plan.old = []) (i : Signer) :
    Runs Fpr key z st plan i := ⟨ok, by simp [old]⟩
theorem runs_again {A : Mat} {piece : Party → ModPair} {i : Signer} {rq : Request} {sd : Sid} {z z' : RState F M}
    {st st' : Protocol.State M} (d : DeliveredTo Fpr key A piece i rq sd z st z' st') (h : 0 < rq.plan.fresh) :
    Runs Fpr key z' st' ⟨rq.plan.roles, 0, [(sd, 0)], [0]⟩ i :=
  ⟨by simp [Plan.Ok, Plan.nonces], fun x hx => by obtain rfl := List.mem_singleton.1 hx; exact d.fresh 0 h⟩
end

/-- **The control.** Take a field of `2^256` elements, a first batch on a well-formed plan, and either signer corrupt. The event is
that the honest run does not fail at the fifth level of the corrupt signer's proof. It has probability 1 if the signer
changes nothing, and probability at most `2^-256` if it flips the top bit of `ŵ₁` at the first coordinate of the first attempt. -/
theorem control_beside [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (hF : Fintype.card F.E = 2 ^ 256)
    (M : EtaMac) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (me : Signer) (n : B32) (plan : Plan) (ok : plan.Ok) (old : plan.old = []) :
    let W : World := .plain H expandA
    let chance (change : Change F M) := W.Pr ((fun r => ¬ RefusedWith (fun x => (Inputs.levelsIn x).length = 4) (RState.init F M)
      ⟨[], [], [], []⟩ r) <$> playBeside Fpr key W a s piece me n change plan (RState.init F M) ⟨[], [], [], []⟩)
    chance (fun _ _ b => b) = 1 ∧ chance (flipLast 0 ⟨0, by decide⟩) ≤ 1 / 2 ^ 256 := by
  intro W chance
  constructor
  · refine pr_of_leaves W.env (leaves_mono (besideDelivers_holds W F M Fpr key a s piece me n plan _ _
      (runs_first Fpr key _ _ ok old _)) ?_)
    rintro r ⟨rq, sd, b, -, -, h⟩ ⟨_, -, -, -, h4, -⟩
    have := (h (unused_init sd)).2.settled
    rw [h4] at this
    exact absurd this (by simp)
  · refine (falseHalfRefused_holds H expandA F M Fpr key a s piece me n plan 0 _ _ _ (runs_first Fpr key _ _ ok old _)
      (List.length_pos_iff.2 ok.2.2.2.1)).trans_eq ?_
    rw [hF, Nat.cast_pow, Nat.cast_ofNat]

/-- A signer that adds 1 to the tag of coin `k` is refused there on every path, whatever the key of the tags. -/
theorem false_tag [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
    (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (me : Signer) (n : B32) (plan : Plan) (k : ℕ) (z : RState F M)
    (st : Protocol.State M) (h : Runs Fpr key z st plan (1 - me)) (hk : k < 5) :
    Leaves (RefusedWith (fun x => (Inputs.coinsIn x).length = k) z st)
      (playBeside Fpr key W a s piece me n (shiftCoin k (0, 1)) plan z st) := by
  refine leaves_mono (falseCoinRefused_holds W F M Fpr key a s piece me n plan k (0, 1) z st h hk) ?_
  rintro r ⟨rq, sd, ok, -, h⟩
  obtain ⟨run, h1, h2, h3, h4⟩ := h (by simp)
  exact ⟨run, h1, h2, h3.1, h4⟩
end Nunatak.Engine.Delivery
