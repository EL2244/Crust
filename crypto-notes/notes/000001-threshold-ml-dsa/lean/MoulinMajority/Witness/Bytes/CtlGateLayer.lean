import MoulinMajority.Proof.Approvals.JoinCount
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} (k : Kit G)

theorem gg_get (d : Hosts G) : (get : D G (Hosts G)) d = .ret (some d, d) := rfl
theorem gg_fail {β : Type} (d : Hosts G) : (failure : D G β) d = .ret (none, d) := rfl
theorem gg_pure {β : Type} (b : β) (d : Hosts G) : (pure b : D G β) d = .ret (some b, d) := rfl
theorem gg_ret_bind {Q β γ : Type} {R : Q → Type} (a : β) (f : β → Prog Q R γ) : (Prog.ret a : Prog Q R β).bind f = f a := rfl

def ggRestarted (h : Party G) (d : Hosts G) : Hosts G := { d with
  grants := d.grants.filter (·.host ≠ h), approved := d.approved.filter (·.1 ≠ h)
  traces := d.traces.map fun τ => { τ with live := τ.live && k.host τ.party ≠ h } }
theorem gg_restart (h : Party G) (d : Hosts G) : Approvals.answer k (.inl (.restart h)) d = .ret (some (), ggRestarted k h d) := rfl

theorem gg_dead (c : ℕ) (a b : Bytes) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = false) :
    Approvals.answer k (.inr (.reply c a b)) d = .ret (none, d) := by
  show respond k c a b d = _
  unfold respond
  simp only [Join.d_bind, gg_get, gg_ret_bind, hc, Approvals.need, hl, Bool.false_eq_true, if_false, gg_fail]

theorem gg_stop (c : ℕ) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = true) :
    Approvals.answer k (.inr (.abort c)) d = .ask (.abort c) fun y => .ret (y, d) := by
  show Approvals.act k (.abort c) d = _
  unfold Approvals.act
  have e : ∃ τ ∈ d.traces[c]?, τ.live = true := ⟨τ, hc, hl⟩
  simp only [Join.d_bind, gg_get, gg_ret_bind, Approvals.need, e, if_true, gg_pure]
  rfl

def ggAfter (d : Hosts G) (c : ℕ) (τ : Trace G) (dg : Bytes) (xs : List Bytes) : Hosts G :=
  { d with seen := xs ++ d.seen, traces := d.traces.set c { τ with n := τ.n + 1, digest := dg } }

theorem gg_later (c : ℕ) (a b : Bytes) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = true)
    (hn : τ.n ≠ 0) (hm : τ.makes = false) (hj : τ.joins = false) :
    Approvals.answer k (.inr (.reply c a b)) d = .ask (.fn (.hash (encode [label "view", τ.digest, a]))) fun H =>
      .ask (.reply c a b) fun y => .ret (y, ggAfter d c τ (List.ofFn H) [encode [label "view", τ.digest, a]]) := by
  show respond k c a b d = _
  unfold respond
  simp only [Join.d_bind, gg_get, gg_ret_bind, hc, Approvals.need, hl, if_true, gg_pure, hj, Bool.false_eq_true, false_and,
    if_false, hn, hm]
  refine congrArg (Prog.ask _) (funext fun H => congrArg (Prog.ask _) (funext fun y => ?_))
  cases y <;> simp [ggAfter, hl, hm, hj, gg_ret_bind]

theorem gg_first (c : ℕ) (a b : Bytes) (d : Hosts G) (τ : Trace G) (hc : d.traces[c]? = some τ) (hl : τ.live = true)
    (hn : τ.n = 0) (hm : τ.makes = false) (hj : τ.joins = false) :
    let xr := encode (label "rid" :: (τ.parts ++ pieces (List.replicate (a.length / 64) 64) a))
    Approvals.answer k (.inr (.reply c a b)) d = .ask (.fn (.hash xr)) fun H₁ =>
      .ask (.fn (.hash (encode [label "view", List.ofFn H₁, a]))) fun H₂ =>
      .ask (.reply c a b) fun y => .ret (y, ggAfter d c τ (List.ofFn H₂) [encode [label "view", List.ofFn H₁, a], xr]) := by
  show respond k c a b d = _
  unfold respond
  simp only [Join.d_bind, gg_get, gg_ret_bind, hc, Approvals.need, hl, if_true, gg_pure, hj, Bool.false_eq_true, false_and,
    if_false, hn, hm]
  refine congrArg (Prog.ask _) (funext fun H₁ => congrArg (Prog.ask _) (funext fun H₂ => congrArg (Prog.ask _) (funext fun y => ?_)))
  cases y <;> simp [ggAfter, hl, hm, hj, hn, gg_ret_bind]
end MoulinMajority.OnBytes.Witness
