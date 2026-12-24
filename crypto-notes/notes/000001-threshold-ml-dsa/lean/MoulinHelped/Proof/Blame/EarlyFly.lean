import MoulinHelped.Proof.Blame.EarlyStep
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {z : St U} {m : CoordRuns G} (t : Task G) (key : KeyInfo) (h : RoundLog G)

def RoundLog.bound (a : CorruptReply G) : Coordinator G (RoundLog G) := if h.rounds.length = 1 then drawn ((fun d =>
  { h with streams := a.streams, dither := fun i => nth (d i) }) <$> each G.n fun _ => each 64 fun _ => Moulin.Proof.dither t.roundingRow) else pure h
def RoundLog.further (v : View G) (c : Party G → ℕ) (b : Party G → Message G) (n : ℕ) : Coordinator G (Broadcast G) :=
  if t.slots ≠ 0 ∧ n = 6 then (fun A => { word := h.word t A }) <$> oracles (call (Ora.a key.rho))
  else if t.slots ≠ 0 ∧ 3 ≤ n then pure { word := if n = 10 then h.clear t b else 0 } else match n with
  | 0 => pure { nonces := fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0 }
  | 2 => drawn do
    let u ← given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates
    let g ← unif (Fin 40 → Fin 90112 → Bool)
    pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }
  | 3 => (fun A => { word := MoulinMajority.ofQ fun k => nth (imageOf A (after (2816 * candidateOf t v.broadcast (k / 1536)) (h.roundingSum t))) (k % 1536) }) <$>
      oracles (call (Ora.a key.rho))
  | _ => pure {}
def RoundLog.reply (a : CorruptReply G) (b : Party G → Message G) (r : Broadcast G) (n : ℕ) : View G :=
  let v : View G := { formReply t false a b r with dither := fun i => if i ∈ G.corrupt then h.dither i else 0 }
  if t.slots = 0 then v else { v with priv := fun j => { v.priv j with received := fun d _ => h.gives t (n + 1) b d j } }
def RoundLog.push (b : Party G → Message G) (v : View G) : RoundLog G := { h with rounds := h.rounds ++ [(b, v)] }
def RoundLog.hand (v : View G) (c : Party G → ℕ) (j : Party G) : Coordinator G (Response G) :=
  if h.rounds.length = 0 then move (.start j t) else move (.reply (c j) v.broadcast (v.priv j))
theorem early_fly_eq (s k v c) : coordBeforeCommit t key (.send s k) h v c =
    gather t v (h.rounds.length = 0) (h.hand t v c) >>= fun y =>
      let n := h.rounds.length; let b := bodies y.2.1; let c := if n = 0 then fun j => (y.2.2 j).1 else c
      if (sortMessages t y.2.1 Sends).Nonempty then pure (.inl (sortMessages t y.2.1 Sends)) else
      h.bound t y.1 >>= fun h₁ => h₁.further t key v c b n >>= fun r => let v' := h₁.reply t y.1 b r n
        if n = 3 ∧ (h₁.audit t v.broadcast b).1 ≠ [] then pure (.inl { blamed := (h₁.audit t v.broadcast b).1 }) else
        if n = 3 ∧ ¬ (h₁.audit t v.broadcast b).2 ∨ n = 2 ∧ ¬ h₁.SquaresOk t b then .inl <$> (h₁.push b v').discloseAndReplay t c
        else coordBeforeCommit t key (k v'.broadcast v'.broadcast.list) (h₁.push b v') v' c := by
  rw [coordBeforeCommit]
  congr 1
  funext ⟨a, w, at'⟩
  refine if_congr Iff.rfl rfl ?_
  rw [RoundLog.bound, apply_ite (fun p : Coordinator G (RoundLog G) => p >>= _)]
  refine if_congr Iff.rfl (congrArg _ (funext fun h₁ => ?_)) (congrArg _ (funext fun h₁ => ?_))
  all_goals
    unfold RoundLog.further
    rw [apply_ite (fun p : Coordinator G (Broadcast G) => p >>= _), apply_ite (fun p : Coordinator G (Broadcast G) => p >>= _)]
    refine if_congr Iff.rfl rfl (if_congr Iff.rfl rfl ?_)
    rcases h.rounds.length with _ | _ | _ | _ | n <;> rfl
variable {t key h}

theorem bound_rule {a : CorruptReply G} {Q : RoundLog G → CoordRuns G → St U → Prop} (hQ : ∀ h₁ : RoundLog G, h₁.rounds = h.rounds → Q h₁ m z) :
    Gives μ (h.bound t a) m z Q := by
  unfold RoundLog.bound
  split_ifs
  · intro h₁ hh
    obtain ⟨d, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hh
    exact hQ _ rfl
  · exact hQ h rfl
theorem further_rule {v c b n} {Q : Broadcast G → CoordRuns G → St U → Prop} (hQ : ∀ r z', z'.1 = z.1 →
    (n = 0 → r.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c j) else .inr 0) →
    (t.slots ≠ 0 → n = 10 → r.word = h.clear t b) → Q r m z') :
    Gives μ (h.further t key v c b n) m z Q := by
  unfold RoundLog.further
  by_cases h1 : t.slots ≠ 0 ∧ n = 6
  · rw [if_pos h1]; exact Gives.map (Gives.oracles fun A z' e => hQ _ z' e (by omega) (by omega))
  rw [if_neg h1]
  by_cases h2 : t.slots ≠ 0 ∧ 3 ≤ n
  · rw [if_pos h2]; exact hQ _ z rfl (by omega) fun _ e => if_pos e
  rw [if_neg h2]
  have no : t.slots ≠ 0 → n ≠ 10 := fun hk e => h2 ⟨hk, by omega⟩
  rcases n with _ | _ | _ | _ | n
  · exact hQ _ z rfl (fun _ => rfl) nofun
  · exact hQ _ z rfl nofun nofun
  · exact Gives.drawn fun r => hQ r z rfl nofun nofun
  · exact Gives.map (Gives.oracles fun A z' e => hQ _ z' e nofun nofun)
  · exact hQ _ z rfl nofun fun hk e => absurd e (no hk)
theorem reply_r (a b r n) : (h.reply t a b r n).broadcast = (formReply t false a b r).broadcast := by unfold RoundLog.reply; split_ifs <;> rfl
theorem reply_formed {h₀ : RoundLog G} (e : h.rounds = h₀.rounds) (a b r) (hw : t.slots ≠ 0 → h₀.rounds.length = 10 → r.word = h.clear t b) :
    Formed t h₀ (b, h.reply t a b r h₀.rounds.length) := by
  obtain ⟨l, k, d⟩ := h
  obtain ⟨l₀, k₀, d₀⟩ := h₀
  cases e
  unfold RoundLog.reply
  split_ifs with hk
  · exact ⟨a, rfl, funext fun j => (if_pos hk).symm, fun e => absurd hk e⟩
  · exact ⟨a, rfl, funext fun j => (if_neg hk).symm, hw⟩
theorem hand_rule (hG : G.Ok) (hρ : Fitting (G := G) Task.plan) (hb : t.Batch) (hz : z.1.Sane Task.plan) {c i}
    (tied : h.rounds = [] ∨ Tied t h c m z.1) (fly : ∃ s k, (t.plan.party t i).after h.gots = .send s k) :
    Gives μ (gather t h.last (h.rounds.length = 0) (h.hand t h.last c)) m z fun y m' z' =>
      let c' := if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c
      m.Le m' ∧ (sortMessages t y.2.1 Sends).Holds t m' ∧ (¬ (sortMessages t y.2.1 Sends).Nonempty → ∀ (h' : RoundLog G) v,
        h'.rounds = h.rounds ++ [(bodies y.2.1, v)] → Formed t h (bodies y.2.1, v) →
        (h.rounds.length = 0 → v.broadcast.nonces = fun j => if j ∈ t.parties \ G.corrupt then .inl (c' j) else .inr 0) → Tied t h' c' m' z'.1) := by
  unfold RoundLog.hand
  rcases tied with e | tied
  · simp only [e, RoundLog.last, List.length_nil, if_true, decide_true, List.getLast?_nil, Option.elim, List.nil_append, forall_const]
    obtain ⟨l, k, d⟩ := h
    cases e
    exact startStep' G U μ t m z hG hρ hb hz
  · simp only [List.length_eq_zero_iff, tied.some, if_false, decide_false, IsEmpty.forall_iff, forall_const]
    exact replyStep' G U μ t m z hG hρ hb hz h c i tied fly
end MoulinHelped
