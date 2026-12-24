import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
import ExactSeeds.Proof.RulesStep
import ExactSeeds.SlotRuns.Statement.Parties
/-! # A run reads masks and blinds under the labels of its attempts only -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Label
open Classical Finset Function Common
open SlotRuns SlotRuns.Engine
open ExactSeeds.Proof (step_tail step_tail_release spot)

variable {Γ : Profile} {G : Engine Γ} {t₀ : Vec 6 Fq} {u : G.Sight} {a n : ℕ}

theorem spot_lt {g : ℕ} (h : spot (u.step t₀) = some (a, g)) : a < u.req.attempts.length := by
  obtain ⟨_, _, _, _, _, _, -, -, -, l, -⟩ := step_tail h
  exact l
theorem clock_lt (h : u.clock t₀ = some (a, n)) : a < u.req.attempts.length := by
  unfold Sight.clock at h
  split at h
  · split_ifs at h with o
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    have := o.1
    simp only [Sight.one, beq_iff_eq] at this
    omega
  · rename_i a' g s
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact spot_lt (congrArg spot s)
  · cases h
theorem holds_lt {z : G.Spot} (p : u.Holds t₀ a z) : a < u.req.attempts.length := by
  rcases z with ⟨c, x⟩ | _ | _ <;> [cases c <;> cases x; skip; skip]
  · exact p.2.1
  · exact p.1.1
  · exact p.1.1
  · exact p.1.1
  · obtain ⟨g, s⟩ := p; exact spot_lt (congrArg spot s)
  · obtain ⟨g, D, s, -⟩ := p; exact spot_lt (congrArg spot s)
  · obtain ⟨g, _, _, _, _, _, _, -, -, -, l, -⟩ := step_tail_release (show u.step t₀ = _ from p); exact l
  · obtain ⟨⟨a', n'⟩, q, w⟩ := Option.bind_eq_some_iff.1 p.1
    dsimp only at w
    split_ifs at w
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj w)
    exact clock_lt q
  · exact clock_lt p.2.1
theorem check_lt {k : Check} (p : u.check t₀ = some (k, a)) : a < u.req.attempts.length := by
  unfold Sight.check at p
  split at p
  · rename_i s
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p)
    exact spot_lt (congrArg spot s)
  · split_ifs at p with o
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj p)
    simp only [Profile.short, Bool.and_eq_true, beq_iff_eq] at o
    omega
  · cases p

/-- Two lists of streams agree on pads, MACs and covers, and on masks and blinds under the labels of the attempts of the view. -/
structure Near (u : G.Sight) (t t' : G.Streams) : Prop where
  pad : t.pad = t'.pad
  verdict : t.verdict = t'.verdict
  mac : t.mac = t'.mac
  cover : t.cover = t'.cover
  mask : ∀ a < u.req.attempts.length, t.mask (u.seen a).tag = t'.mask (u.seen a).tag
  blind : ∀ a < u.req.attempts.length, t.blind (u.seen a).tag = t'.blind (u.seen a).tag

variable {A : Mat} {w : G.Wires} {t t' : G.Streams}
theorem Near.hand (c : Near u t t') {a : ℕ} (l : a < u.req.attempts.length) (o) :
    hand w t (u.seen a).tag o = hand w t' (u.seen a).tag o := by
  funext n
  simp only [Engine.hand, c.mask a l]
theorem Near.toward (c : Near u t t') (v j : G.H) : toward A t₀ w t u v j = toward A t₀ w t' u v j := by
  funext r
  simp only [Engine.toward, sealing, c.verdict]
  rcases q : u.check t₀ with _ | ⟨k, a⟩
  · simp only [Option.map_none]
  · simp only [Option.map_some, blinded, c.blind a (check_lt q), c.hand (check_lt q)]
theorem Near.message (c : Near u t t') (j : G.H) : message A t₀ w t u j = message A t₀ w t' u j := by
  have packet : packet A t₀ w t u j = packet A t₀ w t' u j := by
    funext r n
    simp only [Engine.packet, c.cover, Sight.joined]
    refine congrArg (· + _) (sum_congr rfl fun i _ => congrArg _ (sum_congr rfl fun x hx => congrArg _ ?_))
    rw [c.hand (holds_lt (mem_filter.1 (mem_filter.1 (mem_filter.1 hx).1).1).2.1)]
  refine Prod.ext (funext fun a => funext fun x => ?_) (Prod.ext (funext fun v => if_congr Iff.rfl (c.toward v j) rfl)
    (funext fun r => funext fun n => if_congr Iff.rfl (congrFun (congrFun packet r) n) rfl))
  simp only [Engine.message]
  split_ifs with o
  · have q : u.Holds t₀ a x := by
      by_contra q
      have o := o.1
      unfold Sight.senders at o
      rw [if_neg q] at o
      exact notMem_empty _ o
    simp only [weighted, padding, c.pad, c.hand (holds_lt q)]
  · rfl

/-! ## The order of acts -/

section Front
variable {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} (up : (y : Q₀) → Prog Q R (R₀ y))
  (oracle : (z : G.Hash) → Prog Q R z.Ans) (hash : Bytes → Prog Q R Out) (pk : Online.Key) {S S' : G.Side ρ Q R τ}
  {Ok : G.Sight → Prop}
/-- The property reads the request, the labels and the slots of a view. -/
def Stable (Ok : G.Sight → Prop) : Prop :=
  ∀ u v, v.req = u.req → (∀ a, (v.seen a).tag = (u.seen a).tag) ∧ v.plan = u.plan → Ok u → Ok v
/-- All open runs meet it. -/
def Open (Ok : G.Sight → Prop) (l : List (Option (Bool × G.Sight))) : Prop := ∀ b u, some (b, u) ∈ l → Ok u
/-- Two sides have the same rules, and compute the same on views with the property. -/
structure Alike (Ok : G.Sight → Prop) (S S' : G.Side ρ Q R τ) : Prop where
  rules : S.rules = S'.rules
  macs : ∀ m i u x, Ok u → S.macs m i u x = S'.macs m i u x
  admits : ∀ m i u y x, Ok u → S.admits m i u y x = S'.admits m i u y x
  passes : ∀ m i u y x, Ok u → S.passes m i u y x = S'.passes m i u y x
  sends : ∀ m i u y x, Ok u → S.sends m i u y x = S'.sends m i u y x
/-- The ask is one of party `i` on runs or items, and a new run starts on a view with the property. -/
def Plain (Ok : G.Sight → Prop) (m : G.Mem ρ) (i : G.H) : G.Ask ρ → Prop
  | .start j r l => j = i ∧ ∀ g, Ok (m.first r l g)
  | .approved j .. | .reply j .. | .plain (.closeRun j _) | .plain (.restart j) => j = i
  | .plain (.approve ..) | .plain (.closeAttempt ..) | .plain (.drop ..) => True
  | _ => False

theorem Stable.next (st : Stable Ok) (o : Ok u) (e ch y) : Ok (u.next t₀ e ch y) := st u _ rfl ⟨fun _ => rfl, rfl⟩ o
theorem Open.set {l} (o : Open Ok l) (n : ℕ) {x} (q : ∀ b u, x = some (b, u) → Ok u) : Open Ok (l.set n x) := fun b u e =>
  (List.mem_or_eq_of_mem_set e).elim (o b u) fun e => q b u e.symm
theorem Open.get {l} (o : Open Ok l) {n : ℕ} {b} (q : l[n]? = some (some (b, u))) : Ok u := o b u (List.mem_of_getElem? q)

theorem front_congr (st : Stable Ok) (c : Alike Ok S S') {m : G.Mem ρ} {i : G.H} (o : Open Ok (m.runs i)) {x : G.Ask ρ}
    (p : Plain Ok m i x) (y : τ) : front up oracle hash pk S (.inr x) (m, y) = front up oracle hash pk S' (.inr x) (m, y) := by
  cases x with
  | plain x => simp only [front, c.rules]
  | start j r l =>
    obtain ⟨rfl, p⟩ := p
    simp only [front, speaks, c.rules, c.macs _ _ _ _ (p _), c.sends _ _ _ _ _ (p _)]
  | approved j n z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      simp only [speaks, closes, c.rules, c.admits _ _ _ _ _ (o.get q), c.sends _ _ _ _ _ (o.get q)]
    · rfl
  | reply j n e z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      simp only [speaks, closes, c.rules, c.passes _ _ _ _ _ (o.get q), c.sends _ _ _ _ _ (st.next (o.get q) _ _ _)]
    · rfl
  | _ => exact p.elim

theorem front_open (st : Stable Ok) {m : G.Mem ρ} {i : G.H} (o : Open Ok (m.runs i)) {x : G.Ask ρ} (p : Plain Ok m i x) (y : τ) :
    Leaves (fun r => Open Ok (r.2.1.runs i)) (front up oracle hash pk S (.inr x) (m, y)) := by
  have put {m : G.Mem ρ} (o : Open Ok (m.runs i)) (n) {x} (q : ∀ b u, x = some (b, u) → Ok u) : Open Ok ((m.put i n x).runs i) := by
    simpa only [Mem.put, update_self] using o.set n q
  have shut {m : G.Mem ρ} (o : Open Ok (m.runs i)) (n x) : Leaves (fun r => Open Ok (r.2.1.runs i)) (closes S m i n x) :=
    leaves_map.2 (leaves_all (fun _ => put o n (x := none) nofun) _)
  have speak {m : G.Mem ρ} (o : Open Ok (m.runs i)) (n) {u} (k : Ok u) (l x) :
      Leaves (fun r => Open Ok (r.2.1.runs i)) (speaks pk S m i n u l x) :=
    leaves_map.2 (leaves_all (fun _ => put o n fun b v e => by split_ifs at e; cases e; exact k) _)
  cases x with
  | plain x =>
    cases x with
    | approve | closeAttempt | drop => exact leaves_map.2 (leaves_all (fun _ => o) _)
    | closeRun j n => obtain rfl : j = i := p; exact leaves_map.2 (leaves_all (fun _ => put o n (x := none) nofun) _)
    | restart j =>
      obtain rfl : j = i := p
      refine leaves_map.2 (leaves_all (fun _ b u e => ?_) _)
      simp at e
    | _ => exact p.elim
  | start j r l =>
    obtain ⟨rfl, p⟩ := p
    simp only [front]
    split_ifs
    all_goals first | exact o | skip
    all_goals
      refine leaves_seq.2 (leaves_all (fun z => ?_) _)
      split
      swap
      · exact o
      refine leaves_seq.2 (leaves_all (fun g => ?_) _)
      have o' : Open Ok (m.runs j ++ [some (false, m.first r l g)]) := fun b u e =>
        (List.mem_append.1 e).elim (o b u) fun e => by cases List.mem_singleton.1 e; exact p g
    · exact leaves_map.2 (leaves_all (fun _ => by simpa only [update_self] using o') _)
    · exact speak (by simpa only [update_self] using o') _ (p g) _ _
  | approved j n z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      refine leaves_seq.2 (leaves_all (fun z => ?_) _)
      split_ifs
      · exact leaves_seq.2 (leaves_all (fun _ => speak o n (o.get q) _ _) _)
      · exact shut o n _
    · exact o
  | reply j n e z =>
    obtain rfl : j = i := p
    simp only [front]
    split
    · rename_i u q
      have rest (ok : Prop) (x : τ) : Leaves (fun r => Open Ok (r.2.1.runs j)) (if ¬ ok then closes S m j n x else do
          let e := u.keep pk.2 e
          let y : G.Dg × G.Coins ← oracle (.chain (u.round + 1) u.g e)
          if u.Stops pk.2 y.2 then closes S m j n x else do
            let ch ← Protocol.challenges Γ hash pk u.req (u.view ++ [u.said pk.2 e])
            let (last, x) ← (u.replies pk.2 e ch).foldlM (fun s z => S.rules (.reply j n z) s.2) (.done, x)
            let v := u.next pk.2 e ch y
            if v.step pk.2 = .stop then pure (.stopped, m.put j n none, x) else speaks pk S m j n v last x) := by
        split_ifs
        · refine leaves_seq.2 (leaves_all (fun y => ?_) _)
          split_ifs
          · exact shut o n _
          refine leaves_seq.2 (leaves_all (fun ch => leaves_seq.2 (leaves_all (fun z => ?_) _)) _)
          dsimp only
          split_ifs
          · exact put o n (x := none) nofun
          · exact speak o n (st.next (o.get q) _ _ _) _ _
        · exact shut o n _
      split_ifs
      · exact rest True y
      · exact leaves_seq.2 (leaves_all (fun z : Prop × τ => rest z.1 z.2) _)
    · exact o
  | _ => exact p.elim
end Front
end ExactSeeds.SlotBatch.Joined.Proof.Label
