import ExactSeeds.SlotRuns.Proof.BoxHopKeep
/-! The order of acts over two sides that agree on a set of views which is closed under steps. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Addr
open Classical Finset Function Common Engine
open Hop (leaves_bind leaves_map leaves_ite)
open ExactSeeds.Proof (chalOf challenges_eq)

variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ Q τ : Type} {R₀ : Q₀ → Type} {R : Q → Type} {up : (y : Q₀) → Prog Q R (R₀ y)}
  {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {H : Bytes → Out} {pk : Online.Key}
  {side side' : G.Side ρ Q R τ} {V : G.Sight → Prop} {t : Vec 6 Fq} {l : List (BatchReq Γ.N)} {m : G.Mem ρ}

theorem keep_keep (t : Vec 6 Fq) (u : G.Sight) (e : G.Msg) : u.keep t (u.keep t e) = u.keep t e := by
  funext a x
  unfold Sight.keep
  split <;> rfl

/-- The requests of batches are `l`, each open view lies in `V`, and it goes on if its message is sent. -/
def Open (V : G.Sight → Prop) (t : Vec 6 Fq) (l : List (BatchReq Γ.N)) (m : G.Mem ρ) : Prop :=
  m.reqs = l ∧ ∀ i b u, some (b, u) ∈ m.runs i → V u ∧ (b = true → u.Goes t)
theorem Open.runs (h : Open V t l m) (i : G.H) {r : List (Option (Bool × G.Sight))}
    (hr : ∀ b u, some (b, u) ∈ r → V u ∧ (b = true → u.Goes t)) : Open V t l { m with runs := update m.runs i r } :=
  ⟨h.1, fun j => by
    dsimp only
    by_cases e : j = i
    · rwa [e, update_self]
    · rw [update_of_ne e]; exact h.2 j⟩
theorem Open.put (h : Open V t l m) (i : G.H) (n : ℕ) {x : Option (Bool × G.Sight)}
    (hx : ∀ b u, some (b, u) = x → V u ∧ (b = true → u.Goes t)) : Open V t l (m.put i n x) :=
  h.runs i fun b u hu => (List.mem_or_eq_of_mem_set hu).elim (h.2 i b u) (hx b u)
theorem Open.shut (h : Open V t l m) (i : G.H) (n : ℕ) : Open V t l (m.put i n none) := h.put i n fun _ _ e => nomatch e
theorem Open.add (h : Open V t l m) (i : G.H) {u : G.Sight} (hu : V u) :
    Open V t l { m with runs := update m.runs i (m.runs i ++ [some (false, u)]) } :=
  h.runs i fun b v e => (List.mem_append.1 e).elim (h.2 i b v) fun e => by
    cases List.mem_singleton.1 e; exact ⟨hu, fun e => nomatch e⟩
theorem Open.mono {V' : G.Sight → Prop} (h : Open V t l m) (e : ∀ u, V u → V' u) : Open V' t l m :=
  ⟨h.1, fun i b u q => ⟨e u (h.2 i b u q).1, (h.2 i b u q).2⟩⟩

/-- The requests of batches after an ask. -/
def grown (l : List (BatchReq Γ.N)) : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → List (BatchReq Γ.N)
  | .inr (.plain (.name r)) => l ++ [r]
  | _ => l
/-- The set of views is closed under the steps of a party. -/
def Closed (H : Bytes → Out) (pk : Online.Key) (V : G.Sight → Prop) : Prop :=
  ∀ u e y, V u → u.Goes pk.2 → u.keep pk.2 e = e → ¬ u.Stops pk.2 y.2 →
    V (u.next pk.2 e (chalOf Γ H pk u.req (u.view ++ [u.said pk.2 e]).head?) y)
/-- The rules refuse a start, or its first view lies in the set. -/
def Begins (side : G.Side ρ Q R τ) (V : G.Sight → Prop) (y : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ) (m : G.Mem ρ) (x : τ) : Prop :=
  ∀ i r p, y = .inr (.start i r p) → r.attempts.length ≤ G.most →
    side.rules (.start i r) x = pure (.refused, x) ∨ ∀ g, V (m.first r p g)

theorem front_open (hH : ∀ x, hash x = pure (H x)) (c : Closed H pk V) (y) (x : τ) (b : Begins side V y m x) (h : Open V pk.2 l m) :
    Leaves (fun r => Open V pk.2 (grown l y) r.2.1) (front up oracle hash pk side y (m, x)) := by
  have close {m : G.Mem ρ} (h : Open V pk.2 l m) (i n x) : Leaves (fun r => Open V pk.2 l r.2.1) (closes side m i n x) :=
    leaves_map _ fun _ => h.shut _ _
  have speak {m : G.Mem ρ} (h : Open V pk.2 l m) (i n) {u} (hu : V u) (z x) :
      Leaves (fun r => Open V pk.2 l r.2.1) (speaks pk side m i n u z x) :=
    leaves_map _ fun _ => h.put _ _ fun _ _ e => by
      split at e
      · next go => cases e; exact ⟨hu, fun _ => go⟩
      · cases e
  rcases y with (y | z) | y
  · exact leaves_map _ fun _ => h
  · exact leaves_map _ fun _ => h
  cases y <;> simp only [front]
  case fix => exact leaves_ite h h
  case plain y =>
    cases y
    case name => exact leaves_map _ fun _ => ⟨congrArg (· ++ _) h.1, h.2⟩
    case closeRun => exact leaves_map _ fun _ => h.shut _ _
    case restart i => exact leaves_map _ fun _ => h.runs _ fun _ _ e => by simp at e
    all_goals first | exact leaves_map _ fun _ => h | exact h
  case offer => exact leaves_ite h (leaves_map _ fun _ => h)
  case go =>
    split
    · exact leaves_bind _ fun r => by split <;> exact h
    · exact h
  case verdict =>
    refine leaves_bind _ fun r => ?_
    split
    · show Open V _ _ (ite ..); split <;> exact h
    · exact h
  case start i r p =>
    split
    · next k =>
      rcases b i r p rfl k.1 with no | yes
      · rw [no]; exact h
      refine leaves_bind _ fun r => ?_
      split
      · exact leaves_bind _ fun g => leaves_ite (leaves_map _ fun _ => h.add i (yes g)) (speak (h.add i (yes g)) _ _ (yes g) ..)
      · exact h
    · exact h
  case approved =>
    split
    · next q =>
      exact leaves_bind _ fun r => leaves_ite (leaves_bind _ fun _ => speak h _ _ (h.2 _ _ _ (List.mem_of_getElem? q)).1 ..) (close h ..)
    · exact h
  case reply i n e y =>
    split
    · next u q =>
      obtain ⟨hu, go⟩ := h.2 _ _ _ (List.mem_of_getElem? q)
      refine leaves_ite (leaves_bind _ fun r => ?_) (leaves_bind _ fun r => ?_)
      all_goals
        refine leaves_ite (close h ..) (leaves_bind _ fun z => ?_)
        split
        · exact close h ..
        · next clear =>
          rw [challenges_eq Γ pk hH, pure_bind]
          exact leaves_bind _ fun _ => leaves_ite (h.shut _ _) (speak h _ _ (c u _ z hu (go rfl) (keep_keep ..) clear) ..)
    · exact h

/-- Two sides have the same rules and approvals, and the same tests and messages on the views of a set. -/
structure Agree (V : G.Sight → Prop) (side side' : G.Side ρ Q R τ) : Prop where
  rules : side.rules = side'.rules
  macs : side.macs = side'.macs
  admits : side.admits = side'.admits
  passes : ∀ m i u, V u → side.passes m i u = side'.passes m i u
  sends : ∀ m i u, V u → side.sends m i u = side'.sends m i u
theorem front_congr (hH : ∀ x, hash x = pure (H x)) (c : Closed H pk V) (e : Agree V side side') (y) (x : τ) (b : Begins side V y m x)
    (h : Open V pk.2 l m) : front up oracle hash pk side y (m, x) = front up oracle hash pk side' y (m, x) := by
  rcases y with (y | z) | y
  · rfl
  · rfl
  cases y <;> simp only [front, ← e.rules]
  case start i r p =>
    split
    · next k =>
      rcases b i r p rfl k.1 with no | yes
      · simp only [no, pure_bind]
      · simp only [speaks, e.macs, e.sends _ i _ (yes _)]
    · rfl
  case approved i n y =>
    split
    · next q => simp only [speaks, closes, e.rules, e.admits, e.sends _ i _ (h.2 _ _ _ (List.mem_of_getElem? q)).1]
    · rfl
  case reply i n d y =>
    split
    · next u q =>
      obtain ⟨hu, go⟩ := h.2 _ _ _ (List.mem_of_getElem? q)
      simp only [closes, e.rules, e.passes _ i _ hu, challenges_eq Γ pk hH, pure_bind]
      refine if_congr Iff.rfl (if_congr Iff.rfl rfl ?_) (congrArg _ (funext fun r => if_congr Iff.rfl rfl ?_))
      all_goals
        refine congrArg _ (funext fun z => ?_)
        split
        · rfl
        · next clear => simp only [speaks, e.sends m i _ (c u _ z hu (go rfl) (keep_keep pk.2 u d) clear)]
    · rfl
end ExactSeeds.SlotRuns.Proof.Addr
