import ExactSeeds.Robust.Proof.Base
import ExactSeeds.SlotRuns.Proof.BoxHopKeep
/-! The rules on items and runs when their calls are answered by another program, and counts of calls in the order of acts. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine
open RobustTools (Checks)
open SlotRuns.Proof.Hop (via_foldlM via_several via_masks quiet_bind bind_quiet quiet_foldlM quiet_via)

section Via
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x)) {Γ : Profile} {ρ : Rule} (cap : ℕ)
  (hash : Bytes → Prog Q R Out) (pk : Online.Key) (a : Rho × Mat) (s : Pair)
theorem via_go (A : Mat) (b r z named h) :
    ((trueValues Γ.N ρ Γ.σ A s : Values Q R _ _ _).go b r z named h).via g = (trueValues Γ.N ρ Γ.σ A s).go b r z named h := by
  simp only [trueValues, via_bind, via_several, via_sample, via_masks, via_pure]
theorem via_challenges (r : Request Γ) (v) : (challenges hash pk r v).via g = challenges (fun x => (hash x).via g) pk r v := by
  unfold challenges
  split
  · simp only [via_bind, via_digest', via_map, via_each, via_challengeOf']
  · rfl
theorem via_settle (A : Mat) (r st) : (settle Γ ρ (trueValues Γ.N ρ Γ.σ A s : Values Q R _ _ _) r st).via g =
    settle Γ ρ (trueValues Γ.N ρ Γ.σ A s) r st := by
  unfold settle
  rw [via_foldlM]
  congr 1; funext st a
  split <;> rfl
theorem via_memory {G : Engine Γ} (ask st) :
    (memory (G := G) ρ cap hash a s ask st).via g = memory (G := G) ρ cap (fun x => (hash x).via g) a s ask st := by
  cases ask <;> simp only [memory, host, via_ite, via_pure, via_map, via_settle, via_bind, via_challenges]
  case reply =>
    split
    · simp only [via_bind, via_challenges]
      congr 1; funext c; split <;> rfl
    · rfl
  case look =>
    congr 2; funext c; split <;> (try simp only [via_ite]) <;> rfl
  all_goals split <;> first | rfl | simp only [via_ite, via_pure, via_map, via_settle, via_bind, via_go]
/-- With a fixed hash the rules are one program with no calls, under each type of calls. -/
theorem memory_eq {G : Engine Γ} (H : Bytes → Out) (ask st) : memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s ask st =
    (memory (G := G) (Q := Empty) (R := fun _ => Unit) ρ cap (fun y => pure (H y)) a s ask st).via (·.elim) :=
  (via_memory (Q := Empty) (R := fun _ => Unit) (R' := R) (fun x => x.elim) cap (fun y => pure (H y)) a s ask st).symm
end Via

variable {Q τ : Type} {R : Q → Type} {o : Q → Bool} {Γ : Profile} {G : Engine Γ} {ρ : Rule} {Q₀ : Type} {R₀ : Q₀ → Type}
  {up : (y : Q₀) → Prog Q R (R₀ y)} {oracle : (z : G.Hash) → Prog Q R z.Ans} {hash : Bytes → Prog Q R Out} {pk : Online.Key}
  {side : G.Side ρ Q R τ}

theorem quiet_memory (H : Bytes → Out) (cap a s ask st) :
    (memory (G := G) (Q := Q) (R := R) ρ cap (fun y => pure (H y)) a s ask st).Calls o 0 :=
  memory_eq (Q := Q) (R := R) cap a s H ask st ▸ quiet_via _
theorem quiet_challenges (hh : ∀ x, (hash x).Calls o 0) (r : Request Γ) (v) : (challenges hash pk r v).Calls o 0 := by
  unfold challenges
  split
  · exact quiet_bind (.digest hh _ _) fun _ => .map ((Prog.Calls.each fun _ => .challengeOf hh _ _).mono (by simp))
  · trivial
/-- The message of an account makes no marked call if its parts and its chain make none. -/
theorem quiet_talk (S : G.accounts.Statement) {h : ℕ → G.Dg → G.accounts.Part → Prog Q R (G.Dg × G.accounts.Coins)}
    {next : G.accounts.Talk → Prog Q R G.accounts.Part} (hh : ∀ r g e, (h r g e).Calls o 0) (hn : ∀ t, (next t).Calls o 0) (n g t) :
    (Checks.talk S h next n g t).Calls o 0 := by
  induction n generalizing g t with
  | zero => trivial
  | succ n ih => exact quiet_bind (hn _) fun _ => quiet_bind (hh ..) fun _ => .ite trivial (ih ..)

/-- First views do not reveal. -/
theorem first_quiet (t : Vec 6 Fq) (m : G.Mem ρ) (r l g) : ¬ (m.first r l g).Reveals t := fun ⟨_, _, _, h⟩ => nomatch h
theorem auditing_quiet (t : Vec 6 Fq) (y ys) (g : G.Dg × G.Coins) : ¬ (auditing t y ys g).Reveals t := by
  rintro ⟨k, a, n, h⟩
  have e : (auditing t y ys g).view = [] ∨ (auditing t y ys g).view = [.tick] := by
    simp only [auditing, Sight.arm, Sight.skips, List.nil_append]
    split
    exacts [.inr rfl, .inl rfl]
  have e' : (auditing t y ys g).task = .audit ((y :: ys).map (·.1)) := rfl
  unfold Sight.step at h
  rcases e with e | e <;> rw [e, e'] at h <;> cases h

/-- The count `k z` for a call on a tally, `a` for a step, `b` for a root and `c` for a list. -/
def cost (k : G.tallies.Hash → ℕ) (a b c : ℕ) : (Q₀ ⊕ G.Hash) ⊕ G.Ask ρ → ℕ
  | .inl (.inr (.tally z)) => k z
  | .inr (.start ..) | .inr (.audit ..) => a
  | .inr (.reply _ _ _ _ root list) => a + (if root = none then 0 else b) + if list = none then 0 else c
  | _ => 0
/-- An ask makes one commit at most if it is a step, one reveal at most if it holds a root, and one test at most if it holds a list. -/
theorem calls_front {k : G.tallies.Hash → ℕ} {a b c : ℕ} (h₁ : ∀ y, (up y).Calls o 0) (h₂ : ∀ z, (∀ t, z ≠ .tally t) → (oracle z).Calls o 0)
    (h₂' : ∀ z, (oracle (.tally z)).Calls o (k z)) (h₃ : ∀ x, (hash x).Calls o 0)
    (rules : ∀ y x, (side.rules y x).Calls o 0) (sends : ∀ m i u l x, (side.sends m i u l x).Calls o 0)
    (commits : ∀ m i u y x, (side.commits m i u y x).Calls o a) (reveals : ∀ i g r x, (side.reveals i g r x).Calls o b)
    (passes : ∀ i g E x, (side.passes i g E x).Calls o c) (proves : ∀ m i st S x, (side.proves m i st S x).Calls o 0)
    (answers : ∀ m i y sm x, (side.answers m i y sm x).Calls o 0) (y st) :
    (front up oracle hash pk side y st).Calls o (cost k a b c y) := by
  have close (m i au n x) : (closes side m i au n x).Calls o 0 := .map (.ite trivial (rules _ _).map)
  have speak (m i n u l r x) {d : ℕ} (hd : u.Reveals pk.2 → b ≤ d) : (speaks pk side m i n u l r x).Calls o (a + d) := by
    refine quiet_bind (sends ..) fun y => ?_
    dsimp only
    split
    · refine (bind_quiet (reveals ..) fun z => ?_).mono ((hd ‹_›).trans (Nat.le_add_left ..))
      split
      exacts [trivial, close ..]
    · refine Prog.Calls.bind_le (a := a) (b := 0) ?_ (fun _ => trivial) (Nat.add_le_add_left (Nat.zero_le _) _)
      cases u.check pk.2
      exacts [trivial, commits ..]
  have take (m i n u e root x) : (takes oracle hash pk side m i n u e root x).Calls o (a + if root = none then 0 else b) := by
    have shut (au) : (closes side m i au n x).Calls o (a + if root = none then 0 else b) := (close ..).mono (Nat.zero_le _)
    have room {v : G.Sight} (h : ¬ (v.Reveals pk.2 ∧ root = none)) (h' : v.Reveals pk.2) : b ≤ if root = none then 0 else b := by
      rw [if_neg fun e => h ⟨h', e⟩]
    refine quiet_bind (h₂ _ fun _ e => by cases e) fun y => .ite (shut _) ?_
    split
    · dsimp only
      split
      exacts [shut _, speak _ _ _ _ _ _ _ (room ‹_›)]
    · refine quiet_bind (quiet_challenges h₃ _ _) fun ch => ?_
      dsimp only
      split
      · exact shut _
      · exact quiet_bind (quiet_foldlM (fun _ _ => rules _ _) _ _) fun _ => .ite trivial (speak _ _ _ _ _ _ _ (room ‹_›))
  obtain ⟨m, x⟩ := st
  rcases y with (y | z) | y
  · exact (h₁ y).map
  · cases z
    case tally z => exact (h₂' z).map
    all_goals refine .map (h₂ _ fun _ e => ?_); cases e
  cases y <;> simp only [front]
  case fix => exact .ite trivial trivial
  case plain y => cases y <;> first | exact (rules _ _).map | trivial
  case offer => exact .ite trivial (.map (.sample _ _))
  case go =>
    split
    · exact quiet_bind (rules _ _) fun r => by split <;> trivial
    · trivial
  case verdict => exact quiet_bind (rules _ _) fun r => by split <;> trivial
  case start =>
    refine .ite (quiet_bind (rules _ _) fun r => ?_) trivial
    split
    · exact quiet_bind (h₂ _ fun _ e => by cases e) fun _ => speak _ _ _ _ _ _ _ (d := 0) fun h => (first_quiet _ _ _ _ _ h).elim
    · trivial
  case audit =>
    split
    · refine quiet_bind (rules _ _) fun r => ?_
      split
      · exact quiet_bind (h₂ _ fun _ e => by cases e) fun _ => speak _ _ _ _ _ _ _ (d := 0) fun h => (auditing_quiet _ _ _ _ h).elim
      · trivial
    · trivial
  case reply i au n e root list =>
    split
    · refine .ite (Prog.Calls.bind_le (a := if list = none then 0 else c) ?_
        (fun r => .ite ((close ..).mono (Nat.zero_le _)) (.ite trivial (take ..))) (Nat.add_comm ..).le) ((take ..).mono (Nat.le_add_right ..))
      cases list
      exacts [trivial, passes ..]
    · trivial
  case account =>
    refine .ite (quiet_bind (h₂ _ fun _ e => by cases e) fun st => ?_) trivial
    split
    · trivial
    · refine quiet_bind (proves ..) fun r => ?_
      split
      exacts [quiet_bind (h₂ _ fun _ e => by cases e) fun _ => trivial, trivial]
  case answer => exact .ite (quiet_bind (h₂ _ fun _ e => by cases e) fun _ => .ite (answers ..).map trivial) trivial
end ExactSeeds.Robust.Proof
