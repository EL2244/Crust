import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Eval
import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Nodes
import Common.Hops.Proof.Logged
import Common.Hops.Proof.ToolsHold
/-! # Calls that keep the logs of the service -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
namespace Log

abbrev Spot (G : Setup) := (Cell G ⊕ Extra G) ⊕ Ora
def watched : Spot G → Bool
  | .inl (.inl (.base (.hash _))) | .inl (.inl (.nonce ..)) | .inl (.inr (.base (.cohort ..))) => true | _ => false
def posted : Spot G → Bool | .inl (.inr (.sent ..)) => true | _ => false
/-- The logs are those of s. -/
def Same (s s' : Mid G) : Prop := s'.seen = s.seen ∧ s'.sends = s.sends ∧ s'.took = s.took ∧ s'.early = s.early
/-- Code that keeps the logs, makes at most n watched calls, and reads no ciphertext of an honest party. -/
structure Keeps (s : Mid G) (p : Low G (α × Mid G)) (n : ℕ) : Prop where
  (same : Leaves (fun r => Same s r.2) p) (few : Law.Calls watched p n) (off : Law.Calls posted p 0)
structure Dark (p : Low G α) : Prop where (out : Law.Calls watched p 0) (off : Law.Calls posted p 0)
theorem Dark.ret (a : α) : Dark (pure a : Low G α) := ⟨trivial, trivial⟩
theorem Dark.bind {p : Low G α} {f : α → Low G β} (h : Dark p) (h' : ∀ a, Dark (f a)) : Dark (p >>= f) :=
  ⟨calls_add (m := 0) h.1 fun a => (h' a).1, calls_add (m := 0) h.2 fun a => (h' a).2⟩
theorem Dark.map {p : Low G α} (f : α → β) (h : Dark p) : Dark (f <$> p) := h.bind fun _ => .ret _
theorem dark_look {c : Cell G} (h : watched (.inl (.inl c)) = false) : Dark (look c) := ⟨⟨by simp [h], fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩
theorem dark_peek {c : Extra G} (h : watched (.inl (.inr c)) = false) (h' : posted (.inl (.inr c)) = false) : Dark (peek c) :=
  ⟨⟨by simp [h], fun _ => trivial⟩, ⟨by simp [h'], fun _ => trivial⟩⟩
theorem Dark.mapM {f : α → Low G β} (h : ∀ a, Dark (f a)) (l : List α) : Dark (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
variable (s : Mid G)
theorem dark_key (i j h) : Dark (s.key i j h) := by
  cases h
  exacts [.ret _, (dark_peek rfl rfl).bind fun _ => (dark_peek rfl rfl).bind fun _ => .ret _]
theorem dark_mark (i κ l j out v) : Dark (s.mark i κ l j out v) := by
  unfold Mid.mark; dsimp only; split
  exacts [(dark_key ..).bind fun _ => dark_look rfl, dark_peek rfl rfl]
theorem dark_echo (i κ j out v e) : Dark (s.echo i κ j out v e) := by
  unfold Mid.echo; dsimp only; split
  exacts [(dark_key ..).bind fun _ => dark_look rfl, dark_peek rfl rfl]
theorem dark_runKey (i j h rid R) : Dark (s.runKey i j h rid R) := by
  unfold Mid.runKey; dsimp only; split
  exacts [(dark_key ..).bind fun _ => dark_look rfl, dark_peek rfl rfl]
theorem dark_pad (i j h rid x R) : Dark (s.pad i j h rid x R) := by
  unfold Mid.pad; dsimp only; split
  exacts [(dark_key ..).bind fun _ => dark_look rfl, dark_peek rfl rfl]
theorem ask_plain (x : ChosenMoves.Spot G) : s.ask false x = look (.base x) := by
  unfold Mid.ask
  split
  · split <;> simp
  · split <;> simp
  · rfl
theorem more_one (x : More G) : ∃ c : Extra G, ∃ e : c.Ans = x.Ans, posted (.inl (.inr c)) = false ∧ s.more x = .ask (.inl (.inr c)) fun y => .ret (cast e y) := by
  unfold Mid.more; split
  · split
    exacts [⟨.half .., rfl, rfl, rfl⟩, ⟨.base _, rfl, rfl, rfl⟩]
  · exact ⟨.base _, rfl, rfl, rfl⟩
theorem same_rfl : Same s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Keeps.ret (a : α) (n) : Keeps s (pure (a, s)) n := ⟨same_rfl s, trivial, trivial⟩
theorem Keeps.map {p : Low G α} {n} (h : Law.Calls watched p n) (h' : Law.Calls posted p 0) {f : α → β × Mid G} (e : ∀ a, Same s (f a).2) : Keeps s (f <$> p) n :=
  ⟨Rule.leaves_bind (Rule.leaves_true p) fun a _ => e a, Law.calls_map.2 h, Law.calls_map.2 h'⟩
theorem Dark.keeps {p : Low G α} (h : Dark p) {n} {f : α → β × Mid G} (e : ∀ a, Same s (f a).2) : Keeps s (f <$> p) n :=
  Keeps.map s (Law.calls_mono h.1 (Nat.zero_le _)) h.2 e
theorem keeps_close (i κ l v S last m n) : Keeps s (s.close false i κ l v S last m) n := by
  have dark : Dark (s.close false i κ l v S last m) := by
    unfold Mid.close
    refine (Dark.mapM (fun _ => dark_mark ..) _).bind fun _ => (Dark.mapM (fun _ => dark_mark ..) _).bind fun due => ?_
    have pd (s : Mid G) : Dark ((s.held.lookup (l, v, i)).elim (look (G := G) (.base (.cover l (total due) v (number κ.new i)))) (pure ·.2)) := by
      cases s.held.lookup (l, v, i); exacts [dark_look rfl, .ret _]
    dsimp only
    split_ifs
    all_goals repeat' first
      | exact .ret _ | exact .mapM (fun y => by split <;> exact dark_look rfl) _ | exact pd _ | exact (dark_look rfl).map _ | refine Dark.bind ?_ fun _ => ?_
  refine ⟨?_, Law.calls_mono dark.1 (Nat.zero_le _), dark.2⟩
  unfold Mid.close
  refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
  dsimp only
  split_ifs
  all_goals simp only [pure_bind]
  all_goals repeat' first | exact ⟨rfl, rfl, rfl, rfl⟩ | refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
theorem dark_lanes (i κ rid v S) : Dark (padOf i S (s.lane false false rid i κ v)) := by
  refine Dark.map _ (Dark.mapM (fun j => Dark.map _ ?_) _)
  unfold Mid.lane; dsimp only; split
  exacts [(dark_key ..).bind fun _ => dark_look rfl, by rw [if_pos Bool.false_ne_true]; exact dark_peek rfl rfl]
theorem keeps_padded (i κ v S n own m k) {s₀ : Mid G} (e : Same s₀ s) : Keeps s₀ (s.padded false false i κ v S n own m) k := by
  have dark : Dark (s.padded false false i κ v S n own m) := by
    unfold Mid.padded
    refine (dark_lanes ..).bind fun _ => ?_
    dsimp only; split
    exacts [.ret _, .ret _]
  refine ⟨?_, Law.calls_mono dark.1 (Nat.zero_le _), dark.2⟩
  unfold Mid.padded
  refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ?_
  dsimp only; split
  exacts [e, e]
def costly : Svc G → Bool | .wish _ (.old _ (.ora _)) => false | .wish .. => true | _ => false
theorem one_look (c : Cell G) : Law.Calls watched (look c) 1 := ⟨Bool.toNat_le _, fun _ => trivial⟩
theorem off_look (c : Cell G) : Law.Calls posted (look c) 0 := ⟨le_rfl, fun _ => trivial⟩
/-- Each call but those of hashes, nonces and ciphertexts keeps the logs. -/
theorem mid_keeps (x : Svc G) : (∃ i κ y, x = .wish i (.old κ (.hash y))) ∨ (∃ i κ u, x = .wish i (.old κ (.nonce u))) ∨ (∃ i c, x = .wish i (.cts c)) ∨
    (∃ i u t j, x = .wish i (.send u t j)) ∨ (∃ i y ρ, x = .wish i (.cohort y ρ)) ∨ Keeps s (mid false false false false x s) (costly x || x.marked).toNat := by
  have r := same_rfl s
  cases x with
  | ora z | side z => exact .inr (.inr (.inr (.inr <| .inr ⟨fun _ => r, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩)))
  | ask x => exact .inr (.inr (.inr (.inr <| .inr (Keeps.map s (by rw [ask_plain]; exact one_look _) (by rw [ask_plain]; exact off_look _) fun _ => r))))
  | more x =>
    obtain ⟨c, e, o, u⟩ := more_one s x
    exact .inr (.inr (.inr (.inr <| .inr (Keeps.map s (by rw [u]; exact ⟨Bool.toNat_le _, fun _ => trivial⟩) (by rw [u]; exact ⟨by simp [o], fun _ => trivial⟩) fun _ => r))))
  | key | hedge => exact .inr (.inr (.inr (.inr <| .inr (.ret ..))))
  | kem c x =>
    refine .inr (.inr (.inr (.inr <| .inr ?_)))
    cases x with
    | encaps => exact (dark_peek rfl rfl).keeps s fun _ => r
    | secret =>
      simp only [mid, Mid.kem]; split
      exacts [(dark_peek rfl rfl).keeps s fun _ => r, .ret ..]
  | wish i x =>
    cases x with
    | cts c => exact .inr (.inr (.inl ⟨_, _, rfl⟩))
    | cohort y ρ => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩))))
    | send => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
    | context => exact .inr (.inr (.inr (.inr <| .inr ((dark_peek (c := .base (.context ..)) rfl rfl).keeps s fun _ => r))))
    | flow j h rid out R =>
      refine .inr (.inr (.inr (.inr <| .inr ?_)))
      simp only [mid, Mid.wish, Bool.false_eq_true, false_and, if_false]
      let s' : Mid G := { s.note rid true with roles := (rid, R) :: s.roles }
      have d : Dark (do pure (update (← look (.base (.streams (← s'.runKey i j h rid R) (nums h R (if out then (i, j) else (j, i)).1 (if out then (i, j) else (j, i)).2))))
          .online (← s'.pad i j h rid (if out then (i, j) else (j, i)) R), s') :
          Low G (PairStreams × Mid G)) := (dark_runKey ..).bind fun _ => (dark_look rfl).bind fun _ => (dark_pad ..).bind fun _ => .ret _
      exact ⟨Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => r, Law.calls_mono d.1 (Nat.zero_le _), d.2⟩
    | wide =>
      refine .inr (.inr (.inr (.inr <| .inr ?_)))
      simp only [mid, Mid.wish, Bool.false_eq_true, false_and, if_false]
      refine Dark.keeps s ?_ fun _ => ?_
      exacts [(dark_look (c := .seeds ..) rfl).bind fun _ => (dark_peek (c := .base (.source _)) rfl rfl).bind fun _ => dark_peek (c := .base (.wide _)) rfl rfl, r]
    | old κ x =>
      cases x with
      | hash y => exact .inl ⟨_, _, _, rfl⟩
      | nonce u => exact .inr (.inl ⟨_, _, _, rfl⟩)
      | ora z => exact .inr (.inr (.inr (.inr <| .inr ⟨fun _ => r, ⟨Nat.zero_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩)))
      | pub x => exact .inr (.inr (.inr (.inr <| .inr (Keeps.map s (by rw [ask_plain]; exact one_look _) (by rw [ask_plain]; exact off_look _) fun _ => r))))
      | tag => exact .inr (.inr (.inr (.inr <| .inr ((dark_echo ..).keeps s fun _ => r))))
      | seeds =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false]
        exact (dark_look rfl).keeps s fun _ => r
      | runKey =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false]
        exact (dark_runKey ..).keeps s fun _ => r
      | check =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want]; split
        exacts [(dark_echo ..).keeps s fun _ => r, .ret ..]
      | close =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want]; split
        exacts [.ret .., keeps_close ..]
      | due =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want]; split
        exacts [.ret .., (Dark.mapM (fun _ => dark_mark ..) _).keeps s fun _ => r]
      | expects =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want]; split
        exacts [.ret .., (dark_mark ..).keeps s fun _ => r]
      | deposit =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want]; split
        exacts [.ret .., (dark_lanes ..).keeps s fun _ => r]
      | padded =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want]; split
        exacts [.ret .., keeps_padded _ _ _ _ _ _ _ _ _ r]
      | verdict =>
        refine .inr (.inr (.inr (.inr <| .inr ?_))); simp only [mid, Mid.wish, Mid.want, Bool.false_eq_true, false_and, if_false]
        exact (dark_lanes ..).keeps s fun _ => r
end Log
end MoulinHelped.Sealed.OnBytes.ChosenMoves
