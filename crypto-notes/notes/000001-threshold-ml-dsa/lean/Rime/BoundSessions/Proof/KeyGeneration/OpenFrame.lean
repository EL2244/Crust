import Rime.BoundSessions.Proof.KeyGeneration.EndTwin
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Barred Box' Fit Twin Twin.ask Twin.«over» Twin.«then» TwinO TwinO.«over» TwinO.run TwinO.«then» twinO_discard twinO_fail twinO_ite twinO_mapM twinO_pure twin_each twin_ite twin_pure twin_sample twin_via work)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen.Opening
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β γ : Type}
def guarded (a : Option (Party G)) (b : Bool) : Ora T ⊕ Cell G → Bool
  | .inr (.draw _ _ .nonce) => true | .inr .si => b | .inr (.own i (.id ..)) => a ≠ some i | _ => false
def Op.kidOf : Op T → Option (Party G) | .kid a => a | _ => none
def Op.hides : Op T → Bool | .showSi _ => false | _ => true
def Op.Plain : Op T → Prop | .make .. | .guessKid .. | .guessSi _ => False | _ => True
def Frame (x : Op T) (s s' : Box' T) : Prop := s'.made = s.made ∧ s'.watched.length ≤ s.watched.length + 1 ∧ s'.won = s.won ∧
  (s'.si = none → s.si = none ∧ Op.hides x) ∧ ∀ i ∉ s'.kidded, i ∉ s.kidded ∧ Op.kidOf x ≠ some i
variable {k : Ora T ⊕ Cell G → Bool}
theorem twin_must (b : Prop) : TwinO k Eq (must b : Act T Unit) (must b) := by
  unfold must; split_ifs; exacts [twinO_pure rfl, twinO_fail]
theorem twin_stop {Rl : β → γ → Prop} {f : α → Act T β} {f' : α → Act T γ} : TwinO k Rl (failure >>= f) (failure >>= f') := .ret .none
variable (C' : PieceSet G) (ld : Party G) (s : Box' T) (a : Option (Party G)) (b : Bool)
theorem twin_read (x : Point G) : Twin (guarded a b) Eq (read C' ld 12 s x) (read C' ld 12 s x) := by
  cases x <;> simp only [read, readImage, Nat.reduceLeDiff, true_and, if_true]
  all_goals repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
theorem twin_ask (z : Ora T) : Twin (guarded a b) Eq (ask C' ld 12 s z) (ask C' ld 12 s z) := by
  have h := twin_read C' ld s a b
  cases z <;> simp only [ask]
  all_goals repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop | with_reducible exact h _
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
theorem read_top (x : Point G) : read C' ld 13 s x = read C' ld 12 s x := by
  cases x <;> simp only [read, readImage, Nat.reduceLeDiff]
theorem ask_top (z : Ora T) : ask C' ld 13 s z = ask C' ld 12 s z := by cases z <;> simp only [ask, read_top, Nat.reduceLeDiff]
theorem serves_top (i kk) : serves 13 s i kk = serves 12 s i kk := by
  funext y; cases y <;> simp only [serves, ownF, bothF, Nat.reduceLeDiff, if_true]
theorem twin_serves (i kk) (y : Ask G T.P) (h : Barred i y = false) : Twin (guarded a b) Eq (serves 12 s i kk y) (serves 12 s i kk y) := by
  rcases y with x | y | u | ⟨j, u⟩ <;> simp only [serves, ownF, bothF, starOf, Nat.reduceLeDiff, if_true]
  · exact Twin.ask _ rfl fun _ => .ret rfl
  · exact Twin.ask _ rfl fun _ => .ret rfl
  · refine Twin.over (TwinO.run ?_) fun _ => rfl
    cases u <;> try cases h
    all_goals repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
  · refine twin_ite (fun _ => Twin.over (TwinO.run ?_) fun _ => rfl) fun _ => twin_pure rfl
    repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
theorem act_top (x : Op T) (h : Op.Plain x) : act C' ld 13 s x = act C' ld 12 s x := by
  cases x <;> first | exact h.elim | simp only [act, hash, drawOf, dealOf, kemOf, keyOf, siOf, pairOf, ownF, bothF, kidOf,
    read_top, ask_top, serves_top, Nat.reduceLeDiff, if_true]
theorem twin_act {w : ℕ} (fit : Fit T C' ld w) (x : Op T) (h : Op.Plain x) : TwinO (guarded (Op.kidOf x) (Op.hides x))
    (fun r r' => r = r' ∧ Frame x s r.2) (act C' ld 12 s x) (act C' ld 12 s x) := by
  have h1 := twin_read C' ld s
  have h2 := twin_ask C' ld s
  have h3 (a b g i ks E r y l kk) := twin_via (fit.work g ⟨i, ks, E⟩ r y l).2 (twin_serves s a b i kk)
  cases x <;> first | exact h.elim | simp only [act, hash, drawOf, dealOf, starOf, kemOf, keyOf, siOf, pairOf, ownF, bothF, kidOf,
    Nat.reduceLeDiff, if_true, pure_bind, bind_map_left]
  all_goals repeat' first
    | with_reducible exact twinO_fail | with_reducible exact twinO_got' _ | with_reducible exact twin_must _
    | with_reducible exact twin_sample _ | with_reducible exact twin_stop | with_reducible exact h1 _ _ _ | with_reducible exact h2 _ _ _ | with_reducible exact h3 _ _ _ _ _ _ _ _ _ _
    | intro _ | with_reducible apply twinO_discard | with_reducible apply twinO_up | with_reducible apply twinO_ite
    | with_reducible apply twinO_mapM | with_reducible apply twin_each | with_reducible apply twin_ite
    | with_reducible apply TwinO.over | with_reducible apply TwinO.then | with_reducible apply Twin.over
    | with_reducible apply Twin.then | with_reducible apply twinO_pure | with_reducible apply twin_pure | split
    | exact Twin.ask _ rfl fun _ => .ret rfl | rfl
    | exact Twin.ask _ (by simp [guarded, Op.kidOf]) fun _ => .ret rfl | (simp +contextual [Frame, Op.hides, Op.kidOf, eq_comm]; done)
end Rime.BoundSessions.Keygen.Opening
