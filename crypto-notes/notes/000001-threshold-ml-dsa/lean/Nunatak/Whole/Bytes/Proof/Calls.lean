import Nunatak.Whole.Bytes.Statement
import Nunatak.Whole.Proof.Calls
/-! # The counts of calls over bytes -/
noncomputable section
namespace Nunatak.Whole.Bytes
open Classical Function Common Nunatak.Protocol Nunatak.Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {G : Keygen.FieldQ} {κ : Keygen.Kem} {F : Field₂} {M : EtaMac} {L L' : ℕ} {α : Type} (c : Party)
  (D : Keygen.Wire.Code G L') (nm : Keygen.Str64 → Bytes → Keygen.Str64) (Mac : Keygen.Str32 → Bytes → Keygen.Wire.Tag)
  (prf : PairKey → Keygen.Name → Both L L' × Keygen.KRec G) (expandA : Rho → Mat)

theorem guard_cases (shut : ℕ → Prop) (x : RunCall G κ L) :
    guard (L' := L') shut x = call x ∨ ∃ r, guard (L' := L') shut x = pure r := by
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inl.inr.share => exact .inr ⟨_, rfl⟩
  case inl.inr.batch => exact .inr ⟨_, rfl⟩
  case inr => simp only [guard]; split; exacts [.inr ⟨_, rfl⟩, .inl rfl]
  all_goals exact .inl rfl
theorem guarded_wired (o : RunCall G κ L → Bool) : Guarded (wired G κ L L') o := fun shut x => by
  show (guard (L' := L') shut x).Calls o _
  rcases guard_cases (L' := L') shut x with e | ⟨r, e⟩ <;> rw [e]
  · exact Prog.Calls.call x
  · trivial
theorem unread_wired {o : RunCall G κ L → Bool} (h₁ : ∀ k i, o (.inl (.inr (.share k i))) = false)
    (h₂ : ∀ k i p x, o (.inl (.inr (.batch k i p x))) = false) (h₃ : ∀ k i, o (.inl (.inr (.link k i))) = false) :
    Unread (wired G κ L L') o :=
  ⟨fun _ _ => .call_zero (h₁ ..) 0, fun _ _ _ _ => .call_zero (h₂ ..) 0, fun _ _ => Prog.Calls.map (.call_zero (h₃ ..) 0)⟩
/-- The starts, the deliveries and the calls of the oracles. -/
abbrev isStart : RunCall G κ L → Bool := (· matches .inl (.inr (.start _)))
abbrev isDeliver : RunCall G κ L → Bool := (· matches .inl (.inr (.deliver ..)))
abbrev isHash : RunCall G κ L → Bool := (· matches .inl (.inl _))
theorem any_leaves {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := leaves_all (fun _ => trivial) p
theorem real_length (x : RunCall G κ L) (s) :
    Leaves (fun r => r.2.length = s.length + (isStart x).toNat) (realRuns c D nm Mac prf expandA x s) := by
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inr => rfl
  all_goals refine leaves_via ?_ _; simp only [Keygen.Wire.host, Keygen.host]
  · exact fun _ => rfl
  · exact leaves_bind (any_leaves _) fun _ _ => List.length_append
  · split
    · rfl
    split
    · rfl
    exact leaves_map _ (leaves_mono (any_leaves _) fun _ _ => List.length_set)
  · rfl
  · refine leaves_map _ ?_
    split
    · rfl
    split
    · rfl
    split
    · exact leaves_bind (any_leaves _) fun _ _ => List.length_set
    · rfl
  · rfl
def isHeads : Keygen.Wire.LCall G → Bool | .heads _ => true | _ => false
theorem arrive_heads (ρ sid r j i o) : (Keygen.Wire.arrive (κ := κ) D nm ρ sid r j i o).Calls isHeads 1 := by
  rcases o with _ | x
  · trivial
  refine Prog.Calls.map ?_
  unfold Keygen.Wire.unwrap
  refine .ite ⟨Nat.zero_le _, fun p => ?_⟩ trivial
  show Prog.Calls _ (pure p >>= _) _
  rw [pure_bind]
  dsimp only
  split
  · trivial
  refine ⟨le_rfl, fun o => ?_⟩
  rcases o with _ | hd
  · trivial
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
theorem travel_heads (sid) (o : Option (Keygen.Msg G κ)) : (Keygen.Wire.travel D nm sid o).Calls isHeads 0 := by
  unfold Keygen.Wire.travel
  split
  · exact Prog.Calls.map ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · trivial
theorem answer_calls (r : Keygen.Run G κ (Both L L')) (i) (y : Keygen.PCall G κ) (T) :
    (Keygen.answer (X := Empty) (RX := fun e => e.elim) prf c .real r i y T).Calls (fun _ => true)
      (1 * (Keygen.Sound.isOracle y).toNat) := by
  cases y
  case oracle y => exact Prog.Calls.map (Prog.Calls.call_one _)
  case decaps => exact Prog.Calls.map (.ite trivial trivial)
  all_goals first | trivial | exact .ite trivial trivial
theorem heads_calls (st : Keygen.PState G κ) (r j) : (Keygen.Wire.headsFrom st r j).run.Calls Keygen.Sound.isOracle 8 := by
  suffices Keygen.Sound.Cnt (Keygen.Wire.headsFrom st r j) 8 from this.calls
  unfold Keygen.Wire.headsFrom
  open Keygen.Sound in
  repeat' first | exact Cnt.of (by decide) | refine Cnt.bind (by decide) fun _ => ?_ | rw [bind_assoc] | split | dsimp only
theorem link_calls (r : Keygen.Run G κ (Both L L')) (i ρ j w) (y : Keygen.Wire.LCall G) (T) :
    (Keygen.Wire.linkHost (X := Empty) (RX := fun e => e.elim) Mac prf c .real .byRecord r i ρ j w y T).Calls (fun _ => true)
      (8 * (isHeads y).toNat) := by
  cases y
  case heads b => exact (heads_calls ..).serve (k := 1) (answer_calls c prf r i) T
  all_goals
    simp only [Keygen.Wire.linkHost, ite_self]
    exact Prog.Calls.map (.ite trivial trivial)
theorem deliver_calls (r : Keygen.Run G κ (Both L L')) (i bad honest xs) :
    (Keygen.Wire.deliver (X := Empty) (RX := fun e => e.elim) D nm Mac prf c expandA .real .byRecord r i bad honest xs).Calls
      (fun _ => true) 300 := by
  unfold Keygen.Wire.deliver
  refine Prog.Calls.bind_le (a := 16) (b := 200) ?_ (fun ⟨ib, r⟩ => ?_) (by omega)
  · unfold Keygen.Wire.receive
    refine .ite trivial (Prog.Calls.bind_le (a := 8 * 1) (b := 8) ((arrive_heads ..).serve (link_calls c Mac prf r i _ _ _) _)
      (fun _ => Prog.Calls.bind_le (a := 8 * 1) (b := 0) ((arrive_heads ..).serve (link_calls c Mac prf r i _ _ _) _)
        (fun _ => trivial) le_rfl) le_rfl)
  refine Prog.Calls.bind_le (a := 200) (b := 0) ?_ (fun ⟨o, r⟩ => ?_) le_rfl
  · rcases ib with _ | ib
    · trivial
    exact Prog.Calls.map ((Keygen.Sound.step_calls ..).serve (k := 1) (answer_calls c prf r i) _)
  rcases o with _ | x
  · trivial
  refine Prog.Calls.map (Prog.Calls.bind_le (a := 8 * 0) (b := 0) ((travel_heads ..).serve (link_calls c Mac prf _ i _ _ _) _)
    (fun _ => Prog.Calls.bind_le (a := 8 * 0) (b := 0) ((travel_heads ..).serve (link_calls c Mac prf _ i _ _ _) _)
      (fun _ => trivial) le_rfl) le_rfl)
theorem real_calls (x : RunCall G κ L) (s) :
    (realRuns c D nm Mac prf expandA x s).Calls (fun _ => true) ((isHash x).toNat + 300 * (isDeliver x).toNat) := by
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  case inr => trivial
  case inl.inl => exact Prog.Calls.map (f := (·, s)) (Prog.Calls.call_one x)
  all_goals
    rw [← one_mul (_ + _)]
    refine Prog.Calls.via (o := fun _ => true) (k := 1) (fun y => ?_) ?_
    · rcases y with y | y
      exacts [Prog.Calls.call_one y, y.elim]
    simp only [Keygen.Wire.host, Keygen.host]
  · exact fun _ _ _ => trivial
  · split
    · trivial
    exact .ite trivial (Prog.Calls.map (deliver_calls ..))
  · trivial
  · refine Prog.Calls.map ?_
    split
    · trivial
    exact .ite trivial (.ite trivial trivial)
  · trivial
/-- A step of others is a step of its own or one ask of the same kind. -/
theorem others_calls (j : ℕ) (x : RunCall G κ L) (s) {o : ByteCall G κ L → Bool} {m : ℕ}
    (own : ((realRuns c D nm Mac prf expandA x s).via fun y => call (R := ByteReply G κ L) (.inl y)).Calls o m)
    (h₀ : ∀ r, x = .inl (.inr (.start r)) → s.length = j → (o (.inr (.start r))).toNat ≤ m)
    (h₁ : ∀ k i b t xs, x = .inl (.inr (.deliver k i b t xs)) → (o (.inr (.deliver 0 i b t xs))).toNat ≤ m)
    (h₂ : ∀ k i, x = .inl (.inr (.share k i)) → (o (.inr (.share 0 i))).toNat ≤ m)
    (h₃ : ∀ k i p y, x = .inl (.inr (.batch k i p y)) → (o (.inr (.batch 0 i p y))).toNat ≤ m)
    (h₄ : ∀ k i, x = .inl (.inr (.link k i)) → (o (.inr (.link 0 i))).toNat ≤ m) :
    (others c D nm Mac prf expandA j x s).Calls o m := by
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  · exact own
  all_goals simp only [others]; split; swap; exact own
  · exact ((Prog.Calls.call _).mono (h₀ _ rfl ‹_›)).map
  · exact ((Prog.Calls.call _).mono (h₁ _ _ _ _ _ rfl)).map
  · exact ((Prog.Calls.call _).mono (h₂ _ _ rfl)).map
  · exact ((Prog.Calls.call _).mono (h₃ _ _ _ _ rfl)).map
  · exact ((Prog.Calls.call _).mono (h₄ _ _ rfl)).map
  · trivial
theorem own_zero {p : Prog (Keygen.Call G κ) Keygen.Call.Reply α} {o : ByteCall G κ L → Bool} (h : ∀ y, o (.inl y) = false)
    (m : ℕ) : (p.via fun y => call (R := ByteReply G κ L) (.inl y)).Calls o m :=
  (Prog.Calls.via (k := 0) (o := fun _ => false) (m := 0) (fun y => .call_zero (h y) _) (.none _ _)).mono (Nat.zero_le _)
theorem others_length (j : ℕ) (x : RunCall G κ L) (s) :
    Leaves (fun r => r.2.length = s.length + (isStart x).toNat) (others c D nm Mac prf expandA j x s) := by
  have own := leaves_via (real_length c D nm Mac prf expandA x s) fun y => call (R := ByteReply G κ L) (.inl y)
  rcases x with (x | roles | ⟨k, i, bad, honest, xs⟩ | ⟨k, i⟩ | ⟨k, i, p, x⟩ | ⟨k, i⟩) | k
  · exact own
  all_goals simp only [others]; split; swap; exact own
  · exact fun _ => List.length_append
  all_goals first | rfl | exact fun _ => rfl
theorem others_starts (j : ℕ) (p : RunProg G κ L L' α) (s) : (p.serve (others c D nm Mac prf expandA j) s).Calls
    (fun x => x matches .inr (.start _)) (if s.length ≤ j then 1 else 0) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b s
  | ask x k ih =>
    by_cases h : isStart x ∧ s.length = j
    · refine (calls_bind_leaves (a := 1) (b := 0) (others_calls c D nm Mac prf expandA j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_)
        (others_length c D nm Mac prf expandA j x s) fun r hr => ?_).mono (by simp [h.2])
      any_goals intros; exact Bool.toNat_le _
      have := ih r.1 r.2
      rwa [if_neg (by rw [hr, h.1, h.2]; simp)] at this
    · refine (calls_bind_leaves (a := 0) (others_calls c D nm Mac prf expandA j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_)
        (others_length c D nm Mac prf expandA j x s) fun r hr => (ih r.1 r.2).mono (b := if s.length ≤ j then 1 else 0) ?_).mono
        (by simp)
      · rintro r rfl e; exact absurd ⟨rfl, e⟩ h
      any_goals intros; exact le_rfl
      split <;> split <;> omega
theorem recount {W : World} {X : Runs L} {B : Forger X F M W} {o o' m} (h : B.KeyCalls o m) (e : ∀ x, o' x = o x) :
    B.KeyCalls o' m := (funext e : o' = o) ▸ h
/-- The adversary for one run starts one run, delivers as often as the forger, and hashes for the other runs too. -/
theorem oneRun_calls [EarlyRule] (e : B32 ≃ F.E) (e' : B32 ≃ M.F) (Fw : PairKey → Sid → Wire.Record F M L) (H : Bytes → Out)
    (C : Wire.Code F M L) (strong j) (B : Forger (wired G κ L L') F M (.plain H expandA)) {d q : ℕ} (h : Generates B d q) :
    let A := oneRun c e e' Fw D nm Mac prf expandA H C strong j B
    A.Calls (fun x => x matches .inr (.start _)) 1 ∧ A.Calls (fun x => x matches .inr (.deliver ..)) d ∧
      A.Calls Sum.isLeft (q + 300 * d) := by
  have hd := outer_calls c e e' Fw H expandA C (guarded_wired (L' := L') isDeliver)
    (unread_wired (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) strong {j} B (recount h.1 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl))
  have hq := outer_calls c e e' Fw H expandA C (guarded_wired (L' := L') isHash)
    (unread_wired (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl) strong {j} B (recount h.2 (by rintro ((_ | _ | _ | _ | _ | _) | _) <;> rfl))
  refine ⟨((others_starts c D nm Mac prf expandA j _ []).mono (by simp)).map, Prog.Calls.map ?_, Prog.Calls.map ?_⟩
  · rw [← one_mul d]
    refine hd.serve (fun x s => others_calls c D nm Mac prf expandA j x s (own_zero (fun _ => rfl) _) ?_ ?_ ?_ ?_ ?_) _
    all_goals intros; subst_vars; first | exact Nat.zero_le _ | exact le_rfl
  · have := Prog.Calls.serve_sum (o' := Sum.isLeft) (Finset.univ : Finset Bool) (fun b => if b then isHash else isDeliver)
      (fun b => if b then 1 else 300) (h := others c D nm Mac prf expandA j) (fun x s => ?_) (m := fun b => if b then q else d)
      (fun b _ => by cases b; exacts [hd, hq]) []
    · simpa using this
    · simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, one_mul]
      refine others_calls c D nm Mac prf expandA j x s ?_ ?_ ?_ ?_ ?_ ?_
      · rw [← one_mul (_ + _)]
        exact (real_calls c D nm Mac prf expandA x s).via (k := 1) fun y => Prog.Calls.call_one _
      all_goals intros; exact Nat.zero_le _
end Nunatak.Whole.Bytes
