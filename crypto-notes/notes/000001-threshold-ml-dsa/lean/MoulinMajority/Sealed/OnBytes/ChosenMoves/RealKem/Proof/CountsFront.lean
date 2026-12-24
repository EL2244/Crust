import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Needs
import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.CountsFed
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CountsWorld
import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.TablesTop
/-! # Counts and gains of the machines around the adversary -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem} {W : Wire G}

/-! ## Only the start of a key run makes ciphertexts -/
section
variable {w : Wish G → ℕ} (h : ∀ x, (x matches .send ..) = false → w x = 0) {i : Party G}
include h
theorem free_old (κ : Ring G) (q : Steps G β) : Pay w (old κ q) 0 fun _ => True :=
  (Pay.free q).via fun _ => pay_wish _ (h _ rfl).le
theorem free_needs (b : Seat G) (u) (q : Code G β) : Pay w (q.via (b.needs i W u)) 0 fun _ => True :=
  (Pay.free q).via fun x => by cases x <;> first | exact free_old h .. | exact pay_wish _ (h _ rfl).le
theorem free_tags (b : Seat G) (f v m) : Pay w (b.tags i W f v m) 0 fun _ => True := by
  unfold Seat.tags; split
  exacts [(Pay.each fun _ => free_old h ..).up (by simp), .ret trivial]
theorem free_elim {γ : Type} (s : Option γ) (κ : Ring G) (b : β) (q : γ → Steps G β) : Pay w (s.elim (pure b) fun y => old κ (q y)) 0 fun _ => True := by
  cases s; exacts [.ret trivial, free_old h ..]
theorem free_take (b : Seat G) (armed x) : Pay w (b.take i W armed x) 0 fun _ => True := by
  unfold Seat.take Seat.greet Seat.reply Seat.drop contextOf
  repeat' first
    | exact free_old h ..
    | exact free_needs h ..
    | exact free_tags h ..
    | exact free_elim h ..
    | exact Pay.ret trivial
    | exact pay_wish _ (h _ rfl).le
    | refine Pay.map _ ?_
    | refine Pay.bind (n := 0) (m := 0) (P := fun _ => True) ?_ fun _ _ => ?_
    | split
    | dsimp only
theorem free_give (q : Desk G) (p z) : Pay w (q.give i W p z) 0 fun _ => True := by
  rw [Desk.give]; split
  swap; · exact .ret trivial
  refine Pay.up (n := 0 + 0) (Pay.bind (free_take h ..) fun r _ => ?_) (Nat.zero_le _)
  rcases r with _ | ⟨_, _, _⟩ <;> exact .ret trivial
theorem free_reads (b : Seat G) (y) : Pay w (b.reads i W y) 0 fun _ => True := by
  unfold Seat.reads; dsimp only
  exact pay_ite (fun _ => .map _ (free_old h ..)) fun _ => .ret trivial
theorem free_admits (τ : Task G) (κ l) : Pay w (admits τ κ l) 0 fun _ => True := by
  unfold admits
  exact Pay.bind (n := 0) (m := 0) (pay_wish _ (h _ rfl).le) fun _ _ => Pay.bind (n := 0) (m := 0) (pay_wish _ (h _ rfl).le) fun _ _ => .ret trivial
/-- The order starts a key run. -/
def starts : Command (types G Unit) ⊕ Order G → Bool | .inr (.start _ t ..) => !(t matches .batch ..) | _ => false
theorem pay_sends (hG : G.Ok) (h' : ∀ x, w x ≤ 1) (q : Desk G) (x) : Pay w (q.step i W x) ((starts x).toNat * 2 ^ 8) fun _ => True := by
  rcases x with x | ⟨p, t, s, l, about⟩ | ⟨p, p'⟩ | ⟨p, z⟩ | ⟨p, z⟩
  · cases x <;> exact .ret trivial
  · unfold Desk.step; dsimp only; split
    swap; · exact .ret trivial
    refine pay_ite (fun m => ?_) fun _ => .ret trivial
    refine Pay.up (n := 0 + (0 + ((starts (.inr (.start p t s l about))).toNat * 2 ^ 8 * 1 + 0))) (Pay.bind (free_admits h ..) fun _ _ => pay_ite (fun _ => .ret trivial) fun _ =>
      Pay.bind (pay_wish _ (h _ rfl).le) fun _ _ => Pay.bind (.mapM' _ ?_ fun _ _ => pay_wish _ (h' _)) fun _ _ => .ret trivial) (by omega)
    refine (placed_le ..).trans ?_
    have := (Finset.card_le_card (mates_sub (i := i) t)).trans (everyone_le hG m.2.1)
    cases t
    exacts [this.trans (by simp [starts]), by simp [mates], this.trans (by simp [starts])]
  · exact .ret trivial
  · exact (free_give h ..).up (Nat.zero_le _)
  · rw [Desk.step]
    refine Pay.up (n := 0 + (0 + 0)) (Pay.bind (P := fun _ => True) ?_ fun _ _ => Pay.bind (free_give h ..) fun _ _ => .ret trivial) (Nat.zero_le _)
    cases q.procs p
    exacts [.ret trivial, free_reads h ..]
end
theorem keyStart_step (i run x) : keyStart (K := K) (W := W) (.step i run x) = starts x := by
  rcases x with _ | _ | _ | _ | _ <;> rfl
def keyStart' : Threshold.Move (layered W) → Bool | .step _ _ x => starts x | _ => false

/-! ## The adversary in the words of the scheme with the ideal KEM -/
theorem undress_calls {c : Threshold.Move (real K W) → Bool} {c' : Threshold.Move (layered W) → Bool} (h₁ : ∀ z, (c' (.oracle z)).toNat ≤ (c (.oracle z)).toNat)
    (h₂ : ∀ i run x, (c' (.step i run x)).toNat ≤ (c (.step i run x)).toNat) {A : Threshold.Adversary (real K W) α} {n} (hA : ∀ i, Law.Calls c (A i) n) (y i) :
    Law.Calls c' ((undress K W α y).run A i) n := by
  rw [← Nat.one_mul n]
  refine run_calls (undress K W α y) (fun _ => .ret trivial) (fun x s => ?_) (fun _ _ => .ret trivial) hA i
  cases x with
  | oracle z => exact ⟨(h₁ z).trans (Nat.mul_one _).ge, fun _ => trivial⟩
  | step i run x => exact ⟨(h₂ ..).trans (Nat.mul_one _).ge, fun _ => trivial⟩
  | _ => exact .ret trivial
theorem undress_sends {A : Threshold.Adversary (real K W) α} {M} (hM : Common.Sends Threshold.Move.isOracle A M) (y) :
    Common.Sends Threshold.Move.isOracle ((undress K W α y).run A) M := undress_calls (fun _ => le_rfl) (fun _ _ _ => le_rfl) hM y
/-- The same layer, with the keys as an input. -/
def undressing (K : MoulinMajority.Kem) (W : Wire G) (α : Type) :
    Common.Layer (Start' K W) (Threshold.Move.Reply (S := real K W)) α (View G × Start W) (Threshold.Move.Reply (S := layered W)) α where
  σ := View G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (dressed K y.1.1 y.1.2 y.2, y.1)
  host x y := (fun r => (r.1, y)) <$> (undress K W α y).host x ()
  last a _ := pure a
theorem undressing_run (A : Threshold.Adversary (real K W) α) (y s) : (undressing K W α).run A (y, s) = (undress K W α y).run A s := by
  refine congrArg (aside _) ?_
  show Prog.serve _ (A (dressed K y.1 y.2 s)) y >>= _ = Prog.serve _ (A (dressed K y.1 y.2 s)) () >>= _
  induction A (dressed K y.1 y.2 s) with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => cases x <;> first | exact congrArg (Prog.ask _) (funext ih) | exact ih _
theorem undressing_passes {A : Threshold.Adversary (real K W) α} {M} (hM : Common.Sends Threshold.Move.isOracle A M) (v : Gains) :
    (v.Bounds Threshold.Move.isOracle A → v.Bounds Threshold.Move.isOracle ((undressing K W α).run A)) ∧
    (v.Back Threshold.Move.isOracle A → v.Back Threshold.Move.isOracle ((undressing K W α).run A)) := by
  have p : (undressing K W α).Profile Threshold.Move.isOracle Threshold.Move.isOracle id := fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  have o : (undressing K W α).Own Threshold.Move.isOracle (onBelow Threshold.Move.isOracle) A 0 :=
    own_of (L := undressing K W α) (a := 0) (k := 0) (z := 0) (Inv := fun _ => True) (fun _ => .ret trivial) (fun x s u _ => by
      cases x with
      | oracle => exact (u rfl).elim
      | step i run x => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => exact .ret trivial) (fun _ _ => .ret trivial) hM (by omega)
  have a := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 ⟨(fun _ => [], 0)⟩ A v 0 o
  have b := back.1 _ _ _ _ _ _ _ _ _ _ _ _ A v 0 p ⟨(fun _ => [], 0)⟩ o
  rw [under_id] at a b
  exact ⟨a, b⟩
theorem undress_gains {A : Threshold.Adversary (real K W) α} {M} (hM : Common.Sends Threshold.Move.isOracle A M) {v : Gains}
    (hv : v.Bounds Threshold.Move.isOracle A) (y) : v.Bounds Threshold.Move.isOracle ((undress K W α y).run A) := by
  have p : (undress K W α y).Profile Threshold.Move.isOracle Threshold.Move.isOracle id := fun x s u => by
    cases x with
    | oracle z => exact ⟨.ask (.inl (.oracle z)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩
    | _ => cases u
  rw [← under_id v]
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ p).1 ⟨()⟩ A v 0 (own_of (L := undress K W α y) (a := 0) (k := 0) (z := 0) (Inv := fun _ => True) (fun _ => .ret trivial) (fun x s u _ => by
      cases x with
      | oracle => exact (u rfl).elim
      | step i run x => exact ⟨le_rfl, fun _ => trivial⟩
      | _ => exact .ret trivial) (fun _ _ => .ret trivial) hM (by omega)) hv

/-! ## The machines -/
variable {fin : α → Seats W → X Bool}
theorem world_counts {c : Threshold.Move (layered W) → Bool} {c' : Svc G → Bool} {k n} (h₀ : ∀ x, ¬ (x matches .wish .. | .kem ..) → c' x = false)
    (h₁ : ∀ i run x (q : Desk G), Pay (fun y => (c' (.wish i y)).toNat) (q.step i W x) ((c (.step i run x)).toNat * k) fun _ => True)
    (h₂ : ∀ j x, (c' (.kem j x)).toNat ≤ (c (.ideal j x)).toNat * k) {A : Threshold.Adversary (layered W) α} (hA : ∀ i, Law.Calls c (A i) n) :
    Law.Calls c' ((worldBy W fin).run A ()) (k * n) := by
  refine run_calls (worldBy W fin) (fun _ => pay_alone ((pay_opening (K := fun _ _ _ => True) (by simp [h₀]) (by simp [h₀])).mono le_rfl fun _ _ => trivial))
    (fun x s => pay_alone ?_) (fun _ _ => pay_alone (pay_side (by simp [h₀]) _)) hA ()
  rcases x with ((z | z) | z) | ⟨i, run, x⟩ | _ | ⟨j, x⟩
  iterate 3 exact .ask _ _ (by simp [h₀]) fun _ => trivial
  · exact pay_ite (fun _ => .map _ ((h₁ i run x _).via fun y => .ask (Svc.wish i y) id le_rfl fun _ => trivial)) fun _ => .ret trivial
  · exact .ret trivial
  · exact pay_ite (fun _ => .ask (Svc.kem j x) _ (h₂ j x) fun _ => trivial) fun _ => .ret trivial
variable {A : Threshold.Adversary (real K W) α} {M S : ℕ}
theorem served_kems (y) : Law.Calls (· matches .kem ..) (served K fin A y) 0 :=
  world_counts (k := 1) (n := 0) (c := (· matches .ideal ..)) (fun x u => by cases x <;> first | rfl | exact (u rfl).elim) (fun _ _ _ _ => Pay.free _) (fun _ _ => le_rfl)
    (undress_calls (c := fun _ => false) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ => Sessions.calls_none _) y)
theorem served_sends (hG : G.Ok) (hS : ∀ i, Law.Calls keyStart (A i) S) (y) : Law.Calls (· matches .wish _ (.send ..)) (served K fin A y) (2 ^ 8 * S) :=
  world_counts (c := keyStart') (fun x u => by cases x <;> first | rfl | exact (u rfl).elim)
    (fun i _ x q => pay_sends (fun x u => by cases x <;> first | rfl | cases u) hG (fun _ => Bool.toNat_le _) q x) (fun _ _ => Nat.zero_le _)
    (undress_calls (fun _ => le_rfl) (fun _ _ _ => by rw [keyStart_step]; exact le_rfl) hS y)
theorem served_tame (hG : G.Ok) (hM : Common.Sends Threshold.Move.isOracle A M) (y) : Tame (fun _ => served K fin A y) M := world_tame hG (undress_sends hM y)
theorem served_owned (hG : G.Ok) (y) : Owned (served K fin A y) [] := world_named hG _
theorem tame_bad {B : Caller (Svc.Ans (G := G))} (t : Tame B M) : Law.Calls Svc.bad (B ()) 0 := calls_fewer (fun x u => by
  rcases x with _ | _ | _ | _ | _ | _ | _ | ⟨_, ⟨_, x⟩ | _ | _ | _ | _ | _⟩
  rotate_left 7
  · cases x <;> first | exact u | exact decide_eq_true (.inl (of_decide_eq_true u))
  all_goals exact u) t.narrow
theorem served_passes (hG : G.Ok) (hM : Common.Sends Threshold.Move.isOracle A M) (v : Gains) :
    (v.Bounds Threshold.Move.isOracle A → v.Bounds Svc.marked (served K fin A)) ∧ (v.Back Threshold.Move.isOracle A → v.Back Svc.marked (served K fin A)) := by
  have e (y : View G) : (fun s => (undressing K W α).run A (y, s)) = (undress K W α y).run A := funext (undressing_run A y)
  have := fed_passes (L := worldBy W fin) (f := Prod.mk) (o := Threshold.Move.isOracle) (o' := Svc.marked) (c := id) (B := (undressing K W α).run A) (v := v) (n := 0)
    (fun m s u => by
      rcases m with ((m | m) | m) | _ | _ | _
      exacts [⟨.ask (.inl (.ora m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, ⟨.ask (.inl (.ask m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩,
        ⟨.ask (.inl (.more m)) .ret, rfl, fun k => And.intro rfl ⟨le_rfl, fun _ => trivial⟩⟩, (nomatch u), (nomatch u), (nomatch u)])
    ⟨⟨⟨([], ()), []⟩, fun _ => {}⟩⟩ fun y => by
      rw [e]
      exact own_of (L := worldBy W fin) (a := 0) (k := 0) (z := 0) (Inv := fun r : Seats W => r.Fit fun _ _ _ => True) (fun _ => pay_alone (pay_opening (fun _ => rfl) fun _ => rfl))
        (fun m r u hr => pay_alone (pay_moving (o := 0) (a := 0) (p := 0) (d := 0) (k := 0) (t := 0) (c := 0) (s := 0) (u := 0) (e := 0) (y := 0) (z := 0) (f := 0) hG
          (fun _ _ => by constructor <;> intros <;> first | trivial | exact le_rfl | (constructor <;> intros <;> exact le_rfl)) (fun _ _ _ => le_rfl)
          (by unfold price rate; omega) m r u hr)) (fun f s => pay_alone (pay_side (fun _ => rfl) _)) (undress_sends hM y) (by omega)
  simp only [under_id, e] at this
  exact ⟨fun h => this.1 ((undressing_passes hM v).1 h), fun h => this.2 ((undressing_passes hM v).2 h)⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem
