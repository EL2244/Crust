import Stateless.Steps.Proof.Realizes.Claims
import Stateless.Steps.Proof.Realizes.Pays
/-! # The price of a request

One count serves the calls of the oracles, the asks of the simulator and the refused tests. A call of an oracle costs `a`, step 5
costs `u`, step 7 costs `k`, steps 8 and 9 cost `2 k` each, and a refused test of a MAC costs `δ`. A request costs at most
`128 a + u + 3 k + δ`. -/
noncomputable section
namespace Stateless.Steps.Ops
open Classical Finset Function Common
open Nunatak.Engine (B32 B64)
open Stateless.Sessions (Index Item Pieces)

variable {P : Setup} {Memo : Type}
/-- The price of an operation with its answer. -/
def price (a u k δ : ℕ) : (x : Op P Memo) → Op.Reply P x → ℕ
  | .inl (.check ..), r => if (r : Prop) then 0 else δ
  | .inl (.etaCheck ..), r => if (r : Prop) then 0 else δ
  | .inl x, _ => a * Op.cost (Memo := Memo) (.inl x)
  | .inr (.unmask ..), _ => u
  | .inr (.step7 ..), _ => k
  | .inr (.step8 ..), _ | .inr (.step9 ..), _ => 2 * k
  | .inr (.tags ..), _ | .inr (.step6 ..), _ => 0
/-- The price of reply `n` at place `y`, after its delivery is open. -/
def replyPrice (a u k E : ℕ) (y : Place) (n : ℕ) : ℕ :=
  (if n = E + 1 then 13 * a else 0) + (if n = E + 2 then 28 * a else 0) + (if n = E + 3 then u else 0) +
    (if n = E + 5 then k else 0) + if n = (if y = 2 then E + 6 else E + 7) then 2 * k else 0
/-- The price of deliveries from `n` on, with their replies. -/
def restPrice (a u k E : ℕ) (y : Place) (n : ℕ) : ℕ :=
  (12 - n) * (7 * a) + (if n < E + 1 then 13 * a else 0) + (if n < E + 2 then 28 * a else 0) + (if n < E + 3 then u else 0) +
    (if n < E + 5 then k else 0) + if n < (if y = 2 then E + 6 else E + 7) then 2 * k else 0
theorem restPrice_step (a u k E : ℕ) (y : Place) {n : ℕ} (hn : n < 12) :
    7 * a + replyPrice a u k E y (n + 1) + restPrice a u k E y (n + 1) ≤ restPrice a u k E y n := by
  have one (t x : ℕ) : (if n + 1 = t then x else 0) + (if n + 1 < t then x else 0) ≤ if n < t then x else 0 := by
    split_ifs <;> omega
  have : (12 - n) * (7 * a) = 7 * a + (12 - (n + 1)) * (7 * a) := by
    rw [show 12 - n = 12 - (n + 1) + 1 by omega, add_mul, one_mul, add_comm]
  have := one (E + 1) (13 * a); have := one (E + 2) (28 * a); have := one (E + 3) u; have := one (E + 5) k
  have := one (if y = 2 then E + 6 else E + 7) (2 * k)
  unfold replyPrice restPrice
  omega
theorem restPrice_zero (a u k E : ℕ) (y : Place) : restPrice a u k E y 0 ≤ 125 * a + u + 3 * k := by
  unfold restPrice; split_ifs <;> omega
/-- A request has at most 12 deliveries. -/
theorem last_le (s : Sess) (y : Place) : s.last y ≤ 12 := by
  have : s.C.E ≤ 6 ∧ (s.kind ≠ .nonces → s.C.E ≤ 5) := by
    obtain ⟨k, p, S⟩ := s
    show (planOf k p).E ≤ 6 ∧ (k ≠ .nonces → (planOf k p).E ≤ 5)
    cases k <;> cases p <;> decide
  unfold Sess.last
  split_ifs with _ h <;> first | omega | (have := this.2 h; omega)

variable {a u k δ : ℕ}
theorem costs_core (x : Core P) {m : ℕ} (h : ∀ r, price (Memo := Memo) a u k δ (.inl x) r ≤ m) :
    Costs (price a u k δ) (core x : Code P Memo _) m := .call h
theorem costs_ext (x : Ext P Memo) {m : ℕ} (h : ∀ r, price a u k δ (.inr x) r ≤ m) : Costs (price a u k δ) (ext x) m := .call h
theorem costs_ro (x : Call P) : Costs (price a u k δ) (core (.ro x) : Code P Memo _) a := costs_core _ fun _ => (mul_one a).le
theorem stops_body (inbox : Place → Option (Payload P)) (x : Place) :
    Stops (price (P := P) (Memo := Memo) a u k δ) δ (bodyFrom inbox x) 0 := by
  unfold bodyFrom; split; exacts [.pure _, .fail]
/-- A refused test ends the request. -/
theorem stops_test {p : Code P Memo Prop} (hp : Pays (price a u k δ) p fun r m => m = if r then 0 else δ) :
    Stops (price a u k δ) δ (OptionT.lift p >>= need) 0 := by
  refine Pays.bind (Pays.bind (hp.mono fun r m e => ?_))
  show Pays _ (need r : OptionT (Code P Memo) Unit).run _
  unfold need
  split_ifs at e ⊢
  · exact ⟨e.le, trivial⟩
  · exact e.le.trans (zero_add δ).ge
theorem stops_checkMac (x : Mac P) (t : B32) : Stops (price (Memo := Memo) a u k δ) δ (checkMac x t) 0 :=
  stops_test fun _ => rfl
theorem stops_firstOf (k₁ : KeyName) (VP : B64) (c : Coins P) (T : Side) :
    Stops (price (Memo := Memo) a u k δ) δ (firstOf k₁ VP c T) a :=
  (Stops.need _).free fun _ _ => .lift (costs_core _ fun _ => (mul_one a).le)

variable (F : Pieces) (settle : Memo → Rounded → Rounded) (A : Mat) (s : Sess) (l : Dig) (g : Index → Vec 5 (ZMod 8)) (y : Place)
  (n : ℕ) (inbox : Place → Option (Payload P)) (z : Run P Memo)

/-! ## Links and views -/
theorem costs_sendAll (V : B64) (out : Place → Option (Payload P)) :
    Costs (price (Memo := Memo) a u k δ) (sendAll s y n V out) 0 := by
  refine .each fun x => ?_
  rcases out x with _ | m
  · exact .pure _
  · refine .map ?_
    cases m <;> first
      | exact .free (.map (costs_core _ fun _ => le_rfl)) fun _ => .free (costs_core _ fun _ => le_rfl) fun _ => .pure _
      | exact .free (.pure _) fun _ => .free (costs_core _ fun _ => le_rfl) fun _ => .pure _
theorem costs_streams (V : B64) : Costs (price a u k δ) (streams s y n V z) 0 := by
  have st (j : Party) : Costs (price (P := P) (Memo := Memo) a u k δ) (core (.stream j V)) 0 := costs_core _ fun _ => le_rfl
  exact .ite (.free (st _) fun _ => .ite (.free (st _) fun _ => .pure _) (.pure _)) (.ite (.free (st _) fun _ => .pure _) (.pure _))
theorem stops_decrypt (V : B64) (x : Place) (w : Wire P) : Stops (price (Memo := Memo) a u k δ) δ (decrypt s n V x y w) 0 := by
  refine (stops_checkMac _ _).free fun _ _ => ?_
  split
  · exact (Stops.need _).free fun _ _ => (Stops.lift (costs_core _ fun _ => le_rfl)).free fun _ _ => .pure _
  · exact .pure _
theorem costs_slotOf (w : Option (Wire P)) : Costs (price (Memo := Memo) a u k δ) (slotOf w) a := by
  cases w; exacts [.pure _, .map (costs_ro _)]
/-- A delivery costs at most seven calls, and each of its messages was due. -/
theorem stops_openDelivery (d : Delivery P) :
    Stops (price a u k δ) δ (openDelivery s y n d z) (7 * a) fun r => ∀ x, (r.1 x).isSome → s.Due n x y := by
  refine (Stops.need _).free fun _ due => (Stops.each (a := 2 * a) (T := fun x o => o.isSome → s.Due n x y) fun x => ?_).bind
    (by omega) fun inbox e => (Stops.lift (costs_ro _)).bind (by omega) fun _ _ => .ret e
  refine .ite (fun _ => .ret (by simp)) fun _ => (Stops.lift (costs_slotOf _)).bind (by omega) fun _ _ =>
    (Stops.need _).free fun _ _ => (Stops.lift (costs_slotOf _)).bind (by omega) fun _ _ => (Stops.need _).free fun _ _ => ?_
  have := (due x).2
  split
  · rename_i w e
    exact .map ((stops_decrypt s y n _ x w).mono (Nat.zero_le _) fun _ _ _ => this.1 (by simp [e]))
  · exact .ret (by simp)

/-! ## The rounds -/
theorem stops_dealerRound (hn : n ≤ s.C.E + 2) :
    Stops (price a u k δ) δ (dealerRound F A s l n inbox z) (replyPrice a u k s.C.E 0 n) := by
  have part (V ms c y) : Costs (price a u k δ) (dealerPart F A s l V z ms c y) 0 :=
    .free (costs_core _ fun _ => le_rfl) fun _ =>
      .free (.each fun _ => .ite (costs_ext _ fun _ => le_rfl) (.pure _)) fun _ => .pure _
  have verdict (y) : Stops (price a u k δ) δ (dealerVerdict F A s l inbox z y) (2 * a) :=
    (stops_body ..).free fun _ _ => (stops_firstOf ..).bind (by omega) fun _ _ =>
      (Stops.lift (costs_ro _)).bind (by omega) fun _ _ => .pure _
  refine .ite (fun _ => .pure _) fun _ => .ite (fun e => .lift ?_) fun _ => ?_
  · refine .mono (a := 13 * a) ?_ (by rw [replyPrice, if_pos e]; omega)
    exact (costs_ro _).bind (by omega) fun _ => (costs_core _ fun _ => le_rfl).bind (show a * 12 ≤ _ by omega) fun _ =>
      .free (part _ _ _ _) fun _ => .free (part _ _ _ _) fun _ => .pure _
  · refine .mono (a := 28 * a) ?_ (by rw [replyPrice, if_pos (show n = s.C.E + 2 by omega)]; omega)
    exact (verdict 1).bind (by omega) fun _ _ => (verdict 2).bind (by omega) fun _ _ => .pure _
theorem stops_early (r : Fin 64 → Fin 1536 → ℕ) (hn : n ≤ s.C.E + 2) :
    Stops (price a u k δ) δ (early F A s l r y n inbox z) (replyPrice a u k s.C.E y n) := by
  have body (x) : Stops (price (P := P) (Memo := Memo) a u k δ) δ ((·.1) <$> bodyFrom inbox x) 0 := .map (stops_body ..)
  refine .ite (fun _ => .pure _) fun _ => .ite (fun _ => ?_) fun _ => ?_
  · unfold opener
    extract_lets o
    rename_i jp
    have first (dealt) : Stops (price a u k δ) δ (jp dealt) (replyPrice a u k s.C.E y n) := by
      unfold jp
      extract_lets jp'
      have second (heard) : Stops (price a u k δ) δ (jp' heard) (replyPrice a u k s.C.E y n) := by
        refine .ite (fun _ => .pure _) fun _ => .lift ?_
        refine (costs_core _ fun _ => le_rfl).bind (show a * 13 ≤ _ from ?_) fun _ => .pure _
        rw [replyPrice, if_pos (show n = s.C.E + 1 by omega)]; omega
      exact .ite (fun _ => (body _).free fun _ _ => second _) fun _ => second _
    exact .ite (fun _ => (body _).free fun _ _ => first _) fun _ => first _
  · refine .mono (a := 28 * a) ?_ (by rw [replyPrice, if_pos (show n = s.C.E + 2 by omega)]; omega)
    refine (stops_body ..).free fun _ _ => (stops_body ..).free fun _ _ =>
      (Stops.lift (costs_core _ fun _ => le_rfl)).bind (show a * 13 ≤ _ by omega) fun _ _ =>
      (Stops.lift (costs_ro _)).bind (show a ≤ _ - a * 13 by omega) fun _ _ =>
      (Stops.lift (costs_ro _)).bind (show a ≤ _ - a * 13 - _ by omega) fun _ _ => .ite (fun _ => ?_) fun _ => ?_
    · exact (Stops.map (U := fun _ => True) (stops_firstOf ..)).bind (show a ≤ _ - a * 13 - _ - _ by omega) fun _ _ =>
        (Stops.lift (costs_ro _)).bind (show a ≤ _ - a * 13 - _ - _ - _ by omega) fun _ _ =>
        (Stops.need _).free fun _ _ => .pure _
    · exact (Stops.lift (costs_core _ fun _ => le_rfl)).bind (show a * 12 ≤ _ - a * 13 - _ - _ by omega) fun _ _ =>
        (Stops.lift (costs_ro _)).bind (show a ≤ _ - a * 13 - _ - _ - a * 12 by omega) fun _ _ =>
        (Stops.need _).free fun _ _ => .pure _
theorem stops_late (due : ∀ x, (inbox x).isSome → s.Due (n - 1) x y) :
    Stops (price a u k δ) δ (late F settle A s l g y n inbox z) (replyPrice a u k s.C.E y n) := by
  refine .ite (fun e => ?_) fun _ => (Stops.some' _).free fun memo _ => .ite (fun _ => ?_) fun _ => ?_
  · refine .mono (a := u) ?_ (by rw [replyPrice, if_pos e]; omega)
    exact (stops_body ..).free fun _ _ => (stops_body ..).free fun _ _ => (Stops.need _).free fun _ _ =>
      (Stops.mk (costs_ext _ fun _ => le_rfl)).bind le_rfl fun _ _ => .pure _
  · unfold rounder
    refine (stops_body ..).free fun _ _ => ?_
    rw [← bind_assoc]
    exact (stops_test (p := core (.etaCheck ..)) fun _ => rfl).free fun _ _ => .ite (fun _ => .pure _) fun _ =>
      .ite (fun _ => .map (.mk (costs_ext _ fun _ => Nat.zero_le _))) fun _ => .pure _
  · have due := due (across y)
    unfold signer
    split
    · refine (Stops.need _).free fun _ e => (Stops.mk (costs_ext _ fun _ => le_rfl)).bind ?_ fun _ _ => .pure _
      rw [replyPrice, if_pos e]; show k ≤ _; omega
    · rename_i e'
      refine (Stops.need _).free fun _ e => (Stops.mk (costs_ext _ fun _ => le_rfl)).bind ?_ fun _ _ => .pure _
      have := (due (by simp [e'])).2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
      have two : y = 2 := this.2.elim (·.2.2) fun e => by omega
      rw [replyPrice, if_pos two, if_pos e]; show 2 * k ≤ _; omega
    · rename_i e'
      refine (Stops.need _).free fun _ e => (Stops.mk (costs_ext _ fun _ => le_rfl)).bind ?_ fun _ _ => .pure _
      have := (due (by simp [e'])).2
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
      have one : y = 1 := this.2.elim (fun e => by omega) (·.2.2)
      rw [replyPrice, if_neg (show y ≠ 2 by simp [one]), if_pos e.1]; show 2 * k ≤ _; omega
    · exact .fail
    · exact .pure _
theorem stops_round (V : B64) (last : n ≤ s.last y) (due : ∀ x, (inbox x).isSome → s.Due (n - 1) x y) :
    Stops (price a u k δ) δ (round F settle A s l g y n V inbox z) (replyPrice a u k s.C.E y n) := by
  refine (Stops.lift (costs_streams ..)).free fun z _ => Stops.bind (T := fun _ => True) ?_ le_rfl fun _ _ =>
    (Stops.lift (costs_sendAll ..)).free fun _ _ => .pure _
  refine .ite (fun e => .map ?_) fun _ => .ite (fun e => stops_early F A s.blank l y n inbox z _ e) fun _ =>
    stops_late F settle A s l g y n inbox z due
  subst e
  exact stops_dealerRound F A s.blank l n inbox z last

/-! ## A request -/
theorem stops_start (rq : Request P) : Stops (price (Memo := Memo) a u k δ) δ (start l rq) 0 := by
  refine (Stops.need _).free fun _ _ => (Stops.some' _).free fun y _ => .ite (fun _ => .pure _) fun _ =>
    (Stops.forM (fun f => ?_) _).free fun _ _ => (Stops.need _).free fun _ _ => .pure _
  unfold holds
  split
  · exact stops_checkMac _ _
  · exact (stops_checkMac _ _).free fun _ _ => stops_checkMac _ _
theorem stops_rounds (rq : Request P) : Stops (price a u k δ) δ (rounds F settle A l rq y g) (128 * a + u + 3 * k) := by
  have last := last_le rq.sess y
  have := restPrice_zero a u k rq.sess.C.E y
  refine (Stops.need _).free fun _ len => (Stops.lift (costs_ro _)).bind (by omega) fun _ _ =>
    ((stops_round F settle A rq.sess l g y 0 _ _ _ (Nat.zero_le _) (by simp)).mono (b := 0) ?_).free fun _ _ =>
      (Stops.foldlM (N := rq.sess.last y) (w := fun n => 7 * a + replyPrice a u k rq.sess.C.E y (n + 1)) (fun x d n hn => ?_)
        (fun n hn => restPrice_step a u k _ y (by omega)) _ 0 (by omega) _).bind (by omega) fun _ _ =>
      (Stops.lift (.mapM (fun f => ?_) _)).free fun _ _ => .pure _
  · rw [replyPrice, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by split <;> omega)]
  · exact (stops_openDelivery ..).bind (by omega) fun _ due =>
      (stops_round F settle A rq.sess l g y (n + 1) _ _ _ hn due).mono (by omega)
  · exact .free (costs_core _ fun _ => le_rfl) fun _ =>
      .free (.each fun _ => .ite (.pure _) (costs_core _ fun _ => le_rfl)) fun _ => .pure _
/-- **The price of a call and of a request.** -/
theorem costs_host (H : Bytes → Out) (pk : PK) (J : Party) (x : Asks P) (z : Notes) :
    Costs (price a u k δ) (host F settle A H pk J x z) (if x.isLeft then a else 128 * a + u + 3 * k + δ) := by
  rcases x with x | rq
  · exact .map (costs_ro x)
  refine .ite (.pure _) (Pays.bind (Pays.mono (stops_start _ rq) fun o m e => ?_))
  rcases o with _ | ⟨y, g⟩
  · exact le_trans e (by simp)
  · obtain rfl : m = 0 := Nat.le_zero.1 e.1
    simp only [zero_add]
    exact Costs.bind (stops_rounds F settle A _ g y rq).costs le_rfl fun _ => .pure _
/-- **The price of a run** with `c` calls and `n` requests. -/
theorem costs_play (H : Bytes → Out) (pk : PK) (J : Party) {α : Type} {p : Prog (Asks P) (Asks.Reply P) α} {c n : ℕ}
    (hc : a = 0 ∨ p.Calls Sum.isLeft c) (hn : p.Calls Sum.isRight n) :
    Costs (price a u k δ) (play F settle A H pk J p) (a * c + (128 * a + u + 3 * k + δ) * n) :=
  Pays.serve (costs_host F settle A H pk J) hc hn _
/-- Each operation has an answer. -/
theorem Op.answers (x : Op P Memo) : Nonempty (Op.Reply P x) := by
  rcases x with x | x
  · cases x
    case ro x => cases x <;> infer_instance
    case «seal» | «unseal» => exact ⟨(0 : Body P)⟩
    all_goals infer_instance
  · cases x <;> infer_instance
end Stateless.Steps.Ops
