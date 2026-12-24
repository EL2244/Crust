import MoulinMajority.Counted.Witness.Combined
import MoulinMajority.Counted.Witness.Proof.CheatersFail
import MoulinMajority.Counted.Witness.Proof.ForgeryWin
import MoulinMajority.Counted.Witness.Proof.LibraryKit
import MoulinMajority.Witness.Bytes.Kit
open Cost.Met MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Cheaters.Witness MoulinMajority.Counted.Witness MoulinMajority.OnBytes MoulinMajority.OnBytes.Witness
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Combined.Witness
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.ByteMove.Run
open Cost.Data (code)
open MoulinMajority.OnBytes (Aim)
open MoulinMajority.Counted.Cheaters.Witness (stored fail_pos)

def send : Witness.Step → Call Tri | .mv m => .inl (Forgery.Witness.move m) | .key j d => .inr (.inl (.key j d))
theorem code_send (x : Witness.Step) : code (send x) = code x.call := by rcases x with (_ | _ | _) | _ <;> rfl
theorem send_no_ora (x : Witness.Step) : (send x).isOra = false := by rcases x with (_ | _ | _) | _ <;> rfl
def tells (a : OnBytes.Aim) : List Witness.Step → Prog (Call Tri) Reply OnBytes.Aim | [] => .ret a | x :: l => .ask (send x) fun _ => tells a l
theorem tells_via (z) (a : OnBytes.Aim) : ∀ l, (tells a l).via (Call.read z) = (Cheaters.Witness.tells a l).via (Cheaters.Call.read z)
  | [] => rfl
  | x :: l => by rcases x with (_ | _ | _) | _ <;> exact congrArg (Prog.ask _) (funext fun _ => tells_via z a l)
theorem rival_tells (z) (a : OnBytes.Aim) (l) : combined z (fun _ => tells a l) = rival z fun _ => Cheaters.Witness.tells a l :=
  funext fun _ => tells_via z a l
def tree (a : OnBytes.Aim) : List Witness.Step → Quantum.Tree none' (Call Tri) Reply OnBytes.Aim | [] => .ret a | x :: l => .ask (send x) fun _ => tree a l
theorem tree_shadow (a : OnBytes.Aim) (i) : ∀ l, (tree a l).shadow i = tells a l
  | [] => rfl
  | _ :: l => congrArg (Prog.ask _) (funext fun _ => tree_shadow a i l)
theorem tree_caps (a : OnBytes.Aim) {ok} : ∀ l, (tree a l).Caps Call.isOra ok 0 0 0
  | [] => trivial
  | x :: l => ⟨(congrArg Bool.toNat (send_no_ora x)).le, fun _ => by rw [Nat.zero_sub]; exact tree_caps a l⟩
theorem tells_calls (a : OnBytes.Aim) {o : Call Tri → Bool} : ∀ {l : List Witness.Step} {n}, l.countP (fun x => o (send x)) ≤ n → Law.Calls o (tells a l) n
  | [], _, _ => trivial
  | x :: l, n, h => by
    rw [List.countP_cons] at h
    exact ⟨by cases e : o (send x) <;> simp_all; omega, fun _ => tells_calls a (by cases e : o (send x) <;> simp_all; omega)⟩
theorem tells_out {a : OnBytes.Aim} {T : OnBytes.Aim → ℕ → Prop} (h : T a 0) : ∀ l, Law.Spends (fun _ => false) (tells a l) 0 T
  | [] => h
  | _ :: l => ⟨le_rfl, fun _ => tells_out h l⟩
theorem fails : Fails := by
  obtain ⟨tab, pk, d, w, m, fair, ⟨s₀, l, f, p, len, short⟩, e⟩ := Cheaters.Witness.stored
  obtain ⟨y, r, e⟩ := List.exists_cons_of_ne_nil e
  let x : Vec 5 Fq := fun k => (y.2.2 k).2
  let a : OnBytes.Aim := .inl (.shareModQ 0 x)
  let Q : Quantum Tri := ⟨none', fun _ => 1, fun _ => tree a l⟩
  have sh : Q.shadow = fun _ => tells a l := funext fun _ => tree_shadow a _ l
  refine ⟨Tri, kit, sampler, Q, hyps_plain machv_machine.1 rfl (by decide)
    (fun j => (Nat.div_le_self ..).trans_lt (j.2.trans (by decide))) fun _ => by show 3 < _; decide,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, (card_le_univ _).trans (by rw [Fintype.card_fin]; decide),
      plain_caps_kem.1, plain_caps_kem.2⟩, ⟨textSearch⟩, ?_, ⟨?_, fun _ => tree_caps a l⟩, fun i => ?_, fun z n level => ?_⟩
  · rw [sh]
    refine ⟨fun _ => tells_calls a (List.countP_le_length.trans len.le), fun _ => ⟨tells_calls a (List.countP_eq_zero.2 fun u hu c => ?_).le,
      tells_out ?_ l⟩⟩
    · refine (of_decide_eq_true c).2.elim (not_lt.2 (code_send u ▸ short u hu)) ?_
      rcases u with (_ | _ | _) | _ <;> exact id
    · have := fun_size' x fun _ => fq_size' _
      show 1 + (Nat.size 3 + 1 + (1 + (code x).size + 1) + 1) + 1 ≤ 2 ^ 31
      rw [show Nat.size 3 = 2 from rfl]; omega
  · show ∑ _ : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp
  · rw [sh]; exact tells_calls a (List.countP_eq_zero.2 fun u _ => by simp [send_no_ora]).le
  · rw [sh, rival_tells]
    refine fail_pos z n level fair f p (congrArg pure (decide_eq_true ⟨y, ?_, fun _ => rfl⟩))
    show m.1.2.2.stored[0]? = some y
    rw [e]; rfl
end MoulinMajority.Counted.Combined.Witness
