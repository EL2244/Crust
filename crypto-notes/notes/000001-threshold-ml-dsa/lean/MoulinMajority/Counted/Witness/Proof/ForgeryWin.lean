import MoulinMajority.Counted.Witness.Forgery
import MoulinMajority.Counted.Witness.Proof.LibraryWin
open Common Cost
noncomputable section
set_option exponentiation.threshold 1100
namespace MoulinMajority.Counted.Forgery.Witness
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes
open Cost.Data (code)
open MoulinMajority.Counted.Witness (Mv tellsReal blocks_tells win_pos stored none')
variable {G : Setup} {α : Type}

def move : Mv G → Call G | .roster ρ d => .committee ρ d | .start j d => .start j d | .reply c u v => .reply c u v
theorem code_move (m : Mv G) : code (move m) = code m.call := by cases m <;> rfl
theorem move_no_ora (m : Mv G) : (move m).isOra = false := by cases m <;> rfl
def tells (a : α) : List (Mv G) → Prog (Call G) Call.Reply α | [] => .ret a | m :: l => .ask (move m) fun _ => tells a l
theorem plain_tells (a : α) (l : List (Mv G)) (i) : (plain α).run (fun _ => tells a l) i = tellsReal a l := by
  suffices h : ∀ T, Prod.fst <$> ((tells a l).serve (plain α).host () >>= fun r => (plain α).last r.1 r.2).serve
    (Common.keeps (plain (G := G) α).ν) T = tellsReal a l from h _
  induction l with
  | nil => exact fun _ => rfl
  | cons m l ih => intro T; cases m <;> exact congrArg (Prog.ask _) (funext fun _ => ih T)
theorem win_tells (k : Kit G) (last) (a : α) (l : List (Mv G)) :
    win k last (fun _ => tells a l) = Counted.win k last fun _ => Counted.Witness.tells a l := by
  rw [win, Counted.win, funext (plain_tells a l), funext (blocks_tells a l)]
def tree (a : α) : List (Mv G) → Quantum.Tree none' (Call G) Call.Reply α | [] => .ret a | m :: l => .ask (move m) fun _ => tree a l
def foe (a : α) (l : List (Mv G)) : Quantum G α := ⟨none', fun _ => 1, fun _ => tree a l⟩
theorem foe_shadow (a : α) (l : List (Mv G)) : (foe a l).shadow = fun _ => tells a l := by
  funext i
  show (tree a l).shadow _ = _
  induction l with
  | nil => rfl
  | cons m l ih => exact congrArg (Prog.ask _) (funext fun _ => ih)
theorem foe_caps (a : α) (l : List (Mv G)) : (foe a l).Caps Call.isOra 1 0 0 0 := by
  refine ⟨by
    show ∑ _ : (Fin 0 → Unit) × (Fin 0 → Unit) × Unit, ‖(1 : ℂ)‖ ^ 2 = 1
    simp, fun i => ?_⟩
  show (tree a l).Caps _ _ 0 0 0
  induction l with
  | nil => trivial
  | cons m l ih => exact ⟨by rw [move_no_ora]; rfl, fun _ => by rw [Nat.zero_sub]; exact ih⟩
theorem tells_calls (a : α) {o : Call G → Bool} : ∀ {l : List (Mv G)} {n}, l.countP (fun m => o (move m)) ≤ n → Law.Calls o (tells a l) n
  | [], _, _ => trivial
  | m :: l, n, h => by
    rw [List.countP_cons] at h
    exact ⟨by cases e : o (move m) <;> simp_all; omega, fun _ => tells_calls a (by cases e : o (move m) <;> simp_all; omega)⟩
theorem tells_brief [Data α] {x : Caps} {a : α} {l : List (Mv G)} (h : l.length ≤ x.M) (h' : ∀ m ∈ l, (code m.call).size ≤ x.B)
    (ha : (code a).size ≤ x.B) : Brief x fun _ => tells a l := by
  refine ⟨fun _ => tells_calls a (List.countP_le_length.trans h), fun _ => ⟨tells_calls a ?_, ?_⟩⟩
  · exact (List.countP_eq_zero.2 fun m hm => by simpa [code_move] using fun _ => h' m hm).le
  · clear h h'
    induction l with
    | nil => exact ha
    | cons m l ih => exact ⟨le_rfl, fun _ => ih⟩
theorem wins_of (h : ∃ D, Samples D (1 / 2 ^ 1000)) : Wins := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨tab, pk, w, m, fair, ⟨s₀, l, f, p, len, short⟩, e⟩ := stored
  obtain ⟨y, r, e⟩ := List.exists_cons_of_ne_nil e
  let a : Win := .shareModQ 0 fun k => (y.2.2 k).2
  refine ⟨Tri, kit, D, foe a l, ⟨machv_machine.1, le_rfl, hD, by decide, fun j => (Nat.div_le_self ..).trans_lt (j.2.trans (by decide)),
    fun _ => by show 3 < _; decide, fun s => ?_⟩, by decide, ?_, foe_caps a l, fun i => ?_, fun b => ?_⟩
  · show (List.ofFn s ++ List.replicate 1504 0).length ≤ _ ∧ (List.ofFn s).length ≤ _
    rw [List.length_append, List.length_ofFn, List.length_replicate]; omega
  · rw [foe_shadow]
    refine tells_brief len.le short ?_
    have := Core.fun_size (fun k : Fin _ => ((y.2.2 k).2 : Fq) : Vec 5 Fq) fun _ => Core.fq_size _
    show Nat.size 3 + 1 + (Nat.size 0 + 1 + (code (fun k : Fin _ => ((y.2.2 k).2 : Fq) : Vec 5 Fq)).size + 1) + 1 ≤ 2 ^ 30
    rw [show Nat.size 3 = 2 from rfl, Nat.size_zero]; omega
  · rw [foe_shadow]; exact tells_calls a (List.countP_eq_zero.2 fun m _ => by simp [move_no_ora]).le
  · rw [foe_shadow, win_tells]
    refine win_pos fair f p (congrArg pure (decide_eq_true ⟨y, ?_, fun _ => rfl⟩))
    show m.1.2.2.stored[0]? = some y
    rw [e]; rfl
end MoulinMajority.Counted.Forgery.Witness
