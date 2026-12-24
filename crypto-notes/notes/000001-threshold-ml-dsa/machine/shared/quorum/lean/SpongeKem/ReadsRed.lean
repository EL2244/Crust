import SpongeKem.ReadsCtrl
import SpongeKem.Def
import Adaptive.JBud
/-! The wrappers above the model: a query of the adversary or of the erased code reads once, at once or when it is routed. -/
namespace Threshold.Moulin.Ora
open Skel Skel.Prog E2E E2E.RO E2E.AX Spec Classical
variable {α β : Type} {xa : Tbl → Rho → Mat} {sb : Sb} {m : α → Nat} {k : Nat}

theorem Rd.point {Q A : Type} {c : Q → Nat} (p : XQ) (f : Y → α) : Rd c nil 1 fun O => (.ret (f (O p)) : Prog Q A α) :=
  .read p fun y => by simp only [setAt_self]; exact .ret _ (Nat.le_refl _)
theorem Rd.then {Q A : Type} {c : Q → Nat} {P : Prog Q A β} {n : Nat} (h : P.Budget c n) {F : Tbl → β → Prog Q A α} (hF : ∀ b, Rd c m k (F · b)) :
    Rd c m (k + n) fun O => P.bind (F O) := (Rd.const h).bind hF
theorem Rd.pass {Q A : Type} {c : Q → Nat} {q : Q} {f : Tbl → A → Prog Q A α} (h : ∀ a, Rd c m k (f · a)) (e : c q = 0) :
    Rd c m k fun O => .ask q (f O) := .more (.ask q h) (Nat.le_of_eq (by rw [e]; rfl))
theorem known_xa (x x') {p : XQ} (h : ¬ TPt p) : Orc.known ⟨x, sb⟩ (fun _ => []) p = Orc.known ⟨x', sb⟩ (fun _ => []) p := by
  obtain ⟨d, y, i⟩ := p
  cases d
  case shake256 => rfl
  case cshake => rfl
  refine (if_neg fun ⟨a, b, c⟩ => h ⟨?_, .inl ⟨rfl, ?_, c⟩⟩).trans (if_neg fun ⟨a, b, c⟩ => h ⟨?_, .inl ⟨rfl, ?_, c⟩⟩).symm
  all_goals
    dsimp only
    rw [a]
    first
    | simp [rhoBytes, tab]; done
    | intro v hv
      rcases List.mem_append.1 hv with e | e
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 e; exact Nat.mod_lt _ (by decide)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at e; omega
theorem askR_rd (p : XQ) : Rd RCmd.isHash nil 1 fun O => askR ⟨xa O, sb⟩ O p := by
  unfold askR answerT Orc.answer
  by_cases t : TPt p
  · simp only [if_pos t]; exact .point p id
  · simp only [if_neg t, fun O => known_xa (sb := sb) (xa O) (fun _ _ _ => 0) t]
    exact .const (k := 0) (budget_askR costs_all.1 ⟨fun _ _ _ => 0, sb⟩ (fun _ => []) p)
theorem upA_rd {c : RCmd K → Nat} {F : Tbl → RC α} (h : Rd c m k F) : Rd (RCmdA.cost c 0) m k fun O => upA (F O) := by
  induction h with
  | ret x a => exact .ret x a
  | ask x _ ih =>
    simp only [upA]
    refine .ask (c := RCmdA.cost c 0) (.c x) fun a => ?_
    cases a <;> first | exact ih _ | exact .fail
  | coin d _ ih => simp only [upA]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
theorem stopA_rd {c : RCmdA K → Nat} {F : Tbl → RCA α} (h : Rd c nil k F) : Rd c nil k fun O => stopA (F O) := by
  induction h with
  | ret x a => exact .ret _ a
  | ask x _ ih => simp only [stopA]; exact .ask x fun a => .ite (.ret _ (Nat.zero_le _)) (ih a)
  | coin d _ ih => simp only [stopA]; exact .coin d ih
  | more _ l ih => exact .more ih l
  | read c _ ih => exact .read c ih
theorem turn_rd (ok s) (q : RCmd K) : Rd nil nil q.isHash fun O => turn O ok s q := by
  cases q with
  | hash x => exact .ite (.point _ fun y => (RAns.y y, s)) (.zero _)
  | _ => exact .still fun _ => rfl
theorem routed_rd {F : Tbl → RC Out} (h : Rd RCmd.isHash nil k F) : Rd nil nil k fun O => routed O (F O) :=
  (h.via (turn_rd _) _).bind fun _ => .zero _
theorem turnA_rd (s) (q : RCmdA K) : Rd (RCmdA.cost nil 0) nil (q.cost RCmd.isHash 0) fun O => turnA O s q := by
  cases q with
  | c x => exact (upA_rd (turn_rd _ s.1 x)).map _ fun _ => Nat.le_refl _
  | corrupt p => exact .pass (fun _ => .ret _ (Nat.le_refl _)) rfl
theorem routedA_rd (U) {F : Tbl → RCA Out} (h : Rd (RCmdA.cost RCmd.isHash 0) nil k F) : Rd (RCmdA.cost nil 0) nil k fun O => routedA O U (F O) :=
  (h.via turnA_rd _).bind fun _ => (upA_rd (.zero _)).map _ fun _ => Nat.le_refl _

variable {code : Entry → Lang.Proc} (room : Setup → E2E.Head → Nat → Nat → Prop) {C : Nat} (hC : ∀ e, ∃ n, n < C ∧ (code e).cost = some n)
include hC
theorem red_rd (W U s) (q : Cmd XQ) : Rd RCmd.isHash nil (q.isXof + C * q.isCall) fun O => red code room W U ⟨xa O, sb⟩ O s q := by
  obtain ⟨C, rfl⟩ : ∃ D, C = D + 1 := ⟨C - 1, by obtain ⟨_, hn, -⟩ := hC .make; omega⟩
  have er : ∀ e pub inp msg x y z ws (f : _ → Threshold.Ans × Shadow), Rd RCmd.isHash nil C fun O =>
      (onto (askR ⟨xa O, sb⟩ O) (erased (code e) pub inp msg x y z ws)).map f := fun e _ _ _ _ _ _ _ _ =>
    let ⟨_, hn, hc⟩ := hC e
    (Rd.onto askR_rd ((erased_budget hc ..).mono (Nat.le_of_lt_succ hn))).map _ fun _ => Nat.le_refl _
  have no : ∀ k (x : Threshold.Ans × Shadow), Rd (A := RAns K) (RCmd.isHash (K := K)) nil k fun _ => .ret x := fun _ _ => .ret _ (Nat.zero_le _)
  have h := costs_all.1
  cases q with
  | xof p => exact (askR_rd p).map _ fun _ => Nat.le_refl _
  | make p =>
    refine .more (k' := C) (.ite (.pass (fun a => ?_) rfl) (no ..)) (by simp [Cmd.isXof, Cmd.isCall])
    cases a <;> first | exact er .. | exact .fail
  | claim p ek => exact .more (.const (k := 0) (red_budget h code room W U _ hC ⟨fun _ _ _ => 0, sb⟩ (fun _ => []) s (.claim p ek))) (by simp)
  | copy n kg => exact .more (.const (k := 0) (red_budget h code room W U _ hC ⟨fun _ _ _ => 0, sb⟩ (fun _ => []) s (.copy n kg))) (by simp)
  | start p e other x y inp coins =>
    refine .more (k' := C + 0 + 1) ?_ (by simp [Cmd.isXof, Cmd.isCall])
    simp only [red]
    split
    · refine .ite (.then (P := askH _) (n := 1) ⟨Nat.le_refl _, fun x => by dsimp only; split; trivial; exact budget_fail _ _⟩ fun v =>
        .then (k := C) (n := 0) ((budget_give _ _).mono ?_) fun _ => er ..) (no ..)
      generalize accepted room W U s.w p e other x y inp.nat coins.nat _ _ = t
      cases t with
      | none => exact Nat.zero_le _
      | some t => simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]; split <;> exact Nat.le_refl _
    · exact no ..
  | call n e inp msg =>
    refine .more (k' := C + 0) ?_ (by simp [Cmd.isXof, Cmd.isCall])
    simp only [red]
    split
    · refine .ite (.then (k := C) (n := 0) ((budget_give _ _).mono ?_) fun _ => er ..) (no ..)
      cases s.ix.getD n none with
      | none => exact Nat.zero_le _
      | some j => simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact h.call ..
    · exact no ..
  | hear p inp =>
    refine .more (k' := C + 0) ?_ (by simp [Cmd.isXof, Cmd.isCall])
    simp only [red]
    split
    · refine .then (k := C) (n := 0) ((budget_give _ _).mono ?_) fun _ => er ..
      cases hearRead (W p.1) p.2 inp.nat <;> exact Nat.le_refl _
    · exact no ..
theorem padR_rd (W U) {A : Adv XQ} {q n : Nat} (hq : A.Budget Cmd.isXof q) (hn : A.Budget Cmd.isCall n) :
    Rd RCmd.isHash nil (q + C * n) fun O => padR code room W U ⟨xa O, sb⟩ O A :=
  (Rd.pot (ψ := nil) (red_rd room hC W U) (hq.add (hn.scale C)) _).map _ fun _ => Nat.le_refl _
theorem redC_rd (x : Shade) (c : Cmd XQ) : Rd (RCmdA.cost RCmd.isHash 0) (fun r => C * r.2.acts.length)
    (c.isXof + 2 * C * c.isCall + C * x.acts.length) fun O => redC code room ⟨xa O, sb⟩ O x c := by
  refine .more ((upA_rd ((red_rd room hC _ _ x.s c).frame (C * (c.isCall + x.acts.length)))).map _ fun r =>
    Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_left ..)) (by grind)
  rw [List.length_append]
  refine Nat.add_le_add_right ?_ _
  cases c with
  | xof => exact Nat.le_refl 0
  | _ => exact Option.length_toList_le
theorem redF_rd (x : Shade) (p : Id) : Rd (RCmdA.cost RCmd.isHash 0) (fun r => C * r.2.acts.length) (C * x.acts.length)
    fun O => redF code ⟨xa O, sb⟩ O x p := by
  unfold redF
  refine .ite (.pass (fun y => ?_) rfl) (.ret _ (Nat.le_refl _))
  match y with
  | .a _ => exact .fail
  | .opened none => exact .ret _ (Nat.le_refl _)
  | .opened (some y) =>
    dsimp only
    refine .more ((upA_rd ((Rd.onto askR_rd (redoAll_budget (N := C) (fun e s i => ?_) _ _ _)).frame
      (C * (x.acts.filter (·.1 ≠ p)).length))).bind fun v =>
        .ite (.pass (fun _ => .ret _ (Nat.le_add_left ..)) rfl) (.ret _ (Nat.le_add_left ..))) ?_
    · obtain ⟨_, h1, h2⟩ := hC e
      exact (Lang.events_budget _ _ h2).mono (Nat.le_of_lt h1)
    · rw [← acts_len x.acts p, Nat.mul_add]
theorem padA_rd (W) {A : AdvA (Cmd XQ) Forgery} {q n : Nat} (hq : A.Budget (·.cost Cmd.isXof 0) q) (hn : A.Budget (·.cost Cmd.isCall 1) n) :
    Rd (RCmdA.cost RCmd.isHash 0) nil (q + 2 * C * n) fun O => padA code room ⟨xa O, sb⟩ O W A :=
  (Rd.pot (ψ := fun x : Shade => C * x.acts.length) (f := fun O => redA code room ⟨xa O, sb⟩ O) (fun x c => match c with
    | .base c => .ite ((redC_rd room hC x c).map (fun r => (Sum.inl r.1, r.2)) fun _ => Nat.le_refl _) (.ret _ (Nat.le_add_left ..))
    | .corrupt p => .more (redF_rd hC x p) (Nat.le_add_left ..)) (hq.add (hn.scale (2 * C))) { W := W, W0 := W }).bind
    fun _ => .ret _ (Nat.le_refl _)
end Threshold.Moulin.Ora
