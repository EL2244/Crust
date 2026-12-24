import MoulinMajority.Adaptive.OnBytes.Quantum.Proof.Plan
import MoulinMajority.Adaptive.OnBytes.Proof.LinkCountAll
import MoulinMajority.Adaptive.OnBytes.Proof.RingFair
/-! # The shape of the code above ML-KEM -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Superposed.Shape
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Adaptive.OnBytes.Byte MoulinMajority.Adaptive.OnBytes.Linking
open MoulinMajority.Adaptive.OnBytes.Linking.Count MoulinMajority.Adaptive.OnBytes.Linking.Over
open MoulinMajority.Linking.Fairly (Mon Obeys)
open Common (Layer Sends onBelow)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

/-! ## Oracle calls that do not reach ML-KEM -/
def Fun.off : Fun → Bool | .prf _ w _ => decide (w ≠ label "pair") | _ => true
def offMove : ByteMove G → Bool | .ora _ => true | .fn f => Fun.off f | _ => false
def offVault : Vault G → Bool | .ora _ => true | .sec (.ask f) _ => Fun.off f | _ => false
def offLow : StepCall G ⊕ SecretCall G → Bool | .inl (.move (.online (.ora _))) => true | .inr (.ask f) => Fun.off f | _ => false
def offSec : SecretCall G → Bool | .ask f => Fun.off f | _ => false
theorem wire_off (k : Kit G) : (wire k α).Profile offMove offVault (2 * ·) := by
  intro x s hx
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun n => ⟨rfl, by dsimp only; omega, fun _ => trivial⟩⟩
  | fn f =>
    refine ⟨(callFun f).via fun y => .ask (.inl y) .ret, ?_, fun n => ?_⟩
    · show ((fun a => (a, s)) <$> callFun f).via _ = _
      rw [Common.via_map]
      rfl
    · cases f with
      | g s y =>
        refine ⟨rfl, by dsimp only; omega, fun z => ?_⟩
        dsimp only
        split_ifs with h
        · exact ⟨rfl, by omega, fun _ => trivial⟩
        · trivial
      | hash y => exact ⟨rfl, by dsimp only; omega, fun _ => trivial⟩
      | prf key w y => exact ⟨hx, by dsimp only; omega, fun _ => trivial⟩
  | _ => exact absurd hx (by simp [offMove])
theorem vault_off (I : Type) : (vault (G := G) false I α).Profile offVault offLow id := by
  intro x s hx
  cases x with
  | ora z => exact ⟨.ask (.inl (.inl (.move (.online (.ora z))))) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | sec y free =>
    cases y with
    | ask f => exact ⟨.ask (.inl (.inr (.ask f))) .ret, rfl, fun n => ⟨hx, le_rfl, fun _ => trivial⟩⟩
    | _ => exact absurd hx (by simp [offVault])
  | _ => exact absurd hx (by simp [offVault])
theorem core_off (last : α → Stand G → X Bool) : (core last).Profile offLow offSec (max · 1) := by
  intro x s hx
  rcases x with (b | y)
  · rcases b with (m | _ | _ | _)
    · cases m with
      | online a =>
        cases a with
        | ora z => exact ⟨.ask (.inr z) .ret, rfl, fun n => ⟨le_max_right _ _, fun _ => trivial⟩⟩
        | _ => exact absurd hx (by simp [offLow])
      | _ => exact absurd hx (by simp [offLow])
    all_goals exact absurd hx (by simp [offLow])
  · cases y with
    | ask f => exact ⟨.ask (.inl (.ask f)) .ret, rfl, fun n => ⟨hx, le_max_left _ _, fun _ => trivial⟩⟩
    | _ => exact absurd hx (by simp [offLow])
theorem safe_off (k : Kit G) : (safe k false).Profile offSec (fun _ => false) fun _ => 1 := by
  intro x s hx
  cases x with
  | ask f =>
    refine ⟨s.ask f, rfl, fun n => ?_⟩
    cases f with
    | hash y => exact ⟨le_rfl, fun _ => trivial⟩
    | prf key w y =>
      rw [show s.ask (.prf key w y) = _ from if_neg (of_decide_eq_true hx)]
      exact ⟨le_rfl, fun _ => trivial⟩
    | g w y =>
      simp only [Safe.ask]; split
      exacts [⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
  | _ => exact absurd hx (by simp [offSec])
theorem upper_off (k : Kit G) (last : α → Stand G → X Bool) : (upper k last).Profile offMove (fun _ => false) fun _ => 2 := by
  have h1 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (vault_off (G := G) (α := α) (Party G → Bytes))).2.2 _ _ _ _ _ _ _ (core_off last)
  have h2 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_off (α := α) k)).2.2 _ _ _ _ _ _ _ h1
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ h2).2.2 _ _ _ _ _ _ _ (safe_off k)
theorem plain_of {Q' Z : Type} {R' : Q' → Type} {V : Z → Type} {f : Prog (Q' ⊕ Z) (Two R' V) β} {m : ℕ} (h : Weigh (fun _ => false) 1 f m) :
    Law.Plain Sum.isRight f m := by
  induction f generalizing m with
  | ret a => trivial
  | draw p c ih => exact h.elim
  | ask y c ih =>
    rcases y with x | z
    · exact absurd h.1 Bool.false_ne_true
    · exact ⟨rfl, h.1, fun r => ih r (h.2 r)⟩
theorem off_of {x : ByteMove G} (o : x.isOra) (h : ∀ key y, x ≠ .fn (.prf key (label "pair") y)) : offMove x := by
  cases x with
  | ora z => rfl
  | fn f =>
    cases f with
    | prf key w y => exact decide_eq_true fun e => h key y (by rw [e])
    | _ => rfl
  | _ => cases o
theorem pair_host (k : Kit G) (last : α → Stand G → X Bool) (key y : Bytes) (s : (upper k last).σ) :
    (upper k last).host (.fn (.prf key (label "pair") y)) s = .ask (.inl (.ask key y)) fun u => .ret (u, s) := by
  have e : Safe.ask s.2 (.prf key (label "pair") y) = Safe.ringed (.ask key y) := by simp only [Safe.ask, if_true]
  show _ <$> (right ((·, s.2) <$> Safe.ask s.2 (.prf key (label "pair") y))).bind (fun r => Prog.ret ((r.1, s.1), r.2)) = _
  rw [e]; rfl

/-! ## Reads at messages -/
theorem calls_side_of {Z : Type} {V : Z → Type} {p : Prog (RingCall G ⊕ Z) (Two RingCall.Reply V) β} {c : ℕ} {P}
    (h : Obeys (countRing.side V) c p P) : Law.Calls (onBelow Rg.reads) p c := by
  induction p generalizing c with
  | ret a => trivial
  | draw d f ih => exact fun b hb => ih b (h b hb)
  | ask x f ih =>
    rcases x with x | z
    · exact ⟨h.1, fun r => ih r (h.2 r trivial)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (h.2 r trivial)⟩
theorem safe_reads (k : Kit G) (y : SecretCall G) (t : Safe G) : Law.Calls (onBelow Rg.reads) ((safe k false).host y t) 3 :=
  calls_side_of (count_step k y t (1, 1) 3 le_rfl ⟨Bool.toNat_le _, Bool.toNat_le _⟩)
theorem weighs_of {Q Z : Type} {R : Q → Type} {V : Z → Type} {p : Prog (Q ⊕ Z) (Two R V) β} {n m : ℕ} {P : β → Prop}
    (h : Law.Spends (onBelow fun _ => true) p n fun a _ => P a) (l : 3 * n ≤ m) : WSpends (Sum.elim (fun _ => 3) fun _ => 0) p m fun a _ => P a := by
  induction p generalizing n m with
  | ret a => exact h
  | draw d f ih => exact fun b hb => ih b (h b hb) l
  | ask x f ih =>
    rcases x with x | z
    · have : 1 ≤ n := h.1
      exact ⟨show 3 ≤ m by omega, fun r => ih r (n := n - 1) (h.2 r) (show 3 * (n - 1) ≤ m - 3 by omega)⟩
    · exact ⟨Nat.zero_le _, fun r => ih r (n := n) (h.2 r) l⟩
theorem above_all (k : Kit G) (hk : k.Ok) (last : α → Stand G → X Bool) :
    (above k last).Steps ByteMove.isOra (onBelow fun _ => true) (fun s => Count.Inv s.1) (2 ^ 18) :=
  low_steps false k hk (core last) _ (Sum.elim (fun _ => 0) fun _ => 1) 1 0 0 _ (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun y t => by
      rcases y with y | y
      exacts [calls_side .., ⟨le_rfl, fun _ => trivial⟩]) (fun _ => trivial) (fun _ _ => calls_side ..) (by norm_num) fun _ => by simp
theorem upper_steps (k : Kit G) (hk : k.Ok) (last : α → Stand G → X Bool) :
    (upper k last).Steps ByteMove.isOra (onBelow Rg.reads) (fun s => Count.Inv s.1.1) (2 ^ 20) := by
  have u := above_all k hk last
  have l : 3 * 2 ^ 18 ≤ 2 ^ 20 := by norm_num
  refine ⟨fun i => Law.spends_map.2 ?_, fun x s o i => Law.spends_map.2 ?_, fun a s i => Law.calls_bind.2 ?_⟩
  · exact spends_serve_inner (safe k false) _ _ (safe_reads k) ({} : Safe G) (P := fun y : _ × (above k last).σ => Count.Inv y.2.1) (weighs_of (u.first i) l)
  · exact spends_serve_inner (safe k false) _ _ (safe_reads k) s.2 (P := fun y : x.Reply × (above k last).σ => Count.Inv y.2.1) (weighs_of (u.host x s.1 o i) l)
  · exact spends_serve_inner (safe k false) _ _ (safe_reads k) s.2 (P := fun _ => True) (weighs_of (Law.calls_iff.1 (u.last a s.1 i)) l)
end MoulinMajority.Adaptive.OnBytes.Superposed.Shape
namespace MoulinMajority.Adaptive.OnBytes.Superposed
open Common Common.Hop Shape
theorem upperShape : UpperShape := fun _ k _ last ok =>
  ⟨pair_host k last, fun x s o h => let ⟨f, e, w⟩ := upper_off k last x s (off_of o h); ⟨f, plain_of (w 1), e⟩, fun A M hM =>
    let t := tools.owns _ _ _ _ _ _ _ _ (upper k last) ByteMove.isOra (onBelow Linking.Rg.reads) A M hM
    t.2.2 (2 ^ 20 * (M + 2)) (calls M) (by unfold calls; omega) (t.1 _ _ (upper_steps k ok last))⟩
end MoulinMajority.Adaptive.OnBytes.Superposed
