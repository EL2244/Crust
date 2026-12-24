import Rime.Estimates.Proof.ExpandA.Plant
import Rime.Estimates.Repair.Proof.ExpandA.Plan
import Rime.Estimates.Repair.Proof.ExpandA.SwapBase
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Wide.Swap
open Rime.Estimates.Wide Rime.Estimates.Wide.Swap
variable [Caps]
open Classical Function Shared.Games Common
section
variable {I Q α Y Z Z' Z₀ β : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
theorem chance_same (Tl : Tools) (Γ : Game I R α) {B B' : I → Prog Q R α} (h : ∀ i, Quantum.Same (B i) (B' i)) : Γ.chance B = Γ.chance B' := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg ..) (chance_nonneg ..), Tl.valued, Tl.valued]
  congr 1; funext y; unfold val; rw [h]
export Rime.Estimates.Wide.Swap (right_via)
theorem leaves_via {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) (r : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (leaves_true (r z)) fun v _ => ih v (h v)
end
section
variable {Y Z β : Type} {RY : Y → Type} {V : Z → Type} (c : Homes V)
export Rime.Estimates.Wide.Swap (spot spotted apartAt apart)
theorem apart_law (Tl : Tools) {ν : (z : Z) → PMF (V z)} {home put get} (h : Homed ν c home put get) (β : Type) (p : Prog Z V β) :
    lazy (laws (fun _ => unif Mat) ν) (p.via (apart c)) (fun _ => none) = lazy ν p fun _ => none := by
  refine Tl.tables.1 _ _ _ _ _ _ _ (fun z => spot z (c z)) (fun z => spotted z (c z)) p (fun a b e => ?_) fun z => ?_
  · cases ha : c a <;> cases hb : c b <;> simp only [ha, hb, spot, reduceCtorEq, Sum.inr.injEq, Sum.inl.injEq] at e
    · exact e
    · rw [h.only a _ ha, h.only b _ hb, e]
  · have k (o) (e : c z = o) : (laws (fun _ => unif Mat) ν (spot z o)).map (spotted z o) = ν z := by
      cases o with
      | none => exact PMF.map_id _
      | some x =>
        obtain ⟨rho, m⟩ := x
        obtain rfl : z = home rho := h.only z _ e
        obtain rfl : put rho = m := (Prod.mk.inj (Option.some.inj ((h.at' rho).symm.trans e))).2
        exact h.law rho
    exact k _ rfl
export Rime.Estimates.Wide.Swap (lift)
theorem streamed_part (ρ : Key) (p : Prog (Y ⊕ Z) (Two RY V) β) :
    (p.via (streamed c ρ)).via (beneath (beneath (apart c))) = (p.via (lift c)).via (beneath (byStreams (· = ρ))) := by
  rw [via_via, via_via]
  congr 1; funext y
  rcases y with y | z
  · rfl
  have k (o) (e : c z = o) : (streamed (R := RY) c ρ (.inr z)).via (beneath (beneath (apart c))) =
      (((apartAt z o).via up).via fun y => .ask (.inr y) .ret).via (beneath (byStreams (· = ρ))) := by
    have plain : (Prog.ask (R := Two RY (Side V)) (.inr (.inr z)) .ret).via (beneath (beneath (apart c))) =
        (((apartAt z o).via fun y => .ask (.inr y) .ret).via fun y => .ask (.inr y) .ret).bind .ret := by rw [← e]; rfl
    rw [streamed, e]
    cases o with
    | none => exact plain
    | some x =>
      show _ = ((byStreams (· = ρ) (.inr (.inl x.1))).via _).bind fun A => .ret (x.2 A)
      rw [byStreams]
      by_cases a : x.1 = ρ
      · rw [Option.filter_some_neg (by simpa using a), if_pos a]; exact plain
      · rw [Option.filter_some_pos (by simpa using a), if_neg a, Option.elim_some, Common.via_map, via_expand, via_expand]; rfl
  exact k _ rfl
theorem right_part (P) (p : Prog (Y ⊕ Z) (Two RY V) β) :
    (right (V₀ := fun _ : Spot => Full) p).via (beneath (beneath (apart c))) = (p.via (lift c)).via (beneath (byMatrix P)) := by
  rw [right_via, via_via, via_via]
  congr 1; funext y
  rcases y with y | z
  · rfl
  have k (o) : (((apartAt z o).via fun y => .ask (.inr y) .ret).via fun y => .ask (R := Two RY (Three V)) (.inr y) .ret).bind .ret =
      (((apartAt z o).via up).via fun y => .ask (.inr y) .ret).via (beneath (byMatrix P)) := by cases o <;> rfl
  exact k (c z)
theorem right_bind (P) (p : Prog (Y ⊕ Z) (Two RY V) β) {α γ : Type} (k : β → Prog (Y ⊕ Spot ⊕ Z) (Two RY (Kept V)) α) (g : α → γ) :
    (g <$> (right p >>= k)).via (beneath (beneath (apart c))) =
      (p.via (lift c)).via (beneath (byMatrix P)) >>= fun a => (g <$> k a).via (beneath (beneath (apart c))) := by
  rw [map_eq_bind, LawfulMonad.bind_assoc, Common.via_bind, right_part]; rfl
end
variable {G : Setting} {T : Signer G}
abbrev Down (T : Signer G) := Layer (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) (Dealt.Input G)
  (Dealt.Call.Reply (T := T)) Dealt.Output
variable (D : Down T) (c : Homes D.V) (A : Attacker T) (i : Dealt.Input G)
def refill : (x : Ask (Plain (T := T))) → D.σ →
    Prog (Dealt.Call T ⊕ Spot ⊕ D.Z) (Two Dealt.Call.Reply (Side D.V)) (x.Reply Call.Reply × D.σ)
  | .x p, s => .ask (.inr (.inl p)) fun u => .ret (if p.1 = i.1 then fill (ntt (i.2.1 p.2.1 p.2.2)) u.1 else u.1, s)
  | .send x _, s => (D.host x s).via (streamed c i.1)
def refilled := play ((D.first i).via (streamed c i.1)) (refill D c i) (fun a s => (D.last a s).via (streamed c i.1)) A
def middle : (x : Ask (Plain (T := T))) → D.σ →
    Prog (Dealt.Call T ⊕ Spot ⊕ Key ⊕ D.Z) (Two Dealt.Call.Reply (Seen' D.V)) (x.Reply Call.Reply × D.σ)
  | .x p, s => .ask (.inr (.inl p)) fun u => .ret (if p.1 = i.1 then fill (ntt (i.2.1 p.2.1 p.2.2)) u else u, s)
  | .send x _, s => (D.host x s).via (lift c)
def both' := play ((D.first i).via (lift c)) (middle D c i) (fun a s => (D.last a s).via (lift c)) A
theorem left_eq : (refilled D c A i).via (beneath (beneath (apart c))) = (both' D c A i).via (beneath (byStreams (· = i.1))) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim id (fun _ => True) ((streamed_part ..).trans (id_map _).symm) (leaves_all _)
    (fun x s _ => Eq.trans ?_ (id_map _).symm) (fun _ _ _ => leaves_all _) (fun a s _ => streamed_part ..) A
  cases x with
  | x p => rfl
  | send c _ => exact streamed_part ..
variable {D c} {home put get} (h : Homed D.ν c home put get) {keep : D.σ → Prop} (k₀ : Leaves (keep ·.2) (D.first i))
  (k₁ : ∀ x s, keep s → Leaves (keep ·.2) (D.host x s)) (k₂ : ∀ rho s, keep s → D.host (.ora (.a rho)) s =
    if rho = i.1 then .ret (i.2.1, s) else .ask (.inr (home rho)) fun v => .ret (get rho v, s))
include h k₀ k₁ k₂
theorem right_eq : let M := (toMat T).comp D
    (play (M.first i) M.host M.last A).via (beneath (beneath (apart c))) = (both' D c A i).via (beneath (byMatrix (· = i.1))) := by
  intro M
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim (fun s => ((), s)) keep ((Common.via_bind ..).trans (congrArg (· >>= _) (right_part ..)))
    (leaves_via (leaves_via k₀ _) _) (fun x s u => ?_) (fun x s u => leaves_via ?_ _) (fun a s _ => right_part ..) A
  · cases x with
    | send x _ => exact right_bind c _ (D.host x s) _ _
    | x p =>
      refine (right_bind c (· = i.1) (D.host (.ora (.a p.1)) s) _ _).trans ?_
      show _ = _ <$> ((byMatrix (· = i.1) (.inl p)).via _ >>= _)
      rw [k₂ _ _ u, byMatrix]
      by_cases e : p.1 = i.1
      · rw [if_pos e, if_pos e]
        refine congrArg (Prog.ask _) (funext fun u => ?_)
        exact congrArg (fun v => Prog.ret (v, (), s)) (if_pos e).symm
      · rw [if_neg e, if_neg e]
        have a : lift (RY := Dealt.Call.Reply (T := T)) c (.inr (home p.1)) =
            .ask (.inr (.inr (.inl p.1))) fun A => .ret (put p.1 A) := by
          show ((apartAt _ (c _)).via _).via _ = _
          rw [h.at']; rfl
        show (Prog.via _ ((lift c (.inr (home p.1))).bind _)) >>= _ = _
        rw [a]
        refine congrArg (Prog.ask _) (funext fun a => congrArg (Prog.ask _) (funext fun u => ?_))
        show Prog.ret (fill (ntt (get _ (put _ a) _ _)) _, _) = _
        rw [h.back]
        exact congrArg (fun v => Prog.ret (v, (), s)) (if_neg e).symm
  · cases x with
    | x p => exact fun _ => u
    | send x _ => exact leaves_via (k₁ x s u) _
theorem refills (Tl : Tools) :
    Quantum.Same (((toMat T).comp D).run A i) (aside (laws (fun _ : Spot => unif Full) D.ν) (refilled D c A i)) := by
  have e : Even (laws (fun _ : Spot => unif Full) D.ν) (fun z => .ask z .ret) _ (beneath (apart c)) := fun β p =>
    (congrArg (lazy _ · _) (via_call p)).trans (beside_law (apart_law c Tl h) _ p).symm
  have w : Even _ (byMatrix (· = i.1)) _ (byStreams (· = i.1)) := fun β p => (swaps Tl _ β _ D.ν _ p).symm
  have k (q) (σ) (H) (s : σ) : lawWith H (aside (laws (fun _ : Spot => unif Full) D.ν) q) s = lawWith H (aside (laws (fun _ : Spot => unif Full)
      (laws (fun _ => unif Mat) D.ν)) (Prog.via (α := Dealt.Output) (R := Two (Dealt.Call.Reply (T := T)) _) (beneath (beneath (apart c))) q)) s :=
    (congrArg (fun p => lawWith H (aside _ p) s) (beneath_call q).symm).trans (e.same q σ H s)
  intro σ H s
  exact (k _ σ H s).trans ((congrArg (fun p => lawWith H (aside _ p) s) (right_eq A i h k₀ k₁ k₂)).trans ((w.same _ σ H s).trans
    ((congrArg (fun p => lawWith H (aside _ p) s) (left_eq D c A i).symm).trans (k _ σ H s).symm)))
end Rime.Estimates.Repair.Wide.Swap
