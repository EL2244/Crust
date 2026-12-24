import Rime.Mldsa87.Proof.HashBytes.WideExact
import Rime.Mldsa87.Proof.HashBytes.WidePlantKeep
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Wide.Swap
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
section
variable {I Q α Y Z Z' Z₀ β : Type} {R : Q → Type} {RY : Y → Type} {V : Z → Type} {V' : Z' → Type} {V₀ : Z₀ → Type}
theorem chance_same (Tl : Tools) (Γ : Game I R α) {B B' : I → Prog Q R α} (h : ∀ i, Quantum.Same (B i) (B' i)) : Γ.chance B = Γ.chance B' := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg ..) (chance_nonneg ..), Tl.valued, Tl.valued]
  congr 1; funext y; unfold val; rw [h]
theorem right_via (p : Prog (Y ⊕ Z) (Two RY V) β) : right (V₀ := V₀) p = p.via (beneath fun z => .ask (.inr z) .ret) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => rcases y with y | z <;> exact congrArg (Prog.ask _) (funext ih)
theorem leaves_via {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) (r : (z : Z) → Prog Z' V' (V z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask z k ih => exact leaves_bind (leaves_true (r z)) fun v _ => ih v (h v)
end
variable {G : Setting} {T : Signer G} {β : Type}
abbrev Own (T : Signer G) := Empty ⊕ Ora T ⊕ Cell G
abbrev OwnV (T : Signer G) : Own T → Type := Two Nothing (Below T)
def spot : Own T → Key ⊕ Own T | .inr (.inl (.a rho)) => .inl rho | z => .inr z
def spotted : (z : Own T) → Apart (OwnV T) (spot z) → OwnV T z
  | .inl _, v => v | .inr (.inr _), v => v
  | .inr (.inl (.a _)), v => v | .inr (.inl (.h _)), v => v | .inr (.inl (.s _)), v => v | .inr (.inl (.f _)), v => v
def apart (z : Own T) : Prog (Key ⊕ Own T) (Apart (OwnV T)) (OwnV T z) := spotted z <$> call (spot z)
theorem apart_law (Tl : Tools) (ν : (z : Own T) → PMF (OwnV T z)) (h : ∀ rho, ν (.inr (.inl (.a rho))) = unif Mat) (β : Type) (p : Prog (Own T) (OwnV T) β) :
    lazy (laws (fun _ => unif Mat) ν) (p.via apart) (fun _ => none) = lazy ν p fun _ => none :=
  Tl.tables.1 _ _ _ _ _ _ _ spot spotted p
    (by rintro (a | (a | a | a | a) | a) (b | (b | b | b | b) | b) h <;> simp_all [spot])
    (by rintro (a | (a | a | a | a) | a); exacts [PMF.map_id _, PMF.map_id _, (PMF.map_id _).trans (h a).symm, PMF.map_id _, PMF.map_id _, PMF.map_id _])
abbrev Low' (T : Signer G) := Prog (Dealt.Call T ⊕ Own T) (Two Dealt.Call.Reply (OwnV T))
def lift : (y : Dealt.Call T ⊕ Own T) → Prog (Dealt.Call T ⊕ Spot ⊕ Key ⊕ Own T) (Two Dealt.Call.Reply (Seen' (OwnV T)))
    (Two Dealt.Call.Reply (OwnV T) y) := beneath fun z => (apart z).via up
theorem streamed_part (ρ : Key) (p : Low' T β) :
    (p.via (streamed ρ)).via (beneath (beneath apart)) = (p.via lift).via (beneath (byStreams (· = ρ))) := by
  rw [via_via, via_via]
  congr 1; funext y
  rcases y with y | e | (x | rho | x | x) | x
  case inr.inr.inl.a =>
    show (streamed ρ (.inr (.inr (.inl (.a rho))))).via _ = ((byStreams (· = ρ) (.inr (.inl rho))).via _).bind .ret
    rw [streamed, byStreams]
    split_ifs
    · rfl
    · rw [via_expand, via_expand]; exact (bind_pure _).symm
  all_goals rfl
theorem right_part (P) (p : Low' T β) :
    (right (V₀ := fun _ : Spot => Full) p).via (beneath (beneath apart)) = (p.via lift).via (beneath (byMatrix P)) := by
  rw [right_via, via_via, via_via]
  congr 1; funext y
  rcases y with y | e | (x | rho | x | x) | x <;> rfl
theorem right_bind (P) (p : Low' T β) {α γ : Type} (k : β → Prog (Dealt.Call T ⊕ Spot ⊕ Own T) (Two Dealt.Call.Reply (Kept (OwnV T))) α) (g : α → γ) :
    (g <$> (right p >>= k)).via (beneath (beneath apart)) =
      (p.via lift).via (beneath (byMatrix P)) >>= fun a => (g <$> k a).via (beneath (beneath apart)) := by
  rw [map_eq_bind, LawfulMonad.bind_assoc, Common.via_bind, right_part]; rfl
variable (C' : PieceSet G) (ld : Party G) (r : ℕ) (A : Attacker T) (i : Dealt.Input G)
def refilled (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Layer (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := (toDealt T C' ld r).σ
  Z := Spot ⊕ Empty ⊕ Ora T ⊕ Cell G
  V := Side T
  ν := laws (fun _ => unif Full) (toDealt T C' ld r).ν
  first i := ((toDealt T C' ld r).first i).via (streamed i.1)
  host
    | .x p, s => .ask (.inr (.inl p)) fun u =>
        .ret (if p.1 = s.2.1.rho₀ then fill (ntt (s.2.1.A₀ p.2.1 p.2.2)) u.1 else u.1, s)
    | .send c _, s => ((toDealt T C' ld r).host c s).via (streamed s.2.1.rho₀)
  last a s := ((toDealt T C' ld r).last a s).via (streamed s.2.1.rho₀)
def middle : (x : Ask (Plain (T := T))) → (toDealt T C' ld r).σ → Prog (Dealt.Call T ⊕ Spot ⊕ Key ⊕ Own T)
    (Two Dealt.Call.Reply (Seen' (OwnV T))) (x.Reply Call.Reply × (toDealt T C' ld r).σ)
  | .x p, s => .ask (.inr (.inl p)) fun u => .ret (if p.1 = s.2.1.rho₀ then fill (ntt (s.2.1.A₀ p.2.1 p.2.2)) u else u, s)
  | .send c _, s => ((toDealt T C' ld r).host c s).via lift
theorem middle_keeps {ρ} (x) (s : (toDealt T C' ld r).σ) (h : s.2.1.rho₀ = ρ) : Leaves (·.2.2.1.rho₀ = ρ) (middle C' ld r x s) := by
  cases x with
  | x p => exact fun _ => h
  | send c _ => exact leaves_via (host_keeps c s h) _
def both' := play (((toDealt T C' ld r).first i).via lift) (middle C' ld r) (fun a s => ((toDealt T C' ld r).last a s).via lift) A
theorem left_eq : (play ((refilled T C' ld r).first i) (refilled T C' ld r).host (refilled T C' ld r).last A).via (beneath (beneath apart)) =
    (both' C' ld r A i).via (beneath (byStreams (· = i.1))) := by
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim id (·.2.1.rho₀ = i.1) ((streamed_part ..).trans (id_map _).symm) (leaves_via (leaves_via (first_keeps i) _) _)
    (fun x s h => Eq.trans ?_ (id_map _).symm) (fun x s h => leaves_via (middle_keeps C' ld r x s h) _) (fun a s h => ?_) A
  · cases x with
    | x p => rfl
    | send c _ => exact h ▸ streamed_part ..
  · exact h ▸ streamed_part ..
theorem right_eq : let M := (toMat T).comp (toDealt T C' ld r)
    (play (M.first i) M.host M.last A).via (beneath (beneath apart)) = (both' C' ld r A i).via (beneath (byMatrix (· = i.1))) := by
  intro M
  refine (via_play ..).trans (Eq.trans ?_ (via_play ..).symm)
  refine play_sim (fun s => ((), s)) (·.2.1.rho₀ = i.1) ((Common.via_bind ..).trans (congrArg (· >>= _) (right_part ..)))
    (leaves_via (leaves_via (first_keeps i) _) _) (fun x s h => ?_) (fun x s h => leaves_via (middle_keeps C' ld r x s h) _)
    (fun a s _ => right_part ..) A
  cases x with
  | send c _ => exact right_bind _ ((toDealt T C' ld r).host c s) _ _
  | x p =>
    refine (right_bind (· = i.1) ((toDealt T C' ld r).host (.ora (.a p.1)) s) _ _).trans ?_
    show _ = _ <$> ((byMatrix (· = i.1) (.inl p)).via _ >>= _)
    rw [host_a, byMatrix, h]
    by_cases e : p.1 = i.1
    · rw [if_pos e, if_pos e]
      refine congrArg (Prog.ask _) (funext fun u => ?_)
      exact congrArg (fun v => Prog.ret (v, (), s)) (if_pos e).symm
    · rw [if_neg e, if_neg e]
      refine congrArg (Prog.ask _) (funext fun a => congrArg (Prog.ask _) (funext fun u => ?_))
      exact congrArg (fun v => Prog.ret (v, (), s)) (if_neg e).symm
theorem refills (Tl : Tools) (c : Win) :
    (dealtGame T c C').chance ((toDealt T C' ld r).run ((toMat T).run A)) = (dealtGame T c C').chance ((refilled T C' ld r).run A) := by
  rw [← Tl.composes]
  refine chance_same Tl _ fun i => ?_
  have e : Even (laws (fun _ : Spot => unif Full) (toDealt T C' ld r).ν) (fun z => .ask z .ret) _ (beneath apart) := fun β p =>
    (congrArg (lazy _ · _) (via_call p)).trans (beside_law (apart_law Tl (toDealt T C' ld r).ν fun _ => rfl) _ p).symm
  have w : Even _ (byMatrix (· = i.1)) _ (byStreams (· = i.1)) := fun β p => (swaps Tl _ β _ (toDealt T C' ld r).ν _ p).symm
  have k (q) (σ) (H) (s : σ) : lawWith H (aside (laws (fun _ : Spot => unif Full) (toDealt T C' ld r).ν) q) s = lawWith H (aside (laws (fun _ : Spot => unif Full)
      (laws (fun _ => unif Mat) (toDealt T C' ld r).ν)) (Prog.via (α := Dealt.Output) (R := Two (Dealt.Call.Reply (T := T)) _) (beneath (beneath apart)) q)) s :=
    (congrArg (fun p => lawWith H (aside _ p) s) (beneath_call q).symm).trans (e.same q σ H s)
  intro σ H s
  exact (k _ σ H s).trans ((congrArg (fun p => lawWith H (aside _ p) s) (right_eq C' ld r A i)).trans ((w.same _ σ H s).trans
    ((congrArg (fun p => lawWith H (aside _ p) s) (left_eq C' ld r A i).symm).trans (k _ σ H s).symm)))
end Rime.Mldsa87.Wide.Swap
