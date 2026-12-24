import Graupel.Proof.SignCoreFlag
import Graupel.Proof.SignCoreGrow
open Common Common.Hop
noncomputable section
namespace Graupel.Proof.Sign
open Classical Function Common
open Graupel.Proof.Games
open Graupel (Key)
open Common.Hop (raise val)
open Graupel.Proof.Hops.Core (avg_bind' muOf highOf)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} (C : Caps) (E : Engine)

def body (up : (z : Inner) → Prog Q R z.Ans) (last : Output → Plain × Tries E.Block × Cover → Prog Q R α)
    (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (i : Mat × Vec 6 Fq) : Prog Q R α := sample (plains C i) >>= fun k =>
  run (simulated C E up k) C k.pk (fun o s => last o (k, s)) (B k.given) (.start, fun _ => none)
theorem via_body (r : (x : Q) → Prog Q' R' (R x)) (up B i) :
    (body C E up (fun o s => (simulated C E up s.1).forges s.1.pk o s.2) B i).via r =
      body C E (fun z => (up z).via r) (fun o s => (simulated C E (fun z => (up z).via r) s.1).forges s.1.pk o s.2) B i := by
  refine congrArg (Prog.draw _) (funext fun k => ?_)
  show (run (simulated C E up k) C k.pk ((simulated C E up k).forges k.pk) (B k.given) (.start, fun _ => none)).via r =
    run (simulated C E (fun z => (up z).via r) k) C k.pk ((simulated C E (fun z => (up z).via r) k).forges k.pk)
      (B k.given) (.start, fun _ => none)
  simp only [run, Hop.via_bind, Hop.via_serve, Table.via_code, Table.via_forges, routed_simulated]
abbrev ended (B : Given → Prog (Call Inner (Fin 8)) InReply Output) (i : Mat × Vec 6 Fq) : Prog Inner Inner.Ans Bool :=
  body C E call (fun o s => (simulated C E call s.1).forges s.1.pk o s.2) B i
theorem plain_body (t B) : (plain C E t).chance B =
    (((unif Mat).bind fun A => (t A).bind fun T => lazy Inner.dist (ended C E B (A, T)) fun _ => none) true).toReal := by
  rw [plain_eq, bind_true]
  refine congrArg _ (congrArg _ (funext fun A => Eq.trans (congrArg _ (funext fun T => Eq.symm ?_)) (bind_true ..).symm))
  exact (bind_true ..).trans ((avg_bind' ..).trans (congrArg _ (funext fun rho => Hops.Core.avg_map ..)))

abbrev Both := Two (fun _ : Bytes => Out) Inner.Ans
def lift (p : Common.P α) : Prog (Bytes ⊕ Inner) Both α := p.via fun y => call (Sum.inl y)
theorem serve_lift (p : Common.P α) (T) : (lift p).serve (keeps Inner.dist) T = (·, T) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem aside_bind {β : Type} (p : Prog (Bytes ⊕ Inner) Both α) (f : α → Common.P β) :
    aside Inner.dist p >>= f = aside Inner.dist (p >>= fun a => lift (f a)) := by
  rw [aside, aside, bind_map_left]
  refine Eq.trans ?_ (congrArg (Prod.fst <$> ·) (Law.serve_bind p _ _)).symm
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (_root_.map_bind (m := Common.P) ..).symm
  rw [serve_lift, Functor.map_map]; exact (id_map' _).symm
def Solving (s : Tries E.Block × Cover) : Prop := ∀ y, s.2 y ≠ none → ∃ mu ∈ s.1.mus, mu.length = 64 ∧ ∃ w, y = mu ++ w1Encode w
theorem Grows.solving {A} {s s' : Tries E.Block × Cover} (g : Grows C A s s') (h : Solving E s) : Solving E s' := fun y hy => by
  rcases g.2.2 with ⟨e, m⟩ | ⟨-, mu, x, w, o, l, m, e⟩ <;> rw [e] at hy <;> rw [m]
  · exact h y hy
  · rcases put_ne hy with c | ⟨j, rfl⟩
    · obtain ⟨n, a, b⟩ := h y c; exact ⟨n, List.mem_cons_of_mem _ a, b⟩
    · exact ⟨mu, List.mem_cons_self, l, _, rfl⟩
variable (g : (z : Bytes ⊕ Inner) → Both z)
def inside : (z : Inner) → z.Ans | .inl (.h y) => g (.inl y) | z => g (.inr z)
theorem yields_outer {δ : Type} (z) : Yields (fixed g : Prog _ Both δ → _) (outer z) (inside g z) := by
  rcases z with (y | _) | z <;> exact fun _ => rfl
def toBoth : Inner → Bytes ⊕ Inner | .inl (.h y) => .inl y | z => .inr z
def fromBoth : (z : Inner) → Both (toBoth z) → z.Ans | .inl (.h _), v | .inl (.hide ..), v | .inr _, v => v
end Graupel.Proof.Sign
