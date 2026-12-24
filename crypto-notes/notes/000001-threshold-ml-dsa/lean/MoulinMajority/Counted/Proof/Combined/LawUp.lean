import MoulinMajority.Counted.Proof.Combined.Claims
import MoulinMajority.Counted.Proof.Combined.Plan
import MoulinMajority.Counted.Proof.Coordinator.LawUp
import MoulinMajority.Counted.Proof.Forgery.LawSame
open Common Cost Moulin.Counted MoulinMajority.Approvals MoulinMajority.Counted.Cheaters.Coordinator MoulinMajority.Counted.Forgery MoulinMajority.Counted.Programs MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.Counted.Combined.Up
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Flat
open Moulin.Engine (nth)
open Quantum (Same)
open Common (Layer Nothing Sends)
open Moulin.Proof.Box (X)
open MoulinMajority.Counted.Cheaters (noPlay noDuty gateBy)
open MoulinMajority.Counted.Cheaters.Up (Fed via_run Reads gateBy_run right_bind)
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type}

theorem digit : ∀ {n : ℕ} (u : Fin n → Fin 256) (i : Fin n), Forgery.digits u / 256 ^ i.val % 256 = u i
  | n + 1, u, i => by
    have e : Forgery.digits u = u 0 + 256 * Forgery.digits fun j : Fin n => u j.succ := by
      simp only [Forgery.digits, Fin.sum_univ_succ, Finset.mul_sum, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    have := (u 0).isLt
    rw [e]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, pow_zero, Nat.div_one]; omega
    · rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, ← digit (fun j => u j.succ) j]
      congr 2; omega
theorem bytesOf_digits {m n : ℕ} (h : m ≤ n) (u : Fin n → Fin 256) : bytesOf m (Forgery.digits u) = fun i : Fin m => u ⟨i, by omega⟩ :=
  funext fun i => Fin.ext (digit u ⟨i, by omega⟩)
theorem bytesOf_self {n : ℕ} (u : Fin n → Fin 256) : bytesOf n (Forgery.digits u) = u := bytesOf_digits le_rfl u
attribute [local irreducible] Forgery.digits

section
variable {A : (x : Forgery.Call G) → x.Reply → Prop}
theorem fed_g {w y} {u : Stream} (h : A (.g w y) (Forgery.digits u)) : Fed A (spread (.fn (.g w y))) u :=
  .of_eq (bytesOf_self u) (.ask h .ret)
theorem fed_prf {key w y} {u : Stream} (h : A (.prf key w y) (Forgery.digits u)) : Fed A (spread (.fn (.prf key w y))) u :=
  .of_eq (bytesOf_self u) (.ask h .ret)
theorem fed_tie {rid ω} {v : Fin 21 → ℕ} (h : ∀ l, A (.g (label "tie") (tieBytes rid ω l)) (v l)) :
    Fed A (spread (.ora (.tie rid ω))) fun l => bytesOf 1280 (v l) :=
  Fed.each fun l => .ask (h l) .ret
end
theorem tie_row (T : Dig → Omega → Weights) (rid ω l u) :
    bytesOf 1280 (Forgery.digits (callVal T (.g (label "tie") (tieBytes rid ω l)) u)) = T rid ω l := by
  have c : label "tie" = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, tieBytes rid ω l = tieBytes x.1 x.2.1 x.2.2 := ⟨rfl, (rid, ω, l), rfl⟩
  have e : c.2.choose = (rid, ω, l) := (Byte.tie_apart (rid, ω, l) _ c.2.choose_spec).symm
  rw [bytesOf_digits (by omega)]
  funext i
  rw [callVal, dif_pos c, e]
  exact (if_pos i.isLt).trans (dif_pos i.isLt)

variable {L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α'}
theorem spread_twin (H : Cheaters.Up.Reads L) (x s) : Programs.Twin (((spread x).via Forgery.Call.read).serve L.host s) (L.host x s) := by
  rcases x with (y | y | ⟨rid, ω⟩) | (y | ⟨w, y⟩ | ⟨key, w, y⟩) | _ | _ | _ | _ | _ | _ | _ | _
  case ora.h | ora.a | fn.hash | committee | outside | start | reply | abort | sign | hedge | refused => exact .inl (Sim.bind_ret _)
  all_goals refine .inr fun F => ?_
  all_goals obtain ⟨T, U, t, f⟩ := H s F
  all_goals rw [Programs.serve_via]
  all_goals
    have g (w y) : Returns Never F ((Forgery.Call.read (.g w y)).serve L.host s)
      (Forgery.digits (callVal T (.g w y) (U _)), s) := Returns.bind (f (.g w y)) .ret
  · exact ⟨_, Fed.serve (.of_eq (funext fun l => tie_row T rid ω l (U _)) (fed_tie fun l => g _ _)), t rid ω⟩
  · exact ⟨_, Fed.serve (fed_g (g w y)), f _⟩
  · exact ⟨_, Fed.serve (fed_prf (Returns.bind (f (.prf key w y)) .ret)), f _⟩
theorem spread_same {pre ans} (H : Cheaters.Up.Reads L) (H' : ∀ z s, Programs.Twin ((Forgery.Call.read z).serve L.host s) ((Forgery.flat L pre ans).host z s))
    (B : ByteAdversary G α) {i} (e : pre i = i) : Same (L.run B i) ((Forgery.flat L pre ans).run ((spreadL G α).run B) i) := by
  refine Flat.both (Moulin.Counted.Same.symm (twin_same L _ _ (spread_twin H) B i)) ?_
  have := Laws.flat_same H' ((spreadL G α).run B) e
  rwa [Laws.plain_run, show (spreadL G α).run B = _ from via_run spread B, funext fun i => _root_.Cost.via_via _ _ (B i), ← via_run spread B] at this

open MoulinMajority.OnBytes (Play Aim End front tested met)
variable (z : ℕ → Search G) {k : Kit G} {n M : ℕ} {f : LayerOutput G (End G) → α}
theorem upper_same (ok : k.Ok) {B : CombinedAdversary G} (h : Common.Sends Play.isOra B M) (i) :
    Same ((spreadL G α).run (fun i => f <$> OnBytes.front k n B i) i) ((upper k n M f).run B i) := by
  have a (i) : Same (met k n B i) ((limited' (Cheaters.Coordinator.staged k n) Play.isOra M noPlay).run B i) :=
    Flat.both (Moulin.Counted.Same.of_eq (congrFun (staged_run k n B) i).symm) (limit_same h i)
  have b := step_comp (L := gateBy k f) (L₁ := limited' (gateBy k f) isOra (2 ^ 7 * (M + 2)) noDuty) a
    (limit_same (met_holds G k n M B ok h).1)
  rw [gateBy_run] at b
  exact step_comp b (fun _ => Moulin.Counted.Same.refl _) i
variable {pre : I' → I'} {ans : L.σ → (x : Forgery.Call G) → Prog (Q' ⊕ L.Z) (Two R' L.V) x.Reply}
def Whole (L : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α I' R' α')
    (ans : L.σ → (x : Forgery.Call G) → Prog (Q' ⊕ L.Z) (Two R' L.V) x.Reply) : Prop := ∀ s T,
  (∀ w y, ∃ u : Stream, Returns Never T (ans s (.g w y)) (Forgery.digits u)) ∧
    ∀ key w y, ∃ u : Stream, Returns Never T (ans s (.prf key w y)) (Forgery.digits u)
theorem upper_fn {s T x r} (h : Fed (Programs.Yields (Forgery.flat L pre ans) s.2 Never fun u => T (.inr u)) (spread (.fn x)) r) :
    Programs.Yields ((upper k n M f).comp (Forgery.flat L pre ans)) s Never T (.inl (.inr (.fn x))) r :=
  .comp (.comp (.comp (.limited rfl (Returns.down (R' := Approvals.Reply) (x := .inr (.fn x))
    (Yields.limited rfl (Returns.down (R' := ByteMove.Reply) (x := .fn x) (h.down.map _) .ret)) .ret))))
theorem top_twin (H : Whole L ans) (x s) :
    Programs.Twin ((Call.read z x).serve ((upper k n M f).comp (Forgery.flat L pre ans)).host s) ((onTop z k n M f (Forgery.flat L pre ans)).host x s) := by
  have one {x : Forgery.Call G} (p : Prog (Q' ⊕ L.Z) (Two R' L.V) x.Reply) : ((fun r => (r.1.1, r.1.2, r.2)) <$>
      (right (V₀ := (upper k n M f).V) ((·, s.2) <$> p)).bind fun r => .ret ((r.1, s.1), r.2)).bind .ret =
      (·, s) <$> right (Prod.fst <$> (·, s.2) <$> p) := by
    refine (Sim.bind_ret _).trans ((bind_bind _ _ _).trans ?_)
    erw [right_bind, right_bind, right_bind]
    exact (bind_bind _ _ _).trans (((bind_bind _ _ _).trans (bind_bind _ _ _)).trans (by rfl)).symm
  rcases x with x | w | a
  · cases x
    case h y => exact .inl (one (x := .h y) _)
    case a y => exact .inl (one (x := .a y) _)
    case hash y => exact .inl (one (x := .hash y) _)
    case g w y =>
      refine .inr fun T => ?_
      obtain ⟨u, hu⟩ := (H s.2 fun u => T (.inr u)).1 w y
      exact ⟨(Forgery.digits u, s), Returns.bind (k := fun r : Stream × _ => .ret (Forgery.digits r.1, r.2))
        (upper_fn (fed_g (u := u) (hu.map _))) .ret, ((hu.map _).map _).right.map _⟩
    case prf key w y =>
      refine .inr fun T => ?_
      obtain ⟨u, hu⟩ := (H s.2 fun u => T (.inr u)).2 key w y
      exact ⟨(Forgery.digits u, s), Returns.bind (k := fun r : Stream × _ => .ret (Forgery.digits r.1, r.2))
        (upper_fn (fed_prf (u := u) (hu.map _))) .ret, ((hu.map _).map _).right.map _⟩
    all_goals exact .inl (Sim.bind_ret _)
  all_goals exact .inl (Sim.bind_ret _)
theorem top_same (ok : k.Ok) (H : Cheaters.Up.Reads L) (H' : ∀ z s, Programs.Twin ((Forgery.Call.read z).serve L.host s) ((Forgery.flat L pre ans).host z s))
    (H'' : Whole L ans) {A : Adversary G} (h : Common.Sends Call.isOra A M) {i} (e : pre i = i) :
    Same (L.run (fun i => f <$> OnBytes.front k n (combined z A) i) i) ((onTop z k n M f (Forgery.flat L pre ans)).run A i) :=
  Flat.both (spread_same H H' _ e) (Flat.both (step_comp (upper_same ok (sends h)) (fun _ => Moulin.Counted.Same.refl _) i)
    (twin_same ((upper k n M f).comp (Forgery.flat L pre ans)) (Call.read z) _ (top_twin z H'') A i))
theorem answers_whole {Z : Type} {V : Z → Type} {F : (u : Z) → V u} {hash expand}
    {ora : (p : Piece) → Prog (Q' ⊕ Z) (Two R' V) p.Ans} {gen pub} (eo : ∀ p, ∃ v, Returns Never F (ora p) v)
    (eg : ∀ w y p, ∃ v, Returns Never F (gen w y p) v) (ep : ∀ p, ∃ v, Returns Never F (pub p) v) :
    (∀ w y, ∃ u : Stream, Returns Never F (answers (G := G) hash expand ora gen pub (.g w y)) (Forgery.digits u)) ∧
    ∀ key w y, ∃ u : Stream, Returns Never F (answers (G := G) hash expand ora gen pub (.prf key w y)) (Forgery.digits u) := by
  refine ⟨fun w y => ?_, fun key w y => ?_⟩
  · obtain ⟨v, hv⟩ := eg w y .high
    obtain ⟨u, hu⟩ : ∃ u, Returns Never F ((rowAt w y).elim (gen w y .low) fun x => ora (.tie x.1 x.2.1 x.2.2)) u := by
      cases rowAt w y
      exacts [eg w y .low, eo (.tie ..)]
    exact ⟨_, Returns.of_eq (Laws.digits_cat u v).symm (Laws.joins hu hv)⟩
  · obtain ⟨u, hu⟩ := ep (.prf key w y, .low)
    obtain ⟨v, hv⟩ := ep (.prf key w y, .high)
    exact ⟨_, Returns.of_eq (Laws.digits_cat u v).symm (Laws.joins hu hv)⟩
end MoulinMajority.Counted.Combined.Up
