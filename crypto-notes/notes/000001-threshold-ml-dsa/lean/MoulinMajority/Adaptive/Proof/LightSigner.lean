import MoulinMajority.Adaptive.Signer
import MoulinMajority.Adaptive.Proof.TopShape
import MoulinMajority.Adaptive.Proof.TopCallsAll
import Common.Hops.Growing
/-! # A finder of keys followed by the stock signer, as one layer -/
open Common.Hop Moulin.Proof.Box MoulinMajority.IdealSigner MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof MoulinMajority.Reduction Common
open Common.Hop (tools)
open Moulin.Proof.Chain (Written)
open MoulinMajority.KeyOnly (kinds kinds_comp none_kind flat_ora leads_low made_solver passes_one passes_core passes_sis solver)
variable {I Q Z α β T : Type} {R : Q → Type} {V : Z → Type} {G : Setup}

namespace Signer
theorem calls_first {p : Prog Q R (Option α)} {c : Q → Bool} {k : ℕ} (h : Law.Calls c p k) : ∀ n, Law.Calls c (firstSome p n) (k * n)
  | 0 => trivial
  | n + 1 => calls_le (m := k * n) h (fun a => by cases a; exacts [calls_first h n, trivial]) (by rw [Nat.mul_succ]; omega)
theorem calls_sign (pre : Bytes) (n : ℕ) (key : Pair) (k : (Common.Rho × Mat) × Vec 6 Fq) :
    Law.Calls (fun _ => true) (Common.KeyOnly.signWith .rom pre n (fun _ => pure key) k) (2 * n + 2) := by
  have one (y : Bytes) : Law.Calls (fun _ => true) (World.rom.hash y) 1 := calls_one (R := fun _ : Bytes => Out) y
  intro m _
  show Law.Calls _ (Stock.sign World.rom.hash 55 n k.1 key m >>= _) _
  refine calls_le (m := 0) (n := 2 + 2 * n) ?_ (fun _ => True.intro) (by omega)
  have dig (k : PK) (msg : Bytes) : Law.Calls (fun _ => true) (digest World.rom.hash k msg) 2 :=
    calls_le (m := 1) (one _) (fun _ => calls_le (m := 0) (one _) (fun _ => True.intro) le_rfl) le_rfl
  have chal (mu : Bytes) (w) : Law.Calls (fun _ => true) (challengeOf World.rom.hash mu w) 2 :=
    calls_le (m := 1) (one _) (fun _ => calls_le (m := 0) (one _) (fun _ => True.intro) le_rfl) le_rfl
  refine calls_add (dig _ _) fun mu => calls_first ?_ n
  intro y _
  show Law.Calls _ (challengeOf World.rom.hash mu (highBits (k.1.2.app (modq y))) >>= _) _
  exact calls_le (m := 0) (n := 2) (chal _ _) (fun _ => True.intro) le_rfl
theorem calls_below {p : Prog Q R α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim (fun _ => true) fun _ => true) (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Z) (Two R V) _)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem serve_below (ν : (z : Z) → PMF (V z)) (p : Prog Q R α) (t) :
    (p.via fun y => (call (Sum.inl y) : Prog (Q ⊕ Z) (Two R V) _)).serve (Common.keeps ν) t = (·, t) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem serve_then {Q' σ : Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) :
    (p >>= f).serve h s = p.serve h s >>= fun r => (f r.1).serve h r.2 := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih => exact (bind_congr (x := h x s) fun r => ih r.1 r.2).trans (LawfulMonad.bind_assoc (h x s) _ _).symm
theorem aside_then (ν : (z : Z) → PMF (V z)) (p : Prog (Q ⊕ Z) (Two R V) α) (f : α → Prog Q R β) :
    aside ν (p >>= fun a => (f a).via fun y => call (Sum.inl y)) = aside ν p >>= f := by
  simp only [aside, serve_then, serve_below, _root_.map_bind, Functor.map_map, id_map', bind_map_left]
variable {L : Layer I R α (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Pair} {pre : Bytes}
theorem serve_kept (p : Prog Q R β) (s : L.σ) (k) :
    p.serve (thenSigning L pre).host (s, k) = (fun r => (r.1, r.2, k)) <$> p.serve L.host s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q g ih => exact congrArg _ (funext fun b => ih b s)
  | ask x g ih =>
    exact (bind_map_left (fun r : R x × L.σ => (r.1, r.2, k)) (L.host x s) fun r => (g r.1).serve (thenSigning L pre).host r.2).trans
      ((bind_congr (x := L.host x s) fun r : R x × L.σ => ih r.1 r.2).trans (_root_.map_bind ..).symm)
theorem run_signing (A : I → Prog Q R α) :
    (thenSigning L pre).run A = Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => L.run A (k.1.2, k.2) := by
  funext k
  refine Eq.trans (congrArg (aside L.ν) ?_) (aside_then L.ν (L.first (k.1.2, k.2) >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2)
    fun key => Common.KeyOnly.signWith .rom pre (2 ^ 17) (fun _ => pure key) k)
  refine (bind_map_left (fun y : I × L.σ => (y.1, y.2, k)) (L.first (k.1.2, k.2)) _).trans ?_
  refine Eq.trans (bind_congr fun y => ?_) (LawfulMonad.bind_assoc (L.first (k.1.2, k.2)) _ _).symm
  refine (congrArg (· >>= _) (serve_kept (A y.1) y.2 k)).trans ((bind_map_left ..).trans ?_)
  exact (LawfulMonad.bind_assoc ((A y.1).serve L.host y.2) (fun r => L.last r.1 r.2) fun key =>
    (Common.KeyOnly.signWith .rom pre (2 ^ 17) (fun _ => pure key) k).via fun y => call (Sum.inl y)).symm
end Signer
open Signer
/-- A finder with the shape of a solver, followed by the signer, has the counts. -/
theorem signs_counted {L : Layer Unit (Act.Reply (G := G)) Win (Mat × Vec 6 Fq) (fun _ : Bytes => Out) Pair} {data : L.σ → T} {fits : T → Prop}
    (h : Hop.Shaped L Act.isOra (fun _ => true) data fits (max · 1) 4522 1 False) (u : Uniform L.ν kinds)
    (fw : Forwards L Act.isOra fun _ => true) (pre : Bytes) {F : Attacker G Win → Ladder.KeyOnly .rom}
    (hF : ∀ A, F A = Common.KeyOnly.signWith .rom pre (2 ^ 17) fun k => L.run A (k.1.2, k.2)) :
    SignsCounted (thenSigning L pre) F (fun s => data s.1) fits := by
  obtain ⟨ans, Inv, r, s, f, -⟩ := h
  obtain rfl : F = (thenSigning L pre).run := funext fun A => (hF A).trans (run_signing A).symm
  have r' : (thenSigning L pre).Reads Act.isOra (fun _ => true) (fun s => data s.1) ans (max · 1) :=
    ⟨fun t x hx => (congrArg (Functor.map _) (r.host t.1 x hx)).trans (Functor.map_map ..), r.weigh⟩
  have p : Paced (thenSigning L pre) Act.isOra (Sum.elim (fun _ => true) fun _ => true) (fun _ t => Inv t.1) 4522 4522
      fun _ => 4522 + (2 * 2 ^ 17 + 2) :=
    ⟨fun i => Law.spends_map.2 (s.first _), fun x t _ hx ht => Law.spends_map.2 (s.host x t.1 hx ht),
      fun a t _ ht => calls_add (s.last a t.1 ht) fun key => Signer.calls_below (calls_sign pre _ key t.2), fun _ _ => id⟩
  have fw' : Forwards (thenSigning L pre) Act.isOra fun _ => true := fun x t hx =>
    (fw x t.1 hx).imp (fun ⟨v, e⟩ => ⟨v, congrArg (Functor.map _) e⟩) fun ⟨y, ty, hy, e⟩ => ⟨y, ty, hy, congrArg (Functor.map _) e⟩
  have go (own : ℕ → ℕ) (l : ∀ N, 4522 + 4522 * N + (4522 + (2 * 2 ^ 17 + 2)) ≤ own N) :=
    grows _ _ _ _ _ _ _ _ _ (thenSigning L pre) Act.isOra (fun _ => true) (fun s => data s.1) (fun _ => fits) ans kinds (max · 1) own 1 r'
      ((pacedCounts _ _ _ _ _ _ _ _ _ (thenSigning L pre) Act.isOra (fun _ => true) _ _ _ _ own l).1 _ _ ans p fun _ t => f t.1)
      u small_falls (Hop.small_const Out) (.inr (.inr ⟨fw', le_rfl⟩))
  exact ⟨ans, go _ fun N => by omega, go (fun N => (4522 + 2 ^ 17 + 1) * (N + 2)) fun N => by omega⟩
theorem signer_holds : SignerIsAlgorithm := fun G κ pre => by
  refine signs_counted (L := findingFalls G κ)
    (joinedFalls κ (leads_falls profilesFalls true) (leads_low _) (made_solver (I' := Mat × Vec 6 Fq) _ _ (·.1) (·.1) (·.2)) (fun _ => le_max_left ..) le_rfl)
    (kinds_comp none_kind (kinds_comp none_kind (kinds_comp flat_ora none_kind)))
    (KeyOnly.Forwards.comp (passes_falls true) (.comp (passes_one _ κ) (.comp (L' := solver _ _) (passes_core _) (passes_sis _)))) pre fun A => ?_
  simp only [findingFalls, tools.composes _ _ _ _ _ _ _ _ _ _ _ _, run_trimmedFalls]; rfl
end MoulinMajority.Adaptive
