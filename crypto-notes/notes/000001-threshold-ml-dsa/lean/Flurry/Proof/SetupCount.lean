import Flurry.Proof.SetupPlan
import Flurry.Proof.Through
import Common.Tools.Calls
/-! # The layer of the set-up keeps the counts of requests, and the rules on oracles pass through it -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w qI t : ℕ}
  {α β : Type} {o : Call G → Bool}

/-- The layer's calls, answered by the game below and by lasting keys on H. -/
def down (sk : Party G → I.SK) (dk : Party G → K.DK) :
    (x : Call G ⊕ Ext G K) → Prog (Call G) Call.Reply (Below G I K x)
  | .inl x => call x
  | .inr x => (keyed sk dk x).via askH >>= x.hashed askKey
variable {sk : Party G → I.SK} {dk : Party G → K.DK}
/-- The act makes at most n marked calls of the game below. -/
def Costs (o : Call G → Bool) (sk : Party G → I.SK) (dk : Party G → K.DK) (n : ℕ) (α : Type)
    (p : Act (Desk G I K) (Below G I K) α) : Prop := ∀ d, ((p.run d).via (down sk dk)).Calls o n
theorem graded_costs : Graded (Costs (I := I) (K := K) o sk dk) := by
  refine ⟨fun _ _ _ => trivial, fun _ _ p f a b hp hf d => ?_, fun _ _ _ _ h l d => (h d).mono l⟩
  rw [act_run_bind, Flurry.via_bind]
  refine (hp d).bind ?_
  rintro ⟨_ | x, d'⟩; exacts [trivial, hf x d']
theorem costs_up {p : Prog _ (Below G I K) α} {n : ℕ} (h : (p.via (down sk dk)).Calls o n) : Costs o sk dk n _ (up p) :=
  fun _ => by rw [up_run, Flurry.via_map]; exact h.map
theorem costs_get : Costs (I := I) (K := K) o sk dk 0 _ get := fun _ => trivial
theorem costs_modify (f) : Costs (I := I) (K := K) o sk dk 0 _ (modify f) := fun _ => trivial
theorem costs_below (x : Call G) : Costs (I := I) (K := K) o sk dk (o x).toNat _ (below x) :=
  graded_costs.bind _ _ _ _ _ 0 (costs_up (by rw [Flurry.via_call]; exact .call x)) fun _ => graded_costs.need _ _
theorem calls_askH (ht : ∀ y, (o (.h y)).toNat ≤ t) {p : P α} {n : ℕ} (h : p.Calls (fun _ => true) n) :
    (p.via askH).Calls o (t * n) :=
  h.via fun y => (((Prog.Calls.call (Call.h y)).mono (ht y)).map).mono (by simp)
theorem Ext.calls_hashed {Q : Type} {R : Q → Type} {o : Q → Bool} {k : PairKey → Bytes → Party G → Party G → Prog Q R PairKey} {n : ℕ}
    (h : ∀ s m i j, (k s m i j).Calls o n) (x : Ext G K) (r : x.Ans I) : (x.hashed k r).Calls o n := by
  cases x; exacts [trivial, (h ..).map, h ..]
variable (ht : ∀ x, x.isHash → (o x).toNat ≤ t) (bd : Bounded I K qI)
include ht bd
theorem costs_ext (x : Ext G K) : Costs o sk dk (t * (qI + 1)) _ (ext (I := I) x) := costs_up (by
  rw [Flurry.via_call, Nat.mul_succ]
  refine Prog.Calls.bind ?_ (Ext.calls_hashed (fun _ _ _ _ => ((Prog.Calls.call _).mono (ht _ rfl)).map) x)
  cases x with
  | sign i m => exact calls_askH (fun _ => ht _ rfl) (bd.2.1 _ _)
  | encaps n i j e => exact calls_askH (fun _ => ht _ rfl) (bd.2.2.2.2.1 _)
  | decaps n i j c => exact calls_askH (fun _ => ht _ rfl) (bd.2.2.2.2.2 _ _).1)
theorem costs_signs (i m) : Costs (I := I) (K := K) o sk dk (t * (qI + 1)) _ (signs i m) :=
  graded_costs.front (costs_modify _) fun _ => costs_ext ht bd _
theorem costs_passes (i m s) : Costs (I := I) (K := K) o sk dk (t * (qI + 1)) _ (passes i m s) :=
  graded_costs.front costs_get fun d => graded_costs.bind _ _ _ _ _ 0 (costs_up (by
    simp only [via_via, Flurry.via_call, down, via_self]
    exact (calls_askH (fun _ => ht _ rfl) (bd.2.2.1 _ _ _).1).mono (Nat.mul_le_mul_left _ (Nat.le_succ _)))) fun _ => graded_costs.front (graded_costs.need _ _) fun _ => costs_modify _
variable (S : Strings G K) (strict : Prop) (ek own)
/-- A move costs its own request, or two requests and the work of the schemes. -/
theorem costs_host {b : ℕ} (hb : ∀ x, x.isHash = false → x.isDraw = false → x.isReveal = false → (o x).toNat ≤ b) (N0 : 0 < G.N)
    (x : Move G I K) : Costs o sk dk (match x with | .core x => (o x).toNat | _ => 2 * b + 2 * G.N ^ 2 * (t * (qI + 1))) _
      (host S strict ek own x) := by
  have H := graded_costs (I := I) (K := K) (o := o) (sk := sk) (dk := dk)
  have n {α} (x : Option α) := H.need α x
  have z {α} (a : α) (k) : Costs (I := I) (K := K) o sk dk k α (pure a) := H.mono _ _ _ _ (H.pure a) (Nat.zero_le _)
  have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
  have l2 := Nat.mul_le_mul_right (t * (qI + 1)) l1
  have l3 := Nat.mul_le_mul_right (t * (qI + 1)) N0
  cases x with
  | core x => exact H.front costs_get fun _ => H.front (n _) fun _ => costs_below x
  | list h vk' ek' =>
    exact H.front costs_get fun _ => H.front (n _) fun _ => H.mono _ _ _ _ (H.bind _ _ _ _ _ 0 (H.each fun i => H.each fun j =>
      Graded.ite _ (H.bind _ _ _ _ _ _ (costs_ext ht bd _) fun _ => H.back (costs_signs ht bd _ _) _) (z _ _))
      fun _ => H.front (costs_modify _) fun _ => H.pure _) (by simp only; nlinarith)
  | join j c =>
    exact H.front costs_get fun _ => H.front (n _) fun _ => H.front (n _) fun _ => H.mono _ _ _ _ (H.bind _ _ _ _ _ _
      (H.each fun i => Graded.ite _ (costs_passes ht bd _ _ _) (z _ _)) fun _ => H.front (n _) fun _ => H.bind _ _ _ _ _ _
      (H.each fun i => Graded.ite _ (z _ _) (Graded.ite _ (z _ _) (Graded.ite _ (z _ _) (costs_ext ht bd _)))) fun row =>
      H.bind _ _ _ _ b 0 (H.mono _ _ _ _ (costs_below _) (hb _ rfl rfl rfl)) fun _ => costs_modify _) (by simp only; nlinarith)
  | vouch κ =>
    exact H.front costs_get fun _ => H.front (n _) fun _ => H.mono _ _ _ _ (H.bind _ _ _ _ b _
      (H.mono _ _ _ _ (costs_below _) (hb _ rfl rfl rfl)) fun _ => H.bind _ _ _ _ b _
      (H.mono _ _ _ _ (costs_below _) (hb _ rfl rfl rfl)) fun _ => H.front (n _) fun _ => costs_signs ht bd _ _)
      (by simp only; nlinarith)
  | other i m =>
    exact H.front costs_get fun _ => H.front (n _) fun _ => H.mono _ _ _ _ (costs_signs ht bd _ _) (by simp only; nlinarith)
theorem costs_certified (x : Output G I w) : Costs o sk dk (G.N * (t * (qI + 1))) _ (certified S x) :=
  have H := graded_costs (I := I) (K := K) (o := o) (sk := sk) (dk := dk)
  H.front costs_get fun _ => H.front (H.need _ _) fun _ => H.front (H.need _ _) fun _ => H.back
    (H.each fun _ => Graded.ite _ (costs_passes ht bd _ _ _) (H.mono _ _ _ _ (H.pure _) (Nat.zero_le _))) _
omit ht bd

/-! ## The layer as a first step, a host and a last step -/
abbrev Keys (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) :=
  (Party G → I.PK × I.SK) × (Party G → K.EK × K.DK)
def draws : Prog (Call G) Call.Reply (Keys G I K) := do
  pure (← (each G.N fun _ => I.keygen).via askH, ← (each G.N fun _ => K.keygen).via askH)
def Keys.down (k : Keys G I K) := Setup.down (fun i => (k.1 i).2) fun i => (k.2 i).2
def firstOf (a : Rho × Mat) : Prog (Call G) Call.Reply
    (((Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)) × Desk G I K × Keys G I K) :=
  (fun k => ((a, fun i => (k.1 i).1, fun i => (k.2 i).1), ⟨none, fun i => (k.1 i).1, fun _ _ => none, ∅, [], []⟩, k)) <$> draws
def hostOf (x : Move G I K) (s : Desk G I K × Keys G I K) : Prog (Call G) Call.Reply (x.Reply × Desk G I K × Keys G I K) :=
  (fun r => (r.1, r.2, s.2)) <$> ((host S True (fun i => (s.2.2 i).1) 0 x).run s.1).via s.2.down
def lastOf (x : Output G I w) (s : Desk G I K × Keys G I K) : Prog (Call G) Call.Reply (Many G w) :=
  (fun _ => x.f) <$> ((certified S x).run s.1).via s.2.down
theorem serve_hostOf (p : Prog (Move G I K) Move.Reply α) (d k) : p.serve (hostOf S) (d, k) = (fun r => (r.1, r.2, k)) <$>
    (p.serve (fun x => (host S True (fun i => (k.2 i).1) 0 x).run) d).via k.down := by
  induction p generalizing d with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b d)
  | ask x f ih =>
    show hostOf S x (d, k) >>= _ = _ <$> Prog.via _ (_ >>= _)
    rw [hostOf, Flurry.via_bind, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem toIdeal_eq (𝒜 : Adversary G I K w) (a : Rho × Mat) :
    toIdeal S 𝒜 a.1 a.2 = around' firstOf (hostOf S) (lastOf S) 𝒜 a := by
  simp only [toIdeal, around', firstOf, draws, front, LawfulMonad.bind_assoc, pure_bind, map_eq_pure_bind,
    serve_hostOf, lastOf, Flurry.via_bind, Flurry.via_pure]
  rfl
theorem calls_draws (ht : ∀ x, x.isHash → (o x).toNat ≤ t) (bd : Bounded I K qI) :
    (draws (I := I) (K := K)).Calls o (2 * (G.N * (t * qI))) :=
  ((calls_askH (fun _ => ht _ rfl) (.each fun _ => bd.1)).bind fun _ => (calls_askH (fun _ => ht _ rfl) (.each fun _ => bd.2.2.2.1)).bind
    fun _ => .pure _ 0).mono (le_of_eq (by ring))
theorem counts : Counts := by
  intro G I K S qI w 𝒜 qS qD v r N0 bd mv hr
  refine ⟨fun rho A => ?_, ?_⟩
  · have k (o : Call G → Bool) (o' : Move G I K → Bool) (b n) (ho : ∀ y, y.isHash → o y = false)
        (hb : ∀ x, x.isHash = false → x.isDraw = false → x.isReveal = false → (o x).toNat ≤ b)
        (h : ∀ x : Move G I K, (match x with | .core x => (o x).toNat | _ => 2 * b) ≤ max 1 (2 * b) * (o' x).toNat)
        (c : ∀ i, (𝒜 i).Calls o' n) : (toIdeal S 𝒜 rho A).Calls o (max 1 (2 * b) * n) := by
      have ht y (hy : y.isHash) : (o y).toNat ≤ 0 := by simp [ho y hy]
      rw [toIdeal_eq S 𝒜 (rho, A)]
      have hh (x : Move G I K) (s : Desk G I K × Keys G I K) : (hostOf S x s).Calls o (max 1 (2 * b) * (o' x).toNat) := by
        refine ((costs_host ht bd S True _ 0 hb N0 x s.1).mono ?_).map
        refine le_trans ?_ (h x); cases x <;> simp
      exact Prog.Calls.bind_le (calls_draws ht bd).map (fun y => (Prog.Calls.serve hh (c y.1) y.2).bind fun z =>
        (costs_certified ht bd S z.1 z.2.1).map) (by simp)
    refine ⟨k _ _ 1 qS (fun _ h => by simp [h]) (fun _ _ _ _ => Bool.toNat_le _) (fun x => ?_) fun i => (mv i).1,
      by simpa using k _ _ 0 qD (fun y h => by cases y <;> first | rfl | cases h) (fun _ _ h _ => by simp [h]) (fun x => by cases x <;> simp) fun i => (mv i).2.1,
      by simpa using k _ _ 0 v (fun y h => by cases y <;> first | rfl | cases h) (fun _ _ _ h => by simp [h]) (fun x => by cases x <;> simp) fun i => (mv i).2.2⟩
    cases x <;> simp [Move.isHash]; omega
  · have ht y (_ : y.isHash) : (Call.isHash (G := G) y).toNat ≤ 1 := Bool.toNat_le _
    obtain ⟨y, -⟩ := (fixed (fun _ => none) (firstOf (G := G) (I := I) (K := K) (0, 0))).support_nonempty
    have : Nonempty (Desk G I K × Keys G I K) := ⟨y.2⟩
    have l1 : G.N ≤ G.N ^ 2 := Nat.le_self_pow two_ne_zero _
    have := bounds_through (first := firstOf) (host := hostOf S) (last := lastOf S) (o' := Call.isHash)
      (a := 2 * (G.N * (1 * qI))) (b := 2 * G.N ^ 2 * (1 * (qI + 1))) (c := G.N * (1 * (qI + 1))) (fun x s hx => ?_)
      (fun _ => (calls_draws ht bd).map.law)
      (fun x s hx => (((costs_host (b := 0) ht bd S True _ 0 (fun _ h _ _ => by simp [h]) N0 x s.1).mono ?_).map).law)
      (fun x s => (costs_certified ht bd S x _).map.law) (fun i => (mv i).1.law) hr
      (n := 2 * (qI + 1) * G.N ^ 2 * (qS + 2)) (by nlinarith [Nat.mul_le_mul_right qI l1])
    · exact (congrArg ((r.under id _).Bounds Call.isHash) (funext fun i => (toIdeal_eq S 𝒜 i).symm)).mp this
    · cases x with
      | core x =>
        refine ⟨x, id, hx, ?_⟩
        cases x with
        | g y => simp [hostOf, host, below, act_run_bind, Keys.down, down]
        | h y => simp [hostOf, host, below, act_run_bind, Keys.down, down]
        | _ => cases hx
      | _ => cases hx
    · cases x with
      | core x => simp [show x.isHash = false by simpa [Move.isHash] using hx]
      | _ => simp
end Flurry.Setup
