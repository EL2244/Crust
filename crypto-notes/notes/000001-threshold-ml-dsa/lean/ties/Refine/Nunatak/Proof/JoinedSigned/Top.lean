import Refine.Nunatak.Proof.JoinedSigned.Strip
import Refine.Nunatak.Proof.JoinedSigned.Mean
import Refine.Nunatak.Proof.JoinedSigned.Secure
/-! # The claims from key generation with signed replies on -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut_via)
open _root_.Nunatak.Whole (corrupt)
open Refine.Nunatak.Keygen
open Refine.Nunatak.Keygen.Linked (Identity Keyed twin_refl twin_map)
open Refine.Nunatak.Wire (world)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {Γ : Scheme} {C : Linked.Outside B} {O : Whole.Outside} {T : Game.Tables B × Whole.Tables} {c : Party}
  {keys : Identity} {sk : Party → Γ.PK × Γ.SK}
/-- The layer of the second stage. -/
def wrapped (c : Party) (keys : Identity) (sk : Party → Γ.PK × Γ.SK) : (x : Run B Γ ⊕ Whole.Move) → List Memo →
    Bound.Second B (Two Run.Reply Whole.Move.Reply x × List Memo)
  | .inl m, N => (layer c keys sk m N).via fun y => call (R := Two (Bound.Run.Reply (B := B)) Whole.Move.Reply) (.inl y)
  | .inr m, N => (·, N) <$> call (R := Two (Bound.Run.Reply (B := B)) Whole.Move.Reply) (.inr m)
theorem rest_wrapped (A : Stages B Γ) (x key both) :
    (stripped c keys sk A).rest x key both = Prod.fst <$> (A.rest x.1 key both).serve (wrapped c keys sk) x.2 := by
  unfold stripped; dsimp only; congr 2
theorem serve_beside {Q σ τ α : Type} {R : Q → Type} (h : (x : Q) → σ → world.Prog (R x × σ)) (p : Prog Q R α) (a : σ) (b : τ) :
    p.serve (fun x (s : σ × τ) => (fun r => (r.1, r.2, s.2)) <$> h x s.1) (a, b) = (fun r => (r.1, r.2, b)) <$> p.serve h a := by
  induction p generalizing a with
  | ret => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun x => ih x a)
  | ask x k ih =>
    show (_ <$> h x a) >>= _ = _ <$> (h x a >>= _)
    rw [bind_map_left, _root_.map_bind]
    exact congrArg _ (funext fun r => ih _ _)
variable (g : Game.Coded) (G : Generates) (D : Keygen.Bound) (W : Words64) {F : Prf B} (P : Game.Points B T.1) (K : Game.Takes B)
  (E : Game.Expands B F) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ))
include g G D W P K E V in
theorem play_near (ks : Keyed keys) (J strong) (A : Stages B Γ) : Near (fun a b => a = b.1) (·.2.forged.isSome = true)
    (Bound.game C O T c keys J strong (stripped c keys sk A)) ((play C O T c (fun i => (sk i).1) keys J strong A).via (signer sk)) := by
  have one := step_near (C := C) (c := c) (sk := sk) g G D W P K E ks V
  unfold Bound.game play
  rw [via_bind, via_serve]
  erw [serve_map, bind_map_left]
  refine (near_nest (I := Level C T c keys) (Bad := fun s => s.forged.isSome = true) (one _) (forged_stays _) A.first
    (v := ⟨[], false⟩) (N := []) (w := ⟨⟨[], false⟩, [], none⟩) ⟨rfl, rfl, .start, .nil⟩).bind ?_ ?_
  · rintro ⟨⟨⟨k, x⟩, N⟩, v⟩ ⟨_, s⟩ ⟨⟨⟩, I⟩
    obtain rfl : s.w = v := I.1
    dsimp only at I ⊢
    split
    · exact .ret rfl
    rcases kept s.w.plain (Whole.Bound.pairAt c k (c + 1)) (c + 1) with _ | y <;>
      rcases kept s.w.plain (Whole.Bound.pairAt c k (c + 2)) (c + 2) with _ | y <;> dsimp only
    · exact .ret rfl
    iterate 2
      rcases Batch.the (Names y) with _ | key
      · exact .ret rfl
      dsimp only
      rw [via_bind, via_serve]
      erw [rest_wrapped, serve_map, bind_map_left]
      refine (near_nest (I := Level C T c keys) (Bad := fun s => s.forged.isSome = true) ?_ ?_ _ I).bind
        (fun a b r => .ret (by rw [r.1, r.2.1])) fun _ x => x
      · rintro (m | m) v N s i
        · rw [wrapped, serve_via]
          simp only [serve_call]
          exact one _ m v N s i
        · exact .ret ⟨rfl, i⟩
      · rintro (m | m) s f
        · exact forged_stays _ m s f
        · exact f
    rcases Batch.the (OneKey c _ y) with _ | key
    · exact .ret rfl
    dsimp only
    rw [via_bind, via_serve]
    erw [rest_wrapped, serve_map, bind_map_left]
    refine (near_nest (I := fun (v : _ × Code.State) N (s : Signed.State B Γ × Code.State) => Level C T c keys v.1 N s.1 ∧ v.2 = s.2)
      (Bad := fun s => s.1.forged.isSome = true) ?_ ?_ _ (v := (s.w, _)) (w := (s, _)) ⟨I, rfl⟩).bind
      (fun a b r => .ret (by rw [r.1, r.2.1.1, r.2.2])) fun _ x => x
    · rintro (m | m) ⟨v, t⟩ N ⟨s, _⟩ ⟨i, ⟨⟩⟩
      · rw [wrapped, serve_via]
        simp only [serve_call, via_map]
        rw [serve_beside]
        simp only [map_eq_pure_bind]
        exact (one _ m v N s i).bind (fun a b r => .ret ⟨r.1, r.2, rfl⟩) fun _ x => x
      · rw [wrapped, serve_map, serve_call]
        simp only [via_map, Functor.map_map]
        erw [shut_via, quiet_self]
        exact .of_twin (twin_map (twin_refl _) fun a b r => r ▸ ⟨rfl, i, rfl⟩)
    · rintro (m | m) s f <;> simp only [via_map]
      · exact Code.leaves_map (forged_stays _ m s.1 f)
      · exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => f)
  · rintro ⟨⟨k, x⟩, s⟩ f
    dsimp only at f ⊢
    split
    · exact f
    split
    · split
      · exact f
      rw [via_bind, via_serve]
      refine Code.leaves_bind (Code.leaves_serve_inv (I := fun s : Signed.State B Γ × Code.State => s.1.forged.isSome = true) ?_ _ f)
        fun _ x => x
      rintro (m | m) s f <;> simp only [via_map]
      · exact Code.leaves_map (forged_stays _ m s.1 f)
      · exact Code.leaves_map (Code.leaves_mono (Code.leaves_true _) fun _ _ => f)
    iterate 2
      split
      · exact f
      rw [via_bind, via_serve]
      refine Code.leaves_bind (Code.leaves_serve_inv (I := fun s : Signed.State B Γ => s.forged.isSome = true) ?_ _ f) fun _ x => x
      rintro (m | m) s f
      · exact forged_stays _ m s f
      · exact f
    exact f
theorem odds_bind {α : Type} (p : world.Prog α) (f : α → world.Prog Prop) : Code.odds (p >>= f) = mean (world.env.law p) fun a => Code.odds (f a) := by
  induction p with
  | ret a => exact ((congrArg (fun l => mean l fun a => Code.odds (f a)) (Env.law_pure world.env a)).trans (mean_pure ..)).symm
  | draw l k ih =>
    refine ((congrArg (· True) (Env.law_sample_seq world.env l fun x => k x >>= f)).trans (PMF.bind_apply ..)).trans ?_
    rw [show world.env.law (.draw l k) = l.bind fun x => world.env.law (k x) from Env.law_sample_seq world.env l k, mean_bind]
    exact tsum_congr fun x => congrArg _ (ih x)
  | ask x => exact x.elim
theorem odds_or {α : Type} {p : world.Prog α} {A X Y : α → Prop} (h : Leaves (fun a => A a → X a ∨ Y a) p) :
    Code.odds (A <$> p) ≤ Code.odds (X <$> p) + Code.odds (Y <$> p) := by
  induction p with
  | ret a =>
    simp only [Code.odds_ret]
    by_cases e : A a
    · rcases h e with x | x <;> rw [eq_true e, eq_true x]
      exacts [le_self_add, le_add_self]
    · rw [eq_false e]; simp
  | draw l k ih =>
    simp only [Code.odds_draw, ← ENNReal.tsum_add, ← mul_add]
    exact ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ih x (h x)) _
  | ask x => exact x.elim
theorem tabled_of (G : Generates) (D : Keygen.Bound) : Tabled := by
  intro W g B Γ _ C O F c enc J strong A T K E V P
  let hit (j : Party) (r : Prop × Identity × Signed.State B Γ) := (∃ f, r.2.2.forged = some (j, f)) ∧ ¬ Clash r.2.1 r.2.2
  refine (odds_or (X := fun r => (r.1 ∧ ¬ r.2.2.forged.isSome = true ∨ hit (c + 1) r) ∨ hit (c + 2) r)
    (Code.leaves_mono (forged_name g G D W P K E V) fun r n h => ?_)).trans (add_le_add_left ((odds_or (Code.leaves_mono
      (Code.leaves_true _) fun _ _ h => h)).trans (add_le_add ((odds_or (Code.leaves_mono (Code.leaves_true _) fun _ _ h => h)).trans
        (add_le_add ?_ (hit_le g G D W P K E V ((by decide : ∀ c : Party, c + 1 ≠ c) c))))
        (hit_le g G D W P K E V ((by decide : ∀ c : Party, c + 2 ≠ c) c)))) _)
  · refine (Classical.em _).symm.imp_left fun no => ?_
    rcases e : r.2.2.forged with _ | ⟨j, f⟩
    · exact .inl (.inl ⟨h.resolve_right (by rw [e]; nofun), nofun⟩)
    · exact (n j f e).elim (fun x => .inl (.inr ⟨⟨f, x ▸ e⟩, no⟩)) fun x => .inr ⟨⟨f, x ▸ e⟩, no⟩
  rw [game, _root_.map_bind, odds_bind]
  refine ENNReal.tsum_le_tsum fun sk => mul_le_mul_right ?_ _
  unfold onKeys
  dsimp only
  split
  · erw [via_map, Functor.map_map, ← id_map (Bound.game ..)]
    exact (play_near g G D W P K E V ‹_› J strong _).odds_ge (fun _ _ r h => r ▸ h.1) fun _ b h => h.2 b
  · exact (Code.odds_of_never (p := .ret _) fun h => h.1).le
theorem carried : Carried := carried_of (tabled_of Keygen.generates Keygen.bound)
theorem secure : Secure := secure_of carried

end Refine.Nunatak.Joined.Signed
