import Refine.Nunatak.Proof.JoinedSigned.Logs
import Refine.Nunatak.Proof.Joined.Mean
import Refine.Nunatak.Proof.Keygen.Linked.Defs
import Nunatak.Engine.Keygen.Proof.Signed.Forge
/-! # A forged reply is a forgery against the scheme -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen.Signed (Scheme Valid two placed placed_at plain_eq shut_serve shut_via shut_comm)
open _root_.Nunatak.Engine.Keygen.Signed renaming shut → quiet
open Refine.Nunatak.Keygen
open Refine.Nunatak.Keygen.Game (Twin)
open Refine.Nunatak.Keygen.Linked (Identity Keyed twin_refl)
open Refine.Nunatak.Wire (world)

variable {Γ : Scheme} {c : Party} {α β : Type}
abbrev Shut := Prog Empty fun _ => Unit
theorem quiet_self (p : Shut α) : (quiet p : Shut α) = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x => exact x.elim
def sure (p : Shut Prop) : ENNReal := Env.closed.law p True
theorem sure_bind_le (p : Shut α) {f f' : α → Shut Prop} (h : ∀ a, sure (f a) ≤ sure (f' a)) : sure (p >>= f) ≤ sure (p >>= f') :=
  (Whole.odds_fixed _).trans_le ((fixed_bind_le _ (fun a => (Whole.odds_fixed _).symm.trans_le ((h a).trans_eq (Whole.odds_fixed _))) p).trans_eq
    (Whole.odds_fixed _).symm)
theorem sure_eq (p : Shut Prop) : sure p = .ofReal (Env.closed.Pr p) := (Env.ofReal_pr _ _).symm
/-- The forger's signer sees only what party j signs. -/
theorem signed_twin {j : Party} (hj : j ≠ c) (k k' : Γ.PK × Γ.SK) {P : α → _ → Prop} {p : Signing Γ α} {L} (h : Logs c P p L)
    {log : List (Bytes × Option Γ.Sig)} (sub : ∀ m ∈ log.map Prod.fst, (j, m) ∈ L) :
    Twin (fun a b => a = b.1 ∧ ∃ L, P a L ∧ ∀ m ∈ b.2.map Prod.fst, (j, m) ∈ L) (p.via fun y => Γ.sign (placed c j k k' y.1).2 y.2)
      ((p.via fun y => if y.1 = j then call (R := Two (fun _ : Empty => Unit) fun _ : Bytes => Option Γ.Sig) (.inr y.2)
        else quiet (Γ.sign k'.2 y.2)).serve (Γ.oracle k.2) log) := by
  induction p generalizing L log with
  | ret a => exact .ret ⟨rfl, L, h, sub⟩
  | draw l f ih => exact .draw l fun b => ih b (h b) sub
  | ask y f ih =>
    show Twin _ (Γ.sign _ y.2 >>= _) (Prog.serve _ (Bind.bind (m := Prog _ _) (ite _ _ _) _) _)
    rw [serve_seq, placed_at c k k' hj h.1]
    by_cases e : y.1 = j
    · rw [if_neg (not_not.2 e), if_pos e, serve_call, SigScheme.oracle, bind_map_left]
      refine (twin_refl _).bind ?_
      rintro σ _ rfl
      exact ih σ (h.2 σ) (List.forall_mem_cons.2 ⟨e ▸ List.mem_cons_self, fun m hm => List.mem_cons_of_mem _ (sub m hm)⟩)
    · rw [if_pos e, if_neg e, shut_serve, bind_map_left, quiet_self]
      refine (twin_refl _).bind ?_
      rintro σ _ rfl
      exact ih σ (h.2 σ) fun m hm => List.mem_cons_of_mem _ (sub m hm)

variable {B : Keygen.Hashes} {C : Linked.Outside B} {O : Whole.Outside} {T : Game.Tables B × Whole.Tables}
  {enc : Γ.PK → alloc.vec.Vec U8} {J : Set ℕ} {strong : Bool} {A : Adversary B Γ}
  (g : Game.Coded) (G : Generates) (D : Keygen.Bound) (W : Words64) {F : Prf B} (P : Game.Points B T.1) (K : Game.Takes B)
  (E : Game.Expands B F) (V : ∀ pk m σ, NoDraw (Γ.verify pk m σ))
include g G D W P K E V
theorem keys_logs (pk : Party → Γ.PK) : Logs c (fun r L => r.2.2.forged = none ∨ Done c r.2.1 pk r.2.2 L)
    (onKeys C O T c pk enc J strong A) [] := by
  unfold onKeys
  dsimp only
  split
  · exact .map ((play_logs g G D W P K E ‹_› V O J strong _).mono fun _ _ h => h.imp_left And.left)
  · exact .inl rfl
theorem hit_le [Nonempty Γ.Sig] {j : Party} (hj : j ≠ c) :
    Code.odds ((fun r => (∃ f, r.2.2.forged = some (j, f)) ∧ ¬ Clash r.2.1 r.2.2) <$> game C O T c enc J strong A) ≤
      .ofReal (Γ.euf .closed (toEuf C O T c enc J strong j A)) := by
  let hit (r : Prop × Identity × Signed.State B Γ) := (∃ f, r.2.2.forged = some (j, f)) ∧ ¬ Clash r.2.1 r.2.2
  let under (ks : Party → Γ.PK × Γ.SK) : Shut Prop :=
    hit <$> (onKeys C O T c (fun i => (ks i).1) enc J strong A).via fun y => Γ.sign (ks y.1).2 y.2
  have e₀ : hit <$> game C O T c enc J strong A = (quiet Γ.keygen >>= fun a => quiet Γ.keygen >>= fun b => under (two c a b) : Shut Prop) :=
    (_root_.map_bind ..).trans ((LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun a => (LawfulMonad.bind_assoc ..).trans
      (congrArg _ (funext fun b => pure_bind ..)))))
  have e : (quiet Γ.keygen >>= fun a => quiet Γ.keygen >>= fun b => under (two c a b) : Shut Prop).Same
      (quiet Γ.keygen >>= fun k => quiet Γ.keygen >>= fun k' => under (placed c j k k')) := by
    simp only [placed]
    split
    · rfl
    · exact shut_comm _ _ _
  refine (congrArg sure e₀).trans_le ?_
  rw [sure_eq, e.pr, ← sure_eq, SigScheme.euf, ← sure_eq, quiet_self]
  refine sure_bind_le _ fun k => ?_
  have tail (r : (Bytes × Γ.Sig) × List (Bytes × Option Γ.Sig)) : (Γ.verify k.1 r.1.1 r.1.2 >>= fun v => pure (v ∧ r.1.1 ∉ r.2.map Prod.fst)) =
      pure (Valid k.1 r.1.1 r.1.2 ∧ r.1.1 ∉ r.2.map Prod.fst) := by rw [plain_eq (V ..)]; rfl
  refine le_of_le_of_eq ?_ (congrArg sure (congrArg _ (funext tail)).symm)
  rw [toEuf, serve_seq, shut_serve, bind_map_left, LawfulMonad.bind_assoc, quiet_self]
  refine sure_bind_le _ fun k' => ?_
  have pks : (if j = c + 1 then two c k.1 k'.1 else two c k'.1 k.1) = fun i => (placed c j k k' i).1 := by
    funext i
    unfold placed
    split <;> unfold two <;> split <;> rfl
  rw [pks, bind_pure_comp, bind_pure_comp, serve_map, Functor.map_map]
  refine (Near.of_twin (Bad := fun _ => False) (signed_twin hj k k' (keys_logs g G D W P K E V _) (log := []) nofun)).odds_le ?_ nofun
  rintro r ⟨_, log⟩ ⟨rfl, L, n | ⟨_, y, σ, e, -, v, new⟩, sub⟩ ⟨⟨f, ef⟩, no⟩
  · cases n.symm.trans ef
  cases e.symm.trans ef
  dsimp only
  rw [e]
  dsimp only at v
  rw [placed_at c k k' hj hj, if_neg (not_not.2 rfl)] at v
  exact ⟨v, fun m => new.elim (· (sub _ m)) no⟩
/-- The first forged reply bears the name of an honest party. -/
theorem forged_name : Leaves (fun r => ∀ j f, r.2.2.forged = some (j, f) → j = c + 1 ∨ j = c + 2) (game C O T c enc J strong A) := by
  refine Code.leaves_bind (Code.leaves_true _) fun ks _ => ?_
  have := keys_logs (C := C) (O := O) (c := c) (enc := enc) (J := J) (strong := strong) (A := A) g G D W P K E V fun i => (ks i).1
  generalize onKeys C O T c _ enc J strong A = p, ([] : List (Party × Bytes)) = L at this
  induction p generalizing L with
  | ret a =>
    rintro j f e
    rcases this with n | ⟨_, _, _, e', n, -⟩
    · cases n.symm.trans e
    cases e'.symm.trans e
    exact (by decide : ∀ j c : Party, j ≠ c → j = c + 1 ∨ j = c + 2) _ c n
  | draw l k ih => exact fun b => ih b _ (this b)
  | ask y k ih => exact Code.leaves_bind (Code.leaves_true _) fun σ _ => ih σ _ (this.2 σ)

end Refine.Nunatak.Joined.Signed
