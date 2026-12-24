import Rime.Estimates.Repair.Proof.MoveSeedHidden
open Common Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Rime.Estimates.Repair.Moves.Seed.Open
open Classical Finset Function Shared.Games Shared.GamesRime Common
section
variable {Z Z' α β ι σ : Type} {V : Z → Type} {V' : Z' → Type} {d : Prop} {c : Z → Prop}
def Calm (d : Prop) (c : Z → Prop) : Prog Z V α → Prop
  | .ret _ => True
  | .draw _ k => d ∧ ∀ b, Calm d c (k b)
  | .ask z k => c z ∧ ∀ b, Calm d c (k b)
theorem calm_pure (a : α) : Calm d c (pure a : Prog Z V α) := trivial
theorem calm_call {z : Z} (h : c z) : Calm d c (call z : Prog Z V _) := ⟨h, fun _ => trivial⟩
theorem calm_bind {p : Prog Z V α} {f : α → Prog Z V β} (h : Calm d c p) (h' : ∀ a, Calm d c (f a)) : Calm d c (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask z k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
theorem calm_map {p : Prog Z V α} (f : α → β) (h : Calm d c p) : Calm d c (f <$> p) := calm_bind h fun _ => trivial
theorem calm_ite {p q : Prog Z V α} {b : Prop} {i : Decidable b} (h : Calm d c p) (h' : Calm d c q) : Calm d c (@ite _ b i p q) := by
  split_ifs <;> assumption
theorem calm_elim {o : Option ι} {p : Prog Z V α} {f : ι → Prog Z V α} (h : Calm d c p) (h' : ∀ a, Calm d c (f a)) :
    Calm d c (o.elim p f) := by cases o; exacts [h, h' _]
theorem calm_mapM {l : List ι} {f : ι → Prog Z V α} (h : ∀ i, Calm d c (f i)) : Calm d c (l.mapM f) := by
  induction l with
  | nil => exact calm_pure _
  | cons i l ih => rw [List.mapM_cons]; exact calm_bind (h i) fun _ => calm_bind ih fun _ => calm_pure _
theorem calm_via {c' : Z' → Prop} {r : (z : Z') → Prog Z V (V' z)} {p : Prog Z' V' α} (h : Calm d c' p)
    (hr : ∀ z, c' z → Calm d c (r z)) : Calm d c (p.via r) := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask z k ih => exact calm_bind (p := r z) (hr z h.1) fun v => ih v (h.2 v)
theorem calm_serve {c' : Z' → Prop} {r : (z : Z') → σ → Prog Z V (V' z × σ)} {p : Prog Z' V' α} (h : Calm d c' p)
    (hr : ∀ z s, c' z → Calm d c (r z s)) (s : σ) : Calm d c (p.serve r s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw q k ih => exact ⟨h.1, fun b => ih b (h.2 b) s⟩
  | ask z k ih => exact calm_bind (p := r z s) (hr z s h.1) fun v => ih v.1 (h.2 v.1) v.2
theorem calm_any (p : Prog Z V α) : Calm True (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ⟨trivial, ih⟩
  | ask z k ih => exact ⟨trivial, ih⟩
theorem Calm.noDraw {p : Prog Z V α} (h : Calm False c p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact h.1
  | ask z k ih => exact fun v => ih v (h.2 v)
theorem Calm.fixed {g g' : (z : Z) → V z} {p : Prog Z V α} (h : Calm d c p) (e : ∀ z, c z → g z = g' z) : Common.fixed g p = Common.fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h.2 b))
  | ask z k ih => exact (ih _ (h.2 _)).trans (congrArg (fun v => Common.fixed g' (k v)) (e z h.1))
theorem Calm.eval {g g' : (z : Z) → V z} {p : Prog Z V α} (h : Calm d c p) (e : ∀ z, c z → g z = g' z) : Hop.eval g p = Hop.eval g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih _ (h.2 _)
  | ask z k ih => exact (ih _ (h.2 _)).trans (congrArg (fun v => Hop.eval g' (k v)) (e z h.1))
end

variable {G : Setting} {T : Signer G} {α β ι : Type} {d : Prop} {c : Ora T → Prop}
def CalmY (d : Prop) (c : Ora T → Prop) (p : Y T α) : Prop := Calm d c p.run
theorem y_pure (a : α) : CalmY d c (pure a) := trivial
theorem y_failure : CalmY d c (failure : Y T α) := trivial
theorem y_test (p : Prop) : CalmY d c (test p) := by unfold test; split_ifs <;> trivial
theorem y_need (o : Option α) : CalmY d c (need o) := trivial
theorem y_lift {p : X T α} (h : Calm d c p) : CalmY d c (OptionT.lift p) := calm_bind h fun _ => trivial
theorem y_H (x : Point G) (h : c (.h x)) : CalmY d c (H x) := y_lift (calm_call h)
theorem y_bind {p : Y T α} {f : α → Y T β} (h : CalmY d c p) (h' : ∀ a, CalmY d c (f a)) : CalmY d c (p >>= f) :=
  calm_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem y_map {p : Y T α} (f : α → β) (h : CalmY d c p) : CalmY d c (f <$> p) := y_bind h fun _ => trivial
theorem y_discard {p : Y T α} (h : CalmY d c p) : CalmY d c (discard p) := y_map _ h
theorem y_ite {p q : Y T α} {b : Prop} {i : Decidable b} (h : CalmY d c p) (h' : CalmY d c q) : CalmY d c (@ite _ b i p q) := by
  split_ifs <;> assumption
theorem y_elim {o : Option ι} {p : Y T α} {f : ι → Y T α} (h : CalmY d c p) (h' : ∀ a, CalmY d c (f a)) : CalmY d c (o.elim p f) := by
  cases o; exacts [h, h' _]
theorem y_mapM {l : List ι} {f : ι → Y T α} (h : ∀ i, CalmY d c (f i)) : CalmY d c (l.mapM f) := by
  induction l with
  | nil => exact y_pure _
  | cons i l ih => rw [List.mapM_cons]; exact y_bind (h i) fun _ => y_bind ih fun _ => y_pure _
theorem y_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, CalmY d c (f i)) : CalmY d c (all l f) := by
  induction l with
  | nil => exact y_pure _
  | cons i l ih => exact y_bind (h i) fun _ => ih

section
variable (hf : ∀ z, Free z → c z)
include hf
theorem y_expand (x : Key) : CalmY d c (expandA x) := y_lift (calm_call (hf _ trivial))
attribute [local irreducible] gaussianSample in
theorem y_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : CalmY d c (pieceTries key sid C l) := by
  induction l with
  | nil => rw [pieceTries]; exact y_failure
  | cons r l ih => rw [pieceTries]; exact y_bind (y_H _ (hf _ trivial)) fun _ => y_bind (y_need _) fun _ => y_ite (y_pure _) ih
theorem y_piece (x : Key) (sid : Dig) (C : PieceSet G) : CalmY d c (piece x sid C) := y_bind (y_H _ (hf _ trivial)) fun _ => y_tries hf ..
theorem y_seedId (x : Key) (sid : Dig) (C : PieceSet G) : CalmY d c (seedId x sid C) := y_map _ (y_H _ (hf _ trivial))
theorem y_stream (gid : Dig) (q : Party G) (key : Key) (j : Party G) (ct : G.W.kem.CT) : CalmY d c (stream gid q key j ct) :=
  y_bind (y_H _ (hf _ trivial)) fun _ => y_H _ (hf _ trivial)
theorem y_tested (P : Public G) (l : List (PieceSet G × Key)) : CalmY d c (tested P l) :=
  y_mapM fun _ => y_bind (y_seedId hf ..) fun _ => y_pure _
theorem y_offered (gid : Dig) (q : Party G) (dk : G.W.kem.DK) (l : List (Party G × Parcel G)) : CalmY d c (offered gid q dk l) :=
  y_map _ (y_mapM fun _ => y_bind (y_stream hf ..) fun _ => y_pure _)
theorem y_payload (rs : Dig) (i j : Party G) : CalmY d c (dealSeeds rs i j) := y_mapM fun _ => y_H _ (hf _ trivial)
theorem y_view (V : Dig) (m : ℕ) (e : Party G → Entry G) : CalmY d c (view V m e) :=
  y_bind (y_mapM fun _ => y_H _ (hf _ trivial)) fun _ => y_H _ (hf _ trivial)
theorem y_root (z : Root G) : CalmY d c z.value := by cases z <;> exact y_H _ (hf _ trivial)
theorem y_trail (z : Trail G) : CalmY d c z.value := by
  cases z
  exacts [y_root hf _, y_bind (y_root hf _) fun _ => y_H _ (hf _ trivial), y_bind (y_H _ (hf _ trivial)) fun _ => y_H _ (hf _ trivial)]
theorem y_gid (w : Abroad G) : CalmY d c w.gid := by
  cases w
  exacts [y_bind (y_root hf _) fun _ => y_H _ (hf _ trivial), y_pure _]
theorem calm_held (a : Held G) (x : Ask G T.P) : Calm d c (a.answer x) := by
  cases x
  exacts [calm_call (hf _ trivial), calm_call (hf _ trivial), trivial, trivial]
theorem y_load (P : Public G) (i : Party G) (x : List Key) : CalmY d c (load P i x) := by
  unfold load; simp only [noise_answer]
  repeat' first
    | with_reducible first
      | exact y_piece hf .. | exact y_seedId hf .. | exact y_expand hf _
      | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
      | apply y_ite | apply y_elim | apply y_mapM | apply y_all
    | ((with_reducible refine y_H _ ?_); first | exact hf _ trivial | exact hn _ trivial | exact trivial)
    | ((with_reducible refine y_lift ?_); first | exact calm_map _ (calm_call (hf _ trivial)) | exact ⟨hd, fun _ => trivial⟩)
    | intro _ | dsimp only | split
theorem y_check (p : Description G) (r : RecoveryData G) : CalmY d c (check p r) := by
  unfold check
  repeat' first
    | with_reducible first
      | exact y_expand hf _
      | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
      | apply y_ite | apply y_elim | apply y_mapM | apply y_all
    | ((with_reducible refine y_H _ ?_); first | exact hf _ trivial | exact hn _ trivial | exact trivial)
    | intro _ | dsimp only | split
theorem y_spill (i : Party G) (a : Run G) (r : Reply G) : CalmY d c (a.spill i r) := by
  cases a <;> cases r <;> first | exact y_pure _ | skip
  all_goals
    rw [Run.spill]
    repeat' first
      | with_reducible first
        | exact y_view hf ..
        | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
        | apply y_ite | apply y_elim | apply y_mapM | apply y_all
      | ((with_reducible refine y_H _ ?_); first | exact hf _ trivial | exact hn _ trivial | exact trivial)
      | intro _ | dsimp only | split
theorem calm_install (q : Party G) (P : Public G) (l : List (PieceSet G × Key)) : Calm d c (Still.install q P l) := by
  refine calm_bind (y_tested hf P l) fun _ => ?_
  dsimp only; split
  exacts [calm_map _ (y_load hf ..), trivial]
end

def NoMend : Ora T → Prop | .h (.mend ..) => False | _ => True
theorem noMend_of_free {z : Ora T} (h : Free z) : NoMend z := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | trivial | exact h.elim
section
variable (hn : ∀ z, NoMend z → c z)
include hn
theorem free_of (z : Ora T) (h : Free z) : c z := hn z (noMend_of_free h)
theorem y_hostSign (k : Key) (s : String) (m : Dig) (r : Key) : CalmY d c (identitySign (G := G) k s m r) :=
  y_bind (y_H _ (hn _ trivial)) fun _ => y_bind (y_need _) fun _ => y_bind (y_test _) fun _ => y_pure _
theorem y_unbox (k : Key) (gid : Dig) (i : ℕ) (b : Box) : CalmY d c (unbox (G := G) k gid i b) :=
  y_bind (y_H _ (hn _ trivial)) fun _ => y_bind (y_H _ (hn _ trivial)) fun _ => y_bind (y_test _) fun _ => y_pure _
theorem y_recover (p : Description G) (k : Key) (i : Party G) (r : RecoveryData G) : CalmY d c (recover p k i r) :=
  y_bind (y_check (free_of hn) ..) fun _ => y_bind (y_unbox hn ..) fun _ => y_bind (y_load (free_of hn) ..) fun _ => y_pure _
theorem y_unboxed (p : Description G) (k : Key) (i : Party G) (r : RecoveryData G) : CalmY d c (unboxed p k i r) :=
  y_bind (y_check (free_of hn) ..) fun _ => y_unbox hn ..
theorem y_start (hd : d) (p : Description G) (k : Key) (i : Party G) : CalmY d c (start p k i) := by
  have hf := free_of hn
  unfold start
  repeat' first
    | with_reducible first
      | exact y_payload hf ..
      | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
      | apply y_ite | apply y_elim | apply y_mapM | apply y_all
    | ((with_reducible refine y_H _ ?_); first | exact hf _ trivial | exact hn _ trivial | exact trivial)
    | ((with_reducible refine y_lift ?_); first | exact calm_map _ (calm_call (hf _ trivial)) | exact ⟨hd, fun _ => trivial⟩)
    | intro _ | dsimp only | split
theorem y_away (k : Key) (a : Away G) : CalmY d c (a.answer k) := by
  have hf := free_of hn
  cases a
  all_goals
    unfold Away.answer
    repeat' first
      | with_reducible first
        | exact y_hostSign hn .. | exact y_root hf _ | exact y_trail hf _
        | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
        | apply y_ite | apply y_elim | apply y_mapM | apply y_all
      | ((with_reducible refine y_H _ ?_); first | exact hf _ trivial | exact hn _ trivial | exact trivial)
      | intro _ | dsimp only | split
theorem y_step (p : Description G) (k : Key) (i : Party G) (a : Run G) (r : Reply G) : CalmY d c (a.step p k i r) := by
  have hf := free_of hn
  cases a <;> cases r <;> first | exact y_failure | skip
  all_goals
    rw [Run.step]
    repeat' first
      | with_reducible first
        | exact y_hostSign hn .. | exact y_view hf .. | exact y_payload hf .. | exact y_piece hf .. | exact y_seedId hf .. | exact y_expand hf _ | exact y_load hf .. | exact y_unbox hn ..
        | exact y_pure _ | exact y_failure | exact y_test _ | exact y_need _ | apply y_bind | apply y_map | apply y_discard
        | apply y_ite | apply y_elim | apply y_mapM | apply y_all
      | ((with_reducible refine y_H _ ?_); first | exact hf _ trivial | exact hn _ trivial | exact trivial)
      | intro _ | dsimp only | split
end
end Rime.Estimates.Repair.Moves.Seed.Open
