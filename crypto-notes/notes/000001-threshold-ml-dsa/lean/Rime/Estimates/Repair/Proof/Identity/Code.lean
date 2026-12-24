import Rime.Estimates.Repair.Proof.KeyGeneration.ShellSpec
import Rime.Estimates.Repair.Proof.Via
import Rime.Proof.Identity.Code
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Still.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Still.Keygen Rime.Estimates.Repair.Still.Keygen.Shell
open Rime.Identity (Todo asks_mono)
variable {G : Setting} {T : Signer G} {α β ι : Type}

abbrev Next (G : Setting) := Message G × Option (Run G)
def todo (p : Description G) (i : Party G) : Run G → Reply G → Y T (Todo G.W.identity (Next G) × Dig)
  | .one sigma rs mine, .one e => do
    let pid ← H (.description p)
    test (e i = mine ∧ ∀ j, (e j).deals.length = (above j).length)
    all (parties G) fun j => all ((above j).filter (sent j · = [])) fun k => do
      test ((e j).deal j k = some (← H (.dealDigest pid j k [])))
    let V₁ ← view pid 1 fun j => .one (e j)
    let m : SecondEntry G := ⟨(G.W.kem.gen (← H (.draw sigma V₁ .kem))).1, ← H (.dealDraw rs .coin)⟩
    pure (.sign "round" (← H (.round V₁ 2 (number i) (← H (.entry (.two m))))) V₁
      fun s => (.two (m, s), some (.two sigma rs V₁ e (m, s))), 0)
  | .four _ rs V₂ V₃ rho sid e₃ _ got mine, .four e => do
    let (V₄, P, gid, secret) ← reach p i rs V₂ V₃ rho sid e₃ got mine e
    let mac ← H (.mac 0 gid (number i) secret); let b : Box := (xorBytes secret (← H (.box 0 mac)).bytes, mac)
    discard (load P i (keys (← unbox 0 gid (number i) b))); test (b.1 ≠ secret)
    pure (.sign "certify" (← H (.certify gid (number i) b)) V₄ fun x => (.certification V₄ P (b, x), none), gid)
  | a, r => (fun x => (.done x, 0)) <$> a.step p 0 i r
def finish (sigma : Dig) : Todo G.W.identity β × Dig → Y T (Job G.W.identity β × Dig)
  | (.done b, g) => pure (.done b, g)
  | (.sign c m U k, g) => H (.draw sigma U .sig) >>= fun rnd => pure (.sign c m rnd k, g)
def _root_.Rime.Estimates.Repair.Run.sigma : Run G → Dig | .one s .. | .two s .. | .three s .. | .four s .. => s
def _root_.Rime.Estimates.Repair.Run.rename (s : Dig) : Run G → Run G
  | .one _ a b => .one s a b | .two _ a b c d => .two s a b c d | .three _ a b c d e f g h => .three s a b c d e f g h
  | .four _ a b c d e f g h j => .four s a b c d e f g h j
def _root_.Rime.Estimates.Repair.Run.round : Run G → ℕ | .one .. => 1 | .two .. => 2 | .three .. => 3 | .four .. => 4
theorem plan_todo (p : Description G) (i : Party G) (a : Run G) (r : Reply G) :
    plan (T := T) p i a r = todo p i a r >>= finish a.sigma := by
  have e (q : Y T (Next G)) (s : Dig) : (fun x => (Job.done x, (0 : Dig))) <$> q =
      ((fun x => (Todo.done x, (0 : Dig))) <$> q) >>= finish s := by
    simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, pure_bind, finish]
  cases a <;> cases r <;> first
    | exact e _ _
    | (simp only [plan, todo, finish, Run.sigma, LawfulMonad.bind_assoc, pure_bind]; try rfl)
def opened (i : Party G) (pid sigma : Dig) : Y T (Message G × Run G) := do
  let rs ← H (.draw sigma pid .role)
  let e : FirstEntry := ⟨← H (.draw sigma pid .nonce), ← H (.coin pid i (← H (.dealDraw rs .coin))),
    ← (above i).mapM fun j => do H (.dealDigest pid i j (← dealSeeds rs i j))⟩
  pure (.one e, .one sigma rs e)

def Tame : Ora T → Prop | .h (.run ..) | .h (.draw ..) => False | _ => True
def Near' (sigma : Dig) : Ora T → Prop | .h (.run ..) | .h (.draw _ _ .sig) => False | .h (.draw s ..) => s = sigma | _ => True
def On (c : Ora T → Prop) (p : Y T α) : Prop := Rime.Keygen.Asks c p.run
section
variable {c : Ora T → Prop}
theorem on_pure (a : α) : On c (pure a) := trivial
theorem on_failure : On c (failure : Y T α) := trivial
theorem on_test (p : Prop) : On c (test p) := by unfold test; split_ifs <;> trivial
theorem on_need (o : Option α) : On c (need o) := trivial
theorem on_H {x : Point G} (h : c (.h x)) : On c (H x) := ⟨h, fun _ => trivial⟩
theorem on_bind {p : Y T α} {f : α → Y T β} (h : On c p) (h' : ∀ a, On c (f a)) : On c (p >>= f) :=
  Rime.Keygen.asks_bind (p := p.run) h fun | some a => h' a | none => trivial
theorem on_map {p : Y T α} (f : α → β) (h : On c p) : On c (f <$> p) := on_bind h fun _ => trivial
theorem on_discard {p : Y T α} (h : On c p) : On c (discard p) := on_map _ h
theorem on_ite {p p' : Y T α} {b : Prop} {d : Decidable b} (h : On c p) (h' : On c p') : On c (@ite _ b d p p') := by
  split_ifs <;> assumption
theorem on_elim {o : Option ι} {p : Y T α} {f : ι → Y T α} (h : On c p) (h' : ∀ a, On c (f a)) : On c (o.elim p f) := by
  cases o
  exacts [h, h' _]
theorem on_mapM {l : List ι} {f : ι → Y T α} (h : ∀ i, On c (f i)) : On c (l.mapM f) := by
  induction l with
  | nil => exact on_pure _
  | cons i l ih => rw [List.mapM_cons]; exact on_bind (h i) fun _ => on_bind ih fun _ => on_pure _
theorem on_all {l : List ι} {f : ι → Y T Unit} (h : ∀ i, On c (f i)) : On c (all l f) := by
  induction l with
  | nil => exact on_pure _
  | cons i l ih => exact on_bind (h i) fun _ => ih
theorem On.mono {c' : Ora T → Prop} {p : Y T α} (h : On c p) (e : ∀ z, c z → c' z) : On c' p := asks_mono h e
end
theorem Tame.near {z : Ora T} (s : Dig) (h : Tame z) : Near' s z := by
  rcases z with x | _ | _ | _ <;> (try cases x) <;> first | exact h.elim | trivial
theorem tame_expand (x : Key) : On (T := T) Tame (expandA x) := ⟨trivial, fun _ => trivial⟩
attribute [local irreducible] gaussianSample
theorem tame_tries (key : Key) (sid : Dig) (C : PieceSet G) (l : List (Fin 64)) : On (T := T) Tame (pieceTries key sid C l) := by
  induction l with
  | nil => rw [pieceTries]; exact on_failure
  | cons r l ih => rw [pieceTries]; exact on_bind (on_H trivial) fun _ => on_bind (on_need _) fun _ => on_ite (on_pure _) ih
theorem tame_piece (x : Key) (sid : Dig) (C : PieceSet G) : On (T := T) Tame (piece x sid C) :=
  on_bind (p := H (.pieceKey x sid C)) (on_H trivial) fun _ => tame_tries ..
theorem tame_seedId (x : Key) (sid : Dig) (C : PieceSet G) : On Tame (seedId (T := T) x sid C) := on_map _ (on_H trivial)
theorem tame_label {x : T.P} (f : T.A x → α) : On Tame (OptionT.lift (f <$> call (Ora.s x)) : Y T α) := ⟨trivial, fun _ => trivial⟩
theorem tame_payload (rs : Dig) (i j : Party G) : On Tame (dealSeeds (T := T) rs i j) := on_mapM fun _ => on_H trivial
theorem tame_view (V : Dig) (m : ℕ) (e : Party G → Entry G) : On Tame (view (T := T) V m e) :=
  on_bind (on_mapM fun _ => on_H trivial) fun _ => on_H trivial
theorem tame_unbox (k : Key) (gid : Dig) (i : ℕ) (b : Box) : On Tame (unbox (T := T) k gid i b) :=
  on_bind (on_H trivial) fun _ => on_bind (on_H trivial) fun _ => on_bind (on_test _) fun _ => on_pure _
theorem tame_load (P : Public G) (i : Party G) (x : List Key) : On Tame (load (T := T) P i x) := by
  simp only [load, noise_answer]
  repeat' first
    | with_reducible first
      | exact tame_label _ | exact tame_piece .. | exact tame_seedId .. | exact on_pure _ | exact on_failure | exact on_test _ | exact on_need _
      | exact tame_expand _ | apply on_bind | apply on_map | apply on_discard | apply on_ite | apply on_elim | apply on_mapM | apply on_all
    | ((with_reducible refine on_H ?_); trivial)
    | intro _ | dsimp only | split
theorem tame_install (q : Party G) (P : Public G) (l : List (PieceSet G × Key)) : Rime.Keygen.Asks Tame (install (T := T) q P l) := by
  refine Rime.Keygen.asks_bind (p := (tested P l).run) (on_mapM fun _ => on_bind (tame_seedId ..) fun _ => on_pure _) fun o => ?_
  dsimp only; split
  exacts [Rime.Keygen.asks_bind (tame_load ..) fun _ => trivial, trivial]
theorem tame_check (p : Description G) (r : RecoveryData G) : On Tame (check (T := T) p r) := by
  unfold check
  repeat' first
    | with_reducible first
      | exact on_pure _ | exact on_test _ | exact tame_expand _ | apply on_bind | apply on_all
    | ((with_reducible refine on_H ?_); trivial)
    | intro _ | dsimp only | split
theorem tame_recover (p : Description G) (k : Key) (i : Party G) (r : RecoveryData G) : On Tame (recover (T := T) p k i r) :=
  on_bind (tame_check ..) fun _ => on_bind (tame_unbox ..) fun _ => on_bind (tame_load ..) fun _ => on_pure _
theorem tame_unboxed (p : Description G) (k : Key) (i : Party G) (r : RecoveryData G) : On Tame (unboxed (T := T) p k i r) :=
  on_bind (tame_check ..) fun _ => tame_unbox ..
theorem tame_certs (p : Description G) (r : RecoveryData G) : On Tame (seals (T := T) p r) := by
  unfold seals
  repeat' first
    | with_reducible first | exact on_pure _ | apply on_bind | apply on_mapM
    | ((with_reducible refine on_H ?_); trivial)
    | intro _ | dsimp only
theorem tame_brought (s : State T) (x : Call T) : On Tame (brought s x) := by
  have root (z : Root G) : On (T := T) Tame z.value := by cases z <;> exact on_H trivial
  unfold brought
  split
  · split
    · exact on_mapM fun _ => on_bind (on_H trivial) fun _ => on_bind (on_H trivial) fun _ => on_pure _
    · exact on_pure _
  · exact on_elim (on_pure _) fun _ => tame_certs ..
  · exact on_elim (on_pure _) fun _ => tame_certs ..
  · split
    · exact on_bind (root _) fun _ => on_bind (on_H trivial) fun _ => on_bind (on_H trivial) fun _ => on_pure _
    · exact on_pure _
  · exact on_pure _
theorem tame_reach (p : Description G) (i : Party G) (rs V₂ V₃ rho sid e₃ got mine e) :
    On Tame (reach (T := T) p i rs V₂ V₃ rho sid e₃ got mine e) := by
  unfold reach
  repeat' first
    | with_reducible first
      | exact tame_view .. | exact on_pure _ | exact on_failure | exact on_test _ | apply on_bind | apply on_ite | apply on_elim
      | apply on_mapM
    | ((with_reducible refine on_H ?_); trivial)
    | intro _ | dsimp only | split
theorem On.near {s : Dig} {q : Y T α} (h : On Tame q) : On (Near' s) q := h.mono fun _ => Tame.near _
variable {p : Description G} {i : Party G}
theorem near_one {s rs mine e} : On (Near' s) (todo (T := T) p i (.one s rs mine) (.one e)) := by
  rw [todo]
  repeat' first
    | with_reducible first
      | exact on_pure _ | exact on_test _ | apply on_bind | apply on_mapM | apply on_all | apply on_ite | apply on_discard
      | apply on_map | exact (tame_piece ..).near | exact (tame_seedId ..).near | exact (tame_payload ..).near | exact (tame_view ..).near
      | exact (tame_unbox ..).near | exact (tame_load ..).near | exact (tame_reach ..).near | exact (tame_expand _).near
    | ((with_reducible refine on_H ?_); first | exact trivial | exact rfl)
    | intro _ | dsimp only
theorem near_two {s rs V₁ e₁ mine e} : On (Near' s) (Run.step (T := T) p 0 i (.two s rs V₁ e₁ mine) (.two e)) := by
  rw [Run.step]
  repeat' first
    | with_reducible first
      | exact on_pure _ | exact on_test _ | apply on_bind | apply on_mapM | apply on_all | apply on_ite | apply on_discard
      | apply on_map | exact (tame_piece ..).near | exact (tame_seedId ..).near | exact (tame_payload ..).near | exact (tame_view ..).near
      | exact (tame_unbox ..).near | exact (tame_load ..).near | exact (tame_reach ..).near | exact (tame_expand _).near
    | ((with_reducible refine on_H ?_); first | exact trivial | exact rfl)
    | intro _ | dsimp only
theorem near_three {s rs V₁ V₂ e₁ rho sid k mine e z} :
    On (Near' s) (Run.step (T := T) p 0 i (.three s rs V₁ V₂ e₁ rho sid k mine) (.three e z)) := by
  rw [Run.step]
  repeat' first
    | with_reducible first
      | exact on_pure _ | exact on_test _ | apply on_bind | apply on_mapM | apply on_all | apply on_ite | apply on_discard
      | apply on_map | exact (tame_piece ..).near | exact (tame_seedId ..).near | exact (tame_payload ..).near | exact (tame_view ..).near
      | exact (tame_unbox ..).near | exact (tame_load ..).near | exact (tame_reach ..).near | exact (tame_expand _).near
    | ((with_reducible refine on_H ?_); first | exact trivial | exact rfl)
    | intro _ | dsimp only
theorem near_four {s s' rs V₂ V₃ rho sid e₃ k got mine e} :
    On (Near' s) (todo (T := T) p i (.four s' rs V₂ V₃ rho sid e₃ k got mine) (.four e)) := by
  rw [todo]
  repeat' first
    | with_reducible first
      | exact on_pure _ | exact on_test _ | apply on_bind | apply on_mapM | apply on_all | apply on_ite | apply on_discard
      | apply on_map | exact (tame_piece ..).near | exact (tame_seedId ..).near | exact (tame_payload ..).near | exact (tame_view ..).near
      | exact (tame_unbox ..).near | exact (tame_load ..).near | exact (tame_reach ..).near | exact (tame_expand _).near
    | ((with_reducible refine on_H ?_); first | exact trivial | exact rfl)
    | intro _ | dsimp only
theorem tame_root (z : Root G) : On Tame (z.value (T := T)) := by cases z <;> exact on_H trivial
theorem tame_trail (z : Trail G) : On Tame (z.value (T := T)) := by
  cases z
  · exact tame_root _
  · exact on_bind (tame_root _) fun _ => on_H trivial
  · exact on_bind (on_H trivial) fun _ => on_H trivial
theorem tame_planAway (vk : Option G.W.identity.VK) (x : Away G) (h : ∀ z r, x ≠ .run z r) : On Tame (planAway (T := T) vk x) := by
  cases x with
  | run z r => exact (h z r rfl).elim
  | round V k j e rnd => exact on_bind (tame_trail V) fun _ => on_bind (on_H trivial) fun _ => on_pure _
  | certify z V pub j secret tail rnd =>
    exact on_bind (tame_root z) fun _ => on_bind (on_H trivial) fun _ => on_bind (on_H trivial) fun _ => on_bind (on_H trivial)
      fun _ => on_bind (on_H trivial) fun _ => on_pure _
  | reopen z V pub j b s =>
    exact on_bind (tame_root z) fun _ => on_bind (on_H trivial) fun _ => on_bind (on_H trivial) fun _ => on_bind (on_test _)
      fun _ => on_map _ (on_H trivial)
  | ack gid rnd => exact on_pure _
theorem near_todo (p : Description G) (i : Party G) (a : Run G) (r : Reply G) : On (Near' a.sigma) (todo (T := T) p i a r) := by
  cases a <;> cases r
  case one.one => exact near_one
  case two.two => exact on_map _ near_two
  case three.three => exact on_map _ near_three
  case four.four => exact near_four
  all_goals exact on_map _ on_failure
theorem near_spill (i : Party G) (a : Run G) (r : Reply G) : On (Near' a.sigma) (a.spill (T := T) i r) := by
  have t {γ} {q : Y T γ} (h : On Tame q) : On (Near' a.sigma) q := h.mono fun _ => Tame.near _
  cases a <;> cases r <;> first | exact on_pure _ | skip
  all_goals
    rw [Run.spill]
    repeat' first
      | with_reducible first | exact t (tame_view ..) | exact on_pure _ | apply on_bind | apply on_mapM
      | ((with_reducible refine on_H ?_); first | trivial | rfl)
      | intro _ | dsimp only
theorem near_opened (i : Party G) (pid s : Dig) : On (Near' s) (opened (T := T) i pid s) := by
  have t {γ} {q : Y T γ} (h : On Tame q) : On (Near' s) q := h.mono fun _ => Tame.near _
  unfold opened
  repeat' first
    | with_reducible first | exact t (tame_payload ..) | exact on_pure _ | apply on_bind | apply on_mapM
    | ((with_reducible refine on_H ?_); first | trivial | rfl)
    | intro _ | dsimp only
end Rime.Estimates.Repair.Still.Identity
