import Rime.Estimates.Repair.Proof.KeyGeneration.Box
import Rime.Estimates.Repair.Proof.KeyGeneration.NameTool
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Opening
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type}
def Marked : Ora T ⊕ Cell G → Bool | .inl (.h (.image ..)) | .inr (.pad ..) => true | _ => false
abbrev Route (T : Signer G) := (z : Ora T ⊕ Cell G) → Low T (Below T z)
def Rt (r : Route T) (o o' : Act T α) : Prop := o.run.via r = o'.run
variable {r : Route T}
theorem rt_pure (a : α) : Rt r (pure a) (pure a) := rfl
theorem rt_fail : Rt r (failure : Act T α) failure := rfl
theorem rt_got (x : Option α) : Rt r (got x) (got x) := rfl
theorem rt_must (b : Prop) : Rt r (must b) (must b) := by unfold must; split_ifs <;> rfl
theorem rt_bind {o o' : Act T α} {f f' : α → Act T β} (h : Rt r o o') (h' : ∀ a, Rt r (f a) (f' a)) : Rt r (o >>= f) (o' >>= f') := by
  refine (Hop.via_bind r o.run _).trans ?_
  rw [show o.run.via r = o'.run from h]
  refine congrArg (o'.run >>= ·) (funext fun a => ?_)
  cases a with
  | none => rfl
  | some a => exact h' a
theorem rt_map {o o' : Act T α} {f : α → β} (h : Rt r o o') : Rt r (f <$> o) (f <$> o') := rt_bind h fun _ => rt_pure _
theorem rt_discard {o o' : Act T α} (h : Rt r o o') : Rt r (discard o) (discard o') := rt_map h
theorem rt_up {p p' : Low T α} (h : p.via r = p') : Rt r (up p) (up p') := (Hop.via_bind r p _).trans (by rw [h]; rfl)
theorem rt_ite {b : Prop} [Decidable b] {o o' q q' : Act T α} (h : Rt r o o') (h' : Rt r q q') :
    Rt r (if b then o else q) (if b then o' else q') := by split_ifs; exacts [h, h']
theorem rt_mapM {l : List ι} {f f' : ι → Act T α} (h : ∀ i, Rt r (f i) (f' i)) : Rt r (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact rt_pure _
  | cons a l ih => rw [List.mapM_cons, List.mapM_cons]; exact rt_bind (h a) fun _ => rt_bind ih fun _ => rt_pure _
theorem via_each {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} {r : (z : Z) → Prog Z' V' (V z)} {n : ℕ} {f : Fin n → Prog Z V α}
    {f' : Fin n → Prog Z' V' α} (h : ∀ i, (f i).via r = f' i) : (each n f).via r = each n f' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (Hop.via_bind ..).trans ?_
    rw [h 0]
    refine congrArg (f' 0 >>= ·) (funext fun a => (Hop.via_bind ..).trans ?_)
    rw [ih fun i => h i.succ]; rfl
theorem via_ite {b : Prop} [Decidable b] {p p' q q' : Low T α} (h : p.via r = p') (h' : q.via r = q') :
    (if b then p else q).via r = if b then p' else q' := by split_ifs; exacts [h, h']
theorem via_then {p p' : Low T α} {f f' : α → Low T β} (h : p.via r = p') (h' : ∀ a, (f a).via r = f' a) :
    (p >>= f).via r = p' >>= f' := (Hop.via_bind ..).trans (by rw [h, funext h'])
theorem via_over {p p' : Low T α} {f : α → β} (h : p.via r = p') : (f <$> p).via r = f <$> p' := (Hop.via_map ..).trans (by rw [h])
structure Keeps (r : Route T) (lv : ℕ) : Prop where
  plain : ∀ z, Marked z = false → r z = call z
  image : ∀ V j x, r (.inl (.h (.image V j x))) = readImage lv V j x
variable {lv : ℕ} (k : Keeps r lv)
include k
theorem Keeps.base {z : Ora T} (h : Marked (.inl z : Ora T ⊕ Cell G) = false) : (Keygen.base z).via r = Keygen.base z :=
  (via_call r _).trans (k.plain _ h)
theorem Keeps.cell {c : Cell G} (h : Marked (.inr c : Ora T ⊕ Cell G) = false) : (Keygen.cell (T := T) c).via r = Keygen.cell c :=
  (via_call r _).trans (k.plain _ h)
theorem Keeps.readImage (V j x) : (Keygen.readImage (T := T) 11 V j x).via r = Keygen.readImage lv V j x := (via_call r _).trans (k.image ..)
omit k
theorem via_draw (q : PMF α) : (sample q : Low T α).via r = sample q := rfl
variable (C' : PieceSet G) (ld : Party G) (s : Box' T) (e : lv = 11 ∨ lv = 12)
include k e
theorem rt_read (x : Point G) : (read ld 11 s x).via r = read ld lv s x := by
  rcases e with rfl | rfl <;> cases x <;> simp only [read, readHid, Stem.plain, Nat.reduceLeDiff, true_and]
  all_goals repeat' first
    | with_reducible exact rt_pure _ | with_reducible exact rt_fail | with_reducible exact rt_got _ | with_reducible exact rt_must _
    | with_reducible exact Hop.via_pure _ _ | with_reducible exact via_draw _ | with_reducible assumption
    | with_reducible exact Keeps.readImage k _ _ _
    | intro _ | with_reducible apply rt_discard | with_reducible apply rt_map | with_reducible apply rt_bind
    | with_reducible apply rt_up | with_reducible apply rt_ite | with_reducible apply rt_mapM | with_reducible apply via_each
    | with_reducible apply via_ite | with_reducible apply via_over | with_reducible apply via_then | split
    | exact k.base rfl | exact k.cell rfl
theorem rt_ask (z : Ora T) : (ask ld 11 s z).via r = ask ld lv s z := by
  have h := rt_read k ld s e
  rcases e with rfl | rfl <;> cases z <;> simp only [ask, Nat.reduceLeDiff, true_and]
  all_goals repeat' first
    | with_reducible exact rt_pure _ | with_reducible exact rt_fail | with_reducible exact rt_got _ | with_reducible exact rt_must _
    | with_reducible exact Hop.via_pure _ _ | with_reducible exact via_draw _ | with_reducible assumption | with_reducible exact h _
    | with_reducible exact Keeps.readImage k _ _ _
    | intro _ | with_reducible apply rt_discard | with_reducible apply rt_map | with_reducible apply rt_bind
    | with_reducible apply rt_up | with_reducible apply rt_ite | with_reducible apply rt_mapM | with_reducible apply via_each
    | with_reducible apply via_ite | with_reducible apply via_over | with_reducible apply via_then | split
    | exact k.base rfl | exact k.cell rfl
theorem rt_serves (i kk) (y : Ask G T.P) : (serves C' 11 s i kk y).via r = serves C' lv s i kk y := by
  have a (u) : Rt r (ownF C' 11 s i u) (ownF C' lv s i u) := by
    rcases e with rfl | rfl <;> simp only [ownF, starOf, Nat.reduceLeDiff, if_true]
    all_goals repeat' first
    | with_reducible exact rt_pure _ | with_reducible exact rt_fail | with_reducible exact rt_got _ | with_reducible exact rt_must _
    | with_reducible exact Hop.via_pure _ _ | with_reducible exact via_draw _ | with_reducible assumption
    | with_reducible exact Keeps.readImage k _ _ _
    | intro _ | with_reducible apply rt_discard | with_reducible apply rt_map | with_reducible apply rt_bind
    | with_reducible apply rt_up | with_reducible apply rt_ite | with_reducible apply rt_mapM | with_reducible apply via_each
    | with_reducible apply via_ite | with_reducible apply via_over | with_reducible apply via_then | split
    | exact k.base rfl | exact k.cell rfl
  have b (i j u) : Rt r (bothF C' 11 s i j u) (bothF C' lv s i j u) := by
    rcases e with rfl | rfl <;> simp only [bothF, starOf, Nat.reduceLeDiff, if_true]
    all_goals repeat' first
    | with_reducible exact rt_pure _ | with_reducible exact rt_fail | with_reducible exact rt_got _ | with_reducible exact rt_must _
    | with_reducible exact Hop.via_pure _ _ | with_reducible exact via_draw _ | with_reducible assumption
    | with_reducible exact Keeps.readImage k _ _ _
    | intro _ | with_reducible apply rt_discard | with_reducible apply rt_map | with_reducible apply rt_bind
    | with_reducible apply rt_up | with_reducible apply rt_ite | with_reducible apply rt_mapM | with_reducible apply via_each
    | with_reducible apply via_ite | with_reducible apply via_over | with_reducible apply via_then | split
    | exact k.base rfl | exact k.cell rfl
  cases y <;> simp only [serves]
  · exact k.base rfl
  · exact k.base rfl
  · exact via_over (a _)
  · exact via_ite (via_over (b ..)) rfl
theorem rt_act (x : Op T) : Rt r (act C' ld 11 s x) (act C' ld lv s x) := by
  have h1 := rt_read k ld s e
  have h2 := rt_ask k ld s e
  have h3 {β : Type} (i kk) (p : Prog _ _ β) : (p.via (serves C' 11 s i kk)).via r = p.via (serves C' lv s i kk) :=
    (via_via ..).trans (congrArg (p.via ·) (funext (rt_serves k C' s e i kk)))
  rcases e with rfl | rfl <;> cases x <;>
    simp only [act, hash, drawOf, dealOf, starOf, kemOf, keyOf, hidAt, seedsOf, leadOf, settled, siOf, pairOf, ownF, bothF,
      Nat.reduceLeDiff, Nat.reduceLT, if_true, true_and, and_true]
  all_goals repeat' first
    | with_reducible exact rt_pure _ | with_reducible exact rt_fail | with_reducible exact rt_got _ | with_reducible exact rt_must _
    | with_reducible exact Hop.via_pure _ _ | with_reducible exact via_draw _ | with_reducible assumption | with_reducible exact h1 _ | with_reducible exact h2 _ | with_reducible exact h3 _ _ _
    | with_reducible exact Keeps.readImage k _ _ _
    | intro _ | with_reducible apply rt_discard | with_reducible apply rt_map | with_reducible apply rt_bind
    | with_reducible apply rt_up | with_reducible apply rt_ite | with_reducible apply rt_mapM | with_reducible apply via_each
    | with_reducible apply via_ite | with_reducible apply via_over | with_reducible apply via_then | split
    | exact k.base rfl | exact k.cell rfl
theorem rt_answer (x : Op T) : (answer C' ld 11 x s).via r = answer C' ld lv x s := by
  have h (x : Op T) : (refuse C' ld 11 s x).via r = refuse C' ld lv s x := via_ite rfl (via_over (rt_act k C' ld s e x))
  cases x
  · exact via_over (rt_ask k ld s e _)
  all_goals exact h _
end Rime.Estimates.Repair.Still.Keygen.Opening
