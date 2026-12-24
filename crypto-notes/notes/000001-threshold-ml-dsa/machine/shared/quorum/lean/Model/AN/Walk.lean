import Model.AN.Defs
/-! The maps of the proof, and the rules of the walk. -/
namespace E2E.AN
open MM Fields Classical Skel E2E E2E.RO E2E.AK E2E.AX
variable {K : Kem1} (Z : Seeds K)

def tQ : BQ K → BQ Z.kem
  | .hash x => .hash x | .ro c => .ro (tC Z c) | .ek p => .ek p | .hedge p => .hedge p | .derive h c => .derive h (tK Z c)
  | .enc a b c d e => .enc a b c d e | .encTo a b c d e => .encTo a b c d e | .dec p c => .dec p c | .pair a b c d e f g => .pair a b c d e f g
  | .eval h c => .eval h (tK Z c) | .check h c n t => .check h (tK Z c) n t | .vkey a b c d => .vkey a b c d
  | .seal a b c d e f => .seal a b c d e f | .sum a b => .sum a b | .mention y => .mention y | .tell h => .tell h
def bA : BA Z.kem → BA K
  | .y y => .y y | .big b => .big b | .ek e => .ek e | .ct c h => .ct c h | .h h => .h h | .bit b => .bit b | .bytes c => .bytes c
def tAns : RAns K → RAns Z.kem
  | .quiet => .quiet | .y y => .y y | .big b => .big b | .ek e => .ek e | .hello a b => .hello a b | .msg a b c => .msg a b c
  | .sealed a b c => .sealed a b c | .complaint j => .complaint j | .report a b c d => .report a b c d | .said l => .said l | .cut => .cut
def tP (P : RProc K) : RProc Z.kem := { P with }
def tW (s : RWorld K) : RWorld Z.kem := { s with procs := s.procs.map (tP Z) }
def tp {α : Type} : BP K α → BP Z.kem α
  | .ret x => .ret x
  | .ask q k => .ask (tQ Z q) fun a => tp (k (bA Z a))
  | .coin d k => .coin d fun b => tp (k b)
def tQA : BQA K → BQA Z.kem | .q x => .q (tQ Z x) | .adv c => .adv (tC Z c) | .corruption p => .corruption p
def bAA : BAA Z.kem → BAA K | .a x => .a (bA Z x) | .adv b h => .adv b h | .opened e x y => .opened e (Z.dk x) (x ++ y ++ y) | .halt => .halt
def tA {α : Type} : AP K α → AP Z.kem α
  | .ret x => .ret x
  | .ask q k => .ask (tQA Z q) fun a => tA (k (bAA Z a))
  | .coin d k => .coin d fun b => tA (k b)
/-- T' is T over the KEM with seeds, with the result mapped by f. -/
def Like {α β : Type} (f : α → β) (T : BP K α) (T' : BP Z.kem β) : Prop := T' = (tp Z T).map f
abbrev LikeR (T : RP K) (T' : RP Z.kem) : Prop := Like Z (fun r => (tAns Z r.1, tW Z r.2)) T T'
variable {Z} {α β γ δ : Type}
theorem bind_assoc {Q A : Type} (T : Prog Q A α) (f : α → Prog Q A β) (g : β → Prog Q A γ) : (T.bind f).bind g = T.bind fun x => (f x).bind g := by
  induction T with
  | ret x => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
theorem tp_bind (T : BP K α) (k : α → BP K β) : tp Z (T.bind k) = (tp Z T).bind fun x => tp Z (k x) := by
  induction T with
  | ret x => rfl
  | ask q g ih => exact congrArg _ (funext fun a => ih _)
  | coin d g ih => exact congrArg _ (funext ih)
theorem tp_map (T : BP K α) (f : α → β) : tp Z (T.map f) = (tp Z T).map f := tp_bind T _
theorem tp_fail : tp Z (Prog.fail : BP K α) = Prog.fail := congrArg _ (funext fun b => nomatch b)
theorem Like.ret {f : α → β} (x : α) : Like Z f (.ret x) (.ret (f x)) := rfl
theorem Like.fail {f : α → β} : Like Z f Prog.fail Prog.fail := congrArg _ (funext fun b => nomatch b)
/-- A first part with a result that is free of K. -/
theorem Like.bind {f : β → γ} {T : BP K α} {T'} {k k'} (h : tp Z T = T') (hk : ∀ x, Like Z f (k x) (k' x)) : Like Z f (T.bind k) (T'.bind k') := by
  subst h; unfold Like Prog.map; rw [tp_bind, bind_assoc]; exact congrArg _ (funext hk)
theorem Like.map {f : β → γ} {T : BP K α} {T'} {g : α → β} {g' : α → γ} (h : tp Z T = T') (e : ∀ x, g' x = f (g x)) : Like Z f (T.map g) (T'.map g') :=
  Like.bind h fun x => e x ▸ Like.ret _
theorem Like.ite {f : α → β} {c : Prop} {i i' : Decidable c} {a b a' b'} (h1 : c → Like Z f a a') (h2 : ¬ c → Like Z f b b') :
    Like Z f (@ite _ c i a b) (@ite _ c i' a' b') := by
  by_cases e : c
  · rw [if_pos e, if_pos e]; exact h1 e
  · rw [if_neg e, if_neg e]; exact h2 e
theorem tp_each {f : α → BP K β} {f'} (h : ∀ a, tp Z (f a) = f' a) (l : List α) : tp Z (each f l) = each f' l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [each, tp_bind, tp_map, h, ih]
theorem tp_getY (q) : tp Z (getY q) = getY (tQ Z q) := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_getBig (q) : tp Z (getBig q) = getBig (tQ Z q) := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_getH (q) : tp Z (getH q) = getH (tQ Z q) := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_getBit (q) : tp Z (getBit q) = getBit (tQ Z q) := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_getBytes (q) : tp Z (getBytes q) = getBytes (tQ Z q) := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_getEk (p) : tp Z (getEk p) = getEk (K := Z.kem) p := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_getCt (q) : tp Z (getCt q) = getCt (tQ Z q) := congrArg _ (funext fun a => by cases a <;> first | rfl | exact tp_fail)
theorem tp_hashP (c) : tp Z (hashP c) = hashP c := by rw [hashP, tp_map, tp_getBig]; rfl
theorem tp_liftB (T : Prog Bytes Y α) : tp Z (liftB T) = liftB T := by
  induction T with
  | ret x => rfl
  | ask x k ih => simp only [liftB, tp_bind, tp_getY, ih]; rfl
  | coin d k ih => exact congrArg _ (funext ih)
theorem tW_put (s : RWorld K) (h P) : tW Z (s.put h P) = (tW Z s).put h (tP Z P) := by simp only [tW, RWorld.put, List.map_set]
theorem bAns_tAns (a : RAns K) : bAns Z (tAns Z a) = a := by cases a <;> rfl
def StStep (Z : Seeds K) : Prop := ∀ U cap E np named s q, LikeR Z (rctrl U cap E np named s q) (rctrl U cap E np named (tW Z s) (tCmd Z q))
def StGame (Z : Seeds K) : Prop := ∀ U cap np named (pr : Setup → RWorld K → Prop) (pr' : Setup → RWorld Z.kem → Prop) (α : Type) (A : RAdvA K α)
  (fin : EndA K α) (fin' : EndA Z.kem α) E, (∀ U s, pr' U (tW Z s) ↔ pr U s) → (∀ o U s, fin' E o U (tW Z s) = tp Z (fin E o U s)) →
    tA Z (rprogA U cap np named pr A fin E) = rprogA U cap np named pr' (fun E => tR Z (A E)) fin' E

end E2E.AN
