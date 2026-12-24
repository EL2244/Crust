import Spec.ManyKeys
import Sylvanite.Spec.Lemmas.Math.Oracle.Basic
/-! The verifier as a function of the oracles' table. -/
open Sylvanite Classical
noncomputable section
namespace Upgrade.ManyKeys.Scheme
variable {V : Type} {S : Scheme V} (H : ∀ i : S.In, S.Out i)

section
variable {Q α β : Type} {R : Q → Type}
/-- Against `H`, the program returns `a`. -/
def Ret (H : ∀ q : Q, R q) (c : Comp Q R α) (a : α) : Prop := c.eval H = PMF.pure a

theorem Ret.pure (H : ∀ q : Q, R q) (a : α) : Ret H (pure a) a := rfl
theorem Ret.ask (H : ∀ q : Q, R q) (q : Q) : Ret H (Comp.ask q) (H q) := rfl
theorem Ret.bind {H : ∀ q : Q, R q} {c : Comp Q R α} {f : α → Comp Q R β} {a b}
    (h : Ret H c a) (k : Ret H (f a) b) : Ret H (c >>= f) b := by
  unfold Ret at *
  rw [Comp.eval_bind, h, PMF.pure_bind, k]
theorem Ret.bindO {H : ∀ q : Q, R q} {c : OptionT (Comp Q R) α} {f : α → OptionT (Comp Q R) β} {a : Option α}
    {g : α → Option β} (h : Ret H c.run a) (k : ∀ x, Ret H (f x).run (g x)) : Ret H (c >>= f).run (a.bind g) :=
  Ret.bind h (by cases a; exacts [rfl, k _])
theorem Ret.lift {H : ∀ q : Q, R q} {c : Comp Q R α} {a} (h : Ret H c a) :
    Ret H (OptionT.lift c).run (some a) := Ret.bind h rfl

theorem ret_each {H : ∀ q : Q, R q} : ∀ {n} {f : Fin n → Comp Q R α} {a : Fin n → α},
    (∀ i, Ret H (f i) (a i)) → Ret H (each f) a
  | 0, _, _, _ => by unfold each; convert Ret.pure H _ using 1
  | _ + 1, _, a, h => (h 0).bind <| (ret_each fun i => h i.succ).bind <| by
    convert Ret.pure H _ using 1; exact (Fin.cons_self_tail a).symm
end

def evalP (v : S.Pos → V) : S.P → V
  | .given p => v p
  | .hash t k => H (.hash t fun i => evalP v (k i))

theorem ret_eval (v) : ∀ pl : S.P, Ret H (eval v pl) (evalP H v pl)
  | .given _ => rfl
  | .hash _ k => (ret_each fun i => ret_eval v (k i)).bind rfl

variable [Inhabited V]

def place (ord : List S.Pos) (x : List V) (p : S.Pos) : V := ((ord.zip x).lookup p).getD default
def rootP (pl : S.P) (ord : List S.Pos) (pad x : List V) : Option V :=
  if x = ord.map (place ord x) ++ pad then some (evalP H (place ord x) pl) else none
def digitsP (k : S.KL ⊕ S.KF) (x : V ⊕ S.DF) : Option (Fin S.counters) → Option V
  | some c => if Grinds k ∧ c < S.cap k then if S.accept k (H (.ctr k x c)) then some (H (.ctr k x c)) else none else none
  | none => if Grinds k then none else x.getLeft?
def layerP (k : S.KL ⊕ S.KF) (x : V ⊕ S.DF) (l : S.Layer) : Option V :=
  (digitsP H k x l.1).bind fun y => rootP H (plan k y) (order k y) [] l.2
def layersP : List S.KL → V → List S.Layer → Option V
  | [], x, [] => some x
  | k :: ks, x, l :: ls => (layerP H (.inl k) (.inl x) l).bind fun y => layersP ks y ls
  | _, _, _ => none
def verifyP (pk : V × V) (m : S.Msg) : S.Sig → Bool
  | .stateless r opened ls =>
    let d := H (.hashL r (S.bind .hashL pk m))
    (if S.allowed d then (rootP H (S.few d) (S.opens d) (S.pad d) opened).bind fun y => layersP H (S.route d) y ls
      else none) = some pk.1
  | .stateful p r l => layerP H (.inr p) (.inr (H (.hashF r p (S.bind .hashF pk m)))) l = some pk.2

theorem ret_root (pl ord pad x) : Ret H (root pl ord pad x).run (rootP H pl ord pad x) := by
  unfold root rootP place
  dsimp only
  split_ifs
  exacts [(ret_eval H _ _).lift, rfl]
omit [Inhabited V] in
theorem ret_digits (k x c) : Ret H (digits k x c).run (digitsP H k x c) := by
  rcases c with _ | c <;> simp only [digits, digitsP]
  · split_ifs <;> rfl
  by_cases g : Grinds k ∧ c < S.cap k <;> simp only [g, and_self, ite_true, ite_false]
  swap; rfl
  refine Ret.bindO (g := fun y => if S.accept k y then some y else none) (Ret.ask H (.ctr k x c)).lift fun y => ?_
  split_ifs <;> rfl
theorem ret_layer (k x l) : Ret H (layer k x l).run (layerP H k x l) :=
  (ret_digits H k x l.1).bindO fun _ => ret_root H _ _ _ _
theorem ret_layers : ∀ ks x ls, Ret H (layers ks x ls).run (layersP H ks x ls)
  | [], _, [] | [], _, _ :: _ | _ :: _, _, [] => rfl
  | _ :: ks, _, _ :: ls => (ret_layer H _ _ _).bindO fun y => ret_layers ks y ls
theorem ret_verify (pk m) : ∀ σ, Ret H (verify pk m σ) (verifyP H pk m σ)
  | .stateless r o ls => (Ret.ask H _).bind <| Ret.bind (by
      split_ifs
      exacts [(ret_root H _ _ _ _).bindO fun y => ret_layers H _ y ls, rfl]) rfl
  | .stateful .. => (Ret.ask H _).bind <| (ret_layer H _ _ _).bind rfl

end Upgrade.ManyKeys.Scheme
