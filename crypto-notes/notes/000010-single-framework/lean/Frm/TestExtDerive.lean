import Frm.TestProg
import Frm.KeyEcdsaSlots
import Frm.KeyPoolPre
import Frm.KeyPoolInst
import Frm.KeyMany
/-! Tests of derived keys, tweaks with a test, pools of keys and affine openings. -/
namespace Frm.Test.Derive
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Key

/-- The outputs of T with their weights, when H adds 1000 to its input. -/
def ev {α : Type} (T : Prog Int Int α) : List (α × Rat) := (T.out ⟨Unit, .pure (), fun _ x => .pure (x + 1000, ())⟩).atoms
/-- The key is 1 or 2, the public key its double, and the output lists key, input and H of the input. -/
def F : Alg Int Int Int (List Int) Int Int := ⟨unif [1, 2], (2 * ·), fun k m => .ask m fun y => .ret [k, m, y]⟩
/-- Slot a opens the key, record a, and then H of the input plus the public data. -/
def Γ : Prg Nat Int Int Nat Int Int Int Int where
  once := true
  G a := [0, a]
  W _ p := some (p.map Int.toNat)
  next a p m vs := match vs with
    | [] => .ret (some (· 0))
    | [_] => .ret (some (· a))
    | [_, _] => .ask m fun y => .ret (some fun _ => y + p.foldr (· + 10 * ·) 0)
    | _ => .ret none
  o0 := 0
/-- A tweak adds its triple to the key and itself to a slot, and passes if the derived public key is below 20. -/
def T : Tweak Int Int Int := ⟨(3 * ·), fun w p => p + 6 * w, fun w s => s + w, fun w p => p + 6 * w < 20⟩

/-- Algorithm and program act on the key plus the tweak, with the derived public key, and leave the other records alone. -/
theorem derive_values : ev ((related Int F T.τ).eval 1 (2, 8)) = [([7, 8, 1008], 1)] ∧
    ev (Std.trace (derive Int Γ T.τ T.dp) 2 [2, 5] (2, 8) (10 * · + 1) 4 []).prog = [([7, 21, 1008 + 14 + 50], 1)] := by
  decide +kernel

/-- A tweak that passes the test also maps the slot. One that fails gives no answer and opens nothing, and nothing opens without a public key. -/
theorem tweak_values : ev ((T.alg Int F).eval 1 (2, 8)) = [(some [7, 8, 1008], 1)] ∧ ev ((T.alg Int F).eval 1 (3, 8)) = [(none, 1)] ∧
    ev (Std.trace (T.prg Int Γ) 2 [2, 5] (2, 8) (10 * · + 1) 4 []).prog = [([7, 23, 1008 + 14 + 50], 1)] ∧
    ev (Std.trace (T.prg Int Γ) 2 [2, 5] (3, 8) (10 * · + 1) 4 []).prog = [([], 1)] ∧
    ev (Std.trace (T.prg Int Γ) 2 [] (2, 8) (10 * · + 1) 4 []).prog = [([], 1)] ∧
    ev (T.sim (fun (_ : Nat) p m (o : Int) => .ret (m :: o :: p)) 0 [2, 5] (2, 8) (some 4)) = [([8, 4, 14, 5], 1)] := by
  decide +kernel

/-- A tweak fits if those that pass keep the key in the support, the public key is the derived one, and slots move with the key. -/
theorem fits_sides :
    let F : Alg Int Int Int Int Int Int := ⟨unif [0, 1], id, fun _ _ => .ret 0⟩
    let T (p₀ d s : Int) : Tweak Int Int Int := ⟨id, fun w p => p + w + if w = 3 then d else 0,
      fun w x => if x < 0 ∨ 2 < x then 0 else x + 2 * w + if w = 3 then s else 0, fun w p => w == 0 || (w == 1 && p == p₀)⟩
    let D (k : Int) : Dist Int := .pure (2 * k)
    (T 0 0 0).Fits Int F D ∧ ¬ (T 1 0 0).Fits Int F D ∧ ¬ (T 0 1 0).Fits Int F D ∧ ¬ (T 0 0 1).Fits Int F D := by
  have s : ∀ k : Int, (unif [0, 1]).Supp k ↔ k = 0 ∨ k = 1 := fun k =>
    ⟨fun ⟨_, m, _⟩ => by simp [unif] at m; omega, fun h => ⟨1 / 2, by rcases h with rfl | rfl <;> decide +kernel, by decide +kernel⟩⟩
  refine ⟨⟨fun k w h e => (s _).2 ?_, fun k w => by simp, fun k w h G => ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := (s k).1 h; simp at e; show k + w = 0 ∨ k + w = 1; omega
  · rcases (s k).1 h with rfl | rfl <;> simp <;> exact congrArg G (show 2 * (_ + w) = _ by omega)
  · exact absurd ((s _).1 (h.supp 1 1 ((s _).2 (.inr rfl)) rfl)) (by decide)
  · cases h.pub 1 3
  · exact absurd (h.slot 1 3 ((s _).2 (.inr rfl)) fun x => ind (x == 8)) (by decide +kernel)

/-- In a pool each listed index has a key of its own, the input names the key in use, and slots are common to all keys. -/
theorem pool_values :
    (∀ G : List Int → Rat, (many F 9 [0, 2]).gen.E (fun k => G [k 0, k 1, k 2]) = F.gen.E fun a => F.gen.E fun b => G [a, 9, b]) ∧
    (many F 9 [0, 2]).pub (· + 1) 2 = 6 ∧ ev ((many F 9 [0, 2]).eval (· + 1) (2, 8)) = [([3, 8, 1008], 1)] ∧
    (pool Γ 1).W 0 [(· + 1), (· + 2)] = some [2, 3] ∧
    ev (Std.trace (pool Γ 1) 2 [(· + 1), (· + 2)] (3, 8) (fun g j => 10 * g + j) 4 []).prog = [([3, 23, 1008 + 4 + 50], 1)] ∧
    ev (poolSim (fun (_ : Nat) p m (o : Int) => .ret (m :: o :: p)) 0 [(· + 1), (· + 2)] (3, 8) 4) = [([8, 4, 4, 5], 1)] ∧
    let P : Pre.Two Int Int Int Int (List Int) Int Int :=
      { gen := F.gen, pub := F.pub, pre := fun _ => .zero, fin := fun k p x m => .ret [k, p, x, m] }
    (∀ G : List Int → Rat, (manyPre P (.pure (5, 6)) 9 [2]).gen.E (fun k => G [k 1, k 2]) = F.gen.E fun a => G [9, a]) ∧
    (((manyPre P (.pure (5, 6)) 9 [2]).pre id).map fun z => (z.1, z.2 0, z.2 1)).atoms = [((5, 6, 6), 1)] ∧
    ev ((manyPre P (.pure (5, 6)) 9 [2]).fin (· + 1) 5 (· + 2) (3, 8)) = [([4, 5, 5, 8], 1)] := by
  refine ⟨fun G => by simp [many, prodF, setAt], rfl, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    fun G => by simp [manyPre, prodF, setAt], by decide +kernel, by decide +kernel⟩

/-- The source of a pool holds all keys in record 0 and one value for all keys in a slot. -/
theorem pool_src : Says (poolSrc F 9 ([] : List Bool) (.pure 7) (·.length) 1)
    [adv (.give 3) (.inr true), hon (3, 0) (some (fun _ => 18, fun _ => 9)),
     adv (.new 1 [3]) (.inr false), adv (.new 0 [3]) (.inr true), adv (.hand 0 3) (.inr true), hon (3, 1) (some (fun _ => 1, fun _ => 7))] := by
  steps [poolSrc, Std.stdSrc, many, prodF, F]

/-- The adversary against one key gives its own public key the place j, answers for the other keys itself, and gives up unless the forgery
is for j. -/
theorem single_run :
    let B (j : Nat) : Adv (Nat → Int) (Nat × Int) (List Int) Int Int := fun p => (script [.inl 5, .inr (1, 6), .inr (2, 7)]).map fun l =>
      ((j, 8), [p 1, p 2, p 3] ++ (l.map (Sum.elim ([·]) id)).flatten)
    let signer : Sys (Int ⊕ Int) (Int ⊕ List Int) := ⟨Unit, .pure (), fun _ q => .pure (q.map (· + 1000) ([·]), ())⟩
    (∀ G, ((single F 9 [1, 2] 1 (B 1) 40).out signer).E G = F.gen.E fun k => G (8, [40, 2 * k, 18, 1005, 6, k, 7, 1007])) ∧
      ((single F 9 [1, 2] 1 (B 2) 40).out signer).mass = 0 := by
  unfolds [single, relay, F, prodF, setAt, mass, E_zero]

/-- A program meets a condition on maps if every map that it may open does, for every value of H. -/
theorem maps_sides : Maps Γ Rd ∧ ¬ Maps Γ (fun _ φ => φ (fun _ => 0) = 0) ∧ ¬ Maps { Γ with G := fun a => [a] } Rd := by
  refine ⟨fun a p m vs => ?_, fun h => ?_, fun h => ?_⟩
  · match vs with
    | [] => rintro _ ⟨⟩ v w h; exact h 0 (by simp [Γ])
    | [_] => rintro _ ⟨⟩ v w h; exact h a (by simp [Γ])
    | [_, _] => rintro y _ ⟨⟩ v w _; rfl
    | _ :: _ :: _ :: _ => nofun
  · cases h 0 [] 0 [0, 0] 1 _ rfl
  · exact absurd (h 1 [] 0 [] _ rfl (↑·) (fun _ => 1) (by simp)) (by decide)

def src : Src Nat Nat Int Unit Nat := ⟨Unit, .pure (), fun _ q => .pure (some (q.2, 10 * q.2 + 3), ()), fun _ _ => .pure (0, ())⟩
abbrev Rq := Req Nat Nat Int Int
def r : Rq := ⟨0, [3, 9], [1], fun v => 2 * v 1 + 5⟩
def bad : Rq := ⟨0, [3, 9], [1], fun v => v 2 + 5⟩
private theorem lin_r : Lin Int [1] (linPart Int fun v : Nat → Int => 2 * v 1 + 5) :=
  ⟨fun a b c => by show 2 * (a 1 + c * b 1) + 5 + -1 * 5 = 2 * a 1 + 5 + -1 * 5 + c * (2 * b 1 + 5 + -1 * 5); grind,
    fun a b h => by simp only [linPart]; rw [h 1 (by simp)]⟩
private theorem lin_bad : ¬ Lin Int [1] (linPart Int fun v : Nat → Int => v 2 + 5) := fun h =>
  absurd (h.reads (↑·) (fun _ => 1) (by simp)) (by decide)
private theorem lin_val (v : Nat → Int) : linPart Int (fun v : Nat → Int => 2 * v 1 + 5) v = 2 * v 1 := by
  show 2 * v 1 + 5 + -1 * 5 = 2 * v 1; omega
def opens : List ((BH Nat Nat Int Int ⊕ Empty ⊕ BN Nat Rq Int Int ⊕ Unit) ×
    Option (BB Nat Int ⊕ Empty ⊕ BD Nat Rq Int Int ⊕ Nat)) :=
  [hon (.info 3 2) (.pub (some 2)), hon (.opn 3 bad) (.bit false), adv (.inr (.inl (.allow 3 (low Int r)))) (.inr (.inl (.bit false))),
   hon (.opn 3 r) (.bit true), adv (.inr (.inl .log)) (.inr (.inl (.log [(3, low Int r, 26)]))),
   adv (.inr (.inl (.allow 3 ⟨r, [3], [1], linPart Int r.fn⟩))) (.inr (.inl (.bit false))), hon (.get 3 r) (.val none),
   adv (.inr (.inl (.allow 3 (low Int r)))) (.inr (.inl (.bit true))), hon (.get 3 r) (.val (some 31)), adv (.inr (.inr ())) (.inr (.inr 0))]

/-- An affine map opens as its linear part, and the party adds the constant. The simulator over the box for affine maps answers alike.
Both boxes read 0 for a record that is missing. -/
theorem affine_run : Says ((affine Int).on ((box (linBox Int pol.cor fun _ => True)).on src)) opens ∧
    Says ((simAff Int Unit Nat).on ((box (affBox Int pol.cor fun _ => True)).on src)) opens ∧
    (affBox Int pol.cor fun _ => True : BoxPar Nat Int Int).x0 = 0 ∧ (linBox Int pol.cor fun _ => True : BoxPar Nat Int Int).x0 = 0 := by
  refine ⟨?_, ?_, rfl, rfl⟩ <;> steps [opens, affine, simAff, lowEnt, low, Simu.on, linBox, affBox, Aff, r, bad, src, pol, box, read1, readAll, Cache.keep,
    Cache.val, BSt.Asked, lin_r, lin_bad, lin_val, sub, Mod.smul]

end Frm.Test.Derive
