import MoulinMajority.Proof.KemLaw
import MoulinMajority.Proof.KemSeedSafe
import MoulinMajority.Proof.KemSeedTool
open Common.Hop
noncomputable section
namespace MoulinMajority.KemSeed
open Classical Function Shared.Games Common
open Common (Layer Game Nothing)
variable {G : Setup} (k : Kit G) (b : ℕ)

abbrev may (b : ℕ) : Fin b → Rest → Prop := fun _ _ => True
abbrev KCall (b : ℕ) := Keyed.Call Dig (may b)
abbrev KReply (b : ℕ) : KCall b → Type := Keyed.Call.Reply (N := Dig) (fun _ : Rest => Stream) (may b)
abbrev Below (b : ℕ) := Prog (KCall b ⊕ Fun) (Two (KReply b) Fun.Ans)

def Named (y : Bytes) : Prop := ∃ n : Dig, ∃ t : Bytes, y = encode [List.ofFn n] ++ t
def funCall : (f : Fun) → Below b f.Ans
  | .g l y => if h : Named y then
      .ask (.inl (.ask h.choose (l, [h.choose_spec.choose]))) .ret else .ask (.inr (.g l y)) .ret
  | f => .ask (.inr f) .ret
theorem weigh_funCall (f : Fun) (j : ℕ) : Weigh isAsk j (funCall b f) (max j 1) := by
  cases f with
  | g l y =>
    by_cases h : Named y
    · rw [funCall, dif_pos h]; exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
    · rw [funCall, dif_neg h]; exact ⟨le_max_right _ _, fun _ => trivial⟩
  | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
  | prf key l y => exact ⟨le_max_right _ _, fun _ => trivial⟩
def inner : (z : (KemCall G ⊕ Fun) ⊕ Rest) → KemState G × ℕ → Below b (Two (Two KemCall.Reply Fun.Ans) (fun _ : Rest => Stream) z × KemState G × ℕ)
  | .inl (.inl y), (r, w) => (fun q => (q.1, q.2, w)) <$> KemCall.answer k false (fun _ => true) y r
  | .inl (.inr f), q => (·, q) <$> funCall b f
  | .inr e, (r, w) => if h : w < b then .ask (.inl (.eval ⟨w, h⟩ (e.1, [encode e.2]) trivial)) fun u => .ret (u, r, w + 1)
      else (fresh 64 : Below b Bytes) >>= fun n =>
        (funCall b (.g e.1 (encode (n :: e.2)))) >>= fun u => .ret (u, r, w + 1)
def layer : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool Unit (KReply b) Bool where
  σ := Safe G × KemState G × ℕ
  Z := Fun
  V := Fun.Ans
  ν := Fun.law
  first _ := (fun x : Party G → Dig => (KemHyb.keysOf k x, ({ pk := KemHyb.keysOf k x } : Safe G), (x, []), 0)) <$>
    sample (unif _)
  host x s := (fun p => (p.1.1, p.1.2, p.2)) <$> (SafeS.answer k s.1 x).serve (inner k b) s.2
  last a _ := pure a

def safeB : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (KemCall.Reply (G := G)) Bool where
  σ := Safe G
  Z := Fun
  V := Fun.Ans
  ν := Fun.law
  first pk := pure (pk, { pk := pk })
  host x s := (SafeS.answer k s x).via (route (fun z => .ask z .ret) fun _ => sample (unif Stream))
  last a _ := pure a
end MoulinMajority.KemSeed
