import Fips204.Statement.DerivedFixed
/-! # The external functions: contexts and pre-hashing
The games of `Derived` and `DerivedFixed` sign and verify strings M'. Users call Algorithms 2 to 5, which form M' from a context and a
message, or from a context, the identifier of a pre-hash function and a digest. Forgery against these four functions under one key
is forgery against the internal functions by a forger that forms M' itself. So each bound on the internal game holds for the external
one. Here a pre-hashed message is its identifier and digest, which the forger names, and collisions of the pre-hash function are
outside the claims. In the other direction, a reduction that ends in the internal game needs only Algorithms 2 and 3 if it sends and
forges only strings that they form. The signer is hedged, loops are bounded and forgers are classical, as in `Derived`. -/
noncomputable section
namespace Fips204
open Common MeasureTheory Classical
variable {Q : Type} {V : Q → Type}

/-- A context with a message, or with the last byte of a pre-hash function's identifier and a digest. -/
abbrev Outer := Bytes × (Bytes ⊕ Fin 256 × Bytes)
/-- The string M' of Algorithms 2 to 5. -/
def Outer.format : Outer → Bytes
  | (ctx, .inl M) => integerToBytes 0 1 ++ integerToBytes ctx.length 1 ++ ctx ++ M
  | (ctx, .inr (n, digest)) => integerToBytes 1 1 ++ integerToBytes ctx.length 1 ++ ctx ++ hashOid n ++ digest
/-- Algorithm 2 or 4, where none is the error value or a passed bound. -/
def Outer.sign (X : Xof) (b : Bound) (sk rnd : Bytes) : Outer → Option Bytes
  | (ctx, .inl M) => (Fips204.sign ml65 X b sk M ctx rnd).join
  | (ctx, .inr (n, digest)) => (hashSign ml65 X b sk ctx (hashOid n) digest rnd).join
/-- Algorithm 3 or 5 accepts. -/
def Outer.Verifies (X : Xof) (b : Bound) (pk sig : Bytes) : Outer → Prop
  | (ctx, .inl M) => verify ml65 X b pk M sig ctx = some (some true)
  | (ctx, .inr (n, digest)) => hashVerify ml65 X b pk sig ctx (hashOid n) digest = some (some true)
/-- Forgers that call the oracles Q, against the external and the internal functions. -/
abbrev OuterForger (V : Q → Type) := Bytes × Vector R 6 → Prog (Q ⊕ Outer) (Two V fun _ => Option Bytes) (Outer × Bytes)
abbrev InnerForger (V : Q → Type) := Bytes × Vector R 6 → Prog (Q ⊕ Bytes) (Two V fun _ => Option Bytes) (Bytes × Bytes)
/-- The hedged signer with its log. A long context is refused before the draw, as in line 1 of Algorithms 2 and 4. -/
def outerHost (X : Xof) (b : Bound) (sk : Bytes) : (c : Q ⊕ Outer) → List (Outer × Option Bytes) →
    Prog Q V (Two V (fun _ => Option Bytes) c × List (Outer × Option Bytes))
  | .inl y, log => (·, log) <$> call y
  | .inr x, log => if 255 < x.1.length then pure (none, (x, none) :: log) else do
      let s := x.sign X b sk (List.ofFn (← sample (unif (Fin 32 → Fin 256))))
      pure (s, (x, s) :: log)
/-- The forgery game, existential or strong, under keys from `keygen`. -/
def outerGame (strong : Bool) (X : Xof) (b : Bound) (keygen : Prog Q V ((Bytes × Vector R 6) × Bytes)) (B : OuterForger V) :
    Prog Q V Prop := do
  let k ← keygen
  let ((x, s), log) ← (B k.1).serve (outerHost X b k.2) []
  pure (x.Verifies X b k.1.1 s ∧ if strong then (x, some s) ∉ log else x ∉ log.map Prod.fst)
/-- The chance of a forgery when H is a uniformly random function, and when H and G are fixed. -/
def outerChance (strong full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (B : OuterForger fun _ : Bytes => Long) : ℝ :=
  (∫⁻ T, ENNReal.ofReal ((Env.fixed T).Pr (outerGame strong (xofOf T G) b (standard full G b T).keygen B)) ∂tables).toReal
def outerFixed (X : Xof) (b : Bound) (strong full : Bool) (B : OuterForger fun _ : Empty => Unit) : ℝ :=
  Env.closed.Pr (outerGame strong X b (Fixed.standardAt X b full).keygen B)
/-- The forger of the internal game. It forms M' for each request and for the forgery, and refuses long contexts itself. -/
def inward (B : OuterForger V) : InnerForger V := fun pk =>
  (fun r => if 255 < r.1.1.length then ([], []) else (r.1.format, r.2)) <$> (B pk).via fun
    | .inl y => call (Sum.inl y)
    | .inr x => if 255 < x.1.length then pure none else call (Sum.inr x.format)
/-- The string is an M' of Algorithms 2 and 3. -/
def Formed (m : Bytes) : Prop := ∃ ctx M : Bytes, ctx.length ≤ 255 ∧ Outer.format (ctx, .inl M) = m
/-- Reads the length of the context in the second byte, and splits the rest. -/
def unformat (m : Bytes) : Outer := ((m.drop 2).take (m.getD 1 0), .inl ((m.drop 2).drop (m.getD 1 0)))
/-- The forger of the external game, which splits each string and so meets Algorithms 2 and 3 alone. -/
def outward (B : InnerForger V) : OuterForger V := fun pk =>
  (fun r => (unformat r.1, r.2)) <$> (B pk).via fun
    | .inl y => call (Sum.inl y)
    | .inr m => call (Sum.inr (unformat m))
/-- For all answers and for each value that a draw can give, the program sends and forges only such strings. -/
def KeepsForm {S : Type} (p : Prog (Q ⊕ Bytes) (Two V fun _ => Option S) (Bytes × S)) : Prop :=
  Law.Spends (Sum.elim (fun _ => false) fun m => decide ¬ Formed m) p 0 fun r _ => Formed r.1
/-- **The external functions.** The strings M' of different inputs differ, across contexts and modes. The external game has the chance
of the internal one, with a random H and with fixed functions. A forger of the internal game that keeps the form of Algorithms 2 and 3
gives one of the external game with its chance. The counts of calls and requests do not grow. -/
def External : Prop :=
  (∀ x x' : Outer, x.1.length ≤ 255 → x'.1.length ≤ 255 → x.format = x'.format → x = x') ∧
  (∀ strong full G b B, outerChance strong full G b B = realChance strong full G b (inward B)) ∧
  (∀ X b strong full B, outerFixed X b strong full B = Fixed.chance X b strong full (inward B)) ∧
  (∀ strong full G b B, (∀ k, KeepsForm (B k)) → realChance strong full G b B = outerChance strong full G b (outward B)) ∧
  (∀ X b strong full B, (∀ k, KeepsForm (B k)) → Fixed.chance X b strong full B = outerFixed X b strong full (outward B)) ∧
  ∀ (Q : Type) (V : Q → Type) (o : Bool) n, (∀ B : OuterForger V, (∀ k, (B k).Calls (·.isLeft = o) n) → ∀ k, (inward B k).Calls (·.isLeft = o) n) ∧
    ∀ B : InnerForger V, (∀ k, (B k).Calls (·.isLeft = o) n) → ∀ k, (outward B k).Calls (·.isLeft = o) n
/-- Controls: with no limit on the context two inputs have one string, and a string that begins with 255 has no input. -/
def LimitIsNeeded : Prop := Outer.format (.replicate 256 0, .inl []) = Outer.format ([], .inl (.replicate 256 0)) ∧
  ∀ m, ¬ Formed (255 :: m)
end Fips204
