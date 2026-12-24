import MoulinHelped.Sealed.OnBytes.Keys.Proof.Plan
import MoulinHelped.Sealed.OnBytes.Proof.TablesBase
/-! # The service as a few plain calls, and the hosts that hide secrets level by level -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}

/-- The pair whose key a value reads. The late pad of a key run names its two parties in either order. -/
def duo : Keyed G → Party G × Party G | .pad _ p => pairOf p.1 p.2 | u => u.pair
theorem duo_pad (v : Dig) (i j : Party G) : duo (.pad v (pairOf i j)) = pairOf i j := by
  simp only [duo, pairOf]; rw [min_eq_left min_le_max, max_eq_right min_le_max]
/-- A value under a pair key. -/
abbrev Locked (G : Setup) := Keyed G ⊕ Empty
abbrev Locked.Ans : Locked G → Type := Two Keyed.Ans Nothing
def Locked.pair : Locked G → Party G × Party G | .inl u => duo u
def Locked.law : (u : Locked G) → PMF u.Ans := laws Keyed.law fun e => e.elim
/-- The value under the key k, by calls a of points. -/
def Locked.read {m : Type → Type 1} (a : (x : Point G) → m x.Ans) (_ : (x : More G) → m x.Ans) (k : Dig) : (u : Locked G) → m u.Ans
  | .inl u => a (.keyed k u)
/-- Calls of the oracles; nonces, seeds and ciphertexts of honest parties; the adversary's calls of the KEM; a half of a pair key; and a
value under the key of an honest pair. -/
inductive Prim (G : Setup)
  | ora (z : Ora) | side (z : Ora) | ask (x : Point G) | more (x : More G) | nonce (i : Party G) (s : Source)
  | seeds (i : Party G) (s : Source) (th : Dig) | send (i : Party G) (s : Source) (t : Task G) (j : Party G) | encaps (j : Party G) (m : Short)
  | reveal (j : Party G) (c : Ct) | half (a b : Party G) (h : Handle G) | eval (h : Option (Handle G)) (u : Locked G)
abbrev Prim.Ans : Prim G → Type
  | ora z => z.Ans | side z => z.Ans | ask x => x.Ans | more x => x.Ans | nonce .. => Dig | seeds .. => Fin 64 → Dig | send .. => Ct
  | encaps .. => Ct | reveal .. => Short | half .. => Dig | eval _ u => u.Ans
def Prim.marked : Prim G → Bool | ora _ | ask _ | more _ => true | _ => false
/-- The same with halves, which answer calls under secrets that the adversary got. -/
def Prim.marked' : Prim G → Bool | ora _ | ask _ | more _ | half .. => true | _ => false
def Prim.draws : Prim G → Bool | nonce .. | seeds .. | send .. => true | _ => false
def Prim.sends : Prim G → Bool | send .. => true | _ => false
def Prim.encs : Prim G → Bool | encaps .. => true | _ => false
def Prim.halves : Prim G → Bool | half .. => true | _ => false
def Prim.evals : Prim G → Bool | eval .. => true | _ => false
abbrev Prims (G : Setup) := Prog (Prim G) Prim.Ans
def prim (x : Prim G) : Prims G x.Ans := .ask x .ret
/-- The key of honest party i toward corrupt party j. -/
def openKey (K : Keys G) (i j : Party G) : Option (Handle G) → Prims G Dig
  | none => pure (K.1 (pairOf i j))
  | some h => do let u ← prim (.half i j h); let v ← prim (.half j i h); pure fun k => u k ^^^ v k
def primAt (k : Dig) (u : Locked G) : Prims G u.Ans := u.read (fun x => prim (.ask x)) (fun x => prim (.more x)) k
def locking (K : Keys G) (i j : Party G) (h : Option (Handle G)) (u : Locked G) : Prims G u.Ans :=
  if j ∈ G.corrupt then do primAt (← openKey K i j h) u else prim (.eval h u)
abbrev using' (K : Keys G) (i j : Party G) (h : Option (Handle G)) (u : Keyed G) : Prims G u.Ans := locking K i j h (.inl u)
def wantPrim (i : Party G) (K : Keys G) (κ : Ring G) : (x : Want G) → Prims G x.Ans
  | .ora z => prim (.side z)
  | .hash x => prim (.ask (.hash x.raw))
  | .pub x => prim (.ask x)
  | .nonce s => prim (.nonce i s)
  | .seeds s th => prim (.seeds i s th)
  | .runKey j rid => using' K i j (κ j) (.run rid (pairOf i j))
  | .tag j th e => using' K i j (κ j) (.echo i j th e)
  | .check j th e y => (fun v => decide (y = v)) <$> using' K i j (κ j) (.echo j i th e)
  | .close l v s last m => do
    let give ← (others s i).mapM fun j => using' K i j (κ j) (.mark l i j v)
    let due ← (others s i).mapM fun j => using' K i j (κ j) (.mark l j i v)
    let hashes ← if last then ((others s i).zip due).mapM fun x => prim (.ask (.markHash v x.1 i x.2)) else pure []
    pure (give, hashes, under (← prim (.ask (.cover l (total due) v i))) (List.replicate 48 0 ++ m))
  | .due v s sum => (fun l => decide (sum = total l)) <$> (others s i).mapM fun j => using' K i j (κ j) (.mark .view j i v)
  | .expects v j y => (fun w => decide (y = w)) <$> using' K i j (κ j) (.mark .view j i v)
  | .deposit _ v s => padOf i s fun j => using' K i j (κ j) (.pad v (pairOf i j))
  | .padded v s n own m => (fun y => leaves s n own i (m + y)) <$> padOf i s fun j => using' K i j (κ j) (.pad v (pairOf i j))
  | .verdict v s n m y => (fun w => decide (∀ k, Owns s n i k → (y k).2 + ((m + w) k).2 = 0)) <$> padOf i s fun j => using' K i j (κ j) (.pad v (pairOf i j))
def Wish.prim (i : Party G) (K : Keys G) : (x : Wish G) → Prims G x.Ans
  | .old κ x => wantPrim i K κ x
  | .cts c => Keys.prim (.ask (.hash (.part c.bytes)))
  | .send s t j => Keys.prim (.send i s t j)
  | .flow j h rid out => do
    let rk ← using' K i j h (.run rid (pairOf i j)); let x := if out then (i, j) else (j, i)
    let y ← Keys.prim (.ask (.streams rk x.1 x.2))
    pure (update y .online (← locking K i j h (.inl (.pad rid x))))
  | .wide s th => do wideOf <$> Keys.prim (.more (.wide (← Keys.prim (.more (.source ((← Keys.prim (.seeds i s th)) 0))))))
abbrev Thin (G : Setup) := Keys G × List (Option (Party G) × Party G × Ct)
def thinning : (x : Svc G) → Thin G → Prims G (x.Ans × Thin G)
  | .ora z, K => .ask (.ora z) fun y => .ret (y, K)
  | .side z, K => .ask (.side z) fun y => .ret (y, K)
  | .ask x, K => .ask (.ask x) fun y => .ret (y, K)
  | .more x, K => .ask (.more x) fun y => .ret (y, K)
  | .key p, K => pure (if Shut p then 0 else K.1.1 p, K)
  | .hedge i, K => pure (if i ∈ G.corrupt then K.1.2 i else 0, K)
  | .kem c (.encaps j m), K => .ask (.encaps j m) fun y => .ret (y, K.1, (c, j, y) :: K.2)
  | .kem c (.secret j y), K => if c = some j ∨ (c, j, y) ∈ K.2 then .ask (.reveal j y) fun k => .ret (k, K) else pure (0, K)
  | .wish i x, K => (·, K) <$> x.prim i K.1
/-- The keys of corrupt parties are drawn here. -/
def thin (G : Setup) : Common.Layer Unit (Svc.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool where
  σ := Thin G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := .draw (unif (Keys G)) fun K => .ret ((), K, [])
  host x s := alone (thinning x s)
  last b _ := pure b
abbrev Learnt (G : Setup) := List ((Party G × Ct) × Short)
def learning : (x : Prim G) → Learnt G → Prims G (x.Ans × Learnt G)
  | .reveal j c, l => .ask (.reveal j c) fun k => .ret (k, ((j, c), k) :: l)
  | .more (.half k a b h), l => if ((b, h.from a b), k) ∈ l then .ask (.half a b h) fun y => .ret (y, l) else .ask (.more (.half k a b h)) fun y => .ret (y, l)
  | x, l => .ask x fun y => .ret (y, l)
/-- A call under a secret that was shown reads the half. -/
def learner (G : Setup) : Common.Layer Unit (Prim.Ans (G := G)) Bool Unit (Prim.Ans (G := G)) Bool where
  σ := Learnt G
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := pure ((), [])
  host x s := alone (learning x s)
  last b _ := pure b

/-! ## The levels -/
/-- Hedges, draws, secrets, coins and pair keys. -/
inductive Name (G : Setup)
  | hedge (i : Party G) | draw (i : Party G) (s : Source) | secret (i : Party G) (s : Source)
  | coins (i : Party G) (s : Source) (t : Task G) (j : Party G) | key (h : Option (Handle G)) (p : Party G × Party G)
abbrev Name.Ans : Name G → Type | coins .. => Short | _ => Dig
def Name.law : (x : Name G) → PMF x.Ans | hedge _ => unif _ | draw .. => unif _ | secret .. => unif _ | coins .. => unif _ | key .. => unif _
abbrev WideAt (G : Setup) := ((Cell G ⊕ Extra G) ⊕ Ora) ⊕ Name G
abbrev Wide (G : Setup) : WideAt G → Type := Two (Below G) Name.Ans
def wideLaw (G : Setup) : (z : WideAt G) → PMF (Wide G z) := laws (belowLaw G) Name.law
abbrev Wides (G : Setup) := Prog (WideAt G) (Wide G)
def atCell (c : Cell G) : Wides G c.Ans := .ask (.inl (.inl (.inl c))) .ret
def atExtra (c : Extra G) : Wides G c.Ans := .ask (.inl (.inl (.inr c))) .ret
def atName (c : Name G) : Wides G c.Ans := .ask (.inr c) .ret
def extraOf (h : Option (Handle G)) : (u : Locked G) → Extra G
  | .inl (.run rid p) => .run h rid p | .inl (.echo a b v e) => .echo h a b v e | .inl (.mark l a b v) => .mark h l a b v | .inl (.pad v p) => .pad h v p
def extraAs (h : Option (Handle G)) : (u : Locked G) → (extraOf h u).Ans → u.Ans
  | .inl (.run ..), y => y | .inl (.echo ..), y => y | .inl (.mark ..), y => y | .inl (.pad ..), y => y
def cellAt' (k : Dig) (u : Locked G) : Wides G u.Ans := u.read (fun x => atCell (.base x)) (fun x => atExtra (.base x)) k
variable (k : ℕ)
def drawAt (i : Party G) (s : Source) : Wides G Dig := if k < 1 then do atCell (.base (.draw (← atName (.hedge i)) s)) else atName (.draw i s)
def secretAt (i : Party G) (s : Source) : Wides G Dig := if k < 2 then do atCell (.base (.secret (← drawAt k i s) i (s.1 % 2 ^ 64))) else atName (.secret i s)
def coinsAt (i : Party G) (s : Source) (t : Task G) (j : Party G) : Wides G Short :=
  if k < 3 then do atExtra (.base (.coins (← secretAt k i s) t i j)) else atName (.coins i s t j)
def halfAt (a b : Party G) (h : Handle G) : Wides G Dig :=
  if k < 5 then do atExtra (.base (.half (← atExtra (.secret b (h.from a b))) a b h)) else atExtra (.half a b h)
def keyAt (p : Party G × Party G) : Option (Handle G) → Wides G Dig
  | none => atName (.key none p)
  | some h => if k < 6 then do let u ← halfAt k p.1 p.2 h; let v ← halfAt k p.2 p.1 h; pure fun n => u n ^^^ v n else atName (.key (some h) p)
/-- Level 1 hides hedges, 2 draws, 3 secrets, 4 coins, 5 the secrets of ciphertexts; level 6 names pair keys and level 7 hides them. -/
def direct : (x : Prim G) → Wides G x.Ans
  | .ora z | .side z => .ask (.inl (.inr z)) .ret
  | .ask x => atCell (.base x)
  | .more x => atExtra (.base x)
  | .nonce i s => if k < 2 then do atCell (.base (.nonce (← drawAt k i s) i (s.1 % 2 ^ 64))) else atCell (.nonce i s)
  | .seeds i s th => if k < 3 then do atCell (.base (.seeds (← secretAt k i s) th i)) else atCell (.seeds i s th)
  | .send i s t j => if k < 4 then do atExtra (.made j (← coinsAt k i s t j)) else atExtra (.sent i s t j)
  | .encaps j m => atExtra (.made j m)
  | .reveal j c => atExtra (.secret j c)
  | .half a b h => halfAt k a b h
  | .eval h u => if k < 7 then do cellAt' (← keyAt k u.pair h) u else extraAs h u <$> atExtra (extraOf h u)
def primed (G : Setup) (k : ℕ) : Game Unit (Prim.Ans (G := G)) Bool :=
  .on (wideLaw G) (pure ((), ())) (fun x s => (·, s) <$> direct k x) fun b _ => pure b
/-- Each name of a key of two honest parties holds a ciphertext that one of them sent. Secrets and halves toward an honest party are read only for
ciphertexts that the adversary made, or for a corrupt sender. -/
def Safe : Prims G α → List (Party G × Ct) → List (Party G × Ct) → Prop
  | .ret _, _, _ => True
  | .draw p f, s, m => ∀ b ∈ p.support, Safe (f b) s m
  | .ask (.send _ _ _ j) f, s, m => ∀ c, Safe (f c) ((j, c) :: s) m
  | .ask (.encaps j _) f, s, m => ∀ c, Safe (f c) s ((j, c) :: m)
  | .ask (.half a b h) f, s, m => (a ∈ G.corrupt ∨ b ∈ G.corrupt ∨ (b, h.from a b) ∈ m) ∧ ∀ r, Safe (f r) s m
  | .ask (.eval h u) f, s, m => (Shut u.pair ∧ ∀ h' ∈ h, u.pair.1 < u.pair.2 ∧ ((u.pair.2, h'.2.1) ∈ s ∨ (u.pair.1, h'.2.2) ∈ s)) ∧ ∀ r, Safe (f r) s m
  | .ask _ f, s, m => ∀ r, Safe (f r) s m
def Svc.bad : Svc G → Bool | .wish i _ => i ∈ G.corrupt | .kem c _ => ∃ i ∈ c, i ∉ G.corrupt | _ => false

/-! ## The parts -/
def Thinned : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))), Law.Calls Svc.bad (B ()) 0 → Owned (B ()) [] →
  (keyed G).chance B ≤ (primed G 0).chance ((thin G).run B)
def DrawsHidden : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked B → Law.Calls Prim.draws (B ()) m →
  ∀ k < 3, Near ((primed G k).chance B) ((primed G (k + 1)).chance B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)
def CoinsHidden : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (m e : ℕ), Law.Calls Prim.sends (B ()) m → Law.Calls Prim.encs (B ()) e →
  (primed G 3).chance B ≤ (primed G 4).chance B + (e * m / 2 ^ 256 + m ^ 2 / 2 ^ 257)
def KeptSafe : Prop := ∀ (G : Setup) (B : Caller (Svc.Ans (G := G))), Law.Calls Svc.bad (B ()) 0 → Owned (B ()) [] →
  Safe ((learner G).run ((thin G).run B) ()) [] []
def KeysNamed : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (m e : ℕ), Law.Calls Prim.sends (B ()) m → Law.Calls Prim.encs (B ()) e →
  Safe (B ()) [] [] → (primed G 5).chance B ≤ (primed G 6).chance B + (m + e) ^ 2 / 2 ^ 512
def KeysHidden : Prop := ∀ (G : Setup) (B : Caller (Prim.Ans (G := G))) (v : Gains) (m : ℕ), v.Bounds Prim.marked' B → Law.Calls Prim.evals (B ()) m →
  Near ((primed G 6).chance B) ((primed G 7).chance B) (v.hideX 1 0 (m / 2 ^ 512)) (v.hideE 1 0 (m / 2 ^ 512) + m ^ 2 / 2 ^ 513)
end MoulinHelped.Sealed.OnBytes.Keys
