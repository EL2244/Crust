import Refine.Freshet.Statement.Prepare.Vault
/-!
# What a break of the vault costs

Each reduction runs the user of the vault once. The draws of Hello and Join are numbered as they come, and a reduction plants its challenge at one number.
G enters as a fixed function in two games: as the expansion of a fresh seed (a pseudorandom function with one call), and as the keyed hashes of one link under a uniform secret.
-/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
section
variable [Lock] {Y : Setting} {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type}

/-! ## The problems -/

/-- ML-DSA-87 on a uniform seed. -/
def onceScheme (O : Oracles) : SigScheme Q R := ⟨Option Bytes, Option Bytes, Bytes,
  (fun o : Key => ((O.keygen 87 o).map (·.1), (O.keygen 87 o).map (·.2))) <$> sample (unif _),
  fun sk m => (fun r : Key => sk.bind (O.sign 87 · m r)) <$> sample (unif _), fun pk m σ => pure (∃ k ∈ pk, O.verify 87 k m σ = true)⟩
/-- ML-KEM-1024 on a uniform seed and uniform coins. -/
def kem (O : Oracles) : Kem Q R Key := ⟨Bytes, Bytes, Option Bytes, (fun s : Dig => (O.kemKey (.ofFn s), .ofFn s)) <$> sample (unif _),
  fun ek => (fun c : Key => let y := O.encaps ek (.ofFn c); (y.map (·.1), fix 32 (y.elim [] (·.2)))) <$> sample (unif _),
  fun s ct => pure (fix 32 (O.decaps s (ct.getD [])))⟩
/-- The chance that decapsulation gives another secret. -/
def failure (O : Oracles) : ℝ := Env.closed.Pr do
  let s ← sample (unif Dig); let c ← sample (unif Key)
  pure (∃ z ∈ O.encaps (O.kemKey (.ofFn s)) (.ofFn c), O.decaps (.ofFn s) z.1 ≠ z.2)
/-- No digest of a one-time key, and no secret under any key, has a chance above γ. -/
def Spread (O : Oracles) (γ : ℝ) : Prop := (∀ x, Env.closed.Pr ((fun o : Key => ∃ k ∈ O.keygen 87 o, keyDig O k.1 = x) <$> sample (unif _)) ≤ γ) ∧
  ∀ ek x, Env.closed.Pr ((fun c : Key => ∃ z ∈ O.encaps ek (.ofFn c), z.2 = x) <$> sample (unif _)) ≤ γ
/-- The seed of a one-time key and the seeds of ML-KEM, as G gives them on the seed d. Hello reads the first part and Join the second. -/
abbrev Val (Y : Setting) := Key × (Party Y → Dig)
def expand (Y : Setting) (d : Dig) (rest : Bytes) : Val Y :=
  (fix 32 (bytesG Y.O "freshet/once" (.ofFn d ++ rest) 32), fun i => fix 64 (bytesG Y.O "freshet/kem" (.ofFn d ++ rest ++ le 1 (i + 1)) 64))
/-- One link under a hidden secret: its names, a tag or stamp, the test of one, and a guess. -/
inductive Tag | name (sid : Bytes) (i l : ℕ) | tag (stamped : Bool) (d : Bytes) | test (stamped : Bool) (d x : Bytes) | guess (x : Bytes)
abbrev Tag.Reply : Tag → Type | .tag .. => Bytes | .test .. => Prop | _ => Unit
structure Tags where (names : Option (Bytes × ℕ × ℕ)) (tagged : List (Bool × Bytes)) (tried : List Bytes) (won : Prop)
def tags (O : Oracles) (K : Bytes) : (x : Q ⊕ Tag) → Tags → Prog Q R (Two R Tag.Reply x × Tags)
  | .inl z, s => (·, s) <$> call z
  | .inr (.name sid i l), s => pure ((), if s.names.isSome then s else { s with names := some (sid, i, l), won := s.won ∨ ∃ x ∈ s.tried, x ∈ hidden O sid i l K })
  | .inr (.tag b d), s => pure (s.names.elim ([], s) fun n => (tagOf O b (link O n.1 n.2.1 n.2.2 K) d, { s with tagged := (b, d) :: s.tagged }))
  | .inr (.test b d x), s => let ok := ∃ n ∈ s.names, x = tagOf O b (link O n.1 n.2.1 n.2.2 K) d
      pure (ok, { s with won := s.won ∨ ok ∧ (b, d) ∉ s.tagged })
  | .inr (.guess x), s => pure ((), { s with tried := x :: s.tried, won := s.won ∨ ∃ n ∈ s.names, x ∈ hidden O n.1 n.2.1 n.2.2 K })
abbrev Tagger (Q : Type) (R : Q → Type) := Prog (Q ⊕ Tag) (Two R Tag.Reply) Unit
def Tagger.wins (O : Oracles) (D : Tagger Q R) (K : Key) : Prog Q R Prop := (·.2.won) <$> D.serve (tags O (.ofFn K)) ⟨none, [], [], False⟩
/-- **Hidden keys.** Under a uniform secret of 32 bytes, name the secret or one of its two keys, or pass a tag or stamp on a new string. -/
def keyed (O : Oracles) (E : Env Q R) (D : Tagger Q R) : ℝ := E.Pr (sample (unif Key) >>= D.wins O)

/-! ## The reductions -/

/-- A draw makes the one-time key with this place in the list, or the keys of this party in this session. -/
abbrev Place (Y : Setting) := ℕ ⊕ Fin Y.U × Party Y
abbrev Drawing (Y : Setting) := Vault Y × List (Place Y)
def Vault.born (v : Vault Y) (k : Option (Bytes × Bytes)) : Vault Y :=
  { v with onces := v.onces ++ k.toList, twin := v.twin ∨ ∃ e ∈ v.onces, ∃ e' ∈ k, keyDig Y.O e.1 = keyDig Y.O e'.1 }
def Vault.made (v : Vault Y) (κ : Fin Y.U) (l : Party Y) (s : Party Y → Bytes) : Vault Y := { v with seeds := update v.seeds κ (update (v.seeds κ) l (some s)) }
/-- The vault that takes its draw number c from get c. -/
def drawn (get : ℕ → Bytes → Prog Q R (Val Y)) : (x : Call Y) → Drawing Y → Prog Q R (x.Reply × Drawing Y)
  | .life rest, (v, L) => (fun y => let k := Y.O.keygen 87 y.1; (k.map (·.1), v.born k, L ++ [.inl v.onces.length])) <$> get L.length rest
  | .keys κ l rest, (v, L) => if (v.seeds κ l).isSome then pure (fun _ => [], v, L) else
      (fun y => (fun i => if i ∈ Y.C then .ofFn (y.2 i) else Y.O.kemKey (.ofFn (y.2 i)), v.made κ l fun i => .ofFn (y.2 i), L ++ [.inr (κ, l)])) <$> get L.length rest
  | x, (v, L) => (fun r => (r.1, r.2, L)) <$> vault x v
def ideal : ℕ → Bytes → Prog Q R (Val Y) := fun _ _ => sample (unif _)
/-- The host h, beside the oracles Q that stand first among the calls below. -/
def beside (h : (x : Call Y) → σ → Prog (Q ⊕ Q') (Two R R') (x.Reply × σ)) : (x : Q ⊕ Call Y) → σ → Prog (Q ⊕ Q') (Two R R') (Two R Call.Reply x × σ)
  | .inl z, s => (·, s) <$> call (R := Two R R') (.inl z)
  | .inr x, s => h x s
variable (B : User Y Q R Unit)
/-- **The reduction to the expansion.** Draws before k are uniform, draw k comes from the function, and later draws from G. It tests whether the vault is broken. -/
def toDraw (k : ℕ) : Prog (Q ⊕ Bytes) (Two R fun _ => Val Y) Prop :=
  (·.2.1.Broken) <$> B.serve (beside (drawn fun c rest => if c < k then ideal c rest else if c = k then call (R := Two R fun _ => Val Y) (.inr rest)
    else (expand Y · rest) <$> sample (unif _))) (.start, [])
/-- Draw h gives the key pk, whose seals come from the signer. The last part is a seal under pk on a new message. -/
def sealing (h : ℕ) (pk : Option Bytes) : (x : Call Y) → Drawing Y × Option (Bytes × Bytes) →
    Prog (Q ⊕ Bytes) (Two R fun _ => Option Bytes) (x.Reply × Drawing Y × Option (Bytes × Bytes))
  | .life rest, (u, f) => if u.2.length = h then pure (pk, (u.1.born (pk.map (·, [])), u.2 ++ [.inl u.1.onces.length]), f)
      else (fun r => (r.1, r.2, f)) <$> drawn ideal (.life rest) u
  | .«seal» k m, (u, f) => if pk = some k ∧ ∃ n, u.2[h]? = some (.inl n) ∧ k ∉ (u.1.onces.take n).map (·.1) then
      (fun σ : Option Bytes => (σ, ({ u.1 with sealed := (σ.map fun _ => (k, m)).toList ++ u.1.sealed }, u.2), f)) <$> call (R := Two R fun _ => Option Bytes) (.inr m)
      else (fun r => (r.1, r.2, f)) <$> drawn ideal (.«seal» k m) u
  | .sealed k m σ, (u, f) => pure ((), u, if (∃ n, u.2[h]? = some (.inl n)) ∧ pk = some k ∧ Y.O.verify 87 k m σ = true ∧ (k, m) ∉ u.1.sealed then some (m, σ) else f)
  | x, (u, f) => (fun r => (r.1, r.2, f)) <$> drawn ideal x u
/-- **The reduction to the one-time key of draw h.** It stops at the first such seal. -/
def toSeal (h : ℕ) : (onceScheme (R := R) Y.O).Forger (Bytes × Bytes) := fun pk =>
  (fun r => r.2.2.getD ([], [])) <$> B.serve (beside fun x u => if u.2.isSome then (fun r => (r.1, r.2, u.2)) <$> drawn ideal x u.1 else sealing h pk x u) ((.start, []), none)
/-- The link at draw j and party i: from i to the party of the draw if wrapped holds, and else from that party to i. -/
def spot (wrapped : Bool) (j : ℕ) (i : Party Y) (L : List (Place Y)) : Option (At Y) :=
  (L[j]?.bind Sum.getRight?).map fun e => if wrapped then (e.1, i, e.2) else (e.1, e.2, i)
/-- The link at the spot has the key ek and the ciphertext ct, and its secret lies in the game on one link. It is played so if the dealer encapsulates to the
vault's key exactly if wrapped holds. The last part marks that this has happened. -/
def linking (wrapped : Bool) (j : ℕ) (i : Party Y) (ek : Bytes) (ct : Option Bytes) : (x : Call Y) → Drawing Y × Prop →
    Prog (Q ⊕ Tag) (Two R Tag.Reply) (x.Reply × Drawing Y × Prop) :=
  let ask (x : Tag) : Prog (Q ⊕ Tag) (Two R Tag.Reply) x.Reply := call (R := Two R Tag.Reply) (.inr x)
  let plain (x : Call Y) (u : Drawing Y) (p : Prop) : Prog (Q ⊕ Tag) (Two R Tag.Reply) (x.Reply × Drawing Y × Prop) := (fun r => (r.1, r.2, p)) <$> drawn ideal x u
  fun
  | .keys κ l rest, (u, p) => if wrapped ∧ u.2.length = j ∧ i ∉ Y.C ∧ u.1.seeds κ l = none then
      (fun r => (update r.1 i ek, r.2, p)) <$> drawn ideal (.keys κ l rest) u else plain _ u p
  | .send κ l sid aim, (u, p) => let m := if wrapped then ((spot wrapped j i u.2).map (·.2.2)).getD i else i
      if spot wrapped j i u.2 = some (κ, l, m) ∧ m ∉ Y.C ∧ (wrapped ↔ (aim m).isSome ∧ (u.1.seeds κ m).isSome) ∧
        ¬ (l ∈ Y.C ∨ u.1.seeds κ l = none ∨ (u.1.sent κ l).isSome) then
        (if ct.isSome then ask (.name sid (l + 1) (m + 1)) else pure ()) >>= fun _ =>
          (fun r => (update r.1 m (ct.map (·, [])), r.2, True)) <$> drawn ideal (.send κ l sid aim) u
      else plain _ u p
  | .tag e b d, (u, p) => if p ∧ spot wrapped j i u.2 = some e then (·, u, p) <$> ask (.tag b d) else plain _ u p
  | .test e b d x, (u, p) => if p ∧ spot wrapped j i u.2 = some e then (·, u, p) <$> ask (.test b d x) else plain _ u p
  | .guess x, (u, p) => ask (.guess x) >>= fun _ => plain _ u p
  | x, (u, p) => plain x u p
def linked (wrapped : Bool) (j : ℕ) (i : Party Y) (ek : Bytes) (ct : Option Bytes) : Tagger Q R :=
  discard (B.serve (beside (linking wrapped j i ek ct)) ((.start, []), False))
/-- **The reduction to ML-KEM.** It plays the game on one link under the key of the challenge, and asks for no decapsulation. -/
def toKem (j : ℕ) (i : Party Y) : Bytes × Option Bytes × Key → Prog (Q ⊕ Option Bytes) (Two R fun _ => Option Key) Prop := fun x =>
  ((linked B true j i x.1 x.2.1).wins Y.O x.2.2).via fun z => call (R := Two R fun _ => Option Key) (.inl z)
/-- **The reductions to hidden keys.** On a link with a ciphertext it makes key and ciphertext itself, and toward an absent party there are none. -/
def toTags (wrapped : Bool) (j : ℕ) (i : Party Y) : Tagger Q R := if wrapped then do
    let k ← (kem Y.O).keygen; let c ← (kem Y.O).encaps k.1
    linked B true j i k.1 c.1
  else linked B false j i [] (some [])
def Call.draws : Q ⊕ Call Y → Bool | .inr (.life _) | .inr (.keys ..) => true | _ => false
def Call.sends : Q ⊕ Call Y → Bool | .inr (.send ..) => true | _ => false
def Call.guesses : Q ⊕ Call Y → Bool | .inr (.guess _) => true | _ => false
/-- For each of D draws: the expansion and a forged seal, and for each party ML-KEM, its failure and two games on hidden keys. Then equal digests of one-time
keys, and guesses that name the secret for a corrupt receiver ahead of one of S dealings. -/
def price (E : Env Q R) (D S u : ℕ) (γ : ℝ) : ℝ := ∑ j ∈ Finset.range D, (|prf E (fun d x => pure (expand Y d x)) (toDraw B j)| + (onceScheme Y.O).suf E (toSeal B j) +
  ∑ i, (|(kem Y.O).cca E (toKem B j i)| + failure Y.O + keyed Y.O E (toTags B true j i) + keyed Y.O E (toTags B false j i))) +
  D ^ 2 * γ + S * Y.s.n * u * (γ + 1 / 2 ^ 256)
end

/-- **A break of the vault is a break of G, ML-DSA-87 or ML-KEM-1024**, for each user with at most D draws, S dealings and u guesses, beside any oracles. -/
def VaultPrice : Prop := ∀ [Lock] (Y : Setting) (Q : Type) (R : Q → Type) (E : Env Q R) (B : User Y Q R Unit) (D S u : ℕ) (γ : ℝ),
  Refine.RangeKeys.Code.Lengths Y.O.toRange → Spread Y.O γ → B.Calls Call.draws D → B.Calls Call.sends S → B.Calls Call.guesses u → breaks E B ≤ price B E D S u γ

end Refine.Freshet.Whole.Links
