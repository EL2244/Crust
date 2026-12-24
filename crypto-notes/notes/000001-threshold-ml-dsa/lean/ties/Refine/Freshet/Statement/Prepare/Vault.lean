import Refine.Freshet.Statement.Prepare.Game
/-!
# The secrets of links as one game

A vault makes the one-time keys, the keys of ML-KEM and the secrets of links of the honest parties as the specification derives them, and shows what
the parties show of them: public keys, seals, ciphertexts, tags and stamps, and all that belongs to a link with a corrupt end.
-/
noncomputable section
namespace Refine.Freshet.Whole.Links
open Common Rust Spec Prepare Classical Function
variable [Lock] {Y : Setting}

abbrev Key := Fin 32 → Fin 256
/-- A link by session, dealer and receiver. -/
abbrev At (Y : Setting) := Fin Y.U × Party Y × Party Y
/-- A new one-time key, a seal, a seal that was taken, the keys of a join, the ciphertexts of a dealing under a name and the shown keys, a tag or
stamp, the test of one, and a guess. -/
inductive Call (Y : Setting)
  | life (rest : Bytes) | «seal» (pk m : Bytes) | sealed (pk m σ : Bytes) | keys (κ : Fin Y.U) (l : Party Y) (rest : Bytes)
  | send (κ : Fin Y.U) (l : Party Y) (sid : Bytes) (aim : Party Y → Option Bytes) | tag (e : At Y) (stamped : Bool) (d : Bytes)
  | test (e : At Y) (stamped : Bool) (d x : Bytes) | guess (x : Bytes)
abbrev Call.Reply : Call Y → Type
  | .life _ | .«seal» .. => Option Bytes | .keys .. => Party Y → Bytes | .send .. => Party Y → Option (Bytes × Bytes)
  | .tag .. => Bytes | .test .. => Prop | .sealed .. | .guess _ => Unit
/-- The one-time keys, the sealed messages, the seeds of ML-KEM, name and secrets of each dealing, the tags that were given, and the guesses. Then the marks that two
keys have one digest, that a seal passed on a new message, that a decryption failed, that a guess named a secret or key, and that a tag passed on a new string. -/
structure Vault (Y : Setting) where
  (onces sealed : List (Bytes × Bytes)) (seeds : Fin Y.U → Party Y → Option (Party Y → Bytes))
  (sent : Fin Y.U → Party Y → Option (Bytes × (Party Y → Option Bytes))) (tagged : List (At Y × Bool × Bytes)) (tried : List Bytes)
  (twin forged failed named faked : Prop)
def Vault.start : Vault Y := ⟨[], [], fun _ _ => none, fun _ _ => none, [], [], False, False, False, False, False⟩
def Vault.Broken (v : Vault Y) : Prop := v.twin ∨ v.forged ∨ v.failed ∨ v.named ∨ v.faked
/-- The secret of a link and both keys, each behind the names of the link. -/
def hidden (O : Oracles) (sid : Bytes) (i l : ℕ) (secret : Bytes) : List Bytes := [pair sid i l ++ secret, link O sid i l secret, sieve O sid i l secret]
def tagOf (O : Oracles) (stamped : Bool) (k d : Bytes) : Bytes := if stamped then stamp O k d else echoTag O k d
/-- The key of a link to an honest party. -/
def Vault.key (v : Vault Y) (e : At Y) : Option Bytes :=
  if e.2.2 ∈ Y.C then none else (v.sent e.1 e.2.1).bind fun y => (y.2 e.2.2).map (link Y.O y.1 (e.2.1 + 1) (e.2.2 + 1))
/-- Dealer l encapsulates on the coins c to the shown key of a corrupt party and to the vault's key of an honest one. For an absent party the coins are the secret. -/
def Vault.wraps (v : Vault Y) (κ : Fin Y.U) (l : Party Y) (aim : Party Y → Option Bytes) (c : Party Y → Key) (m : Party Y) : Option (Bytes × Bytes) :=
  ((aim m).bind fun ek => if m ∈ Y.C then some ek else (v.seeds κ m).map (Y.O.kemKey <| · l)).elim (some ([], .ofFn (c m))) (Y.O.encaps · (.ofFn (c m)))
/-- The vault after a dealing with the ciphertexts and secrets y. -/
def Vault.sends (v : Vault Y) (κ : Fin Y.U) (l : Party Y) (sid : Bytes) (aim : Party Y → Option Bytes) (y : Party Y → Option (Bytes × Bytes)) : Vault Y :=
  { v with
    sent := update v.sent κ (update (v.sent κ) l (some (sid, fun m => (y m).map (·.2))))
    failed := v.failed ∨ ∃ m ∉ Y.C, (aim m).isSome ∧ ∃ s ∈ v.seeds κ m, ∃ z ∈ y m, Y.O.decaps (s l) z.1 ≠ z.2
    named := v.named ∨ ∃ m, ∃ z ∈ y m, ∃ x ∈ v.tried, x ∈ (hidden Y.O sid (l + 1) (m + 1) z.2).take (if m ∈ Y.C then 1 else 3) }
variable {Q : Type} {R : Q → Type}
def vault : (x : Call Y) → Vault Y → Prog Q R (x.Reply × Vault Y)
  | .life rest, v => (fun d : Dig => let k := Y.O.keygen 87 (fix 32 (bytesG Y.O "freshet/once" (.ofFn d ++ rest) 32))
      (k.map (·.1), { v with onces := v.onces ++ k.toList, twin := v.twin ∨ ∃ e ∈ v.onces, ∃ e' ∈ k, keyDig Y.O e.1 = keyDig Y.O e'.1 })) <$> sample (unif _)
  | .«seal» pk m, v => (fun r : Key => let σ := (v.onces.find? (·.1 = pk)).bind (Y.O.sign 87 ·.2 m r)
      (σ, { v with sealed := (σ.map fun _ => (pk, m)).toList ++ v.sealed })) <$> sample (unif _)
  | .sealed pk m σ, v => pure ((), { v with forged := v.forged ∨ pk ∈ v.onces.map (·.1) ∧ Y.O.verify 87 pk m σ = true ∧ (pk, m) ∉ v.sealed })
  | .keys κ l rest, v => if (v.seeds κ l).isSome then pure (fun _ => [], v) else
      (fun d : Dig => let s (i : Party Y) := bytesG Y.O "freshet/kem" (.ofFn d ++ rest ++ le 1 (i + 1)) 64
        (fun i => if i ∈ Y.C then s i else Y.O.kemKey (s i), { v with seeds := update v.seeds κ (update (v.seeds κ) l (some s)) })) <$> sample (unif _)
  | .send κ l sid aim, v => if l ∈ Y.C ∨ v.seeds κ l = none ∨ (v.sent κ l).isSome then pure (fun _ => none, v) else
      (fun c => let y := v.wraps κ l aim c
        (fun m => (y m).map fun z => (z.1, if m ∈ Y.C then z.2 else []), v.sends κ l sid aim y)) <$> sample (unif _)
  | .tag e b d, v => pure ((v.key e).elim ([], v) fun k => (tagOf Y.O b k d, { v with tagged := (e, b, d) :: v.tagged }))
  | .test e b d x, v => let ok := ∃ k ∈ v.key e, x = tagOf Y.O b k d
      pure (ok, { v with faked := v.faked ∨ ok ∧ (e, b, d) ∉ v.tagged })
  | .guess x, v => pure ((), { v with
      tried := x :: v.tried, named := v.named ∨ ∃ κ l, ∃ y ∈ v.sent κ l, ∃ m ∉ Y.C, ∃ z ∈ y.2 m, x ∈ hidden Y.O y.1 (l + 1) (m + 1) z })
/-- A user of the vault, beside the oracles Q. -/
abbrev User (Y : Setting) (Q : Type) (R : Q → Type) := Prog (Q ⊕ Call Y) (Two R Call.Reply)
def opened : (x : Q ⊕ Call Y) → Vault Y → Prog Q R (Two R Call.Reply x × Vault Y)
  | .inl z, v => (·, v) <$> call z
  | .inr x, v => vault x v
/-- The chance that the user breaks the vault. -/
def breaks (E : Env Q R) (B : User Y Q R Unit) : ℝ := E.Pr ((·.2.Broken) <$> B.serve opened .start)

end Refine.Freshet.Whole.Links
