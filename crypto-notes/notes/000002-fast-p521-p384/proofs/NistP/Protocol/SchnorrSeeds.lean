import NistP.Protocol.SchnorrSecurity
import NistP.Protocol.ByteGame
import Mathlib.Data.Set.Finite.List

/-!
# The security reduction for the Schnorr signature as it is specified

One theorem on forgers of byte strings against the executable functions `publicKey`, `sign` and `verify`
of `NistP.Protocol.SchnorrExec`, with keys and nonces derived from uniform seeds as the scheme says.
The hash function is one random oracle for all roles: a uniform table with values of `2 L + 32` bytes,
of which shorter values are prefixes, as for an extendable-output function. `L` is the length of a scalar.

The table is finite. For any bound `B`, messages have at most `B` bytes, and the table covers all strings
up to a length that leaves room for them; longer strings hash to zeros. A forger whose questions have
bounded length is covered by taking `B` large enough (a remark, not a theorem); the terms of the bound do
not depend on `B`.

The steps that hide seed and prefix are the usual ones for signatures in the manner of EdDSA (for one
user: Brendel, Cremers, Jackson and Zhao, ePrint 2020/823; as a general transform: Bellare, Davis and Di,
ePrint 2023/298). A forger that does not ask for the hash of a seed sees independent keys and prefixes; one
that does not ask for a string with a prefix sees independent nonces;
values of a table may be drawn when they are first asked for; and a repeated message is answered
from memory. What is left is the game of `NistP.Protocol.SchnorrGame`. The term `2 u (u + q) / 256^L`
pays for two equal seeds or prefixes and for a question that hits one.

As there, the forger is classical, no user is corrupted, a signature counts as given out by the value of
its key, the bound loses a factor `q` and a square root, and running time is not modelled. Signers sign
under their own keys. `verify` equals the verifier that decodes `R` (`verify_eq_verifyDecoded`).
Repeated messages and over-long questions cost the reduction no
step, so it costs two runs of `q` steps only for a forger that always ends within `q` steps. Hash values
of more than `2 L + 32` bytes, which only the batch verifier reads, are not given to the forger. The
reduction has no table: it takes a hash value from its tapes when the value is first asked for. The discrete
logarithm problem is assumed hard and not analysed, and nothing is proved of SHAKE256.
-/
namespace NistP.Curve.Schnorr
open Exec.Schnorr Finset ByteGame SchnorrGame
open scoped BigOperators

instance : Finite UInt8 := .of_injective UInt8.toFin fun _ _ h => UInt8.eq_of_toFin_eq h

/-- Strings of at most `n` bytes. -/
abbrev Short (n : ℕ) := {x : Bytes // x.length ≤ n}

noncomputable instance (n : ℕ) : Fintype (Short n) := (List.finite_length_le UInt8 n).fintype
noncomputable instance : Fintype Ctx := (List.finite_length_lt UInt8 256).fintype

/-- A context, and a message of at most `B` bytes. -/
abbrev Msg (B : ℕ) := Ctx × Short B

variable (C : Curve) (S : Suite) (B : ℕ) {U : Type}

/-- Strings of `L` bytes, as numbers. -/
abbrev Seed := Fin (256 ^ C.bytes)

instance : Nonempty (Seed C) := ⟨⟨0, by positivity⟩⟩

/-- Strings of `2 L + 32` bytes, as the first `L + 32` and the last `L`. -/
abbrev Out := Wide C × Seed C

/-- The strings on which the hash function is random. All that the scheme hashes for keys and for
messages of at most `B` bytes is among them. -/
abbrev Dom := Short (S.label.length + 258 + (2 * C.bytes + 2) + B)

/-- The users of the scheme, with their seeds: the functions of `NistP.Protocol.SchnorrExec`. -/
def users (seed : U → Bytes) : World U (Msg B) where
  hash x := S.xof x (wide C.toParams + C.bytes)
  pk j := publicKey C.toParams S (seed j)
  sign j m := sign C.toParams S (seed j) (publicKey C.toParams S (seed j)) m.1 m.2
  accepts j m sig := verify C.toParams S (publicKey C.toParams S (seed j)) m.1 m.2 sig = true

variable {C S B}

def outBytes (o : Out C) : Bytes := beBytes (wide C.toParams) o.1 ++ beBytes C.bytes o.2

/-- The value of a table at any string: zero outside its domain. -/
def valueAt (O : Dom C S B → Out C) (x : Bytes) : Out C :=
  if h : x.length ≤ _ then O ⟨x, h⟩ else (⟨0, by positivity⟩, ⟨0, by positivity⟩)

/-- The suite whose hash function is read from the table `O`; shorter values are prefixes. -/
def tableSuite (O : Dom C S B → Out C) : Suite :=
  { S with xof := fun x len => (outBytes (valueAt O x)).take len }

/-- The suite `T` takes its keys and nonces from the table `O` as `tableSuite O` does, and its challenges through `φ`. -/
structure Reads (φ : Wide C → C.S) (O : Dom C S B → Out C) (T : Suite) : Prop where
  key : ∀ x, Exec.Schnorr.hash T 0 [] x (wide C.toParams + C.bytes) = outBytes (valueAt O (hashInput S 0 [] x))
  nonce : ∀ ctx x, Exec.Schnorr.hash T 1 ctx x (wide C.toParams) =
    beBytes (wide C.toParams) (valueAt O (hashInput S 1 ctx x)).1
  challenge : ∀ ctx x, (scalar C.toParams (Exec.Schnorr.hash T 2 ctx x (wide C.toParams)) : C.S) =
    φ (valueAt O (hashInput S 2 ctx x)).1

/-- The users of the suite `T`, with hash questions answered from the table `O`. -/
def usersOn (O : Dom C S B → Out C) (T : Suite) (seed : U → Bytes) : World U (Msg B) :=
  { users C T B seed with hash := fun x => outBytes (valueAt O x) }

variable (C S) in
/-- The scheme on points with hash values of `2 L + 32` bytes, of which the first `L + 32` give the challenge through `φ`. -/
def schemeOut (φ : Wide C → C.S) : Scheme (Ctx × Bytes) Bytes (Out C) C.S C.Point :=
  ⟨C.G, (scheme C S).enc, fun o => φ o.1⟩

variable (S) in
/-- A forger of byte strings as one for the game on points. It answers a repeated message from its memory of
signatures. -/
noncomputable def translate [DecidableEq U] :
    Forger U (Msg B) → (U × Msg B → Option (C.Point × C.S)) →
      Prog U (Ctx × Bytes) Bytes (Out C) C.S C.Point
  | .hash x next, memo =>
    if x.length ≤ S.label.length + 258 + (2 * C.bytes + 2) + B then
      .hash x fun v => translate (next (outBytes v)) memo
    else translate (next (outBytes (C := C) (⟨0, by positivity⟩, ⟨0, by positivity⟩))) memo
  | .sign j m next, memo =>
    match memo (j, m) with
    | some y => translate (next (encodeSig C y.1 y.2)) memo
    | none => .sign j (m.1, m.2) fun R s =>
        translate (next (encodeSig C R s)) (Function.update memo (j, m) (some (R, s)))
  | .forge j m sig, _ => .forge j (m.1, m.2) ((C.decodeC (sig.take (C.bytes + 1))).getD 0)
      (beNat (sig.drop (C.bytes + 1)) : ℕ)

/-! ## The games in between -/

/-- The string that is hashed for a challenge. -/
private def chalStr (A R : C.Point) (m : Msg B) : Bytes :=
  hashInput S 2 m.1 (C.encodeC R ++ C.encodeC A ++ m.2)

/-- Keys and nonces from given values, challenges from the table. -/
private noncomputable def mix (φ : Wide C → C.S) (O : Dom C S B → Out C) (key : U → Wide C) (nonce : U × Msg B → Wide C) :
    World U (Msg B) where
  hash x := outBytes (valueAt O x)
  pk j := C.encodeC (reduceNz (key j) • C.G)
  sign j m :=
    let r := reduceNz (nonce (j, m))
    encodeSig C (r • C.G) (r + φ
      (valueAt O (chalStr (S := S) (reduceNz (key j) • C.G) (r • C.G) m)).1 * reduceNz (key j))
  accepts j m sig := ∃ R s, R ≠ 0 ∧ sig = encodeSig C R s ∧ s • C.G = R + φ
      (valueAt O (chalStr (S := S) (reduceNz (key j) • C.G) R m)).1 • reduceNz (key j) • C.G

variable {φ : Wide C → C.S}

private theorem length_encodeC_le (P : C.Point) : (C.encodeC P).length ≤ C.bytes + 1 := by
  by_cases h : P = 0
  · simp [h]
  · exact (length_encodeC h).le

private def seedPt (s : Seed C) : Dom C S B :=
  ⟨hashInput S 0 [] (beBytes C.bytes s), by simp [hashInput]; omega⟩

private noncomputable def noncePt (key : Wide C) (s : Seed C) (m : Msg B) : Dom C S B :=
  ⟨hashInput S 1 m.1 (beBytes C.bytes s ++ C.encodeC (reduceNz key • C.G) ++ m.2), by
    have := length_encodeC_le (reduceNz key • C.G)
    have := m.1.2
    have := m.2.2
    simp [hashInput]; omega⟩

private def chalPt (A R : C.Point) (m : Msg B) : Dom C S B :=
  ⟨chalStr (S := S) A R m, by
    have := length_encodeC_le A
    have := length_encodeC_le R
    have := m.1.2
    have := m.2.2
    simp [chalStr, hashInput]; omega⟩

private theorem valueAt_val (O : Dom C S B → Out C) (d : Dom C S B) : valueAt O d.1 = O d :=
  dite_eq_left d.2

private theorem valueAt_chal (O : Dom C S B → Out C) (A R : C.Point) (m : Msg B) :
    valueAt O (chalStr (S := S) A R m) = O (chalPt A R m) := valueAt_val O (chalPt A R m)

private theorem take_wide (o : Out C) :
    (outBytes o).take (wide C.toParams) = beBytes (wide C.toParams) o.1 := List.take_left' (by simp)

private theorem take_all (o : Out C) : (outBytes o).take (wide C.toParams + C.bytes) = outBytes o :=
  List.take_of_length_le (by simp [outBytes])

private theorem reduceNz_ne (h : Wide C) : reduceNz h ≠ 0 := nz_cast_ne_zero _

private theorem hash_table (O : Dom C S B → Out C) (role : UInt8) (ctx data : Bytes) (len : ℕ) :
    Exec.Schnorr.hash (tableSuite O) role ctx data len =
      (outBytes (valueAt O (hashInput S role ctx data))).take len := rfl

private theorem users_eq {O : Dom C S B → Out C} {T : Suite} (hT : Reads φ O T) (s : U → Seed C) :
    usersOn O T (fun j => beBytes C.bytes (s j)) =
      mix φ O (fun j => (O (seedPt (s j))).1)
        fun i => (O (noncePt (O (seedPt (s i.1))).1 (O (seedPt (s i.1))).2 i.2)).1 := by
  have he (j) : expand C.toParams T (beBytes C.bytes (s j)) = outBytes (O (seedPt (s j))) :=
    (hT.key _).trans (congrArg outBytes (valueAt_val O (seedPt (s j))))
  have ha (j) : secret C T (beBytes C.bytes (s j)) = reduceNz (O (seedPt (s j))).1 := by
    rw [secret, secretScalar, he, take_wide, reduceNz]
  have hc (A R : C.Point) (m : Msg B) : chal C T R A m.1 m.2 =
      φ (valueAt O (chalStr (S := S) A R m)).1 :=
    hT.challenge ..
  ext1
  · rfl
  · exact funext fun j => by simp only [usersOn, users, mix, publicKey_eq, ha]
  · funext j m
    obtain ⟨r, -, e, hs⟩ := sign_eq (C := C) (S := T) (beBytes C.bytes (s j))
      (publicKey C.toParams T (beBytes C.bytes (s j))) m.1 m.2
    have hp : noncePrefix C.toParams T (beBytes C.bytes (s j)) =
        beBytes C.bytes (O (seedPt (s j))).2 := by
      rw [noncePrefix, he]; exact List.drop_left' (by simp)
    have hr : r = reduceNz (O (noncePt (O (seedPt (s j))).1 (O (seedPt (s j))).2 m)).1 := by
      rw [← valueAt_val O, e, nonce, hp, publicKey_eq, ha, hT.nonce]
      simp only [noncePt, reduceNz]
    simp only [usersOn, users, mix]
    rw [hs, publicKey_eq, ha, ← hc, ← hr, chal]
  · funext j m sig
    simp only [usersOn, users, mix, publicKey_eq, ha, verify_iff, ← hc]
    refine propext ⟨?_, fun ⟨R, t, hR, e, h⟩ =>
      ⟨_, R, t, ⟨smul_ne_zero (reduceNz_ne _) C.G_ne_zero, hR, rfl, e⟩, h⟩⟩
    rintro ⟨A, R, t, hp, h⟩
    obtain rfl := encodeC_injective hp.pk_eq
    exact ⟨R, t, hp.R_ne, hp.sig_eq, h⟩

private theorem valueAt_congr (O O' : Dom C S B → Out C) (x : Bytes)
    (h : ∀ d : Dom C S B, d.1 = x → O d = O' d) : outBytes (valueAt O x) = outBytes (valueAt O' x) := by
  unfold valueAt; split
  · rw [h _ rfl]
  · rfl

private theorem mix_extend {I : Type} {ι : I → Dom C S B} (h : ∀ i A R m, ι i ≠ chalPt A R m)
    (O : Dom C S B → Out C) (N : I → Out C) (key : U → Wide C) (nonce : U × Msg B → Wide C) :
    mix φ (ι.extend N O) key nonce =
      { mix φ O key nonce with hash := fun x => outBytes (valueAt (ι.extend N O) x) } := by
  have e (A R m) : ι.extend N O (chalPt A R m) = O (chalPt A R m) :=
    Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => h i A R m hi
  simp only [mix, valueAt_chal, e]

/-- A tuple of uniform values has a repetition, or a given value, with small probability. -/
private theorem pr_seeds {u : ℕ} :
    pr (fun s : Fin u → Seed C => ¬ s.Injective) ≤ u * (u / 256 ^ C.bytes) ∧
    ∀ t, pr (fun s : Fin u → Seed C => ∃ j, s j = t) ≤ u / 256 ^ C.bytes := by
  have one (t : Seed C) : pr (fun r : Seed C => r = t) = 1 / 256 ^ C.bytes := by
    rw [pr_eq_card]; simp [filter_eq']
  have all {α : Type} [Fintype α] {p : Fin u → α → Prop} {γ : ℝ} (h : ∀ j, pr (p j) ≤ γ) :
      pr (fun a => ∃ j, p j a) ≤ u * γ := by
    simpa using pr_exists_mem_le h (List.finRange u)
  refine ⟨le_trans (pr_mono (q := fun s => ∃ i j, i ≠ j ∧ s i = s j) fun s h => ?_)
    (all fun i => (all (γ := 1 / 256 ^ C.bytes) fun j => ?_).trans (by rw [mul_one_div])), fun t =>
    (all (γ := 1 / 256 ^ C.bytes) fun j => ?_).trans (by rw [mul_one_div])⟩
  · by_contra hn
    exact h fun i j e => by_contra fun hij => hn ⟨i, j, hij, e⟩
  · by_cases hij : i = j
    · simp [hij, pr, ind]
    · rw [pr, expect_update i, expect_comm]
      refine expect_le univ_nonempty fun s _ => (one (s j) ▸ le_of_eq ?_)
      simp [pr, hij, Function.update_of_ne (Ne.symm hij)]
  · exact ((expect_apply_coord j fun r => ind (r = t)).trans (one t)).le

private theorem seed_inj {s t : Seed C} (h : beBytes C.bytes s = beBytes C.bytes t) : s = t :=
  Fin.ext (beBytes_inj s.2 t.2 h)

private theorem pr_hidden {u : ℕ} {I : Type} (ι : (Fin u → Seed C) → I → Dom C S B) (user : I → Fin u)
    (h : ∀ s s' i i', ι s i = ι s' i' → s (user i) = s' (user i')) (x : Bytes) :
    pr (fun s => ∃ i, (ι s i).1 = x) ≤ u / 256 ^ C.bytes := by
  by_cases hx : ∃ s i, (ι s i).1 = x
  · obtain ⟨s', i', rfl⟩ := hx
    exact (pr_mono fun s ⟨i, hi⟩ => ⟨_, h _ _ _ _ (Subtype.ext hi)⟩).trans (pr_seeds.2 _)
  · refine le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)
    simp only [not_exists] at hx
    simp [pr, ind, hx]

private theorem noncePt_inj {k k' : Wide C} {s s' : Seed C} {m m' : Msg B}
    (h : noncePt (S := S) k s m = noncePt k' s' m') : s = s' ∧ m = m' := by
  obtain ⟨-, e1, e2⟩ := hashInput_inj m.1.2 m'.1.2 (congrArg Subtype.val h)
  rw [List.append_assoc, List.append_assoc] at e2
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by simp)
  exact ⟨seed_inj e3, Prod.ext (Subtype.ext e1) (Subtype.ext (encodeC_append_inj e4).2)⟩

private theorem nil_lt : ([] : Bytes).length < 256 := by decide

private theorem seedPt_inj {s t : Seed C} (h : (seedPt s : Dom C S B) = seedPt t) : s = t :=
  seed_inj (hashInput_inj (S := S) (role := 0) (role' := 0) nil_lt nil_lt (congrArg Subtype.val h)).2.2

private theorem roles_ne (s t : Seed C) (k : Wide C) (A R : C.Point) (m m' : Msg B) :
    (seedPt s : Dom C S B) ≠ noncePt k t m ∧ (seedPt s : Dom C S B) ≠ chalPt A R m ∧
      (noncePt k t m : Dom C S B) ≠ chalPt A R m' := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> replace h := congrArg Subtype.val h <;>
    simp only [seedPt, noncePt, chalPt, chalStr] at h
  exacts [absurd (hashInput_inj nil_lt m.1.2 h).1 (by decide),
    absurd (hashInput_inj nil_lt m.1.2 h).1 (by decide), absurd (hashInput_inj m.1.2 m'.1.2 h).1 (by decide)]

private theorem expect_pairs {I α β : Type} [Fintype I] [DecidableEq I] [Fintype α] [Fintype β]
    (g : (I → α × β) → ℝ) : 𝔼 N, g N = 𝔼 a : I → α, 𝔼 b : I → β, g fun i => (a i, b i) := by
  rw [← expect_prod fun x : (I → α) × (I → β) => g fun i => (x.1 i, x.2 i)]
  exact Fintype.expect_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

section
variable {u : ℕ} (qs q : ℕ) (forger : (Fin u → Bytes) → Forger (Fin u) (Msg B))
  {T : (Dom C S B → Out C) → Suite}

/-- The seeds stay hidden: what is derived from them is as good as independent. -/
private theorem seeds_hidden (hT : ∀ O, Reads φ O (T O)) :
    𝔼 s : Fin u → Seed C, 𝔼 O : Dom C S B → Out C,
        ind (ByteGame.Forges (usersOn O (T O) fun j => beBytes C.bytes (s j)) qs q forger) ≤
      𝔼 O : Dom C S B → Out C, 𝔼 N : Fin u → Out C, ind (ByteGame.Forges
        (mix φ O (fun j => (N j).1) fun i => (O (noncePt (N i.1).1 (N i.1).2 i.2)).1) qs q forger) +
      u * (u / 256 ^ C.bytes) + q * (u / 256 ^ C.bytes) := by
  simp only [users_eq (hT _)]
  refine hidden_points (·.1) (fun O x => outBytes (valueAt O x)) valueAt_congr
    (fun (s : Fin u → Seed C) j => (seedPt (s j) : Dom C S B))
    (fun O N => mix φ O (fun j => (N j).1) fun i => (O (noncePt (N i.1).1 (N i.1).2 i.2)).1)
    (fun _ _ => rfl) (fun s O N => ?_)
    ((pr_mono fun s h hs => h fun i j e => hs (seedPt_inj e)).trans pr_seeds.1)
    (pr_hidden _ id fun s s' i j e => seedPt_inj e) qs q forger
  have e (k t m) : Function.extend (fun j => seedPt (s j)) N O (noncePt k t m) = O (noncePt k t m) :=
    Function.extend_apply' _ _ _ fun ⟨j, h⟩ => (roles_ne _ _ _ 0 0 m m).1 h
  simp only [e]
  exact mix_extend (fun i A R m => (roles_ne _ (s i) (N i).1 A R m m).2.1) _ _ _ _

/-- The prefixes stay hidden: the nonces are as good as independent. -/
private theorem prefixes_hidden (key : Fin u → Wide C) :
    𝔼 s : Fin u → Seed C, 𝔼 O : Dom C S B → Out C, ind (ByteGame.Forges
        (mix φ O key fun i => (O (noncePt (key i.1) (s i.1) i.2)).1) qs q forger) ≤
      𝔼 O : Dom C S B → Out C, 𝔼 N : Fin u × Msg B → Out C,
        ind (ByteGame.Forges (mix φ O key fun i => (N i).1) qs q forger) +
      u * (u / 256 ^ C.bytes) + q * (u / 256 ^ C.bytes) := by
  refine hidden_points (·.1) (fun O x => outBytes (valueAt O x)) valueAt_congr
    (fun (s : Fin u → Seed C) (i : Fin u × Msg B) => (noncePt (key i.1) (s i.1) i.2 : Dom C S B))
    (fun O N => mix φ O key fun i => (N i).1) (fun _ _ => rfl) (fun s _ _ => ?_) ?_ ?_ qs q forger
  · exact mix_extend (I := Fin u × Msg B) (fun i A R m => (roles_ne (s i.1) _ _ A R i.2 m).2.2) _ _ _ _
  · refine (pr_mono fun s h hs => h fun i j e => ?_).trans (pr_seeds (C := C) (u := u)).1
    exact Prod.ext (hs (noncePt_inj e).1) (noncePt_inj e).2
  · exact pr_hidden _ (·.1) fun _ _ _ _ e => (noncePt_inj e).1

private theorem users_le_mix (hT : ∀ O, Reads φ O (T O)) :
    𝔼 s : Fin u → Seed C, 𝔼 O : Dom C S B → Out C,
        ind (ByteGame.Forges (usersOn O (T O) fun j => beBytes C.bytes (s j)) qs q forger) ≤
      𝔼 key : Fin u → Wide C, 𝔼 O : Dom C S B → Out C, 𝔼 N : Fin u × Msg B → Out C,
        ind (ByteGame.Forges (mix φ O key fun i => (N i).1) qs q forger) +
      2 * u * (u + q) / 256 ^ C.bytes := by
  have h1 := seeds_hidden qs q forger hT
  have h3 := expect_le_expect (s := univ) fun key _ => prefixes_hidden (C := C) (S := S) (φ := φ) qs q forger key
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_const] at h3
  rw [expect_comm (s := (univ : Finset (Dom C S B → Out C))), expect_pairs (I := Fin u) (α := Wide C)] at h1
  refine h1.trans ((add_le_add_left (add_le_add_left h3 _) _).trans (le_of_eq ?_))
  ring

end

/-! ## From tables to answers that are drawn when asked for -/
section
open Classical

private abbrev Conf (C : Curve) (U : Type) := Config U (Ctx × Bytes) Bytes (Out C) C.S C.Point

private noncomputable def look (log : List (Entry Bytes (Out C))) (x : Bytes) :
    Option (Entry Bytes (Out C)) := log.find? fun e => e.x = x

/-- The table `H` with the values of the log written in. -/
private noncomputable def table (log : List (Entry Bytes (Out C)))
    (H : Dom C S B → Out C) (d : Dom C S B) : Out C := ((look log d.1).map (·.h)).getD (H d)

private theorem look_ask (c : Conf C U) (x : Bytes) (h : Out C) :
    look (ask c x h).2 x = some (ask c x h).1 ∧
      ∀ y e, look c.log y = some e → look (ask c x h).2 y = some e := by
  unfold ask
  split
  · rename_i e he; exact ⟨he, fun _ _ => id⟩
  · rename_i he
    refine ⟨by simp [look], fun y e hy => ?_⟩
    have : x ≠ y := by rintro rfl; exact nomatch he.symm.trans hy
    simpa [look, this] using hy

private theorem expect_ask (c : Conf C U) (d : Dom C S B)
    (g : (Dom C S B → Out C) → ℝ) :
    𝔼 H, g (table c.log H) = 𝔼 h, 𝔼 H, g (table (ask c d.1 h).2 H) := by
  cases he : lookup c d.1 with
  | some e => simp [ask, he]
  | none =>
    rw [expect_update d]
    refine expect_congr rfl fun h _ => expect_congr rfl fun H _ => congrArg g (funext fun d' => ?_)
    have he' : look c.log d.1 = none := he
    by_cases hd : d' = d
    · subst hd
      simp only [table, he', ask, he]
      simp [look]
    · have : d.1 ≠ d'.1 := fun e => hd (Subtype.ext e.symm)
      simp [table, ask, he, look, this, Function.update_of_ne hd]

variable (S φ) (key : U → Wide C) (qs : ℕ)

private noncomputable def next (c : Conf C U) (t : Out C × Wide C) : Conf C U :=
  step (schemeOut C S φ) (fun j => reduceNz (key j) • C.G) qs
    (realSigner (schemeOut C S φ) fun j => reduceNz (key j)) c (t.1, reduceNz t.2)

/-- The probability of a win within `f` more steps. -/
private noncomputable def chance (f : ℕ) (c : Conf C U) : ℝ :=
  pr fun tape : Fin f → Out C × Wide C => Won ((List.ofFn tape).foldl (next S φ key qs) c)

variable {S φ key qs}

private theorem chance_succ (f : ℕ) (c : Conf C U) :
    chance S φ key qs (f + 1) c = 𝔼 h, 𝔼 w, chance S φ key qs f (next S φ key qs c (h, w)) := by
  rw [chance, pr, expect_tape_succ, expect_prod]
  simp [chance, pr, List.ofFn_succ]

private theorem won_next {c : Conf C U} (h : Won c) (t : Out C × Wide C) : Won (next S φ key qs c t) := by
  obtain ⟨j, m, R, s, e, h⟩ := h
  exact ⟨j, m, R, s, e, by simp [next, step, h]⟩

private theorem chance_of_won (f : ℕ) {c : Conf C U} (h : Won c) : chance S φ key qs f c = 1 := by
  induction f generalizing c with
  | zero => simp [chance, pr, ind_of h]
  | succ f ih => simp [chance_succ, ih (won_next h _)]

private theorem chance_mono (f : ℕ) (c : Conf C U) : chance S φ key qs f c ≤ chance S φ key qs (f + 1) c := by
  induction f generalizing c with
  | zero =>
    by_cases h : Won c
    · rw [chance_of_won _ h, chance_of_won _ h]
    · exact le_trans (by simp [chance, pr, ind_of_not h]) (pr_nonneg _)
  | succ f ih =>
    rw [chance_succ, chance_succ]
    exact expect_le_expect fun _ _ => expect_le_expect fun _ _ => ih _

variable (S φ key) in
/-- What the forger remembers are the signatures made with the nonces `used`. -/
private def Remembers (log : List (Entry Bytes (Out C))) (memo : U × Msg B → Option (C.Point × C.S))
    (used : U × Msg B → Option (Wide C)) : Prop :=
  ∀ i, (memo i = none → used i = none) ∧ ∀ y, memo i = some y → ∃ w e, used i = some w ∧
    look log (chalStr (S := S) (reduceNz (key i.1) • C.G) (reduceNz w • C.G) i.2) = some e ∧
    y = (reduceNz w • C.G, reduceNz w + φ e.h.1 * reduceNz (key i.1))

private theorem table_of_look {log : List (Entry Bytes (Out C))}
    {d : Dom C S B} {e : Entry Bytes (Out C)} (h : look log d.1 = some e) (H : Dom C S B → Out C) :
    table log H d = e.h := by simp [table, h]

private theorem mix_sign {log : List (Entry Bytes (Out C))}
    {nonce : U × Msg B → Wide C} {j : U} {m : Msg B} {w : Wide C} {e : Entry Bytes (Out C)}
    (hw : nonce (j, m) = w)
    (he : look log (chalStr (S := S) (reduceNz (key j) • C.G) (reduceNz w • C.G) m) = some e)
    (H : Dom C S B → Out C) : (mix φ (table log H) key nonce).sign j m =
      encodeSig C (reduceNz w • C.G) (reduceNz w + φ e.h.1 * reduceNz (key j)) := by
  simp only [mix, hw, valueAt_chal, table_of_look (d := chalPt _ _ _) he]

private theorem mix_le_chance [Fintype U] [DecidableEq U] (f : ℕ) (p : Forger U (Msg B))
    {memo : U × Msg B → Option (C.Point × C.S)} {used : U × Msg B → Option (Wide C)} {c : Conf C U}
    {l : List (Bytes × Msg B × Bytes)} (hc : c.status = .running (translate S p memo))
    (hl : c.signed.length ≤ l.length)
    (hs : ∀ (A : C.Point) (m : Msg B) R s, (A, (m.1, m.2.1), R, s) ∈ c.signed →
      (C.encodeC A, m, encodeSig C R s) ∈ l)
    (hm : Remembers S φ key c.log memo used) :
    𝔼 N : U × Msg B → Wide C, 𝔼 H : Dom C S B → Out C, ind (Wins (mix φ (table c.log H) key fun i => (used i).getD (N i))
      qs f p l) ≤ chance S φ key qs f c := by
  induction f generalizing p memo used c l with
  | zero => exact le_trans (by simp [Wins, ind]) (pr_nonneg _)
  | succ f ih =>
    have keep (x h) : Remembers S φ key (ask c x h).2 memo used := fun i => ⟨(hm i).1, fun y hy =>
      let ⟨w, e, h1, h2, h3⟩ := (hm i).2 y hy
      ⟨w, e, h1, (look_ask c x h).2 _ _ h2, h3⟩⟩
    cases p with
    | hash x k =>
      rw [translate] at hc
      split at hc
      · rename_i hx
        rw [chance_succ]
        rw [expect_congr rfl fun (N : U × Msg B → Wide C) _ => expect_ask c ⟨x, hx⟩ fun O =>
          ind (Wins (mix φ O key fun i => (used i).getD (N i)) qs (f + 1) (.hash x k) l), expect_comm]
        refine expect_le_expect fun h _ => le_expect univ_nonempty fun w _ => ?_
        have e : next S φ key qs c (h, w) = ⟨.running (translate S
            (k (outBytes (ask c x h).1.h)) memo), (ask c x h).2, c.signed, c.time + 1⟩ := by
          simp only [next, step, hc]
        rw [e]
        refine le_trans (le_of_eq ?_) (ih _ rfl hl hs (keep x h))
        refine expect_congr rfl fun N _ => expect_congr rfl fun H _ => ?_
        rw [Wins, ← table_of_look (d := ⟨x, hx⟩) (look_ask c x h).1 H, ← valueAt_val (table _ H)]
        rfl
      · rename_i hx
        refine le_trans (le_of_eq ?_) ((ih _ hc hl hs hm).trans (chance_mono f c))
        simp only [Wins, mix, valueAt, hx, dite_false]
    | sign j m k =>
      by_cases hq : l.length < qs
      swap
      · exact le_trans (by simp [Wins, ind, hq]) (pr_nonneg _)
      rw [translate] at hc
      split at hc
      · rename_i y hy
        obtain ⟨w, e, h1, h2, rfl⟩ := (hm _).2 y hy
        refine le_trans (le_of_eq ?_) ((ih (l := (C.encodeC (reduceNz (key j) • C.G), m, encodeSig C
          (reduceNz w • C.G) (reduceNz w + φ e.h.1 * reduceNz (key j))) :: l) _ hc (hl.trans (Nat.le_succ _))
          (fun A m R s h => List.mem_cons_of_mem _ (hs A m R s h)) hm).trans (chance_mono f c))
        refine expect_congr rfl fun N _ => expect_congr rfl fun H _ => ?_
        rw [Wins, and_iff_right hq, mix_sign (w := w) (by simp [h1]) h2]
        rfl
      · rename_i hy
        rw [chance_succ, expect_comm (s := (univ : Finset (Out C))), expect_update (j, m)]
        refine expect_le_expect fun w _ => ?_
        set A := reduceNz (key j) • C.G with hA
        set R := reduceNz w • C.G with hR
        rw [expect_congr rfl fun (N : U × Msg B → Wide C) _ => expect_ask c (chalPt A R m) fun O =>
          ind (Wins (mix φ O key fun i => (used i).getD (Function.update N (j, m) w i)) qs (f + 1)
            (.sign j m k) l), expect_comm]
        refine expect_le_expect fun h _ => ?_
        set a := ask c (chalStr (S := S) A R m) h with ha
        set s := reduceNz w + φ a.1.h.1 * reduceNz (key j) with hs'
        have e : next S φ key qs c (h, w) = ⟨.running (translate S (k (encodeSig C R s))
            (Function.update memo (j, m) (some (R, s)))), a.2, (A, (m.1, m.2.1), R, s) :: c.signed,
            c.time + 1⟩ := by
          simp only [next, step, hc, hl.trans_lt hq, ite_true, realSigner]
          rfl
        rw [e]
        have hu (N : U × Msg B → Wide C) : (fun i => (used i).getD (Function.update N (j, m) w i)) =
            fun i => (Function.update used (j, m) (some w) i).getD (N i) := by
          funext i
          by_cases hi : i = (j, m)
          · simp [hi, (hm _).1 hy]
          · simp [Function.update_of_ne hi]
        refine le_trans (le_of_eq ?_) (ih (l := (C.encodeC A, m, encodeSig C R s) :: l)
          (used := Function.update used (j, m) (some w)) _ rfl (Nat.succ_le_succ hl) ?_ ?_)
        · refine expect_congr rfl fun N _ => expect_congr rfl fun H _ => ?_
          rw [hu, Wins, and_iff_right hq, show ask c (chalPt A R m).1 h = a from rfl,
            mix_sign (w := w) (log := a.2) (by simp) (look_ask c _ h).1]
          rfl
        · intro A' m' R' s' h'
          rcases List.mem_cons.1 h' with h' | h'
          · simp only [Prod.mk.injEq] at h'
            obtain ⟨rfl, ⟨e1, e2⟩, rfl, rfl⟩ := h'
            obtain rfl : m' = m := Prod.ext e1 (Subtype.ext e2)
            exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hs _ _ _ _ h')
        · intro i
          by_cases hi : i = (j, m)
          · subst hi
            simp only [Function.update_self, reduceCtorEq, false_imp_iff, true_and, Option.some.injEq]
            rintro _ rfl
            exact ⟨w, a.1, rfl, (look_ask c _ h).1, rfl⟩
          · simp only [Function.update_of_ne hi]
            exact keep _ h i
    | forge j m sig =>
      rw [translate] at hc
      generalize hR : (C.decodeC (sig.take (C.bytes + 1))).getD 0 = R at hc
      generalize ht : ((beNat (sig.drop (C.bytes + 1)) : ℕ) : C.S) = s at hc
      rw [chance_succ]
      rw [expect_congr rfl fun (N : U × Msg B → Wide C) _ =>
        expect_ask c (chalPt (reduceNz (key j) • C.G) R m) fun O =>
          ind (Wins (mix φ O key fun i => (used i).getD (N i)) qs (f + 1) (.forge j m sig) l), expect_comm]
      refine expect_le_expect fun h _ => le_expect univ_nonempty fun w _ =>
        expect_le univ_nonempty fun N _ => expect_le univ_nonempty fun H _ => ?_
      by_cases hw : Wins (mix φ (table (ask c (chalPt (S := S) (reduceNz (key j) • C.G) R m).1 h).2 H)
        key
        fun i => (used i).getD (N i)) qs (f + 1) (.forge j m sig) l
      swap
      · rw [ind_of_not hw]; exact pr_nonneg _
      rw [ind_of hw, chance_of_won]
      obtain ⟨⟨R', s', h0, rfl, he⟩, hn⟩ := hw
      rw [take_encodeSig h0, decodeC_eq_some_iff.2 ⟨h0, rfl⟩] at hR
      rw [drop_encodeSig h0, ZMod.natCast_zmod_val] at ht
      subst ht
      obtain rfl : R' = R := hR
      rw [valueAt_chal, table_of_look (look_ask c _ h).1] at he
      simp only [next, step, hc]
      exact ⟨j, _, R', s', _, ite_eq_left ⟨fun hm => hn (hs _ _ _ _ hm), he⟩⟩

end

/-! ## The reduction -/

open Classical in
/-- The bound of `reduction_reduced` for hash values of `2 L + 32` bytes. -/
private theorem reduction_out {δ : ℝ} (hδ : ∀ k, pr (fun h => φ h = k) ≤ δ) {u : ℕ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] (forger : Ω → (Fin u → C.Point) →
      Prog (Fin u) (Ctx × Bytes) Bytes (Out C) C.S C.Point) (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : ((Fin u → Wide C) × Ω) × (Fin q → Out C × Wide C) =>
        SchnorrGame.Forges (schemeOut C S φ) (fun j => reduceNz (x.1.1 j)) qs
          (forger x.1.2 fun j => reduceNz (x.1.1 j) • C.G) fun i => ((x.2 i).1, reduceNz (x.2 i).2)) ≤
      qs * q / C.n + q * δ +
        √(q * pr fun x : (C.S × (Fin u → C.S) × Ω) × (Fin q → Out C × C.S) × (Fin q → Out C × C.S) =>
          reduce (schemeOut C S φ) (x.1.1 • C.G) x.1.2.1 qs (forger x.1.2.2) x.2.1 x.2.2 =
            some x.1.1) + (u + q) * (1 / 2 ^ 256 + 1 / C.n) := by
  have one (p : C.S → Prop) : pr (fun h : Wide C => p (reduceNz h)) ≤ pr p + (1 / 2 ^ 256 + 1 / C.n) :=
    (pr_nz_scalar_le p).trans (by linarith [wide_loss_le (C := C)])
  have same {α : Type} [Fintype α] (p : α → Prop) : pr (fun a => p (id a)) ≤ pr p + 0 := by simp
  have := pr_prod_le (pr_prod_le (pr_draws_le _ one u) same)
    (pr_draws_le (Prod.map id reduceNz) (pr_prod_le same one) q)
    fun x : ((Fin u → C.S) × Ω) × (Fin q → Out C × C.S) =>
      SchnorrGame.Forges (schemeOut C S φ) x.1.1 qs (forger x.1.2 fun j => x.1.1 j • C.G) x.2
  refine this.trans (add_le_add ?_ (le_of_eq (by ring)))
  have := SchnorrGame.reduction (S := schemeOut C S φ) C.G_ne_zero (scheme_prefixed (S := S))
    (fun k => le_trans (le_of_eq (by simp [schemeOut, pr, expect_prod])) (hδ k)) forger qs hq
  rw [ZMod.card] at this
  convert this <;> rfl

open Classical in
/-- The reduction: given the point `X`, it runs the forger twice, on the encodings of the keys
`X + t j G`, and solves for the logarithm of `X`. Its coins are `t` and two tapes, with a hash value and a
scalar for each step. -/
noncomputable def findLog (S : Suite) {u q : ℕ} (forger : (Fin u → Bytes) → Forger (Fin u) (Msg B)) (qs : ℕ)
    (X : C.Point) (t : Fin u → C.S) (tape tape' : Fin q → Out C × C.S) : Option C.S :=
  reduce (schemeOut C S (scheme C S).φ) X t qs
    (fun A => translate S (forger fun j => C.encodeC (A j)) fun _ => none) tape tape'

open Classical in
/-- The same reduction for challenges through `φ`. -/
noncomputable def findLogOf (S : Suite) (φ : Wide C → C.S) {u q : ℕ}
    (forger : (Fin u → Bytes) → Forger (Fin u) (Msg B)) (qs : ℕ) (X : C.Point) (t : Fin u → C.S)
    (tape tape' : Fin q → Out C × C.S) : Option C.S :=
  reduce (schemeOut C S φ) X t qs
    (fun A => translate S (forger fun j => C.encodeC (A j)) fun _ => none) tape tape'

open Classical in
/-- The bound for any suites that read the table, with challenges of which none has a probability above `δ`. -/
theorem reduction_reads {δ : ℝ} (hδ : ∀ k, pr (fun h => φ h = k) ≤ δ) {u : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {T : Ω → (Dom C S B → Out C) → Suite} (hT : ∀ ω O, Reads φ O (T ω O))
    (forger : Ω → (Fin u → Bytes) → Forger (Fin u) (Msg B)) (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : Ω × (Fin u → Seed C) × (Dom C S B → Out C) =>
        ByteGame.Forges (usersOn x.2.2 (T x.1 x.2.2) fun j => beBytes C.bytes (x.2.1 j)) qs q (forger x.1)) ≤
      qs * q / C.n + q * δ +
        √(q * pr fun x : (C.S × (Fin u → C.S) × Ω) × (Fin q → Out C × C.S) × (Fin q → Out C × C.S) =>
          findLogOf S φ (forger x.1.2.2) qs (x.1.1 • C.G) x.1.2.1 x.2.1 x.2.2 = some x.1.1) +
        (u + q) * (1 / 2 ^ 256 + 1 / C.n) + 2 * u * (u + q) / 256 ^ C.bytes := by
  have h := reduction_out (S := S) hδ (fun (ω : Ω) (A : Fin u → C.Point) =>
    translate S (forger ω fun j => C.encodeC (A j)) fun _ => none) qs hq
  refine le_trans ?_ (add_le_add_left h _)
  rw [pr, expect_prod, pr_prod, expect_prod, expect_comm (s := (univ : Finset (Fin u → Wide C))),
    ← Fintype.expect_const (ι := Ω) (_ / _ : ℝ), ← expect_add_distrib]
  refine expect_le_expect fun ω _ => ?_
  rw [expect_prod]
  refine (users_le_mix qs q (forger ω) (hT ω)).trans (add_le_add_left ?_ _)
  refine expect_le_expect fun key _ => ?_
  have := mix_le_chance (S := S) (φ := φ) (key := key) (qs := qs) q
    (forger ω fun j => C.encodeC (reduceNz (key j) • C.G)) (memo := fun _ => none)
    (used := fun _ => none) (c := start (translate S (forger ω fun j => C.encodeC (reduceNz (key j) • C.G))
      fun _ => none)) (l := []) rfl le_rfl (fun _ _ _ _ => nofun)
    fun _ => ⟨fun _ => rfl, nofun⟩
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · rw [expect_comm, expect_pairs (I := Fin u × Msg B)]
    refine expect_congr rfl fun N _ => ?_
    dsimp only
    rw [Fintype.expect_const]
    refine expect_congr rfl fun H _ => ?_
    rw [ByteGame.Forges, show table (start _ : Conf C _).log H = H from rfl]
    rfl
  · refine expect_congr rfl fun tape _ => ?_
    beta_reduce
    rw [SchnorrGame.Forges, run, List.ofFn_comp' tape fun t => (t.1, reduceNz t.2), List.foldl_map]
    rfl

open Classical in
/-- STATUS: Strong unforgeability of the Schnorr signature on byte strings, in the random-oracle model, for
`u` uncorrupted users with uniform seeds of `L` bytes (the length of a scalar modulo the group order `n`),
contexts of at most 255 and messages of at most `B` bytes, any `B`, and a finite uniform table of hash values
of `2 L + 32` bytes: if a classical forger, given the public keys, outputs with probability `ε`, within `q ≥ 1`
steps (hash questions, at most `qs` signatures, and the forgery), a context, a message and a string that
`verify` accepts under a user's key and that `sign` did not give out for them under that key, then the explicit
reduction, which runs the forger twice, computes the discrete logarithm of a uniform point with a probability
`η` such that `ε ≤ qs q / n + q (1 / n + 1 / 256^(L + 32)) + sqrt (q η) + (u + q) (1 / 2^256 + 1 / n) +
2 u (u + q) / 256^L`. Running time is not modelled: two runs cost `2 q` steps only for a forger that always
stops within `q`. The reduction draws `u` scalars and two tapes of `q` cells. The forger may compute without bound between
steps, so the bound means security only under an assumption on algorithms of the reduction's cost. Strings
longer than the table covers hash to zeros. -/
theorem reduction_bytes {u : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (forger : Ω → (Fin u → Bytes) → Forger (Fin u) (Msg B)) (qs : ℕ) {q : ℕ} (hq : 0 < q) :
    pr (fun x : Ω × (Fin u → Seed C) × (Dom C S B → Out C) =>
        ByteGame.Forges (users C (tableSuite x.2.2) B fun j => beBytes C.bytes (x.2.1 j)) qs q
          (forger x.1)) ≤
      qs * q / C.n + q * (1 / C.n + 1 / 256 ^ wide C.toParams) +
        √(q * pr fun x : (C.S × (Fin u → C.S) × Ω) × (Fin q → Out C × C.S) × (Fin q → Out C × C.S) =>
          findLog S (forger x.1.2.2) qs (x.1.1 • C.G) x.1.2.1 x.2.1 x.2.2 = some x.1.1) +
        (u + q) * (1 / 2 ^ 256 + 1 / C.n) + 2 * u * (u + q) / 256 ^ C.bytes := by
  have hT (O : Dom C S B → Out C) : Reads (scheme C S).φ O (tableSuite O) :=
    ⟨fun _ => by rw [hash_table, take_all], fun _ _ => by rw [hash_table, take_wide], fun _ _ => by rw [hash_table, take_wide]; simp only [scheme]⟩
  have e (O : Dom C S B → Out C) (seed : Fin u → Bytes) :
      users C (tableSuite O) B seed = usersOn O (tableSuite O) seed := by
    ext1
    · exact funext fun _ => take_all _
    all_goals rfl
  simp only [e]
  exact reduction_reads (pr_φ_eq (S := S)) (fun _ => hT) forger qs hq

/-- The game can be won: a forger that knows the seed needs three questions and no signature. -/
example (O : Dom C S B → Out C) (seed : Bytes) (m : Msg B) :
    ByteGame.Forges (users C (tableSuite O) B fun _ : Unit => seed) 0 4 fun pk =>
      .hash (hashInput S 0 [] seed) fun e =>
      .hash (hashInput S 1 m.1 (e.drop (wide C.toParams) ++ pk () ++ m.2)) fun h =>
      let r := nz (scalar C.toParams (h.take (wide C.toParams)))
      let R := Exec.encodeC C.toParams (C.toParams.mul r C.toParams.g)
      .hash (hashInput S 2 m.1 (R ++ pk () ++ m.2)) fun c =>
      .forge () m (R ++ beBytes C.bytes ((r + scalar C.toParams (c.take (wide C.toParams)) *
        nz (scalar C.toParams (e.take (wide C.toParams)))) % C.n)) := by
  refine ⟨?_, nofun⟩
  have := verify_sign (C := C) (S := tableSuite O) seed m.1 m.2
  simp only [users]
  convert this using 2
  simp [sign, nonce, challenge, noncePrefix, secretScalar, expand, Exec.Schnorr.hash, tableSuite, hashInput,
    List.take_take]

/-- A signature that was given out does not count. -/
example (seed : Bytes) (m : Msg B) (q : ℕ) :
    ¬ ByteGame.Forges (users C S B fun _ : Unit => seed) 1 q fun _ => .sign () m (.forge () m) := by
  rcases q with _ | _ | q <;> simp [ByteGame.Forges, Wins]

end NistP.Curve.Schnorr
