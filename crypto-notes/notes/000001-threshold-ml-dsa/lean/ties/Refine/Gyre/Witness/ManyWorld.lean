import Gyre.Party.Many.Witness.BoardRun
import Refine.Gyre.Witness.GiftA
import Refine.Gyre.Witness.GiftB
import Refine.Gyre.Witness.GiftC
import Refine.Gyre.Witness.KeyH
import Refine.Gyre.Witness.Wide
/-! # A world for the game with many records at ML-DSA-87, the decoder of the code and a key that KeyGen of ML-DSA-65 gives

Lean's kernel runs ML-DSA-87 on five seeds and the texts that each key signs. The KEM has one secret, and the table of the random oracles is chosen. -/
noncomputable section
namespace Refine.Gyre.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust Classical Polynomial
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Witness
open _root_.Gyre.Party.Many.Witness.Board (Keyring texts vk mark)
open _root_.Gyre.Circuit (keyPrepare keyFinish KeyDraw)
open Fips204.Twin (bnd)

/-! ## Five keys -/
/-- The numbers of the seeds of the five keys. -/
def seedNumber (i : ℕ) : ℕ := [4, 2109, 2702, 7991, 9810].getD i 4
theorem verifies_at {n pk sk} (e : Fips204.keyGenInternal Fips204.ml87 Fips204.real bnd (seed n) = some (pk, sk)) : stock.keygen (seed n) = (pk, sk) ∧
    ∀ p : String, (Fips204.signInternal Fips204.ml87 Fips204.real bnd sk (0 :: Fips204.integerToBytes (text p).length 1 ++ text p ++ .replicate 64 0)
      (.replicate 32 0)).isSome → stock.verify pk (formatted (text p) (zeros 64)) (stock.sign sk (formatted (text p) (zeros 64)) (zeros 32)) := by
  replace e : Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used (seed n) = some (pk, sk) := Fips204.keyGenInternal_keeps _ _ _ le_used _ e
  refine ⟨by simp only [stock, e, Option.getD_some], fun p s => ?_⟩
  obtain ⟨σ, eσ⟩ := Option.isSome_iff_exists.1 s
  replace eσ : Fips204.signInternal Fips204.ml87 Fips204.real Mldsa.used sk (formatted (text p) (zeros 64)) (zeros 32) = some σ := by
    rw [show formatted (text p) (zeros 64) = 0 :: Fips204.integerToBytes (text p).length 1 ++ text p ++ .replicate 64 0 by
      simp [formatted, zeros, Party.byte, Fips204.integerToBytes]]
    exact Fips204.signInternal_keeps _ _ _ _ _ le_used _ eσ
  obtain ⟨c1, c2⟩ := Fips204.Main.correct Fips204.ml87 (.inr (.inr rfl)) Fips204.real Mldsa.used pk sk
  obtain ⟨-, l, pr⟩ := c1 _ e
  simp only [stock, if_pos l, eσ, Option.getD_some]
  exact (c2 l pr _ _ [] [] σ).2.1 eσ
/-- The key from the seed `n` starts with the byte `b`, and its signatures for these purposes verify. -/
def Marked (n b : ℕ) (l : List String) : Prop := ((stock.keygen (seed n)).1.getD 0 0).val = b ∧ ∀ p ∈ l,
  stock.verify (stock.keygen (seed n)).1 (formatted (text p) (zeros 64)) (stock.sign (stock.keygen (seed n)).2 (formatted (text p) (zeros 64)) (zeros 32))
theorem marked_member {n b} (h : keyCheck n b = true) : Marked n b ["gyre/link", "gyre/hello", "gyre/header"] := by
  obtain ⟨pk, sk, e, first, s⟩ := keyCheck_spec h
  obtain ⟨k, v⟩ := verifies_at e
  rw [Marked, k]
  refine ⟨first, fun p hp => v p (s _ ?_)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl <;> decide +kernel
theorem marked_giver {n b} (h : keyCheck n b = true) (h' : moveCheck n = true) : Marked n b ["gyre/link", "gyre/hello", "gyre/header", "gyre/given"] := by
  obtain ⟨pk, sk, e, s⟩ := moveCheck_spec h'
  obtain ⟨k, v⟩ := verifies_at e
  refine ⟨(marked_member h).1, fun p hp => ?_⟩
  rcases List.mem_append.1 (show p ∈ ["gyre/link", "gyre/hello", "gyre/header"] ++ ["gyre/given"] from hp) with hp | hp
  · exact (marked_member h).2 p hp
  · rw [List.mem_singleton.1 hp, k]; exact v _ (s _ (by decide +kernel))
theorem marked_other {n b} (h : partCheck n b (contexts.take 1) = true) : Marked n b ["gyre/link"] := by
  rw [partCheck, Fips204.Twin.now_eq] at h
  obtain ⟨A, pk, sk, e, hA, h⟩ := Fips204.Twin.key_spec (.inr (.inr rfl)) h
  rw [Bool.and_eq_true] at h
  obtain ⟨k, v⟩ := verifies_at e
  rw [Marked, k]
  exact ⟨Nat.eq_of_beq_eq_true h.1, fun p hp => List.mem_singleton.1 hp ▸ v _ (signsAll_spec hA _ h.2 _ (by decide +kernel))⟩
/-- Five keys of ML-DSA-87 differ, and sign the texts of the run. -/
theorem keyring : Keyring stock fun i => seed (seedNumber i) := by
  have all : ∀ i ∈ upTo 5, Marked (seedNumber i) ([0, 147, 8, 167, 148, 199].getD i 0) (texts i) := fun i hi => by
    have := mem_upTo.1 hi
    obtain rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    exacts [marked_giver keyA_check giftA_check, marked_giver keyB_check giftB_check, marked_giver keyC_check giftC_check, marked_member keyD_check,
      marked_other keyH_link]
  refine ⟨fun _ => by simp [seed, Fips204.integerToBytes], fun s => (stock_ok.sizes s).1, signed_length, fun i hi j hj e => ?_, fun i hi => (all i hi).2⟩
  replace e := (all i hi).1.symm.trans ((congrArg (fun k : Bytes => (k.getD 0 0).val) e).trans (all j hj).1)
  revert i j; decide

/-! ## The decoder, and a signature -/
/-- The decoder of the code keeps a list with no error. -/
theorem many_keeps : Party.Keeps Many.decoder := fun f n l rise ha hf hn many on => by
  have hd : (l.map (·.1)).Nodup := rise.imp ne_of_lt
  suffices h : Party.Decodes f n l (Many.decoder f n l) from h.2 l (.refl _) many (by omega) on fun _ h _ => h
  by_cases hp : ∃ a : alloc.vec.Vec U32 × alloc.vec.Vec field.Shares × Usize × Usize,
      nats a.1.val = l.map (·.1) ∧ List.Forall₂ (fun s c => Holds s.val c.2) a.2.1.val l ∧ a.2.2.1.val = f ∧ a.2.2.2.val = n
  · obtain ⟨⟨p, v, f', n'⟩, a1, a2, rfl, rfl⟩ := hp
    dsimp only at a1 a2 hf hn ha ⊢
    have hl : l.length ≤ 256 := by
      simpa using (List.Nodup.subperm hd (l₂ := List.range 256) fun i hi => by
        obtain ⟨a, h, rfl⟩ := List.mem_map.1 hi; exact List.mem_range.2 (ha a h).1).length_le
    obtain ⟨r, -, h, -⟩ := spec_imp_exists (Many.decoder_spec (f := f') (Many.vectors_of a1 a2 fun a h => (ha a h).2) (a1 ▸ hd)
      (fun x h => by rw [a1] at h; obtain ⟨a, h', rfl⟩ := List.mem_map.1 h; exact (ha a h').1.trans (by decide)) hf
      (by rwa [← nats_length, a1, List.length_map]) hn)
    exact h
  · have h := decoder_decodes f n l hd ha hf hn
    rw [Refine.Gyre.decoder, dif_neg fun ⟨_, _, p, v, f', n', _, c, e1, e2, _⟩ => hp ⟨(p, v, f', n'), c.1.symm, c.2.imp fun _ _ c => c.1, e1, e2⟩] at h
    rwa [Many.decoder, pick, dif_neg hp]
attribute [local irreducible] Circuit.finish Circuit.prepare Band.Circuit.finish Band.Circuit.prepare Band.Engine.atLeast in
/-- For each width, key and message, one attempt on some tape gives a signature on the commitment to zero high bits. -/
theorem tape_zero (w : Bool) (k : KeyDraw) (M : Bytes) : ∃ τ : ℕ → Fq, ∀ (x : Task) (s : Sharing), x.wide = w → s.rho = k.2.2 →
    s.t = image (E k.2.2) k.key → ∃ r σ w1, (x.suite.prepare (E s.rho) fun i => τ i).run.2 = some r ∧ signed H E x.suite s k.material.s1 M r = some (σ, w1) ∧
      σ.ct = take 48 (H (muOf H E s M ++ w1Encode 0)) := by
  have back {n} (τ : Fin n → Fq) : (fun i : Fin n => Circuit.nth τ i) = τ := funext fun i => dif_pos i.2
  cases w
  · obtain ⟨τ, r, σ, h1, h2, ct⟩ := signs_zero H (E k.2.2) k (muOf H E ⟨k.2.2, image (E k.2.2) k.key, []⟩ M)
    refine ⟨Circuit.nth τ, fun x s hx e1 e2 => ?_⟩
    obtain ⟨_, _, nm⟩ := s
    dsimp only at e1 e2
    subst e1 e2
    rw [show x.suite = Engine.gyre from if_neg (by simp [hx])]
    obtain ⟨w1, hw⟩ := signed_some H E (Γ := Engine.gyre) (s := ⟨k.2.2, image (E k.2.2) k.key, nm⟩) (s1 := k.material.s1) (m := M) (r := r)
      (show Party.Gives (Circuit.finish H _ _ (modq k.key.1) r _) (some σ) from h2)
    exact ⟨r, σ, w1, (congrArg (fun τ => (Circuit.prepare (E k.2.2) τ).run.2) (back τ)).trans h1, hw, ct⟩
  · obtain ⟨τ, r, σ, h1, h2, ct⟩ := wide_zero H (E k.2.2) k (muOf H E ⟨k.2.2, image (E k.2.2) k.key, []⟩ M)
    refine ⟨Circuit.nth τ, fun x s hx e1 e2 => ?_⟩
    obtain ⟨_, _, nm⟩ := s
    dsimp only at e1 e2
    subst e1 e2
    rw [suite_true x hx]
    obtain ⟨w1, hw⟩ := signed_some H E (Γ := Band.Engine.band) (s := ⟨k.2.2, image (E k.2.2) k.key, nm⟩) (s1 := k.material.s1) (m := M) (r := r)
      (gives_at (n := 3) (show Party.Gives (Band.Circuit.finish H _ _ (modq k.key.1) r _) (some σ) from h2))
    exact ⟨r, σ, w1, (congrArg (fun τ => (Band.Circuit.prepare (E k.2.2) τ).run.2) (back τ)).trans h1, hw, ct⟩

/-! ## The world -/
/-- Four honest parties with keys of ML-DSA-87, a first record at 3 of 3, and a second one at 3 of 4 with a newcomer and one foreign key. -/
abbrev realCast (pts : ℕ → ℕ → Fq) (w : Bool) : Party.Many.Witness.Cast :=
  Party.Many.Witness.Board.cast stock (fun i => seed (seedNumber i)) Many.decoder pts w
theorem realCast_stock (pts w) : Stock (realCast pts w).κ := stock_ok
/-- For either width, some points give all that a run needs which makes a key that KeyGen gives, moves it and signs the empty message under the new name.
Verify_internal of FIPS 204 accepts the bytes of the signature. -/
theorem real_plot (w : Bool) : ∃ pts k old new P Q σ b, (realCast pts w).Plot w H E Ends assemble k old new P Q (formatted [] []) σ b ∧
    let pk := (PK.of (new.rho, E new.rho) new.t).encode
    Generated pk ∧ Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk (formatted [] []) b = some true := by
  obtain ⟨k, hE, hG, ball⟩ := real_key
  obtain ⟨⟨Ψ, hΨ⟩, hf⟩ := Circuit.Main.generates
  obtain ⟨κ₀, k₀, h₀⟩ := Circuit.Witness.key_somewhere
  have hk : (keyPrepare (Ψ (κ₀, k)).1).run.2 = some k.material := by rw [hΨ, h₀]; rfl
  obtain ⟨τ, hτ⟩ := tape_zero w k (formatted [] [])
  obtain ⟨pts, old, new, P, Q, σ, b, h⟩ := keyring.plot (H := H) (E := E) (Ends := Ends) (assemble := assemble) (M := formatted [] []) Many.decodes many_keeps w hE
    (φ := fun s b => let pk := (PK.of (s.rho, E s.rho) s.t).encode
      Generated pk ∧ Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used pk (formatted [] []) b = some true)
    ⟨τ, fun x s hx e1 e2 => by
      obtain ⟨r, σ, w1, hr, hσ, ct⟩ := hτ x s hx e1 e2
      haveI : gyre.Ext := calls (field 0)
      obtain ⟨g, eg, -⟩ := held_sharing ⟨s.rho, s.t, zeros 64⟩ (e1 ▸ hE) List.length_replicate
      obtain ⟨b, eb, vb⟩ := signed_verifies x eg hk (by rw [hf E k, e1, e2]) hr hσ (by rw [ct, muOf, e1, e2]; exact ball)
      exact ⟨r, σ, w1, b, hr, hσ, eb, by rw [e1, e2]; exact hG, vb⟩⟩
  exact ⟨pts, k, old, new, P, Q, σ, b, h⟩
/-- The second record has one foreign key, three honest members and the threshold three, and the first one has three honest members. -/
theorem real_counts (pts w) (old : Sharing) : let W := realCast pts w
    Party.Many.foreign W.κ W.ids (W.c₂ old) = 1 ∧ (W.c₂ old).T = 3 ∧ W.here₂ = [1, 2, 3] ∧ W.here₁.length = 3 := keyring.counts old
/-- All approvals have one digest under the chosen table. -/
theorem real_pass (pts w) (M : Bytes) (ap : ℕ → Bytes × Bytes) (h : ∀ j, (ap j).1.length ≤ 255 ∧ (ap j).2.length < 2 ^ 31) : (realCast pts w).Pass ap M :=
  Party.Many.Witness.Board.pass M ap h
end Refine.Gyre.Witness
