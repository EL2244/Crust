import Refine.Glaze.Proof.Game.Across
import Refine.Glaze.Proof.Game.Block
import Refine.Glaze.Proof.Honest.Block
/-! # Steps over the check, and states after a step on one block -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
open Function
variable {G : Game} [Kit G] [Source] {O : Outside} {Γ : Setting} {κ : Key} {T : Table G} {i : Party G.ρ}

/-- The answers of oracles, coins and board. -/
abbrev Told (O : Outside) (Γ : Setting) (T : Table G) (i : Party G.ρ) : (x : (Bytes ⊕ Ora G ⊕ Ora₂ G) ⊕ Ask₂ G) → Two (Hashes₂ G) Ask₂.Ans x → Prop :=
  fun | .inl z, v => v = T z | .inr a, v => Board O Γ i a v
/-- The answers to calls of the check that leave the rounds as they are. -/
abbrev Adapted (O : Outside) (Γ : Setting) (T : Table G) (i : Party G.ρ) (sent : Party G.ρ → Option Glaze.Game.Four)
    (s : St G) : (x : (Bytes ⊕ Ora G) ⊕ Glaze.Game.Ask G) → Two (Hashes G) Ask.Ans x → Prop :=
  fun x r => May (Told O Γ T i) (adapt i s.1.2.2.pair sent x s.2) (r, s.2)
theorem inner_of {run sent x} {s : St G} {y l v u}
    (m : May (Adapted O Γ T i sent s) ((control s.1.1 i run x s.1.2.1).serve (Kit.D.operate s.1.1 i) (s.1.2.2, s.3)) ((y, l), v, u)) :
    May (Told O Γ T i) (Kit.D.inner i run (sent, x, s.1, s.2) s.3) ((y, (s.1.1, l, v), s.2), u) :=
  .map (((y, l), v, u), s.2) (.serve_const _ m) rfl
theorem plain_of {run x x'} {s : St G} {y s' u} (e : outer i x (s.1, s.2) = (fun r => (Said₂.inner r.1, r.2)) <$>
      call (R := Steps.Ans G) (.inr (fun _ => none, x', s.1, s.2)))
    (m : May (Told O Γ T i) (Kit.D.inner i run (fun _ => none, x', s.1, s.2) s.3) ((y, s'), u)) :
    May (Told O Γ T i) (Kit.D.step₂ i run x (s.1, s.2) s.3) ((.inner y, s'), u) := by
  unfold Draws.step₂
  rw [e]
  exact .serve_map (y, s') u (.serve_call m) rfl
variable {sent : Party G.ρ → Option Glaze.Game.Four} {s : St G}
theorem adapted_hash (y : Bytes) : Adapted O Γ T i sent s (.inl (.inl y)) (T (.inl y)) := .map _ (.call rfl) rfl
theorem adapted_ora (z : Ora G) : Adapted O Γ T i sent s (.inl (.inr z)) (T (.inr (.inl z))) := .map _ (.call rfl) rfl
theorem op_hash (k : Public) (v) (y : Bytes) : May (Adapted O Γ T i sent s) (Kit.D.operate k i (.hash y) v) (T (.inl y), v) :=
  .map (T (.inl y), v.1) (.map _ (.call (adapted_hash y)) rfl) rfl
theorem op_ora (k : Public) (v) (z : Ora G) : May (Adapted O Γ T i sent s) (Kit.D.operate k i (.ora z) v) (T (.inr (.inl z)), v) :=
  .map (T (.inr (.inl z)), v.1) (.map _ (.call (adapted_ora z)) rfl) rfl
theorem digest_may {Q : Type} {A : Q → Type} {a : (x : Q) → A x → Prop} {hash : Bytes → Prog Q A Out} (hT : ∀ z, Reads O z (T z))
    (h : ∀ y, May a (hash y) (T (.inl y))) (k : Common.PK) (M : Bytes) :
    May a (Common.digest hash k M) (read (O.shake (read (O.shake k.encode) 0 64 ++ M)) 0 64) := by
  have t : ∀ y, Common.take 64 (T (.inl y)) = read (O.shake y) 0 64 := fun y => by
    have e : str (T (.inl y)) = read (O.shake y) 0 256 := hT (.inl y)
    rw [Common.take, show List.ofFn (T (.inl y)) = _ from e]
    refine List.ext_getElem (by rw [List.length_take, Honest.read_length, Honest.read_length]; rfl) fun j _ _ => ?_
    simp only [Mldsa.read, List.getElem_take, List.getElem_ofFn]
  exact .bind _ (h _) (.bind _ (h _) (.of_eq (by rw [t, t])))

omit [Source]
/-! ## Cells -/
theorem padList_length (x : Pad 10) : (padList x).length = 6 * 256 := List.length_ofFn
theorem padList_lt (x : Pad 10) : ∀ v ∈ padList x, v < 2 ^ 10 := fun v hv => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hv
  exact ZMod.val_lt _
theorem padList_get (x : Pad 10) (t : Fin (6 * 256)) : (padList x)[t.val]! = (x t).val := by
  rw [getElem!_pos _ _ (by rw [padList_length]; exact t.isLt)]
  exact List.getElem_ofFn _
theorem eq_padList {l : List ℕ} {x : Pad 10} (hl : l.length = 6 * 256) (h : ∀ t : Fin (6 * 256), l[t.val]! = (x t).val) :
    l = padList x := by
  refine List.ext_getElem (hl.trans (padList_length x).symm) fun t h1 h2 => ?_
  have ht : t < 6 * 256 := lt_of_lt_of_eq h1 hl
  have a : l[t]! = (padList x)[t]! := (h ⟨t, ht⟩).trans (padList_get x ⟨t, ht⟩).symm
  generalize padList x = y at a h2 ⊢
  rwa [getElem!_pos l t h1, getElem!_pos y t h2] at a
/-- The cells of attempt k. -/
def rowOf (x : Glaze.Game.Block G (Pad 10)) (k : ℕ) : List ℕ := if h : k < G.ρ.K then padList (x ⟨k, h⟩) else []
theorem rowOf_ok (x : Glaze.Game.Block G (Pad 10)) : ∀ k < G.ρ.K, (rowOf x k).length = 6 * 256 ∧ ∀ v ∈ rowOf x k, v < 2 ^ 10 :=
  fun k hk => by rw [rowOf, dif_pos hk]; exact ⟨padList_length _, padList_lt _⟩
theorem padded_eq (x : Glaze.Game.Block G (Pad 10)) : padded x = pack 10 ((List.range G.ρ.K).flatMap (rowOf x)) := by
  rw [padded, List.flatMap]
  refine congrArg (fun l => pack 10 (List.flatten l)) (List.ext_getElem (by simp) fun k h1 h2 => ?_)
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, rowOf, dif_pos]
theorem unpack_padded (x : Glaze.Game.Block G (Pad 10)) :
    unpack 10 (G.ρ.K * (6 * 256)) (padded x) = some ((List.range G.ρ.K).flatMap (rowOf x)) := by
  obtain ⟨-, a, b⟩ := Honest.pack_flatMap 10 G.ρ.K (rowOf x) (rowOf_ok x)
  rw [padded_eq, ← a]
  exact unpack_pack 10 _ b
theorem exists_padded {b : Bytes} (h : b.length = G.ρ.K * 1920) : ∃ x : Glaze.Game.Block G (Pad 10), padded x = b := by
  let x : Glaze.Game.Block G (Pad 10) := fun k t => ((number b / 2 ^ (10 * (k.val * (6 * 256) + t.val)) % 2 ^ 10 : ℕ) : ZMod (2 ^ 10))
  obtain ⟨-, a, c⟩ := Honest.pack_flatMap 10 G.ρ.K (rowOf x) (rowOf_ok x)
  refine ⟨x, ?_⟩
  have len : (padded x).length = b.length := by rw [padded_eq, pack_length, a, h]; omega
  have lt : number b < 2 ^ (10 * (G.ρ.K * (6 * 256))) := by
    have := number_lt b
    rwa [h, show 256 = 2 ^ 8 from rfl, ← pow_mul, show 8 * (G.ρ.K * 1920) = 10 * (G.ρ.K * (6 * 256)) by ring] at this
  rw [← le_number (padded x), ← le_number b, len, padded_eq, Rd.number_pack _ _ c, a,
    Fips204.Pack.joined_congr (w := fun n => number b / 2 ^ (10 * n) % 2 ^ 10), Fips204.joined_digits, Nat.mod_eq_of_lt lt]
  intro n hn
  have hk : n / (6 * 256) < G.ρ.K := Nat.div_lt_of_lt_mul (by omega)
  have ht : n % (6 * 256) < 6 * 256 := Nat.mod_lt _ (by norm_num)
  have := Honest.flat_get G.ρ.K (6 * 256) (rowOf x) (fun k hk => (rowOf_ok x k hk).1) hk ht
  rw [Nat.div_add_mod', rowOf, dif_pos hk, padList_get _ ⟨_, ht⟩] at this
  rw [List.getD_eq_getElem?_getD, ← show default = 0 from rfl, ← List.getElem!_eq_getElem?_getD, this]
  simp only [x, ZMod.val_natCast, Nat.div_add_mod', Nat.mod_mod]

/-! ## One block changes -/
theorem number_ne {b b' k : ℕ} {n : Fin G.ρ.K} (h : b ≠ b') (hk : k < G.ρ.K) : b' * G.ρ.K + k ≠ number b n := by
  intro e
  have a := congrArg (· / G.ρ.K) e
  have p : 0 < G.ρ.K := by omega
  simp only [Glaze.Game.number, Nat.mul_comm _ G.ρ.K, Nat.mul_add_div p, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt n.isLt] at a
  omega
theorem Staged.frame {p : Pool} {id r} {v v' : Vault G} {u u' : Draws.Store (Γ := G) Kit.D} {b b' x y st} (h1 : u'.listed = u.listed) (h2 : v'.seed (id, b') = v.seed (id, b'))
    (h3 : ∀ k < Γ.perBlock, u'.drawn (id, b' * Γ.perBlock + k) = u.drawn (id, b' * Γ.perBlock + k))
    (hk : ∀ y l bd k sent, x = .proved y l bd k sent → k < Γ.perBlock)
    (h : Staged O Γ p id r v u κ b' x st) : Staged O Γ (p.put b y) id r v' u' κ b' x st := by
  have K : Kept O Γ p id r u κ b' → Kept O Γ (p.put b y) id r u' κ b' := fun a k hk => by rw [h1]; exact a k hk
  have D : ∀ d : List (Latent × Nonce), (∀ k < Γ.perBlock, Drew O id u (b' * Γ.perBlock + k) d[k]!) →
      ∀ k < Γ.perBlock, Drew O id u' (b' * Γ.perBlock + k) d[k]! := fun d a k hk => by unfold Drew; rw [h3 k hk]; exact a k hk
  cases x <;> cases st <;> try exact h
  · exact K h
  · exact ⟨K h.1, h.2.1, h2 ▸ h.2.2.1, D _ h.2.2.2⟩
  · exact ⟨K h.1, D _ h.2.1, h.2.2⟩
  · exact ⟨K h.1, D _ h.2.1, h.2.2⟩
  · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by rw [h3 _ (hk _ _ _ _ _ rfl)]; exact h.2.2.2.2.2⟩
theorem Holds.put {ρ p id h r b x st} {l : Ledger G} {v : Vault G} {u : Draws.Store (Γ := G) Kit.D} (g : PoolGood O Γ κ ρ p) (H : Holds O Γ κ i p s id h r)
    (hb : b < p.blocks) (live : p.state[b]! matches .fresh | .committed .. | .bound ..)
    (hl : l.pools id = some { h with stage := update h.stage b st }) (h1 : u.listed = s.3.listed)
    (h2 : ∀ b' ≠ b, v.seed (id, b') = s.1.2.2.seed (id, b'))
    (h3 : ∀ b' ≠ b, ∀ k < Γ.perBlock, u.drawn (id, b' * Γ.perBlock + k) = s.3.drawn (id, b' * Γ.perBlock + k))
    (hs : Staged O Γ (p.put b x) id r v u κ b x st) :
    Holds O Γ κ i (p.put b x) ⟨(s.1.1, l, v), s.2, u⟩ id { h with stage := update h.stage b st } r := by
  have len : b < p.state.length := g.each.2.2 ▸ hb
  refine ⟨⟨H.named.1, hl, H.named.2.2⟩, H.set, H.own, ?_, H.lines, ?_, H.tag, fun b' hb' => ?_⟩
  · obtain ⟨seeds, a, c⟩ := H.binds
    refine ⟨seeds, by rw [h1]; exact a, fun b' hb' m => ?_⟩
    by_cases e : b = b'
    · exact c b' hb' (e ▸ live)
    · exact c b' hb' (by rwa [History.put_other p e] at m)
  · have := H.link
    show Linked (p.put b x) r p.link
    cases e : p.link <;> rw [e] at this <;> exact this
  · by_cases e : b = b'
    · subst e; rw [History.put_same p len]; simpa using hs
    · rw [History.put_other p e]
      show Staged _ _ _ _ _ _ _ _ _ _ (update h.stage b st b')
      rw [update_of_ne (Ne.symm e)]
      refine (H.stages b' hb').frame h1 (h2 b' (Ne.symm e)) (h3 b' (Ne.symm e)) fun y l bd k sent c => ?_
      have := g.state b' hb'
      rw [c] at this
      exact this.2.2.2.1
theorem staged_pools {l : Ledger G} {id h b st id'} (hh : l.pools id = some h) (e : (l.staged id h b st).pools id' ≠ none) :
    l.pools id' ≠ none := by
  by_cases c : id' = id
  · simp [c, hh]
  · simpa [Ledger.staged, update_of_ne c] using e

end Refine.Glaze.Play
