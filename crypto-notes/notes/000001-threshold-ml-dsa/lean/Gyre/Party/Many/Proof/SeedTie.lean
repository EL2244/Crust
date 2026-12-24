import Gyre.Party.Many.Proof.SeedDefs
/-! # Exact: parties and their numbers, and what the table gives at the places of the code -/
noncomputable section
namespace Gyre.Party.Many.Seeds
open Common Classical Finset Gyre.Party.Seeds
open Gyre.Engine (Setup)
open Gyre.Party.Bridge (Seed32)
open Gyre.Party.Drawn (Wallet)
variable {p : Setup} (κ : Fixed) (K : ℕ) (g : Table) (s : Pt → Seed32) (ids : Fin p.N → Seed)

abbrev drawnS (v : Vault K) (c : Committee) (a : ℕ) (w : Wallet p) (R : Seed → Seed32) := keyedOf (Drawn.oracles κ K ids g v c a w R)
theorem drawn_put (v c a) (w : Wallet p) (R) : Drawn.oracles κ K ids g v c a w R = put (base κ g) (drawnS κ K g ids v c a w R) := rfl
theorem ck_len (j) : (ck κ g ids j).length = 96 := by simp [ck, identity, digest_len]
variable {K} (links : Fin K → Seed)
theorem lk_len (a) : (lk links a).length = 64 := List.length_ofFn
theorem lk_val {a} (h : a < K) : lk links a = List.ofFn (links ⟨a, h⟩) := by simp [lk, Circuit.nth, h]
variable {κ g s ids links} {pub : Fin p.N → Bytes} {c : Committee} {i : ℕ} {j : Fin p.N}

/-! ## Numbers -/
theorem party_cases (h : party κ pub c i = some j) : 0 < i ∧ ∃ v, c.keys[i - 1]? = some v ∧ (j ∉ p.C ∧ pub j = v ∨ j ∈ p.C ∧ p.C.toList[i - 1]? = some j) := by
  unfold party at h; split at h; cases h
  obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨by omega, v, hv, ?_⟩
  rcases a : (List.finRange p.N).find? fun j => j ∉ p.C ∧ pub j = v with _ | l <;> erw [a] at e
  · exact .inr ⟨mem_toList.1 (List.mem_of_getElem? e), e⟩
  · cases e; exact .inl (by simpa using List.find?_some a)
theorem party_mem (h : party κ pub c i = some j) : i ∈ c.all := by
  obtain ⟨h, v, e, -⟩ := party_cases h
  have := (List.getElem?_eq_some_iff.1 e).1
  simp only [Committee.all, upTo, List.mem_range'_1]; omega
theorem party_inj (n : c.keys.Nodup) {i'} (h : party κ pub c i = some j) (h' : party κ pub c i' = some j) : i = i' := by
  obtain ⟨a, v, e, o⟩ := party_cases h; obtain ⟨a', v', e', o'⟩ := party_cases h'
  have one {α : Type} {l : List α} (n : l.Nodup) {x} (e : l[i - 1]? = some x) (e' : l[i' - 1]? = some x) : i = i' := by
    have := (List.getElem?_inj (List.getElem?_eq_some_iff.1 e).1 n).1 (e.trans e'.symm); omega
  rcases o with ⟨b, rfl⟩ | ⟨b, d⟩ <;> rcases o' with ⟨b', rfl⟩ | ⟨b', d'⟩
  exacts [one n e e', absurd b' b, absurd b b', one (nodup_toList _) d d']
theorem party_some (hC : p.T ≤ #p.C) (n : c.keys.length ≤ p.T) (h : i ∈ c.all) : (party κ pub c i).isSome := by
  simp only [Committee.all, upTo, List.mem_range'_1] at h
  unfold party Records.Typed.seat; rw [if_neg (by omega)]
  erw [List.getElem?_eq_getElem (show i - 1 < c.keys.length by omega), Option.bind_some]
  rw [List.getElem?_eq_getElem (show i - 1 < p.C.toList.length by rw [length_toList]; omega)]
  cases List.find? _ _ <;> rfl
theorem all_le (n : c.keys.length ≤ 128) (h : i ∈ c.all) : i ≤ 128 := by simp only [Committee.all, upTo, List.mem_range'_1] at h; omega
theorem numberOf_some (h : numberOf κ ids c j = some i) : party κ (publics κ ids) c i = some j := by simpa using List.find?_some h
theorem numberOf_of (n : c.keys.Nodup) (h : party κ (publics κ ids) c i = some j) : numberOf κ ids c j = some i := by
  obtain ⟨i', e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, party_mem h, by simpa using h⟩ : (numberOf κ ids c j).isSome)
  rw [party_inj n h (numberOf_some e)]; exact e

/-! ## Places -/
theorem ofFn_getD {b : Bytes} (h : b.length = 64) : List.ofFn (fun k : Fin 64 => b.getD k.val 0) = b :=
  List.ext_getElem (by simp [h]) fun k h1 h2 => by rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
theorem signs_of {a R h} {v : Vault K} {w : Wallet p} (hl : h.length = 64) (hR : ∀ y, R y = s (.sign, inp (ck κ g ids j ++ h ++ List.ofFn y), false)) :
    Signs (base κ g) (realS κ g s) (drawnS κ K g ids v c a w R) (identity κ ids j h) (mine κ ids j) := fun pu what hw => by
  show (base κ g).sign _ _ _ (List.ofFn (R _)) = (base κ g).sign _ _ _ (List.take 32 (List.ofFn ((merge g s).at .signCoins (ck κ g ids j ++ h ++ what))))
  rw [hR, ofFn_getD hw, at_eq _ _ (by simp [ck_len, hl, hw])]; exact congrArg _ (half_glue ..).symm
theorem kem_of {a R} {w : Wallet p} (h : a < K) :
    (drawnS κ K g ids (vaultOf links s) c a w R).linkKemSeed [] = (realS κ g s).linkKemSeed (lk links a) := by
  show List.ofFn (Circuit.nth (vaultOf links s).kem a) = List.ofFn ((merge g s).at .linkKemSeed _)
  rw [at_eq _ _ (by simp [lk_len]), lk_val links h, Circuit.nth, dif_pos h]; rfl
theorem links_of {a R} {w : Wallet p} (h : a < K) (d : Bytes) (hd : d.length = 64) :
    (drawnS κ K g ids (vaultOf links s) c a w R).linkCoins [] d = (realS κ g s).linkCoins (lk links a) d := by
  show List.ofFn (Circuit.nth (vaultOf links s).coins a _) = List.take 32 (List.ofFn ((merge g s).at .linkCoins _))
  rw [at_eq _ _ (by simp [lk_len, hd]), lk_val links h, Circuit.nth, dif_pos h]
  simp only [vaultOf, ofFn_getD hd]; exact (half_glue ..).symm
variable (κ s ids) in
/-- The keys and coins of a dealing stand at the places of the code. -/
def Dealt (c : Committee) (w : Wallet p) (cell : Bytes) : Prop := ∀ i l, party κ (publics κ ids) c i = some l →
  w.keys l = s (.key, inp (cell ++ word i), false) ∧ w.coins l = s (.coin, inp (cell ++ word i), false)
theorem keys_of {v a R σ sid} {w : Wallet p} (hC : p.T ≤ #p.C) (hc : c.keys.length ≤ p.T) (h1 : σ.length = 32) (h2 : sid.length = 64)
    (hw : Dealt κ s ids c w (σ ++ (sid ++ word i))) : Keys (realS κ g s) (drawnS κ K g ids v c a w R) (· ∈ c.all) σ (zeros 32) sid i := fun l hl => by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (party_some (κ := κ) (pub := publics κ ids) hC hc hl)
  have e : σ ++ sid ++ word i ++ word l = σ ++ (sid ++ word i) ++ word l := by simp
  constructor
  · show List.ofFn ((party κ _ c l).elim 0 w.keys) = List.take 32 (List.ofFn ((merge g s).at .dealtKey (σ ++ sid ++ word i ++ word l)))
    rw [hj, at_eq _ _ (by simp [word_len, h1, h2]), e]; dsimp only [Option.elim]; rw [(hw l j hj).1]; exact (half_glue ..).symm
  · show List.ofFn ((party κ _ c l).elim 0 w.coins) = List.take 32 (List.ofFn ((merge g s).at .spareCoins (σ ++ sid ++ word i ++ word l)))
    rw [hj, at_eq _ _ (by simp [word_len, h1, h2]), e]; dsimp only [Option.elim]; rw [(hw l j hj).2]; exact (half_glue ..).symm
end Gyre.Party.Many.Seeds
