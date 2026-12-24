import Gyre.Party.Proof.SeedDefs
/-! # Exact: what the table gives at the places of the code -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Party.Bridge Gyre.Party.Drawn
variable {p : Setup} (κ : Fixed) (g : Table) (s : Pt → Seed32) (ids links : Fin p.N → Seed)

def keyedOf (O : Oracles) : Keyed :=
  ⟨O.linkKemSeed, O.linkCoins, O.batchSeed, O.nonce, O.spareSeed, O.hedgeSeed, O.signCoins, O.sessionSeed, O.dealtKey, O.spareCoins, O.hedge⟩
abbrev base := Party.oracles κ g
abbrev realS := keyedOf (Party.oracles κ (merge g s))
abbrev drawnS (c : Committee) (v : Vault p) (i : ℕ) (w : Wallet p) (R : Seed → Seed32) := keyedOf (Drawn.oracles κ g c v i w R)
theorem real_put : Party.oracles κ (merge g s) = put (base κ g) (realS κ g s) := rfl
theorem drawn_put (c v i) (w : Wallet p) (R) : Drawn.oracles κ g c v i w R = put (base κ g) (drawnS κ g c v i w R) := rfl
theorem half_glue (a b : Seed32) : (List.ofFn (glue a b)).take 32 = List.ofFn a :=
  List.ext_getElem (by simp) fun k h1 h2 => by simp [glue]
theorem take_lo (v : Seed) : (List.ofFn v).take 32 = List.ofFn (lo v) := List.ext_getElem (by simp) fun k h1 h2 => by simp [lo]
theorem drop_hi (v : Seed) : (List.ofFn v).drop 32 = List.ofFn (hi v) := List.ext_getElem (by simp) fun k h1 h2 => by simp [hi]
theorem at_eq (G : Table) (l) {b : Bytes} (h : b.length < 2 ^ 64) : G.at l b = G (l, inp b) := by unfold Table.at inp; rw [dif_pos h, dif_pos h]
theorem digest_len (k b) : ((base κ g).digest k b).length = 64 := List.length_ofFn
theorem word_len (n) : (word n).length = 4 := by simp [word]
theorem lk_len (i) : (lk links i).length = 64 := List.length_ofFn
theorem ck_len (i) : (ck κ g ids i).length = 96 := by simp [ck, identity, digest_len]
theorem party_val (l : Fin p.N) : party p (l.val + 1) = some l := by simp [party, Nat.succ_le_of_lt l.2]
theorem party_of {i} (h : i ∈ upTo p.N) : ∃ l : Fin p.N, i = l.val + 1 := by
  simp only [upTo, List.mem_range'_1] at h; exact ⟨⟨i - 1, by omega⟩, by simp; omega⟩
theorem lk_val (l : Fin p.N) : lk links (l.val + 1) = List.ofFn (links l) := by simp [lk, Circuit.nth]
variable {κ g s ids links}
theorem signs_of {c i R h} {v : Vault p} {w : Wallet p} (hl : h.length = 64) (hR : ∀ y, R y = s (.sign, inp (ck κ g ids i ++ h ++ List.ofFn y), false)) :
    Signs (base κ g) (realS κ g s) (drawnS κ g c v i w R) (identity p κ ids i h) (mine κ ids i) := fun pu what hw => by
  have e : List.ofFn (fun k : Fin 64 => what.getD k.val 0) = what := List.ext_getElem (by simp [hw]) fun k h1 h2 => by
    rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h2]
  show (base κ g).sign _ _ _ (List.ofFn (R _)) = (base κ g).sign _ _ _ (List.take 32 (List.ofFn ((merge g s).at .signCoins (ck κ g ids i ++ h ++ what))))
  rw [hR, e, at_eq _ _ (by simp [ck_len, hl, hw])]; exact congrArg _ (half_glue ..).symm
theorem kem_of {c i w R} {v : Vault p} (hi : Honest p i) (hv : v.kem = fun i => whole s .kem (inp (List.ofFn (links i)))) :
    (drawnS κ g c v i w R).linkKemSeed [] = (realS κ g s).linkKemSeed (lk links i) := by
  obtain ⟨j, -, rfl⟩ := hi
  show List.ofFn ((party p _).elim 0 v.kem) = List.ofFn ((merge g s).at .linkKemSeed _)
  rw [party_val, at_eq _ _ (by simp [lk_len]), lk_val, hv]; rfl
/-- The coins of links stand at the places of the code. -/
def Linked (κ : Fixed) (g : Table) (s : Pt → Seed32) (links : Fin p.N → Seed) (c : Committee) (v : Vault p) : Prop := ∀ i l : Fin p.N,
  (List.finRange p.N).find? (fun k => (base κ g).digest 9 (c.linkKey (l.val + 1)) = (base κ g).digest 9 (c.linkKey (k.val + 1))) = some l →
  v.coins i l = s (.link, inp (lk links (i.val + 1) ++ (base κ g).digest 9 (c.linkKey (l.val + 1))), false)
theorem links_of {c i w R} {v : Vault p} (hi : Honest p i) (hc : c.keys.length = p.N) (hv : Linked κ g s links c v) : ∀ l ∈ c.all,
    (drawnS κ g c v i w R).linkCoins [] ((base κ g).digest 9 (c.linkKey l)) = (realS κ g s).linkCoins (lk links i) ((base κ g).digest 9 (c.linkKey l)) := by
  obtain ⟨j, -, rfl⟩ := hi
  intro l hl; obtain ⟨l, rfl⟩ := party_of (hc ▸ hl : l ∈ upTo p.N)
  show List.ofFn ((party p _).elim 0 fun me => (List.find? _ _).elim 0 (v.coins me)) = List.take 32 (List.ofFn ((merge g s).at .linkCoins _))
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l, List.mem_finRange l, by simp⟩ : ((List.finRange p.N).find? fun k =>
    decide ((base κ g).digest 9 (c.linkKey (l.val + 1)) = (base κ g).digest 9 (c.linkKey (k.val + 1)))).isSome)
  have e := List.find?_some hk; simp only [decide_eq_true_eq] at e
  rw [party_val, at_eq _ _ (by simp [lk_len, digest_len]), hk]; dsimp only [Option.elim]
  rw [hv j k (by rw [← e]; exact hk), ← e]; exact (half_glue ..).symm
/-- The keys and coins of a dealing stand at the places of the code. -/
def Dealt (s : Pt → Seed32) (w : Wallet p) (cell : Bytes) : Prop := ∀ l : Fin p.N,
  w.keys l = s (.key, inp (cell ++ word (l.val + 1)), false) ∧ w.coins l = s (.coin, inp (cell ++ word (l.val + 1)), false)
theorem keys_of {c v i R σ sid} {w : Wallet p} (hc : c.keys.length = p.N) (h1 : σ.length = 32) (h2 : sid.length = 64)
    (hw : Dealt s w (σ ++ (sid ++ word i))) : Keys (realS κ g s) (drawnS κ g c v i w R) (· ∈ c.all) σ (zeros 32) sid i := fun l hl => by
  obtain ⟨l, rfl⟩ := party_of (hc ▸ hl : l ∈ upTo p.N)
  have e : σ ++ sid ++ word i ++ word (l.val + 1) = σ ++ (sid ++ word i) ++ word (l.val + 1) := by simp
  constructor
  · show List.ofFn ((party p _).elim 0 w.keys) = List.take 32 (List.ofFn ((merge g s).at .dealtKey (σ ++ sid ++ word i ++ word (l.val + 1))))
    rw [party_val, at_eq _ _ (by simp [word_len, h1, h2]), e]; dsimp only [Option.elim]; rw [(hw l).1]; exact (half_glue ..).symm
  · show List.ofFn ((party p _).elim 0 w.coins) = List.take 32 (List.ofFn ((merge g s).at .spareCoins (σ ++ sid ++ word i ++ word (l.val + 1))))
    rw [party_val, at_eq _ _ (by simp [word_len, h1, h2]), e]; dsimp only [Option.elim]; rw [(hw l).2]; exact (half_glue ..).symm
end Gyre.Party.Seeds
