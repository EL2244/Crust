import Gyre.Party.Bridge.Statement.Drawn
/-! # A member reads its seeds at few places: formats and dealings -/
noncomputable section
namespace Gyre.Party.Seeds
open Common Classical

/-- The calls that read a secret seed. -/
structure Keyed where
  (linkKemSeed : Bytes → Bytes) (linkCoins : Bytes → Bytes → Bytes) (batchSeed nonce spareSeed hedgeSeed : Bytes → Bytes → Bytes → Bytes)
  (signCoins : Bytes → Bytes → Bytes → Bytes → Bytes) (sessionSeed : Bytes → Bytes → ℕ → Bytes)
  (dealtKey spareCoins : Bytes → Bytes → ℕ → ℕ → Bytes) (hedge : Bytes → ℕ → Bytes)
@[reducible] def put (O : Oracles) (S : Keyed) : Oracles :=
  { O with
    linkKemSeed := S.linkKemSeed, linkCoins := S.linkCoins, batchSeed := S.batchSeed, nonce := S.nonce, spareSeed := S.spareSeed
    hedgeSeed := S.hedgeSeed, signCoins := S.signCoins, sessionSeed := S.sessionSeed, dealtKey := S.dealtKey, spareCoins := S.spareCoins
    hedge := S.hedge }
variable {O : Oracles} {S S' : Keyed}

theorem parties_mem {b i within l} (h : parties b i within = some l) : ∀ x ∈ l, x ∈ within := by
  unfold parties at h; dsimp only at h; split at h
  · cases h; rename_i c; exact fun x hx => (c.2.2.2 x hx).2
  · cases h
theorem batchOf_mem {x b B} (h : batchOf O x b = some B) : ∀ l ∈ B.listed, l ∈ x.who.all := by
  unfold batchOf at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; exact parties_mem hl
  · cases h
theorem batchOf_sid (hd : ∀ k b, (O.digest k b).length = 64) {x b B} (h : batchOf O x b = some B) : B.sid.length = 64 := by
  unfold batchOf at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; exact hd ..
  · cases h
theorem objections_mem {c within b i l} (h : objections O c within b i = some l) : ∀ a ∈ l, a.1 ∈ within := by
  unfold objections at h; dsimp only at h; split at h
  · cases h; rename_i c; intro a ha; obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha; exact (c.2.2.2 r hr).2.1
  · cases h
theorem request_mem {b i members f r} (h : request b i members f = some r) : ∀ l ∈ r.active, l ∈ members := by
  unfold request at h
  obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h; exact parties_mem hl
  · cases h
theorem group_mem (r : Request) (f b) : ∀ l ∈ r.group f b, l ∈ r.active := fun l hl => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
  have := List.mem_range.1 (List.mem_filter.1 hk).1
  rw [List.getD_eq_getElem _ _ this]; exact List.getElem_mem _
theorem proofs_mem {r : Run} {b i l} (h : Member.proofs r b i = some l) : ∀ a ∈ l, a.1 ∈ r.members := by
  unfold Member.proofs at h
  obtain ⟨l', hl, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨o, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h; intro a ha
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 ha; exact parties_mem hl _ (List.getElem_mem _)

/-- The two families give the same keys and coins to the parties `ok`, under the seeds `σ` and `σ'`. -/
def Keys (S S' : Keyed) (ok : ℕ → Prop) (σ σ' sid : Bytes) (i : ℕ) : Prop :=
  ∀ l, ok l → S'.dealtKey σ' sid i l = S.dealtKey σ sid i l ∧ S'.spareCoins σ' sid i l = S.spareCoins σ sid i l
variable {ok : ℕ → Prop} {σ σ' : Bytes} {B : Batch} {i : ℕ}
theorem seal_eq (h : Keys S S' ok σ σ' B.sid i) {l} (hl : ok l) (sp e) : B.seal (put O S') sp σ' i l e = B.seal (put O S) sp σ i l e := by
  cases e with
  | none => rfl
  | some e => simp only [Batch.seal, (h l hl).1]
theorem fresh_eq (h : Keys S S' ok σ σ' B.sid i) {l} (hl : ok l) : B.fresh (put O S') σ' i l = B.fresh (put O S) σ i l := by
  simp only [Batch.fresh, seal_eq h hl, (h l hl).2]
theorem seals_eq (h : Keys S S' ok σ σ' B.sid i) (hB : ∀ l ∈ B.listed, ok l) {c : Committee} {link link'}
    (hl : ∀ l, ok l → S'.linkCoins link' (O.digest 9 (c.linkKey l)) = S.linkCoins link (O.digest 9 (c.linkKey l))) :
    B.seals (put O S') c i σ' link' = B.seals (put O S) c i σ link :=
  List.map_congr_left fun l m => by simp only [fresh_eq h (hB l m), seal_eq h (hB l m), linkTo, hl l (hB l m)]
theorem deal_eq (h : Keys S S' ok σ σ' B.sid i) (hB : ∀ l ∈ B.listed, ok l) (seals) :
    B.deal (put O S') i σ' seals = B.deal (put O S) i σ seals := by
  have a : ((B.seeded i).map fun l => B.stream (put O S') (S'.dealtKey σ' B.sid i l) i l) =
      (B.seeded i).map fun l => B.stream (put O S) (S.dealtKey σ B.sid i l) i l :=
    List.map_congr_left fun l m => by rw [(h l (hB l (List.mem_filter.1 m).1)).1]; rfl
  unfold Batch.deal; dsimp only; rw [a]
  rw [List.map_congr_left (l := B.listed.zip seals) (g := fun (l, s) => if l = i then [] else s ++ O.keyName (S.dealtKey σ B.sid i l) B.sid i l ++
    if l ∈ B.seeded i then [] else pack (List.zipWith (· - ·) (through (B.seeded i) ((B.seeded i).map fun l =>
      B.stream (put O S) (S.dealtKey σ B.sid i l) i l) l B.len) (B.stream (put O S) (S.dealtKey σ B.sid i l) i l)))
    fun ⟨l, s⟩ m => by dsimp only; rw [(h l (hB l (List.of_mem_zip m).1)).1]; rfl]
  rfl
/-- The two identities sign alike. -/
def Signs (O : Oracles) (S S' : Keyed) (a a' : Identity) : Prop :=
  ∀ purpose what, what.length = 64 → a'.sign (put O S') purpose what = a.sign (put O S) purpose what
end Gyre.Party.Seeds
