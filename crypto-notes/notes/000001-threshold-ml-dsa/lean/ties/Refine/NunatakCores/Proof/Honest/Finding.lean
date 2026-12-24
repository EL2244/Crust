import Refine.NunatakCores.Proof.Honest.Base
/-! # Layer keys, approvals and heads -/
noncomputable section
namespace Refine.NunatakCores.Proof.Honest
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ntt intt multiplyNTT)
open Refine.Mldsa (rq read)
open nunatak_cores.party (Party Approval)

theorem symmetric_holds : Symmetric := by
  intro k k' group h h' n setup pair mark
  have a : k.me.val < k.terms.n.val := h.fit.me
  have b : k'.me.val < k'.terms.n.val := h'.fit.me
  have a' : k.me.val < k'.terms.n.val := n ▸ a
  have b' : k'.me.val < k.terms.n.val := n ▸ b
  simp only [layerKeys, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range a', List.getElem?_range b', Option.map_some,
    Option.getD_some]
  by_cases c : k'.me.val = k.me.val
  · rw [if_pos c, if_pos c.symm]
  · rw [if_neg c, if_neg (Ne.symm c), tape, tape, padTape, padTape, mark, pair, setup, pairTape, pairTape, min_comm, max_comm]

theorem mac_length (P A g l a j) : (Signer.mac P A g l a j).length = 32 := by simp [Signer.mac, approval, short, Mldsa.read]

theorem cut_flatMap {α : Type} [Inhabited α] (f : α → Bytes) (hf : ∀ x, (f x).length = 32) :
    ∀ (l : List α) (i : ℕ), i < l.length → ((l.flatMap f).drop (32 * i)).take 32 = f l[i]!
  | a :: l, 0, _ => by simp [List.take_left' (hf a)]
  | a :: l, i + 1, h => by
    rw [List.flatMap_cons, show 32 * (i + 1) = (f a).length + 32 * i by rw [hf]; ring, List.drop_length_add_append,
      cut_flatMap f hf l i (by simpa using h)]
    simp

theorem macs_pass (P : ℕ → Party) (A : ℕ → Approval) (S i : ℕ) (m : Memory Flying) (a : Opened Flying) (answers : List Bytes) (rest : Bytes)
    (j : ℕ) (ej : j = (listed S)[i]!) (hi : i < (listed S).length) (hS : S < 2 ^ 32) (hg : a.key.1.length = 64) (ne : listed a.approvers ≠ [])
    (me : (P j).share.me.val = j)
    (h : ∀ v ∈ members a.approvers, (P v).share.me.val = v ∧ (P v).share.group.kid = (P j).share.group.kid ∧
      (P v).keys.«name» = (P j).keys.«name» ∧ (A v).message = (A j).message ∧ (Signer.layer (P v))[j]! = (Signer.layer (P j))[v]!)
    (e : (listed a.approvers).mapM (fun v => (Signer.approves (P v) (A v) (a.key.1 ++ le 4 S)).toOption) = some answers) :
    (Signer.approved (P j) (A j) m a ((cut answers (32 * i) 32).flatten ++ rest)).1 = .ok (32 * (listed a.approvers).length, []) := by
  obtain ⟨e1, e2⟩ := of_mapM e
  have macs : (cut answers (32 * i) 32).flatten = (listed a.approvers).flatMap fun v => Signer.mac (P j) (A j) a.key.1 v v j := by
    rw [e2, cut, List.map_map, List.flatMap_def]
    refine congrArg _ (List.map_congr_left fun v hv => ?_)
    obtain ⟨h1, h2, h3, h4, h5⟩ := h v (mem_listed.1 hv)
    have e1 := e1 v hv
    have n : number ((a.key.1 ++ le 4 S).drop 64) = S := by rw [List.drop_left' hg, number_le]; exact Nat.mod_eq_of_lt hS
    have : (Signer.approves (P v) (A v) (a.key.1 ++ le 4 S)).toOption =
        some ((listed S).flatMap fun u => Signer.mac (P v) (A v) a.key.1 u v u) := by
      rw [Signer.approves] at e1 ⊢
      rw [n, List.take_left' hg, h1] at e1 ⊢
      split_ifs at e1 ⊢
      · cases e1
      · rfl
      · cases e1
    rw [Function.comp_apply, this, Option.getD_some, cut_flatMap _ (fun _ => mac_length ..) _ _ hi, ← ej]
    simp only [Signer.mac, h2, h3, h4, h5]
  have len : ((listed a.approvers).flatMap fun v => Signer.mac (P j) (A j) a.key.1 v v j).length = 32 * (listed a.approvers).length := by
    rw [Batch.length_flatMap (n := 32) fun _ => mac_length ..]
  have pos := List.length_pos_iff.2 ne
  rw [Signer.approved, macs, me]
  rw [if_neg (by rw [List.length_append, len]; omega), List.take_left' len, if_neg (by simp)]

theorem head_finds {φ : Type} (m : Memory φ) (i kind : ℕ) (rest : Bytes) (a : Opened φ) (ha : a ∈ m.attempts[i]?) (hk : kind < 256)
    (hn : a.key.2 < 256) (hg : a.key.1.length = 64)
    (first : ∀ i' < i, ∀ a' ∈ m.attempts[i']?, ¬ (a'.key.2 = a.key.2 ∧ a.key.1.take 8 <+: a'.key.1)) :
    let b := head kind a.key ++ rest
    (b.getD 0 0).val = kind ∧ m.attempt ((b.drop 1).take 8) (b.getD 9 0).val = some i ∧ b.drop 10 = rest := by
  have l8 : (a.key.1.take 8).length = 8 := by simp [hg]
  have one (n : ℕ) : le 1 n = [Fin.ofNat 256 n] := by simp [le]
  intro b
  have eb : b = Fin.ofNat 256 kind :: (a.key.1.take 8 ++ Fin.ofNat 256 a.key.2 :: rest) := by simp [b, head, one]
  have nine : b.getD 9 0 = Fin.ofNat 256 a.key.2 := by
    rw [eb, List.getD_cons_succ, List.getD_append_right _ _ _ _ l8.le, l8]; rfl
  refine ⟨by rw [eb]; exact Nat.mod_eq_of_lt hk, ?_, ?_⟩
  · rw [nine, eb, List.drop_one, List.tail_cons, List.take_left' l8, show (Fin.ofNat 256 a.key.2).val = a.key.2 from Nat.mod_eq_of_lt hn,
      Memory.attempt]
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    refine List.findIdx?_eq_some_iff_getElem.2 ⟨hi, by simp [List.take_prefix], fun j hj => ?_⟩
    simpa using first j hj _ (List.getElem?_eq_getElem (hj.trans hi))
  · rw [eb, List.drop_succ_cons, show 9 = (a.key.1.take 8).length + 1 by rw [l8], List.drop_length_add_append]; rfl

theorem finding_holds : Finding :=
  ⟨fun P A S i m a answers rest => macs_pass P A S i m a answers rest _ rfl, fun _ m i kind rest a ha => head_finds m i kind rest a ha⟩

end Refine.NunatakCores.Proof.Honest
