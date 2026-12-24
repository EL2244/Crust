import Refine.GlazeProof.Proof.GameValues
import Refine.GlazeProof.Proof.GamePaths
import Refine.GlazeProof.Proof.Top
/-! # The check of the game passes where the verifier accepts -/
noncomputable section
namespace Refine.Glaze.Argument
open Classical Rust Finset
open Common (Bytes Seed Dig fixed)
open Fips204.Keccak (encodeString)
open _root_.Glaze.Game hiding Proof entry digit slack
variable {Γ : Setting}

/-- What an accepted proof has passed. -/
theorem accepted {H : Hash} {L : Level} {s : Input} {B : Bytes} (h : verify H L s B = some (.Ok ())) :
    WellFormed s ∧ ∃ m, decode L B = some m ∧
      digest H L "glaze-proof/block-commitment" (encodeString s.context ++ m.root ++ elements m.test) = s.block.take L.hash ∧
      let T := statement L s ++ tagged "root" m.root ++ taggedF "test" m.test ++ taggedF "post" m.later
      let T' := T ++ (m.q1 ++ m.q2).flatMap (taggedF "q")
      let T'' := T' ++ taggedF "evaluations" m.v ++ taggedF "masked evaluations" m.vbar ++ taggedN "nonce" m.nonce
      ∃ γt γ e drawn, matrix (challenges H "glaze-proof/block" (tagged "context" s.context ++ tagged "root" m.root) "degree test")
          L.tests L.nr = some γt ∧ matrix (challenges H "glaze-proof/transcript" T "combination") L.reps 762 = some γ ∧
        distinct (sample (challenges H "glaze-proof/transcript" T' "points")) (2 ^ 20 ≤ ·.val) L.points = some e ∧
        number (Mldsa.read (challenges H "glaze-proof/transcript" T'' "grind") 0 8) % 2 ^ 12 = 0 ∧
        distinct (position (challenges H "glaze-proof/transcript" T'' "positions")) (fun _ => True) L.queries = some drawn ∧
        Opens H L s.context m γt e ((List.range (2 ^ 13)).filter (· ∈ drawn)) ∧ Checks L s m γ e := by
  unfold verify at h
  split at h
  · cases h
  rename_i hw
  split at h
  · cases h
  rename_i m hm
  split at h
  · cases h
  rename_i hd
  refine ⟨not_not.1 hw, m, hm, not_not.1 hd, ?_⟩
  obtain ⟨γt, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨γ, h2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨e, h3, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · cases h
  rename_i h4
  obtain ⟨drawn, h5, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  rename_i h6
  split at h
  · cases h
  rename_i h7
  exact ⟨γt, γ, e, drawn, h1, h2, h3, not_not.1 h4, h5, not_not.1 h6, not_not.1 h7⟩

theorem fixed_ora {β : Type} (g : (z : Ora₃ Γ) → z.Ans) (z : Ora₃ Γ) (f : z.Ans → Code₃ Γ β) :
    fixed g (ora₃ z >>= f) = fixed g (f (g z)) := rfl
theorem digest_48 (H : Hash) (l : String) (x : Bytes) : (digest H level192 l x).length = 48 := by simp [digest, Mldsa.read, level192]
theorem same_statement (s : Input) (d : Seed) (more : Bytes) (h : s.block = .ofFn d) :
    statement level192 { s with block := .ofFn d ++ more } = statement level192 s := by
  have : (List.ofFn d ++ more).take level192.hash = s.block.take level192.hash := by
    rw [h, List.take_append_of_le_length (by simp [level192])]
  simp only [statement, this]

theorem challenge_of (K : Naming Γ) (b s d x) : (inputOf K b s d x).challenge = List.ofFn s.2.2.1 := by
  obtain ⟨n, ct, c, O, δ, δ', lam, o, ℓ⟩ := s
  simp only [inputOf]
theorem checks_block (s : Input) (y : Bytes) (m γ e) : Checks level192 { s with block := y } m γ e ↔ Checks level192 s m γ e := by
  simp only [Checks, Relations, globals]

theorem at_index {α : Type} [BEq α] [LawfulBEq α] (l : List α) (p : α) (h : p ∈ l) : (p, l.idxOf p) ∈ l.zipIdx :=
  List.mem_zipIdx_iff_getElem?.2 (List.getElem?_idxOf h)

theorem checked : Checked := by
  intro Γ H K b s d x more B hv
  obtain ⟨hw, m, hm, hd, γt, γ, e, drawn, h1, h2, h3, h4, h5, h6, h7⟩ := accepted hv
  have sM := decode_shaped hm
  obtain ⟨π₀, hπ⟩ := carries_of m sM
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hπ π₀.shown
  dsimp only at c1 c2 c3 c4 c5 c6 c7 c8
  have eb : (inputOf K b s d x).block = .ofFn d := rfl
  have ec : (inputOf K b s d x).context = K.context b := rfl
  rw [same_statement _ d more eb] at h2 h3 h4 h5
  dsimp only at hd h1 h6
  rw [ec] at hd h1 h6
  have hp := positions_of (L := level192) h5
  generalize hpos : (List.range (2 ^ 13)).filter (· ∈ drawn) = pos at h6 hp
  have mem : ∀ p : Fin 8192, p.val ∈ drawn ↔ p.val ∈ pos := fun p => by simp [← hpos]
  let g := table H K
  let t : Start Γ := (b, s, d, x, π₀.root, π₀.test, π₀.later)
  have t1 : atMix K t = statement level192 (inputOf K b s d x) ++ tagged "root" m.root ++ taggedF "test" m.test ++
      taggedF "post" m.later := by rw [c1, c2, c3]; rfl
  have t2 : atPoints K t π₀.q = atMix K t ++ (m.q1 ++ m.q2).flatMap (taggedF "q") := by rw [c4, c5]; rfl
  have t3 : atFinish K t π₀.q π₀.v π₀.nonce = atPoints K t π₀.q ++ taggedF "evaluations" m.v ++
      taggedF "masked evaluations" m.vbar ++ taggedN "nonce" m.nonce := by rw [c6, c7, c8]; rfl
  rw [← t1] at h2 h3 h4 h5
  rw [← t2] at h3 h4 h5
  rw [← t3] at h4 h5
  have g1 : g (.block b π₀.root π₀.test) = d := by
    show fix 48 _ = d
    rw [← c1, ← c2, hd, List.take_append_of_le_length (by simp [level192]), List.take_of_length_le (by simp [level192]), fix_ofFn]
  have g2 : g (.degree b π₀.root) = fun (j : Fin 20) (k : Fin 4) (r : Fin 22) => (γt.getD j []).getD (22 * k + r) 0 := by
    rw [c1] at h1
    exact funext fun j => funext fun k => funext fun r => by
      show (((matrix _ level192.tests level192.nr).getD []).getD j []).getD _ 0 = _
      rw [h1, Option.getD_some]
  have g3 : g (.mix t) = fun j : Fin 5 => mixOf (γ.getD j []) := funext fun j => by
    show mixOf (((matrix _ level192.reps 762).getD []).getD j []) = _
    rw [h2, Option.getD_some]
  have g4 : g (.points t π₀.q) = fun i : Fin 6 => e.getD i 0 := funext fun i => by
    show ((distinct _ _ level192.points).getD []).getD i 0 = _
    rw [h3, Option.getD_some]
  have g5 : (g (.finish t π₀.q π₀.v π₀.nonce)).1 = 0 := Fin.ext h4
  have g6 : ∀ p, p ∈ (g (.finish t π₀.q π₀.v π₀.nonce)).2 ↔ p.val ∈ pos := fun p => by
    show p ∈ Finset.univ.filter (fun p : Fin 8192 => p.val ∈ (distinct _ _ level192.queries).getD []) ↔ _
    rw [h5, Option.getD_some, mem_filter, mem p, and_iff_right (mem_univ _)]
  let places := (List.finRange 8192).filter (· ∈ (g (.finish t π₀.q π₀.v π₀.nonce)).2)
  let top (n : ℕ) (k : Fin 4) (r : Fin 16) : Score := m.cols.getD ((n * 4 + k) * 16 + r) 0
  let salt (n : ℕ) : B24 := fix 24 (part m.salts (n * 24) 24)
  let leaf (p : Fin 8192) (n : ℕ) : Seed := g (.leaf b p
    (Glaze.Game.leafValues (g (.degree b π₀.root)) π₀.test (g (.points t π₀.q)) π₀.v p (top n)) (salt n))
  let leaves := places.zipIdx.map fun (p, n) => (p.val, List.ofFn (leaf p n))
  let node (l r : Bytes) : Bytes := .ofFn (g (.node (fix 48 l) (fix 48 r)))
  have pp : places.map Fin.val = pos := by
    rw [← hpos, show 2 ^ 13 = 8192 from rfl, ← List.map_coe_finRange_eq_range, List.filter_map]
    exact congrArg _ (List.filter_congr fun p _ => decide_eq_decide.2 ((g6 p).trans (mem p).symm))
  have lp : places.length = 27 := by rw [← List.length_map Fin.val, pp]; exact hp.1
  have inp : ∀ p, p ∈ places ↔ p ∈ (g (.finish t π₀.q π₀.v π₀.nonce)).2 := fun p => by
    rw [List.mem_filter, decide_eq_true_iff, and_iff_right (List.mem_finRange p)]
  have same : leaves = pos.zipIdx.map fun (p, n) => (p, digest H level192 "glaze-proof/leaf" (encodeString (K.context b) ++ le 4 p ++
      elements (leafValues level192 m e γt n (point p)) ++ part m.salts (n * level192.salt) level192.salt)) := by
    rw [← pp, List.zipIdx_map, List.map_map]
    refine List.map_congr_left fun ⟨p, n⟩ h => Prod.ext rfl ?_
    have hn : n < 27 := by simpa [lp] using (List.mem_zipIdx h).2.1
    have ls : (part m.salts (n * 24) 24).length = 24 := by
      have : m.salts.length = 27 * 24 := sM.salts
      simp only [part, List.length_take, List.length_drop]; omega
    show List.ofFn (fix 48 (digest H level192 _ _)) = _
    rw [ofFn_fix 48 _ (digest_48 H _ _), ofFn_fix 24 _ ls, g2, g4, ← leaf_values _ m (hπ π₀.shown) sM.cols γt e n hn p]
    rfl
  have leads : LeadsTo node leaves m.nodes m.root := by
    refine leadsTo_congr _ node (fun l r => digest_48 H _ _) (fun l r hl hr => ?_) _ _ _ (fun y hy => ?_) sM.nodes.2 (by rw [same]; exact h6)
    · show _ = List.ofFn (fix 48 (digest H level192 _ _))
      rw [ofFn_fix 48 _ (digest_48 H _ _), ofFn_fix 48 _ hl, ofFn_fix 48 _ hr]
    · obtain ⟨⟨p, n⟩, -, rfl⟩ := List.mem_map.1 hy
      exact List.length_ofFn
  have fst : leaves.map Prod.fst = pos := by rw [same, List.map_map]; simp [Function.comp_def]
  have paths := pathOf_climbs g leaves m.nodes m.root (fst ▸ hp.2.1) (fun y hy => hp.2.2 _ (fst ▸ List.mem_map_of_mem hy)) leads
  let shown (p : Fin 8192) : Option Column := if p ∈ places then
    some (top (places.idxOf p), salt (places.idxOf p), (pathOf node 13 (leaves, m.nodes) p).map (fix 48)) else none
  refine ⟨m, hm, { π₀ with shown }, hπ _, ?_, ?_⟩
  · unfold Shows
    dsimp only
    intro p
    simp only [shown, places, top, salt, node, leaves, leaf, g, t]
  unfold Glaze.Game.Proof.check
  rw [fixed_ora, fixed_ora]
  dsimp only
  rw [fixed_ora, fixed_ora, fixed_ora, fixed_bind g _ _ _ (fixed_each g 8192 _ (fun p => if p ∈ places then some π₀.root else none) fun p => ?_)]
  · refine congrArg PMF.pure (eq_true ⟨fun k => ?_, g1, g5, fun p hp => if_pos ((inp p).2 hp), ?_⟩)
    · have := hw.2.2.2.2.1
      dsimp only at this
      rw [challenge_of] at this
      exact abs_le.2 (this _ (List.mem_ofFn.2 ⟨k, rfl⟩))
    · show Identities t (g (.mix t)) π₀.q (g (.points t π₀.q)) π₀.v.1
      rw [g3, g4]
      exact identities K b s d x _ m (hπ π₀.shown) γ (matrix_sized h2) e (points_of (L := level192) h3) ((checks_block _ _ m γ e).1 h7)
  · by_cases c : p ∈ places
    · have e1 : shown p = some (top (places.idxOf p), salt (places.idxOf p), (pathOf node 13 (leaves, m.nodes) p).map (fix 48)) := by
        simp only [shown, if_pos c]
      rw [if_pos ((inp p).1 c), if_pos c, e1, Option.elim_some, fixed_ora]
      have := paths (p.val, List.ofFn (leaf p (places.idxOf p))) (List.mem_map.2 ⟨(p, places.idxOf p),
        at_index places p c, rfl⟩)
      rw [fix_ofFn, c1, fix_ofFn] at this
      dsimp only [leaf, node, t, g] at this ⊢
      with_reducible_and_instances exact this
    · rw [if_neg (fun k => c ((inp p).2 k)), if_neg c]
      rfl

theorem codeChecked : CodeChecked := by
  intro w64 Γ K b s d x more p st pr hp hs hl e h
  have r := verifies w64 level192 (by simp [levels]) p hp st hs pr hl
  rw [h, e] at r
  cases hv : verify cshake level192 { inputOf K b s d x with block := .ofFn d ++ more } (bytes pr.val) with
  | none =>
    rw [hv] at r
    have := congrArg Aeneas.Std.Result.match (show _ = _ from r)
    simp at this
  | some y =>
    rw [hv] at r
    obtain rfl : Aeneas.Std.core.result.Result.Ok () = y := by simpa [Runs] using r
    exact checked Γ cshake K b s d x more _ hv

theorem bridge : Bridge := ⟨sameRelation, proved, checked, codeChecked⟩

end Refine.Glaze.Argument
