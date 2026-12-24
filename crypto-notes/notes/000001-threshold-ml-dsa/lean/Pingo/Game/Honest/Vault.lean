import Pingo.Game.Honest.Seats

/-! # Pingo, an honest run: what the vault answers, at a fixed table -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
open Relation (Shared Sent masks)
variable {Γ : Family} {α : Type}

/-- How oracles and resources answer the code of party `i`. -/
def codeRel (g : Table Γ) (bad : Party Γ → Prop) (i : Party Γ) : Rel (Ora Γ ⊕ Ask Γ) (Two Ora.Ans Ask.Ans) (Ideal Γ)
  | .inl o, z, r, z' => r = g o ∧ z' = z
  | .inr x, z, r, z' => (r, z') = z.answer bad (some i) x
variable {g : Table Γ} {bad : Party Γ → Prop} {z : Ideal Γ} {L : Layout Γ} {j : Place Γ}

section Reads
variable {i : Party Γ}
theorem gives_oracles {p : Prog (Ora Γ) Ora.Ans α} {v : α} (h : Gives (fix g) p () v) : Gives (codeRel g bad i) (onOracles p) z v :=
  Gives.via (fun _ _ _ => can_call) h
theorem can_oracles {p : Prog (Ora Γ) Ora.Ans α} {a : α} {z' : Ideal Γ} (h : Can (codeRel g bad i) (onOracles p) z a z') :
    Can (fix g) p () a () ∧ z' = z := by
  obtain ⟨_, c, e⟩ := (can_via.1 h).follow (H' := fix g) (S := fun s _ => s = z) (u := ())
    (fun x s r t _ e k => ⟨(), (can_call.1 k).1, (can_call.1 k).2.trans e⟩) rfl
  exact ⟨c, e⟩
theorem gives_ora (o : Other Γ) : Gives (codeRel g bad i) (ora o) z (g (.other o)) := fun _ _ => can_call
theorem gives_read (G : Finset (Party Γ)) (c : Cell Γ) :
    Gives (codeRel g bad i) (ask (.read G c)) z (if i ∈ G then z.tapes G c else default) := fun _ _ =>
  can_call.trans (by simp [codeRel, Ideal.answer])
end Reads
variable (z L j) in
/-- A cell on the tapes of all sets, as place `j` reads it. -/
def seen (c : Cell Γ) (U : Sets Γ.row.T Γ.row.f) : c.Ans := if L.S j ∈ L.group U then z.tapes (L.group U) c else default
theorem agree_seen (c : Cell Γ) : Agree j (seen z L j c) (cellsAt z.tapes L c) := fun U e => if_pos ((mem_group L j U).2 e)
theorem agree_elem (x : Elem Γ) : Agree (X := F) j (seen z L j (.elem x)) (cellsAt z.tapes L (.elem x)) := agree_seen (.elem x)
theorem gives_cells (c : Cell Γ) : Gives (codeRel g bad (L.S j)) (cells L c) z (seen z L j c) := .every fun _ => gives_read _ _
variable (z L j) in
def seenPieces (x : Masked Γ) (U : Sets Γ.row.T Γ.row.f) : ℤ := Masks.read (x.size + 43) (Masks.fill (seen z L j (.piece x) U)) 0
theorem agree_pieces (x : Masked Γ) : Agree j (seenPieces z L j x) (piecesAt z.tapes L x) :=
  (agree_seen (.piece x)).map fun v => Masks.read (x.size + 43) (Masks.fill v) 0
theorem gives_pieces (x : Masked Γ) : Gives (codeRel g bad (L.S j)) (pieces L x) z (seenPieces z L j x) := (gives_cells _).map _
theorem gives_pairs (c : Cell Γ) : Gives (codeRel g bad (L.S j)) (pairs L j c) z (pairAt z.tapes L c j) :=
  .every fun _ => (gives_read _ _).as (if_pos (mem_insert_self ..))
theorem gives_bits (pid : Dig) (b k : Serial) (p : Place Γ) :
    Gives (codeRel g bad (L.S j)) (bits L pid b k p) z fun l => seen z L j (.bit pid b k p l) := .every fun _ => gives_cells _
variable (z L j) in
def seenMasks (n : Name Γ) (p : Place Γ) : Shared (Sets Γ.row.T Γ.row.f → ℤ) :=
  ⟨fun t => seenPieces z L j (.kappa n.pid (turnOf p n.b) n.i t), fun e => seenPieces z L j (.leaf n.pid n.b n.i e),
    fun e => seenPieces z L j (.later n.ct n.k n.i e), fun l U => (seen z L j (.bit n.pid n.b n.k p l) U).toNat⟩
theorem gives_masksOf (n : Name Γ) (p : Place Γ) :
    Gives (codeRel g bad (L.S j)) (masksOf L n (turnOf j n.b) p) z (seenMasks z L j n p) :=
  (Gives.every fun _ => gives_pieces _).bind <| (Gives.every fun _ => gives_pieces _).bind <|
    (Gives.every fun _ => gives_pieces _).bind <| (gives_bits _ _ _ _).bind (.pure _)
theorem gives_foldsOf (n : Name Γ) :
    Gives (codeRel g bad (L.S j)) (foldsOf L n) z fun m => seen z L j (.elem (.fold n.ct n.k n.i m)) := .every fun _ => gives_cells _
theorem agree_sums (n : Name Γ) (p : Place Γ) (l) : Agree j ((seenMasks z L j n p).sums l) ((masksAt z.tapes L n p).sums l) :=
  (agree_seen (.bit n.pid n.b n.k p l)).map fun v : Bool => (v.toNat : ℤ)
theorem masks_seen (n : Name Γ) : masks j (seenMasks z L j n j) = masks j (masksAt z.tapes L n j) := by
  ext <;> simp only [masks, Shared.map]
  exacts [congrArg value (agree_pieces _).without, congrArg value (agree_pieces _).without,
    congrArg value (agree_pieces _).without, congrArg value (agree_sums n j _).without]
theorem points_seen (n : Name Γ) (p : Place Γ) (v : Sent) :
    Relation.points Γ.places p (seenMasks z L j n p) v j = Relation.points Γ.places p (masksAt z.tapes L n p) v j := by
  have k {r r' : Sets Γ.row.T Γ.row.f → ℤ} (h : Agree j r r') : Γ.places.point (without p fun U => (r U : F)) j =
    Γ.places.point (without p fun U => (r' U : F)) j := ((h.map Int.cast).other p).point _
  exact congrArg v.unmasked (Shared.ext (funext fun _ => k (agree_pieces _)) (funext fun _ => k (agree_pieces _))
    (funext fun _ => k (agree_pieces _)) (funext fun _ => k (agree_sums n p _)))
theorem gives_point (x : Item Γ) : Gives (codeRel g bad (L.S j)) (x.point L j) z (x.pointAt z.tapes L j) :=
  (gives_masksOf _ _).bind <| (gives_foldsOf _).bind <| (Gives.pure _).as <| by
    have e : ∀ m, Γ.places.point (without x.p (seen z L j (.elem (.fold x.name.ct x.name.k x.name.i m)))) j =
      Γ.places.point (without x.p (foldsAt z.tapes L x.name m)) j := fun m => ((agree_elem _).other _).point _
    simp only [Item.pointAt, Item.check, points_seen, e]

/-! ## Step 8 -/
variable {A : Mat} {part : Finset (Party Γ) → Part}
/-- The secrets that Entries reads. -/
def secrets (x : Part) (a : Secret Γ) (ϱ : ℤ) (r : Shared ℤ) : Squares.Secrets :=
  ⟨x.kappa, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, r.sums⟩
variable (g L j) in
/-- The proof is one that the prover makes on the secrets `a`, apart from its path. -/
def Proved (T : Tapes Γ) (x : Part) (n : Name Γ) (P : Relation.Public) (a : Secret Γ) (π : Proof) : Prop :=
  ∃ ϱ ∈ (Γ.draws.radius a.held).support,
    let r := masks j (masksAt T L n j); let y := secrets x a ϱ r; let v := (y.filled Γ.row P).masked r
    let h : Dig × (Fin 37 → F) := g (.first ⟨n, P.sent, v.leaf, v.later⟩)
    let μ m := value (without j (foldsAt T L n m))
    let c := claim (Γ := Γ) P ((y.filled Γ.row P).map Int.cast) (μ none) h.2
    y.Passes Γ.row P ∧ v.Lengths Γ.row ∧ π.salt = a.salt ∧ π.leaf = v.leaf ∧ π.later = v.later ∧
    ∃ t s, Can (fix g) ((Folding.fold 9 c.X c.Y (levels μ)).serve (Folding.chain (S := Γ.shape)) (0, h.1)) () (t, s) () ∧
      π.pairs = t.v ∧ π.last = t.x
variable (L j) in
/-- The prover has a reason to refuse. -/
def Fails (T : Tapes Γ) (x : Part) (n : Name Γ) (P : Relation.Public) (a : Secret Γ) : Prop :=
  ∃ ϱ ∈ (Γ.draws.radius a.held).support, let r := masks j (masksAt T L n j); let y := secrets x a ϱ r
    ¬ y.Passes Γ.row P ∨ ¬ ((y.filled Γ.row P).masked r).Lengths Γ.row
theorem can_prove {n : Name Γ} {P : Relation.Public} {a : Secret Γ} {o : Option Proof} {z' : Ideal Γ}
    (h : Can (codeRel g bad (L.S j)) (prove part L j n P a) z o z') : z' = z ∧
    o.elim (Fails L j z.tapes (part (L.team n.b)) n P a) (Proved g L j z.tapes (part (L.team n.b)) n P a) := by
  replace h := can_draw.1 h
  obtain ⟨ϱ, hϱ, h⟩ := h
  replace h := (gives_masksOf n j).seq.1 h
  rw [masks_seen] at h
  simp only [Squares.Secrets.entries] at h
  split_ifs at h with e
  · rw [Option.elim_some] at h
    split_ifs at h with e'
    · replace h := can_bind.1 ((gives_foldsOf n).seq.1 ((gives_oracles (.call _)).seq.1 h))
      obtain ⟨⟨t, s⟩, _, c, h⟩ := h
      obtain ⟨rfl, rfl⟩ := can_pure.1 h
      obtain ⟨c, ez⟩ := can_oracles c
      have q : ∀ m, without j (seen z L j (.elem (.fold n.ct n.k n.i m))) = without j (foldsAt z.tapes L n m) :=
        fun m => (agree_elem _).without
      simp only [q] at c
      exact ⟨ez, ϱ, hϱ, e, e', rfl, rfl, rfl, t, s, c, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := can_pure.1 h; exact ⟨rfl, ϱ, hϱ, .inr e'⟩
  · obtain ⟨rfl, rfl⟩ := can_pure.1 h; exact ⟨rfl, ϱ, hϱ, .inl e⟩
end Pingo.Honest
