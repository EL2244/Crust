import Freshet.Dealing.Statement.Reduction
/-! # The views game as the first layer of the reduction meets it

Through the second layer (`naming`) the first one meets the views game with two changes: a vote hashes `tab` with the body of
the block, and a table is taken only for the session in which its entries lie (`bareStep`). `NamingStep` says that this game is
won at most as often as the views game behind the second layer, but for a `tab` that comes late or twice. -/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

section Votes
open Views
variable {St : Views.Setting}
/-- The notarize vote of the views game, with `x` behind `tab` in the digest. -/
def notarizeAt (x : Bytes) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : Views.State St) :
    Views.O St (Option (Vote1 St) × Views.State St) :=
  match s.locks v, s.tabs i (v / St.L) with
    | some P, some (tab, ent) => if i ∉ St.C ∧ St.view M = v ∧ s.v1 i v = none ∧ (entAt ent v).isSome then do
        let dig ← hashG (.digest (List.ofFn tab ++ x))
        let α ← hashG (.mult dig)
        let Φ := firstLock P α
        let tags ← each St.N fun j => hashG (.tag dig false i j (Φ (St.x j) (St.x i)))
        let chk ← hashG (.check dig i (Φ 0 (St.x i)))
        pure (some ⟨fun b => Φ (St.x i) b, tags, chk⟩, { s with v1 := update s.v1 i (update (s.v1 i) v (some (M, dig, chk))) })
      else pure (none, s)
    | _, _ => pure (none, s)
/-- The finalize vote of the views game, with `x` behind `tab` in the digest. -/
def finalizeAt (x : Bytes) (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : Views.State St) :
    Views.O St (Option (Vote3 St) × Views.State St) :=
  match s.locks v, s.keys (v / St.L), s.tabs i (v / St.L) with
    | some P, some k, some (tab, ent) =>
      match entAt ent v with
      | some (n, w1) =>
        match s.nonces (v / St.L) n with
        | some ⟨ny, ng, ncoins⟩ =>
          if i ∉ St.C ∧ St.view M = v ∧ s.v3 i v = none then do
            let dig ← hashG (.digest (List.ofFn tab ++ x))
            let ok ← Views.passes s v M dig φ listed chks
            if ok then do
              let salt ← hashG (.salt dig φ)
              let mu ← digest hashH (PK.of a k.t) (Core.formatted salt (St.body M))
              let (_, c) ← challengeOf hashH mu w1
              let tags ← each St.N fun j => hashG (.tag dig true i j (P 3 (St.x j) (St.x i)))
              let check ← hashG (.key dig i (P 3 0 (St.x i)))
              let pad ← hashG (.pad dig i (P 3 0 (St.x i)))
              let share := rot ng (shareOf (modq ny.1) ncoins i) + scale c (rot k.r (shareOf (modq k.s.1) k.coins i))
              pure (some ⟨fun b => P 3 (St.x i) b, tags, check, share + pad⟩,
                { s with v3 := update s.v3 i (update (s.v3 i) v (some M)) })
            else pure (none, s)
          else pure (none, s)
        | none => pure (none, s)
      | none => pure (none, s)
    | _, _, _ => pure (none, s)
theorem step_notarize (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (s : Views.State St) :
    Views.step St a (.notarize i v M) s = notarizeAt M i v M s := rfl
theorem step_finalize (a : Rho × Mat) (i : Fin St.N) (v : ℕ) (M : Bytes) (φ : Fin (St.f + 1) → St.F)
    (listed : Finset (Fin St.N)) (chks : Fin St.N → Fin 32 → Fin 256) (s : Views.State St) :
    Views.step St a (.finalize i v M φ listed chks) s = finalizeAt M a i v M φ listed chks s := rfl
end Votes

variable {G : Setting}
/-- The steps of the views game with no name in the digests. -/
def bareStep (a : Rho × Mat) : (m : VMove G) → Views.State G.views → Views.O G.views (m.Reply × Views.State G.views)
  | .entry i j extra ents, s => if G.Within j ents then Views.step G.views a (.entry i j extra ents) s else pure (false, s)
  | .notarize i v M, s => notarizeAt (G.views.body M) i v M s
  | .finalize i v M φ listed chks, s => finalizeAt (G.views.body M) a i v M φ listed chks s
  | .hash x, s => Views.step G.views a (.hash x) s
  | .oracle z, s => Views.step G.views a (.oracle z) s
  | .key j r o, s => Views.step G.views a (.key j r o) s
  | .table j g, s => Views.step G.views a (.table j g) s
  | .deal v ψ, s => Views.step G.views a (.deal v ψ) s
/-- The game on these steps, with consent at the finalize vote. -/
def bareGame (𝔅 : Views.Adversary G.views) : Views.O G.views Prop := do
  let a ← sample (unif (Rho × Mat))
  let r ← (𝔅 a).serve (bareStep a) .empty
  let ok ← Views.valid a r.2 r.1
  pure (ok ∧ Views.fewFinal r.2 r.1.M)
def bareChance (𝔅 : Views.Adversary G.views) : ℝ := (lazy Views.Point.law (bareGame 𝔅) (fun _ => none) True).toReal
/-- The moves that may draw the digest of a table or of a block: calls of `G`, votes and tables. -/
def drawsDigest (m : VMove G) : Bool := m.isG || m.isVote || match m with | .entry .. => true | _ => false
/-- **The second layer.** -/
def NamingStep : Prop := ∀ (G : Setting) (𝔅 : Views.Adversary G.views) (n : ℕ), (∀ a, (𝔅 a).Calls drawsDigest n) →
  bareChance 𝔅 ≤ Views.chance G.views Views.fewFinal (behind 𝔅) + (n : ℝ) ^ 2 / 2 ^ 512
/-- The first layer makes at most `qh + (K + 3) qm` such moves. -/
def PlayingDraws : Prop := ∀ (G : Setting) (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) → ∀ a, (playing 𝒜 a).Calls drawsDigest (qh + (G.K + 3) * qm)
end Freshet.Dealing
