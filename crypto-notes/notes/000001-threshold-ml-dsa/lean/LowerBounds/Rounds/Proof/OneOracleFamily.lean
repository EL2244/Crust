import LowerBounds.Rounds.Statement.OwnCalls
import LowerBounds.Rounds.Proof.OneOracleBase
import LowerBounds.Rounds.Proof.OneOracleTies
import LowerBounds.Rounds.Proof.Network
/-! The family of schemes on the whole oracle that the one oracle couples to. A member `r = (Bk, Fm)` holds a table for
all but the hash values at points, and a message `Fm μ` for each digest `μ`. Its session on `μ` is the protocol's session
on `Fm μ`, with the digest of `Fm μ` planted as `μ`, and its lister is the coalition's clean run. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

/-- A member of the family. -/
abbrev Fam (ℓ nb : ℕ) := (Input ℓ → Answer nb) × (Str 64 → Str 64)

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

theorem streamsOf_plant {ι : Type} (O : Input ℓ → Answer nb) (pk : Pk) (Ms ν : ι → Str 64) :
    streamsOf (plant O pk Ms ν) = streamsOf O := by
  funext y
  unfold streamsOf
  split_ifs with h
  · exact plant_of_ne _ _ _ _ _ (by simp [y.2])
  · rfl

theorem streamsOf_merge (Bk : Input ℓ → Answer nb) (H : Str 64 → W1 → Str 48) : streamsOf (merge Bk H) = streamsOf Bk := by
  funext y
  unfold streamsOf
  split_ifs with h
  · simp only [merge]; rw [asPoint_none (by simp [y.2, w1Len65])]
  · rfl

/-- The table on which a session on `μ` of the member `r` runs: `Bk` with the digest of `Fm μ` planted as `μ`. -/
def famTable (r : Fam ℓ nb) (pk : Pk) (μ : Str 64) : Input ℓ → Answer nb :=
  plant r.1 pk (fun _ : Unit => r.2 μ) (fun _ => μ)

theorem tr_expose_le {L A : Type} (Bk : Input ℓ → Answer nb) (H : Str 64 × W1 → Str 48)
    (P : Tree L (Input ℓ) (Answer nb) A) : ((expose Bk P).tr H).length ≤ (P.tr (merge Bk (curry H))).length := by
  have := tr_expose_length Bk (curry H) P
  rwa [uncurry_curry] at this

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl)

/-- The table on which a session on `μ` of the member `r` runs: `Bk` with the digest of `Fm μ` planted as `μ`. -/
def famTable (r : Fam ℓ nb) (pk : Pk) (μ : Str 64) : Input ℓ → Answer nb :=
  plant r.1 pk (fun _ : Unit => r.2 μ) (fun _ => μ)

/-- The coalition's list for a request, before the digest and the challenges: the points of `μ` with a class that hosts
of `F` query in the clean run, each with its hash value. -/
def rawList (D : ℕ) (F : Finset (Fin n)) (v : Pk × (Fin n → St)) (M μ : Str 64) :
    Tree Unit (Input ℓ) (Answer nb) (List (W1 × Str 48)) :=
  ((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) v.2 D).logged.relabel
    (fun _ => ()) id).map fun o => o.2.filterMap fun e => (asPoint e.1).bind fun p =>
      if p.1 = μ ∧ e.2.1 ∈ F ∧ T.cls v p.2 ≠ none then some (p.2, e.2.2.first 48) else none

variable {S X₀ T} {D f Q q K : ℕ}

/-- The scheme of the member `r` as the coalition of the coordinator and `F` meets it. -/
def famA (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb) (F : Finset (Fin n)) :
    Whole Ω ((Pk × (Fin n → St)) × List (Str 64)) (Pk × (Fin n → St)) (Str 64) W1 (Str 48) Chal Bytes Q where
  setup ω := expose r.1 (S.setup ω)
  view s := S.view F s.1
  fmt v := ballFmt (withStream X₀ (streamsOf r.1)) b c₀ v.1.1
  session s μ := (expose (famTable r s.1.1 μ) (S.session (r.2 μ) (fun _ _ => True) s.1.2 D)).relabel (fun _ => ()) id
  setup_calls ω H := (tr_expose_le _ _ _).trans (hB.1 ω _).1
  session_calls s μ H := by
    rw [Tree.tr_relabel, List.length_map]
    exact (tr_expose_le _ _ _).trans (hB.2 s.1 (r.2 μ) _).1

theorem clean_sub (D : ℕ) (F : Finset (Fin n)) (M : Str 64) (s : Pk × (Fin n → St)) (O : Input ℓ → Answer nb) :
    ((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) (S.view F s).2 D).tr O).Sublist
      ((S.session M (S.net.Useful D) s.2 D).tr O) := by
  simp only [session, Tree.tr_map]
  exact S.net.tr_sublist M O (J := S.outside F) (S.net.closed_both D _) (fun _ _ h => h.1)
    (Network.blank_eq _ _) (S.net.blank_asleep D _) _

/-- A bound on all useful steps bounds the coalition's own calls. -/
theorem Bounded.listed (hB : S.Bounded X₀ T D f Q q K) : S.Listed X₀ T D f Q q K :=
  ⟨hB.1, fun s M O => ⟨(hB.2 s M O).1, fun F hF => ⟨(S.clean_sub D F M s O).length_le.trans (hB.2 s M O).2.1,
    ((S.clean_sub D F M s O).countP_le).trans ((hB.2 s M O).2.2 F hF)⟩⟩⟩

theorem rawList_tr (D : ℕ) (F : Finset (Fin n)) (v : Pk × (Fin n → St)) (M μ : Str 64) (O : Input ℓ → Answer nb) :
    (S.rawList T D F v M μ).tr O =
      ((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) v.2 D).tr O).map
        fun e => (e.1, ()) := by
  simp [rawList, Tree.tr_map, Tree.tr_relabel, Tree.tr_logged]

theorem rawList_run (D : ℕ) (F : Finset (Fin n)) (v : Pk × (Fin n → St)) (M μ : Str 64) (O : Input ℓ → Answer nb) :
    (S.rawList T D F v M μ).run O =
      ((S.session M (fun r h => S.net.Useful D r h ∧ S.net.Clean (S.outside F) r h) v.2 D).tr O).filterMap
        fun e => (asPoint e.1).bind fun p =>
          if p.1 = μ ∧ e.2 ∈ F ∧ T.cls v p.2 ≠ none then some (p.2, (O e.1).first 48) else none := by
  simp [rawList, Tree.run_map, Tree.run_relabel, Tree.run_logged, List.filterMap_map]

variable (hℓ : 1952 ≤ ℓ) (hnb : 64 ≤ nb)
include hℓ hnb

/-- The coalition's lister for the member `r`. -/
def famΛ (hB : S.Listed X₀ T D f Q q K) (r : Fam ℓ nb) (F : Finset (Fin n)) (hF : F ∈ S.sets f) :
    (famA b c₀ hB r F).Lister K q where
  prog v μ := expose (famTable r v.1 μ) (S.rawList T D F v (r.2 μ) μ)
  calls s μ H := by
    refine (tr_expose_le _ _ _).trans ?_
    rw [rawList_tr, List.length_map]
    exact ((hB.2 s.1 (r.2 μ) _).2 F hF).1
  size s μ H := by
    have hdig : digest (shake X₀ (merge (famTable r ((famA b c₀ hB r F).view s).1 μ) (curry H))) s.1.1 (r.2 μ) = μ := by
      rw [famTable, ← plant_merge]
      exact digest_plant hℓ hnb X₀ _ _ (fun _ : Unit => r.2 μ) (fun _ => μ) (fun _ _ _ => rfl) ()
    rw [← uncurry_curry H, run_expose, rawList_run, List.length_filterMap_eq_countP]
    refine le_trans (List.countP_mono_left ?_) ((hB.2 s.1 (r.2 μ) _).2 F hF).2
    intro e _ he
    simp only [Option.isSome_iff_exists, Option.bind_eq_some_iff] at he
    obtain ⟨y, p, hp, hy⟩ := he
    split_ifs at hy with hc
    simp only [decide_eq_true_eq]
    refine ⟨hc.2.1, p.2, ?_, hc.2.2⟩
    rw [hp, hdig, ← hc.1]
  queried s μ H e he := by
    rw [← uncurry_curry H, run_expose, rawList_run] at he
    obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.1 he
    simp only [Option.bind_eq_some_iff] at hxe
    obtain ⟨p, hp, hy⟩ := hxe
    split_ifs at hy with hc
    obtain rfl := (Option.some.inj hy).symm
    have hpx := asPoint_some hp
    have hl : (p.1.1 ++ p.2.1).length ≤ ℓ := hpx ▸ x.1.2
    refine ⟨?_, ?_⟩
    · rw [← uncurry_curry H, tr_expose, rawList_tr]
      refine List.mem_filterMap.2 ⟨(x.1, ()), List.mem_map.2 ⟨x, hx, rfl⟩, ?_⟩
      simp only [hp, Option.map_some]
      rw [← hc.1]
    · simp only [merge, hp]
      rw [first_splice _ _ (by omega), ← hc.1]
      rfl

end Signer
end LowerBounds.Rounds
