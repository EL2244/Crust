import SeedEngine.Specified.Proof.HopsCore
/-! The world of code over the calls of the specification is a world of the run over basic calls. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β σ : Type}

/-- A host that reads its state and keeps it. -/
theorem hopsEnds_steady {Q Q' τ : Type} {R : Q → Type} {R' : Q' → Type} (g : τ → (x : Q) → Prog Q' R' (R x)) (p : Prog Q R α) (s : τ) :
    p.serve (fun x s => (·, s) <$> g s x) s = (·, s) <$> p.via (g s) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, bind_map_left, via_bind, via_call, map_bind, ih]

variable {X : G.Profile} {I : Intake G} {C : Finset G.Sets} {F : S.short.Fn} {k : HopsCode S σ} {fx : σ → σ} {st : Staging G σ}

theorem hopsEnds_code_above (τ : Y.Book) (g : S.long.Streams) (p : HopsProg S α) (o : Option S.short.Named) :
    (p.via fun q => call (R := HopsCore.Ans) (HopsCore.code q)).serve (hopsAbove C F τ g) o = (·, o) <$> p.via (hopsUp C F τ g o) := by
  rw [serve_via]
  simp only [serve_call]
  exact hopsEnds_steady (fun o q => hopsUp C F τ g o q) p o

theorem hopsEnds_high_step (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (τ : Y.Book) (g : S.long.Streams)
    (c : S.Act) (u : (G.Desk × σ) × Option S.short.Named) :
    (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (hopsFront X I k fx st c u.1).serve (hopsAbove C F τ g) u.2 =
      hopsHigh X I C F k fx st τ g c (u.1.1, u.1.2, u.2) := by
  obtain ⟨⟨d, s⟩, o⟩ := u
  have go (c : G.Call) : (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$>
      ((fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c d).serve k s).via fun q => call (R := HopsCore.Ans) (HopsCore.code q)).serve
        (hopsAbove C F τ g) o =
      (fun r => (r.1.1, r.1.2, r.2, o)) <$> ((intake X I c d).serve k s).via (hopsUp C F τ g o) := by
    rw [serve_map, hopsEnds_code_above]
    simp only [Functor.map_map]
  rcases c with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, u⟩
  · cases c with
    | fix t => rfl
    | draw i => rfl
    | hash z =>
      simp only [hopsFront, hopsHigh, intake, desk, serve_map, serve_call, hk, via_map, via_call, hopsAbove, hopsUp, Functor.map_map]
    | _ => exact go _
  · exact go _
  · rfl
  · rfl
  · simp only [hopsFront, hopsHigh, serve_map, serve_call, hopsAbove, Functor.map_map]
  · have e := clocked_serve (S := S) (o := st s i n) (i := i) (serve_call (hopsAbove C F τ g) (.code (.inr u)) o)
    simp only [hopsFront, hopsHigh, serve_map, e, Functor.map_map]

/-- The run of the code on given pages and hidden streams. -/
theorem hopsHigh_outer (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (τ : Y.Book) (g : S.long.Streams)
    (s₀ : σ) (A : S.Holder α) :
    Prod.fst <$> A.serve (hopsHigh X I C F k fx st τ g) (⟨0, fun _ _ => none⟩, s₀, none) =
      Prod.fst <$> (hopsOuter X I k fx st s₀ A).serve (hopsAbove C F τ g) none := by
  have key := serve_abs (fun u : (G.Desk × σ) × Option S.short.Named => (u.1.1, u.1.2, u.2))
    (h := fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$> (hopsFront X I k fx st c u.1).serve (hopsAbove C F τ g) u.2)
    (h' := hopsHigh X I C F k fx st τ g) (fun c u => by rw [Functor.map_map]; exact hopsEnds_high_step hk τ g c u) A
    ((⟨0, fun _ _ => none⟩, s₀), none)
  rw [← key, hopsOuter, serve_map, serve_serve_pair]
  simp only [Functor.map_map]

theorem hopsEnds_high (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (s₀ : σ) (A : S.Holder α) :
    hopsHighWorld X I C F k fx st s₀ A = hopsAboveWorld C F (hopsOuter X I k fx st s₀ A) := by
  simp only [hopsHighWorld, hopsAboveWorld, hopsAboveOn, hopsHigh_outer hk]

end SeedEngine.Specified.Proof
