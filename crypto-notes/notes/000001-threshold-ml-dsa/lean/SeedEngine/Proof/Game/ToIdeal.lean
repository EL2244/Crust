import SeedEngine.Proof.Game.ToIdealParsed
import SeedEngine.Proof.Game.ToIdealRound
/-! The middle world in the mode false is the ideal world. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

namespace ToIdeal

theorem twin_sends (N : G.Matching) (s : G.Sim) (j : G.H) (n : ℕ) (L : G.Copy) (T : G.Track)
    (hL : j ∈ L.req.prog.dealers → L.req.prog.layers j ≤ G.deep) :
    Twin X M (sends₀ X N s j n L T) (sends X N s j n L T) := by
  unfold sends₀
  split_ifs with h
  · unfold sends
    dsimp only
    rw [if_pos h.1, if_pos h.2]
    exact (twin_round s j n L T hL).bind fun _ => .pure _
  · exact .plain _

theorem twin_simulator (hX : X.Ok M) (c : G.Bare) {s : G.Sim} (hs : Parsed X s) :
    Twin X M (simulator₀ X M c s) (simulator X M c s) := by
  have deep {i n L} (h : s.runs i n = .joining L ∨ s.runs i n = .live L) (hi : i ∈ L.req.prog.dealers) :
      L.req.prog.layers i ≤ G.deep := by
    obtain ⟨x, hx⟩ := hs i n L h
    exact ((hX.good x _ hx).1.shape.dealers i hi).2.2.1
  cases c with
  | fix k =>
    rw [← bind_pure (simulator X M (.fix k) s)]
    refine (Twin.plain _).bind fun r u => ?_
    rw [help, lawWith_call_seq, h₀, drop, lawWith_pure, PMF.pure_bind]; rfl
  | join i n y =>
    simp only [simulator₀, simulator]
    rcases e : s.runs i n with _ | L | L | _ <;> try exact .pure _
    dsimp only
    rcases s.tracks L.view.rid with _ | T
    · exact .pure _
    · exact .ite (fun _ => (Twin.adv _).bind fun _ => twin_sends _ _ _ _ _ _ (deep (.inl e))) fun _ => (Twin.plain _).map _
  | reply i n y =>
    simp only [simulator₀, simulator]
    rcases e : s.runs i n with _ | L | L | _ <;> try exact .pure _
    dsimp only
    rcases s.tracks L.view.rid with _ | T
    · exact .pure _
    · refine .ite (fun _ => (twin_advance _ _ _ _ _).bind fun o => ?_) fun _ => (Twin.plain _).map _
      rcases o with _ | v
      · exact (Twin.plain _).map _
      · have t (T : G.Track) := twin_sends (X := X) (M := M) (M L.req.prog) s i n { L with view := v } T (deep (L := L) (.inr e))
        exact .ite (fun _ => ((twin_follows _ _ _).bind fun _ => twin_spoils _ _ _ _ _).bind t) fun _ => (Twin.pure _).bind t
  | _ => exact .plain _

theorem Twin.law {α : Type} {p : Plays G α} {p' : G.Acts α} (e : Twin X M p p') (u : G.Func × Tb G) :
    lawWith (fh X M) (p.via drop) u = lawWith (fh X M) (acts p') u := by
  rw [acts, lawWith_via, lawWith_via]; simp only [lawWith_call]; exact e u

theorem front_drop (hX : X.Ok M) (c : G.Call) {s : G.Sim} (hs : Parsed X s) (u : G.Func × Tb G) :
    lawWith (fh X M) ((front₀ X M c s).via drop) u = lawWith (fh X M) (front X M c s) u := by
  have other : lawWith (fh X M) (((front X M c s).via fun d => (call (Sum.inl d) : Plays G _)).via drop) u =
      lawWith (fh X M) (front X M c s) u := by
    rw [via_via]; simp only [via_call, drop, via_self]
  cases c with
  | fix k => exact (twin_simulator hX (.fix k) hs).law u
  | join i n y entry =>
    simp only [front₀, front, via_bind, usr, via_call, drop, lawWith_seq, (twin_simulator hX _ hs).law]
  | reply i n y entry =>
    simp only [front₀, front, via_bind, usr, via_call, drop, lawWith_seq, (twin_simulator hX _ hs).law]
  | _ => exact other

theorem leaves_via {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {I : α → Prop} {p : Prog Q R α} (hp : Common.Leaves I p)
    {σ : Type} (h : (x : Q') → σ → PMF (R' x × σ)) (k : (x : Q) → Prog Q' R' (R x)) (s : σ) :
    ∀ r ∈ (lawWith h (p.via k) s).support, I r.1 := by
  rw [lawWith_via]; exact lawWith_leaves hp s

end ToIdeal
open ToIdeal

theorem toIdeal (hX : X.Ok M) {α : Type} (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞) :
    mean (runMid X M false A) (fun r => g r.1) = mean ((ideal X M).law A) g := by
  have e (ω : Omega G) : mean (lawWith (mid X M false) A (Sim₀, Vault.first ω, Tape.first)) (fun r => g r.1) =
      mean (lawWith (under (fh X M) (front X M)) A (Sim₀, (Vault.first ω).F, fun _ => none)) fun r => g r.1 := by
    rw [← lawWith_congr (h := under (fh X M) fun c S => (front₀ X M c S).via drop) (Inv := fun s => Parsed X s.1)
      (fun c s hs => by rw [under, under, front_drop hX c hs]) (fun c s hs r hr => ?_) A parsed_first]
    · exact ((congrArg (mean · fun r => g r.1) (mid_drop A (Sim₀, Vault.first ω, Tape.first))).symm.trans (mean_map ..)).symm
    · obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact leaves_via (parsed_front₀ c hs) _ _ _ w hw
  rw [runMid, mean_bind, Env.mean_law]
  simp only [e]
  simp only [ideal, Env.served, func, oracle, Env.random, mean_map, mean_bind, mean_pure, mean_unif_prod, Vault.first,
    mean_const]
  rfl

end SeedEngine.Proof.Game
