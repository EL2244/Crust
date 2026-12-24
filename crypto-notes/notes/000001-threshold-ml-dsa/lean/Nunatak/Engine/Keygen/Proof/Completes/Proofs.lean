import Nunatak.Engine.Keygen.Proof.Completes.Values
import Nunatak.Engine.Keygen.Proof.Completes.Eval
import Nunatak.Engine.Proof.Check.Complete
import Nunatak.Engine.Proof.Check.HidesTop
/-! # An honest proof on fixed answers

The coins, the digests and the prover's messages as functions of the answers of the oracles. The second verifier makes the
prover's digests again, so both verifiers take the prover's chain, and the test passes if the relations hold. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Honest
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} (g : (x : Call G κ) → x.Reply) (s : Str64)

/-- The weights and the five points of a proof from its six digests. -/
def coins (dg : Fin 6 → Str64) : (ℕ → G.E) × (Fin 5 → G.E) :=
  let c₀ : Weights G × Str32 × G.E := g (.chain s [.dg (dg 0)])
  let h₁ : List (ChainItem G) := [.dg (dg 0), .pre c₀.2.1, .dg (dg 1)]
  let p₁ := (g (.chain s h₁)).2.2
  let h₂ := h₁ ++ [.pt p₁, .dg (dg 2)]
  let p₂ := (g (.chain s h₂)).2.2
  let h₃ := h₂ ++ [.pt p₂, .dg (dg 3)]
  let p₃ := (g (.chain s h₃)).2.2
  let h₄ := h₃ ++ [.pt p₃, .dg (dg 4)]
  let p₄ := (g (.chain s h₄)).2.2
  let h₅ := h₄ ++ [.pt p₄, .dg (dg 5)]
  let p₅ := (g (.chain s h₅)).2.2
  (weightSeq c₀.1, ![p₁, p₂, p₃, p₄, p₅])

/-- The six digests of a statement and five levels under a salt. -/
def digests (p : Fin 3) (salt : Str32) (stmt : Dealt ⊕ ModPair) (lv : Levels G) : Fin 6 → Str64 :=
  ![g (.digest salt (.statement s p stmt)), g (.digest salt (.level s p 1 (lv 0))), g (.digest salt (.level s p 2 (lv 1))),
    g (.digest salt (.level s p 3 (lv 2))), g (.digest salt (.level s p 4 (lv 3))), g (.digest salt (.level s p 5 (lv 4)))]

variable (p : Fin 3) (u l₁ v l₂ : ℕ → Fq) (salt : Str32) (st₁ : Tape G) (pv : G.E) (stmt : Dealt ⊕ ModPair)

/-- The prover's levels and digests. -/
def proved : Levels G × (Fin 6 → Str64) :=
  let g₀ : Str64 := g (.digest salt (.statement s p stmt))
  let c₀ : Weights G × Str32 × G.E := g (.chain s [.dg g₀])
  let lv (pts : Fin 5 → G.E) (i : Fin 5) : Vals G :=
    cut (Check.level G.φ G.nodes (shape p) u v l₁ l₂ (weightSeq c₀.1) (seq st₁) pv pts i)
  let m₁ := lv 0 0
  let g₁ : Str64 := g (.digest salt (.level s p 1 m₁))
  let h₁ : List (ChainItem G) := [.dg g₀, .pre c₀.2.1, .dg g₁]
  let p₁ := (g (.chain s h₁)).2.2
  let m₂ := lv ![p₁, 0, 0, 0, 0] 1
  let g₂ : Str64 := g (.digest salt (.level s p 2 m₂))
  let h₂ := h₁ ++ [.pt p₁, .dg g₂]
  let p₂ := (g (.chain s h₂)).2.2
  let m₃ := lv ![p₁, p₂, 0, 0, 0] 2
  let g₃ : Str64 := g (.digest salt (.level s p 3 m₃))
  let h₃ := h₂ ++ [.pt p₂, .dg g₃]
  let p₃ := (g (.chain s h₃)).2.2
  let m₄ := lv ![p₁, p₂, p₃, 0, 0] 3
  let g₄ : Str64 := g (.digest salt (.level s p 4 m₄))
  let h₄ := h₃ ++ [.pt p₃, .dg g₄]
  let p₄ := (g (.chain s h₄)).2.2
  let m₅ := lv ![p₁, p₂, p₃, p₄, 0] 4
  let g₅ : Str64 := g (.digest salt (.level s p 5 m₅))
  (![m₁, m₂, m₃, m₄, m₅], ![g₀, g₁, g₂, g₃, g₄, g₅])

/-- The second verifier makes the prover's digests again. -/
theorem digests_proved :
    digests g s p salt stmt (proved g s p u l₁ v l₂ salt st₁ pv stmt).1 = (proved g s p u l₁ v l₂ salt st₁ pv stmt).2 := rfl

/-- Each level is the one that the prover makes on the points of the chain. -/
theorem proved_level (i : Fin 5) :
    (proved g s p u l₁ v l₂ salt st₁ pv stmt).1 i = cut (Check.level G.φ G.nodes (shape p) u v l₁ l₂
      (coins g s (proved g s p u l₁ v l₂ salt st₁ pv stmt).2).1 (seq st₁) pv
      (coins g s (proved g s p u l₁ v l₂ salt st₁ pv stmt).2).2 i) := by
  fin_cases i
  all_goals
    refine congrArg cut (Check.levelReads G.φ G.nodes (shape p) u v l₁ l₂ _ _ pv _ _ _ fun k hk => ?_)
    fin_cases k <;> first | rfl | exact absurd hk (by decide)

theorem proved_fit : LevelsFit p (proved g s p u l₁ v l₂ salt st₁ pv stmt).1 := fun i k hk => by
  rw [proved_level, cut, Check.level, if_neg (not_lt.2 hk)]

theorem seq_cut_level (w st : ℕ → G.E) (pts : Fin 5 → G.E) (i : Fin 5) :
    seq (cut (Check.level G.φ G.nodes (shape p) u v l₁ l₂ w st pv pts i)) =
      Check.level G.φ G.nodes (shape p) u v l₁ l₂ w st pv pts i := by
  funext k
  unfold seq
  split_ifs with hk
  · rfl
  · rw [Check.level, if_neg (by have := count_shape p i; omega)]

theorem nodes_inj : Set.InjOn G.nodes (Set.Iio (2 ^ 16)) := fun a ha b hb e => by
  have ha : a < 2 ^ 16 := ha
  have hb : b < 2 ^ 16 := hb
  simp only [FieldQ.nodes, dif_pos ha, dif_pos hb] at e
  exact congrArg Fin.val (G.nd_inj e)

/-- The first verifier's final on the digests `dg`. -/
def firstFinal (dg : Fin 6 → Str64) : Final G :=
  (Check.pair₁ G.φ G.nodes (shape p) u l₁ (coins g s dg).1 (seq st₁) (coins g s dg).2, (coins g s dg).2 4)
/-- The second verifier's final on the levels `lv` and the digests `dg`. -/
def secondFinal (lv : Levels G) (dg : Fin 6 → Str64) : Final G :=
  (Check.pair₂ G.φ G.nodes (shape p) v l₂ (coins g s dg).1 (fun i => seq (lv i)) pv (coins g s dg).2, (coins g s dg).2 4)

/-- If the relations hold, the honest proof passes. -/
theorem proved_passes (hh : Check.Holds (shape p) u v l₁ l₂) :
    Passes (firstFinal g s p u l₁ st₁ (proved g s p u l₁ v l₂ salt st₁ pv stmt).2)
      (secondFinal g s p v l₂ pv (proved g s p u l₁ v l₂ salt st₁ pv stmt).1 (proved g s p u l₁ v l₂ salt st₁ pv stmt).2) := by
  refine ⟨rfl, ?_⟩
  have e : (fun i => seq ((proved g s p u l₁ v l₂ salt st₁ pv stmt).1 i)) = _ :=
    funext fun i => by rw [proved_level, seq_cut_level]
  simp only [firstFinal, secondFinal]
  rw [e]
  exact Check.complete G.φ G.nodes nodes_inj (shape p) (fits_shape p) u v l₁ l₂ hh _ _ _ _

/-! ## The programs of the proofs -/

variable {g s p u l₁ v l₂ salt st₁ pv stmt} {h : (x : PCall G κ) → x.Reply} {st : PState G κ} {δ : Str64}

theorem ev_coinsOf (dg : Fin 6 → Str64) : ev h (st.coinsOf dg) = some (coins (fun x => h (.oracle x)) st.sid dg) := by
  rfl

theorem ev_digestsOf (lv : Levels G) (hs : ev h (st.saltOf p δ) = some salt) :
    ev h (st.digestsOf p δ stmt lv) = some (digests (fun x => h (.oracle x)) st.sid p salt stmt lv) := by
  rw [PState.digestsOf, ev_bind, hs]; rfl

theorem ev_prove (hs : ev h (st.saltOf p δ) = some salt) (h1 : ev h (st.streamOf p) = some st₁)
    (h2 : ev h (st.pvOf p) = some pv) :
    ev h (st.prove p u l₁ v l₂ δ stmt) = some (proved (fun x => h (.oracle x)) st.sid p u l₁ v l₂ salt st₁ pv stmt) := by
  rw [PState.prove, ev_bind, hs, Option.bind_some, ev_bind, h1, Option.bind_some, ev_bind, h2, Option.bind_some]
  rfl

theorem ev_final₁ (dg : Fin 6 → Str64) (h1 : ev h (st.streamOf p) = some st₁) :
    ev h (st.final₁ p u l₁ dg) = some (firstFinal (fun x => h (.oracle x)) st.sid p u l₁ st₁ dg) := by
  simp only [PState.final₁, ev_bind, ev_coinsOf, h1, Option.bind_some, ev_pure]; rfl

theorem ev_final₂ (lv : Levels G) (hs : ev h (st.saltOf p δ) = some salt) (h2 : ev h (st.pvOf p) = some pv) :
    ev h (st.final₂ p v l₂ δ stmt lv) = some (secondFinal (fun x => h (.oracle x)) st.sid p v l₂ pv lv
      (digests (fun x => h (.oracle x)) st.sid p salt stmt lv)) := by
  simp only [PState.final₂, ev_bind, ev_coinsOf, ev_digestsOf lv hs, h2, Option.bind_some, ev_pure]; rfl

end Nunatak.Engine.Keygen.Honest
