import MoulinHelped.Adaptive.Proof.MoreSigner
import MoulinHelped.Adaptive.Proof.MoreUpto
/-! # No message after the commit point reads a later move -/
open Common Moulin.Proof.Box MoulinMajority.IdealSigner
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.More
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {P D F : Finset (Party G)} {j : Party G} {Sx : ℕ → ℕ → Prop} {ω ω' : ℕ → Coins G} {tot : Tot G}
  {z z' z₁ z₁' zf : Stand G} {n n' n₁ n₁' nf : Notes G} {l l₁ lf : List KeyState} {τ : Calls} {w : World G} {s s' s₁ : State G}
variable {t : Task G} {Rv Nm : ℕ → Prop} {i : Party G} {past : List (Broadcast G)} {lev : ℕ → ℕ} {e : OutputShares}

theorem Veiled.plain (h : Veiled g t lev e) (o : OutputShares) {x : Output} (h1 : ∀ τ, x ≠ .nonce τ) (h2 : ∀ τ, x ≠ .noise τ) (h3 : x ≠ .pad)
    (h4 : x ≠ .wideMask) : (o + e) x = o x := by
  obtain ⟨δ, u, p, hδ, -, -, -, rfl⟩ := h
  simp [masked, hδ.other x h1 h2, Pi.single_eq_of_ne h3, Pi.single_eq_of_ne h4]
theorem Veiled.parts (h : Veiled g t lev e) : ∃ δ u, Hidden (mat g t) lev δ ∧ (∀ τ, e (.nonce τ) = δ (.nonce τ)) ∧ (∀ τ, e (.noise τ) = δ (.noise τ)) ∧
    (t.attempts = 0 → e .pad = cut (2 ^ 21, 2 ^ 21) (((1, -1) : Twin) • u)) ∧ e .wideMask = u ∧ cut (1301, 1301) u = u := by
  obtain ⟨δ, u, p, hδ, -, hu, hp, rfl⟩ := h
  refine ⟨δ, u, hδ, fun τ => ?_, fun τ => ?_, fun z => ?_, ?_, hu⟩
  pick_goal 3
  · simp [masked, hδ.other .pad nofun nofun, hp z]
  all_goals simp [masked, hδ.other .wideMask nofun nofun]
theorem Veiled.zero (h : Veiled g t (fun _ => 3) e) (new : t.receivers ≠ ∅) : e = 0 := by
  obtain ⟨δ, u, p, hδ, hu, -, hp, rfl⟩ := h
  have : cut (2 ^ 21, 2 ^ 21) (0 : Vals) = 0 := by funext k; simp [cut]
  have none : t.attempts = 0 := by cases t <;> first | rfl | exact absurd rfl new
  rw [masked, hδ.eq_zero, hu new, hp none, smul_zero, this]; simp
theorem Veiled.moved (h : Veiled g t lev e) (o : OutputShares) : movedValues (o + e) = movedValues o := by
  funext k
  simp only [movedValues, h.plain o (x := .key) nofun nofun nofun nofun, h.plain o (x := .tieMask) nofun nofun nofun nofun]
theorem Veiled.keyed (h : Veiled g t lev e) (o : OutputShares) : keyWithMasks (o + e) = keyWithMasks o := by
  simp only [keyWithMasks, h.plain o (x := .key) nofun nofun nofun nofun, h.plain o (x := .tieMask) nofun nofun nofun nofun,
    h.plain o (x := .macKeys) nofun nofun nofun nofun]
theorem Veiled.relations (h : Veiled g t lev e) (o : OutputShares) : tagRelations (o + e) = tagRelations o := by
  simp only [tagRelations, triples, h.keyed, h.plain o (x := .tagTest) nofun nofun nofun nofun]
theorem Veiled.tagged (h : Veiled g t lev e) (o : OutputShares) (r : Vals) : keyTagged r (o + e) = keyTagged r o := by
  simp only [keyTagged, h.keyed]
theorem Veiled.first (h : Veiled g t lev e) (none : t.attempts = 0) (o : OutputShares) (c y : Vals) :
    cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (c - (o + e) .wideMask)) y + (o + e) .pad) =
      cut (4269, 2629) (cat (1301, 1301) (((1, -1) : Twin) • (c - o .wideMask)) y + o .pad) := by
  obtain ⟨δ, u, -, -, -, h1, h2, h3⟩ := h.parts
  funext k
  have far : ¬ k < 1301 → u k = 0 := fun q => by rw [← h3]; simp only [cut, if_neg q]; rfl
  simp only [cut, cat, Pi.add_apply, h1 none, h2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_sub, Prod.snd_sub]
  by_cases q : k < 1301
  · simp only [if_pos q, if_pos (show k < 4269 by omega), if_pos (show k < 2629 by omega), if_pos (show k < 2 ^ 21 by omega)]
    exact Prod.ext (by ring) (by ring)
  · simp only [if_neg q, far q, Prod.fst_zero, Prod.snd_zero, mul_zero, ite_self, add_zero]

theorem safe_make {ρ : ℕ} (sid : Dig) (no of : ℕ) : Safe g (.keygen ρ : Task G) Rv Nm ((fun _ => none) <$> keygenFinish (.keygen ρ) i sid no of) past (fun _ => 3) := by
  refine Upto.safe (Upto.map (Upto.bind (upto_exchange rfl (fun o e he => ?_) fun r _ => Upto.bind ?_)))
  · simp only [he.moved, he.relations, he.first rfl]
  refine upto_checked (lev' := fun _ => 3) rfl (fun _ => False.elim) (fun o e he => he.plain o (x := .seedCoin) nofun nofun nofun nofun) fun r₂ v => ?_
  refine Upto.bind (upto_ask nofun fun A _ => Upto.bind (upto_ask nofun fun W _ => Upto.bind ?_))
  refine upto_batched (lev' := fun _ => 3) rfl (fun _ => False.elim) (fun o e he => ⟨?_, ?_⟩) fun r₃ r₄ y => ?_
  · simp only [publicVectorShares, he.plain o (x := .key) nofun nofun nofun nofun, he.plain o (x := .quotient) nofun nofun nofun nofun]
  · simp only [he.moved, he.plain o (x := .testBits) nofun nofun nofun nofun]
  refine Upto.bind (upto_require fun _ => Upto.bind (upto_require fun _ => Upto.bind (upto_tags (fun o e he => ⟨he.tagged o _,
    he.plain o (x := .tagTest) nofun nofun nofun nofun, fun _ => rfl⟩) fun _ => upto_storing (fun o e he => he.tagged o _) fun _ => nofun)))
theorem safe_batch {S : Finset (Party G)} {key : KeyInfo} {K : Size} (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) (h : ∀ τ, (told τ).isSome → Rv τ) :
    Safe g (.batch S key K) Rv Nm (some <$> openMaskedKey (.batch S key K) i key word told) past lev := by
  refine Upto.safe (Upto.map (Upto.bind (upto_batched (lev' := lev) rfl (fun _ => False.elim) (fun o e he => ⟨?_, rfl⟩) fun r r' y => ?_)))
  · simp only [he.plain o (x := .key) nofun nofun nofun nofun, he.plain o (x := .keyMask) nofun nofun nofun nofun]
  refine ⟨nofun, fun A hA pool hp => ?_⟩
  cases hp
  exact ⟨hA, fun τ e => h τ (by cases hτ : told τ <;> simp_all)⟩
theorem safe_hand {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ} (ok : (Task.reshare S key ρ).Ok) (no : ℕ) :
    Safe g (.reshare S key ρ) Rv Nm ((fun _ => none) <$> resharing (.reshare S key ρ) i key ρ no) past (fun _ => 3) := by
  have new : (Task.reshare S key ρ).receivers ≠ ∅ := ok.2.2.2.2.2.ne_empty
  have still {α : Type} (f : OutputShares → α) (o e) (he : Veiled g (.reshare S key ρ) (fun _ => 3) e) : f (o + e) = f o := by
    rw [he.zero new, add_zero]
  refine Upto.safe (Upto.map (Upto.bind (upto_exchange rfl (still _) fun d _ => Upto.bind (upto_require fun _ => Upto.bind ?_))))
  refine upto_tags (fun o e he => ?_) fun _ => upto_storing (fun o e he => by rw [he.zero new, add_zero]) fun _ => nofun
  rw [he.zero new, add_zero]
  exact ⟨rfl, rfl, fun _ => rfl⟩
theorem imageOf_add (A : Mat) (x y : ℕ → Fq) : imageOf A (fun k => x k + y k) = imageOf A x + imageOf A y := by
  have : A.app (both fun k => x k + y k).1 = A.app (both x).1 + A.app (both y).1 := by
    funext c
    simp only [Mat.app, ringMul, both, Pi.add_apply, mul_add, sum_add_distrib]
  rw [imageOf, this]
  funext c
  simp only [imageOf, both, Pi.add_apply]; ring
theorem byAttempt_congr {V : Type} [Zero V] {l : List ℕ} {m : ℕ} {x y : ℕ → ℕ → V} (h : ∀ τ ∈ l, x τ = y τ) : byAttempt l m x = byAttempt l m y := by
  funext k
  unfold byAttempt
  rcases e : l[k / m]? with _ | τ
  · rfl
  · simp only [Option.elim, h τ (List.mem_of_getElem? e)]
theorem safe_sign {pool : ReadyBatch} {ts : List ℕ} {msg : Bytes} {F S : Prop} (h : Ready g t Rv pool) (first : F) (rv : S → ∀ τ ∈ ts, Nm τ) :
    Soft g t Rv Nm F S ((fun _ => none) <$> signing t i pool ts msg) ({ request := (ts, msg) } :: past) lev := by
  refine ⟨nofun, fun mu _ => ⟨fun _ => False.elim, fun _ _ _ => rfl, S, .inr ⟨first, rfl, id⟩, fun hS r₁ _ => ?_⟩⟩
  replace rv := rv hS
  refine Upto.safe (Upto.map (p := openBatched t i (0, 1536 * ts.length) _ 0 _ >>= _) (Upto.bind (lev := lev) ?_))
  obtain ⟨lev₁, e₁, h₁⟩ : ∃ lev₁ : ℕ → ℕ, (lev₁ = fun τ => if τ ∈ ts then max 1 (lev τ) else lev τ) ∧ ∀ τ ∈ ts, 1 ≤ lev₁ τ :=
    ⟨_, rfl, fun τ hτ => by simp [hτ]⟩
  refine upto_batched (lev' := lev₁) e₁.symm rv (fun o e he => ⟨?_, rfl⟩) fun r₂ r₃ w => ?_
  · obtain ⟨δ, u, hδ, h1, -⟩ := he.parts
    refine congrArg ofQ (byAttempt_congr fun τ hτ => congrArg nth ?_)
    simp only [Pi.add_apply, Prod.snd_add, h1]
    rw [imageOf_add, h.1, (hδ.nonce τ).2.1 (h₁ τ hτ), add_zero]
  refine Upto.bind (upto_ask nofun fun pick fair => Upto.bind (upto_require fun _ => Upto.bind ?_))
  obtain ⟨c, ec⟩ : ∃ c : ℕ → Option Shared.Gauss.Chal, c = fun τ => (pick τ).map (·.c) := ⟨_, rfl⟩
  have sub (τ) (hτ : c τ ≠ none) : τ ∈ ts := by
    have := fair τ fun e => hτ (by rw [ec]; simp [e])
    by_contra n
    exact this (by simp [List.idxOf?_eq_none_iff.2 n])
  obtain ⟨lev₂, e₂, h₂⟩ : ∃ lev₂ : ℕ → ℕ, (lev₂ = fun τ => if c τ ≠ none ∧ 1 ≤ lev₁ τ then max 2 (lev₁ τ) else lev₁ τ) ∧ ∀ τ, c τ ≠ none → 2 ≤ lev₂ τ :=
    ⟨_, rfl, fun τ hτ => by simp [hτ, h₁ τ (sub τ hτ)]⟩
  subst ec
  refine upto_checked (lev' := lev₂) e₂.symm (fun τ hτ => rv τ (sub τ hτ)) (fun o e he => ?_) fun r₄ v => Upto.bind ?_
  · obtain ⟨δ, u, hδ, h1, h2, -⟩ := he.parts
    refine congrArg ofP (byAttempt_congr fun τ hτ => funext fun _ => ?_)
    have := (hδ.noise τ).1 (h₂ τ (by simpa using (List.mem_filter.1 hτ).2))
    simp only [testShare, he.plain o (x := .key) nofun nofun nofun nofun, he.plain o (x := .cross τ) nofun nofun nofun nofun]
    simp only [Pi.add_apply, Prod.fst_add, h1, h2, (hδ.nonce τ).1, this, add_zero]
  generalize hl : ts.filter (fun τ => decide ((pick τ).map (·.c) ≠ none)) = live
  have lv (τ) (hτ : τ ∈ live) : (pick τ).map (·.c) ≠ none := by
    rw [← hl, List.mem_filter] at hτ; exact of_decide_eq_true hτ.2
  obtain ⟨tv, et⟩ : ∃ tv : ℕ → Option Moulin.Fp, tv = fun τ => (live.idxOf? τ).map fun n => (v n).1 := ⟨_, rfl⟩
  have mem (τ) : tv τ ≠ none ↔ τ ∈ live := by simp [et, List.idxOf?_eq_none_iff]
  obtain ⟨lev₃, e₃, h₃⟩ : ∃ lev₃ : ℕ → ℕ, (lev₃ = fun τ => if tv τ ≠ none ∧ 2 ≤ lev₂ τ then max 3 (lev₂ τ) else lev₂ τ) ∧ ∀ τ ∈ live, 3 ≤ lev₃ τ :=
    ⟨_, rfl, fun τ hτ => by simp [(mem τ).2 hτ, h₂ τ (lv τ hτ)]⟩
  subst et
  refine upto_checked (lev' := lev₃) e₃.symm (fun τ hτ => rv τ (sub τ (lv τ ((mem τ).1 hτ)))) (fun o e he => ?_) fun r₅ acc => Upto.bind ?_
  · obtain ⟨δ, u, hδ, -, h2, -⟩ := he.parts
    refine congrArg ofP (byAttempt_congr fun τ hτ => funext fun _ => ?_)
    simp only [Pi.add_apply, h2, (hδ.noise τ).2 (h₃ τ hτ), Pi.zero_apply, add_zero]
  refine upto_require fun _ => ⟨fun _ => False.elim, fun o e he => ?_, fun _ _ => trivial⟩
  obtain ⟨δ, u, hδ, h1, -⟩ := Veiled.parts (lev := lev₃) he
  refine congrArg (fun x => ({ toCoordinator := ofQ x } : Message G)) (byAttempt_congr fun τ hτ => ?_)
  simp only [Veiled.plain (lev := lev₃) he o (x := .key) nofun nofun nofun nofun]
  simp only [Pi.add_apply, h1, (hδ.nonce τ).2.2 (h₃ τ (List.mem_filter.1 hτ).1), Pi.zero_apply, add_zero]
end MoulinHelped.Adaptive.More
