import Nunatak.Engine.Proof.Slips.SignerComm
/-! # The redraw of the coins that no step has read

The state of the engine over fixed tables, with two notes beside it: for each name, how many of the coins of the corrupt
signer's proof have been read, and the points at which the weights have been read. A redraw draws every other coin and weight
afresh. At a name that the dealer has answered it moves the pad and the part so that the dealer's message stays the same, and
at any other name it moves the pad by a uniform value. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A table of shifts, by name. -/
abbrev Shifts (F : Field₂) := Sid → Pd F
instance (F : Field₂) : Fintype (CoinTab F) := Fintype.ofFinite _
instance (F : Field₂) : Fintype (Shifts F) := Fintype.ofFinite _
/-- The tables, the state of a run, the count of coins read at each name, and the points at which the weights were read. -/
structure St (F : Field₂) (M : EtaMac) where
  (Θ : Seeds F M) (Wt : Wts F) (u : RunSt F M) (g : Sid → ℕ) (seen : List F.E)
variable {F : Field₂} {M : EtaMac}
/-- The engine's own state. -/
abbrev St.z (s : St F M) : RState F M := s.u.1.1

/-- The first `j` coins from `x`, in the order of their use, and the rest from `y`. -/
def keepCoins (j : ℕ) (x y : Coins F) : Coins F := (if 1 ≤ j then x.1 else y.1, fun m => if m.val + 2 ≤ j then x.2 m else y.2 m)
theorem keepCoins_keep {j j' : ℕ} (h : j ≤ j') (x y y' : Coins F) :
    keepCoins j x (keepCoins j' y y') = keepCoins j' (keepCoins j x y) y' := by
  refine Prod.ext ?_ (funext fun m => ?_) <;> simp only [keepCoins] <;> split_ifs <;> first | rfl | omega
/-- A table of coins that takes the first coins of each name from one uniform table and the rest from another is uniform. -/
theorem mean_keepCoins (g : Sid → ℕ) (f : CoinTab F → ℝ≥0∞) :
    mean (unif (CoinTab F)) (fun C => mean (unif (CoinTab F)) fun C' => f fun k i => keepCoins (g k) (C k i) (C' k i)) =
      mean (unif (CoinTab F)) f :=
  mean_fst_invol (fun x : CoinTab F × CoinTab F => (fun k i => keepCoins (g k) (x.1 k i) (x.2 k i),
    fun k i => keepCoins (g k) (x.2 k i) (x.1 k i))) (fun x => by
      refine Prod.ext ?_ ?_ <;> funext k i <;> refine Prod.ext ?_ (funext fun m => ?_) <;> simp only [keepCoins] <;>
        split_ifs <;> rfl) f
/-- The request that the dealer first answered under a name. -/
def firstDealt (z : RState F M) (k : Sid) : Option Request := (z.dealt.find? (·.2.1 = k)).map (·.1)

theorem tweak_tweak (cn cn' : Signer → Coins F) (d d' : Pd F) (v : Seed F M) :
    tweak cn' d' (tweak cn d v) = tweak cn' (d + d') v := by
  simp only [tweak, Prod.fst_add, Prod.snd_add, sub_sub]
theorem shiftPart_add (d d' : Pd F) (P : Part F M) : shiftPart d' (shiftPart d P) = shiftPart (d + d') P := by
  rw [shiftPart, shiftPart, otherFromPart_fix, fixPart_fix, shiftPart, add_assoc]
theorem shiftZ_add (c : Corruption) (Δ Δ' : Shifts F) (z : RState F M) : shiftZ c Δ' (shiftZ c Δ z) = shiftZ c (Δ + Δ') z := by
  have k : ∀ r : Run F M, shiftRun c Δ' (shiftRun c Δ r) = shiftRun c (Δ + Δ') r := fun r => by
    have e : shiftOf c (Δ + Δ') r = shiftOf c Δ r + shiftOf c Δ' r := by unfold shiftOf; split_ifs <;> simp
    have e' : (r.st.part.map (shiftPart (shiftOf c Δ r))).map (shiftPart (shiftOf c Δ' r)) =
        r.st.part.map (shiftPart (shiftOf c (Δ + Δ') r)) := by
      rw [Option.map_map, e]; exact congrArg (Option.map · _) (funext fun P => shiftPart_add ..)
    exact congrArg (fun q => ({ r with st := { r.st with part := q } } : Run F M)) e'
  simp only [shiftZ, List.map_map]
  exact congrArg (fun f => ({ z with runs := z.runs.map f } : RState F M)) (funext k)

section Reset
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (A : Mat)
theorem truePair_pads (Θ : Seeds F M) (Cn : CoinTab F) (Δ Δ' : Shifts F) (Wt : Wts F) (rq : Request) (k : Sid) :
    truePair c Fpr key (tweakAll Cn Δ Θ) A Wt rq k = truePair c Fpr key (tweakAll Cn Δ' Θ) A Wt rq k := by
  refine plain_same Wt Wt ((fam_strip ..).trans (fam_strip ..).symm) A rq k _ ?_ rfl
  unfold coinsFor fam viewOf
  split_ifs <;> rfl
theorem tweakAll_tweakAll (Θ : Seeds F M) (Cn Cn' : CoinTab F) (Δ Δ' : Shifts F) :
    tweakAll Cn' Δ' (tweakAll Cn Δ Θ) = tweakAll Cn' (Δ + Δ') Θ := funext fun _ => tweak_tweak ..
/-- New coins and weights, with the pads and the parts moved by `Δ`. -/
def act (Cn : CoinTab F) (Wn : Wts F) (Δ : Shifts F) (s : St F M) : St F M :=
  ⟨tweakAll Cn Δ s.Θ, Wn, ((shiftZ c Δ s.z, s.u.1.2), s.u.2), s.g, s.seen⟩
theorem act_act (Cn Cn' : CoinTab F) (Wn Wn' : Wts F) (Δ Δ' : Shifts F) (s : St F M) :
    act c Cn' Wn' Δ' (act c Cn Wn Δ s) = act c Cn' Wn' (Δ + Δ') s := by
  simp only [act, St.z, tweakAll_tweakAll, shiftZ_add]
/-- The shift that keeps the dealer's message at each name that `fd` gives a request, and is `Y` at any other. -/
def shiftFor (fd : Sid → Option Request) (Θ : Seeds F M) (Wt : Wts F) (Cn : CoinTab F) (Wn : Wts F) (Y : Shifts F) : Shifts F :=
  fun k => match fd k with
    | some rq => truePair c Fpr key (tweakAll Cn 0 Θ) A Wn rq k - truePair c Fpr key Θ A Wt rq k
    | none => Y k
/-- The coins read so far, and the rest from `C`. -/
def newCoins (g : Sid → ℕ) (Θ : Seeds F M) (C : CoinTab F) : CoinTab F := fun k i => keepCoins (g k) ((Θ k).coins i) (C k i)
/-- The weights read so far, and the rest from `W`. -/
def newWts (seen : List F.E) (Wt W : Wts F) : Wts F := fun x => if x ∈ seen then Wt x else W x
/-- The state with what no step has read taken from the three tables. -/
def reset (s : St F M) (C : CoinTab F) (W : Wts F) (Y : Shifts F) : St F M :=
  act c (newCoins s.g s.Θ C) (newWts s.seen s.Wt W)
    (shiftFor c Fpr key A (firstDealt s.z) s.Θ s.Wt (newCoins s.g s.Θ C) (newWts s.seen s.Wt W) Y) s
/-- **The redraw.** -/
def redraw (s : St F M) : PMF (St F M) :=
  (unif (CoinTab F)).bind fun C => (unif (Wts F)).bind fun W => (unif (Shifts F)).map fun Y => reset c Fpr key A s C W Y
theorem mean_redraw (s : St F M) (f : St F M → ℝ≥0∞) : mean (redraw c Fpr key A s) f =
    mean (unif (CoinTab F)) fun C => mean (unif (Wts F)) fun W => mean (unif (Shifts F)) fun Y => f (reset c Fpr key A s C W Y) := by
  simp only [redraw, mean_bind, mean_map]
theorem mem_redraw {s s' : St F M} (h : s' ∈ (redraw c Fpr key A s).support) : ∃ C W Y, s' = reset c Fpr key A s C W Y := by
  simp only [redraw, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at h
  obtain ⟨C, -, W, -, Y, -, rfl⟩ := h
  exact ⟨C, W, Y, rfl⟩

/-- A change after a redraw is a redraw from other tables. -/
theorem act_reset (s : St F M) {g' : Sid → ℕ} (hg : ∀ k, s.g k ≤ g' k) (l : List F.E) {fd' : Sid → Option Request}
    (hf : ∀ k rq, firstDealt s.z k = some rq → fd' k = some rq) (C C' : CoinTab F) (W W' : Wts F) (Y Y' : Shifts F) :
    let s₁ := reset c Fpr key A s C W Y
    let Cn : CoinTab F := fun k i => keepCoins (g' k) (newCoins s.g s.Θ C k i) (C' k i)
    let Wn := newWts (s.seen ++ l) (newWts s.seen s.Wt W) W'
    act c Cn Wn (shiftFor c Fpr key A fd' s₁.Θ s₁.Wt Cn Wn Y') s₁ =
      reset c Fpr key A s (fun k i => keepCoins (g' k) (C k i) (C' k i)) (newWts (s.seen ++ l) W W')
        (Y + shiftFor c Fpr key A fd' (tweakAll (newCoins s.g s.Θ C) 0 s.Θ) (newWts s.seen s.Wt W) Cn Wn Y') := by
  intro s₁ Cn Wn
  have e₁ : newCoins s.g s.Θ (fun k i => keepCoins (g' k) (C k i) (C' k i)) = Cn :=
    funext fun k => funext fun i => keepCoins_keep (hg k) ..
  have e₂ : newWts s.seen s.Wt (newWts (s.seen ++ l) W W') = Wn := funext fun x => by
    simp only [Wn, newWts, List.mem_append]
    split_ifs <;> simp_all
  refine (act_act ..).trans ?_
  rw [reset, e₁, e₂]
  refine congrArg (act c Cn Wn · s) (funext fun k => ?_)
  have t : ∀ rq, truePair c Fpr key s₁.Θ A s₁.Wt rq k = truePair c Fpr key (tweakAll (newCoins s.g s.Θ C) 0 s.Θ) A s₁.Wt rq k :=
    fun rq => truePair_pads ..
  have t' : ∀ rq Δ, truePair c Fpr key (tweakAll Cn 0 (tweakAll (newCoins s.g s.Θ C) Δ s.Θ)) A Wn rq k =
      truePair c Fpr key (tweakAll Cn 0 s.Θ) A Wn rq k := fun rq Δ => by rw [tweakAll_tweakAll]; exact truePair_pads ..
  have t'' : ∀ rq, truePair c Fpr key (tweakAll Cn 0 s₁.Θ) A Wn rq k = truePair c Fpr key (tweakAll Cn 0 s.Θ) A Wn rq k :=
    fun rq => t' rq _
  have t₀ : ∀ rq, truePair c Fpr key (tweakAll (newCoins s.g s.Θ C) 0 s.Θ) A (newWts s.seen s.Wt W) rq k =
      truePair c Fpr key (tweakAll (newCoins s.g s.Θ C) 0 s.Θ) A s₁.Wt rq k := fun _ => rfl
  simp only [Pi.add_apply, shiftFor, t, t', t'', t₀]
  rcases h : firstDealt s.z k with _ | rq
  · rfl
  · rw [hf k rq h]
    exact sub_add_sub_cancel' ..

/-- **A part of a step keeps the law of the redraw.** Let `K` be a part of a step that keeps the tables, sets the counts of
coins read to `g'`, adds the points `mk` and leaves the first answers `fd'`, and let it commute with each change that keeps
what these notes mark as read. Then a redraw and the part have the law of a redraw, the part and a second redraw. -/
theorem redraw_part {β : Type} (s : St F M) (K : St F M → PMF (β × St F M)) {g' : Sid → ℕ} (hg : ∀ k, s.g k ≤ g' k)
    (mk : CoinTab F → List F.E) {fd' : Sid → Option Request} (hf : ∀ k rq, firstDealt s.z k = some rq → fd' k = some rq)
    (h₁ : ∀ C W Y, ∀ r ∈ (K (reset c Fpr key A s C W Y)).support, r.2.Θ = (reset c Fpr key A s C W Y).Θ ∧
      r.2.Wt = (reset c Fpr key A s C W Y).Wt ∧ r.2.g = g' ∧ r.2.seen = s.seen ++ mk C ∧ firstDealt r.2.z = fd')
    (h₂ : ∀ C W Y C' W' Y', let s₁ := reset c Fpr key A s C W Y
      let Cn := newCoins g' s₁.Θ C'
      let Wn := newWts (s.seen ++ mk C) s₁.Wt W'
      let Δ := shiftFor c Fpr key A fd' s₁.Θ s₁.Wt Cn Wn Y'
      K (act c Cn Wn Δ s₁) = (K s₁).map fun r => (r.1, act c Cn Wn Δ r.2)) (Φ : β × St F M → ℝ≥0∞) :
    mean (redraw c Fpr key A s) (fun s' => mean (K s') Φ) =
      mean (redraw c Fpr key A s) fun s' => mean (K s') fun r => mean (redraw c Fpr key A r.2) fun t => Φ (r.1, t) := by
  let G : CoinTab F → Wts F → Shifts F → ℝ≥0∞ := fun C W Y => mean (K (reset c Fpr key A s C W Y)) Φ
  have step : ∀ C W, ∃ D : CoinTab F → Wts F → Shifts F → Shifts F, ∀ Y₀ : Shifts F,
      mean (K (reset c Fpr key A s C W Y₀)) (fun r => mean (redraw c Fpr key A r.2) fun t => Φ (r.1, t)) =
      mean (unif (CoinTab F)) fun C' => mean (unif (Wts F)) fun W' => mean (unif (Shifts F)) fun Y' =>
        G (fun k i => keepCoins (g' k) (C k i) (C' k i)) (newWts (s.seen ++ mk C) W W') (Y₀ + D C' W' Y') :=
    fun C W => ⟨fun C' W' Y' => shiftFor c Fpr key A fd' (tweakAll (newCoins s.g s.Θ C) 0 s.Θ) (newWts s.seen s.Wt W)
      (fun k i => keepCoins (g' k) (newCoins s.g s.Θ C k i) (C' k i)) (newWts (s.seen ++ mk C) (newWts s.seen s.Wt W) W') Y', fun Y₀ => by
      simp only [mean_redraw]
      rw [mean_comm]
      refine congrArg _ (funext fun C' => ?_)
      rw [mean_comm]
      refine congrArg _ (funext fun W' => ?_)
      rw [mean_comm]
      refine congrArg _ (funext fun Y' => ?_)
      have e := act_reset c Fpr key A s hg (mk C) hf C C' W W' Y₀ Y'
      have e' := h₂ C W Y₀ C' W' Y'
      have eC : newCoins g' (reset c Fpr key A s C W Y₀).Θ C' =
          fun k i => keepCoins (g' k) (newCoins s.g s.Θ C k i) (C' k i) := rfl
      have eW : newWts (s.seen ++ mk C) (reset c Fpr key A s C W Y₀).Wt W' =
          newWts (s.seen ++ mk C) (newWts s.seen s.Wt W) W' := rfl
      dsimp only at e e'
      refine Eq.trans ?_ (congrArg (fun x => mean (K x) Φ) e)
      rw [← eC, ← eW, e', mean_map]
      refine mean_congr _ fun r hr => ?_
      obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := h₁ C W Y₀ r hr
      rw [reset, a₁, a₂, a₃, a₄, a₅]⟩
  rw [mean_redraw, mean_redraw]
  show (mean _ fun C => mean _ fun W => mean _ fun Y => G C W Y) = _
  rw [← mean_keepCoins g' fun C => mean (unif (Wts F)) fun W => mean (unif (Shifts F)) fun Y => G C W Y]
  refine congrArg _ (funext fun C => ?_)
  have e : ∀ W, (mean (unif (Shifts F)) fun Y => mean (K (reset c Fpr key A s C W Y))
      (fun r => mean (redraw c Fpr key A r.2) fun t => Φ (r.1, t))) =
      mean (unif (CoinTab F)) fun C' => mean (unif (Wts F)) fun W' => mean (unif (Shifts F)) fun Y =>
        G (fun k i => keepCoins (g' k) (C k i) (C' k i)) (newWts (s.seen ++ mk C) W W') Y := fun W => by
    obtain ⟨D, hD⟩ := step C W
    simp only [hD]
    rw [mean_comm]
    refine congrArg _ (funext fun C' => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun W' => ?_)
    rw [mean_comm]
    exact (congrArg _ (funext fun Y' => mean_add_left _ _)).trans (mean_const _ _)
  simp only [e]
  rw [mean_comm (unif (Wts F))]
  refine congrArg _ (funext fun C' => ?_)
  exact (mean_merge (· ∈ s.seen ++ mk C) fun W => mean (unif (Shifts F)) fun Y => G _ W Y).symm
end Reset
end Nunatak.Engine.Slips.Signer
