import Nunatak.Engine.Proof.Adder.Host
/-! # The simulator until the first false bit

The simulator's bits, in the run in which the corrupt signer follows the adder, are fresh bits at the steps and the output
plus the corrupt signer's bits at the top places. In the real run the honest signer's bits at the steps are fresh too
(`Nunatak.Adder.fresh`), and its top bits are the output plus the corrupt signer's. So the view host, which both
the real cut host and the simulator that stops reduce to, starts from one distribution. -/
noncomputable section
namespace Nunatak.Engine.Adder
open Classical Common Finset Nunatak.Adder

section Seq
variable (S : Shape) (L : Local S.n) (r step out : ℕ → Bit)

/-- The simulator's bit at place `p`, from the corrupt signer's share `c` as it should be: the fresh bit at a step, and the
output bit plus the corrupt signer's bit at a top place. -/
def simBitAt (p : ℕ) (c : Bit) : Bit := if p < S.b then step p else if p < S.n then out p + send S L r p c else 0

/-- The corrupt signer's share, as it should be, when it reads the simulator's bits. -/
def devShare : ℕ → Bit
  | 0 => start S L r
  | p + 1 => if p + 1 ≤ S.w then start S L r else
      move S L r p (devShare p) (simBitAt S L r step out p (devShare p))

/-- The simulator's bits by place, 0 outside the places `w` to `n - 1`. -/
def simW₁ (p : ℕ) : Bit := if S.w ≤ p ∧ p < S.n then simBitAt S L r step out p (devShare S L r step out p) else 0

/-- The corrupt signer's bits as they should be, by place, 0 from place `n` on. -/
def simW₂ (p : ℕ) : Bit := if p < S.n then send S L r p (devShare S L r step out p) else 0

theorem devShare_succ {p : ℕ} (hp : S.w ≤ p) : devShare S L r step out (p + 1) =
    move S L r p (devShare S L r step out p) (simBitAt S L r step out p (devShare S L r step out p)) := by
  simp only [devShare, if_neg (show ¬ p + 1 ≤ S.w by omega)]

theorem devShare_w : devShare S L r step out S.w = start S L r := by
  rcases h : S.w with _ | k
  · rfl
  · simp only [devShare]; rw [if_pos (by omega)]

/-- The corrupt signer's share as it should be is the share that reads the simulator's bits. -/
theorem devShare_eq (hS : S.Ok) : ∀ p, S.w ≤ p → p ≤ S.n →
    devShare S L r step out p = shareAt S L r (simW₁ S L r step out) p := by
  intro p hwp
  induction p, hwp using Nat.le_induction with
  | base => intro _; rw [devShare_w, shareAt_w]
  | succ p hwp ih =>
    intro hpn
    rw [devShare_succ S L r step out hwp, shareAt_succ S L r _ hwp, ← ih (by omega)]
    simp only [simW₁, if_pos (And.intro hwp (show p < S.n by omega))]

theorem simW₂_sent (hS : S.Ok) (p : ℕ) : simW₂ S L r step out p =
    if p < S.n then sent S L r (simW₁ S L r step out) p else 0 := by
  unfold simW₂ sent
  split_ifs with hp
  · rcases Nat.lt_or_ge p S.w with hw | hw
    · rw [send_low S L r _ hS hw, send_low S L r _ hS hw]
    · rw [devShare_eq S L r step out hS p hw hp.le]
  · rfl

/-- Steps that agree at the places of the binary steps give one simulator. -/
theorem devShare_congr {step' : ℕ → Bit} (h : ∀ p, S.w ≤ p → p < S.b → step p = step' p) :
    ∀ p, devShare S L r step out p = devShare S L r step' out p := by
  intro p
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [devShare]
    split_ifs with h1
    · rfl
    · rw [ih]; congr 1
      simp only [simBitAt]
      split_ifs with h2
      · exact h p (by omega) h2
      · rfl
      · rfl

theorem simW₁_congr {step' : ℕ → Bit} (h : ∀ p, S.w ≤ p → p < S.b → step p = step' p) :
    simW₁ S L r step out = simW₁ S L r step' out := by
  funext p
  simp only [simW₁, devShare_congr S L r step out h p]
  split_ifs with h1
  · simp only [simBitAt]; split_ifs with h2
    · exact h p h1.1 h2
    · rfl
    · rfl
  · rfl
end Seq

section SimView
variable {ι : Type} [Fintype ι] (S : Shape)

/-- The view of a state of the simulator. -/
def toViewSim (s : Sim ι S.n) : View ι S.n :=
  ⟨fun x l => if s.two && decide (Dealt S l) then s.u x l else 0,
    fun x => simW₁ S (s.dev.loc x) (s.dev.r x) (maskAt (s.u x)) (fun p => bit (s.g x) (p - S.b)),
    fun x => simW₂ S (s.dev.loc x) (s.dev.r x) (maskAt (s.u x)) (fun p => bit (s.g x) (p - S.b)), s.dev.p, s.cut⟩

/-- The states of the simulator that a run reaches: the corrupt signer as it should be holds the share that reads the
simulator's bits. -/
def SimReach (s : Sim ι S.n) : Prop :=
  S.w ≤ s.dev.p ∧ ∀ x, s.dev.c x =
    devShare S (s.dev.loc x) (s.dev.r x) (maskAt (s.u x)) (fun p => bit (s.g x) (p - S.b)) s.dev.p

theorem simBits_reach (hS : S.Ok) (s : Sim ι S.n) (hs : SimReach S s) :
    simBits S s = (fun x => (toViewSim S s).v₁ x s.dev.p) ∧ s.dev.bits S = fun x => (toViewSim S s).v₂ x s.dev.p := by
  have hb := hS.2.2
  have hw := hs.1
  refine ⟨funext fun x => ?_, funext fun x => ?_⟩
  · simp only [simBits, toViewSim, simW₁, Signer.bits, simBitAt, ← hs.2 x]
    split_ifs <;> first | rfl | omega
  · simp only [Signer.bits, toViewSim, simW₂, ← hs.2 x]

theorem simReach_step (hS : S.Ok) (stop : Bool) (x : Call S.n ι) (s : Sim ι S.n) (hs : SimReach S s) :
    SimReach S (simHost S stop x s).2 := by
  cases x with
  | dealt l => exact hs
  | peek => exact hs
  | reply v =>
    show SimReach S ⟨s.u, s.g, s.dev.next S (simBits S s), s.two, _⟩
    by_cases hpn : s.dev.p < S.n
    · refine ⟨by simp only [Signer.next, if_pos hpn]; have := hs.1; omega, fun x => ?_⟩
      simp only [Signer.next_loc, Signer.next_r]
      simp only [Signer.next, if_pos hpn]
      rw [devShare_succ S _ _ _ _ hs.1, ← hs.2 x, (simBits_reach S hS s hs).1]
      simp only [toViewSim, simW₁, if_pos (And.intro hs.1 hpn), hs.2 x]
    · have e : s.dev.next S (simBits S s) = s.dev := by simp [Signer.next, hpn]
      rw [e]; exact hs

theorem simView_step (hS : S.Ok) (x : Call S.n ι) (s : Sim ι S.n) (hs : SimReach S s) :
    (simHost S true x s).1 = (viewHost S x (toViewSim S s)).1 ∧
      toViewSim S (simHost S true x s).2 = (viewHost S x (toViewSim S s)).2 := by
  cases x with
  | dealt l => exact ⟨rfl, rfl⟩
  | peek =>
    refine ⟨?_, rfl⟩
    show (if true && s.cut.isSome then 0 else simBits S s) = (if s.cut.isSome then 0 else fun x => (toViewSim S s).v₁ x s.dev.p)
    rw [(simBits_reach S hS s hs).1]; simp
  | reply v =>
    have hcut : (simHost S true (.reply v) s).2.cut = (viewHost S (.reply v) (toViewSim S s)).2.cut := by
      show (if s.cut.isNone ∧ s.dev.p < S.n ∧ v ≠ s.dev.bits S then some s.dev.p else s.cut) =
        (if s.cut.isNone ∧ s.dev.p < S.n ∧ v ≠ (fun x => (toViewSim S s).v₂ x s.dev.p) then some s.dev.p else s.cut)
      rw [(simBits_reach S hS s hs).2]
    have hst : toViewSim S (simHost S true (.reply v) s).2 = (viewHost S (.reply v) (toViewSim S s)).2 := by
      show toViewSim S ⟨s.u, s.g, s.dev.next S (simBits S s), s.two, _⟩ = ⟨_, _, _, _, _⟩
      simp only [toViewSim, Signer.next_loc, Signer.next_r, Signer.next_p]
      congr 1
    refine ⟨?_, hst⟩
    have e1 : (simHost S true (.reply v) s).1 = if (simHost S true (.reply v) s).2.cut.isSome then 0
        else simBits S (simHost S true (.reply v) s).2 := rfl
    have e2 : (viewHost S (.reply v) (toViewSim S s)).1 = if (viewHost S (.reply v) (toViewSim S s)).2.cut.isSome then 0
        else fun x => (viewHost S (.reply v) (toViewSim S s)).2.v₁ x (viewHost S (.reply v) (toViewSim S s)).2.p := rfl
    rw [e1, e2, ← hst]
    by_cases hn : (simHost S true (.reply v) s).2.cut = none
    · simp only [toViewSim, hn, Option.isSome_none, Bool.false_eq_true, if_false]
      exact (simBits_reach S hS _ (simReach_step S hS true _ s hs)).1
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 hn
      simp [toViewSim, hk]

theorem sim_to_view (hS : S.Ok) {β : Type} (st : PMF β) (f : β → Sim ι S.n) (hf : ∀ b, SimReach S (f b)) {α : Type}
    (A : Prog (Call S.n ι) (Ans ι) α) :
    lawObs (simHost S true) (st.map f) (fun s => s.cut) A =
      lawObs (viewHost S) (st.map (toViewSim S ∘ f)) (fun s => s.cut) A := by
  rw [lawObs_map, lawObs_map]
  congr 1; funext b
  rw [Function.comp_apply, ← lawWith_abs_pure (toViewSim S) (SimReach S) (fun x s hs => simReach_step S hS true x s hs)
    (fun x s hs => simView_step S hS x s hs) A (f b) (hf b), PMF.map_comp]
  rfl
end SimView

section SimLaw
variable (S : Shape)

theorem simBit_honest (r : ℕ → Bit) (Lh Ld : Local S.n) (step out : ℕ → Bit) {p : ℕ} (hwp : S.w ≤ p) (hpn : p < S.n)
    (hstep : ∀ p, S.w ≤ p → p < S.b → step p = (honest S r Lh Ld p).1)
    (hout : ∀ p, S.b ≤ p → p < S.n → (honest S r Lh Ld p).1 + (honest S r Lh Ld p).2 = out p) :
    simBitAt S Ld r step out p (shares S r Lh Ld p).2 = (honest S r Lh Ld p).1 := by
  unfold simBitAt
  by_cases h1 : p < S.b
  · rw [if_pos h1]; exact hstep p hwp h1
  · rw [if_neg h1, if_pos hpn, ← hout p (by omega) hpn]
    show (honest S r Lh Ld p).1 + (honest S r Lh Ld p).2 + (honest S r Lh Ld p).2 = _
    rw [add_assoc, two_eq_zero, add_zero]

/-- With the honest steps and the true output, the simulator's bits are the honest signer's bits of the run in which both
follow the adder. -/
theorem sim_honest (hS : S.Ok) (r : ℕ → Bit) (Lh Ld : Local S.n) (step out : ℕ → Bit)
    (hstep : ∀ p, S.w ≤ p → p < S.b → step p = (honest S r Lh Ld p).1)
    (hout : ∀ p, S.b ≤ p → p < S.n → (honest S r Lh Ld p).1 + (honest S r Lh Ld p).2 = out p) :
    simW₁ S Ld r step out = fun p => if p < S.n then (honest S r Lh Ld p).1 else 0 := by
  have key : ∀ p, S.w ≤ p → p ≤ S.n → devShare S Ld r step out p = (shares S r Lh Ld p).2 := by
    intro p hwp
    induction p, hwp using Nat.le_induction with
    | base => intro _; rw [devShare_w, shares_low S r Lh Ld le_rfl]; rfl
    | succ p hwp ih =>
      intro hpn
      rw [devShare_succ S Ld r step out hwp, ih (by omega),
        simBit_honest S r Lh Ld step out hwp (by omega) hstep hout]
      exact (move_shares S r Lh Ld hwp).2
  funext p
  unfold simW₁
  by_cases hpn : p < S.n
  · rw [if_pos hpn]
    by_cases hwp : S.w ≤ p
    · rw [if_pos ⟨hwp, hpn⟩, key p hwp hpn.le, simBit_honest S r Lh Ld step out hwp hpn hstep hout]
    · rw [if_neg fun h => hwp h.1]
      show 0 = send S Lh r p _
      rw [send_low S Lh r _ hS (by omega)]
  · rw [if_neg fun h => hpn h.2, if_neg hpn]

variable {ι : Type} [Fintype ι]

/-- What the simulator shows a corrupt second signer in one coordinate: fresh halves, and its bits. -/
def simViewOf₂ (iB iC : ι → ℕ) (sB : ι → Seed S.n) (g : ι → ℕ) (x : ι) (u : Seed S.n) : (Slot S.n → Bit) × (ℕ → Bit) :=
  (fun l => if Dealt S l then u l else 0, simW₁ S (local₂ (iB x) (sB x) fun l => if Dealt S l then u l else 0)
    (bit (iC x + 1)) (maskAt u) (fun p => bit (g x) (p - S.b)))

/-- What the simulator shows a corrupt first signer in one coordinate: its bits. -/
def simViewOf₁ (iA iC : ι → ℕ) (sA : ι → Seed S.n) (g : ι → ℕ) (x : ι) (u : Seed S.n) : ℕ → Bit :=
  simW₁ S (local₁ (iA x) (sA x)) (bit (iC x + 1)) (maskAt u) (fun p => bit (g x) (p - S.b))

theorem toViewSim_start₂ (hS : S.Ok) (iB iC : ι → ℕ) (sB u : ι → Seed S.n) (g : ι → ℕ) :
    toViewSim S (simStart₂ S iB iC sB u g) = mk₂ S iB iC sB fun x => simViewOf₂ S iB iC sB g x (u x) := by
  simp only [toViewSim, mk₂, simViewOf₂, simStart₂, Signer.init]
  congr 1
  · funext x l; simp
  · funext x p; exact simW₂_sent S _ _ _ _ hS p

theorem toViewSim_start₁ (hS : S.Ok) (iA iC : ι → ℕ) (sA u : ι → Seed S.n) (g : ι → ℕ) :
    toViewSim S (simStart₁ S iA iC sA u g) = mk₁ S iA iC sA fun x => simViewOf₁ S iA iC sA g x (u x) := by
  simp only [toViewSim, mk₁, simViewOf₁, simStart₁, Signer.init]
  congr 1
  funext x p; exact simW₂_sent S _ _ _ _ hS p

theorem simReach_start (loc : ι → Local S.n) (r : ι → ℕ → Bit) (u : ι → Seed S.n) (g : ι → ℕ) (two : Bool) :
    SimReach S ⟨u, g, Signer.init S loc r, two, none⟩ :=
  ⟨le_rfl, fun x => by simp only [Signer.init]; rw [devShare_w]⟩

theorem out_bits (iA iB iC : ℕ) (sA sB : Seed S.n) (hS : S.Ok) (p : ℕ) (hbp : S.b ≤ p) (hpn : p < S.n) :
    (run S iA iB iC sA sB).out ⟨p, hpn⟩ = bit ((iA + iB + iC + 1) / 2 ^ S.b) (p - S.b) := by
  rw [correct S iA iB iC sA sB hS ⟨p, hpn⟩ hbp, ← bit_shift, Nat.add_sub_cancel' hbp]

theorem simViewOf₂_law (hS : S.Ok) (iA iB iC : ι → ℕ) (sB : ι → Seed S.n) (x : ι) :
    (unif (Seed S.n)).map (viewOf₂ S iB iC sB x (iA x)) =
      (unif (Seed S.n)).map (simViewOf₂ S iB iC sB (fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) x) := by
  set T := (iA x + iB x + iC x + 1) / 2 ^ S.b
  let Ψ : (Slot S.n → Bit) × (Fin S.n → Bit) → (Slot S.n → Bit) × (ℕ → Bit) := fun DF =>
    (DF.1, simW₁ S (local₂ (iB x) (sB x) DF.1) (bit (iC x + 1)) (fun p => if h : p < S.n then DF.2 ⟨p, h⟩ else 0)
      (fun p => bit T (p - S.b)))
  have e1 : viewOf₂ S iB iC sB x (iA x) = Ψ ∘ fun sA => (run S (iA x) (iB x) (iC x) sA (sB x)).masked₂ S := by
    funext sA
    refine Prod.ext rfl ?_
    show _ = simW₁ S _ _ _ _
    rw [sim_honest S hS _ (local₁ (iA x) sA) _ _ _ (fun p hwp hpb => ?_) (fun p hbp hpn => ?_)]
    · rfl
    · simp only [Run.masked₂, dif_pos (show p < S.n by have := hS.2.2; omega), if_pos hpb]
      show (run S (iA x) (iB x) (iC x) sA (sB x)).fromE₁ ⟨p, _⟩ = _
      rw [run_fromE₁, L₂Of_eq]; rfl
    · have := out_bits S (iA x) (iB x) (iC x) sA (sB x) hS p hbp hpn
      rw [Run.out, run_fromE₁, run_fromE₂, L₂Of_eq] at this
      exact this
  have e2 : simViewOf₂ S iB iC sB (fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) x = Ψ ∘ fresh₂ S := by
    funext u
    refine Prod.ext rfl ?_
    exact simW₁_congr S _ _ _ _ fun p hwp hpb => by
      simp only [fresh₂, dif_pos (show p < S.n by have := hS.2.2; omega), if_pos (And.intro hwp hpb),
        maskAt_of_lt S (show p < S.n by have := hS.2.2; omega)]
  rw [e1, e2, ← PMF.map_comp, ← PMF.map_comp, (fresh S (iA x) (iB x) (iC x) hS).1 (sB x)]
end SimLaw

section SimMain
variable (S : Shape) {ι : Type} [Fintype ι]

theorem simViewOf₁_law (hS : S.Ok) (iA iB iC : ι → ℕ) (sA : ι → Seed S.n) (x : ι) :
    (unif (Seed S.n)).map (viewOf₁ S iA iC sA x (iB x)) =
      (unif (Seed S.n)).map (simViewOf₁ S iA iC sA (fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) x) := by
  set T := (iA x + iB x + iC x + 1) / 2 ^ S.b
  let Ψ : (Fin S.n → Bit) → ℕ → Bit := fun F =>
    simW₁ S (local₁ (iA x) (sA x)) (bit (iC x + 1)) (fun p => if h : p < S.n then F ⟨p, h⟩ else 0)
      (fun p => bit T (p - S.b))
  have hsw : ∀ (b : ℕ) (sB : Seed S.n) (p : ℕ) (h : p < S.n),
      (honest S (bit (iC x + 1)) (local₂ b sB (dealt S (iA x) b (sA x) sB)) (local₁ (iA x) (sA x)) p).1 =
        (run S (iA x) b (iC x) (sA x) sB).fromE₂ ⟨p, h⟩ ∧
      (honest S (bit (iC x + 1)) (local₂ b sB (dealt S (iA x) b (sA x) sB)) (local₁ (iA x) (sA x)) p).2 =
        (run S (iA x) b (iC x) (sA x) sB).fromE₁ ⟨p, h⟩ := by
    intro b sB p h
    rw [run_fromE₂, run_fromE₁, L₂Of_eq]
    simp only [honest]
    rw [shares_swap S _ (local₁ (iA x) (sA x)) (local₂ b sB (dealt S (iA x) b (sA x) sB)) p]
    exact ⟨rfl, rfl⟩
  have e1 : viewOf₁ S iA iC sA x (iB x) = Ψ ∘ fun sB => (run S (iA x) (iB x) (iC x) (sA x) sB).masked₁ S := by
    funext sB
    show _ = simW₁ S _ _ _ _
    rw [sim_honest S hS _ (local₂ (iB x) sB (dealt S (iA x) (iB x) (sA x) sB)) _ _ _ (fun p hwp hpb => ?_)
      (fun p hbp hpn => ?_)]
    · rfl
    · simp only [Run.masked₁, dif_pos (show p < S.n by have := hS.2.2; omega), if_pos hpb]
      exact ((hsw _ _ p _).1).symm
    · rw [(hsw _ _ p hpn).1, (hsw _ _ p hpn).2, add_comm]
      exact out_bits S (iA x) (iB x) (iC x) (sA x) sB hS p hbp hpn
  have e2 : simViewOf₁ S iA iC sA (fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) x = Ψ ∘ fresh₁ S := by
    funext u
    exact simW₁_congr S _ _ _ _ fun p hwp hpb => by
      simp only [fresh₁, dif_pos (show p < S.n by have := hS.2.2; omega), if_pos (And.intro hwp hpb),
        maskAt_of_lt S (show p < S.n by have := hS.2.2; omega)]
  rw [e1, e2, ← PMF.map_comp, ← PMF.map_comp, (fresh S (iA x) (iB x) (iC x) hS).2 (sA x)]

theorem cutSim : CutSim := by
  intro S ι _ iA iB iC α A hS
  refine ⟨fun sB => ?_, fun sA => ?_⟩
  · rw [cut_to_view S _ (fun sA => cutStart₂ S iA iB iC sA sB) (fun sA => reach_cutStart₂ S _ _ _ _ _) A,
      sim_to_view S hS _ (fun u => simStart₂ S iB iC sB u fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b)
        (fun u => simReach_start S _ _ _ _ _) A]
    have e1 : (toView S ∘ fun sA => cutStart₂ S iA iB iC sA sB) =
        mk₂ S iB iC sB ∘ fun sA x => viewOf₂ S iB iC sB x (iA x) (sA x) :=
      funext fun sA => toView_start₂ S hS iA iB iC sA sB
    have e2 : (toViewSim S ∘ fun u => simStart₂ S iB iC sB u fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) =
        mk₂ S iB iC sB ∘ fun u x => simViewOf₂ S iB iC sB (fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) x (u x) :=
      funext fun u => toViewSim_start₂ S hS iB iC sB u _
    rw [e1, e2, ← PMF.map_comp, ← PMF.map_comp, unif_pi_map _ _ fun x => simViewOf₂_law S hS iA iB iC sB x]
  · rw [cut_to_view S _ (fun sB => cutStart₁ S iA iB iC sA sB) (fun sB => reach_cutStart₁ S _ _ _ _ _) A,
      sim_to_view S hS _ (fun u => simStart₁ S iA iC sA u fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b)
        (fun u => simReach_start S _ _ _ _ _) A]
    have e1 : (toView S ∘ fun sB => cutStart₁ S iA iB iC sA sB) =
        mk₁ S iA iC sA ∘ fun sB x => viewOf₁ S iA iC sA x (iB x) (sB x) :=
      funext fun sB => toView_start₁ S hS iA iB iC sA sB
    have e2 : (toViewSim S ∘ fun u => simStart₁ S iA iC sA u fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) =
        mk₁ S iA iC sA ∘ fun u x => simViewOf₁ S iA iC sA (fun x => (iA x + iB x + iC x + 1) / 2 ^ S.b) x (u x) :=
      funext fun u => toViewSim_start₁ S hS iA iC sA u _
    rw [e1, e2, ← PMF.map_comp, ← PMF.map_comp, unif_pi_map _ _ fun x => simViewOf₁_law S hS iA iB iC sA x]
end SimMain

section SimSameSec
variable {ι : Type} [Fintype ι] (S : Shape)

theorem sim_cut_stays (stop : Bool) {α : Type} (A : Prog (Call S.n ι) (Ans ι) α) (s : Sim ι S.n) (hs : s.cut ≠ none) :
    ∀ r ∈ (lawWith (fun x s => PMF.pure (simHost S stop x s)) A s).support, r.2.cut ≠ none := by
  refine lawWith_inv (Inv := fun s : Sim ι S.n => s.cut ≠ none) (fun x s hs r hr => ?_) A hs
  rw [(PMF.mem_support_pure_iff _ _).1 hr]
  cases x with
  | dealt l => exact hs
  | peek => exact hs
  | reply v =>
    show (if s.cut.isNone ∧ s.dev.p < S.n ∧ v ≠ s.dev.bits S then some s.dev.p else s.cut) ≠ none
    rw [if_neg (by simp [Option.isNone_iff_eq_none, hs])]; exact hs

theorem simSame_state {α : Type} (φ : α → ENNReal) (A : Prog (Call S.n ι) (Ans ι) α) :
    ∀ s : Sim ι S.n, s.cut = none →
      mean (lawWith (fun x s => PMF.pure (simHost S true x s)) A s) (fun r => if r.2.cut = none then φ r.1 else 0) =
        mean (lawWith (fun x s => PMF.pure (simHost S false x s)) A s)
          (fun r => if r.2.cut = none then φ r.1 else 0) := by
  induction A with
  | ret a => intro s _; rfl
  | draw l k ih => intro s hs; simp only [lawWith]; rw [mean_bind, mean_bind]; congr 1; funext b; exact ih b s hs
  | ask x k ih =>
    intro s hs
    simp only [lawWith, PMF.pure_bind]
    cases x with
    | dealt l => exact ih _ s hs
    | peek =>
      have : (simHost S true .peek s).1 = (simHost S false .peek s).1 := by simp [simHost, hs]
      simp only [this]; exact ih _ s hs
    | reply v =>
      have hst : (simHost S true (.reply v) s).2 = (simHost S false (.reply v) s).2 := rfl
      by_cases hc : (simHost S false (.reply v) s).2.cut = none
      · have e : ∀ stop, (simHost S stop (.reply v) s).1 = if stop && (simHost S stop (.reply v) s).2.cut.isSome then 0
            else simBits S (simHost S stop (.reply v) s).2 := fun _ => rfl
        have : (simHost S true (.reply v) s).1 = (simHost S false (.reply v) s).1 := by
          rw [e, e, hst, hc]; rfl
        rw [this, hst]; exact ih _ _ hc
      · rw [mean_zero_of_support _ _ fun r hr => if_neg (sim_cut_stays S true _ _ (hst ▸ hc) r hr),
          mean_zero_of_support _ _ fun r hr => if_neg (sim_cut_stays S false _ _ hc r hr)]

theorem simSame : SimSame := by
  intro S ι _ st α A φ hst
  show mean (lawObs (simHost S true) st (fun s => s.cut) A) _ = mean (lawObs (simHost S false) st (fun s => s.cut) A) _
  unfold lawObs
  rw [mean_bind, mean_bind]
  refine mean_congr st fun s hs => ?_
  rw [mean_map, mean_map]
  exact simSame_state S φ A s (hst s hs)
end SimSameSec
end Nunatak.Engine.Adder
