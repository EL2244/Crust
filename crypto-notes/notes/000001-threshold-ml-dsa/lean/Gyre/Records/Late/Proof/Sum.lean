import Gyre.Records.Late.Proof.Mirror
import Gyre.Reshare.Main
/-! # The sum over records -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Function Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid leaves_mono leaves_self accepts_eq mean_split mean_tsum gyreGood askOnline opens_of)
open Gyre.Reshare (Lucky Reached Won real middleWins)
open Gyre.Late (aside_lazy averaged' fixed_drawing)
open scoped ENNReal
variable {p : Setup} {κ : Kinds p} {α : Type}

/-- The invariant reads the blank state alone. -/
def Blanks : Prop := ∀ (p : Setup) (κ : Kinds p) ν (s : State κ), Inv ν s → Inv ν s.blank
def nil (_ : Empty) (_ : Unit) : PMF (Unit × Unit) := .pure ((), ())
theorem closed_mean (c : Prog Empty (fun _ => Unit) α) (φ : α → ℝ≥0∞) :
    mean (Env.closed.law c) φ = mean (lawWith nil c ()) fun r => φ r.1 := by
  rw [Env.mean_law]; exact mean_pure _ _
theorem under_self (s : State κ) : Under s.blank s := ⟨List.suffix_refl _, fun n x hx =>
  ⟨x.blank, by simp [State.blank, hx], rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V h => ⟨V, h, rfl, rfl, List.prefix_refl _, rfl, rfl⟩⟩,
  List.prefix_refl _, List.prefix_refl _⟩
theorem junk_fails (H a t m) : ¬ Valid H a t m junk := by
  obtain ⟨V, e⟩ : ∃ V, accepts (LowerBounds.Exact.fixedHash H) 55 (.of a t) m junk = pure (V ∧ Common.weight junk.h ≤ 55) := ⟨_, rfl⟩
  have w : ¬ Common.weight junk.h ≤ 55 := by simp [Common.weight, junk]
  have := (accepts_eq H a t m junk).symm.trans e
  rw [Prog.ret.inj this]; exact fun h => w h.2
variable (F : Format κ) (H : Bytes → Out) (E : Rho → Mat)
/-- The host of the online game, and its verdict. -/
def onHost (rho : Rho) (s : Pair) := under nil (Reduce.host H (rho, E rho) s)
def Verdict (rho : Rho) (s : Pair) (o : Bytes × Sig) (l : Online.Log) : Prop :=
  Valid H (rho, E rho) (image (E rho) s) o.1 o.2 ∧ o.1 ∉ l.map Prod.fst
theorem online_mean (B : Online.Forger (.plain H E)) : (World.plain H E).env.law (Online.game _ false B) True =
    mean (unif Rho) fun rho => mean Stock.key fun s =>
      mean (lawWith (onHost H E rho s) (B ((rho, E rho), image (E rho) s)) ([], ())) fun r => Common.ind (Verdict H E rho s r.1 r.2.1) := by
  rw [← mean_ind_true, Reduce.online_eq]
  refine (closed_mean _ _).trans ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun rho _ => ?_
  rw [mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [mean_lawWith_seq]
  erw [mean_lawWith_serve]
  refine mean_congr _ fun r _ => ?_
  simp only [Reduce.last, accepts_eq, pure_bind, mean_lawWith_pure, Bool.false_eq_true, if_false]; rfl
/-- An online game, given by the host that answers attempts. -/
abbrev Forger (Sh : Type) := Online.Key → Prog (Empty ⊕ Online.Ask) (Two (fun _ : Empty => Unit) fun _ => Sh) (Bytes × Sig)
abbrev Attempts (Sh : Type) := Rho → Pair → (x : Empty ⊕ Online.Ask) → Online.Log →
  Prog Empty (fun _ => Unit) (Two (fun _ : Empty => Unit) (fun _ => Sh) x × Online.Log)
abbrev Asks (Sh : Type) := List Fq × Bytes → Prog (Empty ⊕ Online.Ask) (Two (fun _ : Empty => Unit) fun _ => Sh) (List (List Fq))
def worth {Sh : Type} (hst : Attempts Sh) (B : Forger Sh) : ℝ≥0∞ := mean (unif Rho) fun rho => mean Stock.key fun s =>
  mean (lawWith (under nil (hst rho s)) (B ((rho, E rho), image (E rho) s)) ([], ())) fun r => Common.ind (Verdict H E rho s r.1 r.2.1)
def toAny {Sh : Type} (Γ : Suite) (ask : Asks Sh) (g N : ℕ) (𝒜 : Adversary κ) : Forger Sh := fun pk =>
  (·.2.1.2) <$> play F Γ H E (planted Γ H E g N pk.1.1 pk.2 ask) ([], 0) 𝒜
def engineAny {Sh : Type} (Γ : Suite) (ask : Asks Sh) (g N : ℕ) (𝒜 : Reshare.Adversary p) : Forger Sh := fun pk =>
  (·.1.2) <$> Reshare.play Γ H E (Reshare.planted Γ H E g N pk.1.1 pk.2 ask) ([], 0) 𝒜
variable (𝒜 : Adversary κ) (NG N : ℕ)
def Wins (ν : Fin p.procs → κ.Digest) (y : κ.Digest × Bytes × Sig) (s : State κ) : Prop := Injective ν ∧
  ((∃ k ∈ s.disk.find? (·.line.name = y.1), Valid H (k.line.key.1, E k.line.key.1) k.line.key.2 y.2.1 y.2.2 ∧ k.line.Fit ∧ s.Protects k.line.root ∧
    ¬ s.Excused k.line.root y.2.1 ∧ s.born.length ≤ NG ∧ (s.first.map (·.count)).sum ≤ N) ∨ s.Disagree)
theorem play_mean {Q σ τ : Type} {R : Q → Type} (k : (x : Q) → τ → PMF (R x × τ)) (t : τ) (Γ) (hook : Hook κ Q R σ) (z : σ) (φ) :
    mean (lawWith k (play F Γ H E hook z 𝒜) t) φ =
      mean (unif (Draws κ)) fun ω => mean (runL F Γ H E k t ω hook 𝒜 z) fun r => φ ((ω, r.1), r.2) := by
  unfold play
  rw [mean_lawWith_sample_seq]
  exact mean_congr _ fun ω _ => mean_lawWith_map ..
theorem game_mean' (Γ : Suite) : Env.closed.law (game F Γ H E NG N 𝒜) True =
    mean (unif (Draws κ)) fun ω => mean (runL F Γ H E nil () ω plainHook 𝒜 ()) fun r => Common.ind (Wins H E NG N ω.2 r.1.1 r.1.2.1) := by
  rw [← mean_ind_true, closed_mean, game, mean_lawWith_seq]
  refine (play_mean F H E 𝒜 nil () Γ plainHook () _).trans (mean_congr _ fun ω _ => mean_congr _ fun r _ => ?_)
  obtain ⟨⟨⟨name, m, σ⟩, s, z⟩, t⟩ := r
  dsimp only [Wins]
  cases s.disk.find? (·.line.name = name) with
  | none => simp [Common.ind]
  | some k =>
    have := accepts_eq H (k.line.key.1, E k.line.key.1) k.line.key.2 m σ
    dsimp only
    erw [this]; simp
/-- The translator's output. -/
def output (ρ : Record κ) (y : (κ.Digest × Bytes × Sig) × State κ) : Name p × Bytes × Sig :=
  if y.2 = ρ then (nameOf ρ y.1.1, y.1.2) else (nameOf ρ y.1.1, [], junk)
theorem engine_mean {Q σ τ : Type} {R : Q → Type} (k : (x : Q) → τ → PMF (R x × τ)) (t : τ) (Γ) (ρ : Record κ) (ω : Draws κ)
    (hook : Reshare.Hook p Q R σ) (z : σ) (φ) :
    mean (lawWith k (aside Ask.law ((translator ρ F Γ H E ω.2 𝒜).serve (Reshare.answer Γ H E hook ω.1) (⟨[], [], [], [], []⟩, z))) t) φ =
      mean (runE ρ F Γ H E k t ω hook 𝒜 z) fun r => φ ((output ρ r.1.1, r.1.2), r.2) := by
  unfold translator runE aside
  simp only [serve_map, mean_lawWith_map, Functor.map_map]; rfl
variable {Γ : Suite} (G : Γ.Good) {Sh : Type} (hst : Attempts Sh) (ask : Asks Sh) (hA : ∀ a, NoDraw (ask a))
variable (hK : Keeps) (hR : Routes) (hS : Step) (hH : Hooks) (hE : Ends) (hB : Blanks) (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a))
include G hK hF in
theorem inv_at_end {Q σ τ : Type} {R : Q → Type} (k : (x : Q) → τ → PMF (R x × τ)) (t : τ) (ω : Draws κ) (hook : Hook κ Q R σ) (z : σ) (φ)
    (h : ∀ r, (Function.Injective ω.2 → Bound r.1.2.1.log → Inv ω.2 r.1.2.1) → φ r = 0) : mean (runL F Γ H E k t ω hook 𝒜 z) φ ≤ 0 := by
  rw [runL, aside_lazy]
  refine (averaged' In.law _ (pure ()) φ (fun _ => 0) fun T => ?_).trans (by simp)
  rw [fixed_drawing, lawL]
  refine (mean_le _ fun r hr => (h r ?_).le).trans zero_le
  intro hν
  exact (lawWith_leaves (leaves_serve (I := fun s : State κ × σ => Kept F T ω.2 s.1)
    (fun x s hs => leaves_mono (fun _ h => h.1) ((hK p κ F Γ G H E Q σ R hF).1 T hook ω x s hν hs)) 𝒜 (kept_empty F T _)) t r hr).2.2
include G hK hR hS hE hp hF in
theorem forward (ρ : Record κ) (ω : Draws κ) (sane : Sane ω.2 ρ) :
    (mean (runL F Γ H E nil () ω plainHook 𝒜 ()) fun r =>
      Common.ind ((Wins H E NG N ω.2 r.1.1 r.1.2.1 ∧ ¬ Luck Γ H E r.1.2.1) ∧ r.1.2.1.blank = ρ)) ≤
    ∑ g ∈ range NG, mean (Env.closed.law (real Γ H E (translator ρ F Γ H E ω.2 𝒜) ω.1)) fun y => Common.ind (Won Γ H E g N ω.1 y) := by
  refine le_trans ?_ (mean_ind_exists_le _ _ _)
  rw [closed_mean, real, Reshare.hostPlain, Reshare.State.empty, engine_mean]
  refine mirror_le ρ F Γ H E nil () ω plainHook _ 𝒜 hK hR hS G hp hF sane (Z := fun _ _ _ => True)
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => .ret ⟨rfl, trivial⟩⟩ trivial
    (Reached Γ H E ω.1) (fun mv s hs => leaves_mono (fun y h => hs.tail ⟨mv, y.1, h⟩) (leaves_self _)) .refl _ _
    (fun a s z t h => ind_neg fun x => h (x.2 ▸ under_self s)) fun a s s' z z' t hi' hr hs => ind_mono ?_
  rintro ⟨⟨⟨-, hw⟩, hl⟩, rfl⟩
  obtain ⟨agree, hE'⟩ := hE p κ Γ G H E ω s s' hp sane (hi' (under_self s)) hr hs hl
  obtain ⟨k, hk, hv, hf, hP, hx, hb, hn⟩ := hw.resolve_right agree
  obtain ⟨e₁, ⟨i, hi'⟩, e₃, e₄, e₅, e₆, e₇, e₈⟩ := hE' a.1 k a.2.1 hk hf hP hx
  have B := (Reshare.invariant p Γ G H E ω.1).2 s' hs e₈
  have hmem : (nameOf s.blank a.1).root.sid ∈ s'.born ∧ ∃ i, (s'.stored i (nameOf s.blank a.1).root).isSome := by
    have hi' := hi'
    rw [Reshare.State.stored, Option.isSome_map, Option.isSome_iff_exists] at hi'
    obtain ⟨⟨j, name, v⟩, hf'⟩ := hi'
    have h1 := List.find?_some hf'
    simp only [decide_eq_true_eq] at h1
    obtain ⟨-, rfl⟩ := h1
    have := B.stored j _ v (List.mem_of_find?_eq_some hf') e₃
    exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
  obtain ⟨g, hg⟩ := List.getElem?_of_mem hmem.1
  refine ⟨g, mem_range.2 ((List.getElem?_eq_some_iff.1 hg).1.trans_le (e₆ ▸ hb)), ?_⟩
  simp only [Won, output, if_true]
  exact ⟨by rw [e₁]; exact hv, ⟨hg, e₃⟩, ⟨i, hi'⟩, e₅, e₈, e₇ ▸ hn, _, Name.root_root _, ⟨by rw [Name.root_root]; exact hg, e₄.1⟩, hmem.2, e₄⟩
/-- The reduction's wins that end with the record. -/
def share' (Γ : Suite) (g : ℕ) (ν : Fin p.procs → κ.Digest) (P : State κ → Prop) : ℝ≥0∞ := mean (unif Rho) fun rho => mean Stock.key fun s =>
  mean (unif (Coins p)) fun c => mean (runL F Γ H E (under nil (hst rho s)) ([], ()) (c, ν)
    (planted Γ H E g N rho (image (E rho) s) ask) 𝒜 ([], 0)) fun r => Common.ind (Verdict H E rho s r.1.1.2 r.2.1 ∧ P r.1.2.1)
include G hA hK hR hS hH hp hF in
theorem backward (ρ : Record κ) (ν) (sane : Sane ν ρ) (g : ℕ) :
    worth H E hst (engineAny H E Γ ask g N (translator ρ F Γ H E ν 𝒜)) ≤
      share' F H E 𝒜 N hst ask Γ g ν (·.blank = ρ) := by
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => ?_
  unfold engineAny Reshare.play
  erw [mean_lawWith_map, mean_lawWith_sample_seq]
  refine mean_mono _ fun c _ => ?_
  refine (engine_mean F H E 𝒜 _ _ Γ ρ (c, ν) _ _ _).trans_le ?_
  obtain ⟨Z, hz, fit⟩ := hH p κ F Γ G H E _ _ ρ (c, ν) g N rho (image (E rho) s) ask hA hp sane
  refine mirror_ge ρ F Γ H E _ _ (c, ν) _ _ 𝒜 hK hR hS G hp hF sane fit hz _ _
    (fun a u s' t h => ind_neg fun x => ?_) fun a u s' z t => ind_mono fun x => ?_
  · have : u ≠ ρ := by rintro rfl; exact h (by have := under_self u; rwa [sane.2.2.2] at this)
    simp only [output, if_neg this] at x; exact junk_fails _ _ _ _ x.1
  · by_cases e : u.blank = ρ
    · simp only [output, if_pos e] at x; exact ⟨x, e⟩
    · simp only [output, if_neg e] at x; exact (junk_fails _ _ _ _ x.1).elim
theorem share_sum (g ν) : ∑' ρ, share' F H E 𝒜 N hst ask Γ g ν (·.blank = ρ) = share' F H E 𝒜 N hst ask Γ g ν fun _ => True := by
  simp only [share', ← mean_tsum, and_true]
  exact mean_congr _ fun rho _ => mean_congr _ fun s _ => mean_congr _ fun c _ => by
    rw [mean_split _ _ fun r => r.1.2.1.blank, mean_tsum]
theorem share_online (g) : (mean (unif (Fin p.procs → κ.Digest)) fun ν => share' F H E 𝒜 N hst ask Γ g ν fun _ => True) =
    worth H E hst (toAny F H E Γ ask g N 𝒜) := by
  simp only [share', worth, and_true]
  rw [mean_comm]
  refine mean_congr _ fun rho _ => ?_
  rw [mean_comm]
  refine mean_congr _ fun s _ => ?_
  rw [toAny]
  erw [mean_lawWith_map, play_mean]
  rw [mean_unif_prod, mean_comm]
include hA hK hR hS hH hE hB hp hF in
theorem without_luck (hmid : ∀ g (B : Reshare.Adversary p), ENNReal.ofReal (middleWins Γ H E G g N B) ≤ worth H E hst (engineAny H E Γ ask g N B)) : (mean (unif (Draws κ)) fun ω => mean (runL F Γ H E nil () ω plainHook 𝒜 ()) fun r =>
      Common.ind (Wins H E NG N ω.2 r.1.1 r.1.2.1 ∧ ¬ Luck Γ H E r.1.2.1)) ≤
    ∑ g ∈ range NG, worth H E hst (toAny F H E Γ ask g N 𝒜) := by
  simp only [← share_online, ← share_sum, ← mean_sum]
  rw [mean_unif_prod, mean_comm]
  refine mean_mono _ fun ν _ => ?_
  rw [mean_congr _ fun c _ => mean_split (runL F Γ H E nil () (c, ν) plainHook 𝒜 ()) _ fun r => r.1.2.1.blank, mean_tsum, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun ρ => ?_
  by_cases sane : Sane ν ρ
  · refine (mean_mono _ fun c _ => forward F H E 𝒜 NG N G hK hR hS hE hp hF ρ (c, ν) sane).trans ?_
    rw [mean_sum]
    refine sum_le_sum fun g _ => ?_
    dsimp only
    refine (Reshare.won_le (H := H) (E := E) Reshare.Main.carries G (translator ρ F Γ H E ν 𝒜) g N).trans ?_
    exact (hmid g _).trans (backward F H E 𝒜 N G hst ask hA hK hR hS hH hp hF ρ ν sane g)
  · refine (mean_le _ fun c _ => inv_at_end F H E 𝒜 G hK hF _ _ (c, ν) _ _ _ fun r hi => ind_neg ?_).trans zero_le
    rintro ⟨⟨⟨hν, -⟩, hl⟩, rfl⟩
    have hb : Bound r.1.2.1.log := not_not.1 fun h => hl (.inl h)
    exact sane ⟨hν, hB _ _ _ _ (hi hν hb), hb, blank_blank _⟩
include hA hK hR hS hH hE hB hp hF in
/-- The sum over records, for any good suite and any online game. -/
theorem records_any (hmid : ∀ g (B : Reshare.Adversary p), ENNReal.ofReal (middleWins Γ H E G g N B) ≤ worth H E hst (engineAny H E Γ ask g N B)) :
    Env.closed.law (game F Γ H E NG N 𝒜) True ≤ ∑ g ∈ range NG, worth H E hst (toAny F H E Γ ask g N 𝒜) + .ofReal (luckChance F Γ H E 𝒜) := by
  rw [game_mean', luckChance, Env.ofReal_pr, ← mean_ind_true, Env.law_map, mean_map, closed_mean, play_mean]
  refine le_trans ?_ (add_le_add_left (without_luck F H E 𝒜 NG N G hst ask hA hK hR hS hH hE hB hp hF hmid) _)
  rw [← mean_add]
  refine mean_mono _ fun ω _ => ?_
  refine le_trans (mean_ind_mono _ ?_) (mean_ind_or_le _ _ _)
  rintro r - h
  by_cases hL : Luck Γ H E r.1.2.1
  · exact .inr ⟨h.1, hL⟩
  · exact .inl ⟨h, hL⟩
/-- The same in real numbers, for a game whose chance is the worth of the forger. -/
theorem records_real {Γ : Suite} (G : Γ.Good) {Sh : Type} (hst : Attempts Sh) (ask : Asks Sh) (hA : ∀ a, NoDraw (ask a)) (hK : Keeps) (hR : Routes)
    (hS : Step) (hH : Hooks) (hE : Ends) (hB : Blanks) (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (Pr : Forger Sh → ℝ) (h₀ : ∀ B, 0 ≤ Pr B)
    (hPr : ∀ B, ENNReal.ofReal (Pr B) = worth H E hst B) (hmid : ∀ g (B : Reshare.Adversary p), middleWins Γ H E G g N B = Pr (engineAny H E Γ ask g N B)) :
    Env.closed.Pr (game F Γ H E NG N 𝒜) ≤ ∑ g ∈ range NG, Pr (toAny F H E Γ ask g N 𝒜) + luckChance F Γ H E 𝒜 := by
  have hl : 0 ≤ luckChance F Γ H E 𝒜 := Env.pr_nonneg _ _
  refine Env.closed.pr_le_ofReal (add_nonneg (sum_nonneg fun g _ => h₀ _) hl) ?_
  rw [ENNReal.ofReal_add (sum_nonneg fun g _ => h₀ _) hl, ENNReal.ofReal_sum_of_nonneg fun g _ => h₀ _]
  simp only [hPr]
  exact records_any F H E 𝒜 NG N G hst ask hA hK hR hS hH hE hB hp hF fun g B => by rw [hmid, hPr]
theorem records_of (hK : Keeps) (hR : Routes) (hS : Step) (hH : Hooks) (hE : Ends) (hB : Blanks) : Records := fun _ _ F H E 𝒜 NG N hp hF =>
  records_real F H E 𝒜 NG N gyreGood (fun rho s => Reduce.host H (rho, E rho) s) askOnline (fun _ _ => trivial) hK hR hS hH hE hB hp hF
    (fun B => (World.plain H E).Pr (Online.game _ false B)) (fun _ => Env.pr_nonneg _ _) (fun B => (Env.ofReal_pr _ _).trans (online_mean H E B))
    fun g B => Reshare.middle_online H E g N gyreGood (opens_of gyreGood (.refl _) fun _ _ _ => rfl) B
end Gyre.Records.Late
