-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.BoxMaskAll`.
import MoulinHelped.Adaptive.Static.Proof.Fast.BoxMaskKeep
open Common.Hop MoulinMajority MoulinHelped.MacField
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open scoped ENNReal
variable {G : Setup} {α : Type} {l : Trail G} {b : Box G} {g : Ghost} {c : Call G}

abbrev Haunted (G : Setup) := Box G × Bool × Ghost
def ghosted : Hosts G (Haunted G)
  | .inl no, z => (unif Guards).map fun u => (none, { z.1 with guards := update z.1.guards no (nth u) }, z.2.1, z.2.2.opens no)
  | .inr c, z => if c.holds (z.1.last c) then (unif Flat).map fun u => let v := ideal c z.1 (nth u); let r := z.1.sends c (nth u) v
      (r.1, r.2, z.2.1 || decide (Lies z.1 (.inr c)), if z.1.Last c then z.2.2.after c z.1 v else z.2.2) else pure (none, z)
def veiled (b : Box G) (g : Ghost) (ν : Noise G) : Box G := { b with guards := fun i => g.x i (base ν i) }
def grid (G : Setup) : Finset (ℕ × ℕ) := range G.maxRuns ×ˢ range 32
def budget (G : Setup) (g : Ghost) : ℝ≥0∞ :=
  #(grid G \ g.three) * (Fintype.card K : ℝ≥0∞)⁻¹ + #(grid G \ g.two) * (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹

theorem ghosted_le (pay : α → ℝ≥0∞) (A : Caller G α) (z : Haunted G) : Hop.val ghosted (fun a z => if z.2.1 then 1 else pay a) A z ≤
    Hop.val flagged (fun a z => if z.2 then 1 else pay a) A (z.1, z.2.1) := by
  refine val_le_rel (fun z w => w = (z.1, z.2.1)) (fun a s t e => by subst e; exact le_rfl) (fun x s t F F' e h => ?_) A z _ rfl
  subst e
  rcases x with no | c
  · simp only [ghosted, flagged, lazy, Up.mean_map]
    exact Up.mean_mono _ fun u _ => h _ _ _ (by rw [decide_eq_false (show ¬ Lies s.1 (.inl no) from id), Bool.or_false])
  · simp only [ghosted, flagged, lazy]
    by_cases e : c.holds (s.1.last c)
    · simp only [if_pos e, Up.mean_map]; exact Up.mean_mono _ fun u _ => h _ _ _ rfl
    · rw [if_neg e, if_neg e, Up.mean_map, Up.mean_pure', Up.mean_pure']
      exact h _ _ _ (by rw [decide_eq_false (show ¬ Lies s.1 (.inr c) from fun z => e z.2.1), Bool.or_false])
theorem pairs_count (T : Facts l b g) (o : Ok l (.inr c)) {s : Finset (ℕ × ℕ)} (hs : ∀ p ∈ s, Opened l p.1 p.2 (stage c.step)) :
    #(grid G \ (s ∪ c.pairs)) + c.live.length = #(grid G \ s) := by
  have sub : c.pairs ⊆ grid G \ s := fun p hp => by
    obtain ⟨τ, hτ, rfl⟩ := mem_image.1 hp
    have hτ := List.mem_toFinset.1 hτ
    exact mem_sdiff.2 ⟨mem_product.2 ⟨mem_range.2 (T.lt o), mem_range.2 (live_lt o.1 hτ)⟩,
      fun h => o.unique T.good (live_ts hτ) (hs _ h)⟩
  have card : #c.pairs = c.live.length := by
    rw [Call.pairs, card_image_of_injective _ fun _ _ e => (Prod.mk.inj e).2, List.toFinset_card_of_nodup (live_nodup o.1)]
  rw [← card, show grid G \ (s ∪ c.pairs) = (grid G \ s) \ c.pairs by ext; simp only [mem_sdiff, mem_union]; tauto,
    card_sdiff_add_card_eq_card sub]
theorem budget_after (T : Facts l b g) (o : Ok l (.inr c)) (v : Vals) : budget G (g.after c b v) + c.live.length *
    (if stage c.step = 2 then (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ else if stage c.step = 3 then (Fintype.card K : ℝ≥0∞)⁻¹ else 0) ≤ budget G g := by
  simp only [budget, Ghost.after]
  generalize (Fintype.card K : ℝ≥0∞)⁻¹ = a, (Fintype.card MacField.Kq : ℝ≥0∞)⁻¹ = a'
  by_cases h2 : stage c.step = 2
  · rw [if_pos h2, if_pos h2, if_neg (by omega), ← pairs_count T o (s := g.two) fun p h => by rw [h2]; exact T.done.1 p h]
    push_cast; exact le_of_eq (by ring)
  rw [if_neg h2, if_neg h2]
  by_cases h3 : stage c.step = 3
  · rw [if_pos h3, if_pos h3, ← pairs_count T o (s := g.three) fun p h => by rw [h3]; exact T.done.2 p h]
    push_cast; exact le_of_eq (by ring)
  · rw [if_neg h3, if_neg h3, mul_zero, add_zero]
theorem sends_last (h : b.Last c) (u v : Vals) : b.sends c u v = b.sends c 0 v := by simp only [Box.sends, if_pos h]
theorem sends_early (h : ¬ b.Last c) (u v v' : Vals) : b.sends c u v = b.sends c u v' := by simp only [Box.sends, if_neg h]

theorem step_le (z : Haunted G) (x : Ask G) (F : Option Vals × Box G → ℝ≥0∞) (Ψ : Option Vals × Haunted G → ℝ≥0∞)
    (inv : z.2.1 = true ∨ Facts l z.1 z.2.2) (o : Ok l x) (one : ∀ r, F r ≤ 1) (high : ∀ r, r.2.2.1 = true → 1 ≤ Ψ r)
    (next : ∀ r (t : Haunted G), Fits x r → t.2.1 = true ∨ Facts ((x, r.isSome) :: l) t.1 t.2.2 →
      avg ((unif (Noise G)).map (veiled t.1 t.2.2)) (fun s => F (r, s)) ≤ Ψ (r, t) + budget G t.2.2) :
    avg ((unif (Noise G)).map (veiled z.1 z.2.2)) (fun s => avg (boxR x s) F) ≤ avg (ghosted x z) Ψ + budget G z.2.2 := by
  have paid (h : ∀ r ∈ (ghosted x z).support, r.2.2.1 = true) :
      avg ((unif (Noise G)).map (veiled z.1 z.2.2)) (fun s => avg (boxR x s) F) ≤ avg (ghosted x z) Ψ + budget G z.2.2 :=
    (Up.mean_le _ fun _ _ => Up.mean_le _ fun r _ => one r).trans
      (((Up.mean_const _ 1).ge.trans (Up.mean_mono _ fun r hr => high r (h r hr))).trans le_self_add)
  obtain ⟨b, fl, g⟩ := z
  simp only [Up.mean_map] at next
  rcases inv with e | T
  · refine paid fun r hr => ?_
    dsimp only at e; subst e
    rcases x with no | c <;> simp only [ghosted] at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
    · split_ifs at hr
      all_goals first | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl) | rw [(PMF.mem_support_pure_iff ..).1 hr]
  dsimp only at T
  rcases x with no | c
  · simp only [ghosted, lazy, Up.mean_map]
    rw [← Up.mean_const (unif Guards) (budget G g), ← Up.mean_add]
    refine le_trans (le_of_eq ?_) ((Up.mean_const (unif Guards) (avg (unif (Noise G)) fun ν => F (none, veiled b (g.opens no) ν))).ge.trans
      (Up.mean_mono _ fun u _ => next none ({ b with guards := update b.guards no (nth u) }, fl, g.opens no) rfl (.inr (T.opens o _))))
    refine Eq.trans ?_ (mean_open o.1 fun β => F (none, { b with guards := fun i => (g.opens no).x i (β i) }))
    refine Up.mean_congr _ fun ν _ => Up.mean_congr _ fun u _ => congrArg (fun y => F (none, { b with guards := y })) (funext fun i => ?_)
    by_cases e : i = no
    · subst e; simp [Ghost.opens]
    · simp [Ghost.opens, veiled, update_of_ne e]
  by_cases hold : c.holds (b.last c)
  swap
  · have (ν : Noise G) : boxR (.inr c) (veiled b g ν) = pure (none, veiled b g ν) := if_neg hold
    simp only [ghosted, if_neg hold, Up.mean_map, this, Up.mean_pure']
    refine next none (b, fl, g) (fun k => absurd ?_ hold) (.inr (T.still o T.marked.quiet rfl nofun))
    rw [o.1.holds, if_pos k]; trivial
  have R (ν : Noise G) : boxR (.inr c) (veiled b g ν) = (unif Flat).map fun u => (veiled b g ν).sends c (nth u) (real c (veiled b g ν) (nth u)) :=
    if_pos hold
  by_cases last : b.Last c
  swap
  · simp only [ghosted, if_pos hold, if_neg last, Up.mean_map, R]
    rw [Up.mean_comm, ← Up.mean_const (unif Flat) (budget G g), ← Up.mean_add]
    refine Up.mean_mono _ fun u _ => le_trans (le_of_eq (Up.mean_congr _ fun ν _ => ?_))
      (next _ (_, _, g) (fun _ => rfl) (.inr (T.still o (T.marked.sends (nth u) _) (if_neg last) fun _ => last)))
    rw [sends_early (b := veiled b g ν) last _ _ (ideal c b (nth u))]; rfl
  by_cases lie : Lies b (.inr c)
  · refine paid fun r hr => ?_
    simp only [ghosted, if_pos hold] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    simp [lie]
  let Γ (v : Vals) (y : ℕ → Vals) := F ((b.sends c 0 v).1, { (b.sends c 0 v).2 with guards := y })
  have left (ν : Noise G) : avg (boxR (.inr c) (veiled b g ν)) F =
      Γ (veilOn (g.fix c.no) c b (base ν c.no)) (spread g.x c.no #c.dg.task.signers (g.fix c.no) ν) := by
    rw [R, Up.mean_map, ← Up.mean_const (unif Flat) (Γ _ _)]
    refine Up.mean_congr _ fun u _ => ?_
    rw [sends_last (b := veiled b g ν) last, show real c (veiled b g ν) (nth u) = _ from
      real_adj (T.ready o last) _ (congrFun (T.map o) _) _]
    unfold spread
    rw [← T.map o, update_eq_self]
    rfl
  simp only [ghosted, if_pos hold, if_pos last, Up.mean_map, left]
  have cut' (ν : Noise G) (y : ℝ≥0∞) (h : y ≤ 1) : y ≤ (if Fine (g.fix c.no) c b (keys (base ν c.no)) then y else 0) +
      if Fine (g.fix c.no) c b (keys (base ν c.no)) then 0 else 1 := by split_ifs <;> simp [h]
  refine (Up.mean_mono _ fun ν _ => cut' ν _ (one _)).trans ?_
  rw [Up.mean_add, resend (T.ready o last) (T.lt o) g.x Γ, ← Up.mean_const (unif Flat) (avg (unif (Noise G)) fun ν =>
    if Fine (g.fix c.no) c b (keys (base ν c.no)) then 0 else 1),
    ← Up.mean_add, ← Up.mean_const (unif Flat) (budget G g), ← Up.mean_add]
  refine Up.mean_mono _ fun u _ => ?_
  have rare := T.rare o last fun k τ hτ => by_contra fun n => lie ⟨k, hold, last, τ, hτ, n⟩
  have step := next (b.sends c (nth u) (ideal c b (nth u))).1 ((b.sends c (nth u) (ideal c b (nth u))).2,
    fl || decide (Lies b (.inr c)), g.after c b (ideal c b (nth u))) (fun _ => rfl) (.inr (T.last o last (nth u) (ideal c b (nth u))))
  refine (add_le_add ((Up.mean_mono _ fun ν _ => ?_).trans step) rare).trans
    ((add_assoc ..).trans_le (add_le_add_right (budget_after T o _) _))
  split_ifs
  · rw [sends_last last (nth u)]; exact le_rfl
  · exact zero_le

theorem masks : Masks := fun G α pay A one R => by
  let g : Ghost := ⟨fun _ _ _ => (none, none), fun _ _ => 0, ∅, ∅⟩
  have := val_family_le (P := Ok) (h := boxR) (h' := ghosted) (fin := fun a _ => pay a) (fin' := fun a z => if z.2.1 then 1 else pay a)
    (fun z => (unif (Noise G)).map (veiled z.1 z.2.2)) (fun l z => z.2.1 = true ∨ Facts l z.1 z.2.2) (fun z => budget G z.2.2)
    (fun z => z.2.1 = true) (fun a _ => one a) ⟨fun a t e => by rw [if_pos e], fun x z e r hr => ?_⟩ (fun a l t _ => ?_)
    (fun l t x F Ψ => step_le t x F Ψ) A [] ({}, false, g) R (.inr Facts.start)
  · rw [Up.mean_map, show veiled ({} : Box G) g = fun _ => {} from rfl, Up.mean_const] at this
    refine this.trans (add_le_add (ghosted_le pay A _) (le_of_eq ?_))
    show budget G g = _
    unfold budget grid
    rw [show g.three = ∅ from rfl, show g.two = ∅ from rfl, Finset.sdiff_empty, card_product, card_range, card_range, mul_add]
  · obtain ⟨b, fl, g⟩ := z
    dsimp only at e; subst e
    rcases x with no | c <;> simp only [ghosted] at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
    · split_ifs at hr
      all_goals first | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl) | rw [(PMF.mem_support_pure_iff ..).1 hr]
  · rw [Up.mean_const]
    refine le_trans ?_ le_self_add
    split_ifs; exacts [one a, le_rfl]
end MoulinHelped.Adaptive.Brief
