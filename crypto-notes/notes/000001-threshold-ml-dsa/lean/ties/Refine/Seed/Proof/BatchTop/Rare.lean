import Refine.Seed.Proof.BatchTop.Machine
import Refine.Seed.Proof.BatchTop.RareMet
import Refine.Seed.Proof.BatchTop.RareLocal
import Refine.Seed.Proof.SessionTop.Rare

/-! # BatchTop: Rare -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Refine.Seed.SessionTop.Proof.Cells (state seen birthday average)
open scoped ENNReal
open _root_.Seed

variable {T : Posts} {Nm : Names st} {vk : Holder → Vk} {y : Y G} (g : Ghost G)
theorem outcome_strip (j b) : outcome T Nm vk j b y (strip g) = outcome T Nm vk j b y g := rfl
theorem asked_strip (c) : asked T Nm vk y (strip g) c = asked T Nm vk y g c := by cases c <;> rfl
theorem answer_strip (sd s c) : answer T Nm vk y (strip g) sd s c = answer T Nm vk y g sd s c := by
  cases c with
  | game c =>
    cases c with
    | act a => cases a <;> first | rfl | exact (if_pos trivial).trans (if_pos trivial).symm
    | _ => rfl
  | _ => rfl
theorem cells_strip (c) : cells T Nm vk y (strip g) c = cells T Nm vk y g c := by cases c <;> rfl
/-- What a round leaves of the state, but for the parties exposed and the secret. -/
def kernel (σ : Scene F (τ G)) := (σ.corrupt, σ.wiped, σ.mem, σ.log)
theorem step_strip (j i) : kernel ((host y).step (unfiltered g.σ) (.round j i)) =
    kernel ((host y).step (unfiltered (strip g).σ) (.round j i)) := by
  have e : (host y).out (unfiltered (strip g).σ) j i = (host y).out (unfiltered g.σ) j i := rfl
  simp only [Host.step, e]
  split <;> rfl
theorem strip_moved (cert c) :
    strip (moved T Nm vk y g cert c) = strip (moved T Nm vk y (strip g) (fun _ _ => False) c) := by
  cases c with
  | game c =>
    simp only [moved]
    split_ifs with hc
    · rfl
    · cases c with
      | act a =>
        cases a with
        | round => exact absurd trivial hc
        | fix => exact absurd trivial hc
        | corrupt j =>
          exact congrArg (fun σ => ({ strip g with σ := σ, known := noted g.known (.act (.corrupt j)) } : Ghost G)) 
            (corrupt_bare (host y) g.σ j)
        | erase => rfl
      | _ => rfl
  | round j b =>
    simp only [moved, asked_strip, outcome_strip]
    split
    · rfl
    · rfl
    · rfl
    have e := step_strip (y := y) g j (inboxOf T Nm vk j (Rust.nats b.val) y g)
    simp only [kernel, Prod.mk.injEq] at e
    simp only [strip, e.1, e.2.1, e.2.2.1, e.2.2.2]
    rfl
  | fix k b =>
    simp only [moved, if_false]
    split_ifs <;> rfl
  | _ => rfl

/-- The machine's game on the table h, and the cells that its calls name. -/
def plays (z : CDraws G) (h : Cell G → Dig) (g : Ghost G) (c : CCall G) :=
  play (tOf h) (nOf h) (keysOf G z.2.1) (yOf z.1 h) g z.2.1 c
def named (z : CDraws G) (h : Cell G → Dig) (g : Ghost G) (c : CCall G) :=
  cells (tOf h) (nOf h) (keysOf G z.2.1) (yOf z.1 h) g c
abbrev valAt (z : CDraws G) : Cell G → Dig := valOf z.1.2.2.1 z.2.2.1 z.2.2.2
abbrev begin : Ghost G := { σ := .start G.first }

variable (z : CDraws G)
theorem gOn_strip (cs) : strip (gOn z cs) = state (plays z) begin (valAt z) cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => exact (strip_moved (gOn z cs) _ c).trans (by rw [ih]; rfl)
theorem seen_eq (cs) : seen (plays z) (named z) begin (valAt z) cs = seenOn z cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [seen, seenOn, ih, ← gOn_strip]
    exact congrArg (· ++ _) (cells_strip (gOn z cs) c)
theorem reply_eq (cs c) : (plays z (valAt z) (state (plays z) begin (valAt z) cs) c).1 = mReply z (gOn z cs) c := by
  rw [← gOn_strip]
  exact (congrArg (fun s => answer _ _ _ _ _ _ ((Option.map _ s).join) c) (asked_strip _ c)).trans (answer_strip _ _ _ c)
theorem seenOn_mono {xs zs : List (CCall G)} (e : xs <:+ zs) : ∀ a ∈ seenOn z xs, a ∈ seenOn z zs := by
  obtain ⟨l, rfl⟩ := e
  induction l with
  | nil => exact fun _ => id
  | cons c l ih => exact fun a k => List.mem_append_right _ (ih a k)
theorem met_after {cert c} (f : g.forged) (h : (moved T Nm vk y g cert c).met) : g.met := by
  cases c <;> simp only [moved] at h <;> (try split at h) <;> first | exact h | exact h.resolve_right fun k => k.1 f
theorem unmet_later {xs zs : List (CCall G)} (e : xs <:+ zs) (f : (gOn z xs).forged) (h : ¬ (gOn z xs).met) :
    ¬ (gOn z zs).met := by
  obtain ⟨l, rfl⟩ := e
  induction l with
  | nil => exact h
  | cons c l ih => exact fun k => ih (met_after _ (forged_later (List.suffix_append ..) f) k)

/-- A hit among the named cells, or twins. -/
def Bad (cs : List (CCall G)) : Prop := Hit 0 (valAt z) (seenOn z cs) ∨ Twinned z cs
/-- Up to the first meeting or forgery the code answers as the machine does, and a meeting needs a hit or twins. -/
theorem couple (ok : Ok G) {α : Type} (𝒜 : Adversary G α) :
    Tree.val (fun cs c => reply z (worldOf z cs) c) (fun a cs => if Met a z (worldOf z cs) then 1 else 0) 𝒜 [] ≤
      Tree.val (fun cs c => mReply z (gOn z cs) c)
        (fun _ cs => if Bad z cs then 1 else 0) 𝒜 [] := by
  refine Tree.val_couple _ _ (fun cs => (worldOf z cs).ghost.met) _
    (fun cs => ¬ (worldOf z cs).ghost.met) (fun _ a b => absurd b a) (fun cs c _ => ?_) 𝒜 [] id
  simp only [ghost_eq ok]
  by_cases m : (gOn z (c :: cs)).met
  · exact .inr (.inl fun zs e => by_contra fun k => met_hit ok z (c :: cs)
      (fun w => k (.inl (w.mono (seenOn_mono z e)))) (fun ⟨c', ys, a, b⟩ => k (.inr ⟨c', ys, a.trans e, b⟩)) m)
  by_cases f : (gOn z (c :: cs)).forged
  · exact .inr (.inr fun zs e => unmet_later z e f m)
  refine .inl ⟨m, ((code_is_machine st G ok z cs).1 c (by rwa [ghost_eq ok]) (by rwa [ghost_eq ok])).trans ?_⟩
  rw [machine_eq, ghost_eq ok]

theorem hit_bound (ok : Ok G) {α : Type} (𝒜 : Adversary G α) {q c D : ℕ} (hc : Counted 𝒜 q c D) :
    (Tree.prob (fun (z : CDraws G) cs c => mReply z (gOn z cs) c) 𝒜 fun _ z cs =>
      Hit 0 (valAt z) (seenOn z cs)).toReal ≤ rare st.n.val q c D := by
  obtain ⟨h1, h2, h3⟩ := hc
  have k := average (fun (z : CDraws G) h => ((yOf z.1 h, z.2.1, tOf h, nOf h) : CDraws G))
    valAt (fun _ _ => rfl) (fun z h => valOf_of z.1 h)
    (fun z => Tree.val (fun cs c => (plays z (valAt z) (state (plays z) begin (valAt z) cs) c).1)
      (fun _ cs => if Hit 0 (valAt z) (seen (plays z) (named z) begin (valAt z) cs) then 1 else 0) 𝒜 []) _ fun z => by
      simp only [valAt, valOf_of]
      exact birthday 0 (plays z) (named z) begin Inv inv_start (fun h g c => inv_play ok.2.1 _ c) isRound (isBig D) _ _
        (fun g c => dec_play ok.2.1 _ z.1 _ D g c) 𝒜 q c h1 h2 h3
  simp only [reply_eq, seen_eq] at k
  have hD : Fintype.card Dig = 2 ^ 384 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, show 256 = 2 ^ 8 from rfl, ← pow_mul]
  refine (ENNReal.toReal_mono ?_ (ENNReal.div_le_of_le_mul k)).trans ?_
  · exact ENNReal.div_ne_top (by finiteness) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast, hD, rare]
    rw [Nat.cast_pow, Nat.cast_ofNat]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2) (by positivity)
    push_cast
    exact le_add_of_nonneg_right (by norm_num)

end Refine.Seed.BatchTop.Proof.Cells

namespace Refine.Seed.BatchTop.Proof
open Classical Common Refine.Seed Refine.Seed.BatchTop Cells _root_.Seed
open _root_.Refine.Seed.SessionTop.Proof.Cells (Hit)

theorem rare_bound : Rare := by
  intro α st G δ ok hδ 𝒜 q c D hc
  rw [cPlay, Tree.chance_list (fun z cs c => reply z (worldOf z cs) c)]
  refine le_trans (ENNReal.toReal_mono (Tree.prob_ne_top _ _ _) (b := Tree.prob
    (fun (z : CDraws G) cs c => mReply z (gOn z cs) c) 𝒜 fun _ z cs => Bad z cs)
    (ENNReal.div_le_div_right (Finset.sum_le_sum fun z _ => couple z ok 𝒜) _)) ?_
  exact (_root_.Seed.Session.Real.toReal_or ..).trans (add_le_add (hit_bound ok 𝒜 hc) (twins_bound ok hδ hc))

end Refine.Seed.BatchTop.Proof
