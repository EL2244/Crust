import Common.Hops.Proof.LawSim
import MoulinMajority.Adaptive.Proof.SplitCovers
import MoulinMajority.Adaptive.Proof.SplitRare
import MoulinMajority.Adaptive.Proof.SplitWhole
/-! # A resharing splits a key only at a root of its coin -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
open Common.Hop (val val_ret val_draw val_ask)
open MoulinMajority.Adaptive.Hand (av_mono av_map av_add av_const)
set_option exponentiation.threshold 700
variable {G : Setup} {α τ ι : Type} {g : Oracles} {z z' : Stand G} {l l' : Ledger G} {D : ℕ → Finset (Party G)}

theorem av_sum {β : Type} (p : PMF β) (N : Finset ι) (φ : ι → β → ℝ≥0∞) : avg p (fun b => ∑ n ∈ N, φ n b) = ∑ n ∈ N, avg p (φ n) := by
  let _ := Bad.of (∅ : Finset (Party ⟨0, 0, 0, 0, 0, 0, nofun, nofun, 0, fun _ => .c32⟩))
  induction N using Finset.induction_on with
  | empty => simp [avg]
  | insert n N hn ih => simp only [sum_insert hn]; rw [av_add, ih]
/-- A flag, against the sum over several flags on the same host. -/
theorem flag_le (h : Falling G (Stand G × τ)) (E : Stand G → Stand G → Prop) (N : Finset ι) (E' : ι → Stand G → Stand G → Prop)
    (pay : α → (Stand G × τ) × Bool → ℝ≥0∞) (Inv : Stand G × τ → Bool → (ι → Bool) → Prop)
    (last : ∀ a z b b', Inv z b b' → pay a (z, b) ≤ ∑ n ∈ N, if b' n then 1 else 0)
    (step : ∀ x z b b', Inv z b b' → ∀ r ∈ (h x z).support, Inv r.2 (b || decide (E z.1 r.2.1)) fun n => b' n || decide (E' n z.1 r.2.1))
    (A : Prog (Act G) Act.Reply α) : ∀ z b b', Inv z b b' →
      val (flagBy E h) pay A (z, b) ≤ ∑ n ∈ N, val (flagBy (E' n) h) (fun _ z => if z.2 then 1 else 0) A (z, b' n) := by
  let _ := Bad.of (∅ : Finset (Party G))
  induction A with
  | ret a => intro z b b' i; simpa only [val_ret] using last a z b b' i
  | draw q k ih =>
    intro z b b' i
    simp only [val_draw]
    rw [← av_sum]
    exact av_mono _ fun y _ => ih y z b b' i
  | ask x k ih =>
    intro z b b' i
    simp only [val_ask, flagBy, av_map]
    rw [← av_sum]
    exact av_mono _ fun r hr => ih r.1 _ _ _ (step x z b b' i r hr)

theorem Root.congr {t : Task G} {ρ K R} {E E' : Party G → OutputShares} {v x} (h : Root t ρ K R E v x) (e : ∀ j ∈ K ∪ R, E' j = E j) :
    Root t ρ K R E' v x := by
  let _ := Bad.of (∅ : Finset (Party G))
  have top (y : Output) : through G.point (low K t.f) (E' · y) 0 = through G.point (low K t.f) (E · y) 0 :=
    through_congr' _ (fun j hj => by rw [e j (mem_union_left _ (low_subset _ _ hj))]) 0
  obtain ⟨⟨y, hy, hw⟩, no⟩ := h
  refine ⟨⟨y, fun j hj => ?_, ?_⟩, fun ⟨c, c0, hc⟩ => no ⟨c, c0, fun j hj => ?_⟩⟩
  · dsimp only; rw [top, e j (mem_union_right _ hj)]; exact hy j hj
  · dsimp only; rw [top, top]; exact hw
  · rw [← hc j hj]; dsimp only; rw [e j (mem_union_right _ hj)]
theorem Turn.keeps (h : Turn g z l z' l') {I} (hI : I ∈ l.cm) : I ∈ l'.cm ∧ l'.E I = l.E I := by
  cases h with
  | enter _ _ e u _ gr =>
    rcases gr with rfl | ⟨J, hJ, cm, same, -⟩
    · exact ⟨hI, rfl⟩
    · exact ⟨cm ▸ List.mem_append_left _ hI, (same I fun e => hJ (e ▸ hI)).1⟩
  | _ => exact ⟨hI, rfl⟩
theorem Ledger.Fit.mono {F F' : Finset (Party G)} {I} (h : l.Fit F I) (s : F ⊆ F') (e : l'.E I = l.E I) : l'.Fit F' I :=
  let ⟨c, hc⟩ := h; ⟨c, fun j hj x hx => e ▸ hc j (sdiff_subset_sdiff Subset.rfl s hj) x hx⟩
theorem Turn.fits (h : Turn g z l z' l') (s : z.fallen ⊆ z'.fallen) (f : l.Fits z.fallen) (no : ¬ z.Spoils z') : l'.Fits z'.fallen := by
  have old {I} (hI : I ∈ l.cm) (k : I.1 matches .keygen _) : l'.Fit z'.fallen I := (f I hI k).mono s (h.keeps hI).2
  cases h with
  | enter _ _ e u _ gr =>
    rcases gr with rfl | ⟨J, hJ, cm, same, -, fit, -⟩
    · exact fun I => old
    · intro I hI k
      rcases List.mem_append.1 (cm ▸ hI) with hI | hI
      · exact old hI k
      · obtain rfl := List.mem_singleton.1 hI
        exact (fit k no).mono s rfl
  | _ => exact fun I => old

def spots (G : Setup) : Finset (ℕ × ℕ × ℕ) := range G.maxRuns ×ˢ range G.sets ×ˢ range G.sets
theorem Unrooted.step (hG : G.Fit) (U : Unrooted D l z.fallen z.s) (T : Told l z.fallen z.s) (F' : Front z' l') (T' : Told l' z'.fallen z'.s)
    (w : Went g z z') (h : Turn g z l z' l') (no : ∀ n ∈ spots G, ¬ Hit n.1 (D n.2.1) (D n.2.2) z z') : Unrooted D l' z'.fallen z'.s := by
  intro I hI S key ρ ht i hi i' hi' hF hF' op
  by_cases old : Opened z.s I (S \ D i)
  · obtain ⟨τ₀, h₀, -, sid, -⟩ := id old
    have task : τ₀.2.1.task = I.1 := by
      obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 sid
      rw [← e]
    obtain ⟨⟨J, hJ, sid'⟩, -⟩ := T.tags τ₀ h₀ (by simp [task, ht])
    obtain rfl : I = J := Option.some.inj (sid.symm.trans sid')
    obtain ⟨τ, hτ, lists, v, hv, un⟩ := U I hJ S key ρ ht i hi i' hi' ((inter_subset_inter_right w.fallen).trans hF)
      ((inter_subset_inter_right w.fallen).trans hF') old
    exact ⟨τ, w.tags hτ, lists, v, fun j hj => w.stored (hv j (sdiff_subset_sdiff Subset.rfl w.fallen hj)), (h.keeps hJ).2 ▸ un⟩
  obtain ⟨τ, hτ, lists⟩ := op
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hI
  refine ⟨τ, hτ, lists, fun j => (z'.s.share I.1 j).getD 0, fun j hj => ?_, fun root => ?_⟩
  · obtain ⟨v, hv⟩ := ((T'.sessions.2 n I hn).2 S key ρ ht).2 j hj
    rw [ht]; exact share_mem (mem_sdiff.1 hj).1 hv
  obtain ⟨k, hk, at'⟩ := F'.place hI
  refine no (k, i, i') (by simp [spots, hk, hi, hi']) ⟨I, at', S, key, ρ, ht, hF, old, τ, hτ, lists, root.congr fun j hj => ?_⟩
  refine (F'.outs hG hI ht (mem_sdiff.2 ?_)).1.symm
  rcases mem_union.1 hj with hj | hj <;> rw [mem_sdiff] at hj
  · exact ⟨mem_union_left _ hj.1, fun x => hj.2 (hF (mem_inter.2 ⟨x, hj.1⟩))⟩
  · exact ⟨mem_union_right _ hj.1, fun x => hj.2 (hF' (mem_inter.2 ⟨x, hj.1⟩))⟩
end MoulinMajority.Adaptive.Apart

namespace MoulinMajority.Adaptive
open Classical Finset Common Apart
open scoped ENNReal
set_option exponentiation.threshold 700
theorem splits : Splits := fun G α g A hG => by
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Finset (Party G), Covers D := ⟨_, covers_picked⟩
  refine (flag_le (realHost g) Stand.Spoils (spots G) (fun n => Hit n.1 (D n.2.1) (D n.2.2)) _
    (fun z b b' => b = true ∨ (∃ n ∈ spots G, b' n = true) ∨
      ∃ l, Front z.1 l ∧ Book g l z.1.fallen z.1.s ∧ l.Fits z.1.fallen ∧ Unrooted D l z.1.fallen z.1.s)
    (fun a z b b' i => ?_) (fun x z b b' i r hr => ?_) A (.init, ()) false (fun _ => false)
    (.inr (.inr ⟨_, front_init, book_init, nofun, nofun⟩))).trans ?_
  · split_ifs with h
    · rcases i with rfl | ⟨n, hn, e⟩ | ⟨l, F, B, fits, U⟩
      · cases h.1
      · exact le_trans (by rw [if_pos e]) (single_le_sum (f := fun n => if b' n = true then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) hn)
      · exact absurd h.2.1 (unsplit hG F.tidy.bears hD B.told fits U)
    · exact zero_le
  · rcases i with rfl | ⟨n, hn, e⟩ | ⟨l, F, B, fits, U⟩
    · exact .inl rfl
    · exact .inr (.inl ⟨n, hn, by simp [e]⟩)
    rw [realHost_eq] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    have w := went_of hy
    by_cases sp : z.1.Spoils y.2
    · exact .inl (by simp [sp])
    by_cases hit : ∃ n ∈ spots G, Hit n.1 (D n.2.1) (D n.2.2) z.1 y.2
    · obtain ⟨n, hn, e⟩ := hit
      exact .inr (.inl ⟨n, hn, by simp [e]⟩)
    obtain ⟨l', F', T⟩ := F.step hG w
    have B' := B.turn hG F.tidy.bears T
    exact .inr (.inr ⟨l', F', B', T.fits w.fallen fits sp, U.step hG B.told F' B'.told w T fun n hn e => hit ⟨n, hn, e⟩⟩)
  · refine (sum_le_card_nsmul _ _ _ fun n _ => hit_rare hG n.1 (hD.1 _) (hD.1 _) A).trans_eq ?_
    simp [spots, div_eq_mul_inv, sq]
end MoulinMajority.Adaptive
