import ExactSeeds.Robust.Proof.SumsTotal
import ExactSeeds.Shares.Witness.ControlsPlay
/-! # Tools for the controls on points

A control drops one rule of the parties and shows what the messages then give away, or which false reply passes. The controls read the
definitions of the statement on a fixed view. Corrupt parties run the honest code on their points, so the coordinator holds their messages
too. This file gives the stores of all holders and the sums of their messages and entries, for engines that need not meet the rules. -/
noncomputable section
namespace ExactSeeds.Robust.Witness.Controls
open Classical Finset Function Common Engine Proof
open SeedEngine (Points Sets)
open SeedEngine.Points (Shares)
open RobustTools (Coeffs word wordPoint basis)
open RobustTools.Proof (wordForm wordDecodes entryForm_of)
open Shares (Rg Seat Place Product Wire)
export Shares.Witness (unif_of_shift leaves_bind leaves_all leaves_served Goes)
variable {Γ : Profile} {G : Engine Γ}

/-- The streams plus the streams `δ`. -/
def shift (δ : G.Streams) : G.Streams ≃ G.Streams where
  toFun t := ⟨t.mask + δ.mask, t.blind + δ.blind, t.word + δ.word, t.tally + δ.tally, t.acct + δ.acct, t.veil + δ.veil⟩
  invFun t := ⟨t.mask - δ.mask, t.blind - δ.blind, t.word - δ.word, t.tally - δ.tally, t.acct - δ.acct, t.veil - δ.veil⟩
  left_inv t := by simp
  right_inv t := by simp

/-! ## Stores -/

variable (G) in
/-- The values of all wires, and the points of `C⁺` in each slot. They fix the points of all holders. -/
structure Dealt where (val : (c : Rg) → Wire c → c.V) (named : G.H → G.Wires)
namespace Dealt
variable (d : Dealt G) (t : G.Streams)
/-- The store of a holder. -/
def own (j : G.H) : G.Store := store (wires d.val d.named j) t j
/-- The store of values. A wire, a mask and a blind have one value in all slots, and words vanish. -/
def flat : G.Store where
  wire c w _ := G.up c (d.val c w)
  mask x y _ := ∑ U, y.up (t.mask x U y)
  blind x c i _ := ∑ U, t.blind x c i U
  word := 0
  tally := 0
/-- The one hand of values on an attempt. -/
def hand (s : G.Seen) : G.Hand := (d.flat t).hand s 0
theorem hand_eq (s : G.Seen) (n : G.Sl) : (d.flat t).hand s n = d.hand t s := rfl
/-- The stores of the holders share the store of values. -/
theorem spread : Spread (d.own t) (d.flat t) := spread_store d.val d.named t (fun _ _ _ => rfl) fun _ _ _ => rfl
end Dealt
/-- A member of `C⁺` reads known masks and blinds only. -/
theorem mask_plus (hid known : G.Streams) (w : G.Wires) {l : G.H} (h : l ∈ G.plus.1) :
    (store w (hid.mix known) l).mask = (store w known l).mask ∧ (store w (hid.mix known) l).blind = (store w known l).blind := by
  refine ⟨funext₃ fun tag y s => ?_, funext₂ fun b c => funext₂ fun i s => ?_⟩
  · refine Points.point_congr y.pts (y.slot s) (p := fun U => y.up ((hid.mix known).mask tag U y)) fun U n => ?_
    simp only [Streams.mix, if_neg fun e : U = G.plus => n (e ▸ h)]
  · refine Points.point_congr (G.ptsK c) ((G.slotsK c).a s) (p := (hid.mix known).blind b c i) fun U n => ?_
    simp only [Streams.mix, if_neg fun e : U = G.plus => n (e ▸ h)]
/-- A corrupt party has its store from the named points and the known streams. -/
theorem own_known (hC : G.corrupt ⊆ G.plus.1) (d : Dealt G) (hid known : G.Streams) {l : G.H} (h : l ∈ G.corrupt) :
    d.own (hid.mix known) l = store (d.named l) known l := by
  obtain ⟨a, b⟩ := mask_plus hid known (d.named l) (hC h)
  have no {U : Sets G.H Γ.f} (n : l ∉ U.1) : ¬ G.corrupt ⊆ U.1 := fun s => n (s h)
  rw [Dealt.own, wires_mem _ _ (hC h)]
  unfold store at a b ⊢
  congr 1
  · funext r g c e P σ i
    exact ((wordForm _ _ _ e.pts e.slots _ P σ _ _).2.2 i).2.1 l fun U _ n => if_neg (no n)
  · funext g c P i
    exact ((wordForm _ _ _ _ (G.slotsK c) _ P {0} _ _).2.2 i).2.1 l fun U _ n => if_neg (no n)
/-- It has its points on the masks of accounts from the known streams. -/
theorem cells_known (hid known : G.Streams) {l : G.H} (h : l ∈ G.corrupt) (c : Rg) : cells (hid.mix known) l c = cells known l c := by
  have no {U : Sets G.H Γ.f} (n : l ∉ U.1) : ¬ G.corrupt ⊆ U.1 := fun s => n (s h)
  funext ⟨j, g, i⟩
  rcases i with i | i
  · exact congrArg _ (Points.point_congr _ _ fun U n => if_neg (no n))
  · exact Points.point_congr _ _ fun U n => if_neg (no n)
theorem up_injective (c : Rg) : Injective (G.up c) := by
  cases c
  · exact Injective.of_comp (f := G.embE) (G.embE.comp G.bit).injective
  · exact injective_id
  · exact injective_id

/-! ## Messages and entries -/

section Sums
variable (A : Mat) (t₀ : Vec 6 Fq) (d : Dealt G) (t : G.Streams) (u : G.Sight)
/-- The message of `j` on the view `u`, from its own store. -/
def speech (j : G.H) : G.Packet := u.message A t₀ j (d.own t j)
/-- The sum of the messages of all online parties at an element. -/
def heard {c : Rg} (e : G.Elem c) : e.P := ∑ j ∈ u.O, speech A t₀ d t u j c e
/-- The sum of their entries in the tally on a test. -/
def tallied (x : G.Test) (c : Rg) : G.K c := ∑ j ∈ u.O, u.entry A x j (d.own t j) c
/-- The value of the form of a place, less its mask. -/
def formAt (s : G.Seen) (cubic : Bool) (c : Rg) (x : Place Γ.σ c) : G.P c := Setup.Truth.formOn A s (d.hand t s) cubic c x
variable {A t₀ d t u} {c : Rg}
theorem sum_part_flat (s : G.Seen) (cubic : Bool) (x : Place Γ.σ c) : ∑ n, s.part A (d.flat t) cubic c x n = formAt A d t s cubic c x :=
  Setup.Truth.sum_part A s (d.hand_eq t s) cubic c x
theorem part_flat (s : G.Seen) (cubic : Bool) {x : Place Γ.σ c} (p : Packs c x ∨ c = .long) :
    s.part A (d.flat t) cubic c x (s.home c x) = formAt A d t s cubic c x :=
  (sum_part_home A s (d.flat t) cubic p (fun _ y => y) fun _ => rfl).symm.trans (sum_part_flat s cubic x)
theorem speech_eq {e : G.Elem c} (q : u.Sends t₀ e) (j : G.H) :
    speech A t₀ d t u j c e = u.term A t₀ j (d.own t j) e + u.cover t₀ j (d.own t j) e := if_pos q
/-- The words of an element that is not packed add up to zero. -/
theorem sum_cover : ∀ {e : G.Elem c}, (∀ i, e ≠ .packed i) → ∑ j ∈ u.O, u.cover t₀ j (d.own t j) e = 0 := by
  have z {R : Type} [CommRing R] {π : Points G.H R} (T : SeedEngine.Slots π G.Sl) (r : Sets G.H Γ.f → Coeffs G.H R) :
      ∑ j ∈ u.O, π.weight (T.a 0) u.O j * wordPoint T u.O {0} r j j = 0 := by
    simp only [wordPoint_self]
    exact (wordForm _ _ _ π T _ u.O {0} r r).2.1.1 0 (mem_singleton_self _)
  rintro (i | _ | _ | _ | _) n
  exacts [(n i rfl).elim, z (G.slots c) _, sum_eq_zero fun _ _ => zero_mul _, z (G.slotsK c) _, z (G.slotsK c) _]
/-- The messages of more than `f` online parties at a place of Open add up to the last entry of the left vector. -/
theorem heard_opened {s} (q : u.Sends t₀ (.opened s : G.Elem c)) (l : Γ.f < #u.O) : heard A t₀ d t u (.opened s : G.Elem c) =
    ((u.folding t₀).folded A (d.flat t) c ((u.folding t₀).blocks c).length).X s 0 := by
  simp only [heard, speech_eq q, sum_add_distrib]
  rw [sum_cover fun _ h => (by cases h), add_zero]
  exact (((d.spread t).folded A (u.folding t₀) c _).X s 0).interpolate (Set.subset_univ _) l
/-- The messages of enough online parties at an unpacked bundle add up to its forms. -/
theorem heard_summed {n} (q : u.Sends t₀ (.summed n : G.Elem c)) (l : (if u.full then 3 * Γ.f else 2 * Γ.f) < #u.O) :
    heard A t₀ d t u (.summed n : G.Elem c) =
      ∑ y ∈ u.places t₀ (.summed n), u.factor t₀ y (.summed n) * formAt A d t (u.seen y.1) u.full c y.2 := by
  simp only [heard, speech_eq q, sum_add_distrib]
  rw [sum_cover fun _ h => (by cases h), add_zero]
  refine sum_comm.trans (sum_congr rfl fun y _ => ?_)
  rw [← mul_sum, sum_comm]
  refine congrArg _ ((sum_congr rfl fun s _ => ?_).trans (sum_part_flat (u.seen y.1) u.full y.2))
  exact ((d.spread t).part A _ u.full c y.2 s).interpolate (Set.subset_univ _) l
/-- A bare point is the part of its place at its home. -/
theorem message_bare {a w} (e : u.places t₀ (.bare w : G.Elem .long) = {(a, w)}) (j : G.H) (h : G.Store) :
    u.message A t₀ j h .long (.bare w) = (u.seen a).part A h u.full .long w (u.seen a).slot := by
  refine (if_pos (show (u.places t₀ _).Nonempty from e ▸ singleton_nonempty _)).trans ?_
  show ∑ y ∈ u.places t₀ (.bare w : G.Elem .long), 1 * ∑ s, 1 * (u.seen y.1).part A h u.full .long y.2 s + 0 * _ = _
  rw [e, sum_singleton, zero_mul, add_zero, one_mul]
  exact (sum_part_home A _ h u.full (.inr rfl) (fun _ z => 1 * z) fun _ => mul_zero _).trans (one_mul _)
variable (A t₀ u) in
/-- The forms that a bundle carries in one slot, joined along its coordinates. -/
def joined (h : G.Store) (c : Rg) (n : Fin G.room) (s : G.Sl) : G.P c :=
  ∑ y ∈ u.places t₀ (.packed n : G.Elem c) with u.home c y = s, u.factor t₀ y (.packed n) * (u.seen y.1).part A h u.full c y.2 s
theorem packs_of_mem {n y} (h : y ∈ u.places t₀ (.packed n : G.Elem c)) : u.Holds t₀ y.1 (.plain c y.2) ∧ Packs c y.2 :=
  (mem_filter.1 (mem_filter.1 h).1).2
theorem shares_joined (n s) : Sh (G.pts c) ((G.slots c).a s) (2 * Γ.f) (fun j => joined A t₀ u (d.own t j) c n s)
    (joined A t₀ u (d.flat t) c n s) :=
  Shares.sum _ fun _ hy => ((d.spread t).part_packs A _ u.full (packs_of_mem (mem_filter.1 hy).1).2 _).const_mul _
/-- The message at a bundle whose slots hold the homes of its places: the joined forms over its slots, and the word. -/
theorem speech_packed {n} (q : u.Sends t₀ (.packed n : G.Elem c))
    (homes : ∀ y ∈ u.places t₀ (.packed n : G.Elem c), u.home c y ∈ u.zone t₀ (.packed n : G.Elem c)) (j : G.H) :
    speech A t₀ d t u j c (.packed n) = ∑ s ∈ u.zone t₀ (.packed n : G.Elem c),
      basis (G.slots c) (u.zone t₀ (.packed n : G.Elem c)) s ((G.pts c).x j) * joined A t₀ u (d.own t j) c n s +
      word (G.slots c) u.O (u.zone t₀ (.packed n : G.Elem c)) (t.word (u.round + 1 : ℕ) u.g c (.packed n)) j := by
  rw [speech_eq q, ← wordPoint_self]
  refine congrArg₂ (· + ·) ((sum_fiberwise_of_maps_to homes _).symm.trans (sum_congr rfl fun s _ => ?_)) (one_mul _)
  rw [joined, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨hb, rfl⟩ := mem_filter.1 hy
  rw [mul_left_comm]
  exact congrArg _ (sum_part_home A _ _ u.full (.inl (packs_of_mem hb).2) (fun s z => u.weight t₀ j s (.packed n : G.Elem c) * z)
    fun _ => mul_zero _)
theorem entry_eq (x : G.Test) (j : G.H) : u.entry A x j (d.own t j) c = if x.Uses c then RobustTools.entry (G.slotsK c) 0 u.O
    (t.blind ((x.seen 0).tag, x.use) c) (x.tested A (d.own t j) u.last c) (t.tally u.g c) j else 0 := by
  unfold RobustTools.entry
  rw [← wordPoint_self]
  rfl
/-- If the tested wires have degree `k` and more than `f + k` parties are online, the entries add up to blinds times tested values. -/
theorem tallied_eq {x : G.Test} {k : ℕ} (l : Γ.f + k < #u.O) (h : ∀ i s, Sh (G.ptsK c) ((G.slotsK c).a s) k
    (fun j => x.tested A (d.own t j) u.last c i s) (x.tested A (d.flat t) u.last c i s)) : tallied A d t u x c =
    if x.Uses c then ∑ i, (∑ U, t.blind ((x.seen 0).tag, x.use) c i U) * ∑ s, x.tested A (d.flat t) u.last c i s else 0 := by
  simp only [tallied, entry_eq]
  split_ifs
  · exact ((entryForm_of wordForm _ _ _ _ _ (G.slotsK c) _ _ 0 G.corrupt u.O G.plus ∅ _ _ _ _).2 l fun i s => (h i s).of_univ _).2
  · exact sum_const_zero
end Sums
end ExactSeeds.Robust.Witness.Controls
