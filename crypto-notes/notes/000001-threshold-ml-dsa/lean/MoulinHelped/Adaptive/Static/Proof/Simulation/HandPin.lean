-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.HandPin`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTag
import MoulinHelped.Adaptive.Static.Proof.KeyConsistency.AboveSpec
import MoulinHelped.Adaptive.Static.Proof.Simulation.HandFacts
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)}

def Crowd.Lives (g : Oracles) (C : Crowd G) : Prop := let y := keyMore (C.W g) C.tot
  (y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (C.Tz g c).1.val < 2 ^ 20 * q
structure Crowd.Made (g : Oracles) (C : Crowd G) (key : KeyInfo) : Prop where
  make : ∃ ρ, C.t = .keygen ρ
  of : C.of = key.keyNo
  lives : C.Lives g
  rho : key.rho = rhoOf C.ω
  T : key.t = reduced fun c => (C.Tz g c).1
  cls : G.params key.committee = G.params C.t.committee

namespace Hand
structure Wrote (g : Oracles) (s : State G) (C : Crowd G) (x : Party G × KeyInfo × Vals) (d : Transcript G) : Prop where
  reached : s.Reached C x.1 d
  plain : ¬ C.t matches .batch ..
  last : C.at d = C.lag 6
  passed : wide (C.z d) = 0
  key : x.2.1 = C.writes g
  share : x.2.2 = C.record d (C.E x.1)
variable {C : Crowd G} {x : Party G × KeyInfo × Vals} {d : Transcript G}
theorem Wrote.no (h : Wrote g s C x d) : C.no = x.2.1.runNo := by rw [h.key]; unfold Crowd.writes; split <;> rfl
theorem Wrote.of (h : Wrote g s C x d) : C.keyNo = x.2.1.keyNo := by rw [h.key]; unfold Crowd.writes Crowd.keyNo; cases C.t <;> rfl
theorem Wrote.two (h : Wrote g s C x d) : 2 ≤ C.at d := h.last ▸ le_trans (by decide) (lag_bounds 6).1
theorem Wrote.tester (h : Wrote g s C x d) : x.1 ∈ C.t.testers \ G.corrupt := mem_sdiff.2
  ⟨(h.reached.rows 2 (by decide) h.plain (by rw [h.last, lag_succ (k := 5) (by decide)]; exact Nat.lt_succ_of_le ((lag_bounds 2).2 5 (by decide)))).1,
    (mem_sdiff.1 h.reached.seat).2⟩
theorem wrote {cs} (T : s.Tidy g cs) {x} (hx : x ∈ s.stored) : ∃ C ∈ cs, ∃ d, Wrote g s C x d := by
  obtain ⟨a, -, C, hC, d, share, -, -, r, st, e⟩ := T.recs x hx
  obtain ⟨h1, h2, h3, h4, rfl⟩ := store_of st
  exact ⟨C, List.mem_of_getElem? hC, d, r, h1, h2, h3, h4, e⟩
theorem wrote_same (hG : G.Ok) {cs} (T : s.Tidy g cs) (hC : C ∈ cs) {y} (h : Wrote g s C x d) (hy : y ∈ s.stored)
    (e : y.2.1.runNo = x.2.1.runNo) : ∃ d', Wrote g s C y d' ∧ C.rep d' 1 = C.rep d 1 := by
  obtain ⟨C', hC', d', h'⟩ := wrote T hy
  obtain rfl : C' = C := Option.some.inj ((crowd_index T hC').symm.trans (by rw [h'.no, e, ← h.no]; exact crowd_index T hC))
  exact ⟨d', h', sum_eq hG T hC h.plain h'.reached h'.two h.reached h.two⟩
theorem begun (hG : G.Ok) {cs} (T : s.Tidy g cs) (hC : C ∈ cs) (hb : ¬ C.t matches .batch ..) {i} (r : s.Reached C i d) (h : C.lag 2 < C.at d) :
    ∃ j, C.Begins g j (d.upto (C.len + C.lag 2)) := by
  have ok := (crowd_facts T hC).1
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt (honest_testers hG ok hb))
  obtain ⟨τ, hτ, rfl, e⟩ := r.vouched _ h j (echo_lag ok hb (k := 2) (by decide) ▸ hj)
  obtain ⟨a, -, C', hC', -, -, reach, ⟨f, k, hf, -⟩, -⟩ := T.tags τ hτ
  obtain rfl := crowd_unique T hC (List.mem_of_getElem? hC') (e ▸ r.under.upto _) reach.under
  have n : C.at τ.2.1 = C.lag 2 := e ▸ Crowd.at_upto h.le
  refine ⟨τ.1, e ▸ ?_⟩
  have D := C.does g τ.1 τ.2.1
  generalize (C.flow g τ.1 τ.2.1).asks g = l at D
  rw [hf] at D
  have lag (k : ℕ) (hk : 2 ≤ k) (e : C.at τ.2.1 = C.lag k) : k = 2 := by
    rw [n] at e; unfold Crowd.lag at e; split at e <;> omega
  have two : ∀ ρ, C.t = .keygen ρ → C.at τ.2.1 = 4 := fun ρ m => by rw [n, Crowd.lag, m]
  have one : ∀ S k ρ, C.t = .reshare S k ρ → C.at τ.2.1 = 1 := fun S k ρ m => by rw [n, Crowd.lag, m]
  generalize e' : PartySteps.send f k = p at D
  cases D with
  | tag _ hk hn b => exact b (lag _ (mem_Icc.1 hk).1 hn)
  | store _ hn => exact absurd (lag 6 (by decide) hn) (by decide)
  | key0 m h | key1 m h | key2 m h | key3 m h => have := two _ m; omega
  | hand0 m h => have := one _ _ _ m; omega
  | report | fail | load2 => cases e'
  | load0 m | load1 m | wave3 m | wave4 m | wave5 m | wave6 m | wave7 m | wave8 m => exact absurd (by rw [m]) hb
theorem made_self (m : ∃ ρ, C.t = .keygen ρ) (h : C.T27 g) : C.Made g (C.made g) := ⟨m, rfl, h, rfl, rfl, rfl⟩
theorem made_moved {C₀ : Crowd G} {S k ρ} (m : C.t = .reshare S k ρ) (ok : C.t.Ok) (h : C₀.Made g k) : C₀.Made g (C.moved k ρ) :=
  ⟨h.make, h.of, h.lives, h.rho, h.T, Eq.trans (by rw [m] at ok; exact ok.2.2.2.2.1) h.cls⟩
theorem anchor (hG : G.Ok) (W : Well w g s ds) (n : ℕ) : ∀ x ∈ s.stored, x.2.1.runNo = n → x.2.1.committee = G.committee x.1 ∧
    ∃ C₀ ∈ w.crowds ds, C₀.Made g x.2.1 ∧ ∃ y ∈ s.stored, ∃ d, Wrote g s C₀ y d := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x hx hn
  obtain ⟨C, hC, d, h⟩ := wrote W.tidy hx
  have ok := (crowd_facts W.tidy hC).1
  have seat := (mem_sdiff.1 h.tester).1
  rw [← stores_eq ok] at seat
  have key := h.key
  unfold Crowd.stores at seat; unfold Crowd.writes at key
  rcases m : C.t with ρ | _ | ⟨S, k, ρ⟩ <;> rw [m] at seat key
  · obtain ⟨j, b⟩ := begun hG W.tidy hC h.plain h.reached (by rw [h.last, Crowd.lag, Crowd.lag, m]; exact (by decide : 4 < 8))
    rw [Crowd.Begins, m] at b
    exact ⟨by rw [key]; show C.t.committee = _; rw [m]; exact (mem_filter.1 seat).2.symm, C, hC, key ▸ made_self ⟨ρ, m⟩ b.1, x, hx, d, h⟩
  · exact absurd (by rw [m]) h.plain
  · obtain ⟨lt, -, held⟩ := holds_key W hC (.inr ⟨ρ, m⟩)
    obtain ⟨i, hi⟩ := honest_nonempty hG ok
    obtain ⟨y, hy, -⟩ := held i hi
    obtain ⟨-, C₀, h₀, made, rest⟩ := ih _ (hn ▸ h.no ▸ lt) _ hy rfl
    exact ⟨by rw [key]; exact (mem_filter.1 seat).2.symm, C₀, h₀, key ▸ made_moved m ok made, rest⟩
theorem run_of {cs} (T : s.Tidy g cs) (hC : C ∈ cs) (hb : ¬ C.t matches .batch ..) {i j} (r : s.Reached C i d) (h2 : 2 ≤ C.at d)
    (hj : j ∈ C.t.testers \ G.corrupt) : ∃ b ∈ s.runs, b.own.1 = C.no ∧ b.party = j := by
  obtain ⟨τ, hτ, rfl, e⟩ := r.vouched 1 h2 j (echo_one (crowd_facts T hC).1 hb ▸ hj)
  obtain ⟨-, -, b, hb, no, seat, -⟩ := tag_under T hC hτ (e ▸ r.under.upto 1)
  exact ⟨b, hb, no, seat⟩
theorem own_of {cs} (T : s.Tidy g cs) (hC : C ∈ cs) (hb : ¬ C.t matches .batch ..) {b : OnlineRun G} (h : b ∈ s.runs) (no : b.own.1 = C.no) :
    b.transcript.task = C.t ∧ b.party ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt ∧ ∀ y ≠ Output.wideMask, b.own.2 y = C.E b.party y := by
  obtain ⟨C', hC', F⟩ := T.runs b h
  obtain rfl : C' = C := Option.some.inj ((no ▸ hC' :).symm.trans (crowd_index T hC))
  obtain ⟨u, hu⟩ := F.own
  refine ⟨F.under.1.t, F.under.2.1, fun y hy => ?_⟩
  rw [hu, Crowd.owns, if_neg, Pi.add_apply, Pi.single_eq_of_ne hy, add_zero]
  rintro (h | ⟨p, h⟩)
  · exact hb h.1
  · obtain ⟨-, -, -, _, _, _, e, -⟩ := F.kept p h
    exact hb (by rw [e])
theorem record_make {ρ} (m : C.t = .keygen ρ) : C.record d = keyTagged (C.rep d 1).sum := by rw [Crowd.record, m]
theorem record_hand {S k ρ} (m : C.t = .reshare S k ρ) : C.record d = handShare (C.rep d 1).sum := by rw [Crowd.record, m]
theorem held_congr {o o' : OutputShares} (h : ∀ y ≠ Output.wideMask, o y = o' y) : keyWithMasks o = keyWithMasks o' := by
  rw [keyWithMasks, keyWithMasks, h .key nofun, h .tieMask nofun, h .macKeys nofun]
theorem cut_moved (r : Vals) (o o' : OutputShares) :
    cut (2944, 1280) (keyTagged r o - keyWithMasks o + keyWithMasks o') = cut (2944, 1280) (keyTagged r o') := by
  rw [← cutL_apply, map_add, map_sub, cutL_apply, cutL_apply, cutL_apply, cut_keyTagged, cut_keyTagged, keyWithMasks, keyWithMasks, cut_cat, cut_cat]
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [cut, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub] <;>
    split_ifs <;> ring
end Hand
open MoulinHelped.Adaptive.Hand

theorem pin_rec (hG : G.Ok) (W : Well w g s ds) {x} (hx : x ∈ s.stored) :
    x.1 ∈ G.members x.2.1.committee \ G.corrupt ∧ ∃ C₀ ∈ w.crowds ds, C₀.Made g x.2.1 := by
  obtain ⟨C, hC, d, h⟩ := wrote W.tidy hx
  obtain ⟨home, C₀, h₀, made, -⟩ := anchor hG W _ x hx rfl
  exact ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, home.symm⟩, (mem_sdiff.1 h.tester).2⟩, C₀, h₀, made⟩
theorem pin (hG : G.Ok) (W : Well w g s ds) (hs : ¬ s.SplitShares) {C : Crowd G} (hC : C ∈ w.crowds ds) {S key K}
    (ht : C.t = .batch S key K) : ∃ C₀ ∈ w.crowds ds, C₀.Made g key ∧ ∀ k < 2944, (C.tot .key k).1 = (C₀.tot .key k).1 := by
  have ok := (crowd_facts W.tidy hC).1
  obtain ⟨-, home, held⟩ := holds_key W hC (.inl ⟨K, ht⟩)
  obtain ⟨i, hi⟩ := honest_nonempty hG ok
  obtain ⟨x, hx, -⟩ := held i hi
  obtain ⟨-, C₀, h₀, made, y, hy, d, h⟩ := anchor hG W _ _ hx rfl
  refine ⟨C₀, h₀, made, fun k hk => ?_⟩
  obtain ⟨u, an, ag⟩ : ∃ u, s.Anchored key.keyNo u ∧ ∀ x ∈ s.stored, x.2.1.keyNo = key.keyNo → s.SharesAgree x.2.1 u :=
    not_not.1 fun c => hs ⟨_, c⟩
  obtain ⟨c, c0, hc⟩ := ag _ hx rfl
  have e : C.tot .key = u := c0 ▸ total_curve hG ok (by rw [ht]; rfl) fun j hj => by
    obtain ⟨z, hz, e⟩ := held j hj
    rw [e, if_pos (by rw [ht]), Task.f, home]
    exact hc j (mem_sdiff.2 ⟨home ▸ old_subset ok (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) z hz
  obtain ⟨ρ, m⟩ := made.make
  have ok₀ := (crowd_facts W.tidy h₀).1
  have new : C₀.t.receivers = ∅ := by rw [m]; rfl
  have test : C₀.t.testers = C₀.t.parties := if_pos new
  obtain ⟨a, ha, na, sa⟩ := run_of W.tidy h₀ h.plain h.reached h.two h.tester
  obtain ⟨ta, -, oa⟩ := own_of W.tidy h₀ h.plain ha na
  have of : y.2.1.keyNo = key.keyNo := by rw [← h.of, Crowd.keyNo, m]; exact made.of
  have hy' : y.2.1.committee = C₀.t.committee := by rw [h.key, Crowd.writes, m]; show C₀.t.committee = _; rw [m]
  obtain ⟨c', c0', hc'⟩ := an y hy of a ha (na.trans h.no) sa (by rw [ta, m])
  have tot := total_curve hG ok₀ new (y := .key) (c := c')
    (v := fun j _ => cut (2944, 1280) (keyTagged (C₀.rep d 1).sum (C₀.E j))) fun j hj => by
      obtain ⟨b, hb, nb, rfl⟩ := run_of W.tidy h₀ h.plain h.reached h.two (test ▸ hj)
      have := hc' b hb (nb.trans h.no) (by rw [(own_of W.tidy h₀ h.plain hb nb).1, m])
      rwa [h.share, record_make m, held_congr oa, held_congr (own_of W.tidy h₀ h.plain hb nb).2.2, sa, cut_moved, hy'] at this
  rw [e, ← c0', ← tot, Crowd.tot, total_apply, total_apply, through, through, Finset.sum_apply, Finset.sum_apply, Prod.fst_sum, Prod.fst_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cut_keyTagged]
  exact congrArg (_ * ·) (if_pos hk)
end MoulinHelped.Adaptive
