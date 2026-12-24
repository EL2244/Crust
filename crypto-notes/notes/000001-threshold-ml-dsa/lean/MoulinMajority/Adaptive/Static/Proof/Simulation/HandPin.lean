-- Counterpart under static corruption: `MoulinMajority.Proof.Simulation.HandPin`.
import MoulinMajority.Adaptive.Static.Proof.KeyConsistency.AboveSpec
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandFacts
import MoulinMajority.Adaptive.Static.Proof.Simulation.HandRoots
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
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
  no : C.no = x.2.1.runNo
  reached : s.Reached C x.1 d
  two : 2 ≤ C.at d
  plain : ¬ C.t matches .batch ..
  how : ((∃ ρ, C.t = .keygen ρ) ∧ C.T27 g ∧ x.2.1 = C.made g ∧ x.2.2 = keyStored (C.rep d 1).sum (C.E x.1)) ∨
    ∃ S k ρ, C.t = .reshare S k ρ ∧ 3 ≤ C.at d ∧ x.2.1 = C.moved k ρ ∧ x.2.2 = handShare (C.rep d 1).sum (C.E x.1)
theorem wrote {cs} (T : s.Tidy g cs) {x} (hx : x ∈ s.stored) : ∃ C ∈ cs, ∃ d, Wrote g s C x d := by
  obtain ⟨a, -, C, hC, d, share, -, -, r, st, e⟩ := T.recs x hx
  refine ⟨C, List.mem_of_getElem? hC, d, ?_⟩
  rcases store_of st with ⟨⟨ρ, m⟩, n, h, k, rfl⟩ | ⟨S, k, ρ, m, n, k', rfl⟩
  · exact ⟨by rw [k]; rfl, r, by omega, by simp [m], .inl ⟨⟨ρ, m⟩, h, k, e⟩⟩
  · exact ⟨by rw [k']; rfl, r, by omega, by simp [m], .inr ⟨S, k, ρ, m, n.ge, k', e⟩⟩
theorem wrote_same (hG : G.Ok) {cs} (T : s.Tidy g cs) {C : Crowd G} (hC : C ∈ cs) {x y d} (h : Wrote g s C x d) (hy : y ∈ s.stored)
    (e : y.2.1 = x.2.1) : ∃ d', Wrote g s C y d' ∧ C.rep d' 1 = C.rep d 1 := by
  obtain ⟨C', hC', d', h'⟩ := wrote T hy
  obtain rfl : C' = C := Option.some.inj ((crowd_index T hC').symm.trans (by rw [h'.no, e, ← h.no]; exact crowd_index T hC))
  exact ⟨d', h', sum_eq hG T hC h.plain h'.reached h'.two h.reached h.two⟩
theorem made_self {C : Crowd G} (m : ∃ ρ, C.t = .keygen ρ) (h : C.T27 g) : C.Made g (C.made g) := ⟨m, rfl, h, rfl, rfl, rfl⟩
theorem made_moved {C C₀ : Crowd G} {S k ρ} (m : C.t = .reshare S k ρ) (ok : C.t.Ok) (h : C₀.Made g k) : C₀.Made g (C.moved k ρ) :=
  ⟨h.make, h.of, h.lives, h.rho, h.T, Eq.trans (by rw [m] at ok; exact ok.2.2.2.2.1) h.cls⟩
theorem make_old {t : Task G} (m : ∃ ρ, t = .keygen ρ) : t.parties = G.members t.committee ∧ t.receivers = ∅ := by obtain ⟨ρ, rfl⟩ := m; exact ⟨rfl, rfl⟩
theorem key_curve (hG : G.Ok) (W : Well w g s ds) {C : Crowd G} (hC : C ∈ w.crowds ds) (m : ∃ ρ, C.t = .keygen ρ) (r : Vals) :
    ∃ c : ℕ → Vals, c 0 = keyStored r C.tot ∧ ∀ j ∈ C.t.parties \ G.corrupt, keyStored r (C.E j) = curve C.t.f c (G.point j) := by
  obtain ⟨c, hc⟩ := W.fit C hC (by obtain ⟨ρ, m⟩ := m; simp [m])
  let L : Vals × Vals →ₗ[Twin] Vals := cutL (2944, 1280) ∘ₗ
    { toFun := fun p k => ((p.1 k).1, (p.2 k).2), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have split (o : OutputShares) : keyStored r o = L (o .key, o .tieMask) + keyStored r 0 := by
    funext k
    refine Prod.ext ?_ ?_
    · show (if k < 2944 then _ else _) = (if k < 2944 then _ else _) + (if k < 2944 then _ else _ : Moulin.Fp)
      split_ifs <;> simp
    · show (if k < 1280 then _ else _) = (if k < 1280 then _ else _) + (if k < 1280 then _ else _ : Fq)
      split_ifs <;> simp [add_assoc]
  have ok := (crowd_facts W.tidy hC).1
  refine ⟨fun k => L (c k .key, c k .tieMask) + if k = 0 then keyStored r 0 else 0, ?_, fun j hj => ?_⟩
  · rw [split C.tot, Crowd.tot, total_curve hG ok fun j hj => hc j hj .key nofun nofun,
      total_curve hG ok fun j hj => hc j hj .tieMask nofun nofun]; rfl
  · rw [curve_add_const, ← map_curve', split, hc j hj .key nofun nofun, hc j hj .tieMask nofun nofun]
    congr 2
    simp only [curve, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, and_self]
theorem tot_key (hG : G.Ok) (W : Well w g s ds) {C : Crowd G} (hC : C ∈ w.crowds ds) {S key}
    (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) {v} (h : s.Agrees key v) : C.tot .key = v := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨-, home, held⟩ := holds_key W hC ht
  have ok := (crowd_facts W.tidy hC).1
  refine total_curve hG ok fun j hj => ?_
  rw [Task.f, home]
  exact hc j (mem_sdiff.2 ⟨home ▸ old_subset ok (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩) _ (held j hj)
theorem anchor (hG : G.Ok) (W : Well w g s ds) (n : ℕ) : ∀ C ∈ w.crowds ds, C.no = n → ∀ S key,
    ((∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) → ∃ C₀ ∈ w.crowds ds, C₀.Made g key ∧ ∃ r, ∃ K ⊆ C₀.t.parties \ G.corrupt,
      C₀.t.f + 1 ≤ #K ∧ ∀ j ∈ K, (j, C₀.made g, keyStored r (C₀.E j)) ∈ s.stored := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hC hn S key ht
  obtain ⟨lt, home, held⟩ := holds_key W hC ht
  have ok := (crowd_facts W.tidy hC).1
  obtain ⟨i, hi⟩ := honest_nonempty hG ok
  obtain ⟨C', hC', d, h⟩ := wrote W.tidy (held i hi)
  rcases h.how with ⟨m, t27, k, -⟩ | ⟨S', k, ρ, m, -, e, -⟩
  · change key = _ at k
    have home' : C.t.committee = C'.t.committee := by rw [home, k]; rfl
    refine ⟨C', hC', k ▸ made_self m t27, (C'.rep d 1).sum, C.t.parties \ G.corrupt, sdiff_subset_sdiff ?_ Subset.rfl, ?_, fun j hj => ?_⟩
    · rw [(make_old m).1, ← home']; exact old_subset ok
    · rw [Task.f, ← home']; exact honest_old hG ok
    · obtain ⟨d', h', e⟩ := wrote_same hG W.tidy hC' h (held j hj) rfl
      rcases h'.how with ⟨-, -, -, sh⟩ | ⟨_, _, _, m', -⟩
      · rw [← k, ← e, ← sh]; exact held j hj
      · obtain ⟨_, m⟩ := m; cases m.symm.trans m'
  · obtain ⟨C₀, h₀, made, rest⟩ := ih _ (hn ▸ h.no ▸ lt) C' hC' rfl S' k (.inr ⟨ρ, m⟩)
    change key = _ at e
    exact ⟨C₀, h₀, e ▸ made_moved m (crowd_facts W.tidy hC').1 made, rest⟩
end Hand
open MoulinMajority.Adaptive.Hand

theorem pin_rec (hG : G.Ok) (W : Well w g s ds) {x} (hx : x ∈ s.stored) :
    x.1 ∈ G.members x.2.1.committee \ G.corrupt ∧ ∃ C₀ ∈ w.crowds ds, C₀.Made g x.2.1 := by
  obtain ⟨C, hC, d, h⟩ := wrote W.tidy hx
  have seat := mem_sdiff.1 h.reached.seat
  rcases h.how with ⟨m, t27, k, -⟩ | ⟨S, k, ρ, m, n, e, -⟩
  · refine ⟨mem_sdiff.2 ⟨?_, seat.2⟩, C, hC, k ▸ made_self m t27⟩
    have := seat.1
    rw [(make_old m).2, union_empty, (make_old m).1] at this
    rw [k]; exact this
  · obtain ⟨C₀, h₀, made, -⟩ := anchor hG W _ C hC rfl S k (.inr ⟨ρ, m⟩)
    refine ⟨mem_sdiff.2 ⟨?_, seat.2⟩, C₀, h₀, e ▸ made_moved m (crowd_facts W.tidy hC).1 made⟩
    have := (h.reached.rows S k ρ m n).1
    rw [m] at this
    rw [e]; exact this
theorem pin (hG : G.Ok) (W : Well w g s ds) (hs : ¬ s.Split) {C : Crowd G} (hC : C ∈ w.crowds ds) {S key}
    (ht : (∃ K, C.t = .batch S key K) ∨ ∃ ρ, C.t = .reshare S key ρ) :
    ∃ C₀ ∈ w.crowds ds, C₀.Made g key ∧ ∀ k < 2944, (C.tot .key k).1 = (C₀.tot .key k).1 := by
  obtain ⟨C₀, h₀, made, r, K, hK, card, held₀⟩ := anchor hG W _ C hC rfl S key ht
  refine ⟨C₀, h₀, made, fun k hk => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, ∀ x ∈ s.stored, x.2.1.keyNo = key.keyNo → s.Agrees x.2.1 v := not_not.1 fun h => hs ⟨_, h⟩
  obtain ⟨i, hi⟩ := honest_nonempty hG (crowd_facts W.tidy hC).1
  rw [tot_key hG W hC ht (hv _ ((holds_key W hC ht).2.2 i hi) rfl)]
  obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt card)
  obtain ⟨c, rfl, hc⟩ := hv _ (held₀ j hj) made.of
  obtain ⟨c', e, hc'⟩ := key_curve hG W h₀ made.make r
  have hon : K ⊆ G.members C₀.t.committee \ G.corrupt := (make_old made.make).1 ▸ hK
  rw [curve_unique ((point_injOn hG C₀.t.committee).mono fun a ha => (mem_sdiff.1 (hon ha)).1) (fun a _ => (point_le hG a).2) card
    (fun a ha => (hc a (hon ha) _ (held₀ a ha)).symm.trans (hc' a (hK ha))) 0 (Nat.zero_le _), e]
  exact if_pos hk
end MoulinMajority.Adaptive
