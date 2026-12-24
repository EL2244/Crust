import Freshet.Dealing.Witness.Opened
/-! # The bound for opened sessions: a control

With `2^128` names and key lots that are 0, a forger that opens one session wins for sure, and the reduction for the first key that is made carries the win to
the core. So the sum over `K m` keys has content where `m` is far below `U`, and it cannot be taken over fewer keys. -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function Count

/-- The setting `known` with `2^128` names. -/
def named : Setting := { design (2 ^ 128) 1 [] (fun _ => 0) with
  share := .pure 0, Γ := preimage
  shape := fun a => if a.val < keyLots 1 then fun _ => 0 else RangeKeys.Sampler.shapeOf row8.y1 row8.y2 }
/-- **One opened session among `2^128` names.** Under each name, the forger for a known key sends requests in this session alone, wins for sure with no forged identity
key, and `toNth 0` wins the core but for `2^-170`. The coordinator of an honest run opens one session too, in each setting. -/
def OneOpened : Prop := (named.Fit ∧ named.U = 2 ^ 128 ∧ ∀ κ, ∃ π k M who bad, let 𝒜 : Adversary named := knownForger κ π k M who bad
    (∀ i, NamesAtMost Move.session 1 (𝒜 i) ∅) ∧ chance 𝒜 Ending.Forged = 1 ∧ forged 𝒜 = 0 ∧
      1 - 1 / 2 ^ 170 ≤ Core.chance named.views.S Core.consentAnswer (Views.toNth 0 (toViews 𝒜))) ∧
  ∀ (G : Setting) κ π entries v M who bad i, NamesAtMost Move.session 1 (coordinator (G := G) κ π entries v M who bad i) ∅
/-- **The count that makes a forgery.** An output that passes is a forgery exactly if its honest finalize votes and twice `f` stay under `N`. -/
def AtThreshold : Prop := ∀ (G : Setting) (e : Ending G), e.ok → (e.Forged ↔ #(e.s.finalizers e.a e.F.pk e.F.M) + 2 * G.f < G.N)

theorem atThreshold : AtThreshold := fun _ _ h => ⟨fun c => by have := c.2; omega, fun c => ⟨h, by omega⟩⟩
variable {G : Setting} {κ : Fin G.U}
theorem askAll_s (x : Ask G) : (askAll κ x).Calls (stray Move.session {κ}) 0 :=
  calls0_each fun _ => Prog.Calls.call_zero (stray_mem (name := Move.session) (i := κ) rfl (mem_singleton_self κ)) 0
theorem oracle_s (z : Point G) (d : z.Ans) : (oracle z d).Calls (stray Move.session {κ}) 0 :=
  (Prog.Calls.call_zero (stray_none rfl) 0).map
theorem hashH_s (x : Bytes) : (hashH x : Code G Out).Calls (stray Move.session {κ}) 0 := oracle_s ..
theorem prepare_s (π₀ : Plan G) (entries : Entries G) : (prepare κ π₀ entries).Calls (stray Move.session {κ}) 0 := by
  unfold prepare tellAll
  repeat' first
    | exact Prog.Calls.pure _ _ | exact askAll_s _ | exact oracle_s ..
    | apply calls0_map | apply calls0_each | apply calls0_bind | intro _
theorem vouches_s (k : Fin G.K) (m : Bytes) (bad : G.Γ.Sig) : (vouches κ k m bad).Calls (stray Move.session {κ}) 0 :=
  calls0_bind (askAll_s _).map fun _ => calls0_bind (calls0_each fun _ => Prog.Calls.call_zero (stray_none rfl) 0) fun _ => trivial
theorem one_of {α : Type} {p : Code G α} (h : p.Calls (stray Move.session {κ}) 0) : NamesAtMost Move.session 1 p ∅ := by
  have := NamesAtMost.inside (m := 1) (f := fun b => pure b) (card_singleton κ).le h (fun _ _ _ => trivial) ∅ (empty_subset _)
  rwa [bind_pure] at this
theorem known_one (π k M who bad i) : NamesAtMost Move.session 1 (knownForger κ π k M who bad i) ∅ :=
  one_of (calls0_bind (prepare_s ..) fun _ => calls0_bind (calls0_bind (Prog.Calls.digest (k := 0) hashH_s _ _) fun _ =>
    calls0_bind (hashH_s _) fun _ => trivial) fun _ => calls0_bind (vouches_s ..) fun _ => trivial)
theorem coordinator_one (π entries v M who bad i) : NamesAtMost Move.session 1 (coordinator κ π entries v M who bad i) ∅ := by
  refine one_of (calls0_bind (prepare_s ..) fun _ => calls0_bind ?_ fun _ => calls0_bind ?_ fun _ => calls0_bind (vouches_s ..) fun _ => trivial)
  · exact calls0_bind (askAll_s _) fun _ => calls0_bind (askAll_s _) fun _ => trivial
  · refine calls0_bind (oracle_s ..) fun _ => calls0_bind (oracle_s ..) fun _ => calls0_bind (Prog.Calls.digest (k := 0) hashH_s _ _) fun _ =>
      calls0_bind (Prog.Calls.challengeOf (k := 0) hashH_s _ _) fun _ => calls0_bind (calls0_each fun j => ?_) fun _ => trivial
    exact oracle_s (.g (.pad _ j _)) _

theorem named_valid : named.Valid := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, -, a11⟩ :=
    design_valid (U := 2 ^ 128) (K := 1) (pre := []) (first := fun _ => 0) le_rfl
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, known_valid.2.2.2.2.2.2.2.2.2.1, a11⟩
theorem named_fit : named.Fit := by
  obtain ⟨-, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩ := (joined_fit (2 ^ 128) 1 [] (fun _ => 0) le_rfl).1
  exact ⟨named_valid, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, c, d⟩
theorem oneOpened : OneOpened := by
  refine ⟨⟨named_fit, rfl, fun κ => ?_⟩, fun G κ π entries v M who bad i => coordinator_one π entries v M who bad i⟩
  obtain ⟨π, ho, -⟩ := outline_of named named_valid (show 1 ≤ keyLots 1 by decide) (show 1 ≤ keptLots 1 by decide)
    (show keyLots 1 + keptLots 1 ≤ keyLots 1 + keptLots 1 + 48 by omega)
  let k : Fin named.K := ⟨0, Nat.one_pos⟩
  let who : Fin named.D ↪ Party named := knownWho
  have c1 : ∀ i, (knownForger κ π k M0 who none i).Calls Move.isHash 14 := known_hash κ π k M0 who none
  have c2 : ∀ i, (knownForger κ π k M0 who none i).Calls (fun x => !Move.isHash x) 825 := known_other κ π k M0 who none
  have hw : chance (knownForger κ π k M0 who none) Ending.Forged = 1 := sure_of fun g e h =>
    (known_wins named_valid rfl ho k (known_covers ⟨0, Nat.one_pos⟩ k) preimage_correct g h).resolve_right fun c => c.2 preimage_answers
  have hf := known_forged (κ := κ) (M := M0) (who := who) (bad := none) named_valid rfl ho k known_lists preimage_rejects
  refine ⟨π, k, M0, who, none, known_one π k M0 who none, hw, hf, ?_⟩
  have h := Joint.simulates named named_fit _ 14 825 c1 c2
  obtain ⟨-, cG, cV⟩ := counts named 1 known_calls _ 14 825 c1 c2
  have r := (Views.reducesMade named.views _ _ _ _ _ named_fit.2.1 (toViews_names _ (known_one π k M0 who none)) cG cV (toViews_entries _ c1 c2)).1
  rw [hw, hf] at h
  rw [show named.K * 1 = 1 from rfl, sum_range_one] at r
  have hp : named.perMove = 15149673 := known_perMove
  have d := Figures.deal_names (G := named) (Q := 14 + 825 * named.perMove) (by decide) rfl
    (show 2 ^ 128 ≤ 2 ^ 156 by norm_num) (show 433 + 1 ≤ 2 ^ 15 by norm_num) (by rw [hp]; norm_num)
  have l := Figures.lock_fig (St := named.views) (Q := 14 + (named.K + 2) * 825 + (2 * named.views.N + 8) * 825 + named.K * 825)
    (Figures.committee_card (N := 25) (C := named.C) (U := 1) (K := 1) (pre := []) (start := 0) (first := fun _ => 0))
    (show 14 + (1 + 2) * 825 + (2 * 25 + 8) * 825 + 1 * 825 ≤ 2 ^ 190 by norm_num)
  rw [hp] at d h
  rw [show 14 + (named.K + 2) * 825 + (2 * named.views.N + 8) * 825 + named.K * 825 = 51164 from rfl] at l r
  rw [Figures.q_real] at l
  have : ((14 + 825 * 15149673 : ℕ) : ℝ) / 2 ^ 210 + 2.001 * (51164 : ℕ) / 8380417 ^ 9 ≤ 1 / 2 ^ 170 := by norm_num
  linarith
end Freshet.Dealing.Witness.Coordinator
