-- Counterpart under static corruption: `MoulinMajority.Proof.LinkCoreAll`.
import MoulinMajority.Adaptive.OnBytes.Proof.LinkCoreAfter
import MoulinMajority.Adaptive.OnBytes.Proof.LinkCoreDeep
import MoulinMajority.Adaptive.OnBytes.Proof.PackedLinkShape
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Core
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Adaptive.OnBytes.Linking.Keep
variable {G : Setup} {β γ : Type} {t : Task G} {i : Party G} {past : List (Broadcast G)} {P : Plan}
variable {ok : List (Broadcast G) → ℕ → Outgoing G (PartyState G) → Prop} {fin : List (Broadcast G) → ℕ → γ → Prop}
attribute [local instance] noBad

theorem fol_shows {Q : β → Prop} {p : Program Affine β} {n : ℕ} (h : Deep Q p n) {f : β × List OpenedRelation × ℕ → PreCommit G γ} :
    ∀ (past : List (Broadcast G)) cur seen m (x : PartyState G → Message G),
    (∀ now (s : Outgoing G (PartyState G)), past.length ≤ now.length → now.length < past.length + n → s.echo = ∅ →
      (now.length = past.length → now = past ∧ ∀ o, (s.body o).seeds = (x o).seeds) → ok now 0 s) →
    (∀ b seen m now, now.length = past.length + n → Q b → FolE ok fin (f (b, seen, m)) now) →
    FolE ok fin (P.openings t i p cur seen m x >>= f) past := by
  induction h with
  | done u => exact fun past _ _ _ _ _ e => e _ _ _ past rfl u
  | fail => exact fun _ _ _ _ _ _ _ => .fail
  | step _ ih =>
    intro past cur seen m x o e
    exact .fly (o past _ le_rfl (by omega) rfl fun _ => ⟨rfl, fun _ => rfl⟩) fun r l => ih _ (r :: past) _ _ _ _
      (fun now s a b c _ => o now s (by simp at a; omega) (by simp at b; omega) c fun u => by simp at a; omega)
      fun b seen m now a => e b seen m now (by simp at a; omega)
theorem fol_summing {n R x} {f : _ → PreCommit G γ} (u : ∀ s : Outgoing G (PartyState G), s.echo = ∅ → ok past 0 s)
    (h : ∀ r v, FolE ok fin (f v) (r :: past)) : FolE ok fin (foldRound t i n R x >>= f) past :=
  fol_bind (fol_flight (u _ rfl) fun r _ => .done (h r _))
theorem fol_check {l n} {f : Unit → PreCommit G γ}
    (u : ∀ now (s : Outgoing G (PartyState G)), past.length ≤ now.length → now.length < past.length + 5 → s.echo = ∅ → ok now 0 s)
    (u' : ∀ now x, now.length = past.length + 5 → (∀ o, Van (if i ∈ t.dealers then (40, 16) else (8, 16)) (x o)) →
      ok now 0 (listed i t.parties t.parties x .other))
    (h : ∀ now, now.length = past.length + 6 → FolE ok fin (f ()) now) : FolE ok fin (P.check t i l n >>= f) past := by
  refine fol_bind ?_
  unfold Plan.check
  refine fol_coin (u _ · (by simp) (by simp)) fun _ _ => fol_summing (u _ · (by simp) (by simp)) fun _ _ => ?_
  refine fol_coin (u _ · (by simp; omega) (by simp)) fun _ _ => fol_summing (u _ · (by simp; omega) (by simp)) fun _ _ => ?_
  refine fol_coin (u _ · (by simp; omega) (by simp)) fun _ _ => fol_require fun _ => ?_
  refine fol_listing (u' _ _ (by simp) fun o => ?_) fun _ _ => fol_fitted fun _ => fol_require fun _ => fol_fitted fun _ => .done (h _ (by simp))
  dsimp only
  by_cases c : i ∈ t.dealers
  · rw [if_pos c, if_pos (List.mem_toFinset.2 c)]; exact van_cat (n := (8, 16)) (van_cut (32, 0) _)
  · rw [if_neg c, if_neg (mt List.mem_toFinset.1 c)]; exact van_cat (n := (8, 16)) (van_zero (0, 0))
theorem fol_engine {n : ℕ} (hk : t.slots = 0) (deep : ∀ e live, Deep Short (P.program e live) n) (hn : n ≠ 0) (pass : passAt t = n + 10) (h : past.length = 2)
    (dealt : (t.rounds.getD 2 []).find? Field.Tags = some (.echo "dealt" t.partyList t.partyList [] []))
    (quiet : ∀ j, 3 ≤ j → j < n + 8 → (t.rounds.getD j []).find? Field.Tags = none)
    (gate : (t.rounds.getD (n + 8) []).find? Field.Tags = some (.echo "gate" t.partyList t.partyList [(false, 8), (true, 16)] [(false, 24), (false, 8)]))
    (lock : (t.rounds.getD (n + 9) []).find? Field.Tags = some (.echo "locked" t.partyList t.partyList [] [])) :
    FolE (okEarly t i) (fun past _ κ => past.length = passAt t ∧ (∀ o, Tidy (κ.out i o) ∧ (t matches .keygen _ → κ.out i o .wideMask = 0)) ∧ ¬ Helper t i) (P.engine t i) past := by
  unfold Plan.engine
  refine fol_flight (ok_of h (by omega) (.inl le_rfl) (.inl (by decide)) (shaped_empty dealt (olds_set t) rfl fun _ => rfl)) fun r _ => ?_
  refine fol_require fun hr => fol_shows (deep _ _) _ _ _ _ _ (fun now s a b c d => ?_) fun out seen m now e short => ?_
  · simp only [List.length_cons, h] at a b d
    refine ⟨by omega, shaped_none (quiet _ a (by omega)) c, fun _ => by omega, fun e z u r' hr' c hc => ?_⟩
    obtain ⟨e', d'⟩ := d e
    subst e'
    cases hr'
    refine ⟨Task.cands_plain hk ▸ mem_range.1 (hr.2.2 hc), fun o => ?_⟩
    rw [d' o, if_neg z]; exact if_pos ⟨u, hc⟩
  simp only [List.length_cons, h] at e
  refine fol_check (fun now' s a b c => ok_of rfl (by omega) (.inl (by omega)) (.inl (by omega)) (shaped_none (quiet _ (by omega) (by omega)) c))
    (fun now' x a v => ok_of (n := n + 8) (by omega) (by omega) (.inl (by omega)) (.inl (by omega)) (shaped_list gate (olds_set t) fun o _ _ => ?_))
    fun now' a => fol_flight (ok_of (n := n + 9) (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
      (shaped_empty lock (olds_set t) rfl fun _ => rfl)) fun _ _ => .done ⟨by simp; omega, fun o => ⟨⟨?_, ?_⟩, fun _ => ?_⟩, fun u => u.packed hk⟩
  · have := v o; split_ifs at this ⊢ <;> exact this
  · exact (Van.cut fun k => ⟨fun u => by show P.eval t i o (out.shared .seedCoin k) = 0; rw [short.2.1 k u]; rfl, fun _ => rfl⟩).symm
  · exact (Van.cut fun k => ⟨fun u => by show P.eval t i o (out.shared .checkCoin k) = 0; rw [short.1]; rfl, fun _ => rfl⟩).symm
  · funext k; exact Prod.ext (by show P.eval t i o (out.shared .wideMask k) = 0; rw [short.2.2]; rfl) rfl
attribute [local irreducible] batchProgram in
theorem member_shape (ok : t.Ok) (hi : i ∈ t.parties ∪ t.receivers) :
    FolE (okEarly t i) (fun past _ κ => past.length = passAt t ∧ (∀ o, Tidy (κ.out i o) ∧ (t matches .keygen _ → κ.out i o .wideMask = 0)) ∧ ¬ Helper t i) (t.plan.party t i) [] := by
  have p := Keep.Core.passAt_pos t
  have two : ∀ n < 2, (t.rounds.getD n []).find? Field.Tags = none := fun n u => by
    rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> interval_cases n <;> rfl
  unfold Plan.party
  refine fol_flight (ok_of rfl (by simp; omega) (.inr rfl) (.inl (by simp)) (shaped_none (two _ (by simp)) rfl)) fun r₁ _ => ?_
  by_cases hk : t.slots = 0
  swap; · rw [if_pos hk]; exact packed_shape hk (by simpa [Task.new_packed hk] using hi) rfl
  rw [if_neg (not_not.2 hk)]
  refine fol_flight (ok_of (n := 1) rfl (by omega) (.inr rfl) (.inl (by decide)) (shaped_none (two _ (by simp)) rfl)) fun r₂ _ => ?_
  cases t with
  | keygen ρ =>
    rw [if_pos (show (Task.keygen ρ).receivers = ∅ from rfl)]
    exact fol_engine rfl (fun _ _ => deep_making ..) (by decide) rfl rfl rfl (fun j a b => by interval_cases j <;> rfl) rfl rfl
  | batch S key K =>
    obtain ⟨K, k, w⟩ := K; obtain rfl : k = 0 := hk
    rw [if_pos (show (Task.batch S key ⟨K, 0, w⟩).receivers = ∅ from rfl)]
    exact fol_engine rfl (fun e live => show Deep Short (batchProgram (Task.batch S key ⟨K, 0, w⟩).row (cell true) e K live) 7 from deep_batching _ _ _ ok.2.2.2.1 _) (by decide) rfl rfl rfl (fun j a b => by interval_cases j <;> rfl) rfl rfl
  | reshare S key ρ =>
    rw [if_neg (show ¬ (Task.reshare S key ρ).receivers = ∅ from ok.2.2.2.2.2.ne_empty)]
    exact fol_flight (ok_of (n := 2) rfl (show 2 < 3 by decide) (.inl le_rfl) (.inl (by decide)) (shaped_empty rfl (all_set _) rfl fun _ => rfl))
      fun _ _ => .done ⟨rfl, fun o => ⟨⟨Keep.Core.cut_zero _, (van_cut _ _).cut.symm⟩, fun c => absurd c Bool.false_ne_true⟩, fun u => u.packed rfl⟩
end MoulinMajority.Adaptive.OnBytes.Linking.Core
namespace MoulinMajority.Adaptive.OnBytes.Linking
open MoulinMajority.Adaptive.OnBytes.Linking.Core
theorem shapes : Shapes := fun G t i _ ok hi => ⟨(member_shape ok hi).follows, fun past hk => ⟨fun h => by
  rcases t with _ | ⟨_, _, _, k, _⟩ | _
  exacts [keying_shape h, by obtain rfl : k = 0 := hk; exact loading_shape h, handing_shape h],
  fun pool ts msg _ hp => signing_shape pool ts msg hp hk⟩⟩
end MoulinMajority.Adaptive.OnBytes.Linking
