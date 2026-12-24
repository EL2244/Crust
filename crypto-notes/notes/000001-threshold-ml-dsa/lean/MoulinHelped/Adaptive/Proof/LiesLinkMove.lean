import MoulinHelped.Adaptive.Proof.LiesBase
/-! # The box takes over the keys of the MACs: one move -/
open Common.Hop
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Caller Hosts boxL boxR)
open MoulinHelped.Adaptive.Gap MoulinHelped.Adaptive.Queue
open scoped ENNReal
variable {G : Setup} {β σ : Type} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {p : Entries G} {γ : Shift G}
  {b b' : Brief.Box G} {t : Truth G} {fl : Bool} {h h' : Held G}

/-! ## A loss and a split stay, over any box -/
theorem lands_any {H : Hosts G σ} {z : Bool} {u : σ} {o : Flying G ⊕ State G} {r} (m : r ∈ (lawWith H (lands z o) u).support) :
    ∃ ρ, r.1 ∈ (landing g (fixedPad ρ) o).support := by
  cases o with
  | inl F =>
    obtain ⟨y, -, m'⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 m'
    exact ⟨y.1, by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl⟩
  | inr s => exact ⟨none, (PMF.mem_support_pure_iff ..).2 (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 m))⟩
theorem late_any {H : Hosts G σ} {z : Bool} {u : σ} {y : OnlineMove G} {r} (m : r ∈ (lawWith H (late g z s y) u).support) :
    ∃ ρ, r.1 ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad ρ)) y s)).support := by
  cases y with
  | fastSign c ts msg x => exact (lands_any m).imp fun ρ e => (brief_lands g _ _ s c ts msg x).symm ▸ e
  | fastNext c x y => exact (lands_any m).imp fun ρ e => (onward_lands g _ _ s c x y).symm ▸ e
  | _ => obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact ⟨none, hy⟩
theorem after_any {H : Hosts G σ} {z : Bool} {u : σ} {x : OnlineMove G} (k : Kind x) :
    ∀ r ∈ (lawWith H (Queue.after g z h k) u).support, h.s.Holds r.1.2.s := by
  intro r hr
  cases k with
  | plain y f =>
    rw [Queue.after, lawWith_map] at hr
    obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨ρ, m⟩ := late_any m
    exact holds_answered (fits_fixedPad g ρ) y _ m
  | frees i v f =>
    rw [Queue.after] at hr
    rcases e : due h i with _ | e <;> rw [e] at hr
    · exact (PMF.mem_support_pure_iff ..).1 hr ▸ .refl
    · obtain ⟨_, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact holds_entered y m'
  | idle v => exact (PMF.mem_support_pure_iff ..).1 hr ▸ .refl
theorem dark_stays {z : Bool} {aim : Aim G} {H : Hosts G σ} (x : Move G) (y : Queue.Stage G × σ) (d : Dark y.1) :
    ∀ r ∈ (Queue.kernel g z aim H x y).support, Dark r.2.1 := by
  obtain ⟨⟨w, h⟩, b⟩ := y
  intro r hr
  rw [Queue.kernel_eq, PMF.mem_support_bind_iff] at hr
  obtain ⟨y, -, hr⟩ := hr
  obtain ⟨r, m, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  clear hr
  cases y with
  | said _ _ => exact (PMF.mem_support_pure_iff ..).1 m ▸ d
  | late y f =>
    rw [Queue.rest] at m
    split_ifs at m with l
    · obtain ⟨_, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨y, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
      exact .inl ((held_after g _ _ _ h y m₂).2.trans l)
    · rw [lawWith_map] at m
      obtain ⟨r, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact .inr ((after_any _ r m₁).torn (d.resolve_left l))
  | pass w' a κ f =>
    rw [Queue.rest] at m
    rcases e : a.transcript.sid with _ | I <;> simp only [e, Option.elim] at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ d
    split_ifs at m
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ d
    · exact (PMF.mem_support_pure_iff ..).1 m ▸ .inl rfl
    · obtain ⟨_, -, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨_, m₂, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₁
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
      exact d

/-! ## A move at the runs -/
theorem late_le (guards : Guards) (hG : G.Ok) (W : Well w g s ds) (J : Tied g w s ds p γ b b') (K : Guard g s (w.crowds ds) t fl)
    (y : OnlineMove G) (Φ : (y.Reply × State G) × Brief.Box G → ℝ≥0∞) (Φ' : (y.Reply × State G) × Seen G → ℝ≥0∞)
    (rel : ∀ r s' γ' e e' t' fl', Well w g s' ds → Tied g w s' ds p γ' e e' → Up.Among s s' → Guard g s' (w.crowds ds) t' fl' →
      Φ ((r, s'), e) ≤ Φ' ((r, less s' γ'), e', t', fl')) :
    avg (lawWith boxL (late g false s y) b) Φ ≤ avg (lawWith (watch boxR Breaks) (late g true (less s γ) y) (b', t, fl)) Φ' := by
  have c := calm_of truth G g w s ds p γ b b' y hG W J
  obtain ⟨k1, k2, -⟩ := guards G g w s ds p γ b b' t fl hG W J K
  have good (ρ r) (m : r ∈ (fixed g (State.answer (plainHooks (fun _ => drawWideMask) (fixedPad ρ)) y s)).support) :
      Well w g r.2 ds ∧ Up.Among s r.2 :=
    ⟨((kept_holds G g hG).2 w s ds W).2.2.2 y _ _ (fits_fixedPad g ρ) r m, (Up.answer_tidy W.tidy W.shorts hG _ (fits_fixedPad g ρ) y r m).2.2⟩
  have quiet (e : flightOf g s y = none) : avg (fixed g (State.answer mute y s)) (fun r => Φ (r, b)) ≤
      avg (fixed g (State.answer mute y (less s γ))) fun r => Φ' (r, b', t, fl) := by
    obtain ⟨-, r, s', γ', e1, e2, J'⟩ := c e
    have m : (r, s') ∈ (fixed g (State.answer mute y s)).support := e1 ▸ (PMF.mem_support_pure_iff ..).2 rfl
    obtain ⟨g1, g2⟩ := good none (r, s') m
    have K' := k1 y e _ m
    rw [e1, e2, Up.mean_pure, Up.mean_pure]
    exact rel _ _ _ _ _ _ _ g1 J' g2 K'
  have lands_le {o o' : Flying G ⊕ State G} (Φ : (Response G × State G) × Brief.Box G → ℝ≥0∞) (Φ' : (Response G × State G) × Seen G → ℝ≥0∞)
      (fo : flightOf g s y = o.getLeft?) (fo' : flightOf g (less s γ) y = o'.getLeft?)
      (quiet : flightOf g s y = none → avg (landing g (fixedPad none) o) (fun r => Φ (r, b)) ≤
        avg (landing g (fixedPad none) o') fun r => Φ' (r, b', t, fl))
      (good : ∀ ρ, ∀ r ∈ (landing g (fixedPad ρ) o).support, Well w g r.2 ds ∧ Up.Among s r.2)
      (rel : ∀ r s' γ' e e' t' fl', Well w g s' ds → Tied g w s' ds p γ' e e' → Up.Among s s' → Guard g s' (w.crowds ds) t' fl' →
        Φ ((r, s'), e) ≤ Φ' ((r, less s' γ'), e', t', fl')) :
      avg (lawWith boxL (lands false o) b) Φ ≤ avg (lawWith (watch boxR Breaks) (lands true o') (b', t, fl)) Φ' := by
    cases o with
    | inr s₁ =>
      have e := (c fo).1
      cases o' with
      | inl _ => cases e.symm.trans fo'
      | inr s₂ => exact (mean_ret ..).trans_le (((Up.mean_pure ..).ge.trans (quiet fo)).trans_eq ((Up.mean_pure ..).trans (mean_ret ..).symm))
    | inl F =>
      obtain ⟨e, hd, le⟩ := sending G g w s ds p γ b b' y F hG W J fo
      cases o' with
      | inr _ => cases e.symm.trans fo'
      | inl F' =>
        obtain rfl : F.less γ = F' := Option.some.inj (e.symm.trans fo')
        let x : Brief.Ask G := .inr ((F.less γ).call true)
        rw [lands, lands, mean_ask, mean_ask, watch, Up.mean_map]
        simp only [mean_ret]
        refine le_trans (Up.mean_mono _ (g' := fun r => if Breaks b' t x ∧ r.1 = none then 0 else Φ (F.heard r.1, r.2)) fun r hr => ?_)
          (le _ (fun r => Φ' ((F.less γ).heard r.1, r.2, learn t x, fl || decide (Breaks b' t x))) fun r e e' J' => ?_)
        · refine (if_neg fun ⟨⟨k, _⟩, n⟩ => ?_).ge
          have last : b'.last ((F.less γ).call true) = b.last (F.call false) := by rw [Brief.Box.last, J.tables.2]; rfl
          have : boxL (.inr (F.call false)) b = _ := if_pos (show (F.call false).holds (b.last (F.call false)) from last ▸ k)
          rw [this] at hr
          obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
          cases n
        · dsimp only
          split_ifs with n
          · exact zero_le
          obtain ⟨g1, g2⟩ := good r (F.heard r) (by rw [landing_fixedPad]; exact (PMF.mem_support_pure_iff ..).2 rfl)
          rw [heard_less]
          exact rel _ _ _ _ _ _ _ g1 J' g2 (k2 y F r fo (not_and.1 n))
  cases y with
  | fastSign n ts msg v =>
    exact lands_le Φ Φ' rfl rfl (by rw [← brief_lands, ← brief_lands]; exact quiet) (fun ρ => brief_lands g _ _ s .. ▸ good ρ) rel
  | fastNext n r v =>
    exact lands_le Φ Φ' rfl rfl (by rw [← onward_lands, ← onward_lands]; exact quiet) (fun ρ => onward_lands g _ _ s .. ▸ good ρ) rel
  | _ => exact (mean_sample ..).trans_le ((quiet rfl).trans_eq (mean_sample ..).symm)

variable (g) in
/-- The relation below the commit point. -/
structure Near (w : World G) (ds : List (Due G)) (p : Entries G) (h h' : Held G) (b : Brief.Box G) (z : Seen G) : Prop where
  alive : h.lost = false ∧ h'.lost = false
  well : Well w g h.s ds
  tied : ∃ γ, Tied g w h.s ds p γ b z.1 ∧ h'.s = less h.s γ
  queued : Queued w ds p h h'
  guard : Guard g h.s (w.crowds ds) z.2.1 z.2.2
theorem after_le (guards : Guards) (hG : G.Ok) (L : Near g w ds p h h' b (b', t, fl)) {x : OnlineMove G} (k : Kind x)
    (Φ : (x.Reply × Held G) × Brief.Box G → ℝ≥0∞) (Φ' : (x.Reply × Held G) × Seen G → ℝ≥0∞)
    (rel : ∀ r h h' e e', Near g w ds p h h' e e' → Φ ((r, h), e) ≤ Φ' ((r, h'), e')) :
    avg (lawWith boxL (Queue.after g false h k) b) Φ ≤ avg (lawWith (watch boxR Breaks) (Queue.after g true h' k) (b', t, fl)) Φ' := by
  obtain ⟨γ, J, e⟩ := L.tied
  cases k with
  | plain y f =>
    rw [Queue.after, Queue.after, lawWith_map, lawWith_map, Up.mean_map, Up.mean_map, e]
    exact late_le guards hG L.well J L.guard y _ _ fun r s' γ' e e' t' fl' W' J' am K' =>
      rel _ _ _ _ _ ⟨L.alive, W', ⟨γ', J', rfl⟩, L.queued.plain am, K'⟩
  | frees i v f =>
    rw [Queue.after, Queue.after]
    rcases L.queued.due i with ⟨e1, e2⟩ | ⟨y, y', e1, e2, hy, wt, fresh⟩ <;> rw [e1, e2]
    · exact (mean_ret ..).trans_le ((rel _ _ _ _ _ L).trans_eq (mean_ret ..).symm)
    refine (mean_sample ..).trans_le (le_of_le_of_eq ?_ (mean_sample ..).symm)
    rw [Up.mean_map, Up.mean_map, e]
    refine release_tied L.well J wt fresh v _ _ fun r s' γ' m J' => ?_
    obtain ⟨W', came⟩ := release_well L.well wt fresh v _ m
    exact rel _ _ _ _ _ ⟨L.alive, W', ⟨γ', J', rfl⟩, L.queued.freed hy came,
      (guards G g w h.s ds p γ b b' t fl hG L.well J L.guard).2.2.1 _ _ m W'⟩
  | idle v => exact (mean_ret ..).trans_le ((rel _ _ _ _ _ L).trans_eq (mean_ret ..).symm)
end MoulinHelped.Adaptive.Liar
