import RobustTables.Proof.After.Eval
import RobustTables.Proof.After.Stable

/-! # After the message: the moves that send no message on a list -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
open MoulinCores (coupled_maps coupled_binds)
variable {p : Profile} {X : Firm p} {τ : Type} {C C' : Finset p.Party} {Q : ℕ} {ε : ℝ} {ν : Shares → PMF Pair} {key : Key} {G : Hasher τ}
  {γ : Wires X} {α : Lates X} {c : Cells p}

/-- It is enough to look at the states that hold one record. -/
theorem matches_of {x : Bytes ⊕ X.Mid} (h : ∀ (U : Spare) (W : X.Held) (V : Vault p) (t : τ) (mail : Mail X),
    Mailed C C' key γ (turned C C' γ α c) W.toCore V mail → Sound C C' key γ (turned C C' γ α c) W V →
    Coupled (fun r r' => r.1 = r'.1 ∧ Tied C C' key γ (turned C C' γ α c) r.2 r'.2) 1 0
      (left C C' Q ν key G γ (turned C C' γ α c) x ((U, W, V), t))
      (right C C' Q ν key G γ α c x (({ W with toCore := {} }, mail), (U, W.toCore, V), t))) : Matches C C' Q ν key G γ α c x := by
  rintro ⟨⟨U, W, V⟩, t⟩ ⟨⟨W', mail⟩, u⟩ ⟨⟨e₁, e₂⟩, m⟩ s
  dsimp only at e₁ e₂ m s
  subst e₁ e₂
  exact h U W V t mail m s
/-- Two sure results. -/
theorem sure {β₁ β₂ δ₁ δ₂ : Type} {Rel : δ₁ → δ₂ → Prop} {μ : PMF β₁} {μ' : PMF β₂} {a b} {f : β₁ → δ₁} {g : β₂ → δ₂} (h : μ = .pure a) (h' : μ' = .pure b)
    (r : Rel (f a) (g b)) : Coupled Rel 1 0 (μ.map f) (μ'.map g) := by
  rw [h, h', PMF.pure_map, PMF.pure_map]; exact .pure r

theorem matches_inl (_fine : X.Fine C C' ε) (z : Bytes) : Matches C C' Q ν key G γ α c (.inl z) := matches_of fun U W V t mail m _ => by
  simp only [left, right, under, midHost, afterHost, lawWith_map, law_lift, lawWith_call, beside, lowBy, lowHost, PMF.map_comp]
  exact coupled_maps _ fun r _ => ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_core (_fine : X.Fine C C' ε) : Matches C C' Q ν key G γ α c (.inr .core) := matches_of fun U W V t mail m _ => by
  simp only [left, right, under, midHost, afterHost, midMove, lawWith_map, lawWith_pure, PMF.pure_map]
  erw [law_core, PMF.pure_map, PMF.pure_map]
  refine .pure ?_
  exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_reveal (_fine : X.Fine C C' ε) (y : Item) : Matches C C' Q ν key G γ α c (.inr (.reveal y)) := matches_of fun U W V t mail m _ => by
  simp only [left, right, under, midHost, afterHost, midMove, lawWith_map, lawWith_pure, PMF.pure_map]
  erw [law_low]
  simp only [lowMove, lawWith_pure, PMF.pure_map]
  refine .pure ?_
  exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_hash (_fine : X.Fine C C' ε) (z) : Matches C C' Q ν key G γ α c (.inr (.late (.hash z))) := matches_of fun U W V t mail m _ => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  rw [((gives_look G γ (.hash z)).lift _).law_map, (gives_hash C C' Q ν key G γ α c _).law_map, PMF.pure_map, PMF.pure_map]
  refine .pure ?_
  exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_probe (_fine : X.Fine C C' ε) (v i j k) : Matches C C' Q ν key G γ α c (.inr (.late (.probe v i j k))) :=
  matches_of fun U W V t mail m _ => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  rw [(gives_secrets G γ _ _).law_map, lawWith_map, law_probe, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine .pure ?_
  exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_masks (_fine : X.Fine C C' ε) (d) : Matches C C' Q ν key G γ α c (.inr (.late (.masks d))) := matches_of fun U W V t mail m _ => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  rw [(gives_masksOf G γ _ _).law_map, (gives_drawnMasks C C' Q ν key G γ α c _).law_map, PMF.pure_map, PMF.pure_map]
  refine .pure ?_
  exact ⟨funext fun e => if_ctx_congr Iff.rfl (fun h => turned_meets _ _ _ _ _ d h) fun _ => rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_pads (_fine : X.Fine C C' ε) (l e) : Matches C C' Q ν key G γ α c (.inr (.late (.pads l e))) := matches_of fun U W V t mail m s => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  by_cases h : e ∈ W.opened
  · rw [if_pos h, if_pos h]
    refine sure ((gives_padsAt C G γ _ l).law_map _ _) ((gives_drawnLate C C' Q ν key G γ α c (.known l)).law_map _ _) ?_
    exact ⟨congrArg some ((pad_turned ..).trans (if_pos (s.opened e h))), ⟨rfl, rfl⟩, m⟩
  · rw [if_neg h, if_neg h]
    refine sure (lawWith_pure ..) (lawWith_pure ..) ?_
    exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_ask (_fine : X.Fine C C' ε) (z) : Matches C C' Q ν key G γ α c (.inr (.late (.ask z))) := matches_of fun U W V t mail m _ => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step]
  cases z with
  | tag v i j k =>
    simp only [afterStep]
    rw [lawWith_seq, law_probe, PMF.pure_bind]
    have e := tag_turned C C' γ α c (W.desk.setting []) v i j k
    dsimp only
    by_cases h : j ∉ C' ∧ k.Right C' (W.desk.setting []) (secs γ v) v i j
    · rw [if_pos h]
      exact sure ((gives_asked G γ _ _).law_map _ _) ((gives_ownTag C C' Q ν key G γ α c j v i k).law_map _ _)
        ⟨e.trans ((if_pos h).trans (if_neg h.1).symm), ⟨rfl, rfl⟩, m⟩
    · rw [if_neg h]
      exact sure ((gives_asked G γ _ _).law_map _ _) ((gives_drawnLate C C' Q ν key G γ α c (.tag v i j k)).law_map _ _)
        ⟨e.trans (if_neg h), ⟨rfl, rfl⟩, m⟩
  | lanes v i s => exact sure ((gives_asked G γ _ _).law_map _ _) ((gives_drawnLate C C' Q ν key G γ α c (.lanes v i s)).law_map _ _) ⟨rfl, ⟨rfl, rfl⟩, m⟩
  | weights d => exact sure ((gives_asked G γ _ _).law_map _ _) ((gives_drawnLate C C' Q ν key G γ α c (.weights d)).law_map _ _) ⟨rfl, ⟨rfl, rfl⟩, m⟩
  | known l => exact sure ((gives_asked G γ _ _).law_map _ _) ((gives_drawnLate C C' Q ν key G γ α c (.known l)).law_map _ _) ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_show (_fine : X.Fine C C' ε) (j n i k) : Matches C C' Q ν key G γ α c (.inr (.late (.show j n i k))) :=
  matches_of fun U W V t mail m s => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  rw [((gives_show C C' Q key G γ _ _ _ _ _ _).lift _).law_map, lawWith_map, law_show, PMF.pure_map, PMF.pure_map, PMF.pure_map]
  refine .pure ?_
  exact ⟨rfl, ⟨rfl, rfl⟩, m.grows s.toBooked (Grows.shown ..) rfl⟩
theorem matches_sign (_fine : X.Fine C C' ε) (j n l) : Matches C C' Q ν key G γ α c (.inr (.late (.sign j n l))) :=
  matches_of fun U W V t mail m _ => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep, lawWith_pure, PMF.pure_map]
  refine .pure ?_
  cases W.answered j n with
  | none => exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
  | some a =>
    dsimp only [Option.elim]
    by_cases h : (j, n) ∈ W.holds ∧ l ∈ a.1.view.list.signers.erase j
    · rw [if_pos h, if_pos h]; exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
    · rw [if_neg h, if_neg h]; exact ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_dismiss (_fine : X.Fine C C' ε) (j n) : Matches C C' Q ν key G γ α c (.inr (.late (.dismiss j n))) :=
  matches_of fun U W V t mail m _ => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  exact sure (lawWith_pure ..) (lawWith_pure ..) ⟨rfl, ⟨rfl, rfl⟩, m⟩
theorem matches_pair (_fine : X.Fine C C' ε) (j l d ψ ψ') : Matches C C' Q ν key G γ α c (.inr (.late (.pair j l d ψ ψ'))) :=
  matches_of fun U W V t mail m s => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  split_ifs with h
  · have e : Meets C s(j, l) := by
      obtain ⟨-, ne, a | a, b⟩ := h
      · exact ⟨j, Sym2.mem_mk_left .., a⟩
      rcases b with b | b
      · exact ⟨l, Sym2.mem_mk_right .., b⟩
      · exact (ne ((s.signed _ _ _ _ a).trans ((congrArg _ Sym2.eq_swap).trans (s.signed _ _ _ _ b).symm))).elim
    rw [(gives_masksOf G γ _ _).law_map, (gives_drawnMasks C C' Q ν key G γ α c _).law_map, PMF.pure_map, PMF.pure_map]
    refine .pure ?_
    exact ⟨congrArg some (turned_meets _ _ _ _ _ d e), ⟨rfl, rfl⟩, m⟩
  · rw [lawWith_pure, lawWith_pure, PMF.pure_map, PMF.pure_map]
    refine .pure ?_
    exact ⟨rfl, ⟨rfl, rfl⟩, m⟩

theorem matches_judge (fine : X.Fine C C' ε) (j a) : Matches C C' Q ν key G γ α c (.inr (.late (.judge j a))) :=
  matches_of fun U W V t mail m s => by
  rw [left_late _ _ _ _ _ _ _ _ _ _ _ _ (fun _ _ e => by cases e), right_late]
  simp only [step, afterStep]
  by_cases h : j ∈ C
  swap
  · rw [if_neg h]
    refine sure ((gives_holds C' key G γ _ _ _ _ a).law_map _ _) (lawWith_pure ..) ⟨propext ⟨fun e => e.2.resolve_left h, fun e => ?_⟩, ⟨rfl, rfl⟩, m⟩
    exact ⟨(s.told j a e).2, .inr e⟩
  have hj := fine.sub h
  rw [if_pos h, lawWith_seq, law_core, PMF.pure_bind]
  cases a with
  | lanes v i ch r y =>
    refine sure ((gives_holds C' key G γ _ _ _ _ _).law_map _ _) (((gives_drawnLate C C' Q ν key G γ α c (.lanes v i r)).seq _ _).trans (lawWith_pure ..))
      ⟨?_, ⟨rfl, rfl⟩, m⟩
    dsimp only
    rw [still_places, places_mem fine.ok.rings hj _ _ 0 0 (modq key.2.1) (V.nonces (position v i).attempt).mask, and_iff_left (.inl h)]
    rfl
  | row d mine ψ =>
    refine sure ((gives_holds C' key G γ _ _ _ _ _).law_map _ _) (((gives_drawnLate C C' Q ν key G γ α c (.weights d)).seq _ _).trans
      (((gives_drawnMasks C C' Q ν key G γ α c d).seq _ _).trans (lawWith_pure ..))) ⟨?_, ⟨rfl, rfl⟩, m⟩
    dsimp only
    rw [still_terms, terms_mem fine.ok.rings hj _ {} (values key V) 0 (secs γ d.view), and_iff_left (.inl h),
      ← rowSum_congr _ _ _ _ _ _ fun l => turned_meets C C' γ α c d ⟨j, Sym2.mem_mk_left j l, h⟩]
    rfl

/-- Commit changes the book and the record of who has sent, and leaves the vault. -/
theorem commit_grows (out : Outcomes) {D : X.Core} (b : Booked C D) (V : Vault p) (j a t) :
    ∀ r ∈ (lawWith (wireBy G γ) (moveWith ν C C' Q key (.commit j a) (D.desk, V)) t).support, r.1.2.2 = V ∧ Grows D.desk V r.1.2.1 V := by
  intro r hr
  simp only [moveWith] at hr
  split_ifs at hr
  · obtain ⟨o, ho, hr⟩ := mem_lawWith_seq.1 hr
    have w := out p X.R C C' Q key τ _ _ _ _ _ (fun j n o e y hy => (b.seen j n o (b.lists j n o e)).2.1.marked y (.inr hy)) o ho
    obtain ⟨⟨⟨x, B⟩, V'⟩, t'⟩ := o
    dsimp only at hr w
    split_ifs at hr
    · obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨_, -, hr⟩ := mem_lawWith_seq.1 hr
      rw [mem_lawWith_pure.1 hr]
      exact ⟨rfl, w.grows_book _⟩
    · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, .refl ..⟩
  · rw [mem_lawWith_pure.1 hr]; exact ⟨rfl, .refl ..⟩
theorem matches_commit (out : Outcomes) (_fine : X.Fine C C' ε) (j a) : Matches C C' Q ν key G γ α c (.inr (.commit j a)) :=
  matches_of fun U W V t mail m s => by
  simp only [left, right, under, midHost, afterHost, midMove, lawWith_map, law_lift]
  erw [law_low]
  simp only [lowMove, lawWith_map, PMF.map_comp]
  refine coupled_maps _ fun r hr => ?_
  obtain ⟨e, g⟩ := commit_grows out s.toBooked V j a t r hr
  exact ⟨rfl, ⟨rfl, rfl⟩, Mailed.grows m s.toBooked (e.symm ▸ g) rfl⟩

end RobustTables.After
