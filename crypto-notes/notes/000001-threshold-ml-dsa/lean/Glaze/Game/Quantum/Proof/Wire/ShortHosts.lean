import Glaze.Game.Quantum.Proof.Wire.ShortTree
import Glaze.Game.Quantum.Statement.Whole
/-! # The layers above the solvers pass a route on the adversary's own oracles -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing.Short
open Common hiding Vec
open Common.Threshold Classical Function _root_.Quantum
variable {Γ : Setting} {Z Z₀ β : Type} {V : Z → Type} {V₀ : Z₀ → Type} (τ : (z : Z₀) → Prog Z V (V₀ z))

/-- The adversary with its own oracles read through the route. -/
def routed {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO} (𝒜 : Quantal S V₀) : Quantal S V :=
  ⟨𝒜.S, 𝒜.start, fun x => reroute (own τ _) (𝒜.tree x)⟩
section
variable {Q Q' ι γ : Type} {R : Q → Type} {R' : Q' → Type} (g : (x : Q) → Prog Q' R' (R x))
theorem via_foldlM (f : γ → ι → Prog Q R γ) : ∀ (l : List ι) (s : γ), (l.foldlM f s).via g = l.foldlM (fun s i => (f s i).via g) s
  | [], _ => rfl
  | i :: l, s => by simp only [List.foldlM_cons, Common.via_bind, via_foldlM f l]
theorem via_elim (o : Option ι) (p : Prog Q R γ) (f : ι → Prog Q R γ) : (o.elim p f).via g = o.elim (p.via g) fun a => (f a).via g := by cases o <;> rfl
theorem via_members (S : Finset (Party Γ.ρ)) (d : γ) (f : Party Γ.ρ → Prog Q R γ) : (forMembers S d f).via g = forMembers S d fun l => (f l).via g := by
  simp only [forMembers, via_each, via_if, Common.via_pure]
theorem via_masks (f : Party Γ.ρ → Prog Q R Response) (S i) : (masks (Γ := Γ) f S i).via g = masks (fun l => (f l).via g) S i := by
  simp only [masks, Common.via_bind, via_members, Common.via_pure]
end

/-! ## Seeds and samplers -/
variable {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k : ℕ} (C : Finset (Party Γ.ρ))
theorem unseeded_routed (𝒜 : Quantal (All.protocol D oneKey k).scheme V₀) : unseeded C (routed τ 𝒜) = routed (wider τ _) (unseeded C 𝒜) := by
  refine congrArg (Attacker.mk _ _) (funext fun x => congrArg (Tree.draw _) (funext fun s => serve_commutes _ (fun y T => ?_) _ _))
  rcases y with ((y | z) | _ | _ | _) | z
  · rfl
  · show Prog.bind (unseeding _ T) _ = _
    simp only [unseeding]; cases T z <;> rfl
  iterate 3 rfl
  refine (serve_still (V := V) (g' := fun y => call (R := Two (Move.Reply (S := D.scheme)) (Two V (Ora₄.Ans (ρ := Γ.ρ)))) (.inr (.inl y))) (fun _ => by rfl) _).trans ?_
  simp only [unseeding, Common.via_map, via_call, own, wider, via_via]
theorem recast_routed (𝒜 : Quantal D.scheme V₀) : recast (routed τ 𝒜) = routed τ (recast 𝒜) := by
  refine congrArg (Attacker.mk _ _) (funext fun x => serve_commutes _ (fun y T => ?_) _ _)
  rcases y with (y | _ | _ | _) | z
  iterate 4 rfl
  refine (serve_still (V := V) (g' := fun y => call (R := Two (Move.Reply (S := scheme₃ Γ)) V) (.inr y)) (fun _ => by rfl) _).trans ?_
  simp only [Common.via_map, via_call, own]

/-! ## The argument -/
section
abbrev toBench := past (C := Cell Γ) (T := Tag Γ) (H := Dig) (own (wider τ (Apart.Ans (Γ := Γ))) (Move.Reply (S := scheme₂ Γ)))
theorem bench_via (p : Deep Γ β) : (bench (V := V₀) p).via (toBench τ) = bench p := by
  rw [bench, via_via]; exact congrArg p.via (funext fun x => by cases x <;> rfl)
theorem boarded_via (p : OnBoard Γ β) : (boarded (V := V₀) p).via (toBench τ) = boarded p := by
  rw [boarded, via_via]; rfl
theorem ahead_via (i s os g x) : (ahead (V := V₀) C i s os g x).via (toBench τ) = ahead C i s os g x := by
  cases x
  case pool2 => simp only [ahead, Common.via_map, via_elim, via_if, via_foldlM, Common.via_bind, Common.via_pure, bench_via, boarded_via]
  case answer =>
    simp only [ahead, Common.via_map, via_foldlM]
    congr 2; funext replies l
    split
    · rw [Common.via_bind, boarded_via]
      refine congrArg _ (funext fun y => ?_)
      split
      · simp only [Common.via_bind, via_if, Common.via_pure, bench_via, boarded_via]
      · rfl
    · rfl
  all_goals rfl
theorem behind_via (i : Party Γ.ρ) (s g x y) : (behind (V := V₀) i s g x y).via (toBench τ) = behind i s g x y := by
  unfold behind
  split
  · simp only [Common.via_map, via_if, bench_via, Common.via_pure]
  · simp only [Common.via_bind, via_elim, bench_via, boarded_via, Common.via_pure]
  · rfl
theorem measurer_via (Qa Qs Qr key) (x : Move (scheme₃ Γ)) (s) :
    (measurer (V := V₀) C Qa Qs Qr key (.inl x) s).via (toBench τ) = measurer (V := V) C Qa Qs Qr key (.inl x) s := by
  obtain ⟨w, st, g⟩ := s
  rcases x with (x | z | z) | ⟨i, run, t | ⟨x, os⟩⟩ | _ | _
  · exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
  · exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
  · exact (Common.via_map ..).trans (congrArg _ (bench_via ..))
  · simp only [measurer]
    refine (Common.via_bind ..).trans (congrArg₂ _ (boarded_via ..) (funext fun y => ?_))
    cases y
    · rfl
    · exact (Common.via_bind ..).trans (congrArg₂ _ (boarded_via ..) rfl)
  · simp only [measurer]
    refine (via_if ..).trans (congrArg₂ _ ?_ rfl)
    refine (Common.via_bind ..).trans (congrArg₂ _ (ahead_via ..) (funext fun y => ?_))
    iterate 3 refine (Common.via_bind ..).trans (congrArg₂ _ (boarded_via ..) (funext fun y => ?_))
    exact (Common.via_bind ..).trans (congrArg₂ _ (behind_via ..) rfl)
  · first | rfl | exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
  · first | rfl | exact (Common.via_map ..).trans (congrArg _ (boarded_via ..))
variable {τ}
theorem measuring_routed (u : Calling τ) (Qa Qs Qr) (𝒜 : Quantal (scheme₃ Γ) V₀) :
    measuring C Qa Qs Qr (routed τ 𝒜) = routed (wider τ _) (measuring C Qa Qs Qr 𝒜) := by
  refine congrArg (Attacker.mk _ _) (funext fun x => .trans (congrArg (Extract.compress mark · ∅) (serve_commutes (ρ' := toBench τ) _ (fun y s => ?_) _ _))
    (compress_past u.wider.own ..))
  rcases y with y | z
  · exact (serve_call ..).trans (measurer_via τ C ..).symm
  · refine (serve_still (V := V) (g' := fun y => call (R := Extract.Call.Reply (C := Cell Γ) (T := Tag Γ) Dig (Under₂ (Γ := Γ) V)) (.other (.inr (.inl y)))) (fun _ => by rfl) _).trans ?_
    simp only [measurer, Common.via_map, via_call, past, Extract.lift, own, wider, via_via]
end

/-! ## The pool -/
section
abbrev toDesk := past (C := Cell₂ Γ) (T := Label Γ × Dig) (H := Dig) (own (wider τ (Mine₂.Ans (Γ := Γ))) (Move.Reply (S := scheme₂ Γ)))
theorem inside_via (p : Deep₂ Γ β) : (inside (V := V₀) p).via (toDesk τ) = inside p := by
  rw [inside, via_via]; exact congrArg p.via (funext fun x => by cases x <;> rfl)
theorem outside_via (x : Move (scheme₂ Γ)) : (outside (V := V₀) x).via (toDesk τ) = outside x := rfl
theorem given_via (z : Ora₂ Γ) : (given₂ (V := V₀) z).via (toDesk τ) = given₂ z := rfl
theorem excess_via (z : Ora₂ Γ) [Sub z.Ans] : (excess (V := V₀) z).via (toDesk τ) = excess z :=
  (Common.via_bind ..).trans (congrArg₂ _ (inside_via ..) rfl)
variable (s : Clerk Γ)
theorem copy_via (zs) : (s.copy (V := V₀) zs).via (toDesk τ) = s.copy zs := by
  simp only [Clerk.copy, via_foldlM, via_if, Common.via_map, given_via, Common.via_pure]
theorem expose_via (z z' under) : (s.expose (V := V₀) z z' under).via (toDesk τ) = s.expose z z' under := by
  simp only [Clerk.expose, via_if, Common.via_bind, given_via, copy_via, Common.via_pure]
theorem replace_via (i h cm) : (s.replace (V := V₀) i h cm).via (toDesk τ) = s.replace i h cm := by
  simp only [Clerk.replace, via_if, Common.via_bind, given_via, inside_via, Common.via_pure]
theorem tosses_via (id) : (s.tosses (V := V₀) id).via (toDesk τ) = s.tosses id := by
  unfold Clerk.tosses
  refine (Common.via_bind ..).trans (congrArg₂ _ rfl (funext fun y => ?_))
  simp only [via_foldlM, via_elim, expose_via, Common.via_pure]
theorem checks_via (id) : (s.checks (V := V₀) id).via (toDesk τ) = s.checks id := by
  simp only [Clerk.checks, via_foldlM, via_elim, expose_via, copy_via, Common.via_bind, Common.via_pure]
theorem fits_via (kind id S cms x) : (s.fits (V := V₀) kind id S cms x).via (toDesk τ) = s.fits kind id S cms x := by
  simp only [Clerk.fits, Common.via_map, via_members, inside_via]
theorem before_via (i id p x) : (s.before (V := V₀) i id p x).via (toDesk τ) = s.before i id p x := by
  cases x
  case pool6 =>
    simp only [Clerk.before]
    refine (via_if ..).trans (congrArg₂ _ ?_ rfl)
    refine (Common.via_bind ..).trans (congrArg₂ _ (by simp only [via_foldlM, inside_via]) (funext fun y => ?_))
    exact (Common.via_bind ..).trans (congrArg₂ _ (via_members ..) rfl)
  all_goals simp only [Clerk.before, via_if, Common.via_map, Common.via_bind, Common.via_pure, via_foldlM, replace_via, fits_via]
theorem after_via (i id p x y) : (s.after (V := V₀) C i id p x y).via (toDesk τ) = s.after C i id p x y := by
  unfold Clerk.after
  split
  · exact (Common.via_map ..).trans (congrArg _ (tosses_via ..))
  · rfl
  · exact (Common.via_map ..).trans (congrArg _ (checks_via ..))
  · exact (Common.via_bind ..).trans (congrArg₂ _ ((via_members ..).trans (congrArg _ (funext fun l => excess_via ..))) rfl)
  all_goals rfl
theorem note_via (i x y) : (s.note (V := V₀) C i x y).via (toDesk τ) = s.note C i x y := by
  unfold Clerk.note
  split
  · rfl
  · rfl
  · split
    · refine (Common.via_bind ..).trans (congrArg₂ _ (via_masks ..) (funext fun y => ?_))
      exact (Common.via_bind ..).trans (congrArg₂ _ ((via_masks ..).trans (congrArg (masks · _ _) (funext fun l => inside_via ..))) rfl)
    · rfl
  · rfl
theorem renamed_via (id S B last named) : (s.renamed (V := V₀) C id S B last named).via (toDesk τ) = s.renamed C id S B last named := by
  unfold Clerk.renamed
  refine (Common.via_bind ..).trans (congrArg₂ _ ((via_each ..).trans (congrArg _ (funext fun n => (via_members ..).trans (congrArg _ (funext fun a => ?_))))) rfl)
  exact (Common.via_map ..).trans (congrArg _ ((via_members ..).trans (congrArg _ (funext fun l => excess_via ..))))
theorem clerking_via (x : Move (scheme₂ Γ)) : (clerking (V := V₀) C (.inl x) s).via (toDesk τ) = clerking (V := V) C (.inl x) s := by
  rcases x with (y | z | z) | ⟨i, run, t | x⟩ | _ | ⟨c, x⟩
  · rfl
  · cases z <;> first | exact (Common.via_map ..).trans (congrArg _ (inside_via ..)) | rfl
  · exact (Common.via_map ..).trans (congrArg _ (inside_via ..))
  · rfl
  · simp only [clerking]
    refine (via_elim ..).trans (congrArg₂ _ ?_ (funext fun id => (via_if ..).trans (congrArg₂ _ rfl ?_)))
    · refine (Common.via_bind ..).trans (congrArg₂ _ rfl (funext fun y => ?_))
      cases y
      exacts [rfl, (Common.via_map ..).trans (congrArg _ (note_via ..))]
    · cases s.chair i id
      · rfl
      refine (Common.via_bind ..).trans (congrArg₂ _ (before_via ..) (funext fun y => ?_))
      obtain ⟨_ | x', s'⟩ := y
      · rfl
      refine (Common.via_bind ..).trans (congrArg₂ _ rfl (funext fun y => ?_))
      cases y
      exacts [rfl, (Common.via_map ..).trans (congrArg _ (after_via ..))]
  · rfl
  · cases c
    · cases x
      case make =>
        simp only [clerking]
        exact (via_if ..).trans (congrArg₂ _ ((Common.via_bind ..).trans (congrArg₂ _ (renamed_via ..) rfl)) rfl)
      all_goals rfl
    · rfl
variable {τ}
theorem clerked_routed (u : Calling τ) (𝒜 : Quantal (scheme₂ Γ) V₀) : clerked C (routed τ 𝒜) = routed (wider τ _) (clerked C 𝒜) := by
  have e (x s) : (reroute (own τ _) (𝒜.tree x)).serve (clerking C) (fun a _ => pure a) s =
      reroute (toDesk τ) ((𝒜.tree x).serve (clerking C) (fun a _ => pure a) s) := by
    refine serve_commutes (ρ' := toDesk τ) _ (fun y s => ?_) _ _
    rcases y with y | z
    · exact (serve_call ..).trans (clerking_via τ C ..).symm
    · refine (serve_still (V := V) (g' := fun y => call (R := Extract.Call.Reply (C := Cell₂ Γ) (T := Label Γ × Dig) Dig (Beneath (Γ := Γ) V)) (.other (.inr (.inl y))))
        (fun _ => by rfl) _).trans ?_
      simp only [clerking, Common.via_map, via_call, past, Extract.lift, own, wider, via_via]
  unfold clerked routed
  dsimp only
  simp only [e, compress_past u.wider.own]
/-- **The adversary with both databases passes the route on.** -/
theorem stacked_routed (u : Calling τ) (n : Numbers) (Qr) (𝒜 : Quantal (scheme₃ Γ) V₀) :
    stacked n Qr C (routed τ 𝒜) = routed (wider (wider τ _) _) (stacked n Qr C 𝒜) := by
  rw [stacked, measuring_routed C u, clerked_routed C u.wider]; rfl
end
end Glaze.Game.Quantum.Tossing.Short
