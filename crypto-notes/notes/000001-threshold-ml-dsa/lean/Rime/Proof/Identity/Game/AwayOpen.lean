import Rime.Proof.Identity.Form
import Rime.Proof.Identity.Game.AwaySpec
import Rime.Proof.Identity.Std
import Rime.Proof.OtherGroups.Open
noncomputable section
namespace Rime.Model.OtherGroups.Identity
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool Rime.Model.Caps Rime.Model.End End
open Rime.Model.Sim (bare)
open Shared.Games.Roster.Core.Sim (lawWith_bind)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {g : Table ρ W} {b : Model.Low ρ W} {j : Fin ρ.n} {p : Description (setting ρ W)}

theorem mac_leR (h : Open b j p) (sd : Sound W) {δ : ℝ} (up : Identity.GivesUp W.identity δ) (V pub : Dig) (n : ℕ)
    (secret : Bytes) (c : ℝ≥0∞) (c1 : c ≤ 1) (F : Option Dig × Model.Low ρ W → ℝ≥0∞)
    (hF : ∀ l, c + .ofReal δ ≤ F (some (macAt g (b.seed j) (gidAt g p V pub) n secret), put l b))
    (h0 : ∀ o l, .ofReal δ ≤ F (o, put l b)) :
    ∀ l, c ≤ avg (lawWith (bare (held g)) (macR j p V pub n secret) (put l b)) F := by
  intro l
  let mac := macAt g (b.seed j) (gidAt g p V pub) n secret
  let S : Key → Option W.identity.Sig := fun a => W.identity.sign (W.identity.gen (g (.h (.identity (b.seed j))))).2 (context "certify")
    (certAt g (gidAt g p V pub) n (xorBytes secret (padAt g (b.seed j) mac).bytes ++ [], mac)).bytes a
  have one (a : Key) : avg (lawWith (bare (held g)) (ask (.away j (.certify (.inl p) V pub n secret [] a)) >>=
      fun o => pure (o.map (·.1))) (put l b)) F = F ((S a).map fun _ => mac, put (p :: l) b) := by
    rw [away_eq h (.certify (.inl p) V pub n secret [] a) rfl l _ F, close_eq sd, avg_pure]
    show avg (PMF.pure ((((S a).map fun s => (mac, padAt g (b.seed j) mac, s)).map (·.1)), put (p :: l) b)) F = _
    rw [avg_pure, Option.map_map]; rfl
  have e : avg (lawWith (bare (held g)) (macR j p V pub n secret) (put l b)) F =
      avg (unif Key) fun a => F ((S a).map fun _ => mac, put (p :: l) b) := by
    refine (bound (unif Key) _ F).trans (congrArg _ (funext fun a => ?_))
    exact one a
  rw [e]
  have gu := Identity.gives_avg up (g (.h (.identity (b.seed j))))
    (y := (context "certify", (certAt g (gidAt g p V pub) n (xorBytes secret (padAt g (b.seed j) mac).bytes ++ [], mac)).bytes))
    Identity.short_certify
  calc c = avg (unif Key) fun _ => c := (Tool.Hyb.avg_const _ _).symm
    _ ≤ avg (unif Key) fun a => (if S a = none then 1 else 0) + (if S a = none then 0 else c) :=
        Tool.Hyb.avg_mono _ fun a => by by_cases e : S a = none <;> simp [e, c1]
    _ = avg (unif Key) (fun a => if S a = none then 1 else 0) + avg (unif Key) fun a => if S a = none then 0 else c :=
        Tool.Hyb.avg_add ..
    _ ≤ .ofReal δ + avg (unif Key) fun a => if S a = none then 0 else c := add_le_add gu le_rfl
    _ = avg (unif Key) fun a => .ofReal δ + if S a = none then 0 else c := by rw [Tool.Hyb.avg_add, Tool.Hyb.avg_const]
    _ ≤ avg (unif Key) fun a => F ((S a).map fun _ => mac, put (p :: l) b) := Tool.Hyb.avg_mono _ fun a => by
        by_cases e : S a = none
        · simp only [e, if_true, add_zero, Option.map_none]; exact h0 _ _
        · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 e
          simp only [hs, Option.map_some]; rw [add_comm]; exact hF _
theorem openedR_le (h : Open b j p) (sd : Sound W) {δ : ℝ} (up : Identity.GivesUp W.identity δ) (i : Fin ρ.n)
    (r : RecoveryData (setting ρ W)) (key : p.keys i = hostKey g (b.seed j)) (K : Option (Group (setting ρ W) × Held (setting ρ W)) → ℝ≥0∞) (K1 : ∀ o, K o ≤ 1)
    (F : Option (Group (setting ρ W) × Held (setting ρ W)) × Model.Low ρ W → ℝ≥0∞) (hF : ∀ o l, K o ≤ F (o, put l b)) (l) :
    avg (fixed g (recover (T := signer ρ W) p (b.seed j) i r).run) K ≤
      avg (lawWith (bare (held g)) (openedR j p i r).run (put l b)) fun y => F y + .ofReal δ := by
  have hF' (o l) : K o ≤ F (o, put l b) + .ofReal δ := (hF o l).trans le_self_add
  refine (avg_bind' g (check p r).run _ K).trans_le (le_of_le_of_eq ?_ ((avg_then (own (check p r).run) _ _ _).trans (own_eq ..)).symm)
  refine Hop.avg_le_avg fun o ho => ?_
  cases o with
  | none => exact (avg_pure _ K).trans_le ((hF' _ l).trans_eq (avg_pure (none, put l b) fun y => F y + .ofReal δ).symm)
  | some gr =>
  obtain ⟨e, v⟩ := check_facts g p r i _ ho gr rfl
  refine le_of_le_of_eq ?_ ((avg_then (own (H (.publicValues r.publicValues)).run) _ _ _).trans ((own_eq ..).trans (avg_pure ..))).symm
  refine le_of_le_of_eq ?_ (away_eq h (.reopen (.inl p) r.view (g (.h (.publicValues r.publicValues))) (number (G := setting ρ W) i) (r.certifications i).1 (r.certifications i).2)
    rfl l _ _).symm
  rw [reopen_eq _ _ _ _ _ _ (by rw [← key, ← e]; exact v), avg_pure]
  refine le_of_le_of_eq ?_ (avg_then (macR ..) _ _ _).symm
  let secret := xorBytes (r.certifications i).1.1 (padAt g (b.seed j) (r.certifications i).1.2).bytes
  have rest (l' : List (Description (setting ρ W))) : avg (fixed g ((test (T := signer ρ W) (macAt g (b.seed j) gr.gid (number (G := setting ρ W) i) secret =
      (r.certifications i).1.2) >>= fun _ => pure secret) >>= fun y => load r.publicValues i (keys y) >>= fun a => pure (gr, a)).run) K ≤
      avg (lawWith (bare (held g)) (OptionT.run (if macAt g (b.seed j) gr.gid (number (G := setting ρ W) i) secret = (r.certifications i).1.2 then
        OptionT.mk (own (load r.publicValues i (keys secret)).run) >>= fun a => pure (gr, a) else failure)) (put l' b)) F := by
    rw [test]
    split_ifs
    · refine (avg_bind' g (load r.publicValues i (keys secret)).run _ K).trans_le
        (le_of_le_of_eq (avg_mono fun o => ?_) ((avg_then (own (load r.publicValues i (keys secret)).run) _ _ F).trans (own_eq ..)).symm)
      cases o <;> exact (avg_pure _ K).trans_le ((hF _ l').trans_eq (avg_pure _ F).symm)
    · exact (avg_pure _ K).trans_le ((hF _ l').trans_eq (avg_pure _ F).symm)
  refine mac_leR h sd up _ _ _ _ _ ((Tool.Hyb.avg_mono _ fun o => K1 o).trans_eq (Tool.Hyb.avg_const _ _)) _ (fun l' => ?_) (fun o l' => ?_) _
  · rw [← e]
    show avg (fixed g ((test (T := signer ρ W) (macAt g (b.seed j) gr.gid (number (G := setting ρ W) i) secret = (r.certifications i).1.2) >>= fun _ =>
      pure secret) >>= fun y => load r.publicValues i (keys y) >>= fun a => pure (gr, a)).run) K + .ofReal δ ≤
      avg (lawWith (bare (held g)) (OptionT.run (if macAt g (b.seed j) gr.gid (number (G := setting ρ W) i) secret = (r.certifications i).1.2 then
        OptionT.mk (own (load r.publicValues i (keys secret)).run) >>= fun a => pure (gr, a) else failure)) (put l' b)) fun y => F y + .ofReal δ
    refine (add_le_add (rest l') le_rfl).trans (le_of_eq ?_)
    exact ((Tool.Hyb.avg_add _ F fun _ => .ofReal δ).trans (congrArg _ (Tool.Hyb.avg_const _ _))).symm
  · exact (Tool.Hyb.avg_const _ _).symm.le.trans (Tool.Hyb.avg_mono _ fun _ => le_add_self)
end Rime.Model.OtherGroups.Identity
