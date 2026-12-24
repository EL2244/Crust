import Rime.Proof.Game.End
import Rime.Proof.OtherGroups.Base
open Common.Hop
noncomputable section
namespace Rime.Model.OtherGroups
open Classical Function Shared.Games Shared.GamesRime Common Rime.Model.Caps Rime.Model.End End
open Rime.Model.Sim (bare)
open Shared.Games.Roster.Core.Sim (lawWith_bind)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {α β : Type} (g : Table ρ W)

def gidAt (p : Description (setting ρ W)) (V pub : Dig) : Dig := g (.h (.group (g (.h (.description p))) V pub))
theorem check_facts (p : Description (setting ρ W)) (r : RecoveryData (setting ρ W)) (i : Fin ρ.n) :
    ∀ o ∈ (fixed g (check p r).run).support, ∀ gr ∈ o, gr.gid = gidAt g p r.view (g (.h (.publicValues r.publicValues))) ∧
      W.identity.verify (p.keys i) (context "certify") (g (.h (.certify gr.gid (number (G := setting ρ W) i) (r.certifications i).1))).bytes (r.certifications i).2 := by
  have t (q : Prop) : NoDraw (test (T := signer ρ W) q).run := by unfold test; split_ifs <;> trivial
  have h (y : Point (setting ρ W)) : NoDraw (H (T := signer ρ W) y).run := fun _ => trivial
  have n : NoDraw (check (T := signer ρ W) p r).run :=
    noDraw_optionBind (t _) fun _ => noDraw_optionBind (h _) fun _ => noDraw_optionBind (h _) fun _ => noDraw_optionBind (h _) fun _ =>
      noDraw_optionBind (noDraw_optionForM fun _ => noDraw_optionBind (h _) fun _ => t _) fun _ => fun _ => trivial
  intro o ho gr hg
  rw [fixed_eval g n, PMF.mem_support_pure_iff] at ho
  subst ho
  simp only [check, H, expandA, eval_optionBind, eval_optionLift, eval_call, eval_optionPure, Option.mem_def,
    Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at hg
  obtain ⟨-, -, ⟨⟩, e, rfl⟩ := hg
  refine ⟨rfl, ?_⟩
  have := (eval_optionForM g _ _).1 e i (List.mem_finRange i)
  simp only [eval_optionBind, eval_optionLift, eval_call, Option.bind_some, test] at this
  by_contra c
  rw [if_neg c] at this
  cases this
variable {g} {b : Model.Low ρ W} {j : Fin ρ.n} {p : Description (setting ρ W)}
def Open (b : Model.Low ρ W) (j : Fin ρ.n) (p : Description (setting ρ W)) : Prop := j ∉ W.C ∧ ∀ p₀ ∈ b.description, p ≠ p₀
theorem away_eq (h : Open b j p) (x : Rime.Away (setting ρ W)) (hx : x.root = some (.inl p)) (l)
    (f : Option x.Reply → Low W β) (F : β × Model.Low ρ W → ℝ≥0∞) :
    avg (lawWith (bare (held g)) (ask (.away j x) >>= f) (put l b)) F = avg (fixed g (x.answer (T := signer ρ W) (b.seed j)).run)
      fun o => avg (lawWith (bare (held g)) (f o) (put (p :: l) b)) F := by
  refine (bound (held g (.away j x) (put l b)) (fun r => lawWith (bare (held g)) (f r.1) r.2) F).trans ?_
  have c : Honest (G := setting ρ W) j ∧ ∀ q ∈ (put l b).description, x.root ≠ some (.inl q) :=
    ⟨h.1, fun q hq e => h.2 q hq (Sum.inl.inj (Option.some.inj (hx.symm.trans e)))⟩
  rw [held, Rime.answer, if_pos c, avg_map', hx]; rfl
def macAt (g : Table ρ W) (seed : Key) (gid : Dig) (n : ℕ) (secret : Bytes) : Dig := g (.h (.mac seed gid n secret))
def padAt (g : Table ρ W) (seed : Key) (mac : Dig) : B (32 * (setting ρ W).width) := g (.h (.box seed mac))
def certAt (g : Table ρ W) (gid : Dig) (n : ℕ) (x : Box) : Dig := g (.h (.certify gid n x))
theorem close_eq (sd : Sound W) (seed : Key) (V pub : Dig) (n : ℕ) (secret : Bytes) (a : Key) :
    let mac := macAt g seed (gidAt g p V pub) n secret; let pad := padAt g seed mac
    fixed g (Rime.Away.answer (T := signer ρ W) seed (.certify (.inl p) V pub n secret [] a)).run =
      .pure ((W.identity.sign (W.identity.gen (g (.h (.identity seed)))).2 (context "certify")
        (certAt g (gidAt g p V pub) n (xorBytes secret pad.bytes ++ [], mac)).bytes a).map fun s => (mac, pad, s)) := by
  intro mac pad
  show fixed g ((Rime.identitySign (T := signer ρ W) seed "certify" (certAt g (gidAt g p V pub) n (xorBytes secret pad.bytes ++ [], mac)) a >>=
    fun s => pure (mac, pad, s)).run) = _
  refine (fixed_bind ..).trans ((congrArg (PMF.bind · _) (fixed_hostSign sd ..)).trans ((PMF.pure_bind ..).trans ?_))
  generalize W.identity.sign _ _ _ _ = o
  cases o <;> rfl
theorem reopen_eq (seed : Key) (V pub : Dig) (n : ℕ) (x : Box) (s : W.identity.Sig)
    (h : W.identity.verify (hostKey g seed) (context "certify") (certAt g (gidAt g p V pub) n x).bytes s) :
    fixed g (Rime.Away.answer (T := signer ρ W) seed (.reopen (.inl p) V pub n x s)).run = .pure (some (padAt g seed x.2)) := by
  show fixed g ((test (T := signer ρ W) (W.identity.verify (hostKey g seed) (context "certify") (certAt g (gidAt g p V pub) n x).bytes s) >>=
    fun _ => H (.box seed x.2)).run) = _
  rw [test, if_pos h]; rfl
theorem mac_le (h : Open b j p) (sd : Sound W) (V pub : Dig) (n : ℕ) (secret : Bytes) (ks : List Key) (c : ℝ≥0∞)
    (F : Option Dig × Model.Low ρ W → ℝ≥0∞) (hF : ∀ l, c ≤ F (some (macAt g (b.seed j) (gidAt g p V pub) n secret), put l b))
    (ok : ∀ m : Dig, ∃ rnd ∈ ks, (W.identity.sign (W.identity.gen (g (.h (.identity (b.seed j))))).2 (context "certify") m.bytes rnd).isSome) :
    ∀ l, c ≤ avg (lawWith (bare (held g)) (macOf j p V pub n secret ks) (put l b)) F := by
  replace ok := ok (certAt g (gidAt g p V pub) n (xorBytes secret
    (padAt g (b.seed j) (macAt g (b.seed j) (gidAt g p V pub) n secret)).bytes ++ [], macAt g (b.seed j) (gidAt g p V pub) n secret))
  obtain ⟨rnd, hr, ok⟩ := ok
  induction ks with
  | nil => cases hr
  | cons a ks ih =>
    intro l
    refine le_of_le_of_eq ?_ (away_eq h (.certify (.inl p) V pub n secret [] a) rfl l _ F).symm
    rw [close_eq sd, avg_pure]
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨s, e⟩ := Option.isSome_iff_exists.1 ok
      rw [e]; exact (hF _).trans_eq (avg_pure _ F).symm
    · generalize W.identity.sign _ _ _ a = o
      cases o
      exacts [ih hr _, (hF _).trans_eq (avg_pure _ F).symm]
theorem avg_then (q : Low W α) (f : α → Low W β) (t) (F : β × Model.Low ρ W → ℝ≥0∞) :
    avg (lawWith (bare (held g)) (q >>= f) t) F =
      avg (lawWith (bare (held g)) q t) fun r => avg (lawWith (bare (held g)) (f r.1) r.2) F := by
  rw [Roster.Core.Sim.lawWith_bind, bound]
theorem opened_le (h : Open b j p) (sd : Sound W) {ks : List Key} (ret : Returns W ks) (i : Fin ρ.n) (r : RecoveryData (setting ρ W))
    (key : p.keys i = hostKey g (b.seed j)) (K : Option (Group (setting ρ W) × Held (setting ρ W)) → ℝ≥0∞)
    (F : Option (Group (setting ρ W) × Held (setting ρ W)) × Model.Low ρ W → ℝ≥0∞) (hF : ∀ o l, K o ≤ F (o, put l b)) (l) :
    avg (fixed g (recover (T := signer ρ W) p (b.seed j) i r).run) K ≤
      avg (lawWith (bare (held g)) (opened ks j p i r).run (put l b)) F := by
  refine (avg_bind' g (check p r).run _ K).trans_le (le_of_le_of_eq ?_ ((avg_then (own (check p r).run) _ _ F).trans (own_eq ..)).symm)
  refine avg_le_avg fun o ho => ?_
  cases o with
  | none => exact (avg_pure _ K).trans_le ((hF _ l).trans_eq (avg_pure _ F).symm)
  | some gr =>
  obtain ⟨e, v⟩ := check_facts g p r i _ ho gr rfl
  refine le_of_le_of_eq ?_ ((avg_then (own (H (.publicValues r.publicValues)).run) _ _ F).trans ((own_eq ..).trans (avg_pure ..))).symm
  refine le_of_le_of_eq ?_ (away_eq h (.reopen (.inl p) r.view (g (.h (.publicValues r.publicValues))) (number (G := setting ρ W) i) (r.certifications i).1 (r.certifications i).2)
    rfl l _ F).symm
  rw [reopen_eq _ _ _ _ _ _ (by rw [← key, ← e]; exact v), avg_pure]
  refine le_of_le_of_eq ?_ (avg_then (macOf ..) _ _ F).symm
  refine mac_le h sd _ _ _ _ ks _ _ (fun l => ?_) (ret _) _
  rw [← e]
  let secret := xorBytes (r.certifications i).1.1 (padAt g (b.seed j) (r.certifications i).1.2).bytes
  show avg (fixed g ((test (T := signer ρ W) (macAt g (b.seed j) gr.gid (number (G := setting ρ W) i) secret = (r.certifications i).1.2) >>= fun _ =>
    pure secret) >>= fun y => load r.publicValues i (keys y) >>= fun a => pure (gr, a)).run) K ≤
    avg (lawWith (bare (held g)) (OptionT.run (if macAt g (b.seed j) gr.gid (number (G := setting ρ W) i) secret = (r.certifications i).1.2 then
      OptionT.mk (own (load r.publicValues i (keys secret)).run) >>= fun a => pure (gr, a) else failure)) (put l b)) F
  rw [test]
  split_ifs
  · refine (avg_bind' g (load r.publicValues i (keys secret)).run _ K).trans_le
      (le_of_le_of_eq (avg_mono fun o => ?_) ((avg_then (own (load r.publicValues i (keys secret)).run) _ _ F).trans (own_eq ..)).symm)
    cases o <;> exact (avg_pure _ K).trans_le ((hF _ l).trans_eq (avg_pure _ F).symm)
  · exact (avg_pure _ K).trans_le ((hF _ l).trans_eq (avg_pure _ F).symm)
end Rime.Model.OtherGroups
