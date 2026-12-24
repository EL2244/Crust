import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCoreRep
/-! # The real steps before the commit point -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Bare
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
variable {G : Setup} {β π : ℕ} {E : Library} (k : Kit G)

def codes : Codes := ⟨.comp .ask .snd, .num 0, placeCode 2, .num 0, diths0_made.code, .num 0, placeCode 1⟩
def counts (β f : ℕ) : Counts := ⟨f + big β + 16, 1, 5, 1, 2 ^ 20, 1, 3⟩
theorem size_codes : codes.size ≤ 2 ^ 10 := by
  have := (inferInstance : Sized diths0_made.code _).out; simp only [codes, Codes.size, Code.size, placeCode, Nat.size_zero]; omega
theorem sized_by {a b P} (h : Made (a + b * codes.size) P) : Sized h.code (a + b * 2 ^ 10) :=
  ⟨Sized.out.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ size_codes) _)⟩
theorem hooked [Bad] {δ f} : Hooked β E δ (oraPort β f) (aids (G := G)) codes (counts β f) where
  lift p v r c n e := by
    have := lift_via β (E := E) (δ := δ) (J := oraPort β f) (g := call) (H := .comp .ask .snd) (f := f + big β + 16) (fun t => Vias.of
      (fun _ _ g => by cases g.1) fun y w g => ⟨_, Safe.asked (s := big β) (f := f) (ev_snd (r := same w) (x := ()) rfl)
        fun _ q => q ▸ ⟨g, (Sum.inl.inj g.1) ▸ g.2, le_rfl⟩, by change _ ≤ f + big β + 16; omega⟩) p v r c n e
    rwa [Common.via_self] at this
  wide _ _ := exPure ev_vals0
  before n _ a x s wa wx ws _ _ e := exPure ⟨_, _, run_place 2 _, ⟨e, rfl⟩, le_rfl⟩
  tab _ _ _ := exPure ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸ fun _ _ => (get_zero _).symm ▸ arc_zero, le_rfl⟩
  dit _ _ _ _ _ := exPure (diths0_made.spec E _)
  first n _ _ z a κ _ _ _ _ _ _ _ _ _ := exPure ⟨_, _, rfl, fun _ _ => (get_zero _).symm ▸ keep_zero, le_rfl⟩
  add _ _ _ _ _ _ e _ _ := exPure ⟨_, _, run_place 1 _, e, le_rfl⟩

theorem widened_made : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] x (e : Entry G) wx we, vals x wx → entered β e we →
    Ev E (pair wx we) (widened x e) (entered β) g (2 ^ 40 + 2 ^ 4 * π) :=
  ⟨_, fun E β π _ x e wx we h h' => by
    have X := ev_snd (E := E) (v := wx) h'
    have D := X.place (y := e.transcript) 1 fun _ p => p.2.2.1
    refine (ev_six (X.place (y := e.party) 0 fun _ p => p.2.1) D (X.place (y := e.runNo) 2 fun _ p => p.2.2.2.1)
      (X.place (y := e.keyNo) 3 fun _ p => p.2.2.2.2.1) (X.place (y := e.revealed) 4 fun _ p => p.2.2.2.2.2.1)
      (call2 (f := (· + ·)) (addK.spec E) (X.place (y := e.out) 5 fun _ p => p.2.2.2.2.2.2) (evIte (ev (e.transcript.task.cap.1 = 0))
        (fun _ => call2 (f := fun x y => (Pi.single x y : OutputShares)) (singleK.spec E) (ev (r := titled) Output.wideMask) (ev_fst' h))
        fun _ => evEnd.as fun _ e => e ▸ keep_zero)) fun _ _ _ _ _ _ g₀ g₁ g₂ g₃ g₄ g₅ => ⟨h'.1, g₀, g₁, g₂, g₃, g₄, g₅⟩).le ?_
    simp only [wd_eq, sizes]; omega, Sized.out.trans (by decide +kernel)⟩
theorem pass_made : Made (2 ^ 28) fun g => ∀ E β π [Lends E G k β π] δ o [Bad] i n (z : World G) s (a : PrepRun G) f κ x wz ws wx wa wp wκ wo,
    i < 2 ^ 299 → n + 4 < 2 ^ 299 → ground β i z wz → state β n s ws → vals x wx → earlyRun β (renamed a f) wa → passedBy β a κ wp →
    keptAt a.party (z.own a) κ wκ → own a.transcript.task (z.own a) wo →
    Cost.Ex E δ (oraPort β o) (pair (pair ws wx) (pair wz (pair wa (pair wκ wo)))) ((z.commit (real x) a κ).run s)
      (Cost.both (Cost.both said (ground β (i + 1))) (state β (n + 4))) g (2 ^ 49 + 2 ^ 43 + 2 ^ 14 * π) :=
  ⟨_, fun E β π L δ o _ i n z s a f κ x wz ws wx wa wp wκ wo hi hn h₀ h₁ hx h₂ h₃ h₄ h₅ => by
    have : Has _ s ws := ⟨h₁⟩; have : Has _ (renamed a f) wa := ⟨h₂⟩
    have e₀ : a.transcript.past.length ≤ 32 := let ⟨_, _, _, _, _, _, _, _, _, e, _, e', _⟩ := h₃; by have : _ ≤ 32 := e'; omega
    have lt := h₀.2.2.2
    rw [commit_eq]
    refine' exLe (exSome (ev (renamed a f).transcript.sid) (exPure (ev_pair (ev_pair ev_quiet (fetch (h₀.mono i.le_succ))) (fetch (h₁.mono (by omega)))))
      fun I wI eI rI => exKeep (x := noted z.committed I) (r := passes) ?ga fun wl hl => ?gb) ?gc
    case ga =>
      have P := ev_passes (E := E) (v := pair (pair (pair ws wx) (pair wz (pair wa (pair wκ wo)))) wI) (fetch h₀)
      have g₁ := ev_byRid (f := passedAt z.committed) (P.place 2 fun _ u => u.2.2.1) (ev_snd rI)
      exact evIte ((Ev.want (e := (passedAt z.committed I).isSome = true) (r := sized 2)).test (by simp [passedAt])) (fun _ => P) fun e =>
        use3 P (ev_snd rI) (evEnd.as fun _ q _ _ => q ▸ (get_zero _).symm ▸ keep_zero) fun _ _ _ p p' p'' =>
          (passPush_made k).spec E β π _ _ _ _ _ _ p p' p'' (Option.not_isSome_iff_eq_none.1 e) (by omega)
    case gb =>
      have le : (noted z.committed I).length ≤ i + 1 := by unfold noted; split_ifs; exacts [lt.trans i.le_succ, by simpa using lt]
      refine' exMap (exUse2 (use2 (fetch hx) (use2 (e := entryOf (strip (noted z.committed I)) a κ (z.own a) I) (s := entered β)
        ((ev_strip (ev_snd hl) (state_flags (fetch h₁)) le).two (fetch rI)) (part_of (pair wa (pair wκ wo))) ?ge) ((widened_made k).spec E β π x _))
        (fetch h₁) fun _ _ p p' => (enter_made k codes).spec E β π δ _ _ _ aids _ hooked n _ s _ _ hn p p')
        fun y => ev_pair (ev_pair (ev_first y.ok) (ev_noted (fetch h₀) (fetch hl) le)) (ev_second y.ok)
      case ge =>
        rintro _ _ ⟨_, _, rfl, p, p'⟩ rfl
        refine (entry_made k).spec E β π _ _ (renamed a f) κ _ I _ _ _ _ _ p h₂ h₄ h₅ p' (rid_task eI) ?_ e₀ (h₃.seat h₂.1.1)
        unfold strip noted; split_ifs with q; exacts [q, lookup_last]
    case gc => simp only [counts, wd_eq, sizes]; omega,
  have := sized_by (enter_made k codes); Sized.out.trans (by decide +kernel)⟩
def onwardFee (π : ℕ) : ℕ := 2 ^ 50 + 2 ^ 15 * π
theorem onward_made : Made (2 ^ 28 + 2 ^ 25) fun g => ∀ E β π [Lends E G k β π] δ o [Bad] i n (z : World G) s (c : ℕ) (a : PrepRun G) p x wz ws wx wc wa wp,
    i < 2 ^ 299 → n + 4 < 2 ^ 299 → z.tables = [] → ground β i z wz → state β n s ws → vals x wx → cnt c wc → loose β a wa →
    going β (earlyKind G) a.transcript a.party 3 p wp → (∃ a₀ ∈ z.runs[c]?, a.party = a₀.party) →
    Cost.Ex E δ (oraPort β o) (pair (pair (pair wz ws) wx) (tuple [wc, wa, wp])) ((z.settle (real x) c a p).run s)
      (Cost.both (Cost.both said (ground β (i + 1))) (state β (n + 4))) g (onwardFee π) :=
  ⟨_, fun E β π L δ o _ i n z s c a p x wz ws wx wc wa wp hi hn e h₀ h₁ hx h₂ h h₄ e₀ => by
    rw [tuple3]
    obtain ⟨f, ef, h₃⟩ := id h
    obtain ⟨_, l, _, _, rfl, q₀, q₁, -⟩ := id h₄
    refine' exLe (exKeep (x := z.own a) (own_eq e ef z.committed ▸ use2 (ev_strip (ev_passes (fetch h₀)) (state_flags (fetch h₁)) h₀.2.2.2) (fetch h₃)
      ((own_made k).spec E β π i _ _)) fun wo ho => exKeep (x := (p, []))
      (use2 (ev_three ((ev_past (fetch h)).place 0 fun _ u => u.1) (ev_party (fetch h)) (fetch ho)) ((part_of wp).comp (c' := .snd) (r' := same wp.snd) (e' := ())
        fun _ e => ⟨_, 1, rfl, by rw [e]; rfl, le_rfl⟩) ?ga) fun wf hf => ?gb) ?gc
    case ga =>
      rintro _ _ ⟨_, _, _, rfl, p₀, ⟨rfl, -⟩, p₂⟩ rfl
      exact q₁ ▸ ((early_made k).spec E β π _ a.party _ _ _ p₀ h₃.1.1 p₂).out l _ q₀
    case gb =>
      have g : ∀ w, Ev E (pair w wf) () (same wf.fst.snd) (.comp (.comp .snd .fst) .snd) 5 := fun _ => ⟨_, _, rfl, rfl, le_rfl⟩
      have up {v c m} (q : Ev E v s (state β n) c m) := q.as (r' := state β (n + 4)) fun _ q => q.mono (by omega)
      have A : Ev E (pair (pair (pair (pair (pair wz ws) wx) (pair wc (pair wa (pair wp (num 0))))) wo) wf) a (loose β) _ _ := fetch h
      refine' exCases (n := 2 ^ 49 + 2 ^ 44 + 2 ^ 14 * π) p hf (fun κ e => ?gd) (fun e => ?ge) fun y j e => ?gf
      case gd =>
        subst e
        refine' exLe (exKeep (ev_moved (y := a.log) (u := a.wait) A (fun e => (h₃.1.2 e).1) (ev_head A) (ev_waiting A) ((evTag 1).as (e' := some κ) fun _ e => e))
          fun wb hb => exUse2 ((fetch h₁).two (fetch hx)) ((ev_placed (t := z.tags) (fetch h₀) (fetch h₂) (ev_snd hb) e₀).two
            ((part_of wb).two ((g _).inRound.two (part_of wo)))) ?gg) ?gh
        case gg =>
          rintro _ _ ⟨_, _, rfl, p₀, p₂⟩ ⟨_, _, rfl, p₁, _, _, rfl, rfl, _, _, rfl, rfl, rfl⟩
          obtain ⟨f, -, hb⟩ := hb
          exact (pass_made k).spec E β π δ o i n _ s _ f κ x _ _ _ _ _ _ _ hi hn p₁ p₀ p₂ hb h₄ hf.2.2 ho
        case gh => clear * -; simp only [sizes]; omega
      case ge =>
        subst e
        exact exLe (exPure (ev_pair (ev_pair ev_quiet ((ev_placed (t := z.tags) (fetch h₀) (fetch h₂) A e₀).as
          fun _ q => q.mono i.le_succ)) (up (fetch h₁)))) (by omega)
      case gf =>
        subst e
        have hy : flown a.transcript.task (y, y.body (z.own a)) wf.fst.snd := ⟨_, hf.2.2, rfl⟩
        exact exLe (exPure (ev_pair (ev_pair (Game.ev_sent ((g _).place (r' := body) 0 fun _ e => by
            obtain ⟨_, _, _, e', q, -⟩ := hf.2.2; rw [e, e']; exact q))
          ((ev_placed (fetch h₀) (fetch h₂) (ev_moved (y := (y, y.body (z.own a)) :: a.log) (u := some j) A (by simp) ((g _).as fun _ q => q ▸ hy).some
            (fetch h₄.fly).some (ev_result A)) e₀).as fun _ q => q.mono i.le_succ)) (up (fetch h₁)))) (by omega)
    case gc => clear * -; unfold onwardFee earlySteps earlyBoxes; omega,
  Sized.out.trans (by decide +kernel)⟩
end MoulinMajority.Adaptive.Code.Bare
