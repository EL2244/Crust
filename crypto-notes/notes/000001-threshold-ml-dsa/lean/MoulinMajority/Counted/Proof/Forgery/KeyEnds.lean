import MoulinMajority.Counted.Proof.Forgery.KeyHost
import MoulinMajority.Counted.Proof.Programs.KeyEnds
open Cost Moulin.Proof.Chain
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Forgery.Lattice
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinMajority.Counted.Programs MoulinMajority.Counted.Programs.Box MoulinMajority.Counted.Programs.Key
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps forges Finds)
variable {E : Library} {δ : ENNReal} {f B : ℕ} {j : At}

theorem first_key : Made (2 ^ 13) fun c => ∀ E (x : Mat × Vec 6 Fq),
    Ev E (code x) (x.1, State.start x.1 x.2) (_root_.Cost.both (fun A w => w = code A) (state (kept (num 0) 0))) c (2 ^ 25) := by
  apply Exists.intro; refine ⟨fun E x => ?_, ?_⟩
  · have h0 : Ev E (code x) x.1 (fun A w => w = code A) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    have h1 := h0.comp (loadMat_made.spec E x.1)
    have h2 : Ev E (code x) x.2 (sized (code x.2).size) .snd 1 := ⟨_, _, rfl, ⟨rfl, le_rfl⟩, le_rfl⟩
    have h3 : Ev E (code x) x.2 (vec 6) _ _ := Ev.want
    have h4 := h3.comp ((fit_made 6 le_rfl).spec E x.2)
    have z : Ev E (code x) () (fun _ w => w = num 0) (.num 0) 1 := ⟨_, _, rfl, rfl, le_rfl⟩
    refine ((h0.two (z.two (h1.two (h4.two z)))).as ?_).le (by decide +kernel)
    rintro _ ⟨_, _, rfl, p0, _, _, rfl, rfl, _, _, rfl, p1, _, _, rfl, p2, rfl⟩
    exact ⟨p0, kept_zero, p1, p2, rfl, noTries⟩
  · exact Sized.out.trans (by decide +kernel)
abbrev ansCode : Code := .comp readCode (.pair (.comp .fst (.comp .fst .snd)) (.comp .snd .fst))
theorem ans_key {code' y s p t} (hp : sized B y p.snd) (ht : state (pre j) s t) : _root_.Cost.Ex E δ (hashPort B f) (pair p t)
    (Reduction.reply code' (.hashCall y) s) (fun x w => out256' x.1 w ∧ x.2 = s) ansCode (3 * B + f + 22) := by
  have l : (code y).size ≤ B := hp.1 ▸ hp.2
  have h := (read_cell (E := E) (δ := δ) (f := f) ht.1.1 l).after (v := pair p t) (c' := .pair (.comp .fst (.comp .fst .snd)) (.comp .snd .fst)) (k := 9)
    (hp.1 ▸ rfl)
  exact ⟨h.out.left _ fun a y g ⟨h1, h2⟩ => ⟨⟨h1, rfl⟩, by omega⟩⟩
theorem ending_key : Made (2 ^ 19) fun c => ∀ E δ b f j (o : Claim) (s : Chain.State) p t, claimed b o p → state (pre j) s t →
    _root_.Cost.Ex E δ (hashPort (b + 2 ^ 14) f) (pair p t) (ending o s) (sized 2) c (2 ^ 38 + (2 ^ 18 + 2 ^ 10) * b + 6 * f) := by
  apply Exists.intro; refine ⟨fun E δ b f j o s p t hp ht => ?_, ?_⟩
  · have : Has (_root_.Cost.both (maybe (_root_.Cost.both (sized b) (sized b))) (many (pairs b) 1)) o p := ⟨hp⟩; have : Has _ s t := ⟨ht⟩
    unfold ending
    exact (Ex.into inferInstance).mono (fun _ _ => id) (by norm_num [wd_eq, size_log']; omega)
  · exact Sized.out.trans (by decide +kernel)
theorem solution_key (z) : Made (2 ^ 18) fun c => ∀ E δ b f j (o : Claim) (s : Chain.State) p t, claimed b o p → state (pre j) s t →
    _root_.Cost.Ex E δ (hashPort (b + 2 ^ 14) f) (pair p t) (solution z o s) (sized (2 ^ 16)) c (2 ^ 36 + 2 ^ 8 * b + 3 * f) := by
  apply Exists.intro; refine ⟨fun E δ b f j o s p t hp ht => ?_, ?_⟩
  · have : Has (_root_.Cost.both (maybe (_root_.Cost.both (sized b) (sized b))) (many (pairs b) 1)) o p := ⟨hp⟩; have : Has _ s t := ⟨ht⟩
    exact (Ex.caseOption (fun x : Option (Moulin.Proof.Class × Shared.Gauss.Key) => x.elim (pure (lit ([], z))) _) inferInstance
      (Ex.pure (h := (blank_made z).spec E _)) fun n => Ex.caseOption (fun x : Option (Bytes × Sig) => x.elim (pure (lit ([], z))) fun g =>
        (fun x => (x.1, x.2.1, g.2.z)) <$> recompute (Chain.read s.set) (s.pk n.a.2) g.1 g.2)
        inferInstance (Ex.pure (h := (blank_made z).spec E _)) fun g => Ex.map (f := fun x => (x.1, x.2.1, g.a.2.z))
          (r := _root_.Cost.both (sized 514) (_root_.Cost.both w1vec ball')) (s := fun _ => sized (2 ^ 16)) (e := ⟨rfl⟩)
          (h := (inferInstance : _root_.Cost.Ex E δ _ _ (recompute (Chain.read s.set) (s.pk n.a.2) g.a.1 g.a.2) _ _ _))
          (h' := fun x => Ev.comp (e := (x.a.1, x.a.2.1, g.a.2.z)) (Ev.into' inferInstance) (wrapped_key.spec E _))).mono
      (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)

end MoulinMajority.Counted.Forgery.Lattice
