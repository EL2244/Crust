import MoulinMajority.Counted.Proof.Forgery.KeyStub
import MoulinMajority.Counted.Proof.KeyOnly.Draw
import MoulinMajority.Counted.Proof.Programs.BoxCore
import MoulinMajority.Model.Solvers
open Cost Shared.Gauss MoulinMajority.Counted.Forgery
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 2100
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.KeyOnly
open Classical Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open MoulinMajority.Reduction (Ask)
open MoulinMajority.KeyOnly (coreFor solverFor)
variable {G : Setup} (k : Kit G)

abbrev Instance := (Shared.Gauss.Key × Mat) × Vec 6 Fq
def blank : Bytes × Sig := ([], ⟨[], 0, fun _ => false⟩)
abbrev handing (C : Box.Caps) := solverFor C fun o _ => o.1.getD blank
def CoreCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M IdealSigner.Call.isOra N (coreFor G.caps) (boxPort β (p.at π φ)) (asking (askPort β φ) (oraPort β φ.ora)) S any (output β)
    (fun i w => w = code i) (claimed β) (e.at π φ) (fun _ => e.at π φ + u) (fun _ => u) ∧
  ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1)
def HandCert (s : ℕ) (p : Prices4) (e : ℕ) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  let C (S) (i : _root_.Cost.Rep (Shared.Gauss.Key × Mat)) (i' : _root_.Cost.Rep Instance) := CertTo' E δ M Ask.isOra N (handing G.caps) (askPort β (p.at π φ))
    (atop E (hashTo (big β) φ.ora)) S i (claimed β) i' (sized (2 * β + 2 ^ 16)) e (fun _ => e + u) fun _ => u
  C S (fun A w => w = code A) (fun x w => w = code x) ∧ (∀ j c x t, S j c x t → setAt (16 * j) x.set (cells t)) ∧
    ∀ a, C (fun j c x t => S j c x t ∧ Since (2 ^ 13) a (cells t)) never never

section
open MoulinMajority.Counted.Programs.Box
theorem start_made : Made (2 ^ 15 + 2 ^ 12) fun c => ∀ (E : Library) [Dice E] δ b φ C (i : Shared.Gauss.Key × Mat),
    _root_.Cost.Ex E δ (corePort b φ) (code i) ((coreFor C).first i) (_root_.Cost.both any Box.kept) c (2 ^ 30 + 2 ^ 21) := by
  apply Exists.intro
  refine ⟨fun E _ δ b φ C i => ?_, ?_⟩
  · have S (ω : Omega) (w : Val) (g : table fp ω w) : Ev E (pair (code i) w) (i.2, ω, none) Box.kept
        (.comp (.pair (.pair (.comp rhoOf_made.code .snd) .fst) (.pair .snd (.num 0))) (.pair (.comp .snd .fst) .snd)) (5 + (2 ^ 20 + 8) + 1) :=
      Ev.comp (e := ()) (r := fun _ u => u = pair (code i.2) w) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ e => by rw [e]; exact ev_start g
    have h := Chain.Ex.next (E := E) (δ := δ) (J := corePort b φ) (v := code i) (k := fun ω => pure ((), i.2, ω, none)) (r' := _root_.Cost.both any Box.kept)
      ((coins_made.spec E δ _ _ _ i.1 (code i.1) ⟨rfl, Small.out i.1⟩).after (v := code i) (c' := .fst) (k := 1) rfl)
      fun ω w g => Chain.Ex.done (ev_pair (x := ()) (r := any) (c := .id) (m := 1) ⟨_, _, rfl, trivial, le_rfl⟩ (S ω w g))
    exact h.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
abbrev coreLast : Price := ⟨2 ^ 31, 0, 0, 0, 0, 0⟩
theorem coreCert : CoreCert k (2 ^ 17) innerPrices coreLast := by
  refine ⟨⟨start_made.code, Box.ansCode, host_made.code, .comp claim_made.code .fst⟩, ?_, fun E β π L δ hG φ N u _ =>
    ⟨fun _ _ => Box.kept, ⟨fun A w e => ?_, ?_, ?_, ?_⟩, fun _ _ x t h => h.1.1⟩⟩
  · have a : Sized start_made.code _ := inferInstance; have b : Sized Box.ansCode _ := inferInstance
    have c : Sized host_made.code _ := inferInstance; have d : Sized (.comp claim_made.code .fst) _ := inferInstance
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.out b.out) c.out) d.out).trans (by decide +kernel)
  · subst e
    exact (start_made.spec E δ β φ _ A).out.mono fun _ _ _ g => ⟨trivial, 0, g.1.2, by have := g.2; simp only [Price.at]; omega⟩
  · rintro _ _ (z | _ | _) _ y t _ ho ⟨u, ⟨⟩, p, -⟩ p' <;> try cases ho
    obtain ⟨g, e, h⟩ := ans_ex (E := E) (δ := 0) (C := G.caps) (φ := φ) p p'
    have := L.large
    rw [show (coreFor G.caps).host (.ora z) y = _ from e]
    exact h.out.left _ fun _ _ _ g => ⟨g.1, rfl, g.2.trans (by change _ ≤ Price.at _ π φ; simp only [Price.at]; omega)⟩
  · intro _ _ x v y t k ho p p'
    have := hG rfl; have := L.large
    refine (host_made.spec E δ π β φ _ G.caps x y v t ho p p').out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, ?_⟩
    have := g.2
    simp only [boxPort, port, if_neg ho, Prices4.at, Price.at]; omega
  · intro _ _ x w y t k p _
    exact (Chain.Ex.done (J := corePort β φ) (δ := δ) (claim_made.spec E β x w p).inRound).out.mono fun _ _ _ g =>
      ⟨g.1, by have := g.2; simp only [Price.at]; omega⟩
end

section
open MoulinMajority.Counted.Programs.Key MoulinMajority.Counted.Forgery.Lattice
theorem size_sig (a : Bytes) (z h) : (code (⟨a, z, h⟩ : Sig)).size = (code a).size + ((code z).size + (code h).size + 1) + 1 := by
  rw [← size_both, ← size_both]; exact congrArg Val.size (show code (⟨a, z, h⟩ : Sig) = code (a, z, h) from rfl)
theorem size_blank : (code blank).size ≤ 2 ^ 16 := by
  have e : (code ([] : Bytes)).size = 2 := by decide +kernel
  have a := (Small.out (0 : Vec 5 Fq)).trans (show _ ≤ 2 ^ 15 by decide +kernel)
  have b := (Small.out (fun _ => false : Vec 6 Bool)).trans (show _ ≤ 2 ^ 14 by decide +kernel)
  have c := size_sig [] 0 fun _ => false
  have d := size_both ([] : Bytes) (⟨[], 0, fun _ => false⟩ : Sig)
  exact d.trans_le (by omega)
abbrev handCode : Code :=
  .ite (.comp .fst .fst) (.comp (.pair .fst .snd) (.comp .snd (.comp .fst .fst))) (quote (code blank))
theorem ev_hand (E : Library) (b : ℕ) (o : Chain.Claim) (p t : Val) (h : claimed b o p) :
    Ev E (pair p t) (o.1.getD blank) (sized (2 * b + 2 ^ 16)) handCode (2 ^ 17) := by
  have T : Ev E (pair p t) o.1 (fun _ w => w = p.fst) (.comp .fst .fst) 3 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h1 := h.1
  refine (T.branch (p := o.1 ≠ none) (m' := 9) (m'' := 2 ^ 16) (fun w e => ?_) (fun n => ?_) fun n => ?_).le (by norm_num)
  · subst e
    cases e : o.1 with
    | none => rw [e] at h1; exact ⟨fun _ n => n rfl, fun _ => h1⟩
    | some f => rw [e] at h1; exact ⟨fun z => (by have := h1.1; rw [z] at this; cases this), fun n => (n nofun).elim⟩
  · cases e : o.1 with
    | none => exact (n e).elim
    | some f =>
      rw [e] at h1
      obtain ⟨-, a, c⟩ := h1
      refine ⟨pair p.fst.snd.fst p.fst.snd.snd, _, rfl, ⟨by rw [a.1, c.1]; rfl, ?_⟩, le_rfl⟩
      have := a.2; have := c.2; simp only [Val.size]; omega
  · rw [not_not.1 n]
    exact ⟨_, _, run_quote E _ _, ⟨rfl, size_blank.trans (Nat.le_add_left ..)⟩, size_blank⟩
theorem first_hand (E : Library) (x : Instance) : Ev E (code x) (x.1, Chain.State.start x.1.2 x.2)
    (_root_.Cost.both (fun A w => w = code A) (state (Lattice.kept (Val.num 0) 0)))
    (.pair .fst (.comp .snd (.comp first_key.code (.pair (.comp .snd .fst) .snd)))) (2 ^ 25 + 10) := by
  have h0 : Ev E (code x) x.1 (fun A w => w = code A) .fst 1 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h1 : Ev E (code x) () (fun _ u => u = code (x.1.2, x.2)) (.pair (.comp .snd .fst) .snd) 5 := ⟨_, _, rfl, rfl, le_rfl⟩
  have h2 := h1.comp fun _ e => e ▸ first_key.spec E (x.1.2, x.2)
  have h3 := h2.comp (e' := Chain.State.start x.1.2 x.2) (r' := state (Lattice.kept (Val.num 0) 0)) (c' := .snd) (m' := 1)
    fun _ g => ⟨_, _, rfl, g.2, le_rfl⟩
  exact (Box.ev_pair h0 h3).le (by omega)
theorem handCert : HandCert k (2 ^ 22) prices (2 ^ 26) := by
  refine ⟨⟨.pair .fst (.comp .snd (.comp first_key.code (.pair (.comp .snd .fst) .snd))), viaCode ansCode (.num 0) (.comp .ask .snd),
    viaCode (host_key G.caps).code (.num 0) (.comp .ask .snd), handCode⟩, ?_, fun E β π L δ g φ N u hN => ⟨fun j _ => state (Lattice.kept (Val.num 0) j), ?_⟩⟩
  · have : Sized (quote (code blank)) (2 ^ 16) := ⟨(size_quote _).trans_le size_blank⟩
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add Sized.out Sized.out) Sized.out) Sized.out).trans (by decide +kernel)
  have := g rfl; have := capped k E; have := L.large
  intro C
  suffices H : ∀ a, C (fun j _ => state (Lattice.kept a j)) never never by
    refine ⟨⟨fun i w e => ?_, (H _).ans, (H _).host, (H _).last⟩, fun _ _ _ _ h => h.1.2.1, fun a => state_since a ▸ H a⟩
    exact e ▸ (Ex.pure (h := first_hand E i)).out.mono fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by omega⟩
  refine fun a => ⟨fun _ _ h => h.elim, fun j hj x v s t _ hx hc hs => ?_, fun j hj x v s t _ hx hc hs => ?_, fun j hj o w s t _ ha hs => ?_⟩
  · obtain ⟨_, ⟨⟩, hc, -⟩ := hc
    cases x with
    | hashCall y => exact (Key.through (hands_sis (B := big β) (by omega)) (ans_key (j := ⟨a, j, hj.trans_lt hN⟩) hc.2 hs)).out.mono fun y z g ⟨h, l⟩ =>
               ⟨h.1, h.2, by simp only [askPort, port, Ask.isOra, if_true, Prices4.at, Price.at, big] at *; omega⟩
    | _ => cases hx
  · exact (Key.through (hands_sis (B := β + 2 ^ 14) (by unfold big; omega)) ((host_key G.caps).spec E δ β π _ ⟨a, j, hj.trans hN⟩ _ x s v t hx hc hs)).out.mono
      fun y z g ⟨h, l⟩ => ⟨h.1, 0, h.2, by simp only [askPort, port, if_neg hx, Prices4.at, Price.at, most] at *; omega⟩
  · exact (Ex.pure (h := ev_hand E β o w t ha)).out.mono fun y z g ⟨h, l⟩ => ⟨h, by omega⟩
end
end MoulinMajority.Counted.KeyOnly
