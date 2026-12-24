import Cost.Proof.SoundBase
import Moulin.Counted.PhiState
import MoulinMajority.Counted.Proof.Coordinator.LastTidy
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.OnBytes (Aim End lost)
open MoulinMajority.Approvals (Report Grant)
variable {G : Setup}
variable {α γ : Type} {k : Kit G} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n β π : ℕ}
variable {δ : ENNReal} {φ : Fees} {f s : ℕ}
open MoulinMajority.Counted.Programs.Wire (Stored)
open MoulinMajority.ByteMove (probe askSec)

instance : Named "keyed" := ⟨by decide +kernel⟩
theorem exVault {x : Vault G} (h : Ev E v () (fun _ u => vaultCall β x u ∧ (u.fst = num 0 ↔ Linking.Vault.isOra x) ∧ u.size ≤ s) c m)
    (e : (vaultPort β φ).fee x ≤ f) :
    _root_.Cost.Ex E δ (atop E (vaultPort β φ)) v (call (Sum.inl x)) (vaultReply x) (.comp .ask c) (m + s + (f + 70) + 1) :=
  Ex.askAt h ⟨fun w u => ⟨⟨w, rfl, u.1, u.2.1⟩, u.2.2, Nat.add_le_add_right e 70⟩⟩ ⟨fun _ _ => id⟩
theorem exTag {i : ℕ} {y : List Bytes} (h : Ev E v i cnt c m) (h' : Ev E v y (strings 700 8) c' m') :
    _root_.Cost.Ex E δ (atop E (vaultPort (G := G) β φ)) v (askSec (.tag i y) rfl) (sized (α := Bytes) 520)
                  (.comp .ask (.pair (.num 8) (.pair (.num 1) (.pair (.num 19) (.pair c (.pair c' (.num 0))))))) (m + m' + 1200 + φ.ora) := by
  refine (exVault (s := 1100) (f := φ.ora) (((evTag 8).two ((evTag 1).two ((evTag 19).two (h.two (h'.two evEnd))))).as ?_) le_rfl).mono
    (fun _ _ => id) (by simp only [show Nat.size 19 = 5 by decide, sizes]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, p, _, _, rfl, q, rfl⟩
  have := p.2; have := q.1.2
  exact ⟨⟨rfl, rfl, _, _, rfl, p, sized_le (by unfold big; omega) q.1, q.2⟩, by simp [Val.fst, Linking.Vault.isOra],
    by simp only [Val.size, show Nat.size 19 = 5 by decide, sizes]; omega⟩
theorem exCheck {i : ℕ} {y : List Bytes} {τ : Bytes} (e : 520 ≤ β) (h : Ev E v i cnt c m) (h' : Ev E v y (strings 700 8) c' m')
    (h'' : Ev E v τ (sized 520) c'' m'') : _root_.Cost.Ex E δ (atop E (vaultPort (G := G) β φ)) v (askSec (.check i y τ) rfl) (sized (α := Bool) 2)
      (.comp .ask (.pair (.num 8) (.pair (.num 1) (.pair (.num 20) (.pair c (.pair c' (.pair c'' (.num 0))))))))
      (m + m' + m'' + 1800 + φ.ora) := by
  refine (exVault (s := 1700) (f := φ.ora) (((evTag 8).two ((evTag 1).two ((evTag 20).two (h.two (h'.two (h''.two evEnd)))))).as ?_) le_rfl).mono
    (fun _ _ => id) (by simp only [show Nat.size 20 = 5 by decide, sizes]; omega)
  rintro _ ⟨_, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, rfl, _, _, rfl, p, _, _, rfl, q, _, _, rfl, q', rfl⟩
  have := p.2; have := q.1.2; have := q'.2
  exact ⟨⟨rfl, rfl, _, _, _, rfl, p, ⟨sized_le (by unfold big; omega) q.1, q.2⟩, sized_le e q'⟩,
    by simp [Val.fst, Linking.Vault.isOra], by simp only [Val.size, show Nat.size 20 = 5 by decide, sizes]; omega⟩
def trial (y : List Bytes) (p : Stored G × Stored G) : Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) Bool :=
  askSec (.tag (p.1.2.2.2 p.2.1) y) rfl >>= fun τ => (!·) <$> askSec (.check (p.2.2.2.2 p.1.1) y τ) rfl
theorem trial_made (G : Setup) : Made (2 ^ 8) fun g => ∀ E β δ φ y (p : Stored G × Stored G) u w, 520 ≤ β → strings 700 8 y u →
    _root_.Cost.both entry entry p w → _root_.Cost.Ex E δ (atop E (vaultPort β φ)) (pair u w) (trial y p) (sized 2) g (2 ^ 12 + 2 ^ 8 + 2 * φ.ora) :=
  ⟨_, fun E β δ φ y p u w e h h' => by
    have : Has _ p w := ⟨h'⟩
    have g := Chain.Ex.next (δ := δ) (k := fun τ => (!·) <$> askSec (G := G) (.check (p.2.2.2.2 p.1.1) y τ) rfl) (r' := sized 2)
      (exTag (E := E) (β := β) (φ := φ) (v := pair u w) (table.get (ev p.1.2.2.2) (ev p.2.1)) (evFst h)) fun τ t ht =>
      Chain.Ex.next (exCheck e (table.get (ev p.2.2.2.2) (ev p.1.1)) (evFst (w := w) h).inRound (ev_snd ht)) fun b x hx =>
        have : Has (sized 2) b x := ⟨hx⟩
        Chain.Ex.done (ev (!b))
    exact g.mono (fun _ _ => id) (by omega), Sized.out.trans (by decide +kernel)⟩
theorem probe_made (k : Kit G) : Made (2 ^ 12) fun g => ∀ E β π [Lends E G k β π] δ φ n (s : Wires G) w, n < 2 ^ 290 → many entry n s.stored w →
    Neat s.stored → _root_.Cost.Ex E δ (atop E (vaultPort β φ)) w (probe s) (sized 2) g (n * (2 ^ 21 + 2 ^ 8 * π + 2 ^ 8 * φ.ora) + 2 ^ 12) :=
  ⟨_, fun E β π L δ φ n s w e h q => by
    have := L.large
    have e' : n * 128 < 2 ^ 300 := by omega
    have := size_300 e'
    have g := Chain.Ex.next (E := E) (δ := δ) (J := atop E (vaultPort β φ)) (v := w) (r' := sized 2)
      (k := fun u : Fin 64 → Fin 256 => (·.any id) <$> (s.stored.flatMap (matesOf s.stored)).mapM (trial [text "keyed", List.ofFn u]))
      ((bytes_fixed 64).spec E δ _ _ _ w) fun u t ht =>
      Chain.Ex.gain (x := [text "keyed", List.ofFn u]) (r := strings 700 8) (((ev (text "keyed")).two ((ev_snd ht).two evEnd)).as
        fun _ ⟨_, _, e₀, p, _, _, e₁, p', e₂⟩ => by
          subst e₀ e₁ e₂; have := p.2; have := p'.2
          exact ⟨⟨by rw [p.1, p'.1]; rfl, by simp only [Val.size, sizes]; omega⟩, by simp⟩) fun y hy =>
      Ex.map (s := fun _ => sized 2) (h := Ex.mapM (s := fun _ => sized 2) (s' := fun _ => many (sized 2) (n * 128))
        (h := ((pairs_made k).spec E β π n s.stored w e h q).inRound.inRound)
        (h' := fun z => exUse2 (ev_snd hy).inRound (ev_snd z.ok) fun a b => (trial_made G).spec E β δ φ _ z.a a b (by omega))
        (h'' := fun z => ev z.a.reverse))
        (h' := fun z => (evNot (allOf (p := fun b => ¬ b = true) (d := 2 ^ 9) (ev z.a) (fun b => ev _) e' (by omega))).bool (by simp))
    have e₀ : probe s = sample (unif (Fin 64 → Fin 256)) >>= fun u =>
        (·.any id) <$> (s.stored.flatMap (matesOf s.stored)).mapM (trial [text "keyed", List.ofFn u]) := by
      unfold probe fresh; rw [pairs_eq]; exact bind_bind ..
    rw [e₀]
    refine g.mono (fun _ _ => id) ?_
    have := Nat.mul_le_mul_left (n * 128) this
    simp only [wd_eq, sizes]; ring_nf at this ⊢; omega, Sized.out.trans (by decide +kernel)⟩
theorem last_made (k : Kit G) : Made (2 ^ 14) fun g => ∀ E β π [Lends E G k β π] δ φ n (α : Type) (r : _root_.Cost.Rep α) o (s : Wires G) u w, n < 2 ^ 290 →
    r o u → many entry n s.stored (place 11 w) → _root_.Cost.Ex E δ (atop E (vaultPort β φ)) (pair u w) ((probeL k α).last o s) (_root_.Cost.both r (sized 2)) g
      (n * (2 ^ 22 + 2 ^ 9 * π + 2 ^ 8 * φ.ora) + 2 ^ 13 + φ.ora) :=
  ⟨_, fun E β π L δ φ n α r o s u w e h h' => by
    have f : Ev E (pair u w) s.stored (many entry n) (.comp (placeCode 11) .snd) 25 := ⟨_, _, rfl, h', le_rfl⟩
    have g := Chain.Ex.next (E := E) (δ := δ) (J := atop E (vaultPort β φ)) (v := pair u w) (r' := _root_.Cost.both r (sized 2))
      (k := fun y : List Step × List (Party G × KeyInfo) => if Tidy s y.2 then (o, ·) <$> probe s else pure (o, true))
      (exVault (x := .look) (s := 8) (f := φ.ora) (c := .pair (.num 2) (.num 0)) (m := 5)
        ⟨_, _, rfl, ⟨rfl, by simp [Val.fst, Linking.Vault.isOra], by decide⟩, by decide⟩ le_rfl) fun (y : List Step × List (Party G × KeyInfo)) t (ht : looked y t) =>
      Chain.Ex.if (use2 f.inRound (ev_snd ht) fun a b => (tidy_made k).spec E β π n s y a b (by omega))
        (fun q => Chain.Ex.next (Ex.from f.inRound fun a p => (probe_made k).spec E β π δ φ n s a e p ((tidy_iff ..).1 q).2.2) fun b x hx =>
          Chain.Ex.done (ev_pair (evFst (w := w) h).inRound.inRound (ev_snd hx)))
        fun _ => Chain.Ex.done (ev_pair (evFst (w := w) h).inRound (ev true))
    exact g.mono (fun _ _ => id) (by ring_nf; omega), Sized.out.trans (by decide +kernel)⟩
abbrev probing (p : Price) : Price := ⟨p.a + 2 ^ 22, p.b + 2 ^ 9, p.move, p.show, p.sec, p.ora + 2 ^ 8⟩
theorem probing_at (p : Price) : (probing p).at π φ = p.at π φ + (2 ^ 22 + 2 ^ 9 * π + 2 ^ 8 * φ.ora) := by
  simp only [Price.at]; ring
theorem probe_of (k : Kit G) {c : ℕ} {m : ℕ → ℕ} {p p' : Price} {S : ℕ → ℕ → _root_.Cost.Rep (Wires G)}
    (hS' : ∀ β j s t, S β j s t → many entry j s.stored (place 11 t)) (H : Each k false c fun M E β π δ φ N u => ∀ (α : Type) (r : _root_.Cost.Rep α),
    CertTo' E δ M ByteMove.isOra N (wire k α) (realPort β ⟨max (p.at π φ) (p'.at π φ), 0, 0, 0⟩) (atop E (vaultPort β φ)) (fun j _ => S β j)
      hostKeys r hostKeys r (m π) (fun _ => u + 16) fun _ => u) :
    Each k false (c + 2 ^ 14) fun M E β π δ φ N u => ∀ (α : Type) (r : _root_.Cost.Rep α), ∃ S, CertTo' E δ M ByteMove.isOra N (probeL k α)
      (realPort β ⟨max ((probing p).at π φ) ((probing p').at π φ) + 0 * β * β, 0, 0, 0⟩)
      (atop E (vaultPort β φ)) S hostKeys r hostKeys (_root_.Cost.both r (sized 2)) (m π)
      (fun _ => (⟨2 ^ 13, 0, 0, 0, 0, 1⟩ : Price).at π φ + u) fun _ => u := by
  obtain ⟨M, hM, H⟩ := H
  refine ⟨{ M with last := (last_made k).code }, ?_, fun E β π L δ g φ N u e α r =>
    ⟨fun j x s t => S β j s t ∧ j * (2 ^ 22 + 2 ^ 9 * π + 2 ^ 8 * φ.ora) ≤ x, ?_⟩⟩
  · have := (inferInstance : Sized (last_made k).code _).out
    simp only [Reduction.size] at hM ⊢; omega
  have C := H E β π δ g φ N u e α r
  refine ⟨fun i w hw => (C.first i w hw).mono fun y z g ⟨h1, x, h2, h3⟩ => ⟨h1, x, ⟨h2, by simp⟩, h3⟩,
    fun j _ x v s t _ hx hc => absurd hx hc.2.1, fun j hj x v s t y hx hc hS => ?_, fun j hj a w s t y ha hS => ?_⟩
  · refine (C.host j hj x v s t 0 hx hc hS.1).mono fun a z g ⟨h1, x', h2, h3⟩ =>
      ⟨h1, y + (2 ^ 22 + 2 ^ 9 * π + 2 ^ 8 * φ.ora), ⟨h2, by have := hS.2; rw [Nat.succ_mul]; omega⟩, ?_⟩
    simp only [realPort, probing_at] at h3 ⊢; omega
  · refine ((last_made k).spec E β π δ φ j α r a s w t (by omega) ha (hS' _ _ _ _ hS.1)).out.mono fun b z g ⟨h1, h2⟩ => ⟨h1, ?_⟩
    have := hS.2; simp only [Price.at]; omega
end MoulinMajority.Counted.Cheaters
