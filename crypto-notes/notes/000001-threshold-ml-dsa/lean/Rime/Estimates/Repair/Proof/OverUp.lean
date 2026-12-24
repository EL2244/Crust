import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufCount
import Rime.Estimates.Repair.Proof.MoveCount
import Rime.Estimates.Repair.Proof.OverSpec
import Shared.Circuit.Base1
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Keygen
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves Rime.Estimates.Repair.Moves.Count
variable {G : Setting} {T : Signer G} [M : Caps]

section
variable {Q Q' Q'' Z₀ Z₁ σ β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type}
theorem calls_serveW {h : (y : Q) → σ → Prog Q' R' (R y × σ)} {c : Q' → Bool} {m m' : Q → Bool} {K : ℕ}
    (hm : ∀ y t, m y = true → Law.Calls c (h y t) K) (hn : ∀ y t, m y = false → Law.Calls c (h y t) (m' y).toNat)
    {p : Prog Q R β} {a b : ℕ} (ha : Law.Calls m' p a) (hb : Law.Calls m p b) (t : σ) :
    Law.Calls c (p.serve h t) (a + b * K) := by
  induction p generalizing t a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (ha x hx) (hb x hx) t
  | ask y k ih =>
    have h0 : (m' y).toNat ≤ a := ha.1
    cases hy : m y
    · refine calls_le (hn y t hy) (fun r => ih r.1 (ha.2 r.1) (by simpa [hy] using hb.2 r.1) r.2) ?_
      omega
    · have h1 : 1 ≤ b := by simpa [hy] using hb.1
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      refine calls_le (hm y t hy) (fun r => ih r.1 (ha.2 r.1) (by simpa [hy] using hb.2 r.1) r.2) ?_
      rw [Nat.add_mul]
      omega
theorem calls_right' {C : Q'' ⊕ Z₀ ⊕ Z₁ → Bool} {p : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ}
    (h : Law.Calls (Sum.elim (fun y => C (.inl y)) fun z => C (.inr (.inr z))) p n) : Law.Calls C (right (V₀ := V₀) p) n := by
  induction p generalizing n with
  | ret b => trivial
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => rcases y with x | z <;> exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem calls_weigh_none {k : ℕ} {f : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ} (h : Weigh (fun _ => false) k f n)
    (c : Q'' → Bool) : Law.Calls (onBelow c) f 0 := by
  induction f generalizing n with
  | ret _ => trivial
  | draw q g ih => exact h.elim
  | ask y g ih =>
    rcases y with x | z
    · exact absurd h.1 (by simp)
    · exact ⟨le_rfl, fun r => ih r (h.2 r)⟩
theorem calls_weigh_all {k : ℕ} {f : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ} (h : Weigh (fun _ => false) k f n)
    (c : Q'' ⊕ Z₁ → Bool) : Law.Calls c f n := by
  induction f generalizing n with
  | ret _ => trivial
  | draw q g ih => exact h.elim
  | ask y g ih =>
    rcases y with x | z
    · exact absurd h.1 (by simp)
    · exact ⟨(Bool.toNat_le _).trans h.1, fun r => Law.calls_mono (ih r (h.2 r)) (by have := Bool.toNat_le (c (.inr z)); omega)⟩
theorem calls_congr {c c' : Q → Bool} (e : ∀ y, c y = c' y) {p : Prog Q R β} {n : ℕ} (h : Law.Calls c p n) :
    Law.Calls c' p n := by
  rwa [show c' = c from funext fun y => (e y).symm]
theorem calls_true {p : Prog (Q'' ⊕ Z₁) (Two R'' V₁) β} {n : ℕ} (h : Law.Calls (fun _ => true) p n) :
    Law.Calls (Sum.elim (fun _ => true) fun _ => true) p n :=
  calls_congr (c := fun _ => true) (fun y => by cases y <;> rfl) h
end

theorem comp_steps {I Q α I' Q' α' I'' Q'' α'' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' I'' R'' α'') (o : Q → Bool) (C : Q'' ⊕ L.Z ⊕ L'.Z → Bool)
    (m m' : Q' ⊕ L.Z → Bool) (a b K W : ℕ)
    (first : ∀ i, Law.Calls (fun _ => true) (L.first i) 0) (last : ∀ x s, Law.Calls (fun _ => true) (L.last x s) 0)
    (ha : ∀ x s, o x = false → Law.Calls m' (L.host x s) a) (hb : ∀ x s, o x = false → Law.Calls m (L.host x s) b)
    (hm : ∀ y t, m y = true → Law.Calls C (L'.inner L.V y t) K)
    (hn : ∀ y t, m y = false → Law.Calls C (L'.inner L.V y t) (m' y).toNat)
    (first' : ∀ i, Law.Calls C (right (V₀ := L.V) (L'.first i)) W)
    (last' : ∀ x t, Law.Calls C (right (V₀ := L.V) (L'.last x t)) W)
    (l : a + b * K ≤ W) : (L.comp L').Steps o C (fun _ => True) W := by
  have zero {γ : Type} {p : Prog (Q' ⊕ L.Z) (Two R' L.V) γ} (h : Law.Calls (fun _ => true) p 0) (t : L'.σ) :
      Law.Calls C (p.serve (L'.inner L.V) t) 0 :=
    Law.calls_mono (calls_serveW hm hn (Keygen.Cost.any h _) (Keygen.Cost.any h _) t) (by simp)
  refine ⟨fun i => spends_of ?_ (leaves_true _), fun x s hx _ => spends_of ?_ (leaves_true _), fun x s _ => ?_⟩
  · exact Law.calls_mono (calls_add (first' i) fun y => Law.calls_map.2 (zero (first y.1) y.2)) (by omega)
  · exact Law.calls_map.2 (Law.calls_mono (calls_serveW hm hn (ha x s.1 (by simpa using hx)) (hb x s.1 (by simpa using hx)) s.2) l)
  · exact Law.calls_mono (calls_add (zero (last x s.1) s.2) fun r => last' r.1 r.2) (by omega)

theorem marks_sign : Marks (T := T) (onBelow fun y => Light y || Loads y) 0 0 1 1 0 0 :=
  marks_none (fun _ => rfl) (fun _ => rfl) (fun _ _ => Bool.toNat_le _) (fun _ _ => Bool.toNat_le _) (fun _ _ _ => le_rfl)
    fun _ _ _ => le_rfl
theorem euf_quiet (y : Still.Call T) (hy : (y matches .adopt .. | .spare ..) = true) (t : (Still.Keygen.Shell.toEuf T).σ) :
    Law.Calls (onBelow fun _ => true) ((Still.Keygen.Shell.toEuf T).host y t) 0 := by
  have lowz {α : Type} (p : Still.Keygen.Low T α) : Law.Calls (onBelow fun _ => true) (Still.Keygen.Shell.low p) 0 :=
    calls_via (k := 0) (calls_false p) fun _ => calls_call _ le_rfl
  show Law.Calls _ (Still.Keygen.Shell.serve y t) 0
  unfold Still.Keygen.Shell.serve
  split
  · cases y <;> first | exact Law.calls_map.2 (calls_pure _) | simp at hy
  · refine calls_add (m := 0) (lowz _) fun o => ?_
    split
    · cases y <;> first | exact Law.calls_map.2 (calls_pure _) | simp at hy
    · cases y <;> first | exact Law.calls_map.2 (lowz _) | simp at hy
theorem eufShape (tl : Tools) : Shell.EufShape := by
  intro G T C' ld w fit
  have cnt := Moves.counts G T 7
  obtain ⟨erd, est, esg⟩ := Still.Keygen.Shell.eufShape G T C' ld w fit
  have R := (tl.solves _ _ _ _ _ _ _ _ _ (toStill T) _ _ _ _ _ cnt.1).2.1 _ _ _ _ _ (Still.Keygen.Shell.toEuf T) _ _ _ _ erd
  have hn : G.n ≤ G.width := Nat.le_add_right _ _
  have sw : Still.Keygen.work G w ≤ work G w := by simp only [work]; omega
  have ora (z : Ora T) (t : (Still.Keygen.Shell.toEuf T).σ) :
      (Still.Keygen.Shell.toEuf T).host (.ora z) t = (·, t) <$> Still.Keygen.Shell.refused (.ora z) := erd.host t (.ora z) rfl
  have wora (z : Ora T) := erd.weigh () (.ora z) 1 rfl
  refine ⟨⟨fun s x h => R.host s x h, fun t x k h => R.weigh ((), ()) x k h⟩, ?_, ?_⟩
  · refine comp_steps (toStill T) (Still.Keygen.Shell.toEuf T) Call.isOra _ (onBelow (!Still.Call.isOra ·)) (fun _ => true)
      (bound G 1 1 1 1 1 1) (bound G 0 0 1 1 1 1) (Still.Keygen.work G w) _ cnt.2.2.2.2.1 cnt.2.2.2.2.2
      (fun x s hx => host_calls marks_all 7 s x hx) (fun x s hx => host_calls marks_msgs 7 s x hx) ?_ ?_ ?_ ?_ ?_
    · rintro (y | z) t hy
      · exact calls_right' (Law.calls_iff.2 (est.host y t (by simpa using hy) trivial))
      · cases hy
    · rintro (y | z) t hy
      · cases y
        case ora z =>
          show Law.Calls _ (right ((Still.Keygen.Shell.toEuf T).host (.ora z) t)) _
          rw [ora]
          exact calls_right' (Law.calls_map.2 (calls_weigh_all (wora z) _))
        all_goals simp [Still.Call.isOra] at hy
      · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun i => calls_right' (Law.calls_mono (Law.calls_iff.2 (est.first i)) sw)
    · exact fun x t => calls_right' (Law.calls_mono (est.last x t trivial) sw)
    · have h2 : bound G 1 1 1 1 1 1 ≤ 6 * G.n + 10 := by simp only [bound]; omega
      have h3 : bound G 0 0 1 1 1 1 ≤ 2 := by simp only [bound]; omega
      have h4 := Nat.mul_le_mul h3 (le_refl (Still.Keygen.work G w))
      simp only [work, Still.Keygen.work] at h4 ⊢
      nlinarith [Nat.zero_le w, Nat.zero_le (G.n * (G.n + 1))]
  · refine comp_steps (toStill T) (Still.Keygen.Shell.toEuf T) Call.isOra _ (onBelow fun y => Light y || Loads y) (fun _ => false)
      0 (bound G 0 0 1 1 0 0) 1 1 cnt.2.2.2.2.1 cnt.2.2.2.2.2 (fun x s _ => calls_false _)
      (fun x s hx => host_calls marks_sign 7 s x hx) ?_ ?_ ?_ ?_ (by simp only [bound]; omega)
    · rintro (y | z) t hy
      · have : y.isOra = false := by cases y <;> simp_all [Light, Loads, Still.Call.isOra]
        exact calls_right' (Law.calls_iff.2 (esg.host y t (by simpa using this) trivial))
      · cases hy
    · rintro (y | z) t hy
      · cases y
        case ora z =>
          show Law.Calls _ (right ((Still.Keygen.Shell.toEuf T).host (.ora z) t)) _
          rw [ora]
          exact calls_right' (Law.calls_map.2 (calls_weigh_none (wora z) _))
        case adopt r q l => exact calls_right' (euf_quiet _ rfl t)
        case spare n o q => exact calls_right' (euf_quiet _ rfl t)
        all_goals simp [Light, Loads] at hy
      · exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun i => calls_right' (Law.calls_iff.2 (esg.first i))
    · exact fun x t => calls_right' (esg.last x t trivial)
end Rime.Estimates.Repair.Keygen
