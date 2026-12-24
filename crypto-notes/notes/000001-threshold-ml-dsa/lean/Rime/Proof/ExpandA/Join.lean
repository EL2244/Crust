import Rime.Proof.Bound.Bound
import Rime.Proof.ExpandA.Plan
import Rime.Proof.HashBytes.Join
open Rime.Recorded
noncomputable section
namespace Rime.Wide
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Bound Rime.Keygen
structure Steps : Prop where
  (top : Layers) (bytes : Whole.Steps) (hides : Hides') (exact : Exact) (plants : Plants) (slots : Slotting) (pass : Passing)
  (turn : Commutes)
theorem hidden_of {v : Gains} {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a)
    (h : Near a b (v.hideX 1 n (1 / 2 ^ 1400)) (v.hideE 1 n (1 / 2 ^ 1400))) (l : b ≤ x) : a ≤ hidden v n x :=
  chains.2.2.2 _ _ _ _ ha (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h)
variable (H : Steps) {G : Setting} {T : Signer G} {w : ℕ} {C' : PieceSet G} {ld : Party G} (f : Keygen.Fit T C' ld w)
  {rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ}
  (h : ∀ (weak : Bool) B v N, Pos v → v.Bounds Dealt.Call.isOra B → Sends Dealt.Call.isOra B N →
    (dealtGame T (if weak then .weak else .released) C').chance B ≤ rest weak B v N)
  {E : Notion G} {more : Gains → ℕ → ℝ} (four : ∀ B (u : Gains) N, u.Bounds Call.isOra B → Sends Call.isOra B N →
    (Recorded.game T E).chance B ≤ (Rime.game T .released).chance B + more u N)
include H f h in
theorem whole_le (c : Win) (A : Attacker T) {v : Gains} {N} (p : Pos v) (b : v.Bounds mark A) (n : Sends mark A N) :
    (Rime.game T c).chance ((toMat T).run A) ≤ whole T w C' ld rest c A v N := by
  obtain ⟨b₀, n₀⟩ := H.pass.1 _ _ _ _ Call.isOra Plain (.ora <| .a ·) (fun _ A => A) A v N (fun _ => rfl) b n
  have p₀ := pos_under p (· + 1) 0
  refine (H.top.key G T c C' ld w _ _ N f p₀ b₀ n₀).trans (H.top.grows G T c C' ld w _ _ N _ _ p₀ fun r _ => ?_)
  obtain ⟨b', n'⟩ := (H.pass.2 G T).2 C' ld w r A v N f b n
  have k (weak : Bool) := h weak _ _ _ (pos_under p _ _) b' n'
  change (dealtGame T c C').chance ((toDealt T C' ld r).run _) ≤ _
  rw [H.plants G T c C' ld r A f.count]
  cases c with
  | weak => simpa using k true
  | released => simpa using k false
  | strong => exact (H.top.two G T C' _).trans (add_le_add (by simpa using k false) (by simp))
include H f h four in
theorem under (A : Attacker T) {v : Gains} {N} (p : Pos v) (b : v.Bounds mark A) (n : Sends mark A N) :
    Under w E (whole T w C' ld rest) more A v N := by
  obtain ⟨b₀, n₀⟩ := H.pass.1 _ _ _ _ Call.isOra Plain (.ora <| .a ·) (fun _ A => A) A v N (fun _ => rfl) b n
  have k (l) (e : Whole.Ending l) {x} (hx : (Whole.typed l).chance ((toMat T).run A) ≤ x) :
      (game l).chance A ≤ hidden v (30 * calls G w N) x := by
    obtain ⟨σ, s⟩ := (H.slots G T C' ld w l f e).1
    exact hidden_of (chance_nonneg _ _) (H.hides _ _ _ _ _ _ _ _ _ _ _ _ A s v N b n)
      ((H.exact _ _ _ _ _ _ _ _ _ _ _ _ A s).trans_le hx)
  exact ⟨fun c => k _ (.inl ⟨c, rfl⟩) (whole_le H f h c A p b n),
    k _ (.inr ⟨E, rfl⟩) ((four _ _ N b₀ n₀).trans (add_le_add (whole_le H f h .released A p b n) le_rfl))⟩
include H f h four in
theorem underBoth {C : Whole.Coding T} (s : C.Sound) (z : Whole.Sizes C.w) (cl : Whole.Clean C) (few : Whole.Few T w) (A : Both C)
    {v : Gains} {N} (p : Pos v) (b : v.Bounds (Ask.isOra Whole.Ask.isOra) A) (n : Sends (Ask.isOra Whole.Ask.isOra) A N) :
    UnderBoth C w E (whole T w C' ld rest) more A v N := by
  obtain ⟨b₀, n₀⟩ := H.pass.1 _ _ _ _ Whole.Ask.isOra (Bare C) (.hash <| .a ·) (fun _ A => A) A v N (fun _ => rfl) b n
  obtain ⟨b₁, n₁⟩ := (H.pass.2 G T).1 C A v N b n
  obtain ⟨b₂, n₂⟩ := H.pass.1 _ _ _ _ Call.isOra Plain (.ora <| .a ·) (fun _ A => A) _ v N (fun _ => rfl) b₁ n₁
  have u := Whole.under H.bytes (whole := false) (E := E) (terms := fun c B _ => (Rime.game T c).chance B)
    (tag := fun B _ => (Recorded.game T E).chance B) s z cl f few (pos_under p (· + 1) 0) b₀ n₀ fun _ _ _ _ _ => ⟨fun _ => le_rfl, le_rfl⟩
  simp only [Whole.Under, H.turn G T C A] at u
  have k (l) (e : Whole.Ending l) {x} (hx : (Whole.game C false l).chance
      ((narrow _ Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A).run A) ≤ x) :
      (both C l).chance A ≤ hidden v (30 * calls G w N) x := by
    obtain ⟨σ, s⟩ := (H.slots G T C' ld w l f e).2 C
    exact hidden_of (chance_nonneg _ _) (H.hides _ _ _ _ _ _ _ _ _ _ _ _ A s v N b n)
      ((H.exact _ _ _ _ _ _ _ _ _ _ _ _ A s).trans_le hx)
  exact ⟨fun c => k _ (.inl ⟨c, rfl⟩) ((u.1 c).1.trans (add_le_add (whole_le H f h c _ p b₁ n₁) le_rfl)),
    k _ (.inr ⟨E, rfl⟩) (u.2.trans (add_le_add ((four _ _ N b₂ n₂).trans (add_le_add (whole_le H f h .released _ p b₁ n₁) le_rfl)) le_rfl))⟩
include H
theorem bound : Bound := by
  have a : ∀ ℓ ∈ lines, ℓ.n ≤ 5 := by decide
  have a' : ∀ ρ ∈ allowed, ρ.n ≤ 5 := by decide +kernel
  have B := H.bytes
  refine ⟨fun ℓ hl W C' ld x f ok => ?_, fun ρ hl W C' ld x f ok => ?_⟩
  · have four := fun B (u : Gains) (N : ℕ) (_ : u.Bounds Call.isOra B) (_ : Sends Call.isOra B N) => (H.top.fourOpen ℓ W B).trans_eq (add_zero _).symm
    exact ⟨fun A v N p n => under H (fitOpen hl f) (opened_le H.top hl f ok) four A p.1 p.2 n, fun w A v N i p n =>
      underBoth H (fitOpen hl f) (opened_le H.top hl f ok) four (B.sounds.1 ℓ hl W w i.1 i.2.2)
        ⟨i.1, i.2.1, a ℓ hl, by change w.pre.length ≤ 16; rw [i.2.2]; decide⟩ (B.cleans.1 ℓ hl W w)
        (Whole.few_mono (B.rares.1 ℓ W) (by unfold Sess.work; omega)) A p.1 p.2 n⟩
  · exact ⟨fun A v N p n => under H (fitMasked hl f) (masked_le H.top hl f ok) (H.top.fourMasked ρ W) A p.1 p.2 n, fun w A v N i p n =>
      underBoth H (fitMasked hl f) (masked_le H.top hl f ok) (H.top.fourMasked ρ W) (B.sounds.2 ρ hl W w i.1 i.2.2)
        ⟨i.1, i.2.1, a' ρ hl, i.2.2.short⟩ (B.cleans.2 ρ hl W w i.2.2.short)
        (Whole.few_mono (B.rares.2.1 ρ W) (by unfold Share.work; nlinarith)) A p.1 p.2 n⟩
theorem each_of {P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P o A v → Pos v ∧ v.Bounds o A) : Each P :=
  ⟨fun ℓ hl W C' ld x f ok => let t := (bound H).1 ℓ hl W C' ld x f ok
    ⟨fun A v N p => t.1 A v N (h _ _ _ _ _ A v p), fun w A v N i p => t.2 w A v N i (h _ _ _ _ _ A v p)⟩,
   fun ρ hl W C' ld x f ok => let t := (bound H).2 ρ hl W C' ld x f ok
    ⟨fun A v N p => t.1 A v N (h _ _ _ _ _ A v p), fun w A v N i p => t.2 w A v N i (h _ _ _ _ _ A v p)⟩⟩
theorem counted_of : Counted := each_of H fun _ _ _ _ _ A _ ⟨q, e, c⟩ => e ▸ ⟨pos_counted q, (H.top.tools.meets _ _ _ _ _).1 A q c⟩
theorem quantum_of : Quantum := each_of H fun _ _ _ _ _ _ _ ⟨F, q, d, h, e, e', c⟩ =>
  e ▸ e' ▸ ⟨pos_quantum q d h, (H.top.tools.meets _ _ _ _ _).2 F q d h c⟩
end Rime.Wide
