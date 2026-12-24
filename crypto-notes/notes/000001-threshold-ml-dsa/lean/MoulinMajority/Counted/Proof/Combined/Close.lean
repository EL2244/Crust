import MoulinMajority.Counted.Proof.Combined.Over
import MoulinMajority.Counted.Proof.Coordinator.TopClose
import MoulinMajority.Counted.Proof.Coordinator.TopSpread
open Cost Cost.Circuit MoulinMajority.Counted.Cheaters MoulinMajority.Counted.Forgery MoulinMajority.Counted.Forgery.Close
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace MoulinMajority.Counted.Combined
def More (c' c : ℕ → ℕ) : Prop := ∀ j < 5, ∀ i < 64, 48 ≤ i →
  if i = 48 ∨ i = 51 then c' (i + 16 * j) + 20 ≤ c (i + 16 * j) else c' (i + 16 * j) = c (i + 16 * j)
namespace Close
open Classical Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open MoulinMajority.OnBytes (Play Aim Question)
open MoulinMajority.Counted.Cheaters (playPort wrap Prices join_low sim_then)
open MoulinMajority.Counted.Forgery.Close (keep seen run_keep)
open Cost.Circuit (toState keyBits)
open scoped ENNReal
variable {G : Setup} {α I' Q' α' : Type} {R' : Q' → Type} {E : Library} {δ : ℝ≥0∞}

theorem more {c' c : ℕ → ℕ} (h : More c' c) : Close.More c' c ∧ ∀ j < 5, c' (48 + 16 * j) + 20 ≤ c (48 + 16 * j) ∧
    c' (51 + 16 * j) + 20 ≤ c (51 + 16 * j) :=
  ⟨fun j hj i a b => by have := h j hj i a b; split_ifs at this ⊢ <;> omega, fun j hj =>
    ⟨by simpa using h j hj 48 (by omega) le_rfl, by simpa using h j hj 51 (by omega) (by omega)⟩⟩
theorem more_units {c' c : ℕ → ℕ} (h : More c' c) (j : ℕ) (hj : j < 5) (a g ℓ p : ℕ) :
    units c' a g j ℓ p + 8 ≤ units c a g j ℓ p := by
  have := ((more h).2 j hj).2
  simp (disch := omega) only [units, (more h).1.same hj]; omega
instance : ∀ u : Call G, Inj (Reply u) := fun
  | .inl u => inferInstanceAs (Inj u.Reply) | .inr (.inl _) => inferInstanceAs (Inj (Option Unit))
  | .inr (.inr _) => inferInstanceAs (Inj (Option (Question G)))

abbrev lowView : Code := .comp .snd .snd
def wrapping (M : Reduction) (a : Code) : Reduction :=
  ⟨.comp (Close.keep lowView) M.first, wrap a, .comp (Close.keep lowView) (.comp M.host toState), .comp M.last toState⟩
theorem size_wrapping (M : Reduction) (a : Code) : (wrapping M a).size ≤ M.size + a.size + 80 := by
  simp only [wrapping, Close.keep, Reduction.size, Code.size]; omega
theorem run_low (w : Val) : run E (Close.keep lowView) w = pure (pair w.fst (pair w.snd w.snd.snd.snd), 9) := rfl
variable [Data I'] [Data Q'] [∀ x, Data (R' x)] [Data α'] [Nonempty α'] [Inj Q'] [Inj α'] {z : ℕ → Search G}
  {U : Layer (Party G → Bytes) (Play.Reply (G := G)) Aim (Party G → Bytes) (Call.Reply (G := G)) α}
  {F : Layer (Party G → Bytes) (Call.Reply (G := G)) α I' R' α'} {e₀ : U.Z → ℕ × Val} {n₀ : (u : U.Z) → Val → U.V u}
  {e : F.Z → ℕ × Val} {n : (u : F.Z) → Val → F.V u} {S₀ : ℕ → Cost.Rep U.σ} {S : ℕ → Cost.Rep F.σ} {f start out b b' d : ℕ} {c c₀ : ℕ → ℕ}
  {M : Reduction} {a : Code} {x : Caps} {y : Cheaters.Prices} {ans : F.σ → (u : Forgery.Call G) → Prog (Q' ⊕ F.Z) (Two R' F.V) u.Reply}
  {view : Val → Val} {φ : Shape} {Φ : Val → ℕ} {below : Bool}
theorem moves {W : Layer (Party G → Bytes) (Play.Reply (G := G)) Aim I' R' α'} {J S rI rα rI' rα' o o' ans}
    (C : Cert' E δ M Play.isOra W (playPort z x.B x.M ⟨f, 0, 0, 0⟩) J S rI rα rI' rα' start o o')
    (u : Call G) (hu : ¬ u.isOra) (hg : (code u).size ≤ x.B) (hw : ¬ Wide u) {s t k} (hS : S k s t) {m : ℕ} (l : Cheaters.wide G x.M ≤ m) :
    Sim δ J (fun o (v : Val × ℕ) g => sized m o.1 v.1.fst ∧ ∃ k', S k' o.2 v.1.snd ∧ v.2 + g + k' ≤ f + k)
      ((top z W ans).host u s) (run E M.host (pair (code u) t)) := by
  have go (p : Play G) (hp : ¬ p.isOra) (hc : (playPort z x.B x.M ⟨f, 0, 0, 0⟩).call p (.inl (code u))) {r : Cost.Rep p.Reply}
      (hr : ∀ o w, (playPort z x.B x.M ⟨f, 0, 0, 0⟩).reply p o w → r o w) :
      Sim δ J (fun o (v : Val × ℕ) g => r o.1 v.1.fst ∧ ∃ k', S k' o.2 v.1.snd ∧ v.2 + g + k' ≤ f + k)
        (W.host p s) (run E M.host (pair (code u) t)) :=
    (C.host p _ s t k hp hc hS).mono fun o v g ⟨h1, h2⟩ => ⟨hr _ _ h1, h2⟩
  have move (p : ByteMove G) (hp : ¬ p.isOra) (e : code u = pair (num 0) (code p)) :
      (playPort z x.B x.M ⟨f, 0, 0, 0⟩).call (.inl (.inr p)) (.inl (code u)) :=
    ⟨congrArg _ e, hp, le_trans (by rw [e]; simp only [Val.size]; omega) hg⟩
  have up {γ : Type} [Data γ] {m' : ℕ} (l : m' ≤ m) (o : γ) (w : Val) (h : sized m' o w) : sized m o w := ⟨h.1, h.2.trans l⟩
  have l' : 2 ^ 38 ≤ m := by simp only [Cheaters.wide] at l; omega
  rcases u with u | w | b
  · cases u with
    | committee ρ d => exact go (.inl (.inr (.committee ρ d))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | outside h ct u i j v w => exact go (.inl (.inr (.outside h ct u i j v w))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | start j d => exact go (.inl (.inr (.start j d))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | reply c u v => exact go (.inl (.inr (.reply c u v))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | abort c => exact go (.inl (.inr (.abort c))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | sign c d => exact go (.inl (.inr (.sign c d))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | hedge u j => exact go (.inl (.inr (.hedge u j))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | refused c o => exact go (.inl (.inr (.refused c o))) Bool.false_ne_true (move _ Bool.false_ne_true rfl) (up l')
    | _ => exact absurd rfl hu
  · exact go (.inl (.inl w)) Bool.false_ne_true ⟨rfl, hg⟩ (up (by omega))
  · exact go (.inr (b.up z)) Bool.false_ne_true ⟨b, rfl, rfl, hg, hw⟩ (up l)
theorem kept {S' rI rα rI' rα' o o'}
    (C : Cert' E δ M Play.isOra (U.comp F) (playPort z x.B x.M ⟨f, 0, 0, 0⟩) (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n))
      (twice' S₀ (seen view S')) rI rα rI' rα' start o o') {j s t t₀} (hS : twice' S₀ (seen view S') j s t) (ht : t.snd = pair t₀ (view t₀))
    (h1 : φ.Writes keyBits (num 0) (view t₀) (Φ t₀)) (h2 : Φ t₀ < Counted.room x c)
    (h3 : ∀ j' s' t', S' j' s' t' → ∃ i, φ.Writes keyBits (view t₀) (view t') i ∧ i + Φ t₀ ≤ d + Φ t') (c6 : d < c 6) :
    Kept (G := G) x E c R' (wrapping M a) (beside' φ) (fun w => Φ w.fst.snd.fst + 1) (pair t t.snd.snd) := by
  have e₁ : Φ (pair t t.snd.snd).fst.snd.fst = Φ t₀ := by change Φ t.snd.fst = _; rw [ht]; rfl
  have e₂ : t.snd.snd = view t₀ := by rw [ht]; rfl
  refine ⟨?_, ?_, fun u hu hg hw => ?_⟩
  · beta_reduce; rw [e₁, e₂]; exact ⟨0, Nat.succ_pos _, trivial, h1⟩
  · beta_reduce; rw [e₁]; exact h2
  have B := (moves (ans := fun _ _ => pure (Classical.ofNonempty)) C u hu hg hw hS le_rfl).ends low_grounded 0
  change Ends _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _) _
  rw [run_state, ends_bind, ends_bind]
  refine ends_mono ?_ B
  rintro r i ⟨o, g, ⟨-, k, ⟨_, k', -, -, t', h4, h5⟩, -⟩, -⟩
  obtain ⟨w, h6, h7⟩ := h3 k' _ _ h4
  change Ends _ _ _ _ (Prog.bind (run E (Close.keep lowView) r.1) _) _
  rw [run_low]
  refine ⟨w + 1, ⟨0, Nat.succ_pos _, trivial, ?_⟩, ?_⟩
  · change φ.Writes keyBits t.snd.snd r.1.snd.snd.snd w
    rw [e₂, h5]; exact h6
  · change w + 1 + (Φ (pair t t.snd.snd).fst.snd.fst + 1) ≤ c 6 + (Φ r.1.snd.snd.fst + 1)
    rw [e₁, h5]; change _ ≤ c 6 + (Φ t' + 1); omega
theorem bounded (C : Cert' E δ M Play.isOra (U.comp F) (playPort z x.B x.M ⟨f, 0, 0, 0⟩)
      (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n)) (twice' S₀ (seen view S)) hostKeys (sized x.B)
      (sized (2 ^ 20 + 2 ^ 16 * G.n)) (sized b') start (fun _ => out) fun _ => 0)
    (flat : ∀ u s, u.isOra → F.host u s = (·, s) <$> ans s u)
    (ha : ∀ j s t, S j s t → Answers E y.toPrices c₀ b e n (ans s) a below φ (view t)) (room : More c₀ c)
    (c1 : 2 ^ 48 ≤ c 1) (c2 : 2 ^ 18 ≤ c 2) (c46 : 2 ^ 16 ≤ c 46) :
    Bounded E δ (wrapping M a) Call.isOra (fun u => (code u).size ≤ x.B ∧ ¬ Wide u) (fun o => (code o).size ≤ x.B)
      (top z (U.comp F) fun s u => right (Prod.fst <$> F.host u s.2))
      (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n)) (seen (·.snd.snd) (twice' S₀ (seen view S))) (2 ^ 20 + 2 ^ 16 * G.n)
      (start + 10 + (2 ^ 20 + 2 ^ 16 * G.n)) (c 1 + c 2 * G.n + c 46 * (x.M + 1)) (c 1)
      (fun u => Forgery.steps y.toPrices c u.kind (code u).size) (f + 16 + x.B) (out + 6 + x.B + b') := by
  have l2 := Nat.mul_le_mul_right G.n c2
  have l6 := Nat.mul_le_mul_right (x.M + 1) c46
  refine ⟨by omega, fun i hi => ?_, ?_, ?_, ?_⟩
  · change Sim _ _ _ _ (Prog.bind (run E M.first (code i)) _)
    refine (C.first i _ ⟨rfl, hi⟩).right _ ?_
    rintro u v g ⟨h1, k, h2, h3⟩
    exact ⟨⟨(keys_sized h1).1, (keys_sized h1).2.trans (by omega)⟩, k, ⟨_, h2, rfl⟩, by dsimp only; omega⟩
  · rintro (u | u) s _ k hu ⟨t, ⟨k₁, k₂, -, -, t₀, hS, ht⟩, rfl⟩
    swap
    · cases hu
    have e₁ : (top z (U.comp F) fun s u => right (Prod.fst <$> F.host u s.2)).host (.inl u) s =
        (·, s) <$> right (Prod.fst <$> F.host u s.2) := by cases u <;> first | rfl | cases hu
    have e₂ : Prod.fst <$> F.host u s.2 = ans s.2 u := by rw [flat u _ hu]; exact (bind_bind _ _ _).trans (Sim.bind_ret _)
    have e₃ : t.snd.snd = view t₀ := by rw [ht]; rfl
    rw [e₁, e₂]
    dsimp only
    rw [e₃]
    have := Sim.at' (join_low (U := callPort (G := G) 0 ⟨0, 0, 0, 0⟩) (e := e₀) (n := n₀))
      (Sim.lower' (ontoPort E (callPort (G := G) 0 ⟨0, 0, 0, 0⟩) 64 e₀ n₀) ((ha _ _ _ hS).1 u hu))
    refine sim_then (j := 7) rfl (this.left _ ?_)
    rintro r v g ⟨h1, h2⟩
    have k5 := kind_lt hu
    have := ((more room).2 _ k5).1
    have := Nat.mul_le_mul_left (c (49 + 16 * u.kind)) (show (code u).size ≤ (code u).size + 2 by omega)
    have := Nat.mul_le_mul_left y.g (show c (50 + 16 * u.kind) + 2 * ((code u).size / 1088) ≤
      c (50 + 16 * u.kind) + 2 * (((code u).size + 2) / 1088) by omega)
    refine ⟨⟨h1.1, h1.2.trans (by omega)⟩, rfl, ?_⟩
    change 7 + v.2 + 1 + (1 + (code u).size + 1) + g ≤ Forgery.steps y.toPrices c u.kind (1 + (code u).size + 1)
    simp (disch := omega) only [Forgery.steps, (more room).1.same k5] at h2 ⊢
    rw [show 1 + (code u).size + 1 = (code u).size + 2 by omega]; omega
  · rintro u s _ k hu ⟨hg, hw⟩ ⟨t, hS, rfl⟩
    change Sim _ _ _ _ (Prog.bind (run E (.comp M.host toState) _) _)
    rw [run_state]
    refine ((moves C u hu hg hw hS (m := c 1 + c 2 * G.n + c 46 * (x.M + 1)) (by simp only [Cheaters.wide]; omega)).right' _).right _ ?_
    rintro o _ g ⟨r, ⟨h1, k', h2, h3⟩, rfl⟩
    exact ⟨h1, k', ⟨_, h2, rfl⟩, by dsimp only; omega⟩
  · rintro o s _ k ho ⟨t, hS, rfl⟩
    refine (congrArg (Sim δ _ _ _) (run_state E M.last _ t _)).mpr ((C.last o _ s t k ⟨rfl, ho⟩ hS).right _ ?_)
    rintro r v g ⟨h1, h2⟩
    exact ⟨h1.1, by have := h1.2; dsimp only at h2 ⊢; omega⟩
theorem costed (C : Cert' E δ M Play.isOra (U.comp F) (playPort z x.B x.M ⟨f, 0, 0, 0⟩)
      (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n)) (twice' S₀ (seen view S)) hostKeys (sized x.B)
      (sized (2 ^ 20 + 2 ^ 16 * G.n)) (sized b') start (fun _ => out) fun _ => 0)
    (he : Injective (Sum.elim e₀ e)) (hm : ∀ u, (E.law (Sum.elim e₀ e u).1 (Sum.elim e₀ e u).2).map (joint n₀ n u) = (U.comp F).ν u)
    (flat : ∀ u s, u.isOra → F.host u s = (·, s) <$> ans s u)
    (ha : ∀ j s t, S j s t → Answers E y.toPrices c₀ b e n (ans s) a below φ (view t))
    (hw : ∀ j s t, S j s t → (φ.fill (view t)).Holds (view t) ∧ φ.Writes keyBits (num 0) (view t) (Φ t) ∧ Φ t < Counted.room x c ∧
      ∃ S' j', Cert' E δ M Play.isOra (U.comp F) (playPort z x.B x.M ⟨f, 0, 0, 0⟩) (Port.low E R' (2 ^ 14) (Sum.elim e₀ e) (joint n₀ n))
        (twice' S₀ (seen view S')) hostKeys (sized x.B) never (sized b') start (fun _ => out) (fun _ => 0) ∧ S' j' s t ∧
        ∀ j'' s' t', S' j'' s' t' → ∃ i, φ.Writes keyBits (view t) (view t') i ∧ i + Φ t ≤ d + Φ t')
    (room : More c₀ c) (hb : b ≤ (Counted.room x c).size) {mk : Val → Bool} {q : ℕ} (plain : Cost.Plain mk a q)
    (hmk : ∀ u : Q', mk (code u) → below) (c0 : (wrapping M a).size + 16 * φ.text + 32 ≤ c 0)
    (c1 : 2 ^ 48 ≤ c 1) (c2 : 2 ^ 18 ≤ c 2) (c3 : q ≤ c 3) (c6 : d < c 6) (c46 : 2 ^ 16 ≤ c 46) {T : ℕ}
    (hT : start + 10 + (2 ^ 20 + 2 ^ 16 * G.n) + x.M * (f + 16 + x.B) + (out + 6 + x.B + b') ≤ T) {A : Adversary G} (hA : Brief x A) :
    Costed x E c A (wrapping M a) I' R' α' T (fun u => Forgery.steps y.toPrices c u.kind (code u).size) below ∧
      ∀ i : I', (code i).size ≤ 2 ^ 20 + 2 ^ 16 * G.n → Cost.Close (2 ^ 14) (δ * T)
        ((top z (U.comp F) fun s u => right (Prod.fst <$> F.host u s.2)).run A i) (runs E A (wrapping M a) I' R' α' i) := by
  obtain ⟨h1, h2⟩ := (bounded C flat ha room c1 c2 c46).sound (A := A) (N := x.M) Lands.rfl he hm
    (fun i => Within.of_calls (bad := fun u => !u.isOra ∧ (x.B < (code u).size ∨ Wide u)) (fun u h h' => by simp_all)
      (hA.1 i) (hA.2 i).1 (hA.2 i).2) hT
  refine ⟨⟨beside' φ, fun w => Φ w.fst.snd.fst + 1, by rw [text_beside']; omega, h1 ?_, (wrapping M a).pointwise _
    (Cost.Plain.mono (m := mk) (c := wrap a) inferInstance (by simpa using c3)) hmk⟩, h2⟩
  rintro j s _ ⟨t, ⟨k₁, k₂, -, g₁, t₀, hS, ht⟩, rfl⟩ hq
  obtain ⟨w1, w2, w3, S', j', C', w4, w5⟩ := hw _ _ _ hS
  have e₂ : t.snd.snd = view t₀ := by rw [ht]; rfl
  refine ⟨hq, kept C' ⟨k₁, j', rfl, g₁, t₀, w4, ht⟩ ht w2 w3 w5 c6, fun i hi a' ha' g u u' u'' => ?_⟩
  dsimp only
  rw [e₂]
  obtain ⟨r, r1, r2⟩ := lay_wrap (v := t) ((ha _ _ _ hS).2 i hi a' (hb.trans ha') g u u' u'')
  exact ⟨⟨rfl, w1⟩, r, r1, fun d => (r2 d).trans (more_units room i hi ..)⟩
end Close
end MoulinMajority.Counted.Combined
