import IncrementalProofs.ProtocolPf
/-! Formats: accepted proofs have exactly R messages of the level's type; prefixes are countable;
coins are bit strings. -/
open Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
section
variable {A Qy A' Qy' : Type} (a : A ↪ A') (g : Qy → Qy') {pd : Qy'} {a0 : A}
/-- off the range of a every message is rejected; accepted paths have exactly n messages -/
def Prot.Fmt : Prot A' Qy' → ℕ → Prop
  | .acc, n => n = 0
  | .rej, _ => True
  | .msg _ k, n => 0 < n ∧ ∀ m, (m ∉ Set.range a → k m = .rej) ∧ Fmt (k m) (n-1)
  | @Prot.coin _ _ _ _ _ k, n => ∀ c, Fmt (k c) n
theorem pad_fmt : ∀ n, (pad pd (a a0) n).Fmt a n
  | 0 => rfl
  | n+1 => ⟨Nat.succ_pos _, fun m => ⟨fun h => if_neg fun e => h ⟨_, e.symm⟩, by
      dsimp only; split
      · exact pad_fmt n
      · trivial⟩⟩
theorem zip_fmt : ∀ (f : Frag Unit) (qt : QT A Qy) n κ, Cnt f n κ → (zip pd (a a0) f (qt.map a g) n).Fmt a n
  | .ret _, _, _, _, _ => by rw [zip]; exact pad_fmt a _
  | .rej, _, _, _, _ => by simp [zip, Prot.Fmt]
  | .msg M k, .done, _, _, _ => by simp [zip, QT.map, Prot.Fmt]
  | .msg M k, .coin _ _, _, _, _ => by simp [zip, QT.map, Prot.Fmt]
  | .msg M k, .q M' e Q nx, n, _, h => by
      rw [QT.map, zip]; split
      · refine ⟨h.1, fun m => ⟨fun h => dif_neg fun ⟨x, e'⟩ => h ⟨_, e'⟩, ?_⟩⟩
        dsimp only; split
        · exact zip_fmt _ _ _ _ (h.2 _)
        · trivial
      · trivial
  | @Frag.coin _ C i j k, .done, _, _, _ => by simp [zip, QT.map, Prot.Fmt]
  | @Frag.coin _ C i j k, .q _ _ _ _, _, _, _ => by simp [zip, QT.map, Prot.Fmt]
  | @Frag.coin _ C i j k, .coin C' k', n, κ, h => by
      rw [QT.map, zip]; split
      · exact fun c => zip_fmt _ _ _ _ (h.2 c)
      · trivial
theorem fmt_acc : ∀ (p : Prot A' Qy') n τ, p.Fmt a n → p.fr.res τ = some () →
    (p.msgs τ).length = n ∧ ∀ m ∈ p.msgs τ, m ∈ Set.range a
  | .acc, _, _, h, _ => ⟨h.symm, by simp [Prot.msgs]⟩
  | .rej, _, _, _, h => by cases h
  | .msg _ k, n, ⟨m, τ⟩, h, r => by
      obtain ⟨h1, h2⟩ := fmt_acc (k m) _ τ (h.2 m).2 r
      refine ⟨by have := h.1; simp only [Prot.msgs, List.length_cons]; omega,
        List.forall_mem_cons.2 ⟨by_contra fun x => ?_, h2⟩⟩
      have e := (h.2 m).1 x
      have : ∀ (p : Prot A' Qy') (τ : p.fr.Tr), p = .rej → p.fr.res τ ≠ some () := by
        rintro _ _ rfl h; cases h
      exact this _ τ e r
  | @Prot.coin _ _ _ _ _ k, n, ⟨c, τ⟩, h, r => fmt_acc (k c) n τ (h c) r
theorem sigma_count {ι B : Type} {T : B → Type} [Countable ι] (f : ι → B) (h : ∀ b, Countable (T b))
    (h' : ∀ b ∉ Set.range f, IsEmpty (T b)) : Countable (Σ b, T b) :=
  Function.Surjective.countable (f := fun x : Σ i, T (f i) => (⟨f x.1, x.2⟩ : Σ b, T b)) fun ⟨b, t⟩ => by
    obtain ⟨i, rfl⟩ : b ∈ Set.range f := by_contra fun x => (h' b x).false t
    exact ⟨⟨i, t⟩, rfl⟩
theorem fmt_count [Countable A] : ∀ (p : Prot A' Qy') n, p.Fmt a n → Countable p.fr.Node
  | .acc, _, _ => inferInstanceAs (Countable Empty)
  | .rej, _, _ => inferInstanceAs (Countable Empty)
  | .msg _ k, _, h => sigma_count (T := fun m => (k m).fr.Node) a (fun m => fmt_count _ _ (h.2 m).2)
      fun m x => by rw [(h.2 m).1 x]; exact inferInstanceAs (IsEmpty Empty)
  | @Prot.coin _ _ C _ _ k, _, h =>
      have := fun c => fmt_count _ _ (h c)
      inferInstanceAs (Countable (Option (Σ c : C, (k c).fr.Node)))
end
section
variable {Fi Cf : Type} {Qy A : ℕ → Type} {G : ∀ J, QSyn (Qy J) (A J)} {L : ℕ} {F : Fi → Cf → Cf}
  {R : ℕ → ℕ → ℕ} {ε : ℝ} (Λ : ∀ φ J, Lvl (G J) ε L (F φ) J (R J))
theorem protG_fmt (X) : (protG Λ X).Fmt (inA G X.J) (R X.J X.j) := by
  unfold protG; split
  · exact zip_fmt _ _ _ _ _ _ ((Λ _ _).cnt _ _ _ _ _ ‹wfG _ _ _ _ _ ∧ _›.1.1)
  · trivial
theorem protG_acc (X τ) (h : (protG Λ X).fr.res τ = some ()) :
    ((protG Λ X).msgs τ).length = R X.J X.j ∧ ∀ m ∈ X.y :: (protG Λ X).msgs τ, m ∈ Set.range (inA G X.J) := by
  obtain ⟨h1, h2⟩ := fmt_acc _ _ _ τ (protG_fmt Λ X) h
  refine ⟨h1, List.forall_mem_cons.2 ⟨by_contra fun x => ?_, h2⟩⟩
  have : ∀ (p : Prot (∀ J, A J) (∀ J, Qy J)) (τ : p.fr.Tr), p = .rej → p.fr.res τ ≠ some () := by
    rintro _ _ rfl h; cases h
  exact this _ τ (if_neg fun y => x ⟨_, y.2.symm⟩) h
theorem dom_count [Countable Fi] [Countable Cf] [∀ J, Countable (A J)]
    (h : ∀ φ J j, Countable {Q // (Λ φ J).wf j Q}) : Countable (Σ X, (protG Λ X).fr.Node) := by
  refine sigma_count (ι := Σ (φ : Fi) (J j : ℕ), Cf × {Q // (Λ φ J).wf (j+1) Q} × Cf × A J)
    (fun ⟨φ, J, j, c, Q, c', y⟩ => ⟨φ, J, j, c, inQ G J Q, c', inA G J y⟩)
    (fun X => fmt_count _ _ _ (protG_fmt Λ X)) fun X x => ?_
  rw [protG, if_neg]; exact inferInstanceAs (IsEmpty Empty)
  intro y; apply x
  refine ⟨⟨X.F, X.J, X.j, X.c, ⟨_, y.1.1⟩, X.c', X.y X.J⟩, ?_⟩
  dsimp only; rw [← y.2, ← y.1.2]
end
theorem Qr.wf_count {K W : Type} [Field K] [Fintype K] [AddCommGroup W] [Module K W] [Finite W]
    {nb N lam J δ j : ℕ} : Countable {Q : Qr K W nb N // Qr.wf lam J δ j Q} := by
  refine Function.Injective.countable (f := fun Q => (fun k : Fin (bits lam J) => (Q.1.p k, Q.1.th k),
    Q.1.on, Q.1.C, Q.1.b, Q.1.line)) ?_
  rintro ⟨⟨p, _, _, _, _, t⟩, h⟩ ⟨⟨p', _, _, _, _, t'⟩, h'⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e, rfl, rfl, rfl, rfl⟩ := e
  have : ∀ k, p k = p' k ∧ t k = t' k := fun k => by
    by_cases hk : k < bits lam J
    · exact Prod.mk.inj (congrFun e ⟨k, hk⟩)
    · exact ⟨(h.2.2.2.2.2.2.1 k (by omega)).trans (h'.2.2.2.2.2.2.1 k (by omega)).symm,
        (h.2.2.2.2.2.2.2.1 k (by omega)).trans (h'.2.2.2.2.2.2.2.1 k (by omega)).symm⟩
  obtain rfl : p = p' := funext fun k => (this k).1
  obtain rfl : t = t' := funext fun k => (this k).2
  rfl

/-- every coin space on every path satisfies p -/
def Frag.Cz {α} (p : Type → Prop) : Frag α → Prop
  | .ret _ => True
  | .rej => True
  | .msg _ k => ∀ m, Cz p (k m)
  | @Frag.coin _ C _ _ k => p C ∧ ∀ c, Cz p (k c)
variable {p : Type → Prop}
theorem Frag.Cz.bind {α β} {g : α → Frag β} : ∀ {f : Frag α}, Cz p f → (∀ x, Cz p (g x)) → Cz p (f.bind g)
  | .ret x, _, hg => hg x
  | .rej, _, _ => trivial
  | .msg _ _, h, hg => fun m => (h m).bind hg
  | @Frag.coin _ _ _ _ _, h, hg => ⟨h.1, fun m => (h.2 m).bind hg⟩
theorem Frag.Cz.check {α} {c : Prop} {f : Frag α} (h : Cz p f) : Cz p (check c f) := by
  unfold Frag.check; split
  · exact h
  · trivial
theorem Frag.Cz.node {α} : ∀ (f : Frag α) (x : f.Node), Cz p f → p (f.Coin x)
  | .msg _ k, ⟨m, x⟩, h => node (k m) x (h m)
  | @Frag.coin _ _ _ _ _, none, h => h.1
  | @Frag.coin _ _ _ _ k, some ⟨c, x⟩, h => node (k c) x (h.2 c)
theorem pad_cz {A Qy} {pd : Qy} {a0 : A} : ∀ n, Cz p (pad pd a0 n).fr
  | 0 => trivial
  | n+1 => fun m => by
      dsimp only; split
      · exact pad_cz n
      · trivial
theorem zip_cz {A Qy} {pd : Qy} {a0 : A} : ∀ (f : Frag Unit) qt n, Cz p f → Cz p (zip pd a0 f qt n).fr
  | .ret _, _, _, _ => by rw [zip]; exact pad_cz _
  | .rej, _, _, _ => by simp [zip, Prot.fr, Cz]
  | .msg M k, .done, _, _ => by simp [zip, Prot.fr, Cz]
  | .msg M k, .coin _ _, _, _ => by simp [zip, Prot.fr, Cz]
  | .msg M k, .q M' e Q nx, n, h => by
      rw [zip]; split
      · intro a; dsimp only; split
        · exact zip_cz _ _ _ (h _)
        · trivial
      · trivial
  | @Frag.coin _ C i j k, .done, _, _ => by simp [zip, Prot.fr, Cz]
  | @Frag.coin _ C i j k, .q _ _ _ _, _, _ => by simp [zip, Prot.fr, Cz]
  | @Frag.coin _ C i j k, .coin C' k', n, h => by
      rw [zip]; split
      · exact ⟨h.1, fun c => zip_cz _ _ _ (h.2 c)⟩
      · trivial
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
section
variable {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] (h : p K)
include h
theorem cz_lin {D} : ∀ a (W : (Fin a → K) → K) (z : V), Cz p (lin D a W z)
  | 0, _, _ => fun _ => .check trivial
  | a+1, _, _ => fun _ => .check ⟨h, fun _ => (cz_lin a _ _).bind fun _ => trivial⟩
theorem cz_linR {D lam n} (W : Pt K lam n → K) (z : V) :
    Cz p (linR D n W z) := (cz_lin h _ _ _).bind fun _ => trivial
theorem cz_sc0 (q : V → V') : ∀ a (th : Ten K a) y, Cz p (sc0 q a th y)
  | 0, _, _ => fun _ => .check trivial
  | a+1, _, _ => fun _ => .check ⟨h, fun _ => (cz_sc0 q a _ _).bind fun _ => trivial⟩
theorem cz_sc (q : V → V') : ∀ a b (th : Ten K a) y, Cz p (sc q a b th y)
  | 0, _, _, _ => by unfold sc; exact fun _ => .check trivial
  | a+1, b+1, _, _ => by unfold sc; exact (cz_sc q a b _ _).bind fun _ => trivial
  | a+1, 0, _, _ => by
      unfold sc; exact fun _ => .check ⟨h, fun _ => (cz_sc q a 0 _ _).bind fun _ => trivial⟩
theorem cz_chain {m} : ∀ (C : List (V → V)) b (th : Ten K m) y, Cz p (chain C b th y)
  | [], _, _, _ => trivial
  | q :: C, _, _, _ => (cz_sc h q _ _ _ _).bind fun _ => cz_chain C _ _ _
end
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable {S : Sys K Cf Cq}
def BZ (p : Type → Prop) {j n : ℕ} (b : S.BatchT j n) : Prop := ∀ t c Φ Γ, Cz p (b t c Φ Γ)
variable (H : p K ∧ (∀ n, p (S.P n)) ∧ (∀ n, p (S.KC n)) ∧ p S.HC)
include H
theorem cz_baseCh {t} : ∀ {n} (c : Ch K S.dx S.lam t n), Cz p (S.baseCh c)
  | _, .nil => ⟨H.2.1 _, fun _ => (cz_sc0 H.1 _ _ _ _).bind fun _ => trivial⟩
  | _, .snoc c _ _ _ => (cz_baseCh c).bind fun _ => cz_linR H.1 _ _
theorem bz_small {j n} {prev : S.BatchT j (n+1)} (hp : BZ p prev) : BZ p (S.small prev) :=
  fun _ _ _ _ _ => .check ((hp _ _ _ _).bind fun _ => .check ⟨H.2.1 _, fun _ => trivial⟩)
theorem cz_inner {j n t} {sub : S.BatchT (j+1) n} (hs : BZ p sub) : ∀ (s : ℕ) (Pre : Type) σ τ Λ Λ' wt
    (c : Ch K S.dx S.lam t (n+1)) χ' c0 c1, Cz p (S.inner sub s Pre σ τ Λ Λ' wt c χ' c0 c1)
  | 0, _, _, _, _, _, _, c, χ', c0, c1 => by
      rw [inner]
      have h4 : Cz p (S.lastStep χ' c0 c1) := fun _ => .check ⟨H.1, fun _ => .check
        ⟨H.2.2.2, fun _ => ⟨H.2.1 _, fun _ => trivial⟩⟩⟩
      exact h4.bind fun _ => (hs _ _ _ _).bind fun _ => trivial
  | s+1, _, _, _, _, _, _, c, χ', c0, c1 => by
      rw [inner]
      have h3 : Cz p (S.stage (S.A+s+1) χ' c0 c1) :=
        ⟨H.2.2.1 _, fun _ _ => ⟨H.1, fun _ => (cz_linR H.1 _ _).bind fun _ => trivial⟩⟩
      exact h3.bind fun _ => (cz_inner hs s _ _ _ _ _ _ _ _ _ _).bind fun _ =>
        (cz_linR H.1 _ _).bind fun _ => trivial
theorem bz_upper {j} {prev : ∀ n, S.BatchT j n} (hp : ∀ n, BZ p (prev n)) : ∀ r, BZ p (S.upper prev r)
  | 0 => bz_small H (hp _)
  | r+1 => fun _ _ _ _ _ => Cz.bind ((hp _ _ _ _ _).bind fun _ _ => .check trivial) fun _ =>
      (cz_inner H (bz_upper hp r) _ _ _ _ _ _ _ _ _ _ _).bind fun _ => ⟨H.1, fun _ => cz_linR H.1 _ _⟩
theorem bz_batch : ∀ j n, BZ p (S.batch j n)
  | 0, n => fun _ c _ Γ => (cz_baseCh H c).bind fun _ => Cz.bind (by
      cases Γ with
      | none => trivial
      | some g => exact ⟨H.1, fun _ => cz_linR H.1 _ _⟩) fun _ => .check trivial
  | j+1, n => by
      have cast : ∀ {n n'} (h : n = n') {b : S.BatchT (j+1) n}, BZ p b → BZ p (h ▸ b : S.BatchT (j+1) n') := by
        rintro _ _ rfl _ h; exact h
      rw [batch]; split
      · exact bz_small H (bz_batch j _)
      · exact cast _ (bz_upper H (bz_batch j) _)
end Sys
end IncrementalProofs
