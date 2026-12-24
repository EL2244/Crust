import Quantum.Proof.BaseServe
import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.Plan
open Common
noncomputable section
namespace Rime.Mldsa87.Share.Veil
open Classical Function Shared.Games Common
open Rime.Mldsa87.Stamped (Req Batch)
open scoped ENNReal
variable {Q Q' σ σ' α α' β β' : Type} {R : Q → Type} {R' : Q' → Type}
abbrev Host {Q : Type} (R : Q → Type) (σ : Type) := (x : Q) → σ → PMF (R x × σ)
def Le (h : Host R σ) (h' : Host R' σ') (p : Prog Q R α) (t : σ) (p' : Prog Q' R' α') (t' : σ')
    (J : α → σ → α' → σ' → Prop) : Prop := ∀ (F : α × σ → ℝ≥0∞) (F' : α' × σ' → ℝ≥0∞),
  (∀ a u a' u', J a u a' u' → F (a, u) ≤ F' (a', u')) → avg (lawWith h p t) F ≤ avg (lawWith h' p' t') F'
variable {h : Host R σ} {h' : Host R' σ'} {t : σ} {t' : σ'} {J : α → σ → α' → σ' → Prop}
theorem avg_bind' (p : PMF β) (f : β → PMF α) (φ : α → ℝ≥0∞) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
theorem avg_le {p : PMF β} {F : β → ℝ≥0∞} {c : ℝ≥0∞} (e : ∀ b, F b ≤ c) : avg p F ≤ c :=
  (avg_le_avg p (g := fun _ => c) fun b _ => e b).trans (by simp [avg, ENNReal.tsum_mul_right])
theorem Le.pure {a : α} {a' : α'} (j : J a t a' t') : Le h h' (Pure.pure a) t (Pure.pure a') t' J := fun F F' le =>
  (avg_pure _ F).le.trans ((le _ _ _ _ j).trans (avg_pure _ F').ge)
theorem Le.bind {p : Prog Q R α} {p' : Prog Q' R' α'} {f : α → Prog Q R β} {f' : α' → Prog Q' R' β'}
    {J' : β → σ → β' → σ' → Prop} (l : Le h h' p t p' t' J) (k : ∀ a u a' u', J a u a' u' → Le h h' (f a) u (f' a') u' J') :
    Le h h' (p >>= f) t (p' >>= f') t' J' := fun F F' le => by
  show avg (lawWith h (p.bind f) t) F ≤ avg (lawWith h' (p'.bind f') t') F'
  rw [lawWith_bind, lawWith_bind, avg_bind', avg_bind']
  exact l _ _ fun a u a' u' j => k a u a' u' j F F' le
theorem Le.map {p : Prog Q R α} {p' : Prog Q' R' α'} {f : α → β} {f' : α' → β'} {J' : β → σ → β' → σ' → Prop}
    (l : Le h h' p t p' t' J) (k : ∀ a u a' u', J a u a' u' → J' (f a) u (f' a') u') : Le h h' (f <$> p) t (f' <$> p') t' J' :=
  l.bind (f := fun a => Pure.pure (f a)) (f' := fun a => Pure.pure (f' a)) fun a u a' u' j => .pure (k a u a' u' j)
theorem Le.mono {p : Prog Q R α} {p' : Prog Q' R' α'} {J' : α → σ → α' → σ' → Prop} (l : Le h h' p t p' t' J)
    (k : ∀ a u a' u', J a u a' u' → J' a u a' u') : Le h h' p t p' t' J' := fun F F' le => l F F' fun a u a' u' j =>
  le a u a' u' (k a u a' u' j)
theorem Le.draw (l : PMF β) {f : β → Prog Q R α} {f' : β → Prog Q' R' α'} (k : ∀ b, Le h h' (f b) t (f' b) t' J) :
    Le h h' (Common.sample l >>= f) t (Common.sample l >>= f') t' J := fun F F' le => by
  show avg (l.bind fun b => lawWith h (f b) t) F ≤ avg (l.bind fun b => lawWith h' (f' b) t') F'
  rw [avg_bind', avg_bind']; exact avg_le_avg _ fun b _ => k b F F' le
theorem Le.sample (l : PMF β) : Le h h' (Common.sample l) t (Common.sample l) t' fun a u a' u' => a' = a ∧ u = t ∧ u' = t' :=
  Le.draw l (f := Pure.pure) (f' := Pure.pure) fun _ => .pure ⟨rfl, rfl, rfl⟩
theorem Le.congr {p q : Prog Q R α} {p' q' : Prog Q' R' α'} {s : σ} {s' : σ'} (l : Le h h' q s q' s' J)
    (e : lawWith h p t = lawWith h q s) (e' : lawWith h' p' t' = lawWith h' q' s') : Le h h' p t p' t' J :=
  fun F F' le => by rw [e, e']; exact l F F' le

variable {ρ : Row} {W : World ρ.n}
abbrev Cells (ρ : Row) := Stem ρ × Seed → Option (Dig × Dig)
structure Wait (ρ : Row) (W : World ρ.n) where (st : Stem ρ) (a a' : Tok ρ W)
abbrev Tie (ρ : Row) (W : World ρ.n) (σ σ' : Type) := Cells ρ → ℕ → Set (Wait ρ W) → σ → σ' → Prop
def At (I : Tie ρ W σ σ') (b : Book ρ W) (n : ℕ) (S : Set (Wait ρ W)) (t : σ) (t' : σ') : Prop :=
  (b.plans = [] ∧ b.stamps = fun _ => none) ∧ I b.cells n S t t'
structure Fits (h : Host R σ) (h' : Host R' σ') (m : Sim ρ W R) (m' : Sim ρ W R') (I : Tie ρ W σ σ') : Prop where
  mono : ∀ c n n' S S' t t', I c n S t t' → n ≤ n' → S' ⊆ S → I c n' S' t t'
  read : ∀ x b n S t t', At I b n S t t' → Le h h' (m.h b x) t (m'.h b x) t' fun v u v' u' => v' = v ∧ I b.cells n S u u'
  f : ∀ y b n S t t', At I b n S t t' → Le h h' (m.f b y) t (m'.f b y) t' fun v u v' u' => v' = v ∧ I b.cells n S u u'
  mask : ∀ i q a lab v K n S t t', I K.book.cells n S t t' → Le h h' (m.mask i q a lab v K) t (m'.mask i q a lab v K) t'
    fun r u r' u' => r' = r ∧ r.2 = K ∧ I K.book.cells n S u u'
  plan : (∀ g i a c K, m.plan g i a c K = pure ((), K)) ∧ ∀ g i a c K, m'.plan g i a c K = pure ((), K)
  close : ∀ st c (n : Fin W.qC) S t t', I c n S t t' → (∀ w ∈ S, w.a.n < n) → Le h h' (m.close st n) t (m'.close st n) t'
    fun v u v' u' => v'.2.1 = v.2.1 ∧ ∀ o q b,
      I c (n + 1) (insert ⟨st, ⟨n, o, q, b, v.1, v.2.1, v.2.2⟩, ⟨n, o, q, b, v'.1, v.2.1, v'.2.2⟩⟩ S) u u'
  shown : ∀ w b c n S t t', I c n S t t' → (∀ w ∈ S, w.a.n.val < n) → w ∈ S → Le h h' (m.shown w.st w.a b) t (m'.shown w.st w.a' b) t'
    fun v u v' u' => v' = v ∧ I (update c (w.st, v.1) (some (w.a.cm, v.2))) n {y ∈ S | y.a.n ≠ w.a.n} u u'
variable {m : Sim ρ W R} {m' : Sim ρ W R'} {I : Tie ρ W σ σ'} {n : ℕ} {S : Set (Wait ρ W)}
theorem Fits.up (F : Fits h h' m m' I) {b n' S'} (i : At I b n S t t') (l : n ≤ n') (s : S' ⊆ S) : At I b n' S' t t' :=
  ⟨i.1, F.mono _ _ _ _ _ _ _ i.2 l s⟩
def Calm (h : Host R σ) (h' : Host R' σ') (I : Tie ρ W σ σ') (n : ℕ) (S : Set (Wait ρ W)) (p : KS ρ W R α) (p' : KS ρ W R' α) : Prop :=
  ∀ K t t', At I K.book n S t t' → Le h h' (p K) t (p' K) t' fun r u r' u' => r' = r ∧ r.2.book = K.book ∧ At I K.book n S u u'
theorem Calm.pure (a : α) : Calm (W := W) h h' I n S (Pure.pure a) (Pure.pure a) := fun _ _ _ i => Le.pure ⟨rfl, rfl, i⟩
theorem Calm.bind {p : KS ρ W R α} {p' : KS ρ W R' α} {f : α → KS ρ W R β} {f' : α → KS ρ W R' β}
    (l : Calm h h' I n S p p') (k : ∀ a, Calm h h' I n S (f a) (f' a)) : Calm h h' I n S (p >>= f) (p' >>= f') :=
  fun K t t' i => Le.bind (l K t t' i) fun r u r' u' ⟨e, c, j⟩ => by
    subst e
    exact (k r'.1 r'.2 u u' (c ▸ j)).mono fun _ _ _ _ ⟨e, c', j'⟩ => ⟨e, c'.trans c, c ▸ j'⟩
theorem Calm.map {p : KS ρ W R α} {p' : KS ρ W R' α} (f : α → β) (l : Calm h h' I n S p p') :
    Calm h h' I n S (f <$> p) (f <$> p') := fun K t t' i =>
  Le.bind (l K t t' i) fun _ _ _ _ ⟨e, c, j⟩ => Le.pure ⟨by rw [e], c, j⟩
theorem Calm.ite {b : Prop} [Decidable b] {p q : KS ρ W R α} {p' q' : KS ρ W R' α} (l : Calm h h' I n S p p')
    (l' : Calm h h' I n S q q') : Calm h h' I n S (if b then p else q) (if b then p' else q') := by
  split <;> assumption
theorem Calm.elim (o : Option β) {p : KS ρ W R α} {p' : KS ρ W R' α} {f : β → KS ρ W R α} {f' : β → KS ρ W R' α}
    (l : Calm h h' I n S p p') (k : ∀ b, Calm h h' I n S (f b) (f' b)) : Calm h h' I n S (o.elim p f) (o.elim p' f') := by
  cases o with
  | none => exact l
  | some b => exact k b
theorem Calm.each {k : ℕ} {f : Fin k → KS ρ W R α} {f' : Fin k → KS ρ W R' α} (l : ∀ i, Calm h h' I n S (f i) (f' i)) :
    Calm h h' I n S (Common.each k f) (Common.each k f') := by
  induction k with
  | zero => exact .pure _
  | succ k ih => exact (l 0).bind fun _ => (ih fun i => l i.succ).bind fun _ => .pure _
theorem Calm.modify (f : Kept ρ W → Kept ρ W) (e : ∀ K, (f K).book = K.book) :
    Calm h h' I n S (_root_.modify f : KS ρ W R Unit) (_root_.modify f) := fun K _ _ i => Le.pure ⟨rfl, e K, i⟩
theorem Calm.sample (l : PMF α) : Calm (W := W) h h' I n S (up (Common.sample l)) (up (Common.sample l)) := fun _ _ _ i =>
  (Le.sample l).map fun _ _ _ _ ⟨e, e1, e2⟩ => ⟨by rw [e], rfl, e1 ▸ e2 ▸ i⟩
theorem Fits.look (F : Fits h h' m m' I) (x : Pt ρ W) : Calm h h' I n S (Share.look m x) (Share.look m' x) := fun K t t' i =>
  (F.read x K.book n S t t' i).map fun _ _ _ _ ⟨e, j⟩ => ⟨by rw [e], by dsimp only; split <;> rfl, i.1, j⟩
theorem Fits.onF (F : Fits h h' m m' I) (p : P α) : Calm h h' I n S (Share.onF m p) (Share.onF m' p) := by
  induction p with
  | ret a => exact .pure a
  | draw l k ih => exact fun K t t' i => Le.draw l fun b => ih b K t t' i
  | ask y k ih =>
    intro K t t' i
    refine Le.bind ((F.f y K.book n S t t' i).map (J' := fun r u r' u' => r' = r ∧ r.2.book = K.book ∧ At I K.book n S u u')
      fun _ _ _ _ ⟨e, j⟩ => ⟨by rw [e], rfl, i.1, j⟩) fun r u r' u' ⟨e, c, j⟩ => ?_
    subst e
    exact (ih r'.1 r'.2 u u' (c ▸ j)).mono fun _ _ _ _ ⟨e, c', j'⟩ => ⟨e, c'.trans c, c ▸ j'⟩
theorem Fits.offer (F : Fits h h' m m' I) : Calm h h' I n S (Share.offer m) (Share.offer m') := (Calm.sample _).bind fun _ => F.look _
theorem Fits.share (F : Fits h h' m m' I) (i E k a ct X u j d c) :
    Calm h h' I n S (Share.share m i E k a ct X u j d c) (Share.share m' i E k a ct X u j d c) := by
  unfold Share.share
  refine Calm.ite ((F.look _).bind fun lab => Calm.map some ?_) (.pure none)
  exact fun K t t' j => (F.mask _ _ _ _ _ K n S t t' j.2).mono fun _ _ _ _ ⟨e, c, i⟩ => ⟨e, by rw [c], j.1, i⟩
theorem Fits.answers (F : Fits h h' m m' I) (g i E k a total D mu ct d) :
    Calm h h' I n S (Share.answers m g i E k a total D mu ct d) (Share.answers m' g i E k a total D mu ct d) := by
  unfold Share.answers
  refine Calm.bind (Calm.each fun _ => ?_) fun _ => Calm.bind (F.onF _) fun _ => Calm.bind (F.look _) fun _ =>
    Calm.bind (Calm.sample _) fun _ => Calm.bind (Calm.each fun _ => ?_) fun _ => .pure _
  · exact F.look _
  · exact Calm.elim _ (.pure _) fun _ => F.share _ _ _ _ _ _ _ _ _ _
end Rime.Mldsa87.Share.Veil
