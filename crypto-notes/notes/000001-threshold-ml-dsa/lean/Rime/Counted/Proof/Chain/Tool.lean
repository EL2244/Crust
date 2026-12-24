import Rime.Counted.Proof.Library.Programs.AlgTab
import Rime.Counted.Proof.Library.Programs.LawSplit
import Rime.Counted.Proof.Library.TopTools
import Rime.Proof.Core.Spec
open Common Rime.Counted.Library.Programs
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open Common (Layer)
open Cost.Chain (onto)
open scoped ENNReal
variable {I Q α β γ σ I' Q' α' I'' Q'' α'' Z Z₀ : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} {V : Z → Type}
  {V₀ : Z₀ → Type} {δ : ℝ≥0∞} {E : Library}

def Only (P : Q → Prop) : Prog Q R β → Prop
  | .ret _ => True | .draw _ k => ∀ b, Only P (k b) | .ask x k => P x ∧ ∀ r, Only P (k r)
theorem Only.bind {P : Q → Prop} {f : β → Prog Q R γ} (h : ∀ a, Only P (f a)) : ∀ {p : Prog Q R β}, Only P p → Only P (p.bind f)
  | .ret a, _ => h a | .draw _ _, u => fun b => bind h (u b) | .ask _ _, u => ⟨u.1, fun r => bind h (u.2 r)⟩
theorem Only.via {P : Q' → Prop} {g : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Only P (g x)) : ∀ p : Prog Q R β, Only P (p.via g)
  | .ret _ => trivial | .draw _ k => fun b => via h (k b) | .ask x k => Only.bind (fun r => via h (k r)) (h x)
theorem Covers.only {P : Q → Prop} {p p' : Prog Q R β} (h : Covers p p') : Only P p → Only P p' := by
  induction h with
  | ret a => exact id
  | ask x _ ih => exact fun u => ⟨u.1, fun r => ih r (u.2 r)⟩
  | left b _ ih => exact fun u => ih (u b)
  | right _ ih => exact fun u b => ih b u
def Port.only (J : Port Q R) (P : Q → Prop) : Port Q R := { J with call := fun x u => J.call x u ∧ P x }
theorem Sim.only {J : Port Q R} {P : Q → Prop} {T : β → γ → ℕ → Prop} {p : Prog Q R β} {m : Run γ} (h : Sim δ J T p m) :
    Only P p → Sim δ (J.only P) T p m := by
  induction h with
  | ret h => exact fun _ => .ret h
  | ask hc _ ih => exact fun u => .ask ⟨hc, u.1⟩ fun r w hr => ih r w hr (u.2 r)
  | draw C b hC _ ih => exact fun u => .draw C b hC fun z hz => ih z hz (u _)
  | alike h h' _ ih => exact fun u => .alike h h' (ih (h.2.only u))
theorem Hosts.none {J : Port Q R} {J' : Port Q' R'} {S : ℕ → Rep σ} {h c} : Hosts E δ (J.only fun _ => False) J' S h c :=
  ⟨fun _ _ _ _ _ u => u.2.elim, fun _ _ _ u => u.2.elim⟩

abbrev Skips (bad : Q → Bool) (p : Prog Q R β) : Prop := Law.Calls bad p 0
theorem Skips.ask {bad : Q → Bool} {x : Q} {k : R x → Prog Q R β} : Skips bad (.ask x k) ↔ ¬ bad x ∧ ∀ r, Skips bad (k r) := by
  change _ ∧ _ ↔ _
  cases bad x <;> simp [Skips]
theorem Skips.bind {bad : Q → Bool} {f : β → Prog Q R γ} (h : ∀ a, Skips bad (f a)) :
    ∀ {p : Prog Q R β}, Skips bad p → Skips bad (p.bind f)
  | .ret a, _ => h a | .draw _ _, u => fun b hb => bind h (u b hb)
  | .ask _ _, u => Skips.ask.2 ⟨(Skips.ask.1 u).1, fun r => bind h ((Skips.ask.1 u).2 r)⟩
theorem Skips.map {bad : Q → Bool} {p : Prog Q R β} (f : β → γ) (h : Skips bad p) : Skips bad (f <$> p) :=
  Skips.bind (f := fun a => .ret (f a)) (fun _ => trivial) h
theorem Skips.via {bad : Q → Bool} {bad' : Q' → Bool} {g : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, ¬ bad x → Skips bad' (g x)) :
    ∀ {p : Prog Q R β}, Skips bad p → Skips bad' (p.via g)
  | .ret _, _ => trivial | .draw _ _, u => fun b hb => via h (u b hb)
  | .ask x _, u => Skips.bind (fun r => via h ((Skips.ask.1 u).2 r)) (h x (Skips.ask.1 u).1)
theorem Skips.serve {bad : Q → Bool} {bad' : Q' → Bool} {g : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (h : ∀ x s, ¬ bad x → Skips bad' (g x s)) : ∀ {p : Prog Q R β} (s : σ), Skips bad p → Skips bad' (p.serve g s)
  | .ret _, _, _ => trivial | .draw _ _, s, u => fun b hb => serve h s (u b hb)
  | .ask x _, s, u => Skips.bind (fun r : _ × σ => serve h r.2 ((Skips.ask.1 u).2 r.1)) (h x s (Skips.ask.1 u).1)
theorem Skips.right {a : Q → Bool} {b₀ : Z₀ → Bool} {b : Z → Bool} : ∀ {p : Prog (Q ⊕ Z) (Two R V) β}, Skips (Sum.elim a b) p →
    Skips (Sum.elim a (Sum.elim b₀ b)) (Common.right (V₀ := V₀) p)
  | .ret _, _ => trivial | .draw _ _, u => fun c hc => right (u c hc)
  | .ask (.inl _) _, u | .ask (.inr _) _, u => Skips.ask.2 ⟨(Skips.ask.1 u).1, fun r => right ((Skips.ask.1 u).2 r)⟩
theorem Skips.each {bad : Q → Bool} : ∀ {n : ℕ} {f : Fin n → Prog Q R β}, (∀ i, Skips bad (f i)) → Skips bad (Common.each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => Skips.bind (fun _ => Skips.bind (f := fun _ => .ret _) (fun _ => trivial) (each fun _ => h _)) (h 0)
theorem Skips.mute {bad : Q → Bool} : ∀ {p : Prog Q R β}, Mute p → Skips bad p
  | .ret _, _ => trivial | .draw _ _, h => fun b _ => mute (h b)
theorem Skips.first {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {a : Q' → Bool} {b : L.Z → Bool} {a' : Q'' → Bool}
    {b' : L'.Z → Bool} (h : ∀ i, Skips (Sum.elim a b) (L.first i)) (h' : ∀ i, Skips (Sum.elim a' b') (L'.first i))
    (g : ∀ x s, ¬ a x → Skips (Sum.elim a' b') (L'.host x s)) (i : I'') : Skips (Sum.elim a' (Sum.elim b b')) ((L.comp L').first i) :=
  Skips.bind (fun _ => Skips.map _ (Skips.serve (fun
    | .inl x, s, u => (g x s u).right | .inr _, _, u => Skips.ask.2 ⟨u, fun _ => trivial⟩) _ (h _))) (h' i).right
theorem cut_sends {p c : Q → Bool} (d : α) : ∀ (a : Prog Q R α) (n m : ℕ), Law.Calls c a m → Law.Calls c (Roster.Core.cut p d a n) m
  | .ret _, _, _, _ => trivial
  | .draw _ k, n, m, H => fun b hb => cut_sends d (k b) n m (H b hb)
  | .ask x k, n, m, H => by
    rw [Roster.Core.cut]
    split_ifs
    exacts [trivial, ⟨H.1, fun r => cut_sends d (k r) _ _ (H.2 r)⟩]

def Above (n : ℕ) (U U' : Port Q R) : Prop :=
  ∀ x u, U'.call x u → U.call x u ∧ (∀ r w, U.reply x r w → U'.reply x r w) ∧ U.fee x + n ≤ U'.fee x
variable {M M' : Reduction} {o : Q → Bool} {L : Layer I R α I' R' α'} {U U' : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)}
  {rI : Rep I} {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {start N n out next : ℕ}
theorem CertTo.above {S} (C : CertTo E δ M o N L U J S rI rα rI' rα' start (fun _ => out) fun _ => next) (h : Above 0 U U') :
    CertTo E δ M o N L U' J S rI rα rI' rα' start (fun _ => out) fun _ => next where
  first := C.first
  ans j hj x v s t k a b c := have ⟨p, q, r⟩ := h x _ b
    (C.ans j hj x v s t k a p c).mono fun _ _ _ ⟨d, e, f⟩ => ⟨q _ _ d, e, by omega⟩
  host j hj x v s t k a b c := have ⟨p, q, r⟩ := h x _ b
    (C.host j hj x v s t k a p c).mono fun _ _ _ ⟨d, k', e, f⟩ => ⟨q _ _ d, k', e, by omega⟩
  last := C.last
theorem Cert.above {S} (C : Cert E δ M o L U J S rI rα rI' rα' start (fun _ => out) fun _ => next) (h : Above 0 U U') :
    Cert E δ M o L U' J S rI rα rI' rα' start (fun _ => out) fun _ => next :=
  have T : CertTo E δ M o 1 L U J (fun _ => S) rI rα rI' rα' start (fun _ => out) fun _ => next :=
    ⟨C.first, fun _ _ => C.ans, fun _ _ => C.host, fun _ _ => C.last⟩
  have T' := T.above h
  ⟨T'.first, T'.ans 0 zero_le_one, T'.host 0 zero_lt_one, T'.last 0 zero_le_one⟩
theorem Above.more (h : Above (n + N) U U') : Above n { U with fee := fun x => U.fee x + N } U' :=
  fun x u c => ⟨(h x u c).1, (h x u c).2.1, by have := (h x u c).2.2; simp only; omega⟩
theorem CertTo.capped {S} {d : (x : Q) → R x} {c} (C : CertTo E δ M o N L U J S rI rα rI' rα' start (fun _ => out) fun _ => next) (hN : N < 2 ^ 290)
    (h : Above (n + 330) U U') (hd : ∀ x v, ¬ o x → U'.call x (.inl v) → Ev E v (d x) (U'.reply x) c n) :
    Cert E δ (M.limited N c) o (Cost.limited L o N d) U' J (counting N S) rI rα rI' rα' (start + 300) (fun _ => out + 6) fun _ => next := by
  have := Nat.size_le.2 hN
  have C' := C.above (U' := { U' with fee := fun x => U.fee x + n }) fun x u c => ⟨(h x u c).1, (h x u c).2.1, Nat.le_add_right ..⟩
  refine (((C'.limited (d := d) (c := c) fun x v a b => (hd x v a b).le (Nat.le_add_left ..)).above (U' := U') fun x u c =>
    ⟨c, fun _ _ => id, by have := (h x u c).2.2; simp only; omega⟩).more (fun _ => le_rfl) (by omega) fun _ => le_rfl)
theorem Cert.later {S out next} (C : Cert E δ M o L U J S rI rα rI' rα' start out next) :
    Cert E δ M o L U J S never rα never rα' 0 out next := ⟨fun _ _ h => h.elim, C.ans, C.host, C.last⟩
theorem _root_.Rime.Counted.Library.Programs.Routes.above {W W' : Port Z V} {route : (z : Z) → Prog Z₀ V₀ (V z)} {e m c} (h : Routes E W route e m c)
    (a : Above 0 W W') : Routes E W' route e m c := fun z v u =>
  have ⟨p, q, r⟩ := a z _ u; (h z v p).mono fun _ _ _ ⟨d, e⟩ => ⟨q _ _ d, by omega⟩
theorem resends_id (h : ∀ x v, U'.call x (.inl v) → U.call x (.inl v) ∧ (∀ r w, U.reply x r w → U'.reply x r w) ∧
    U.fee x + v.size + 91 ≤ U'.fee x) : Resends E U' U .id := fun x v u =>
  ⟨v, 1, rfl, (h x v u).1, (h x v u).2.1, by have := (h x v u).2.2; omega⟩

theorem first_comp {L' : Layer I' R' α' I'' R'' α''} {J' : Port (Q'' ⊕ L'.Z) (Two R'' L'.V)} {mark a : Code} {i w} {s s' : ℕ}
    {P' : I' × L'.σ → Val → ℕ → Prop} {P : I × L.σ × L'.σ → Val → ℕ → Prop}
    (h' : Sim δ J' (fun y (z : Val × ℕ) g => ∃ k, P' y z.1 k ∧ z.2 + g + k ≤ s') (L'.first i) (run E M'.first w))
    (h : ∀ y u k, P' y u k → ∃ (J₀ : Port (Q' ⊕ L.Z) (Two R' L.V)) (T : ℕ → Rep L'.σ),
      Hosts E δ J₀ (J.join J') T (L'.inner L.V) (handler M' mark) ∧ T k y.2 u.snd ∧ Sim δ J₀ (fun b (z : Val × ℕ) g => ∃ k₁,
        z.2 + g + k₁ ≤ s ∧ ∀ k' s' t', T k' s' t' → P (b.1, b.2, s') (pair z.1.fst (pair z.1.snd t')) (k₁ + k'))
        (L.first y.1) (run E M.first u.fst)) :
    Sim δ (J.join J') (fun y (z : Val × ℕ) g => ∃ k, P y z.1 k ∧ z.2 + g + k ≤ s + s' + 12) ((L.comp L').first i)
      (run E (M.comp M' mark a).first w) := by
  simp only [Reduction.comp, run]
  refine Sim.right (P := fun y (z : Val × ℕ) g => ∃ k, P y (pair z.1.fst.fst (pair z.1.fst.snd z.1.snd)) k ∧
    z.2 + g + k ≤ s + s' + 2) ((h'.lower J).bind ?_) _ ?_
  · rintro y z g ⟨k, h2, h3⟩
    obtain ⟨J₀, T, H, h4, h5⟩ := h y _ k h2
    rw [← run, run_serve]
    refine (((Sim.serve H h5 y.2 _ k 0 h4).maps _ _).right _ ?_)
    rintro _ _ g' ⟨a, u, ⟨g₁, k', ⟨k₁, h6, h5⟩, h7, h8⟩, rfl, rfl⟩
    exact ⟨k₁ + k', h5 _ _ _ h7, by simp only; omega⟩
  · rintro y z g ⟨k, h1, h4⟩
    exact ⟨k, h1, by simp only; omega⟩
theorem first_limited {d c i w} {P : I × L.σ → Val → Val → ℕ → Prop} (hN : N < 2 ^ 290)
    (h : Sim δ J (fun y (z : Val × ℕ) g => ∃ k, P y z.1.fst z.1.snd k ∧ z.2 + g + k ≤ start) (L.first i) (run E M.first w)) :
    Sim δ J (fun y (z : Val × ℕ) g => ∃ k, (y.2.1 = 0 ∧ z.1.snd.fst = num N ∧ P (y.1, y.2.2) z.1.fst z.1.snd.snd k) ∧
      z.2 + g + k ≤ start + 300) ((limited L o N d).first i) (run E (M.limited N c).first w) := by
  have := Nat.size_le.2 hN
  refine h.map _ _ ?_
  rintro y z g ⟨k, h2, h3⟩
  exact ⟨k, ⟨rfl, rfl, h2⟩, by simp only; omega⟩

theorem Sim.merge {U : Port Q R} {m : ℕ} {e : Z₀ → ℕ × Val} {n : (z : Z₀) → Val → V₀ z} {at' : Z → Z₀} {get : (z : Z) → V₀ (at' z) → V z}
    {T : β → γ → ℕ → Prop} {p : Prog (Q ⊕ Z) (Two R V) β} {r : Run γ}
    (h : Sim δ (onto E U m (fun z => e (at' z)) fun z w => get z (n (at' z) w)) T p r) :
    Sim δ (onto E U m e n) T (p.via (through fun z => get z <$> call (R := V₀) (at' z))) r := by
  induction h with
  | ret h => exact .ret h
  | @ask _ x _ _ _ hc _ ih =>
    cases x
    exacts [.ask hc ih, .ask hc fun a w hr => hr.1 ▸ ih _ w ⟨rfl, hr.2⟩]
  | draw C b hC _ ih => exact .draw C b hC ih
  | alike h h' _ ih => exact .alike ⟨alike_via h.1 _, h.2.via _⟩ h' ih
end Cost
