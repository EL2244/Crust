import Faest.QProof.HopGateDefs
import Faest.QProof.Es
import Faest.QProof.Tri
import Faest.Proof.ProbAtMost
/-! Evaluation lemmas for `hop_gate`. -/
namespace Faest
open Prog hiding pure bind
namespace HG0
variable {m : Nat} {α β : Type}

theorem ev_bind (H : Fn m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) (f : β → Rat) :
    (p.bind g).ev H f = p.ev H fun a => (g a).ev H f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.bind, Prog.ev, ih]
  | query q k ih => simp only [Prog.bind, Prog.ev, ih]

theorem ev_pure (H : Fn m) (a : α) (f : α → Rat) : (Prog.pure a : Prog (RO m) α).ev H f = f a := rfl
theorem ev_ask (H : Fn m) (q : Query) (f : BitVec m → Rat) : (ask (S := RO m) q).ev H f = f (H q) := rfl

theorem ev_noq (H : Fn m) (p : Prog Sig.empty α) (e : Prog (RO m) α) (f : α → Rat)
    (h : e = p.lift fun q => Empty.elim q) : e.ev H f = p.expect f := by
  subst h
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.lift, Prog.ev, ih, expect_unif]
  | query q k ih => exact Empty.elim q

theorem ev_bits (H : Fn m) (n : Nat) (f : BitVec n → Rat) : (bits n : Prog (RO m) _).ev H f = avg f := by
  exact (ev_noq H (bits n) (bits n) f rfl).trans (expect_bits n f)

theorem ev_congr_on {P : α → Prop} {p : Prog (RO m) α} (hp : All P p) (H : Fn m) {f g : α → Rat}
    (h : ∀ a, P a → f a = g a) : p.ev H f = p.ev H g := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih => exact avg_congr fun i => ih i (hp i)
  | query q k ih => exact ih _ (hp _)

def det (H : Fn m) : Prog (RO m) α → α
  | .pure a => a
  | .unif _ k => det H (k 0)
  | .query q k => det H (k (H q))

theorem ev_det (H : Fn m) {p : Prog (RO m) α} (h : NoCoin p) (f : α → Rat) : p.ev H f = f (det H p) := by
  induction p with
  | pure a => rfl
  | unif => exact h.elim
  | query q k ih => exact ih _ (h _)

theorem det_bind (H : Fn m) (p : Prog (RO m) α) (g : α → Prog (RO m) β) :
    det H (p.bind g) = det H (g (det H p)) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact ih 0
  | query q k ih => exact ih _

theorem ev_free {T : Query → Bool} {p : Prog (RO m) α} (h : p.AtMost T 0) {H H' : Fn m}
    (e : ∀ q, T q = false → H q = H' q) (f : α → Rat) : p.ev H f = p.ev H' f := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i (h i)
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 h
    have hq : T q = false := by cases hT : T q; rfl; exact absurd (h1 hT) (by omega)
    simp only [Prog.ev, e q hq]
    exact ih _ (by simpa [hq] using h2 _)

/-- Read through an override. -/
def thru (ov : Query → Option (BitVec m)) (p : Prog (RO m) α) : Prog (RO m) α :=
  p.lift (S := RO m) fun q => match ov q with
    | some a => .pure a
    | none => ask (S := RO m) q

theorem ev_thru (ov : Query → Option (BitVec m)) (H : Fn m) (p : Prog (RO m) α) (f : α → Rat) :
    (thru ov p).ev H f = p.ev (ovr ov H) f := by
  unfold thru
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.lift, Prog.ev, ih]
  | query q k ih =>
    simp only [Prog.lift, Prog.ev, ev_bind, ih, ovr]
    cases ov q <;> rfl

theorem wr_nil (H : Fn m) : wr [] H = H := rfl
theorem wr_cons (x a) (w : Cache m) (H : Fn m) : wr ((x, a) :: w) H = upd (wr w H) x a := by
  funext q
  by_cases h : q = x
  · subst h; simp [wr, ovr]
  · simp only [wr, ovr, lookup_cons_ne h, upd_ne _ _ h]
theorem wr_append (w w' : Cache m) (H : Fn m) : wr (w ++ w') H = wr w (wr w' H) := by
  induction w with
  | nil => rfl
  | cons e w ih => obtain ⟨x, a⟩ := e; rw [List.cons_append, wr_cons, wr_cons, ih]

theorem ev_mono_on {P : α → Prop} {p : Prog (RO m) α} (hp : All P p) (H : Fn m) {f g : α → Rat}
    (h : ∀ a, P a → f a ≤ g a) : p.ev H f ≤ p.ev H g := by
  induction p with
  | pure a => exact h a hp
  | unif n k ih => exact avg_mono fun i => ih i (hp i)
  | query q k ih => exact ih _ (hp _)
theorem ev_mono (p : Prog (RO m) α) (H : Fn m) {f g : α → Rat} (h : ∀ a, f a ≤ g a) : p.ev H f ≤ p.ev H g :=
  ev_mono_on (P := fun _ => True) (all_of_forall (fun _ => trivial) p) H fun a _ => h a
theorem ev_const (p : Prog (RO m) α) (H : Fn m) (c : Rat) : p.ev H (fun _ => c) = c := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih, avg_const]
  | query q k ih => exact ih _
theorem ev_add (p : Prog (RO m) α) (H : Fn m) (f g : α → Rat) :
    p.ev H (fun a => f a + g a) = p.ev H f + p.ev H g := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih, avg_add]
  | query q k ih => exact ih _
theorem ev_avg [Enum β] (p : Prog (RO m) α) (H : Fn m) (f : α → β → Rat) :
    p.ev H (fun a => avg (f a)) = avg fun b => p.ev H fun a => f a b := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [Prog.ev, ih]; exact avg_comm _
  | query q k ih => exact ih _
theorem ev_vec_bits (H : Fn m) (n l : Nat) (f : Vector (BitVec n) l → Rat) :
    (vec (bits n) l : Prog (RO m) _).ev H f = avg f := by
  induction l with
  | zero => rw [avg_vec_zero]; rfl
  | succ l ih => simp only [Prog.vec, ev_bind, ev_bits, ev_pure]; rw [ih, avg_vec_succ]

variable {d : Nat} {S S' : Sig} {σ τ : Type}
theorem runK_bind (H : Fn m) (p : QProg (RO m) m d α) (g : α → QProg (RO m) m d β) (ψ : QState d)
    (K : β → QState d → Rat) : (p.bind g).runK H ψ K = p.runK H ψ fun a χ => (g a).runK H χ K := by
  induction p generalizing ψ <;> simp only [QProg.bind, QProg.runK, *]
theorem runK_ofProg (H : Fn m) (p : Prog (RO m) α) (ψ : QState d) (K : α → QState d → Rat) :
    (QProg.ofProg p : QProg (RO m) m d α).runK H ψ K = p.ev H fun a => K a ψ := by
  induction p <;> simp only [QProg.ofProg, QProg.runK, Prog.ev, *]

/-- A simulation with overrides is a run with the oracle as state. -/
theorem sim_runA (hS : (q : S.Q) → σ → Prog (RO m) (S.R q × σ)) (ov : σ → Query → Option (BitVec m))
    (h : WH S m τ) (view : σ → τ) (Inv : σ → Prop) (H : Fn m)
    (inv : ∀ q s, Inv s → All (fun r => Inv r.2) (hS q s))
    (hh : ∀ q s (F : S.R q → τ → Fn m → Rat), Inv s →
      (hS q s).ev H (fun r => F r.1 (view r.2) (ovr (ov r.2) H)) =
        (h q (view s)).ev (ovr (ov s) H) fun r => F r.1 r.2.1 (wr r.2.2 (ovr (ov s) H)))
    (A : QProg S m d α) (K' : α × σ → QState d → Rat) (K : α → τ → Fn m → QState d → Rat)
    (hK : ∀ a s χ, Inv s → K' (a, s) χ = K a (view s) (ovr (ov s) H) χ) (s : σ) (hs : Inv s) (ψ : QState d) :
    (A.simulate hS ov s).runK H ψ K' = runA h A (view s) (ovr (ov s) H) ψ K := by
  induction A generalizing s ψ with
  | pure a => exact hK a s ψ hs
  | unif n k ih => simp only [QProg.simulate, QProg.runK, runA, ih _ s hs]
  | query q k ih =>
    simp only [QProg.simulate, runK_bind, runK_ofProg, runA]
    rw [← hh q s (fun r t G => runA h (k r) t G ψ K) hs]
    exact ev_congr_on (inv q s hs) H fun r hr => ih r.1 r.2 hr ψ
  | gate U hU k ih => exact ih s hs _
  | measure b k ih => simp only [QProg.simulate, QProg.runK, runA, ih _ s hs]
  | qquery x put hk k ih => exact ih s hs _

theorem qlift_bind (g : (q : S.Q) → Prog S' (S.R q)) (p : QProg S m d α) (f : α → QProg S m d β) :
    (p.bind f).lift g = (p.lift g).bind fun a => (f a).lift g := by
  have assoc : ∀ {γ δ ε : Type} (p : QProg S' m d γ) (f : γ → QProg S' m d δ) (e : δ → QProg S' m d ε),
      (p.bind f).bind e = p.bind fun a => (f a).bind e := by
    intro γ δ ε p f e; induction p <;> simp only [QProg.bind, *]
  induction p <;> simp only [QProg.bind, QProg.lift, *]
theorem ofProg_bind (p : Prog S α) (f : α → Prog S β) :
    (QProg.ofProg (p.bind f) : QProg S m d β) = (QProg.ofProg p).bind fun a => .ofProg (f a) := by
  induction p <;> simp only [Prog.bind, QProg.ofProg, QProg.bind, *]
theorem qlift_ofProg (g : (q : S.Q) → Prog S' (S.R q)) (p : Prog S α) :
    (QProg.ofProg p : QProg S m d α).lift g = .ofProg (p.lift g) := by
  induction p <;> simp only [Prog.lift, QProg.ofProg, QProg.lift, ofProg_bind, *]
theorem qlift_simulate {S'' : Sig} (hS : (q : S.Q) → σ → Prog S' (S.R q × σ)) (ov) (g : (q : S'.Q) → Prog S'' (S'.R q))
    (A : QProg S m d α) (s : σ) :
    (A.simulate hS ov s).lift g = A.simulate (fun q s => (hS q s).lift g) ov s := by
  induction A generalizing s <;> simp only [QProg.simulate, QProg.lift, qlift_bind, qlift_ofProg, *]

end HG0
end Faest
