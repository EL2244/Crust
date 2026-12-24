import Cost.Proof.Paths
import Cost.Proof.Quantum.Row
import Rime.Counted.Proof.Library.SoundTermGame
import Rime.Counted.Writes
import Rime.Proof.Core.Spec
import Rime.Proof.Game.MovePass
open Cost Cost.Superposed
noncomputable section
set_option linter.unusedSectionVars false
namespace Rime.Counted
open Classical Shared.Games Shared.GamesRime Common Cost.Val Function
open Cost.Data (code)
open Cost.Superposed (Along)
open Rime.Model.Moves (named)
open scoped ENNReal
variable {I Q α Q₂ α₂ I' Q' α' β γ : Type} {R : Q → Type} {R₂ : Q₂ → Type} {R' : Q' → Type} [∀ x, Data (R' x)] {E : Library} {ρ : ℕ}

variable (E ρ) in
inductive Agreed : Low R' β → Low R' β → Prop
  | ret (a) : Agreed (.ret a) (.ret a)
  | draw {γ : Type} {l : PMF γ} {k k'} : (∀ b ∈ l.support, Agreed (k b) (k' b)) → Agreed (.draw l k) (.draw l k')
  | ask {z k k'} : (∀ r, Fits E ρ z r → Agreed (k r) (k' r)) → Agreed (.ask z k) (.ask z k')
theorem Agreed.along {c} {f f' : γ → Low R' β} : ∀ {p : Low R' γ} {m}, (Along E ρ c p m fun a _ => Agreed E ρ (f a) (f' a)) →
    Agreed E ρ (p.bind f) (p.bind f')
  | .ret _, _, h => h
  | .draw .., _, h => .draw fun b hb => along (h b hb)
  | .ask .., _, h => .ask fun r hr => along (h r hr)
theorem Agreed.bind {f f' : γ → Low R' β} (h : ∀ a, Agreed E ρ (f a) (f' a)) : ∀ p : Low R' γ, Agreed E ρ (p.bind f) (p.bind f')
  | .ret _ => h _
  | .draw _ k => .draw fun b _ => bind h (k b)
  | .ask _ k => .ask fun r _ => bind h (k r)
theorem Agreed.refl : ∀ p : Low R' β, Agreed E ρ p p
  | .ret a => .ret a
  | .draw _ k => .draw fun b _ => refl (k b)
  | .ask _ k => .ask fun r _ => refl (k r)
theorem Agreed.close [Data Q'] {p p' : Low R' β} (h : Agreed E ρ p p') :
    Close ρ 0 (aside (fun z => E.law z.1 z.2) p) (aside (fun z => E.law z.1 z.2) p') := fun σ g s hρ φ _ => by
  rw [avg_aside, avg_aside, add_zero]
  have start : _root_.Cost.Drawn (V := fun _ => Val) (fun z : ℕ × Val => E.law z.1 z.2) fun _ => none := fun _ _ e => by cases e
  generalize (fun _ => none : Tab fun _ : ℕ × Val => Val) = T at start
  induction h generalizing T s with
  | ret a => exact le_rfl
  | draw _ ih => simp only [lawWith, avg_bind']; exact avg_mono _ fun b hb => ih b hb s T start
  | @ask z k k' _ ih =>
    simp only [lawWith, avg_bind']
    rcases z with z | z
    · rw [avg_below, avg_below]; exact avg_mono _ fun r hr => ih r.1 (hρ z s r hr) r.2 T start
    · rw [avg_own, avg_own]
      cases e : T z with
      | some a => exact ih a (start z a e) s T start
      | none =>
        refine avg_mono _ fun a ha => ih a ha s _ fun y w hw => ?_
        by_cases hy : y = z
        · subst hy; rw [@update_self _ _ (_)] at hw; cases hw; exact ha
        · rw [@update_of_ne _ _ (_) _ _ hy] at hw; exact start y w hw

variable [Data Q] [∀ x, Data (R x)] [∀ x, Nonempty (R x)] [Data α] [Data Q₂] [∀ x, Data (R₂ x)] [∀ x, Nonempty (R₂ x)] [Data α₂]
  (e : Q → Q₂) (back : (x : Q) → R₂ (e x) → R x) (out : α → α₂) (o : Q → Bool) (o₂ : Q₂ → Bool)
structure Renames : Prop where
  (call : ∀ x, code (e x) = code x) (reply : ∀ x r, code (back x r) = code r) (out : ∀ a, code (out a) = code a)
  (mark : ∀ x, o₂ (e x) = o x) (onto : ∀ x, o x → Surjective (back x)) (read : ∀ x, o x → ∀ v, decode v = back x (decode v))
variable {e back out o o₂} (h : Renames e back out o o₂)
include h
theorem Renames.codes {x v} (c : Codes (R₂ (e x)) v) : Codes (R x) v := let ⟨r, hr⟩ := c; ⟨back x r, (h.reply x r).trans hr⟩
theorem Renames.decode [∀ x, Inj (R x)] {x v} (c : Codes (R₂ (e x)) v) : _root_.Cost.decode v = back x (_root_.Cost.decode v) :=
  Inj.out ((invFun_eq (h.codes c)).trans ((h.reply ..).trans (invFun_eq c)).symm)
theorem Renames.writes {A : I → Prog Q R α} {i n} (w : Writes o (A i) n) : Writes o₂ (named e back out A i) n := by
  unfold named
  generalize A i = p at w
  induction p generalizing n with
  | ret a => trivial
  | draw l k ih => exact fun b hb => ih b (w b hb)
  | ask x k ih =>
    show _ ≤ n ∧ ∀ r, Writes _ _ (n - _)
    rw [h.mark, h.call]; exact ⟨w.1, fun r => ih _ (w.2 _)⟩
theorem Renames.cut (A : I → Prog Q R α) (d : α) (n : ℕ) : named e back out (fun i => Roster.Core.cut o d (A i) n) =
    fun i => Roster.Core.cut o₂ (out d) (named e back out A i) n := funext fun i => by
  simp only [named]
  generalize A i = p
  induction p generalizing n with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext fun b => ih b n)
  | ask x k ih =>
    show _ = Roster.Core.cut o₂ (out d) (.ask (e x) _) n
    unfold Roster.Core.cut
    rw [h.mark]
    split_ifs
    · rfl
    · exact congrArg _ (funext fun r => ih _ _)
variable [Data Q'] {M : Reduction} {b : ℕ}
theorem Renames.quick {τ : Q → ℕ} {τ₂ : Q₂ → ℕ} (t : ∀ x, τ₂ (e x) = τ x) {s} (q : M.Quick R₂ R' E o₂ ρ b τ₂ s) : M.Quick R R' E o ρ b τ s :=
  fun y hy => by
    have := q (e y) ((h.mark y).trans hy)
    rw [h.call, t] at this
    exact ends_mono (fun _ _ u => ⟨u.1, h.codes u.2.1, u.2.2⟩) this
variable [Data α'] [Nonempty α'] [∀ x, Inj (R x)] {ok ok₂ : Val → Prop}
omit h in
variable (R E M o) in
def hostOf (x : Q) (s : Val) : Low R' (R x × Val) := if o x then (fun r => (decode r.1, s)) <$> link E M.ans (pair (code x) s)
  else (fun r => (decode r.1.fst, r.1.snd)) <$> link E M.host (pair (code x) s)
omit h in
variable (E M o) in
def rest (p : Prog Q R α) (s : Val) : Low R' α' :=
  (p.serve (hostOf R E o M) s).bind fun r => (fun r => decode r.1) <$> link E M.last (pair (code r.1) r.2)
omit h [∀ x, Inj (R x)] in
theorem rest_ask (x k s) : (rest E o M (Prog.ask x k : Prog Q R α) s : Low R' α') = (hostOf R E o M x s).bind fun y => rest E o M (k y.1) y.2 :=
  Law.bind_assoc ..
omit [∀ x, Inj (R x)] [Data α'] [Nonempty α'] in
theorem Renames.pointwise {o' k} (p : Law.Pointwise o₂ o' k (hostOf (R' := R') R₂ E o₂ M)) : Law.Pointwise o o' k (hostOf (R' := R') R E o M) := fun x s hx => by
  obtain ⟨f, hf, ef⟩ := p (e x) s ((h.mark x).trans hx)
  refine ⟨back x <$> f, (Quantum.plain_map _).2 hf, ?_⟩
  have := congrArg (fun q => (fun r : R₂ (e x) × Val => (back x r.1, r.2)) <$> q) ef
  simp only [hostOf, if_pos ((h.mark x).trans hx), Functor.map_map, h.call] at this
  simp only [hostOf, if_pos hx, h.read x hx, Functor.map_map, this]
theorem Renames.own (hok : ∀ s, ok₂ s → ok s) (p : Prog Q R α) : ∀ s n, M.Own α' R' E o₂ ρ b ok₂ (named e back out (fun _ : Unit => p) ()) s n →
    M.Own α' R' E o ρ b ok p s n ∧ Agreed E ρ (rest E o₂ M (named e back out (fun _ : Unit => p) ()) s : Low R' α') (rest E o M p s) := by
  induction p with intro s n u
  | ret a =>
    refine ⟨⟨hok s u.1, h.out a ▸ u.2⟩, ?_⟩
    show Agreed E ρ (_ <$> link E M.last (pair (code (out a)) s)) _
    rw [h.out]; exact .refl _
  | draw l k ih => exact ⟨⟨hok s u.1, fun b hb => (ih b s n (u.2 b hb)).1⟩, .draw fun b hb => (ih b s n (u.2 b hb)).2⟩
  | ask x k ih =>
    have u₂ : if o₂ (e x) then _ else _ := u.2
    have split : named e back out (fun _ : Unit => Prog.ask x k) () = .ask (e x) fun r => named e back out (fun _ : Unit => k (back x r)) () := rfl
    rw [split, rest_ask, rest_ask, hostOf, hostOf, h.call]
    by_cases hx : o x
    · have hx₂ := (h.mark x).trans hx
      rw [if_pos hx₂] at u₂
      refine ⟨⟨hok s u.1, (if_pos hx).mpr fun r => let ⟨r₂, er⟩ := h.onto x hx r; er ▸ (ih _ s n (u₂ r₂)).1⟩, ?_⟩
      rw [if_pos hx₂, if_pos hx, Law.map_bind, Law.map_bind]
      refine .bind (fun r => ?_) _
      rw [h.read x hx]; exact (ih _ s n (u₂ _)).2
    · have hx₂ : ¬ o₂ (e x) := h.mark x ▸ hx
      rw [if_neg hx₂, h.call] at u₂
      refine ⟨⟨hok s u.1, (if_neg hx).mpr (ends_mono (fun r m v => ⟨v.1, ⟨h.codes v.2.1.1, v.2.1.2⟩,
        by rw [h.decode v.2.1.1]; exact (ih _ _ _ v.2.2).1⟩) u₂)⟩, ?_⟩
      rw [if_neg hx₂, if_neg hx, Law.map_bind, Law.map_bind]
      refine .along (c := fun _ => false) (m := 0) (along_of_pays (g := 1) (fun _ c => absurd c Bool.false_ne_true) one_pos u₂ fun r m _ v _ => ?_)
      rw [h.decode v.1.1]; exact (ih _ _ _ v.2).2
variable [Data I] [Nonempty I] [Data I']
theorem Renames.costs (hok : ∀ s, ok₂ s → ok s) {A : I → Prog Q R α} {ι T : ℕ}
    (c : M.Costs I' α' R' E o₂ ρ b (named e back out A) ι T ok₂) : M.Costs I' α' R' E o ρ b A ι T ok ∧ ∀ i : I', (code i).size ≤ ι →
      Close ρ 0 ((M.layer E o₂ : Layer I R₂ α₂ I' R' α').run (named e back out A) i) ((M.layer E o : Layer I R α I' R' α').run A i) := by
  refine ⟨fun i hi => ends_mono (fun r m v => ⟨v.1, v.2.1, (h.own hok _ _ _ v.2.2).1⟩) (c i hi), fun i hi => Agreed.close ?_⟩
  refine .along (c := fun _ => false) (m := 0) (along_map.2 (along_of_pays (g := 1) (fun _ c => absurd c Bool.false_ne_true) one_pos (c i hi) fun r m _ v _ => ?_))
  exact (h.own hok _ _ _ v.2).2
end Rime.Counted
