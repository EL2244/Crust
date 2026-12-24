import Common.Hops.Proof.LawVia
import Quantum.Proof.BaseServe
import Rime.Mldsa87.Proof.Stamped.Base
import Rime.Mldsa87.Proof.Stamped.InvMove
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Share.Hop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Mldsa87.Stamped (Req Batch)
variable {ρ : Row} {W : World ρ.n} {Q Q' α β γ δ τ τ' : Type} {R : Q → Type} {R' : Q' → Type}

def Tied (r : α → β → Prop) (p : PMF α) (p' : PMF β) : Prop := ∀ (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞),
  ((∀ a b, r a b → F a ≤ F' b) → avg p F ≤ avg p' F') ∧ ((∀ a b, r a b → F' b ≤ F a) → avg p' F' ≤ avg p F)
variable {r : α → β → Prop} {r' : γ → δ → Prop} {p : PMF α} {p' : PMF β}
theorem Tied.pure {a b} (h : r a b) : Tied r (.pure a) (.pure b) := fun F F' => by
  rw [avg_pure, avg_pure]; exact ⟨fun e => e a b h, fun e => e a b h⟩
theorem Tied.bind {f : α → PMF γ} {f' : β → PMF δ} (h : Tied r p p') (h' : ∀ a b, r a b → Tied r' (f a) (f' b)) :
    Tied r' (p.bind f) (p'.bind f') := fun F F' => by
  rw [avg_bind, avg_bind]
  exact ⟨fun e => (h _ _).1 fun a b x => (h' a b x F F').1 e, fun e => (h _ _).2 fun a b x => (h' a b x F F').2 e⟩
theorem Tied.map {f : α → γ} {f' : β → δ} (h : Tied r p p') (h' : ∀ a b, r a b → r' (f a) (f' b)) : Tied r' (p.map f) (p'.map f') :=
  h.bind fun a b x => .pure (h' a b x)
theorem Tied.mono {r₁ : α → β → Prop} (h : Tied r p p') (h' : ∀ a b, r a b → r₁ a b) : Tied r₁ p p' := fun F F' =>
  ⟨fun e => (h F F').1 fun a b x => e a b (h' a b x), fun e => (h F F').2 fun a b x => e a b (h' a b x)⟩
theorem Tied.refl (p : PMF α) : Tied (fun a b => a = b ∧ a ∈ p.support) p p := fun _ _ =>
  ⟨fun e => avg_le_avg p fun a h => e a a ⟨rfl, h⟩, fun e => avg_le_avg p fun a h => e a a ⟨rfl, h⟩⟩
theorem Tied.draw (q : PMF γ) {f : γ → PMF α} {f' : γ → PMF β} (h : ∀ c ∈ q.support, Tied r (f c) (f' c)) :
    Tied r (q.bind f) (q.bind f') := (Tied.refl q).bind fun a _ x => x.1 ▸ h a x.2
theorem Tied.drop (q : PMF γ) {f : γ → PMF α} (h : ∀ c, Tied r (f c) p') : Tied r (q.bind f) p' := fun F F' => by
  rw [avg_bind]
  exact ⟨fun e => (avg_le_avg q fun c _ => (h c F F').1 e).trans (avg_const ..).le,
    fun e => (avg_const q _).ge.trans (avg_le_avg q fun c _ => (h c F F').2 e)⟩
theorem Tied.left {P : α → Prop} (h : Tied r p p') (hp : ∀ a ∈ p.support, P a) : Tied (fun a b => r a b ∧ P a) p p' := fun F F' => by
  refine ⟨fun e => (avg_le_avg p (g := fun a => if P a then F a else 0) fun a x => (if_pos (hp a x)).ge).trans
    ((h _ F').1 fun a b x => ?_), fun e => ((h (fun a => if P a then F a else ⊤) F').2 fun a b x => ?_).trans
      (avg_le_avg p fun a x => (if_pos (hp a x)).le)⟩ <;> split_ifs with c
  exacts [e a b ⟨x, c⟩, bot_le, e a b ⟨x, c⟩, le_top]
theorem Tied.eq {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞} (h : Tied r p p') (e : ∀ a b, r a b → F a = F' b) : avg p F = avg p' F' :=
  le_antisymm ((h F F').1 fun a b x => (e a b x).le) ((h F F').2 fun a b x => (e a b x).ge)
theorem leaves_support {H : (y : Q) → τ → PMF (R y × τ)} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (t : τ) :
    ∀ a ∈ (lawWith H p t).support, P a.1 := by
  induction p generalizing t with
  | ret b => intro a x; rw [(PMF.mem_support_pure_iff ..).1 x]; exact h
  | draw q k ih => intro a x; obtain ⟨b, -, x⟩ := (PMF.mem_support_bind_iff ..).1 x; exact ih b (h b) t a x
  | ask y k ih => intro a x; obtain ⟨b, -, x⟩ := (PMF.mem_support_bind_iff ..).1 x; exact ih b.1 (h _) b.2 a x

variable (H : (y : Q) → τ → PMF (R y × τ)) (H' : (y : Q') → τ' → PMF (R' y × τ')) (Rel : Kept ρ W → τ → Kept ρ W → τ' → Prop)
def At (p : Prog Q R (α × Kept ρ W)) (t : τ) (p' : Prog Q' R' (α × Kept ρ W)) (t' : τ') : Prop :=
  Tied (fun a b => a.1.1 = b.1.1 ∧ Rel a.1.2 a.2 b.1.2 b.2) (lawWith H p t) (lawWith H' p' t')
structure Both (p : KS ρ W R α) (p' : KS ρ W R' α) : Prop where
  run : ∀ K t K' t', Rel K t K' t' → At H H' Rel (p K) t (p' K') t'
variable {H H' Rel}
theorem At.bind {p : Prog Q R (α × Kept ρ W)} {t p' t'} {g : α → KS ρ W R β} {g' : α → KS ρ W R' β}
    (h : At H H' Rel p t p' t') (h' : ∀ a, Both H H' Rel (g a) (g' a)) :
    At H H' Rel (p.bind fun x => g x.1 x.2) t (p'.bind fun x => g' x.1 x.2) t' := by
  unfold At; rw [lawWith_bind, lawWith_bind]
  exact Tied.bind h fun a b x => x.1 ▸ (h' a.1.1).run _ _ _ _ x.2
theorem both_pure (a : α) : Both H H' Rel (pure a : KS ρ W R α) (pure a) := ⟨fun _ _ _ _ x => .pure ⟨rfl, x⟩⟩
theorem both_modify {f : Kept ρ W → Kept ρ W} (h : ∀ K t K' t', Rel K t K' t' → Rel (f K) t (f K') t') :
    Both H H' Rel (modify f : KS ρ W R Unit) (modify f) := ⟨fun _ _ _ _ x => .pure ⟨rfl, h _ _ _ _ x⟩⟩
theorem both_then {p : KS ρ W R α} {p' : KS ρ W R' α} {f : α → KS ρ W R β} {f' : α → KS ρ W R' β} (h : Both H H' Rel p p')
    (h' : ∀ a, Both H H' Rel (f a) (f' a)) : Both H H' Rel (p >>= f) (p' >>= f') :=
  ⟨fun K t K' t' x => At.bind (h.run K t K' t' x) h'⟩
theorem both_sample (q : PMF α) : Both H H' Rel (up (sample q) : KS ρ W R α) (up (sample q)) :=
  ⟨fun _ _ _ _ x => .draw q fun _ _ => .pure ⟨rfl, x⟩⟩
theorem both_ite {b : Prop} {_ : Decidable b} {p q : KS ρ W R α} {p' q' : KS ρ W R' α} (h : Both H H' Rel p p')
    (h' : Both H H' Rel q q') : Both H H' Rel (if b then p else q) (if b then p' else q') := by split_ifs <;> assumption
theorem both_ite' {b : Prop} {_ : Decidable b} {p q : KS ρ W R α} {p' q' : KS ρ W R' α} (h : b → Both H H' Rel p p')
    (h' : Both H H' Rel q q') : Both H H' Rel (if b then p else q) (if b then p' else q') := by
  split_ifs with e; exacts [h e, h']
theorem both_elim {o : Option β} {p : KS ρ W R α} {p' : KS ρ W R' α} {f : β → KS ρ W R α} {f' : β → KS ρ W R' α}
    (h : Both H H' Rel p p') (h' : ∀ b, Both H H' Rel (f b) (f' b)) : Both H H' Rel (o.elim p f) (o.elim p' f') := by
  cases o <;> [exact h; exact h' _]
theorem both_each {j : ℕ} {f : Fin j → KS ρ W R α} {f' : Fin j → KS ρ W R' α} (h : ∀ i, Both H H' Rel (f i) (f' i)) :
    Both H H' Rel (each j f) (each j f') := by
  induction j with
  | zero => exact both_pure _
  | succ j ih => exact both_then (h 0) fun _ => both_then (ih fun i => h i.succ) fun _ => both_pure _
variable (H H' Rel) in
def Read (K K' : Kept ρ W) (p : Prog Q R α) (t : τ) (p' : Prog Q' R' α) (t' : τ') : Prop :=
  Tied (fun a b => a.1 = b.1 ∧ Rel K a.2 K' b.2) (lawWith H p t) (lawWith H' p' t')
theorem Read.at {p : Prog Q R α} {p' : Prog Q' R' α} {K t K' t'} (h : Read H H' Rel K K' p t p' t')
    {φ : α → β} {ψ ψ' : α → Kept ρ W} (k : ∀ a t t', Rel K t K' t' → Rel (ψ a) t (ψ' a) t') :
    At H H' Rel ((fun a => (φ a, ψ a)) <$> p) t ((fun a => (φ a, ψ' a)) <$> p') t' := by
  unfold At; rw [lawWith_map, lawWith_map]
  exact Tied.map h fun a b x => ⟨congrArg φ x.1, x.1 ▸ k _ _ _ x.2⟩
abbrev _root_.Rime.Mldsa87.Share.Kept.bound (K : Kept ρ W) (gid : Dig) (i : Fin ρ.n) (a : Tok ρ W) (c : Batch ρ) (v : Seed × Dig) :
    Kept ρ W := K.shows gid i { a with sd := v.1, pad := v.2 } c
def binds (m : Sim ρ W R) (g : Group (Gs ρ W)) (i : Fin ρ.n) (a : Tok ρ W) (c : Batch ρ) (K : Kept ρ W) :
    Prog Q R ((Seed × Dig) × Kept ρ W) :=
  (m.plan g i a c K).bind fun r => (fun v => (v, r.2.bound g.gid i a c v)) <$> m.shown (g.gid, i) a r.2.book
variable (H H' Rel) in
structure Match (m : Sim ρ W R) (m' : Sim ρ W R') : Prop where
  h : ∀ x K t K' t', Rel K t K' t' → Read H H' Rel K K' (m.h K.book x) t (m'.h K'.book x) t'
  f : ∀ y K t K' t', Rel K t K' t' → Read H H' Rel K K' (m.f K.book y) t (m'.f K'.book y) t'
  close : ∀ st n K t K' t', Rel K t K' t' → Read H H' Rel K K' (m.close st n) t (m'.close st n) t'
  mask : ∀ i S a lab v, Both H H' Rel (m.mask i S a lab v) (m'.mask i S a lab v)
  looked : ∀ x d K t K' t', Rel K t K' t' → Rel (if marked x ∧ ¬ K.book.written x then K.note (.s x) d else K) t
    (if marked x ∧ ¬ K'.book.written x then K'.note (.s x) d else K') t'
  note : ∀ z d K t K' t', Rel K t K' t' → Rel (K.note z d) t (K'.note z d) t'
  made : ∀ i n d K t K' t', Rel K t K' t' → Rel (K.made i n d) t (K'.made i n d) t'
  signed : ∀ e K t K' t', Rel K t K' t' → Rel { K with signed := e :: K.signed } t { K' with signed := e :: K'.signed } t'
variable {m : Sim ρ W R} {m' : Sim ρ W R'} (M : Match H H' Rel m m')
include M
theorem both_look (x : Pt ρ W) : Both H H' Rel (look m x) (look m' x) :=
  ⟨fun K t K' t' e => (M.h x K t K' t' e).at fun _ _ _ e => M.looked _ _ _ _ _ _ e⟩
theorem both_onF (p : P α) : Both H H' Rel (onF m p) (onF m' p) := by
  induction p with
  | ret a => exact both_pure a
  | draw q k ih => exact ⟨fun K t K' t' e => .draw q fun b _ => (ih b).run K t K' t' e⟩
  | ask y k ih => exact ⟨fun K t K' t' e => At.bind ((M.f y K t K' t' e).at (φ := id) fun _ _ _ e => M.note _ _ _ _ _ _ e) ih⟩
theorem both_offer : Both H H' Rel (offer m) (offer m') := by
  unfold offer; exact both_then (both_sample _) fun _ => both_look M _
theorem both_share (i E k a ct X u j d c) : Both H H' Rel (share m i E k a ct X u j d c) (share m' i E k a ct X u j d c) := by
  rw [share, share]
  refine both_ite (both_then (both_look M _) fun lab => ?_) (both_pure _)
  generalize bare a.body j d c _ + _ = v
  exact ⟨fun K t K' t' e => At.bind (g := fun z => pure (some z)) (g' := fun z => pure (some z))
    ((M.mask i a.S (ct, j) lab v).run K t K' t' e) fun _ => both_pure _⟩
theorem both_answers (g i E k a total D mu ct d) :
    Both H H' Rel (answers m g i E k a total D mu ct d) (answers m' g i E k a total D mu ct d) := by
  unfold answers
  exact both_then (both_each fun _ => both_look M _) fun _ => both_then (both_onF M _) fun _ => both_then (both_look M _) fun _ =>
    both_then (both_sample _) fun _ => both_then (both_each fun _ => both_elim (both_pure _) fun _ => both_share M ..) fun _ =>
      both_pure _
theorem both_sign (g i E k room n u sd ctr ctx msg l) :
    Both H H' Rel (step m g i E k room n (.sign u sd ctr ctx msg) l) (step m' g i E k room n (.sign u sd ctr ctx msg) l) := by
  rw [step, step]
  split
  · refine both_ite (both_then (both_each fun _ => both_ite (both_look M _) (both_pure _)) fun _ => both_ite ?_ (both_pure _))
      (both_pure _)
    refine both_then (both_look M _) fun _ => both_then (both_onF M _) fun _ => both_then (both_look M _) fun _ => ?_
    refine both_then (both_modify (M.signed _)) fun _ => both_ite ?_ (both_pure _)
    refine both_then (both_each fun _ => both_look M _) fun _ => both_ite (both_then (both_sample _) fun _ => ?_) (both_pure _)
    exact both_ite (both_pure _) (both_then (both_answers M ..) fun _ => both_pure _)
  · exact both_pure _
theorem both_commit (g i E k room n u salt S l) :
    Both H H' Rel (step m g i E k room n (.commit u salt S) l) (step m' g i E k room n (.commit u salt S) l) := by
  rw [step, step]
  split_ifs
  · exact both_then (both_sample _) fun _ => both_elim (both_pure _) fun _ =>
      both_then ⟨fun K t K' t' e => (M.close _ _ K t K' t' e).at fun _ _ _ e => e⟩ fun _ =>
        both_then (both_modify (M.made _ _ _)) fun _ => both_then (both_offer M) fun _ => both_pure _
  · exact both_pure _
omit M in
theorem step_bound (m : Sim ρ W R) (g i E k room n) {u cms total} {l : Link ρ W} {a} (o : l.other = some (a, none)) (h₁ : a.u = u)
    (h₂ : cms i = a.cm) (K) : step m g i E k room n (.bind u cms total) l K = (binds m g i a ⟨cms, total⟩ K).bind fun x =>
      .ret ((some x.1.1, { l with other := some ({ a with sd := x.1.1, pad := x.1.2 }, some ⟨cms, total⟩) }, []), x.2) := by
  rw [step]
  simp only [o]
  rw [if_pos h₁, if_pos h₂, binds, Law.bind_assoc]
  refine congrArg (m.plan g i a _ K).bind (funext fun r => ?_)
  rw [Law.map_bind]
  exact Law.map_bind (·, r.2) (m.shown (g.gid, i) a r.2.book) _
theorem at_step (g i E k room n x l) {K t K' t'} (e : Rel K t K' t')
    (bind : ∀ a c, l.other = some (a, none) → c.cms i = a.cm → At H H' Rel (binds m g i a c K) t (binds m' g i a c K') t') :
    At H H' Rel (step m g i E k room n x l K) t (step m' g i E k room n x l K') t' := by
  cases x with
  | offer => rw [step, step]; exact (both_ite (both_then (both_offer M) fun _ => both_pure _) (both_pure _)).run _ _ _ _ e
  | commit u salt S => exact (both_commit M ..).run _ _ _ _ e
  | sign u sd ctr ctx msg => exact (both_sign M ..).run _ _ _ _ e
  | bind u cms total =>
    by_cases h : ∃ a, l.other = some (a, none) ∧ a.u = u ∧ cms i = a.cm
    · obtain ⟨a, o, h₁, h₂⟩ := h
      rw [step_bound m g i E k room n o h₁ h₂, step_bound m' g i E k room n o h₁ h₂]
      unfold At; rw [lawWith_bind, lawWith_bind]
      exact Tied.bind (bind a ⟨cms, total⟩ o h₂) fun a b x => .pure ⟨by simp only [x.1], x.2⟩
    · refine Both.run ?_ _ _ _ _ e
      rw [step, step]
      split
      · next a o => exact both_ite' (fun h₁ => both_ite' (fun h₂ => (h ⟨a, o, h₁, h₂⟩).elim) (both_pure _)) (both_pure _)
      · exact both_pure _
end Rime.Mldsa87.Share.Hop
