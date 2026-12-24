import Rime.Proof.OpenSessions.Base
import Rime.Proof.OpenSessions.OnceRel
import Rime.Proof.OpenSessions.Plan
open Common
noncomputable section
namespace Rime.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {α β : Type} (C' : PieceSet (setting ℓ W))
abbrev Both (ℓ : Line) (W : World ℓ.n) := Common.Two (Signing W.identity (Signers W)) (Low ℓ W)
def forger (ℓ : Line) (W : World ℓ.n) : Sim ℓ W (Both ℓ W) :=
  { drawn (fun x _ => call (Sum.inr (Sum.inr (Own.h x)))) fun y => call (Sum.inr (Sum.inl y)) with
    sign := fun i _ msg rnd => if h : Honest (G := setting ℓ W) i then above (⟨i, h⟩, (ascii "rime/open-65/session", msg), rnd) else pure none }
abbrev plain (ℓ : Line) (W : World ℓ.n) : Sim ℓ W (Low ℓ W) := drawn (fun x _ => base false x) fips
abbrev Keys (W : World ℓ.n) := (Signers W → Key) × List (Signers W × Signed)
def signs : (y : (Signers W × Signed × Key) ⊕ Bytes ⊕ Own ℓ W) → Keys W → Prog (Bytes ⊕ Own ℓ W) (Low ℓ W) (Both ℓ W y × Keys W)
  | .inl c, s => let y := W.identity.sign (W.identity.gen (s.1 c.1)).2 c.2.1.1 c.2.1.2 c.2.2
    pure (y, s.1, if y.isSome then (c.1, c.2.1) :: s.2 else s.2)
  | .inr z, s => .ask z fun v => .ret (v, s)
abbrev Left (ℓ : Line) (W : World ℓ.n) := Prog (Bytes ⊕ Own ℓ W) (Low ℓ W)
abbrev Right (ℓ : Line) (W : World ℓ.n) := Prog ((Signers W × Signed × Key) ⊕ Bytes ⊕ Own ℓ W) (Both ℓ W)
theorem signs_bind (p : Right ℓ W α) (f : α → Right ℓ W β) (t : Keys W) :
    (p >>= f).serve signs t = p.serve signs t >>= fun r => (f r.1).serve signs r.2 := Law.serve_bind ..
def Quiet (p : Left ℓ W α) (p' : Right ℓ W α) : Prop := ∀ t, p'.serve signs t = (·, t) <$> p
theorem Quiet.pure (a : α) : Quiet (ℓ := ℓ) (W := W) (Pure.pure a) (Pure.pure a) := fun _ => rfl
theorem Quiet.bind {p : Left ℓ W α} {p'} {f : α → Left ℓ W β} {f'} (h : Quiet p p') (h' : ∀ a, Quiet (f a) (f' a)) :
    Quiet (p >>= f) (p' >>= f') := fun t => by
  rw [signs_bind, h t, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun a => h' a t)
theorem Quiet.map {p : Left ℓ W α} {p'} (f : α → β) (h : Quiet p p') : Quiet (f <$> p) (f <$> p') := h.bind fun _ => .pure _
theorem Quiet.sample (p : PMF α) : Quiet (ℓ := ℓ) (W := W) (Common.sample p) (Common.sample p) := fun _ => rfl
theorem Quiet.call (z : Bytes ⊕ Own ℓ W) : Quiet (Common.call z) (Common.call (R := Both ℓ W) (Sum.inr z)) := fun _ => rfl
theorem Quiet.via {Q : Type} {R : Q → Type} {r : (x : Q) → Left ℓ W (R x)} {r'} (h : ∀ x, Quiet (r x) (r' x)) (q : Prog Q R α) :
    Quiet (q.via r) (q.via r') := by
  induction q with
  | ret a => exact .pure a
  | draw p k ih => exact fun t => congrArg _ (funext fun b => ih b t)
  | ask x k ih => exact (h x).bind ih
theorem quiet_h (x : Pt ℓ W) (K K') : Quiet ((plain ℓ W).h x K) ((forger ℓ W).h x K') := by
  cases x <;> exact Quiet.call _
theorem quiet_f (y : Bytes) : Quiet ((plain ℓ W).f y) ((forger ℓ W).f y) := Quiet.call _
def Still (p : M ℓ W (Low ℓ W) α) (p' : M ℓ W (Both ℓ W) α) : Prop := ∀ K, Quiet (p K) (p' K)
theorem Still.up {p : Left ℓ W α} {p'} (h : Quiet p p') : Still (Sess.up p) (Sess.up p') := fun _ => h.map _
theorem quiet_eager (g : Group (setting ℓ W)) (a k c pad U) :
    Quiet (eager (plain ℓ W).f g a k c pad U) (eager (forger ℓ W).f g a k c pad U) := by
  rw [eager_via, eager_via (forger ℓ W).f]; exact Quiet.via quiet_f _
theorem still : Closed (plain ℓ W) (forger ℓ W) Still where
  pure _ := fun _ => .pure _
  bind a b := fun K => (a K).bind fun r => b r.1 r.2
  look x := fun K => (quiet_h x K K).map _
  ask x := fun K => (quiet_h x K K).map _
  mu _ _ := fun _ => (quiet_f _).bind fun _ => (quiet_f _).bind fun _ => .pure _
  number _ := fun _ => .pure _
  close st x _ := fun K => Quiet.map _ (by cases st <;> exact quiet_h _ K K)
  «show» _ _ _ := fun _ => .pure _
  renew _ _ _ _ := fun _ => .pure _
  results g a k c pad U := .up (quiet_eager g a k c pad U)
  eager g a k c pad U := .up (quiet_eager g a k c pad U)
def To (t : Keys W) (ψ : α → Keys W) (p : M ℓ W (Low ℓ W) α) (p' : M ℓ W (Both ℓ W) α) : Prop :=
  ∀ K, (p' K).serve signs t = (fun r => (r, ψ r.1)) <$> p K
variable {t : Keys W} {ψ : β → Keys W}
theorem To.pure {b : β} (h : t = ψ b) : To t ψ (Pure.pure b) (Pure.pure b) := fun _ => h ▸ rfl
theorem To.bind {p : M ℓ W (Low ℓ W) α} {p'} {f : α → M ℓ W (Low ℓ W) β} {f'} (h : Still p p') (h' : ∀ a, To t ψ (f a) (f' a)) :
    To t ψ (p >>= f) (p' >>= f') := fun K => by
  rw [run_bind, run_bind, signs_bind, h K t, bind_map_left, _root_.map_bind]; exact congrArg _ (funext fun r => h' r.1 r.2)
theorem To.sure (a : α) {f : α → M ℓ W (Low ℓ W) β} {f'} (h : To t ψ (f a) (f' a)) : To t ψ (Pure.pure a >>= f) (Pure.pure a >>= f') := h
theorem To.ite {c : Prop} [Decidable c] {p q : M ℓ W (Low ℓ W) β} {p' q'} (h : c → To t ψ p p') (h' : ¬ c → To t ψ q q') :
    To t ψ (if c then p else q) (if c then p' else q') := by split <;> [exact h ‹_›; exact h' ‹_›]
theorem To.sign {i : Parties ℓ} (hi : Honest (G := setting ℓ W) i) {ks : Key} (e : t.1 ⟨i, hi⟩ = ks) (msg rnd)
    {f : Option W.identity.Sig → M ℓ W (Low ℓ W) β} {f'} (h : To t ψ (f none) (f' none))
    (h' : ∀ y, To (t.1, (⟨i, hi⟩, (ascii "rime/open-65/session", msg)) :: t.2) ψ (f (some y)) (f' (some y))) :
    To t ψ (up ((plain ℓ W).sign i ks msg rnd) >>= f) (up ((forger ℓ W).sign i ks msg rnd) >>= f') := fun K => by
  subst e
  have : (forger ℓ W).sign i (t.1 ⟨i, hi⟩) msg rnd = above (⟨i, hi⟩, (ascii "rime/open-65/session", msg), rnd) := dif_pos hi
  rw [this]
  show (f' (W.identity.sign (W.identity.gen (t.1 ⟨i, hi⟩)).2 _ msg rnd) K).serve signs (t.1, if Option.isSome (W.identity.sign (W.identity.gen (t.1 ⟨i, hi⟩)).2 _ msg rnd) then _ else _) =
    _ <$> f (W.identity.sign (W.identity.gen (t.1 ⟨i, hi⟩)).2 _ msg rnd) K
  cases W.identity.sign (W.identity.gen (t.1 ⟨i, hi⟩)).2 (ascii "rime/open-65/session") msg rnd with
  | none => exact h K
  | some y => exact h' y K
def added (gid : Dig) (i : Signers W) (n : List (Note (setting ℓ W))) : List (Signers W × Signed) :=
  n.filterMap fun | .bind _ ct _ => some (i, (ascii "rime/open-65/session", signed gid (_root_.Rime.number (G := setting ℓ W) i.1) ct)) | _ => none
theorem step_signs (g : Group (setting ℓ W)) (a : Share (setting ℓ W)) (hi : Honest (G := setting ℓ W) a.i) (t : Keys W)
    (e : t.1 ⟨a.i, hi⟩ = a.ks) (room x s) : To t (fun r => (t.1, added g.gid ⟨a.i, hi⟩ r.1.2.2 ++ t.2))
      (step (plain ℓ W) C' g a room x s) (step (forger ℓ W) C' g a room x s) := by
  have c := still (ℓ := ℓ) (W := W)
  have seeds : Still ((plain ℓ W).seeds g.gid a.i) ((forger ℓ W).seeds g.gid a.i) := .up (.sample _)
  obtain ⟨so, st⟩ := s
  cases x with
  | offer => exact To.ite (fun _ => To.bind (c.offer g a seeds) fun _ => To.pure rfl) fun _ => To.pure rfl
  | commit u salt S =>
    rcases so with _ | o
    · exact To.pure rfl
    refine To.ite (fun _ => To.bind (c.commit C' g a o salt S fun _ => .up (.sample _)) fun r => ?_) fun _ => To.pure rfl
    rcases r with _ | k
    · exact To.pure rfl
    · exact To.bind (c.offer g a seeds) fun _ => To.pure rfl
  | reveal u pick cms sealed ctx M' =>
    rcases st with _ | ⟨k, _ | c'⟩ <;> [exact To.pure rfl; skip; exact To.pure rfl]
    refine To.ite (fun _ => To.ite (fun _ => To.bind (c.mu _ _) fun mu => To.bind (c.look _) fun ct =>
      To.ite (fun _ => To.sign hi e _ _ (To.pure rfl) fun sig => ?_) fun _ => To.pure rfl) fun _ => To.pure rfl) fun _ => To.pure rfl
    exact To.ite (fun _ => To.sure (some k) (To.bind (c.shows _ _ _ _ _) fun _ => To.pure rfl)) fun _ =>
      To.sure (some k) (To.bind (c.shows _ _ _ _ _) fun _ => To.pure rfl)
  | sign u sd sig =>
    rcases st with _ | ⟨k, _ | c'⟩ <;> [exact To.pure rfl; exact To.pure rfl; skip]
    refine To.ite (fun _ => To.bind (c.each fun _ => c.ite (fun _ => c.look _) fun _ => c.pure _) fun o =>
      To.ite (fun _ => To.bind (fun _ => .pure _) fun _ => To.bind (c.each fun _ => c.ask _) fun _ => To.bind ?_ fun _ =>
        To.ite (fun _ => To.bind (c.outcomes _ _ _ _ _ _) fun _ => To.pure rfl) fun _ => To.pure rfl) fun _ => To.pure rfl)
      fun _ => To.pure rfl
    by_cases q : Hidden C' a.i k.S
    · rw [if_pos q, if_pos q]; exact c.results _ _ _ _ _ _
    · rw [if_neg q, if_neg q]; exact c.eager _ _ _ _ _ _
theorem step_ks (g : Group (setting ℓ W)) (i ks ks' E room) (x : Req ℓ W) (s) :
    step (forger ℓ W) C' g ⟨i, ks, E⟩ room x s = step (forger ℓ W) C' g ⟨i, ks', E⟩ room x s := by
  cases x <;> rfl
end Rime.Sess
