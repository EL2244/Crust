import Refine.Nunatak.Statement.JoinedSigned
import Nunatak.Engine.Keygen.Proof.Signed.Core
import Common.Tools.Calls
/-! # The counts of the stripped adversary and of the forgers -/
noncomputable section
namespace Refine.Nunatak.Joined.Signed
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine.Keygen.Signed (Scheme shut shut_calls)
open Refine.Nunatak.Keygen.Linked (Identity)
open Refine.Nunatak.Code (Output)

variable {B : Keygen.Hashes} {Γ : Scheme} {α β : Type} (c : Party) (keys : Identity) (ks : Party → Γ.PK × Γ.SK)
abbrev Replies (B : Keygen.Hashes) (Γ : Scheme) := Two (Run.Reply (B := B) (Γ := Γ)) Whole.Move.Reply
abbrev Under (B : Keygen.Hashes) := Two (Bound.Run.Reply (B := B)) Whole.Move.Reply
/-- The answers of the second stage. -/
def wrap : (x : Run B Γ ⊕ Whole.Move) → List Memo → Bound.Second B (Replies B Γ x × List Memo)
  | .inl m, N => (layer c keys ks m N).via fun y => call (R := Under B) (.inl y)
  | .inr m, N => (·, N) <$> call (R := Under B) (.inr m)
theorem rest_eq (A : Stages B Γ) (x key both) :
    (stripped c keys ks A).rest x key both = Prod.fst <$> (A.rest x.1 key both).serve (wrap c keys ks) x.2 := by
  unfold stripped; dsimp only; congr 2
/-- A call below that o marks comes from a call above that u marks. -/
structure Pays (o : Bound.Run B → Bool) (u : Run B Γ → Bool) : Prop where
  start : ∀ ρ, o (.start ρ) = u (.start ρ)
  deliver : ∀ k i z src s, o (.deliver k i z src) = u (.deliver k i z s)
  oracle : ∀ z, o (.oracle z) = u (.oracle z)
  opens : ∀ k i, o (.opens k i) = u (.opens k i)
theorem layer_calls {o : Bound.Run B → Bool} {u : Run B Γ → Bool} (h : Pays o u) (m : Run B Γ) (N) :
    (layer c keys ks m N).Calls o (1 * (u m).toNat) := by
  rw [one_mul]
  cases m with
  | start ρ => exact .bind_le (.call _) (fun _ => .pure _ 0) (by rw [h.start]; rfl)
  | deliver k i z s =>
    simp only [layer]
    split
    · trivial
    · refine .bind_le (shut_calls _ _) (fun y => .bind_le (.call _) (b := 0) (fun r => ?_) (by rw [h.deliver _ _ _ _ s]; rfl)) (zero_add _).le
      split
      · trivial
      · split
        · exact .bind_le (shut_calls _ _) (fun _ => .pure _ 0) le_rfl
        · trivial
  | oracle z => exact .map ((Prog.Calls.call _).mono (by rw [h.oracle]))
  | opens k i => exact .map ((Prog.Calls.call _).mono (by rw [h.opens]))
  | other i m =>
    simp only [layer]
    split
    exacts [trivial, .map ((shut_calls _ _).mono (Nat.zero_le _))]
  | abroad i x cts =>
    simp only [layer]
    split
    exacts [trivial, .map ((shut_calls _ _).mono (Nat.zero_le _))]
variable {o : Bound.Run B ⊕ Whole.Move → Bool} {u : Run B Γ ⊕ Whole.Move → Bool}
  (h : Pays (fun m => o (.inl m)) fun m => u (.inl m)) (h' : ∀ m, o (.inr m) = u (.inr m))
include h h' in
theorem wrap_calls (x N) : (wrap c keys ks x N).Calls o (1 * (u x).toNat) := by
  rcases x with m | m
  · exact (Prog.Calls.via (k := 1) (o := fun m => o (.inl m)) (fun _ => (Prog.Calls.call _).mono (one_mul _).ge)
      (layer_calls c keys ks h m N)).mono (one_mul _).le
  · exact .map ((Prog.Calls.call _).mono (by rw [h', one_mul]))
include h h' in
theorem serve_calls {p : Second B Γ α} {n} (k : p.Calls u n) (N) : (p.serve (wrap c keys ks) N).Calls o n :=
  (Prog.Calls.serve (wrap_calls c keys ks h h') k N).mono (one_mul _).le
theorem serve_first (p : Prog (Run B Γ) Run.Reply α) (N) :
    (p.via fun y => call (R := Replies B Γ) (.inl y)).serve (wrap c keys ks) N =
      (p.serve (layer c keys ks) N).via fun y => call (R := Under B) (.inl y) := by
  rw [serve_via, via_serve]
  exact congrArg (p.serve · N) (funext fun x => funext fun s => serve_call _ _ _)
include h h' in
theorem whole_calls (A : Stages B Γ) (key both) {n}
    (k : Prog.Calls u (do
      let (_, x) ← A.first.via fun y => call (R := Two Run.Reply Whole.Move.Reply) (.inl y)
      A.rest x key both : Second B Γ Output) n) : Prog.Calls o (do
      let (_, x) ← (stripped c keys ks A).first.via fun y => call (R := Two Bound.Run.Reply Whole.Move.Reply) (.inl y)
      (stripped c keys ks A).rest x key both : Bound.Second B Output) n := by
  have a := serve_calls c keys ks h h' k []
  rw [serve_seq, serve_first] at a
  simp only [rest_eq]
  show Prog.Calls o ((((fun r => (r.1.1, r.1.2, r.2)) <$> A.first.serve (layer c keys ks) []).via _) >>= _) n
  rw [via_map]
  erw [bind_map_left]
  have := a.map (f := Prod.fst)
  rwa [map_bind] at this
theorem carries_map (f : α → β) {p : Bound.Second B α} {T} (h : Bound.Carries p T) : Bound.Carries (f <$> p) T := by
  induction p generalizing T with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with m | m
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem carries_left (q : Prog (Bound.Run B) Bound.Run.Reply α) {f : α → Bound.Second B β} {T} (h : ∀ a, Bound.Carries (f a) T) :
    Bound.Carries ((q.via fun y => call (R := Under B) (.inl y)).bind f) T := by
  induction q with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem carries_serve {p : Second B Γ α} {T} (h : Carries p T) (N) : Bound.Carries (p.serve (wrap c keys ks) N) T := by
  induction p generalizing T N with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b) N
  | ask x k ih =>
    rcases x with m | m
    · exact carries_left _ fun r => ih r.1 (h r.1) r.2
    · exact ⟨h.1, fun r => ih r (h.2 r) N⟩

/-! ## The asks to sign -/

/-- The moves that may ask for a signature. -/
def signs : Run B Γ ⊕ Whole.Move → Bool := (· matches .inl (.deliver ..) | .inl (.other ..) | .inl (.abroad ..))
variable (C : Keygen.Linked.Outside B) (D : Whole.Outside) (T : Keygen.Game.Tables B × Whole.Tables) (pk : Party → Γ.PK)
theorem runs_calls (closed) (m : Run B Γ) (s) : (runs C T c pk keys closed m s).Calls (fun _ => true) (1 * (signs (.inl m)).toNat) := by
  rw [one_mul]
  cases m with
  | start ρ =>
    simp only [runs]
    split
    exacts [trivial, .map (shut_calls _ _)]
  | deliver k i z g =>
    simp only [runs]
    split
    · trivial
    split
    swap
    · trivial
    split
    · trivial
    unfold deliver
    refine .bind_le (shut_calls _ _) (b := 1) (fun y => ?_) le_rfl
    dsimp only
    split
    · trivial
    rename_i o _ _
    split
    · refine .bind_le (a := 1) ?_ (fun _ => .pure _ 0) le_rfl
      cases o
      exacts [trivial, .call_one _]
    · trivial
  | oracle z => trivial
  | opens k i =>
    simp only [runs]
    split
    exacts [trivial, .map (shut_calls _ _)]
  | other i m =>
    simp only [runs]
    split
    exacts [trivial, .map (.call_one _)]
  | abroad i x cts =>
    simp only [runs]
    split
    exacts [trivial, .map (.call_one _)]
theorem first_calls {ι γ : Type} [Nonempty ι] (closed) (p : Prog (Run B Γ) Run.Reply α) (s) {f : ι → α → Second B Γ β}
    {g : α × State B Γ → Signing Γ γ} (hfg : ∀ b m, (∀ i, (f i b.1).Calls signs m) → (g b).Calls (fun _ => true) m) {m : ℕ}
    (h : ∀ i, ((p.via fun y => call (R := Replies B Γ) (.inl y)) >>= f i).Calls signs m) :
    (p.serve (runs C T c pk keys closed) s >>= g).Calls (fun _ => true) m := by
  induction p using Prog.induction_do generalizing m s with
  | hp a => exact hfg (a, s) m h
  | hs β l k ih => exact fun b => ih b s fun i => h i b
  | hc x k ih =>
    simp only [via_bind, via_call, bind_assoc, serve_seq, serve_call] at h ⊢
    have h1 : (signs (.inl x)).toNat ≤ m := (h (Classical.arbitrary _)).1
    exact (runs_calls c keys C T pk closed x s).bind_le (fun r => ih r.1 _ fun i => (h i).2 r.1)
      (by rw [one_mul]; exact le_of_eq (Nat.add_sub_cancel' h1))
theorem play_calls (J strong) (A : Stages B Γ) {n₁ n d r m b o s} (M : A.Makes n₁ n d r m b o s) :
    (play C D T c pk keys J strong A).Calls (fun _ => true) s := by
  unfold play
  refine first_calls c keys C T pk (ι := Key × Bool) _ A.first _ (f := fun i y => A.rest y.2 i.1 i.2) ?_ fun i => (M.keys i.1 i.2).2.2.2
  rintro ⟨⟨k, x⟩, w⟩ m h
  dsimp only at h ⊢
  have alone (y : nunatak.keygen.Share) (key) : Prog.Calls (fun _ => true) (do
      let (o, s) ← (A.rest x key false).serve (fun
        | .inl m, s => runs C T c pk keys (Bound.named c k) m s
        | .inr m, s => pure (lonely T m, s)) w
      pure (s.w.broke = true ∨ mldsa.verify.verify_internal .MlDsa65 y.pk.deref o.msg o.sig ≠ .ok false, s) :
        Signing Γ (Prop × State B Γ)) m := by
    refine .bind_le (Prog.Calls.serve (k := 1) ?_ (h (key, false)) _) (fun _ => .pure _ 0) (one_mul _).le
    rintro (y | y) s
    exacts [runs_calls c keys C T pk _ y s, trivial]
  split
  · trivial
  rcases kept w.w.plain (Nunatak.Whole.Bound.pairAt c k (c + 1)) (c + 1) with _ | y <;>
    rcases kept w.w.plain (Nunatak.Whole.Bound.pairAt c k (c + 2)) (c + 2) with _ | y' <;> dsimp only
  · trivial
  · rcases Batch.the (Names y') with _ | key
    exacts [trivial, alone y' key]
  · rcases Batch.the (Names y) with _ | key
    exacts [trivial, alone y key]
  rcases Batch.the (OneKey c y y') with _ | K
  · trivial
  refine .bind_le (Prog.Calls.serve (k := 1) ?_ (h (_, true)) _) (fun _ => .pure _ 0) (one_mul _).le
  rintro (y | y) s
  exacts [.map (runs_calls c keys C T pk _ y s.1), .map (shut_calls _ _)]

theorem counted : Counted := fun B Γ _ c => by
  refine ⟨fun keys ks A => ?_, fun C D T enc J strong j A n₁ n d r m b o s M key => ?_⟩
  · have rest {v : Whole.Move → Bool} {n} (k : ∀ x key both, (A.rest x key both).Calls (Sum.elim (fun _ => false) v) n)
        (x key both) : ((stripped c keys ks A).rest x key both).Calls (Sum.elim (fun _ => false) v) n := by
      rw [rest_eq]
      exact (serve_calls c keys ks ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) (k ..) _).map
    refine ⟨rest, fun n₁ n d r m b o s h => ⟨?_, fun key both => ⟨?_, ?_, ?_⟩, fun x key both => ⟨?_, ?_, ?_⟩⟩, fun T h x key => ?_⟩
    · exact .map ((Prog.Calls.serve (layer_calls c keys ks ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩)
        h.starts []).mono (one_mul _).le)
    · exact whole_calls c keys ks ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) A key both
        (h.keys key both).1
    · exact whole_calls c keys ks ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) A key both
        (h.keys key both).2.1
    · exact whole_calls c keys ks ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl) A key both
        (h.keys key both).2.2.1
    · exact rest (fun x key both => (h.batches x key both).1) x key both
    · exact rest (fun x key both => (h.batches x key both).2.1) x key both
    · exact rest (fun x key both => (h.batches x key both).2.2) x key both
    · rw [rest_eq]; exact carries_map _ (carries_serve c keys ks (h x.1 key) _)
  · unfold toEuf
    refine .bind_le (shut_calls _ _) (fun k => .bind_le (Prog.Calls.via (k := 1) (m := s) (o := fun _ => true) (fun y => ?_) ?_)
      (fun _ => .pure _ 0) (one_mul _).le) (zero_add _).le
    · split
      exacts [.call_one _, (shut_calls _ _).mono (Nat.zero_le _)]
    · unfold onKeys
      dsimp only
      split <;> split
      exacts [.map (play_calls c _ C D T _ J strong _ (M _)), trivial, .map (play_calls c _ C D T _ J strong _ (M _)), trivial]

end Refine.Nunatak.Joined.Signed
