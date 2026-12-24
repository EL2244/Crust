import MoulinCores.Witness.Engine.Signs.KeysPlan
import MoulinCores.Witness.Engine.First.Honest.Join

/-! # The four games with another last test

Each game ends with a test on the verdict of the stock verifier, the book and the message. With the test `forged` these are the games of the bounds. With the test
`signed` they say that a run has signed. The oracles after the batches are random, as in the bounds, or a fixed function answers them. The hash `H` and the key
are random in both cases. -/
noncomputable section
namespace MoulinCores.Run.Signs
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open Frame.Supply (Port Post)
open SeedEngine.Setup.Setting (Hedging)
open SeedEngine.Specified (Dealing)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} {B : Type} {RB : B → Type}
  (test : Prop → Book p → Bytes → Prop) (ν : Vec 5 Short → PMF Pair) (N : Counts)

/-- The verifier accepts, a key stands, and the message was not signed. -/
def forged (accepted : Prop) (b : Book p) (msg : Bytes) : Prop := accepted ∧ b.key ≠ none ∧ msg ∉ b.signed
/-- The verifier accepts, and the message counts as signed. The test does not ask where the response came from. -/
def signed (accepted : Prop) (b : Book p) (msg : Bytes) : Prop := accepted ∧ msg ∈ b.signed
/-- The output of a coordinator, with the message. -/
def withMessage {Q : Type} {A : Q → Type} (msg : Bytes) (P : Prog Q A (Option Sig)) : Prog Q A (Bytes × Sig) := (fun σ => (msg, σ.getD ⟨[], 0, fun _ => False⟩)) <$> P

/-- A family of oracles is random, or the function `T` answers it. -/
def beside {Q U α : Type} {A : Q → Type} {V : U → Type} (law : (z : U) → PMF (V z)) : Option ((z : U) → V z) → Prog (Q ⊕ U) (Two A V) α → Prog Q A α
  | none, m => aside law m | some T, m => m.via (Run.Honest.answered T)

/-- The game of `OnSpecified`. -/
def second {Q Z β : Type} {A : Q → Type} {Y : Z → Type} (o : Option ((z : Wire.Table F.rings) → z.Val)) (E : Frame.Ports F C C' Q A Z β Y)
    (P : Opened → F.Player Z β Y (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| beside Wire.Table.law o do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s) ← (P w).serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => Frame.turnWith ν N E key x s) {}
  pure (test (← accepts Frame.hashed 55 key.pub.pk msg σ) s.desk.book msg)
open Run.First in
/-- The game of `First.OnSpecified`. -/
def first {Q Z β : Type} {A : Q → Type} {Y : Z → Type} (o : Option ((z : Wire.First.Table F.rings) → z.Val)) (E : Ports F C C' Q A Z β Y)
    (P : Opened → Player F Z β Y (Bytes × Sig)) : Prog Q A Prop := aside (fun _ => unif Out) <| beside Wire.First.Table.law o do
  let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
  let ((msg, σ), s) ← (P w).serve (σ := Home F C C') (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel N ν E key x s) {}
  pure (test (← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) s.base.desk.book msg)
open Run.Keyed in
/-- The game of `OnKeys`. -/
def secondKeyed (o : Option ((z : Wire.Table F.rings) → z.Val)) (L : Later K) (P : Opened → Player K B RB (Bytes × Sig)) : Prog (K.Port B) (Port.Ans RB) Prop :=
  Prod.fst <$> (show Prog _ (L.Ans RB) (Prop × List (Title F.Dg)) from aside (fun _ => unif Out) <| beside Wire.Table.law o do
    let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
    let ((msg, σ), s) ← (P w).serve (σ := Home L) (fun | .inl z, s => (·, s) <$> Frame.hashed z | .inr x, s => turn L ν N key x s) {}
    pure (test (← accepts Frame.hashed 55 key.pub.pk msg σ) s.desk.book msg, s.log)).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)
open Run.First Run.First.Keyed in
/-- The game of `First.OnKeys`. -/
def firstKeyed (o : Option ((z : Wire.First.Table F.rings) → z.Val)) (L : Later K) (P : Opened → Caller K B RB (Bytes × Sig)) : Prog (K.Port B) (Port.Ans RB) Prop :=
  Prod.fst <$> (show Prog _ (L.Ans RB) (Prop × List (Title F.rings F.Dg)) from aside (fun _ => unif Out) <| beside Wire.First.Table.law o do
    let key ← sample (ideal Stock.key); let w ← sample (opened key.2.1)
    let ((msg, σ), s) ← (P w).serve (σ := Home L) (fun | .inl z, s => (·, s) <$> outer (.inr z) | .inr x, s => turn panel L ν N key x s) {}
    pure (test (← accepts (fun z => outer (.inr z)) 55 key.pub.pk msg σ) s.base.desk.book msg, s.log)).via fun | .inl c => call c | .inr z => pure (L.pad z.1 z.2)
/-- **With random oracles and the test `forged` these are the games of the four bounds.** -/
theorem games_eq : (∀ P, second forged ν N none (K.ports B RB) P = Frame.playShown ν N (K.ports B RB) P) ∧
    (∀ P, first panel forged ν N none (Run.First.Supplied.ports K B RB) P = Run.First.play panel N ν (Run.First.Supplied.ports K B RB) opened P) ∧
    (∀ (L : Run.Keyed.Later K) (P : Opened → Run.Keyed.Player K B RB _), secondKeyed forged ν N none L P = Run.Keyed.game L ν N P) ∧
    ∀ (L : Run.First.Keyed.Later K) (P : Opened → Run.First.Keyed.Caller K B RB _), firstKeyed panel forged ν N none L P = Run.First.Keyed.game panel L ν N opened P :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## A possible result stays possible -/
section Follows
variable {Q Q' σ γ α β : Type} {A : Q → Type} {A' : Q' → Type} {x : Prog Q A α} {y : Prog Q A β} {u : α → Prop} {v : β → Prop}
variable (x y u v) in
/-- Beside each host, if the first program can end in `u`, the second can end in `v`. -/
def Follows : Prop := ∀ (σ : Type) (h : (c : Q) → σ → PMF (A c × σ)) (s : σ), (∃ r ∈ (lawWith h x s).support, u r.1) → ∃ r ∈ (lawWith h y s).support, v r.1
theorem Follows.serve (w : Follows x y u v) (k : (c : Q) → σ → Prog Q' A' (A c × σ)) (s : σ) : Follows (Prod.fst <$> x.serve k s) (Prod.fst <$> y.serve k s) u v := by
  rintro τ h t ⟨r, hr, e⟩
  rw [lawWith_map, lawWith_serve, PMF.map_comp] at hr ⊢
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨b, hb, e'⟩ := w _ _ _ ⟨a, ha, e⟩
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩, e'⟩
theorem Follows.via (w : Follows x y u v) (g : (c : Q) → Prog Q' A' (A c)) : Follows (x.via g) (y.via g) u v := fun _ h t => by
  rw [lawWith_via, lawWith_via]; exact w _ _ _
theorem Follows.via' (w : Follows x y u v) {g g' : (c : Q) → Prog Q' A' (A c)} (e : g = g') : Follows (x.via g) (y.via g') u v := e ▸ w.via g
theorem Follows.map {f : β → γ} {v' : γ → Prop} (w : Follows x y u fun b => v' (f b)) : Follows x (f <$> y) u v' := fun _ h t a => by
  obtain ⟨b, hb, e⟩ := w _ h t a
  exact ⟨(f b.1, b.2), mem_lawWith_map.2 ⟨b, hb, rfl⟩, e⟩
theorem Follows.draw (l : PMF γ) {f : γ → Prog Q A α} {g : γ → Prog Q A β} (w : ∀ a, Follows (f a) (g a) u v) : Follows (sample l >>= f) (sample l >>= g) u v := by
  rintro τ h t ⟨r, hr, e⟩
  rw [lawWith_sample_seq] at hr ⊢
  obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨b, hb, e'⟩ := w a _ h t ⟨r, hr, e⟩
  exact ⟨b, (PMF.mem_support_bind_iff ..).2 ⟨a, ha, hb⟩, e'⟩
theorem Follows.beside {U : Type} {V : U → Type} {law : (z : U) → PMF (V z)} {x : Prog (Q ⊕ U) (Two A V) α} {y : Prog (Q ⊕ U) (Two A V) β} (w : Follows x y u v)
    {T : (z : U) → V z} (full : ∀ z, T z ∈ (law z).support) {o} (ho : ∀ T' ∈ o, T' = T) : Follows (x.via (Run.Honest.answered T)) (beside law o y) u v := fun _ h t a => by
  obtain ⟨b, hb, e⟩ := w.via _ _ h t a
  cases o with
  | none => exact ⟨b, Run.Honest.mem_aside full _ hb, e⟩
  | some T' => cases ho T' rfl; exact ⟨b, hb, e⟩
theorem Follows.pos {x y : Prog Q A Prop} (w : Follows x y id id) (E : Env Q A) (h : 0 < E.Pr x) : 0 < E.Pr y := by
  obtain ⟨s, hs, h⟩ := (PMF.mem_support_bind_iff ..).1 ((PMF.mem_support_iff _ True).2 (ENNReal.toReal_pos_iff.1 h).1.ne')
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨b, hb, e'⟩ := w _ _ s ⟨r, hr, of_eq_true e⟩
  exact ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ((PMF.mem_support_bind_iff ..).2 ⟨s, hs, (PMF.mem_support_map_iff ..).2 ⟨b, hb, eq_true e'⟩⟩))
    (PMF.apply_ne_top _ _)
/-- A coordinator that ignores the opened values, under the two forms of the last test. -/
theorem follows_ends {Z : Type} {Y : Z → Type} {μ : PMF Opened} {P : Prog Z Y (Option Sig)} {k k' : (c : Z) → σ → Prog Q A (Y c × σ)} {s₀ : σ} {msg : Bytes}
    {one : Option Sig × σ → Prog Q A Prop} {two : (Bytes × Sig) × σ → Prog Q A β} (acc : Sig → Prog Q A Prop) (b : σ → Book p) (f : Prop → σ → β)
    (hf : ∀ a s, a → v (f a s)) (hk : k = k') (h₀ : ∀ s, one (none, s) = pure False)
    (h₁ : ∀ o s, one (some o, s) = acc o >>= fun a => pure (a ∧ msg ∈ (b s).signed))
    (h₂ : ∀ o s, two ((msg, o), s) = acc o >>= fun a => pure (f (signed a (b s) msg) s)) :
    Follows (P.serve k s₀ >>= one) (sample μ >>= fun _ => (withMessage msg P).serve k' s₀ >>= two) id v := by
  subst hk
  rintro τ h t ⟨r, hr, e⟩
  obtain ⟨⟨⟨o, s⟩, t'⟩, a₁, a₂⟩ := mem_lawWith_seq.1 hr
  cases o with
  | none => rw [h₀] at a₂; rw [mem_lawWith_pure.1 a₂] at e; exact e.elim
  | some o =>
    rw [h₁] at a₂
    obtain ⟨a, ha, a₃⟩ := mem_lawWith_seq.1 a₂
    rw [mem_lawWith_pure.1 a₃] at e
    obtain ⟨w, hw⟩ := μ.support_nonempty
    refine ⟨(f (signed a.1 (b s) msg) s, a.2), ?_, hf _ _ e⟩
    rw [lawWith_sample_seq, withMessage, serve_map]
    refine (PMF.mem_support_bind_iff ..).2 ⟨w, hw, mem_lawWith_seq.2 ⟨(((msg, o), s), t'), mem_lawWith_map.2 ⟨_, a₁, rfl⟩, ?_⟩⟩
    rw [h₂]
    exact mem_lawWith_seq.2 ⟨a, ha, mem_lawWith_pure.2 rfl⟩
end Follows

variable {K : F.Supply ∅ C'} (X : F.Rules ∅ C')
theorem Follows.above {G G' : Prog (K.Port B) (Port.Ans RB) Prop} (w : Follows G G' id id) :
    Follows (Specified.above K.serves X.profile K.intake K.form.fn (K.joint G)) (Specified.above K.serves X.profile K.intake K.form.fn (K.joint G')) id id :=
  (((w.serve _ _).serve _ _).serve _ _).serve _ _
theorem Follows.onKem {W : K.setup.Wiring} {D : Hedging W} {G G'} (w : Follows G G' id id) : 0 < K.onKem X D G → 0 < K.onKem X D G' :=
  (Follows.draw _ fun _ => ((w.above X).via _).serve _ _).pos _
theorem Follows.onDeal {D : Dealing K.setup} {G G'} (w : Follows G G' id id) : 0 < K.onDeal X D G → 0 < K.onDeal X D G' := ((w.above X).serve _ _).pos _
theorem follows_second {T o} (ho : ∀ T' ∈ o, T' = T) (P : K.Player B RB (Option Sig)) (msg) :
    Follows (signing K T ν N P msg) (second signed ν N o (K.ports B RB) fun _ => withMessage msg P) id id := by
  unfold signing second aside
  refine .serve (.beside (.draw _ fun key => ?_) (Run.Honest.law_full T) ho) _ _
  exact follows_ends (accepts Frame.hashed 55 key.pub.pk msg) (·.desk.book) (fun a _ => a) (fun _ _ => id) (funext fun x => by cases x <;> rfl) (fun _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl
theorem follows_first {T o} (ho : ∀ T' ∈ o, T' = T) (P : Run.First.Supplied.Caller K B RB (Option Sig)) (msg) :
    Follows (First.signing panel K T ν N P msg) (first panel signed ν N o (Run.First.Supplied.ports K B RB) fun _ => withMessage msg P) id id := by
  unfold First.signing first aside
  refine .serve (.beside (.draw _ fun key => ?_) (Run.First.Honest.law_full T) ho) _ _
  exact follows_ends (accepts (fun z => Run.First.outer (.inr z)) 55 key.pub.pk msg) (·.base.desk.book) (fun a _ => a) (fun _ _ => id)
    (funext fun x => by cases x <;> rfl) (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
theorem follows_secondKeyed {T o} (ho : ∀ T' ∈ o, T' = T) (L : Run.Keyed.Later K) (P : Run.Keyed.Player K B RB (Option Sig)) (msg) :
    Follows (Keys.signing L ν N T P msg) (secondKeyed signed ν N o L fun _ => withMessage msg P) id id := by
  unfold Keys.signing secondKeyed aside
  refine .map (.via' (.serve (.beside (.draw _ fun key => ?_) (Run.Honest.law_full T) ho) _ _) (funext fun x => by cases x <;> rfl))
  exact follows_ends (accepts Frame.hashed 55 key.pub.pk msg) (·.desk.book) (fun a s => (a, s.log)) (fun _ _ => id) (funext fun x => by cases x <;> rfl)
    (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
theorem follows_firstKeyed {T o} (ho : ∀ T' ∈ o, T' = T) (L : Run.First.Keyed.Later K) (P : Run.First.Keyed.Caller K B RB (Option Sig)) (msg) :
    Follows (FirstKeys.signing panel L ν N T P msg) (firstKeyed panel signed ν N o L fun _ => withMessage msg P) id id := by
  unfold FirstKeys.signing firstKeyed aside
  refine .map (.via' (.serve (.beside (.draw _ fun key => ?_) (Run.First.Honest.law_full T) ho) _ _) (funext fun x => by cases x <;> rfl))
  exact follows_ends (accepts (fun z => Run.First.outer (.inr z)) 55 key.pub.pk msg) (·.base.desk.book) (fun a s => (a, s.log)) (fun _ _ => id)
    (funext fun x => by cases x <;> rfl) (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

end MoulinCores.Run.Signs
