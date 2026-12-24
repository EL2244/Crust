import MoulinCores.Proof.Engine.LateLeftForms
import MoulinCores.Proof.Engine.Unread
import MoulinCores.Proof.Redraw

/-! # The noise of a signer as a cell that waits from its start to its entry -/
noncomputable section
namespace MoulinCores.Run.LateLeft
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over Unread

section Kernel
variable {Q Q' α β σ τ ι : Type} {R : Q → Type} {R' : Q' → Type}
theorem same_redraw (a : ι) (l : PMF β) (μ : PMF (ι → β)) (f : (ι → β) → Prog Q R α) :
    (sample (MoulinCores.redraw a l μ) >>= f).Same (sample μ >>= fun m => sample l >>= fun c => f (update m a c)) :=
  (Prog.Same.sample_bind _ _ _).trans (Prog.Same.right _ fun _ => Prog.Same.sample_map _ _ _)
/-- **Late draws cell by cell.** The state of the early host is the late state patched by the cells, and a step touches one cell. -/
theorem serve_patch {k : (x : Q) → σ → Prog Q' R' (R x × σ)} {k' : (x : Q) → τ → Prog Q' R' (R x × τ)} (patch : τ → (ι → β) → σ)
    (post : τ → ι → PMF β) (Inv : τ → Prop) (keeps : ∀ x u, Inv u → Leaves (fun r => Inv r.2) (k' x u))
    (step : ∀ x u, Inv u → ∃ a, Leaves (fun r => ∀ b, b ≠ a → post r.2 b = post u b) (k' x u) ∧ ∀ m,
      (sample (post u a) >>= fun c => k x (patch u (update m a c))).Same
        (k' x u >>= fun r => (fun c => (r.1, patch r.2 (update m a c))) <$> sample (post r.2 a))) (D : Prog Q R α) :
    ∀ u (μ : PMF (ι → β)), Inv u → (∀ a, MoulinCores.redraw a (post u a) μ = μ) →
      (sample μ >>= fun m => Prod.fst <$> D.serve k (patch u m)).Same (Prod.fst <$> D.serve k' u) := by
  induction D with
  | ret a => exact fun u μ _ _ => Prog.Same.sample_const μ (pure a)
  | draw l f ih =>
    intro u μ hu hμ
    refine (Prog.Same.sample_swap μ l fun m b => Prod.fst <$> (f b).serve k (patch u m)).trans ?_
    exact Prog.Same.right (sample l) fun b => ih b u μ hu hμ
  | ask x f ih =>
    intro u μ hu hμ
    obtain ⟨a, off, e⟩ := step x u hu
    let K (r : R x × σ) : Prog Q' R' α := Prod.fst <$> (f r.1).serve k r.2
    have e1 (s) : Prod.fst <$> (Prog.ask x f).serve k s = k x s >>= K := _root_.map_bind ..
    have e2 : Prod.fst <$> (Prog.ask x f).serve k' u = k' x u >>= fun r => Prod.fst <$> (f r.1).serve k' r.2 := _root_.map_bind ..
    simp only [e1, e2]
    conv => enter [1]; rw [← hμ a]
    refine (same_redraw a _ μ _).trans ((Prog.Same.right (f' := fun m => k' x u >>= fun r => sample (post r.2 a) >>= fun c =>
      K (r.1, patch r.2 (update m a c))) _ fun m => ?_).trans ((Prog.Same.sample_comm μ _ _).trans ?_))
    · have := (e m).left K
      simpa only [bind_assoc, bind_map_left] using this
    · have both : Leaves (fun r => Inv r.2 ∧ ∀ b, b ≠ a → post r.2 b = post u b) (k' x u) := by
        have h1 := keeps x u hu
        generalize k' x u = c at h1 off
        induction c with
        | ret => exact ⟨h1, off⟩
        | draw _ _ ih' => exact fun b => ih' b (h1 b) (off b)
        | ask _ _ ih' => exact fun b => ih' b (h1 b) (off b)
      refine same_right both fun r hr => (same_redraw a _ μ fun m => K (r.1, patch r.2 m)).symm.trans (ih r.1 r.2 _ hr.1 fun b => ?_)
      by_cases hb : b = a
      · rw [hb, redraw_redraw]
      · rw [hr.2 b hb, redraw_comm hb, hμ]
end Kernel

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
/-- Signer `j` has started on the record, and has not sent its terms. -/
def Waits (B : (F.setting C C').Record) (o : F.Order) (j : p.Party) : Prop :=
  o.program = .attempts ∧ j ∈ p.signers o.crew ∧ B.priv j ≠ none ∧ B.given j o.sends = none
def Pending (f : (F.setting C C').Func) (o : F.Order) (j : p.Party) : Prop := ∃ rid B, f.records rid = some B ∧ B.x = .inl o ∧ Waits B o j
/-- The run stands on the name. -/
def On (y : (F.setting C C').Stand) (rid : F.Dg) : Prop := y = .joined rid ∨ ∃ r, y = .going rid r
/-- The distribution of a cell. -/
def post (u : Left F C C') (a : F.Order × p.Party) : PMF (F.Index → Pair) := if Pending u.2 a.1 a.2 then noiseOf u.1 a.2 a.1 else pure 0

/-- What holds of runs and records. -/
structure Runs (f : (F.setting C C').Func) : Prop where
  inv : Inv X f
  fresh : ∀ rid B j, f.records rid = some B → B.priv j = none → ∀ r, B.given j r = none
  honest : ∀ rid B j, f.records rid = some B → B.priv j ≠ none → j ∉ C
  started : ∀ j m rid B, On (f.stand j m) rid → f.records rid = some B → B.priv j ≠ none
  joined : ∀ j m rid B, f.stand j m = .joined rid → f.records rid = some B → ∀ r, B.given j r = none
  going : ∀ j m rid r B, f.stand j m = .going rid r → f.records rid = some B → ∀ r', r ≤ r' → B.given j r' = none
  one : ∀ j m m' rid, On (f.stand j m) rid → On (f.stand j m') rid → m = m'
/-- What ties the memory of the signers to the records. -/
structure Tied (s : F.Home C C') (f : (F.setting C C').Func) : Prop where
  runs : Runs X f
  nodup : s.orders.Nodup
  requests : s.desk.book.requests.length = s.orders.length ∧ ∀ (n : ℕ) (o : F.Order) (r : MoulinCores.Request p), s.orders[n]? = some o → s.desk.book.requests[n]? = some r →
    r.program = o.program ∧ r.size = o.size
  listed : ∀ rid B o j, f.records rid = some B → B.x = .inl o → j ∈ p.signers o.crew → B.priv j ≠ none →
    o ∈ s.orders ∧ s.desk.book.status j (s.number o) ≠ .idle
  unique : ∀ rid rid' B B' o j, f.records rid = some B → f.records rid' = some B' → B.x = .inl o → B'.x = .inl o → j ∈ p.signers o.crew →
    B.priv j ≠ none → B'.priv j ≠ none → rid = rid'
  quiet : ∀ a j, s.noise a j ≠ 0 → s.desk.book.status j a.1 ≠ .idle
  held : ∀ j y, s.desk.book.held j y ≠ none → s.desk.book.status j y.batch = .passed
  phase : ∀ j a, s.desk.book.phase j a ≠ none → s.desk.book.status j a.1 = .passed
  carried : ∀ j (n : ℕ) (r : MoulinCores.Request p) a, s.desk.book.requests[n]? = some r → s.desk.book.status j n ≠ .idle → r.program = .attempts → a < r.size →
    s.desk.book.status j (r.nonce a).1 = .passed
  passed : ∀ j (n : ℕ) o, s.desk.book.status j n = .passed → s.orders[n]? = some o → ¬ Pending f o j
  salts : s.salts = f.count
  free : ∀ j m, f.count j < m ∨ (m = f.count j ∧ f.salt j ≠ none) → s.runs j m = none
  run : ∀ j m (n : ℕ), s.runs j m = some n → ∃ o, s.orders[n]? = some o ∧ s.desk.book.status j n ≠ .idle ∧
    (∀ rid B, On (f.stand j m) rid → f.records rid = some B → B.x = .inl o) ∧ ∀ out, f.stand j m = .passed out → ¬ Pending f o j
  beyond : ∀ j (n : ℕ), s.orders.length ≤ n → s.desk.book.status j n = .idle

/-- The invariant is kept, and the noise of a waiting signer keeps its distribution. -/
def Keeps : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (x : F.Turn (F.setting C C').Adv) (u : Left F C C'), Given X → Tied X u.1 u.2 →
  Leaves (fun r => Tied X r.2.1 r.2.2 ∧ ∀ o j, Pending u.2 o j → noiseOf r.2.1 j o = noiseOf u.1 j o) (midLeft N X key x u)

end MoulinCores.Run.LateLeft
