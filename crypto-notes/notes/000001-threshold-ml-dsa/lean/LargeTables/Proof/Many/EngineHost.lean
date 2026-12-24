import LargeTables.Statement.Programs.Many
import LargeTables.Proof.Join.Runs.ToRuns

/-! # The game of many runs as a host, and the same with calls of the engine that leave the memory -/
noncomputable section
namespace LargeTables.Run.Several
open Common Common.KeyOnly Common.Prog Finset Function Classical LargeTables.Setting Frame Bridging
open MoulinCores.Run.Swap (lift aside_serve serve_quiet)
open MoulinTables (Shares)
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (ν : Shares → PMF Pair)
variable {Q Q' Z Z' β β' σ α : Type} {A : Q → Type} {A' : Q' → Type} {B : Z → Type} {B' : Z' → Type}

/-- A key with the matrix M. -/
def keyAt (M : Mat) : KeyOnly.Key := ((0, M), 0)
theorem within_eq (E : Ports F Q A Z β B) (M : Mat) (r : Fin k) (x h) :
    within C C' N E ν M r x h = Frame.tag r (hosting C C' N E false ν (keyAt M) (.inr x) h) := rfl
abbrev Moves (F : Frame p) (k : ℕ) (Z : Type) := Bytes ⊕ Fin k × F.Turn Z
abbrev Moves.Ans (β : Type) (B : Z → Type) : Moves F k Z → Type := Two (fun _ => Out) fun x => x.2.Reply β B
def hashAll (z : Bytes) : F.Codes k Q A Out := call (R := Two (Two A fun _ => Out) Tagged.Val) (.inl (.inr z))
def hostAll (E : Ports F Q A Z β B) (M : Fin k → Mat) : (c : Moves F k Z) → F.Homes k → F.Codes k Q A (c.Ans β B × F.Homes k)
  | .inl z, s => (·, s) <$> hashAll z
  | .inr x, s => s.move (within C C' N E ν (M x.1) x.1) x.1 x.2
def quietAll (E : Ports F Q A Z β B) (M : Fin k → Mat) : (c : Moves F k Z) → F.Homes k → F.Codes k Q A (c.Ans β B × F.Homes k)
  | .inr (r, .engine z), s => (·, s) <$> Frame.tag r (port (E.pass z))
  | c, s => hostAll C C' N ν E M c s
def endAll (o : Fin k × Bytes × Sig) (s : F.Homes k) : Prog (Q ⊕ Bytes) (Two A fun _ => Out) Prop := do
  let forged ← (s.home o.1).desk.book.key.elim (pure False) fun key => do
    pure ((← accepts (fun z => call (R := Two A fun _ => Out) (.inr z)) 55 key.pk o.2.1 o.2.2) ∧ o.2.1 ∉ (s.home o.1).desk.book.signed)
  pure (forged ∨ ∃ i, (s.home i).desk.book.key ≠ none ∧ (s.home i).split)
theorem playAll_eq (E : Ports F Q A Z β B) (P : F.Players k Z β B (Fin k × Bytes × Sig)) : playAll C C' N E ν P =
    sample (unif (Fin k → Mat)) >>= fun M => aside Tagged.law (P.serve (hostAll C C' N ν E M) {}) >>= fun r => endAll r.1 r.2 := by
  rw [playAll]
  congr
/-- The memory without the copies of the number of salts. -/
def norm (s : F.Homes k) : F.Homes k := { s with home := fun r => { s.home r with salts := 0 } }
theorem tag_map {γ : Type} (r : Fin k) (f : α → γ) (x : F.Code Q A α) : Frame.tag r (f <$> x) = f <$> Frame.tag r x := via_map ..
theorem tag_bind {γ : Type} (r : Fin k) (x : F.Code Q A α) (f : α → F.Code Q A γ) : Frame.tag r (x >>= f) = Frame.tag r x >>= fun a => Frame.tag r (f a) := via_bind ..
theorem norm_update (s : F.Homes k) (r : Fin k) (h : F.Home) (a b c) :
    norm ⟨update s.home r h, a, b, c⟩ = norm ⟨update (norm s).home r h, a, b, c⟩ := by
  simp only [norm]; congr 1; funext i
  by_cases e : i = r
  · subst e; simp only [update_self]
  · simp only [update_of_ne e]
theorem host_norm (E : Ports F Q A Z β B) (M : Fin k → Mat) (c) (s : F.Homes k) :
    (fun r => (r.1, norm r.2)) <$> hostAll C C' N ν E M c s = (fun r => (r.1, norm r.2)) <$> hostAll C C' N ν E M c (norm s) := by
  rcases c with z | ⟨r, x⟩
  · simp only [hostAll, Functor.map_map]; rfl
  · skip
    cases x
    case draw j =>
      simp only [hostAll, Homes.move, Functor.map_map]
      refine congrArg₂ _ (funext fun o => ?_) rfl
      split <;> exact congrArg _ (norm_update ..)
    case start j y =>
      simp only [hostAll, Homes.move]
      by_cases e : j ∈ s.ready ∧ ∀ r' ∈ s.owner y, r' = r
      · rw [if_pos e, if_pos (show j ∈ (norm s).ready ∧ ∀ r' ∈ (norm s).owner y, r' = r from e)]
        simp only [Functor.map_map]
        exact congrArg₂ _ (funext fun o => congrArg _ (norm_update ..)) rfl
      · rw [if_neg e, if_neg (show ¬ (j ∈ (norm s).ready ∧ ∀ r' ∈ (norm s).owner y, r' = r) from e)]; rfl
    all_goals
      simp only [hostAll, Homes.move, Functor.map_map]
      exact congrArg₂ _ (funext fun o => congrArg _ (norm_update ..)) rfl
theorem quiet_norm (E : Ports F Q A Z β B) (M : Fin k → Mat) (c) (s : F.Homes k) :
    (fun r => (r.1, norm r.2)) <$> quietAll C C' N ν E M c s = (fun r => (r.1, norm r.2)) <$> hostAll C C' N ν E M c (norm s) := by
  rw [← host_norm]
  rcases c with z | ⟨r, x⟩
  · rfl
  · cases x
    case engine z =>
      simp only [quietAll, hostAll, Homes.move, within, turn, tag_map, Functor.map_map]
      refine congrArg₂ _ (funext fun o => congrArg _ ?_) rfl
      simp only [norm]; congr 1; funext i
      by_cases e : i = r
      · subst e; simp only [update_self]
      · simp only [update_of_ne e]
    all_goals rfl
theorem playAll_quiet (E : Ports F Q A Z β B) (P : F.Players k Z β B (Fin k × Bytes × Sig)) : playAll C C' N E ν P =
    sample (unif (Fin k → Mat)) >>= fun M => aside Tagged.law (P.serve (quietAll C C' N ν E M) {}) >>= fun r => endAll r.1 r.2 := by
  rw [playAll_eq]
  refine congrArg _ (funext fun M => ?_)
  have e₁ := serve_abs norm (h := hostAll C C' N ν E M) (h' := fun c s => (fun r => (r.1, norm r.2)) <$> hostAll C C' N ν E M c s)
    (fun c s => host_norm C C' N ν E M c s) P {}
  have e₂ := serve_abs norm (h := quietAll C C' N ν E M) (h' := fun c s => (fun r => (r.1, norm r.2)) <$> hostAll C C' N ν E M c s)
    (fun c s => quiet_norm C C' N ν E M c s) P {}
  have k₁ (x : F.Codes k Q A ((Fin k × Bytes × Sig) × F.Homes k)) : (aside Tagged.law x >>= fun r => endAll r.1 r.2) =
      aside Tagged.law ((fun r => (r.1, norm r.2)) <$> x) >>= fun r => endAll r.1 r.2 := by
    rw [← map_aside, bind_map_left]; rfl
  rw [k₁, k₁ (P.serve (quietAll C C' N ν E M) {}), e₁, e₂]
theorem serve_tag (b : (c : Q) → σ → Prog Q' A' (A c × σ)) (r : Fin k) (x : F.Code Q A α) (s : σ) :
    (Frame.tag r x).serve (lift (lift b)) s = Frame.tag r (x.serve (lift (lift (lift b))) s) := by
  rw [Frame.tag, Frame.tag, serve_via, via_serve]
  congr; funext c s
  rcases c with ((c | z) | (_ | _)) | z <;> simp only [serve_call, lift, via_via, via_call, via_map]
theorem serve_end (b : (c : Q) → σ → Prog Q' A' (A c × σ)) (m) (h : F.Homes k) (s : σ) :
    (endAll (A := A) m h).serve (lift b) s = (·, s) <$> endAll (A := A') m h := by
  unfold endAll
  cases (h.home m.1).desk.book.key with
  | none => rfl
  | some key =>
    have := serve_quiet (L := lift b) (g := fun z : Bytes => call (R := Two A fun _ => Out) (.inr z)) (g' := fun z : Bytes => call (R := Two A' fun _ => Out) (.inr z))
      (fun z s => serve_call ..) (accepts call 55 key.pk m.2.1 m.2.2) s
    simp only [via_accepts', via_call] at this
    simp only [Option.elim, serve_seq, this, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc]; rfl
/-- The game with the host below is the game with a translated adversary. -/
theorem playAll_serve {b : (c : Q) → σ → Prog Q' A' (A c × σ)} {E : Ports F Q A Z β B} {E' : Ports F Q' A' Z' β' B'}
    {t : (c : Moves F k Z) → σ → F.Players k Z' β' B' (c.Ans β B × σ)}
    (e : ∀ M c h s, (quietAll C C' N ν E M c h).serve (lift (lift b)) s =
      (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve (quietAll C C' N ν E' M) h) (P : F.Players k Z β B (Fin k × Bytes × Sig)) (s : σ) :
    Prod.fst <$> (closed (playAll C C' N E ν P)).serve b s = closed (playAll C C' N E' ν (Prod.fst <$> P.serve t s)) := by
  rw [closed, closed, aside_serve, map_aside, playAll_quiet, playAll_quiet]
  congr 1
  simp only [serve_seq, serve_sample, bind_map_left, _root_.map_bind, aside_serve, MoulinCores.Run.Swap.swap (e _), serve_map, ← map_aside]
  refine congrArg _ (funext fun M => congrArg _ (funext fun a => ?_))
  rw [serve_end, Functor.map_map, id_map']
/-- A move of a run, where the code of the run passes the host below. -/
theorem move_serve {b : (c : Q) → σ → Prog Q' A' (A c × σ)} {E : Ports F Q A Z β B} {E' : Ports F Q' A' Z β B} (M : Fin k → Mat) (r : Fin k) (x : F.Turn Z)
    (h : F.Homes k) (s : σ) (e : ∀ g, (hosting C C' N E false ν (keyAt (M r)) (.inr x) g).serve (lift (lift (lift b))) s =
      (·, s) <$> hosting C C' N E' false ν (keyAt (M r)) (.inr x) g) :
    (hostAll C C' N ν E M (.inr (r, x)) h).serve (lift (lift b)) s = (·, s) <$> hostAll C C' N ν E' M (.inr (r, x)) h := by
  cases x
  case start j y =>
    simp only [hostAll, Homes.move, serve_ite]
    split
    · simp only [serve_map, within_eq, serve_tag, e, tag_map, Functor.map_map]
    · rfl
  all_goals simp only [hostAll, Homes.move, serve_map, within_eq, serve_tag, e, tag_map, Functor.map_map]

end LargeTables.Run.Several
