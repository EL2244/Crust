import ExactSeeds.SlotBatch.Proof.Joined.SignsOnly
import ExactSeeds.SlotBatch.Proof.Joined.GuessTools
import ExactSeeds.SlotRuns.Proof.HonestTopLaw
/-! # Potentials that carry an invariant, and the asks of a batch in the ideal game -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Page
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory front parties)
open ExactSeeds.Proof.Runs (Scene laid)
open LowerBounds.Exact (law)
open Guess (leaves_pure leaves_any leaves_map leaves_mono leaves_all leaves_seq)
open scoped ENNReal

section Lasts
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type} {g : (c : Q) → σ → PMF (R c × σ)} {Φ : σ → ℝ≥0∞}
variable (g Φ) in
/-- The program does not raise `Φ` in the mean, and where `Φ` is finite its result meets `P`. -/
def Lasts (p : Prog Q R α) (P : α → Prop) : Prop := ∀ s, mean (lawWith g p s) (fun r => if P r.1 then Φ r.2 else ⊤) ≤ Φ s
theorem Lasts.pure {a : α} {P : α → Prop} (h : P a) : Lasts g Φ (pure a) P := fun s => by rw [mean_lawWith_pure, if_pos h]
theorem Lasts.bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {P' : β → Prop} (hp : Lasts g Φ p P)
    (hf : ∀ a, P a → Lasts g Φ (f a) P') : Lasts g Φ (p >>= f) P' := fun s => by
  rw [mean_lawWith_seq]
  refine le_trans (mean_mono _ fun r _ => ?_) (hp s)
  split
  exacts [hf _ ‹_› _, le_top]
theorem Lasts.mono {p : Prog Q R α} {P P' : α → Prop} (hp : Lasts g Φ p P) (i : ∀ a, P a → P' a) : Lasts g Φ p P' := fun s =>
  le_trans (mean_mono _ fun r _ => by
    by_cases c : P r.1
    · rw [if_pos c, if_pos (i _ c)]
    · rw [if_neg c]; exact le_top) (hp s)
theorem Lasts.map {p : Prog Q R α} {f : α → β} {P : β → Prop} (hp : Lasts g Φ p fun a => P (f a)) : Lasts g Φ (f <$> p) P :=
  hp.bind (f := fun a => Pure.pure (f a)) fun _ => .pure
theorem Lasts.ite {c : Prop} [Decidable c] {p q : Prog Q R α} {P : α → Prop} (hp : c → Lasts g Φ p P) (hq : ¬ c → Lasts g Φ q P) :
    Lasts g Φ (if c then p else q) P := by split; exacts [hp ‹_›, hq ‹_›]
theorem Lasts.sample (l : PMF α) : Lasts g Φ (sample l) fun _ => True := fun s => by
  rw [mean_lawWith_sample]; exact mean_le _ fun _ _ => (if_pos trivial).le
theorem Lasts.of_support {p : Prog Q R α} {P : α → Prop} (h : ∀ s, Φ s ≠ ⊤ → ∀ r ∈ (lawWith g p s).support, P r.1 ∧ Φ r.2 ≤ Φ s) :
    Lasts g Φ p P := fun s => by
  by_cases c : Φ s = ⊤
  · exact le_top.trans c.ge
  · exact mean_le _ fun r hr => by rw [if_pos (h s c r hr).1]; exact (h s c r hr).2
theorem Lasts.leaves {p : Prog Q R α} {P P' : α → Prop} (hp : Lasts g Φ p P) (l : Leaves P' p) : Lasts g Φ p fun a => P a ∧ P' a :=
  fun s => le_trans (mean_mono _ fun r hr => by simp only [lawWith_leaves l s r hr, and_true, le_refl]) (hp s)
theorem Lasts.le {p : Prog Q R α} {P : α → Prop} (hp : Lasts g Φ p P) (s : σ) : mean (lawWith g p s) (fun r => Φ r.2) ≤ Φ s :=
  le_trans (mean_mono _ fun r _ => by split; exacts [le_rfl, le_top]) (hp s)
theorem Lasts.only {ok : Q → Prop} {p : Prog Q R α} (hp : Only ok p) (h : ∀ c, ok c → Lasts g Φ (call c) fun _ => True) :
    Lasts g Φ p fun _ => True := fun s => by
  simp only [if_true]
  exact hp.potential (Inv := fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun c s k _ => by simpa only [lawWith_call] using (h c k).le s) trivial
theorem mem_under {g : (c : Q') → τ → PMF (R' c × τ)} {k : (c : Q) → σ → Prog Q' R' (R c × σ)} {c u r}
    (hr : r ∈ (under g k c u).support) : ∃ y ∈ (lawWith g (k c u.1) u.2).support, r = (y.1.1, y.1.2, y.2) :=
  let ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  ⟨y, hy, e.symm⟩
end Lasts

section Same
variable {N : ℕ} {τ : Type}
/-- Requests, the batches that went on, values and the marks of the game stay. -/
structure Same (st st' : Protocol.State N τ) : Prop where
  batches : st'.batches.map (fun T => (T.req, T.going)) = st.batches.map fun T => (T.req, T.going)
  rest : st'.values = st.values ∧ st'.owner = st.owner ∧ st'.errors = st.errors ∧ st'.settled = st.settled ∧
    st'.signed = st.signed ∧ st'.given = st.given
theorem Same.refl (st : Protocol.State N τ) : Same st st := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Same.trans {st st' st'' : Protocol.State N τ} (h : Same st st') (h' : Same st' st'') : Same st st'' :=
  let ⟨a, b, c, d, e, f⟩ := h.rest
  let ⟨a', b', c', d', e', f'⟩ := h'.rest
  ⟨h'.batches.trans h.batches, a'.trans a, b'.trans b, c'.trans c, d'.trans d, e'.trans e, f'.trans f⟩
theorem map_set {l : List (Protocol.Batch N)} {b : ℕ} {T T' : Protocol.Batch N} (h : l[b]? = some T) (e : T'.req = T.req)
    (e' : T'.going = T.going) : (l.set b T').map (fun T => (T.req, T.going)) = l.map fun T => (T.req, T.going) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, e', ← List.map_set (f := fun T : Protocol.Batch N => (T.req, T.going)), List.set_getElem_self]
/-- Some batch has gone on. -/
def Going (st : Protocol.State N τ) : Prop := ∃ T ∈ st.batches, T.going = true
theorem Same.going {st st' : Protocol.State N τ} (h : Same st st') : Going st' ↔ Going st := by
  have (s : Protocol.State N τ) : Going s ↔ ∃ y ∈ s.batches.map (fun T => (T.req, T.going)), y.2 = true := by simp [Going]
  rw [this, this, h.batches]
theorem Same.nil {st st' : Protocol.State N τ} (h : Same st st') (e : st.batches = []) : st'.batches = [] := by
  simpa [e] using h.batches
end Same

variable {Γ : Profile} {G : Engine Γ}
/-- The asks that draw no value, name no batch and start no run. -/
def Mild {ρ : Rule} : Protocol.Ask Γ.N ρ → Prop
  | .approve .. | .join .. | .spoil _ | .verdict .. | .closeAttempt .. | .drop .. => True
  | _ => False
theorem memory_same {ρ : Rule} {Q : Type} {R : Q → Type} (C : Finset G.H) (cap : ℕ) (hash : Bytes → Prog Q R Out) (a s)
    {x : Protocol.Ask Γ.N ρ} (m : Mild x) (st) : Leaves (fun y => Same st y.2) (memory (G := G) ρ C cap hash a s x st) := by
  cases x <;> simp only [Mild] at m <;> simp only [memory, Protocol.host]
  case approve => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  case spoil b =>
    split
    · rename_i e; exact ⟨map_set e rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact .refl st
  case verdict =>
    split
    · rename_i e
      split_ifs
      exacts [⟨map_set e rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl st]
    · exact .refl st
  case join =>
    split
    · split_ifs
      exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl st]
    · exact .refl st
  all_goals
    split_ifs
    exacts [⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .refl st]

variable {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {E : Rho → Mat} {C : Finset G.H} {cap : ℕ}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams}
/-- The state below the reduction. -/
abbrev Under (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) := Ideal J h × Tape G × Unit
/-- The asks that leave the batches that went on and their values. -/
def Soft : G.Ask (rule J h) → Prop
  | .fix .. | .offer _ | .verdict .. => True
  | .plain x => Mild x
  | _ => False
theorem ask_same {x : G.Ask (rule J h)} (m : Soft x) (u : Under J h) :
    ∀ r ∈ (lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) x) u).support, Same u.1.2 r.2.1.2 := by
  intro r hr
  rw [ask, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  obtain ⟨⟨mm, st⟩, T⟩ := u
  refine lawWith_leaves (P := fun y : _ × Ideal J h => Same st y.2.2) ?_ _ y hy
  have key (x) (m : Mild x) := memory_same (G := G) (ρ := rule J h) (R := Two (World.plain H E).R (Engine.Hash.Ans (G := G))) C cap
    (fun y => pure (H y)) a s (x := x) m st
  cases x with
  | fix => simp only [front]; split <;> exact .refl st
  | offer => simp only [front]; split; exacts [.refl st, fun _ => .refl st]
  | verdict i b pass pts =>
    simp only [front]
    refine leaves_seq (leaves_mono (key (.verdict i b pass) trivial) fun y hy => ?_)
    split <;> exact hy
  | plain x =>
    have k := key x m
    cases x <;> first | exact m.elim | exact Same.refl st | (simp only [front]; refine leaves_map ?_; exact k)
  | _ => exact m.elim
theorem ask_name (q : BatchReq Γ.N) (u : Under J h) :
    ∀ r ∈ (lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) (.plain (.name q))) u).support,
      r.2.1.2 = { u.1.2 with batches := u.1.2.batches ++ [⟨q, false, false, false⟩] } := by
  intro r hr
  rw [ask, lawWith_call] at hr
  obtain ⟨y, hy, rfl⟩ := mem_under hr
  exact lawWith_leaves (P := fun y : _ × Ideal J h => y.2.2 = _) (by exact rfl) _ y hy
/-- The state after batch `b` has gone on with the values `v`. -/
def went (st : Protocol.State Γ.N (Held (rule J h))) (b : ℕ) (T : Protocol.Batch Γ.N) (v : Held (rule J h)) :
    Protocol.State Γ.N (Held (rule J h)) :=
  { st with
    batches := st.batches.set b { T with going := true }, count := st.count + T.req.attempts.length
    owner := fun x => if x ∈ Protocol.partsOf T.req .kept then some (b, (Protocol.partsOf T.req .kept).idxOf x) else st.owner x
    values := v }
theorem ask_go (g : G.Dg) (u : Under J h) (F : Protocol.State Γ.N (Held (rule J h)) → ℝ≥0∞) :
    mean (lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) (.go g)) u) (fun r => F r.2.1.2) = F u.1.2 ∨
    ∃ b T z, ∃ named : ℕ → Vec 6 ℤ, u.1.2.batches[b]? = some T ∧ T.going = false ∧ (∀ g p, 0 ≤ named g p ∧ named g p ≤ Γ.f * 1023) ∧
      mean (lawWith (below J h H E C cap a s hid) (ask J h (.plain H E) (.go g)) u) (fun r => F r.2.1.2) =
        mean (law ((scene J h H C cap a s).vals.go b T.req z named u.1.2.values)) fun v => F (went u.1.2 b T v) := by
  obtain ⟨⟨m, st⟩, T⟩ := u
  rw [ask, lawWith_call, below, under, mean_map]
  simp only [front]
  split
  · rename_i y _
    have e := (SlotRuns.Proof.Hop.via_memory (G := G) (R := fun _ : Empty => Unit) (R' := Two (World.plain H E).R (Engine.Hash.Ans (G := G)))
      (·.elim) C cap (fun y => pure (H y)) a s (.go y.b y.z y.named) st).symm
    erw [show (parties (rule J h) C cap _ a s hid).rules (.go y.b y.z y.named) st = _ from e]
    erw [mean_lawWith_seq, SlotRuns.Proof.Trial.law_closed, mean_map]
    simp only [memory, Protocol.host]
    split
    · rename_i T hT
      split_ifs with c
      · refine .inr ⟨y.b, T, y.z, y.named, hT, c.1, c.2.2.2.2, ?_⟩
        rw [Guess.law_bind, mean_bind]
        refine mean_congr _ fun v _ => ?_
        rw [ExactSeeds.Proof.Loop.law_pure, mean_pure]
        exact mean_lawWith_pure ..
      · left; rw [ExactSeeds.Proof.Loop.law_pure, mean_pure]; exact mean_lawWith_pure ..
    · left; rw [ExactSeeds.Proof.Loop.law_pure, mean_pure]; exact mean_lawWith_pure ..
  · exact .inl (mean_lawWith_pure ..)
end ExactSeeds.SlotBatch.Joined.Proof.Page
