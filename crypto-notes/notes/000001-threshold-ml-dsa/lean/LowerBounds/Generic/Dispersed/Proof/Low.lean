import LowerBounds.Generic.Dispersed.Proof.Plan
import LowerBounds.Generic.Dispersed.Proof.Tools
/-! # The run of the ideal games under explicit hosts -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal

theorem lawWith_keeps_left {Q Z τ α : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (g : (y : Q) → τ → PMF (R y × τ)) (q : Prog Q R α) (T : Tab V) (t : τ) :
    lawWith (under g (keeps ν)) (q.via fun y => call (R := Two R V) (.inl y)) (T, t) =
      (lawWith g q t).map fun r => (r.1, T, r.2) := by
  induction q using Prog.induction_do generalizing t with
  | hp a => simp [PMF.pure_map]
  | hs β l f ih => simp only [via_bind, via_sample, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x f ih =>
    rw [via_bind, via_call, lawWith_call_seq, lawWith_call_seq, PMF.map_bind]
    have : under g (keeps ν) (Sum.inl x) (T, t) = (g x t).map fun r => (r.1, T, r.2) := by
      simp only [under, keeps, lawWith_map, lawWith_call, PMF.map_comp]; rfl
    rw [this, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem under_keeps_right {Q Z τ : Type} {R : Q → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
    (g : (y : Q) → τ → PMF (R y × τ)) (z : Z) (T : Tab V) (t : τ) :
    under g (keeps ν) (Sum.inr z) (T, t) = (ro ν z T).map fun r => (r.1, r.2, t) := by
  rcases e : T z with _ | w
  · simp only [under, keeps, e, lawWith_map, lawWith_sample, PMF.map_comp, ro_none ν e]; rfl
  · simp only [under, keeps, e, lawWith_pure, PMF.pure_map, ro_some ν e]

namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) {τ : Type}

abbrev Cells := Table ω.Cell (Key F)
abbrev CellHost := ω.Cell → ω.Cells → PMF (Key F × ω.Cells)
/-- A source of signatures and a source of blocks, on a state of their own. -/
abbrev Signs (S : Signer) (τ : Type) := Bytes → τ → PMF (Option S.Γ.Sig × τ)
abbrev Blocks (F τ : Type) := Bytes × Fin 25 → τ → PMF ((Fin 136 → F) × τ)
variable (C : Finset (Fin ω.N)) (ks : Fin ω.N → Key F) (sg : Signs S τ) (bl : Blocks F τ) (cl : ω.CellHost)

/-- The cells, with the tokens of corrupt parties from their keys. -/
def own : ω.CellHost
  | .token i x, T => if i ∈ C then .pure (ω.token (ks i) x, T) else cl (.token i x) T
  | c, T => cl c T
/-- The host below the replies. -/
def low : (x : ω.Low) → ω.Cells × τ → PMF (x.Ans × ω.Cells × τ)
  | .sign msg, u => (sg msg u.2).map fun r => (r.1, u.1, r.2)
  | .block x, u => (bl x u.2).map fun r => (r.1, u.1, r.2)
  | .cell c, u => (ω.own C ks cl c u.1).map fun r => (r.1, r.2, u.2)
theorem low_over : Over fun cl => ω.low C ks sg bl cl := by
  intro x
  rcases x with msg | x | (mu | ⟨i, x⟩ | ⟨B, e⟩)
  · exact .inl ⟨sg msg, fun _ _ _ => rfl⟩
  · exact .inl ⟨bl x, fun _ _ _ => rfl⟩
  · exact .inr ⟨.wrap mu, id, fun _ _ _ => rfl⟩
  · by_cases hi : i ∈ C
    · exact .inl ⟨fun t => .pure (ω.token (ks i) x, t), fun _ _ _ => by simp [low, own, hi, PMF.pure_map]⟩
    · exact .inr ⟨.token i x, id, fun _ _ _ => by simp [low, own, hi]⟩
  · exact .inr ⟨.helper B e, id, fun _ _ _ => rfl⟩

/-- The state of a run: the book, the cells and the state of the sources. -/
abbrev St (τ : Type) := ω.Book × ω.Cells × τ
/-- The host that the opener meets. -/
def top (hide : Option ℕ) (pk : S.Γ.PK) : (x : ω.Call) → ω.St τ → PMF (ω.Reply x × ω.St τ) :=
  under (ω.low C ks sg bl cl) (ω.replies hide pk C)
def start : ω.Book := ⟨0, fun _ => none, [], []⟩

theorem ideal_mean {Q : Type} {R : Q → Type} (g : (y : Q) → τ → PMF (R y × τ)) (sign : Bytes → Prog Q R (Option S.Γ.Sig))
    (block : Bytes × Fin 25 → Prog Q R (Fin 136 → F)) (hide : Option ℕ) (A : ω.Opener) (pk : S.Γ.PK) (t : τ)
    (φ : ((Bytes × S.Γ.Sig) × ω.Book) × τ → ℝ≥0∞) :
    mean (lawWith g (ω.ideal sign block hide A pk) t) φ = mean (unif (Key F)) fun eta => mean (unif (Fin ω.N → Key F)) fun ks =>
      mean (lawWith (ω.top A.corrupt ks (fun m => lawWith g (sign m)) (fun x => lawWith g (block x)) (fresh _ _) hide pk)
        (A.run (pk, eta, ω.held A.corrupt ks)) (ω.start, fun _ => none, t)) fun r => φ ((r.1, r.2.1), r.2.2.2) := by
  simp only [ideal, mean_lawWith_sample_seq, aside, mean_lawWith_map, mean_lawWith_serve, lawWith_via]
  refine congrArg _ (funext fun eta => congrArg _ (funext fun ks => ?_))
  refine Eq.trans ?_ (mean_lawWith_serve _ _ _ _ _ fun r : ((Bytes × S.Γ.Sig) × ω.Book) × ω.Cells × τ => φ (r.1, r.2.2))
  rw [played]
  congr 2
  funext x u
  obtain ⟨T, t⟩ := u
  rcases x with msg | x | (mu | ⟨i, x⟩ | ⟨B, e⟩)
  · exact lawWith_keeps_left _ g _ T t
  · exact lawWith_keeps_left _ g _ T t
  · exact (lawWith_call _ _ _).trans (under_keeps_right _ g _ T t)
  · by_cases hi : i ∈ A.corrupt
    · simp [low, own, hi, PMF.pure_map]
    · simp only [low, own, if_neg hi]
      exact (lawWith_call _ _ _).trans (under_keeps_right _ g _ T t)
  · exact (lawWith_call _ _ _).trans (under_keeps_right _ g _ T t)

theorem low_cells {α : Type} (q : Prog ω.Cell (fun _ => Key F) α) (T : ω.Cells) (t : τ) :
    lawWith (ω.low C ks sg bl cl) (q.via fun c => call (R := Low.Ans) (.cell c)) (T, t) =
      (lawWith (ω.own C ks cl) q T).map fun r => (r.1, r.2, t) := by
  induction q using Prog.induction_do generalizing T with
  | hp a => simp [PMF.pure_map]
  | hs β l f ih => simp only [via_bind, via_sample, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x f ih =>
    rw [via_bind, via_call, lawWith_call_seq, lawWith_call_seq, PMF.map_bind, low, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem low_blocks {α : Type} (q : Prog (Bytes × Fin 25) (fun _ => Fin 136 → F) α) (T : ω.Cells) (t : τ) :
    lawWith (ω.low C ks sg bl cl) (q.via fun c => call (R := Low.Ans) (.block c)) (T, t) =
      (lawWith bl q t).map fun r => (r.1, T, r.2) := by
  induction q using Prog.induction_do generalizing t with
  | hp a => simp [PMF.pure_map]
  | hs β l f ih => simp only [via_bind, via_sample, lawWith_sample_seq, ih, PMF.map_bind]
  | hc x f ih =>
    rw [via_bind, via_call, lawWith_call_seq, lawWith_call_seq, PMF.map_bind, low, PMF.bind_map]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- The number that a request for `μ` meets. -/
def num {ω : Wrap S F} (bk : ω.Book) (mu : Bytes) : ℕ := (bk.kept mu).elim bk.count (·.number)
/-- The calls for the wrap key and the data. -/
def dataOf (hidden : Prop) (mu : Bytes) (B : Finset (Fin ω.N)) :
    Prog ω.Cell (fun _ => Key F) (Key F × (Fin ω.extra → Key F)) :=
  if hidden then (0, ·) <$> each ω.extra fun e => call (R := fun _ => Key F) (.helper B e) else do
    let w ← call (R := fun _ => Key F) (.wrap mu)
    let tk ← each ω.N fun i => call (R := fun _ => Key F) (.token i (mu, B))
    pure (ω.wrapKey w tk, ω.helper w tk B)
/-- The calls for the blocks. -/
def blocksOf (hidden : Prop) (wk : Key F) (mu : Bytes) : Prog (Bytes × Fin 25) (fun _ => Fin 136 → F) (Fin 25 → Fin 136 → F) :=
  each 25 fun t => if hidden then call (R := fun _ => Fin 136 → F) (mu, t) else pure (ω.stream wk (mu, t))
theorem dataOf_pos {hidden : Prop} (h : hidden) (mu : Bytes) (B : Finset (Fin ω.N)) :
    ω.dataOf hidden mu B = (0, ·) <$> each ω.extra fun e => call (R := fun _ => Key F) (.helper B e) := if_pos h
theorem dataOf_neg {hidden : Prop} (h : ¬ hidden) (mu : Bytes) (B : Finset (Fin ω.N)) :
    ω.dataOf hidden mu B = (do
      let w ← call (R := fun _ => Key F) (.wrap mu)
      let tk ← each ω.N fun i => call (R := fun _ => Key F) (.token i (mu, B))
      pure (ω.wrapKey w tk, ω.helper w tk B)) := if_neg h
theorem blocksOf_pos {hidden : Prop} (h : hidden) (wk : Key F) (mu : Bytes) :
    ω.blocksOf hidden wk mu = each 25 fun t => call (R := fun _ => Fin 136 → F) (mu, t) := by simp only [blocksOf, if_pos h]
theorem blocksOf_neg {hidden : Prop} (h : ¬ hidden) (wk : Key F) (mu : Bytes) :
    ω.blocksOf hidden wk mu = each 25 fun t => pure (ω.stream wk (mu, t)) := by simp only [blocksOf, if_neg h]
/-- The book after a message is seen, after a value is numbered, and after a token is given. -/
def Book.see {ω : Wrap S F} (bk : ω.Book) (msg : Bytes) : ω.Book := { bk with seen := msg :: bk.seen }
def Book.record {ω : Wrap S F} (bk : ω.Book) (mu msg : Bytes) (s : Option S.Γ.Sig) (x : Fin 3309 → F) : ω.Book :=
  ⟨bk.count + 1, update bk.kept mu (some ⟨bk.count, msg, s, x⟩), msg :: bk.seen, bk.given⟩
def Book.give {ω : Wrap S F} (bk : ω.Book) (x : ω.Ask) : ω.Book := { bk with seen := x.2.1 :: bk.seen, given := x :: bk.given }

variable (hide : Option ℕ) (pk : S.Γ.PK)
theorem top_refuse {msg : Bytes} {B : Finset (Fin ω.N)} (h : ¬ (ω.formed msg ∧ ω.Names B)) (s : ω.St τ) :
    ω.top C ks sg bl cl hide pk (.inl (msg, B)) s = .pure (none, s) := by
  simp only [top, under, replies, if_neg h, lawWith_pure, PMF.pure_map]
theorem top_deny {x : ω.Ask} (h : ¬ ω.Gives C x) (s : ω.St τ) :
    ω.top C ks sg bl cl hide pk (.inr x) s = .pure (none, s) := by
  simp only [top, under, replies, if_neg h, lawWith_pure, PMF.pure_map]
theorem top_token {x : ω.Ask} (h : ω.Gives C x) (s : ω.St τ) :
    ω.top C ks sg bl cl hide pk (.inr x) s =
      (cl (.token x.1 (S.rep pk x.2.1, x.2.2)) s.2.1).map fun r => (some r.1, s.1.give x, r.2, s.2.2) := by
  refine ext_mean fun ψ => ?_
  simp only [top, under, replies, if_pos h, mean_map, mean_lawWith_call_seq, mean_lawWith_pure, low, own, if_neg h.1]
  rfl
theorem mean_top_out {msg : Bytes} {B : Finset (Fin ω.N)} (h : ω.formed msg ∧ ω.Names B) (s : ω.St τ)
    (ψ : ω.Reply (.inl (msg, B)) × ω.St τ → ℝ≥0∞) :
    mean (ω.top C ks sg bl cl hide pk (.inl (msg, B)) s) ψ =
      mean (lawWith (ω.own C ks cl) (ω.dataOf (hide = some (num s.1 (S.rep pk msg))) (S.rep pk msg) B) s.2.1) fun d =>
        match s.1.kept (S.rep pk msg) with
        | some e => ψ (some (e.wrapped, d.1.2), s.1.see msg, d.2, s.2.2)
        | none => mean (sg msg s.2.2) fun a =>
            mean (lawWith bl (ω.blocksOf (hide = some (num s.1 (S.rep pk msg))) d.1.1 (S.rep pk msg)) a.2) fun b =>
              ψ (some (ω.encode a.1 + pad b.1, d.1.2), s.1.record (S.rep pk msg) msg a.1 (ω.encode a.1 + pad b.1), d.2, b.2) := by
  obtain ⟨bk, T, t⟩ := s
  have e : ω.replies hide pk C (.inl (msg, B)) bk =
      (ω.dataOf (hide = some (num bk (S.rep pk msg))) (S.rep pk msg) B).via (fun c => call (R := Low.Ans) (.cell c)) >>=
        fun d : Key F × (Fin ω.extra → Key F) => (match bk.kept (S.rep pk msg) with
        | some e => pure (some (e.wrapped, d.2), bk.see msg)
        | none => do
          let a ← call (R := Low.Ans) (.sign msg)
          let b ← (ω.blocksOf (hide = some (num bk (S.rep pk msg))) d.1 (S.rep pk msg)).via fun c => call (R := Low.Ans) (.block c)
          pure (some (ω.encode a + pad b, d.2), bk.record (S.rep pk msg) msg a (ω.encode a + pad b))) := by
    by_cases hh : hide = some ((bk.kept (S.rep pk msg)).elim bk.count (·.number))
    · simp only [replies, if_pos h, num, ω.dataOf_pos hh, ω.blocksOf_pos hh, if_pos hh, via_each, via_map, via_call]
      rfl
    · simp only [replies, if_pos h, num, ω.dataOf_neg hh, ω.blocksOf_neg hh, if_neg hh, via_each, via_bind, via_call, via_pure,
        prog_bind_assoc]
      rfl
  rw [top, under, mean_map, e, mean_lawWith_seq, low_cells, mean_map]
  refine congrArg _ (funext fun d => ?_)
  cases bk.kept (S.rep pk msg) with
  | some e => simp
  | none =>
    simp only [mean_lawWith_seq, mean_lawWith_pure]
    rw [lawWith_call, low, mean_map]
    simp only [low_blocks, mean_map]
end Wrap

end LowerBounds.Generic.Dispersed
