import Refine.Nunatak.Statement.KeygenLinked
import Refine.Nunatak.Proof.Keygen.Game.Step
/-! # The relation between a run on the public calls, the reduction's memo and the run on advance -/
noncomputable section
namespace Refine.Nunatak.Keygen.Linked
open Classical Function Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open Wire (world)
open Game (Tables Points Rec Twin Move hashesAt seedAt)

section Twin
variable {α β α' β' Q σ μ τ : Type} {S : Q → Type}
theorem twin_refl (p : world.Prog α) : Twin (· = ·) p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw l k ih => exact .draw l ih
  | ask x => exact Empty.elim x
theorem twin_map {R : α → β → Prop} {R' : α' → β' → Prop} {p : world.Prog α} {q} (h : Twin R p q) {f : α → α'} {g : β → β'}
    (i : ∀ a b, R a b → R' (f a) (g b)) : Twin R' (f <$> p) (g <$> q) := h.bind fun a b r => .ret (i a b r)
/-- A run against g is a run through s against h, if each call is. -/
theorem twin_nest {I : σ → μ → τ → Prop} {g : (x : Q) → σ → world.Prog (S x × σ)} {s : (x : Q) → μ → Prog Q S (S x × μ)}
    {h : (x : Q) → τ → world.Prog (S x × τ)}
    (step : ∀ x w N v, I w N v → Twin (fun a b => a.1 = b.1.1 ∧ I a.2 b.1.2 b.2) (g x w) ((s x N).serve h v))
    (p : Prog Q S α) {w N v} (i : I w N v) :
    Twin (fun a b => a.1 = b.1.1 ∧ I a.2 b.1.2 b.2) (p.serve g w) ((p.serve s N).serve h v) := by
  induction p generalizing w N v with
  | ret a => exact .ret ⟨rfl, i⟩
  | draw l k ih => exact .draw l fun x => ih x i
  | ask m k ih =>
    show Twin _ (g m w >>= _) ((s m N >>= _).serve _ _)
    rw [Common.serve_seq]
    refine (step m w N v i).bind fun a b r => ?_
    obtain ⟨⟨r₁, N'⟩, v'⟩ := b
    obtain ⟨e, i⟩ := r
    dsimp only at e i ⊢
    rw [e]; exact ih r₁ i
end Twin

variable {B : Hashes} {Yb : Type} (C : Outside B) (T : Tables B) (F : Str32 → Name → Rec Yb × KRec field) (c : Party)
  (keys : Identity)
structure Rel (t : Table B) (n : Memo) (u : Game.Table B) : Prop where
  same : u.roles = t.roles ∧ u.fresh = t.fresh ∧ u.coins = t.coins ∧ u.phase = t.phase ∧ n.roles = t.roles
  zero : u.sent 0 = t.sent 0 ∧ ∀ j ≠ c, ∀ y ∈ t.sent 0 j, n.hello j = y ∧ ∀ i ≠ j, y.length = messageLength t.roles 0 j i
  one : ∀ j ≠ c, t.sent 1 j = none ∧ u.sent 1 j = none ∧ n.digest j = none ∨ ∃ d y, d.length = 64 ∧ n.digest j = some d ∧
    u.sent 1 j = some y ∧ t.sent 1 j = some (headOf j d ++ y) ∧ y.length = j.val * 1568
  live : ∀ i ≠ c, ∀ x, t.phase i = .live x → ∃ st, Holds (hashesAt C.toOutside T t.toTable i) (seedAt C.toOutside T t.toTable i) x st ∧
    st.me = i ∧ st.roles = t.roles ∧ n.stage i = st.stage ∧
    (st.stage = 1 → helloBytes (hashesAt C.toOutside T t.toTable i) ((st.heard₀ i).getD default) = n.hello i) ∧
    (st.stage = 2 → ∃ d ∈ t.bound i, n.digest i = some (bytes d.val))
def Inv (w : World B) (N : List Memo) (v : Game.World B) : Prop := w.broke = false ∧ v.broke = false ∧
  N.length = w.runs.length ∧ v.runs.length = w.runs.length ∧
  ∀ (k : ℕ) t n u, w.runs[k]? = some t → N[k]? = some n → v.runs[k]? = some u → Rel C T c t n u
/-- The move gives one reply on both sides and keeps the relation. -/
def Matched (m : Move B Yb) : Prop := ∀ w N v, Inv C T c w N v →
  Twin (fun a b => a.1 = b.1.1 ∧ Inv C T c a.2 b.1.2 b.2) (host c C T F keys m w)
    ((strip c keys m N).serve (Game.host C.toOutside T F c) v)
/-- What the moves meet on each table with no node as a point. -/
def Steps : Prop := Words64 → ∀ (B : Hashes) (C : Outside B) (T : Tables B) (Yb : Type) (F : Str32 → Name → Rec Yb × KRec field)
  (c : Party) (keys : Identity), Points B T → Keyed keys → ∀ m, Matched C T F c keys m
variable {C T c}
theorem Inv.start : Inv C T c ⟨[], false⟩ [] ⟨[], false⟩ := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ a => nomatch a⟩
theorem Inv.cases {w N v} (h : Inv C T c w N v) (k : ℕ) : w.runs[k]? = none ∧ N[k]? = none ∧ v.runs[k]? = none ∨
    ∃ t n u, w.runs[k]? = some t ∧ N[k]? = some n ∧ v.runs[k]? = some u ∧ Rel C T c t n u := by
  obtain ⟨-, -, a, b, r⟩ := h
  by_cases l : k < w.runs.length
  · have x := List.getElem?_eq_getElem l
    have y := List.getElem?_eq_getElem (a.symm ▸ l : k < N.length)
    have z := List.getElem?_eq_getElem (b.symm ▸ l : k < v.runs.length)
    exact .inr ⟨_, _, _, x, y, z, r k _ _ _ x y z⟩
  · exact .inl ⟨List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)⟩
/-- Both worlds hold the same phases. -/
theorem Inv.phase {w N v} (h : Inv C T c w N v) (k : ℕ) : (w.plain.runs[k]?).map (·.phase) = (v.runs[k]?).map (·.phase) := by
  rw [World.plain, List.getElem?_map]
  rcases h.cases k with ⟨a, -, b⟩ | ⟨t, n, u, a, -, b, r⟩ <;> rw [a, b]
  · rfl
  · exact congrArg some r.same.2.2.2.1.symm

end Refine.Nunatak.Keygen.Linked
