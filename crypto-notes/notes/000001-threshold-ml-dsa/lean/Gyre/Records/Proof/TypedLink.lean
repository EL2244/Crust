import Gyre.Records.Proof.Seats
import Gyre.Records.Proof.TypedRel
/-! # Encapsulations to link keys: the same call in both games -/
noncomputable section
namespace Gyre.Records.Typed
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick luck toOnline)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {α β : Type} {π : Primitives} [Inhabited π.kem.CT] [Inhabited π.kem.EK]
variable {mat : Rho → Vec 6 Fq → List Fq} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {g : Tables p π} {z z' : Seeds p.N π}
  {enc : Use × Digest → Bytes} {enc₀ : Records.Text p π.bare → Bytes}
variable {s : State p π} {b : Book p.N π} {r r' : Rec p π} {d : Desk p π} {t : Records.State p π.bare} {b₀ : Book p.N π.bare}

/-- The law of an encapsulation to another key, with the kept encapsulations after it. -/
def wrapLaw {n : ℕ} {EK DK CT : Type} (l : EK → PMF (CT × Key)) (kem : Fin n → EK × DK) (shown : List (Fin n)) (w : List ((Fin n × EK) × CT × Key))
    (a : Fin n) (ek : EK) : PMF (Option (CT × Key) × List ((Fin n × EK) × CT × Key)) :=
  if ∃ c ∉ shown, (kem c).1 = ek then .pure (none, w) else
    (w.find? (·.1 = (a, ek))).elim ((l ek).map fun y => (some y, ((a, ek), y) :: w)) fun y => .pure (some y.2, w)
theorem svc_wrap {π : Primitives} (z : Seeds p.N π) (b : Book p.N π) (a ek) : svc z (.wrap a ek) b =
    (wrapLaw (fun ek => fixed (fun _ => ()) (π.kem.encaps ek)) z.kem b.shown b.wraps a ek).map fun y => (y.1, { b with wraps := y.2 }) := by
  simp only [svc, service, serveWith, wrapLaw]
  split_ifs
  · rw [PMF.pure_map]; rfl
  cases b.wraps.find? (·.1 = (a, ek)) with
  | some y => rw [Option.elim_some, PMF.pure_map]; rfl
  | none => simp only [fixed_map', fixed_closed, Option.elim_none, PMF.map_comp]; rfl
variable (mat Γ H E g z) in
/-- Two programs give equal values with the property `P`, and change the kept encapsulations alone, in the same way. -/
def Linked (r : Rec p π) (c : Code p π α) (c₀ : Records.Code p π.bare α) (P : α → Prop) : Prop :=
  ∀ (b : Book p.N π) (b₀ : Book p.N π.bare), b₀.shown = b.shown → b₀.wraps = b.wraps →
    Coupled (fun x y => P y.1 ∧ ∃ w, x = (y.1, { b with wraps := w }, r) ∧ y.2 = { b₀ with wraps := w }) 1 0
      (law1 mat Γ H E g z c (b, r)) (lawR g z c₀ b₀)
namespace Linked
variable {c : Code p π α} {c₀ : Records.Code p π.bare α} {P P' : α → Prop}
theorem pure {a : α} (h : P a) : Linked mat Γ H E g z r (Pure.pure a) (Pure.pure a) P := fun b b₀ _ e =>
  Coupled.pure ⟨h, b.wraps, rfl, by rw [← e]⟩
theorem imp (L : Linked mat Γ H E g z r c c₀ P) (h : ∀ a, P a → P' a) : Linked mat Γ H E g z r c c₀ P' := fun b b₀ e e' =>
  (L b b₀ e e').mono (fun _ _ q => ⟨h _ q.1, q.2⟩) le_rfl le_rfl
theorem bind {f : α → Code p π β} {f₀ : α → Records.Code p π.bare β} {Q : β → Prop} (L : Linked mat Γ H E g z r c c₀ P)
    (h : ∀ a, P a → Linked mat Γ H E g z r (f a) (f₀ a) Q) : Linked mat Γ H E g z r (c >>= f) (c₀ >>= f₀) Q := fun b b₀ e e' => by
  rw [law1, lawR, lawWith_seq, lawWith_seq]
  refine ((L b b₀ e e').bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ q => q) (by simp) (by simp)
  rintro _ ⟨a, _⟩ ⟨q, w, rfl, rfl⟩
  exact h a q { b with wraps := w } { b₀ with wraps := w } e rfl
theorem map (f : α → β) {Q : β → Prop} (L : Linked mat Γ H E g z r c c₀ fun a => Q (f a)) : Linked mat Γ H E g z r (f <$> c) (f <$> c₀) Q :=
  L.bind fun _ q => .pure q
theorem each {n : ℕ} {f : Fin n → Code p π α} {f₀ : Fin n → Records.Code p π.bare α} {P : Fin n → α → Prop}
    (h : ∀ i, Linked mat Γ H E g z r (f i) (f₀ i) (P i)) : Linked mat Γ H E g z r (each n f) (each n f₀) fun v => ∀ i, P i (v i) := by
  induction n with
  | zero => exact .pure fun i => i.elim0
  | succ n ih =>
    exact (h 0).bind fun a ha => (ih (P := fun i => P i.succ) fun i => h i.succ).bind fun v hv => .pure fun i => Fin.cases ha hv i
theorem ite {q q₀ : Prop} [Decidable q] [Decidable q₀] {c' : Code p π α} {c₀' : Records.Code p π.bare α} (e : q ↔ q₀)
    (h : q → Linked mat Γ H E g z r c c₀ P) (h' : ¬ q → Linked mat Γ H E g z r c' c₀' P) :
    Linked mat Γ H E g z r (if q then c else c') (if q₀ then c₀ else c₀') P := by
  by_cases k : q
  · rw [if_pos k, if_pos (e.1 k)]; exact h k
  · rw [if_neg k, if_neg (mt e.2 k)]; exact h' k
theorem link (u : Tag π.seats) (a : Slot π) : Linked (α := Option (π.kem.CT × Key)) mat Γ H E g z r (use (.link u a)) (Records.use (π := π.bare) (.link u a))
    (· = some ((z.link u a).1, (uniformKey True z a (z.link u a).1).getD (z.link u a).2)) := fun b b₀ _ e => by
  erw [law1_calm (o := true) (c := use (.link u a)) ⟨rfl, fun _ => trivial⟩,
    lawR_calm (o := true) (c := Records.use (π := π.bare) (.link u a)) ⟨rfl, fun _ => trivial⟩]
  exact Coupled.pure ⟨rfl, b.wraps, rfl, by rw [← e]⟩
theorem linkAt (c : Committee p) (i f) (a : Slot π) : Linked mat Γ H E g z r (Typed.linkAt c i f a) (Records.linkAt (π := π.bare) c i f a)
    fun v => ∀ e ∈ v, ∃ u, e = ((z.link u a).1, (uniformKey True z a (z.link u a).1).getD (z.link u a).2) := by
  unfold Typed.linkAt Records.linkAt
  change Linked mat Γ H E g z r _ ((seatOf π c i).elim _ _) _
  cases seatOf π c i with
  | none => exact .pure nofun
  | some k => exact (link (tag k f) a).imp fun v e _ q => ⟨_, Option.some.inj (q.symm.trans e)⟩
theorem wrap (a : Slot π) (ek : π.kem.EK) : Linked (α := Option (π.kem.CT × Key)) mat Γ H E g z r (use (.wrap a ek))
    (Records.use (π := π.bare) (.wrap a ek)) fun _ => True := fun b b₀ e e' => by
  have h₁ : law1 mat Γ H E g z (use (.wrap a ek)) (b, r) = (wrapLaw (fun ek => fixed (fun _ => ()) (π.kem.encaps ek)) z.kem b.shown b.wraps a ek).map fun y => (y.1, { b with wraps := y.2 }, r) :=
    (lawWith_call _ _ _).trans (by simp only [host1, svc_wrap, PMF.map_comp]; rfl)
  have h₂ : lawR g z (Records.use (π := π.bare) (.wrap a ek)) b₀ =
      (wrapLaw (fun ek => fixed (fun _ => ()) (π.kem.encaps ek)) z.kem b.shown b.wraps a ek).map fun y => (y.1, { b₀ with wraps := y.2 }) :=
    (lawWith_call _ _ _).trans ((svc_wrap (lower z) b₀ a ek).trans (congrArg (PMF.map _) (by rw [e, e']; rfl)))
  erw [h₁, h₂]
  exact Coupled.map ((Coupled.refl _).mono (fun x _ q => q ▸ ⟨trivial, x.2, rfl, rfl⟩) le_rfl le_rfl)
end Linked
theorem slot_twins {σ : Drawn p π} {σ₀ : Records.Drawn p π.bare} {R} (h : List.Forall₂ R σ σ₀) {P P₀} (e : ∀ x x₀, R x x₀ → (P x ↔ P₀ x₀)) :
    σ₀.slot P₀ = σ.slot P := by
  unfold Drawn.slot Records.Drawn.slot
  refine congrArg (List.find? · _) (funext fun a => decide_eq_decide.2 ?_)
  by_cases k : a.val < σ.length
  · have k₀ : a.val < σ₀.length := h.length_eq ▸ k
    simp only [List.getElem?_eq_getElem k, List.getElem?_eq_getElem k₀, Option.mem_def, Option.some.injEq, exists_eq_left']
    exact (e _ _ (h.get k k₀)).symm
  · have k₀ : ¬ a.val < σ₀.length := h.length_eq ▸ k
    simp [List.getElem?_eq_none (not_lt.1 k), List.getElem?_eq_none (not_lt.1 k₀)]
theorem slot_some {σ : Drawn p π} {P a} (h : σ.slot P = some a) : ∃ x, σ[a.val]? = some x ∧ P x := by
  simpa using List.find?_some h
theorem purpose_one {pub} {c : Core p π} {G} (W : Wf pub mat Γ H E c G) {u u' u₀} (h : c.purpose u = some u₀) (h' : c.purpose u' = some u₀) : u = u' :=
  W.inj _ _ (.purpose u₀) trivial (purpose_get.1 h) (purpose_get.1 h')
section Calls
variable (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {u : Digest} {u₀ : Purpose p π.bare} (hu : r.1.purpose u = some u₀)
include h hu
/-- The two games find the same slot for a key of the purpose, and for a key of a purpose that names a sharing of it. -/
theorem Rel.slots (ek : π.kem.EK) :
    (t.seeds.slot fun x => x.2.2 = ek ∧ x.2.1 = u₀) = (s.seeds.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u) ∧
    (t.seeds.slot fun x => x.2.2 = ek ∧ x.2.1.1.map Label.purpose = some u₀) = s.seeds.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u := by
  refine ⟨slot_twins h.seeds fun x x₀ q => and_congr (q.2.2.1 ▸ Iff.rfl) ⟨fun e => ?_, fun e => purpose_one h.good.wf (e ▸ q.2.1) hu⟩,
    slot_twins h.seeds fun x x₀ q => and_congr (q.2.2.1 ▸ Iff.rfl) ⟨fun e => ?_, fun e => ?_⟩⟩
  · exact Option.some.inj (q.2.1.symm.trans (e ▸ hu))
  · rw [← q.2.2.2.2.2, e]; exact hu
  · obtain ⟨v, hv, k⟩ := Option.bind_eq_some_iff.1 (q.2.2.2.2.2.trans e)
    rw [hv, purpose_one h.good.wf k hu]
/-- An encapsulation to a link key is the same call in both games. It is a link to the slot of the purpose that holds the key, if any. -/
theorem Rel.linkTo (a : Slot π) (i : Party p) (ek : π.kem.EK) {com} (hc : u₀.2.2 = com) :
    Linked mat Γ H E g z r' (linkTo s.seeds a i u com ek) (Records.linkTo t.seeds a i u₀ ek) fun v =>
      ∀ c ∈ s.seeds.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u, ∀ e ∈ v, ∃ k, e = ((z.link k c).1,
        (uniformKey True z c (z.link k c).1).getD (z.link k c).2) := by
  unfold Typed.linkTo Records.linkTo
  rw [(h.slots hu ek).1, (h.slots hu ek).2, hc]
  rcases s.seeds.slot fun x => x.2.2.2 = ek ∧ x.2.1 = u with _ | c
  · rcases s.seeds.slot fun x => x.2.2.2 = ek ∧ x.2.2.1 = some u with _ | c
    · exact (Linked.wrap a ek).imp fun _ _ _ q => nomatch q
    · exact (Linked.linkAt _ _ _ c).imp fun _ _ _ q => nomatch q
  · refine (Linked.linkAt _ _ _ c).imp fun v e c' q => ?_
    cases q
    exact e
end Calls
/-- The relation does not read the kept encapsulations, beyond their being equal. -/
theorem Rel.wraps (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) (w) :
    Rel mat Γ H E g z enc enc₀ s ({ b with wraps := w }, r) d t { b₀ with wraps := w } :=
  { h with books := { h.books with links := ⟨h.books.links.1, rfl⟩ } }
/-- Both games make their encapsulations, and go on from related states. -/
theorem Linked.step {δ : Type} {R : β × Book p.N π × Rec p π → δ → Prop} {c : Code p π α} {c₀ : Records.Code p π.bare α} {P}
    (L : Linked mat Γ H E g z r c c₀ P) (e : b₀.shown = b.shown ∧ b₀.wraps = b.wraps) {f : α → Code p π β} {k : α × Book p.N π.bare → PMF δ}
    (next : ∀ a w, P a → Coupled R 1 0 (law1 mat Γ H E g z (f a) ({ b with wraps := w }, r)) (k (a, { b₀ with wraps := w }))) :
    Coupled R 1 0 (law1 mat Γ H E g z (c >>= f) (b, r)) ((lawR g z c₀ b₀).bind k) := by
  rw [law1, lawWith_seq]
  refine ((L b b₀ e.1 e.2).bind (k₂ := 1) (ε₂ := 0) ?_).mono (fun _ _ q => q) (by simp) (by simp)
  rintro _ ⟨a, _⟩ ⟨q, w, rfl, rfl⟩
  exact next a w q
/-- The slot that holds the key of an honest member, for the purpose of a checked record, is that member's own. -/
theorem Rel.ownSlot (h : Rel mat Γ H E g z enc enc₀ s (b, r) d t b₀) {u : Digest} {u₀ : Purpose p π.bare} (hu : r.1.purpose u = some u₀)
    {keys : Party p → π.kem.EK} (inj : Set.InjOn keys u₀.2.2.members) (drawn : ∀ l ∈ u₀.2.2.members, l ∉ p.C → ∃ o, (l, u, o, keys l) ∈ s.seeds)
    {l : Party p} (hl : l ∈ u₀.2.2.members) (hC : l ∉ p.C) :
    ∃ c o, (s.seeds.slot fun x => x.2.2.2 = keys l ∧ x.2.1 = u) = some c ∧ s.seeds[c.val]? = some (l, u, o, keys l) := by
  obtain ⟨o, ho⟩ := drawn l hl hC
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 ho
  obtain ⟨lt, -⟩ := h.keys k _ hk
  rcases e : s.seeds.slot fun x => x.2.2.2 = keys l ∧ x.2.1 = u with _ | c
  · have := List.find?_eq_none.1 e ⟨k, lt⟩ (List.mem_finRange _)
    simp [hk] at this
  obtain ⟨⟨i, v, o', ek⟩, hx, rfl, rfl⟩ := slot_some e
  refine ⟨c, o', rfl, ?_⟩
  obtain ⟨n, hn⟩ := List.getElem?_eq_some_iff.1 hx
  have n₀ : c.val < t.seeds.length := h.seeds.length_eq ▸ n
  have q := h.seeds.get n n₀
  simp only [List.get_eq_getElem, hn] at q
  have mem := h.once.2 _ (List.getElem_mem n₀)
  rw [q.1, Option.some.inj (q.2.1.symm.trans hu)] at mem
  obtain ⟨o'', hi⟩ := drawn i mem q.2.2.2.1
  have same : ((i, v, o', keys l) : Party p × Digest × Option Digest × π.kem.EK) = (i, v, o'', keys i) := by
    by_contra ne
    have : Std.Symm fun x y : Party p × Digest × Option Digest × π.kem.EK => ¬ (x.1 = y.1 ∧ x.2.1 = y.2.1) :=
      ⟨fun _ _ k k' => k ⟨k'.1.symm, k'.2.symm⟩⟩
    exact h.once.1.forall (List.mem_of_getElem? hx) hi ne ⟨rfl, rfl⟩
  rw [hx, inj mem hl (congrArg (·.2.2.2) same).symm]
end Gyre.Records.Typed
