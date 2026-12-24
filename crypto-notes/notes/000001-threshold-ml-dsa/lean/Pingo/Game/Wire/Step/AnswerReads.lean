import Pingo.Game.Wire.Steps
import Pingo.Game.Wire.Fresh
import Pingo.Game.Inner.Ledger.Lookup
import Pingo.Game.Inner.Ledger.Seats

/-! # Pingo: a view fixes its items -/
noncomputable section
namespace Pingo.Game.Answer
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {g : Table Γ} {L : Rec Γ}

/-- The record agrees with the table, and it has no clash. -/
structure Plain (g : Table Γ) (L : Rec Γ) : Prop where
  mints : ∀ z a, L.Has z a → a = g z
  hashes : ∀ y a, ⟨.fips y, a⟩ ∈ L → a = hashOn g y
  once : L.Once
  clash : ¬ L.Clash
theorem plain {C key s T} (t : Tabs g C key s L) (n : ¬ L.Flaw C T) : Plain g L := ⟨t.mints, t.hashes, t.once, fun c => n (.inl c)⟩

theorem one_input (o : L.Once) (h : ¬ L.Clash) {z z' : Ora Γ} {a : z.Ans} {a' : z'.Ans} {d} (m : L.Has z a) (m' : L.Has z' a')
    (e : Rec.gives ⟨.mint z, a⟩ = some d) (e' : Rec.gives ⟨.mint z', a'⟩ = some d) : z = z' := by
  induction L with
  | nil => cases m
  | cons x A ih =>
    have new : ∀ {z : Ora Γ} {a : z.Ans} {z' : Ora Γ} {a' : z'.Ans}, ⟨.mint z, a⟩ = x → Rec.Has A z' a' →
        Rec.gives ⟨.mint z, a⟩ = some d → Rec.gives ⟨.mint z', a'⟩ = some d → False := by
      rintro z a z' a' rfl m e e'
      refine h ⟨A, _, d, List.suffix_rfl, ?_, e, .inr ⟨_, m, .inl e'⟩⟩
      rintro ⟨c, b⟩ mb rfl
      exact (List.nodup_cons.1 o).1 (List.mem_filterMap.2 ⟨_, mb, rfl⟩)
    rcases List.mem_cons.1 m with m | m <;> rcases List.mem_cons.1 m' with m' | m'
    · exact Cal.mint.inj (congrArg Sigma.fst (m.trans m'.symm))
    · exact (new m m' e e').elim
    · exact (new m' m e' e).elim
    · exact ih (o.tail (List.suffix_cons _ _)) (fun ⟨B, y, d, s, r⟩ => h ⟨B, y, d, s.trans (List.suffix_cons _ _), r⟩) m m'

namespace Plain
variable (P : Plain g L)
include P
theorem gave {p p' : Point Γ} {d} (m : L.Gave p d) (m' : L.Gave p' d) : p = p' := by
  have := one_input P.once P.clash m m' rfl rfl
  cases this; rfl
theorem view {v v' : View Γ} {d γ γ'} (m : L.Has (.view v) (d, γ)) (m' : L.Has (.view v') (d, γ')) : v = v' ∧ γ = γ' := by
  have := one_input P.once P.clash m m' rfl rfl
  cases this
  exact ⟨rfl, congrArg Prod.snd ((P.mints _ _ m).trans (P.mints _ _ m').symm)⟩
theorem same {z : Ora Γ} {a a' : z.Ans} (m : L.Has z a) (m' : L.Has z a') : a = a' := (P.mints _ _ m).trans (P.mints _ _ m').symm
theorem turned {tr pid pid' Y Y' m m'} (h : L.Turned tr pid Y m) (h' : L.Turned tr pid' Y' m') : pid = pid' ∧ Y = Y' ∧ m = m' := by
  obtain ⟨_, _, _, _, _, a, b, c⟩ := h
  obtain ⟨_, _, _, _, _, a', b', c'⟩ := h'
  cases P.gave c c'; cases P.gave b b'; cases P.gave a a'; exact ⟨rfl, rfl, rfl⟩
theorem calls {z : Ora Γ} {a : z.Ans} (m : ⟨z, a⟩ ∈ L.calls) : a = g z := by
  obtain ⟨⟨c, b⟩, m', e⟩ := List.mem_filterMap.1 m
  cases c <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> cases e
  exacts [P.hashes _ _ m', P.mints _ _ m']
theorem chain {π} {c c' : Folding.Coins Γ.shape F} (h : Folding.Chain L.calls π c) (h' : Folding.Chain L.calls π c') : c = c' := by
  have first := (P.calls h.1).trans (P.calls h'.1).symm
  have step : ∀ l : Fin 9, c.h l.castSucc = c'.h l.castSucc → (c.h l.succ, c.s l) = (c'.h l.succ, c'.s l) := fun l e =>
    (P.calls (h.2.1 l)).trans (e ▸ (P.calls (h'.2.1 l)).symm)
  have all : ∀ l : Fin 10, c.h l = c'.h l := fun l =>
    Fin.induction (congrArg Prod.fst first) (fun l e => congrArg Prod.fst (step l e)) l
  have last : c.γ = c'.γ := (P.calls h.2.2).trans (all _ ▸ (P.calls h'.2.2).symm)
  obtain ⟨_, _, _, _⟩ := c; obtain ⟨_, _, _, _⟩ := c'
  congr 1
  exacts [funext all, congrArg Prod.snd first, funext fun l => congrArg Prod.snd (step l (all _))]
/-- What an item reads, on a known content. -/
theorem reads_on {Y v p x tr pid Y' m b mu cm d} (h : L.Reads Y v p x) (t : L.Turned tr pid Y' m)
    (c : L.Gave (.content tr b mu cm d) v.ct) : Y = Y' ∧ x.p = Γ.seat x.p b p ∧ x.name = ⟨pid, b, Y.S x.p, v.ct, v.k, v.pick⟩ ∧
    x.π = v.π p ∧ x.κ = ((m x.p).kappa (turnOf x.p b)).getD 0 ∧
    x.P = publicOf (sampleInBall (hashOn g (List.ofFn v.pick))) (g (.other (.twist tr b v.k (Y.S x.p)))) (v.o p) ∧
    Folding.Chain L.calls ⟨⟨x.name, v.o p, x.π.leaf, x.π.later⟩, x.π.pairs, x.π.last⟩ x.coins := by
  obtain ⟨pid', tr', m', b', mu', cm', d', w', o', t', c', hp', hn', hπ', hκ', hw', ho', hP', hc'⟩ := h
  cases P.gave c c'
  obtain ⟨rfl, rfl, rfl⟩ := P.turned t t'
  cases P.mints _ _ hw'; cases P.hashes _ _ ho'
  exact ⟨rfl, hp', hn', hπ', hκ', hP', hc'⟩
/-- A view fixes the layout and each item. -/
theorem reads {Y Y' v p x x'} (h : L.Reads Y v p x) (h' : L.Reads Y' v p x') : Y = Y' ∧ x = x' := by
  obtain ⟨pid, tr, m, b, mu, cm, d, -, -, t, c, -⟩ := id h
  obtain ⟨-, hp, hn, hπ, hκ, hP, hc⟩ := P.reads_on h t c
  obtain ⟨e, hp', hn', hπ', hκ', hP', hc'⟩ := P.reads_on h' t c
  subst e
  have e : x.p = x'.p := hp.trans hp'.symm
  have n : x.name = x'.name := by rw [hn, hn', e]
  have π : x.π = x'.π := by rw [hπ, hπ']
  have κ : x.κ = x'.κ := by rw [hκ, hκ', e]
  have R : x.P = x'.P := by rw [hP, hP', e]
  have u : x.coins = x'.coins := P.chain hc (by rwa [n, π])
  cases x; cases x'
  simp only [Item.mk.injEq, true_and]
  exact ⟨n, R, e, κ, π, u⟩
end Plain
end Pingo.Game.Answer
