import RegisteredClaims.OneNewRecord
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
/-! Sections A and D of ledger-registered-claims: oracle proofs, their compiled form, the transcript read from a
database, Lemma 2, and the oracle's part of Theorem 1(a) and (b). -/
namespace HashProofs.CompressedOracleModel
open Finset Function

/-- the verifier's reads, once the challenges are known: symbol j of the string of round i -/
inductive Reader (Pos Sym : Type) | done (b : Bool) | read (i : ℕ) (j : Pos) (k : Sym → Reader Pos Sym)
def Reader.Accepts {Pos Sym : Type} (f : List (Pos → Sym)) : Reader Pos Sym → Prop
  | .done b => b = true
  | .read i j k => ∃ s, f[i]? = some s ∧ (k (s j)).Accepts f

/-- The sets in play. Rounds are below r and levels at most e. Salt holds the salt, and at a challenge point the
grinding counter too. Junk names the malformed points. -/
structure Sorts where
  (Id St Wit Pos Sym Salt Junk Dig Ch : Type)
  (r e : ℕ)

/-- A family of oracle proofs that meets Definition 1 with error ε. A transcript lists strings and challenges, first
round first. The tree of round i has height ht id i, and position j lies under the child digit j l at level l + 1. -/
structure IOP (T : Sorts) [Fintype T.Ch] (ε : ℝ) where
  Rel : T.Id → T.St → T.Wit → Prop
  rounds : T.Id → ℕ
  ht : T.Id → ℕ → ℕ
  digit : T.Pos → ℕ → Fin 3
  V : T.Id → T.St → List T.Ch → Reader T.Pos T.Sym
  Bad : T.Id → T.St → List ((T.Pos → T.Sym) × T.Ch) → (T.Pos → T.Sym) → Finset T.Ch
  rare : ∀ id x p f, ((Bad id x p f).card : ℝ) ≤ ε * Fintype.card T.Ch
  E : T.Id → T.St → List ((T.Pos → T.Sym) × T.Ch) → T.Wit
  know : ∀ id x t, t.length = rounds id → (V id x (t.map (·.2))).Accepts (t.map (·.1)) →
    (∀ p f c, p ++ [(f, c)] <+: t → c ∉ Bad id x p f) → Rel id x (E id x t)

/-- the four kinds of point, and malformed ones -/
inductive Point (T : Sorts)
  | init (id : T.Id) (x : T.St)
  | leaf (id : T.Id) (i : Fin T.r) (j : T.Pos) (η : T.Salt) (φ : T.Sym)
  | node (id : T.Id) (i : Fin T.r) (l : Fin T.e) (y : Fin 3 → T.Dig)
  | chal (id : T.Id) (i : Fin T.r) (η : T.Salt) (s rt : T.Dig)
  | junk (z : T.Junk)

abbrev Rec (T : Sorts) := Point T × T.Dig × T.Ch
/-- types: inl i on the chain, inr (i, l) in the tree of round i -/
abbrev Ty (T : Sorts) := T.Id × (ℕ ⊕ ℕ × ℕ)

variable {T : Sorts} [Fintype T.Ch] {ε : ℝ} (P : IOP T ε)

def Point.ty : Point T → Option (Ty T)
  | .init id _ => some (id, .inl 0)
  | .leaf id i .. => some (id, .inr (i, 0))
  | .node id i l _ => some (id, .inr (i, l + 1))
  | .chal id i .. => some (id, .inl (i + 1))
  | .junk _ => none
def IOP.ptr : Point T → List ((Ty T) × T.Dig)
  | .node id i l y => [((id, .inr (i, l)), y 0), ((id, .inr (i, l)), y 1), ((id, .inr (i, l)), y 2)]
  | .chal id i _ s rt => [((id, .inl i), s), ((id, .inr (i, P.ht id i)), rt)]
  | _ => []

/-! The compiled verifier, as a property of the set L of its queries and answers. -/

/-- the chain from the statement x to the value s, with the roots and challenges of its rounds -/
inductive Chain (L : Set (Rec T)) (id : T.Id) (x : T.St) : T.Dig → List (T.Dig × T.Ch) → Prop
  | init {a} : (.init id x, a) ∈ L → Chain L id x a.1 []
  | chal {s t i η rt a} : Chain L id x s t → i.1 = t.length → (.chal id i η s rt, a) ∈ L →
      Chain L id x a.1 (t ++ [(rt, a.2)])
/-- a path of l levels from the symbol φ at position j of round i to the value y -/
inductive IOP.Opens (L : Set (Rec T)) (id : T.Id) (i : Fin T.r) (j : T.Pos) (φ : T.Sym) : ℕ → T.Dig → Prop
  | leaf {η a} : (.leaf id i j η φ, a) ∈ L → Opens L id i j φ 0 a.1
  | node {l y a} : Opens L id i j φ l.1 (y (P.digit j l)) → (.node id i l y, a) ∈ L → Opens L id i j φ (l.1 + 1) a.1
/-- V accepts when each read is answered by an opening under that round's root -/
inductive IOP.Passes (L : Set (Rec T)) (id : T.Id) (t : List (T.Dig × T.Ch)) : Reader T.Pos T.Sym → Prop
  | done : Passes L id t (.done true)
  | read {i : Fin T.r} {j k φ p} : t[i.1]? = some p → P.Opens L id i j φ (P.ht id i) p.1 → Passes L id t (k φ) →
      Passes L id t (.read i j k)
/-- L holds an accepting verification of a proof for (id, x), whose chain ends in s -/
def IOP.Verifies (L : Set (Rec T)) (id : T.Id) (x : T.St) (s : T.Dig) : Prop :=
  ∃ t, Chain L id x s t ∧ t.length = P.rounds id ∧ P.Passes L id t (P.V id x (t.map (·.2)))

/-! Reading a transcript from a set of records. -/

open Classical in
/-- the record to which a pointer resolves -/
noncomputable def resolve (R : Set (Rec T)) (τ : Ty T) (y : T.Dig) : Option (Rec T) :=
  if h : ∃ a ∈ R, a.1.ty = some τ ∧ a.2.1 = y then some h.choose else none

variable [Inhabited T.Sym]
open Classical in
/-- symbol j of round i, under the value y at level l -/
noncomputable def IOP.sym (R : Set (Rec T)) (id : T.Id) (i : ℕ) (j : T.Pos) : ℕ → T.Dig → T.Sym
  | 0, y => match resolve R (id, .inr (i, 0)) y with
    | some (.leaf _ _ j' _ φ, _) => if j' = j then φ else default
    | _ => default
  | l + 1, y => match resolve R (id, .inr (i, l + 1)) y with
    | some (.node _ _ _ z, _) => sym R id i j l (z (P.digit j l))
    | _ => default
noncomputable def IOP.str (R : Set (Rec T)) (id : T.Id) (i : ℕ) (rt : T.Dig) (j : T.Pos) : T.Sym := P.sym R id i j (P.ht id i) rt
/-- the statement and the first i rounds, from the value s of the chain -/
noncomputable def IOP.back (R : Set (Rec T)) (id : T.Id) : ℕ → T.Dig → Option (T.St × List ((T.Pos → T.Sym) × T.Ch))
  | 0, s => match resolve R (id, .inl 0) s with
    | some (.init _ x, _) => some (x, [])
    | _ => none
  | i + 1, s => match resolve R (id, .inl (i + 1)) s with
    | some (.chal _ _ _ s' rt, a) => (back R id i s').map fun t => (t.1, t.2 ++ [(P.str R id i rt, a.2)])
    | _ => none
/-- the bad set of what is read from a challenge point -/
noncomputable def IOP.bad : Point T → Set (Rec T) → Finset T.Ch
  | .chal id i _ s rt, R => (P.back R id i s).elim ∅ fun t => P.Bad id t.1 t.2 (P.str R id i rt)
  | _, _ => ∅
def graph (D : Point T → Option (T.Dig × T.Ch)) : Set (Rec T) := {a | D a.1 = some a.2}
/-- the extractor: E on the transcript that the database D gives from the end s of the chain -/
noncomputable def IOP.extract (D : Point T → Option (T.Dig × T.Ch)) (id : T.Id) (s : T.Dig) : Option T.Wit :=
  (P.back (graph D) id (P.rounds id) s).map fun t => P.E id t.1 t.2
def IOP.Extracts (D : Point T → Option (T.Dig × T.Ch)) (id : T.Id) (x : T.St) (s : T.Dig) : Prop :=
  ∃ w, P.extract D id s = some w ∧ P.Rel id x w

noncomputable def IOP.format (hε : 0 ≤ ε) : Format (Point T) (Ty T) T.Dig T.Ch ε where
  ty := Point.ty
  ptr := P.ptr
  three := by rintro (_ | _ | _ | _ | _) <;> simp [IOP.ptr]
  other := by rintro (_ | _ | _ | _ | _) τ y h <;> cases h <;> simp [IOP.ptr]
  Bad := P.bad
  rare := by
    have : (0 : ℝ) ≤ ε * Fintype.card T.Ch := by positivity
    rintro (_ | _ | _ | ⟨id, i, _, s, rt⟩ | _) R <;> simp only [IOP.bad, card_empty, Nat.cast_zero, this]
    cases P.back R id i s
    exacts [by simpa using this, P.rare ..]

variable {P} {hε : 0 ≤ ε} {D : Point T → Option (T.Dig × T.Ch)}

omit [Fintype T.Ch] [Inhabited T.Sym] in
theorem resolve_spec {R : Set (Rec T)} {τ y a} (h : resolve R τ y = some a) : a ∈ R ∧ a.1.ty = some τ ∧ a.2.1 = y := by
  unfold resolve at h
  split_ifs at h with c
  exact Option.some.inj h ▸ c.choose_spec

theorem resolve_eq (nc : ¬ (P.format hε).Col D) {R : Set (Rec T)} (hR : R ⊆ graph D) {a τ} (ha : a ∈ R)
    (ht : a.1.ty = some τ) : resolve R τ a.2.1 = some a := by
  have c : ∃ b ∈ R, b.1.ty = some τ ∧ b.2.1 = a.2.1 := ⟨a, ha, ht, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, resolve R τ a.2.1 = some b := ⟨_, dif_pos c⟩
  obtain ⟨m, t, d⟩ := resolve_spec hb
  have e : b.1 = a.1 := by
    by_contra n; exact nc ⟨_, _, _, _, τ, n, t, ht, hR m, hR ha, d⟩
  have := (e ▸ hR m : D a.1 = some b.2).symm.trans (hR ha)
  rw [hb, Prod.ext e (Option.some.inj this)]

/-- the pointers that a walk from ξ meets -/
def Near (hε : 0 ≤ ε) (D : Point T → Option (T.Dig × T.Ch)) (ξ x : Point T) : Prop := x = ξ ∨ ∃ a, (P.format hε).Walk D ξ x a

theorem resolve_walk (nc : ¬ (P.format hε).Col D) {ξ x τ y} (n : Near (P := P) hε D ξ x) (p : (τ, y) ∈ P.ptr x) :
    resolve {a | (P.format hε).Walk D ξ a.1 a.2} τ y = resolve (graph D) τ y ∧
      ∀ a, resolve (graph D) τ y = some a → Near (P := P) hε D ξ a.1 := by
  have w : ∀ a, resolve (graph D) τ y = some a → (P.format hε).Walk D ξ a.1 a.2 := fun a h => by
    obtain ⟨m, t, rfl⟩ := resolve_spec h
    rcases n with rfl | ⟨b, hb⟩
    exacts [.one p t m, .more hb p t m]
  refine ⟨?_, fun a h => .inr ⟨_, w a h⟩⟩
  cases h : resolve (graph D) τ y with
  | some a =>
    obtain ⟨-, t, rfl⟩ := resolve_spec h
    exact resolve_eq nc (fun b hb => Format.Walk.mem _ hb) (w a h) t
  | none =>
    by_contra c
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 c
    obtain ⟨m, t, rfl⟩ := resolve_spec ha
    rw [resolve_eq nc le_rfl (Format.Walk.mem _ m) t] at h
    cases h

theorem sym_walk (nc : ¬ (P.format hε).Col D) {ξ} (id i j) : ∀ l y x, Near (P := P) hε D ξ x →
    ((id, .inr (i, l)), y) ∈ P.ptr x →
    P.sym {a | (P.format hε).Walk D ξ a.1 a.2} id i j l y = P.sym (graph D) id i j l y
  | 0, y, x, n, p => by simp only [IOP.sym, (resolve_walk nc n p).1]
  | l + 1, y, x, n, p => by
    obtain ⟨e, w⟩ := resolve_walk nc n p
    simp only [IOP.sym, e]
    split
    · rename_i h
      have t := (resolve_spec h).2.1
      simp only [Point.ty, Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, Nat.add_right_cancel_iff] at t
      obtain ⟨rfl, rfl, rfl⟩ := t
      refine sym_walk nc _ _ j _ _ _ (w _ h) ?_
      generalize P.digit j _ = d
      fin_cases d <;> simp [IOP.ptr]
    · rfl

theorem str_walk (nc : ¬ (P.format hε).Col D) {ξ id i η s rt} (n : Near (P := P) hε D ξ (.chal id i η s rt)) :
    P.str {a | (P.format hε).Walk D ξ a.1 a.2} id i rt = P.str (graph D) id i rt :=
  funext fun j => sym_walk nc _ _ j _ _ _ n (by simp [IOP.ptr])

theorem back_walk (nc : ¬ (P.format hε).Col D) {ξ} (id) : ∀ i s x, Near (P := P) hε D ξ x →
    ((id, .inl i), s) ∈ P.ptr x → P.back {a | (P.format hε).Walk D ξ a.1 a.2} id i s = P.back (graph D) id i s
  | 0, s, x, n, p => by simp only [IOP.back, (resolve_walk nc n p).1]
  | i + 1, s, x, n, p => by
    obtain ⟨e, w⟩ := resolve_walk nc n p
    simp only [IOP.back, e]
    split
    · rename_i h
      have t := (resolve_spec h).2.1
      simp only [Point.ty, Option.some.injEq, Prod.mk.injEq, Sum.inl.injEq, Nat.add_right_cancel_iff] at t
      obtain ⟨rfl, rfl⟩ := t
      rw [back_walk nc _ _ _ _ (w _ h) (by simp [IOP.ptr]), str_walk nc (w _ h)]
    · rfl

/-- Without a collision, the bad set read from the records that a walk meets is the one read from the whole database.
So the set Wrong of this format is the set 𝒫 of Section D. -/
theorem bad_walk (nc : ¬ (P.format hε).Col D) (ξ) :
    P.bad ξ {a | (P.format hε).Walk D ξ a.1 a.2} = P.bad ξ (graph D) := by
  rcases ξ with _ | _ | _ | ⟨id, i, η, s, rt⟩ | _ <;> try rfl
  simp only [IOP.bad]
  rw [back_walk nc _ _ _ _ (.inl rfl) (by simp [IOP.ptr]), str_walk nc (.inl rfl)]

theorem sym_opens (nc : ¬ (P.format hε).Col D) {id i j φ l y} (h : P.Opens (graph D) id i j φ l y) :
    P.sym (graph D) id i j l y = φ := by
  induction h with
  | leaf m => simp only [IOP.sym, resolve_eq nc le_rfl m rfl, if_true]
  | node _ m ih => simp only [IOP.sym, resolve_eq nc le_rfl m rfl, ih]

theorem back_chain (nw : ¬ (P.format hε).Wrong D) {id x s t} (h : Chain (graph D) id x s t) :
    let u := t.mapIdx fun i p => (P.str (graph D) id i p.1, p.2)
    P.back (graph D) id t.length s = some (x, u) ∧ ∀ p f c, p ++ [(f, c)] <+: u → c ∉ P.Bad id x p f := by
  have nc : ¬ (P.format hε).Col D := fun c => nw (.inl c)
  induction h with
  | init m => simp [IOP.back, resolve_eq nc le_rfl m rfl]
  | @chal s t i η rt a _ hi m ih =>
    have r := resolve_eq nc le_rfl m rfl
    simp only [hi] at r
    refine ⟨by simp [IOP.back, r, ih.1], fun p f c h => ?_⟩
    rw [List.mapIdx_concat, List.prefix_concat_iff] at h
    rcases h with h | h
    · obtain ⟨rfl, h⟩ := List.append_inj' h rfl
      obtain ⟨rfl, rfl⟩ : f = P.str (graph D) id t.length rt ∧ c = a.2 := by simpa using h
      intro b
      refine nw (.inr ⟨_, a, m, ?_⟩)
      change a.2 ∈ P.bad _ _
      rw [bad_walk nc]
      simpa only [IOP.bad, hi, ih.1, Option.elim] using b
    · exact ih.2 p f c h

omit [Inhabited T.Sym] in
theorem IOP.Verifies.mono {L L' : Set (Rec T)} (hL : L ⊆ L') {id x s} : P.Verifies L id x s → P.Verifies L' id x s := by
  rintro ⟨t, c, l, p⟩
  refine ⟨t, ?_, l, ?_⟩
  · clear l p
    induction c with
    | init m => exact .init (hL m)
    | chal _ hi m ih => exact .chal ih hi (hL m)
  · generalize P.V id x _ = v at p
    induction p with
    | done => exact .done
    | read g o _ ih =>
      refine .read g ?_ ih
      generalize P.ht _ _ = n at o
      generalize Prod.fst _ = y at o
      induction o with
      | leaf m => exact .leaf (hL m)
      | node _ m ih => exact .node ih (hL m)

/-- Lemma 2 -/
theorem IOP.reading (nw : ¬ (P.format hε).Wrong D) {id x s} (h : P.Verifies (graph D) id x s) :
    P.Extracts D id x s := by
  obtain ⟨t, c, l, p⟩ := h
  obtain ⟨b, g⟩ := back_chain nw c
  refine ⟨_, by rw [IOP.extract, ← l, b]; rfl, P.know id x _ (by simp [l]) ?_ g⟩
  have e : (t.mapIdx fun i p => (P.str (graph D) id i p.1, p.2)).map (·.2) = t.map (·.2) := by
    ext1 i; simp [List.getElem?_mapIdx, Function.comp_def]
  rw [e]
  generalize P.V id x _ = v at p
  induction p with
  | done => rfl
  | @read i j k φ q g o _ ih =>
    refine ⟨P.str (graph D) id i q.1, by simp [List.getElem?_mapIdx, g], ?_⟩
    rwa [IOP.str, sym_opens (fun c => nw (.inl c)) o]

variable (P) [Fintype (Point T)] [DecidableEq (Point T)] [Fintype T.Dig] [Nonempty T.Dig] [Nonempty T.Ch]

open Classical in
/-- Theorem 1(a), the oracle's part. The tree t stands for the adversary and validation together. Except with the
stated probability over a uniformly random function, the extractor finds a witness for every proof whose verification
is in the list of queries. -/
theorem IOP.extraction_classical (hε : 0 ≤ ε) (t : Tree (Point T) (T.Dig × T.Ch)) {Q : ℕ} (hQ : t.Le Q) :
    (#{g : Point T → T.Dig × T.Ch | let D := t.log g fun _ => none
        ∃ id x s, P.Verifies (graph D) id x s ∧ ¬ P.Extracts D id x s} : ℝ) / Fintype.card (Point T → T.Dig × T.Ch)
      ≤ Q * ε + 1.5 * Q ^ 2 / Fintype.card T.Dig := by
  refine le_trans ?_ ((P.format hε).classical hε t hQ)
  gcongr with g
  rintro ⟨id, x, s, v, n⟩
  by_contra c; exact n (IOP.reading c v)

variable {H O : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype O]

open Classical in
/-- Theorem 1(b), the oracle's part. The algorithm a stands for the adversary and validation together, and its outcome
o names validation's queries and answers L o. -/
theorem IOP.extraction_quantum (hε : 0 ≤ ε) (a : Alg (Point T) (T.Dig × T.Ch) H O) {L : O → Finset (Rec T)} (rd : a.Reads L)
    {qV : ℕ} (hq : ∀ o, #(L o) ≤ qV) : let Q := a.steps.length
    ∑ o, ∑ D with ∃ id x s, P.Verifies (L o) id x s ∧ ¬ P.Extracts D id x s, a.joint o D
      ≤ 8 * Q ^ 2 * (ε + 3 * Q / Fintype.card T.Dig) + 2 * qV / Fintype.card (T.Dig × T.Ch) :=
  a.joint_bound (P.format hε).not_wrong (by positivity) ((P.format hε).instab _) rd hq _ fun o D ⟨id, x, s, v, n⟩ h => by
    by_contra c; exact n (IOP.reading c (v.mono fun e he => h e he))

open Classical in
/-- The same bound for soundness, against a uniformly random function: some proof of a false statement is accepted. -/
theorem IOP.soundness_quantum (hε : 0 ≤ ε) (a : Alg (Point T) (T.Dig × T.Ch) H O) {L : O → Finset (Rec T)} (rd : a.Reads L)
    {qV : ℕ} (hq : ∀ o, #(L o) ≤ qV) : let Q := a.steps.length
    ∑ o with ∃ id x s, P.Verifies (L o) id x s ∧ ∀ w, ¬ P.Rel id x w, a.real o
      ≤ 8 * Q ^ 2 * (ε + 3 * Q / Fintype.card T.Dig) + 2 * qV / Fintype.card (T.Dig × T.Ch) := by
  refine le_trans ?_ (P.extraction_quantum hε a rd hq)
  rw [sum_filter]
  refine sum_le_sum fun o _ => ?_
  split_ifs with c
  · obtain ⟨id, x, s, v, n⟩ := c
    rw [← a.marginal, filter_true_of_mem fun D _ => ⟨id, x, s, v, fun ⟨w, _, h⟩ => n w h⟩]
  · exact sum_nonneg fun D _ => a.joint_nonneg o D

/-! An instance, and the bounds at profile P1. -/

set_option synthInstance.maxSize 1024 in
instance [Fintype T.Id] [Fintype T.St] [Fintype T.Pos] [Fintype T.Sym] [Fintype T.Salt] [Fintype T.Junk]
    [Fintype T.Dig] : Fintype (Point T) := derive_fintype% _

abbrev toySorts (Dig Ch : Type) : Sorts := ⟨Unit, Bool, Bool, Fin 3, Bool, Unit, Unit, Dig, Ch, 1, 1⟩
/-- One round and a string of three bits. The statement false has no witness. The verifier accepts the challenge c₀ at
once, and otherwise reads the witness at position 1. -/
noncomputable def toy (Dig Ch : Type) [Fintype Ch] [DecidableEq Ch] (c₀ : Ch) :
    IOP (toySorts Dig Ch) (1 / Fintype.card Ch) where
  Rel _ x w := x = true ∧ w = true
  rounds _ := 1
  ht _ _ := 1
  digit j _ := j
  V _ x c := if c = [c₀] then .done true else .read 0 1 fun w => .done (x && w)
  Bad _ _ _ _ := {c₀}
  rare := by have : Nonempty Ch := ⟨c₀⟩; simp
  E _ _ t := (t[0]?.map (·.1 1)).getD false
  know := by
    rintro _ x (_ | ⟨⟨f, c⟩, _ | _⟩) l a g <;> simp at l
    have : c ≠ c₀ := by simpa using g [] f c (by simp)
    simpa [this, Reader.Accepts] using a

section toy
variable {Dig Ch : Type} [Fintype Ch] [DecidableEq Ch] (c₀ : Ch) (g : Point (toySorts Dig Ch) → Dig × Ch)
omit [Fintype Ch] [DecidableEq Ch] in
theorem mem_graph (z) : (z, g z) ∈ graph fun z => some (g z) := rfl
/-- against every function g, the honest proof of the true statement verifies: rt is the root over the string of
three bits true, and the final state is the digest of the challenge call on it -/
theorem toy_complete : let rt := (g (.node () 0 0 fun j => (g (.leaf () 0 j () true)).1)).1
    (toy Dig Ch c₀).Verifies (graph fun z => some (g z)) () true (g (.chal () 0 () (g (.init () true)).1 rt)).1 := by
  intro rt
  let a := g (.chal () 0 () (g (.init () true)).1 rt)
  refine ⟨[] ++ [(rt, a.2)], .chal (i := 0) (.init (mem_graph g _)) rfl (mem_graph g _), rfl, ?_⟩
  change IOP.Passes _ _ _ _ (if _ then _ else _)
  split_ifs
  · exact .done
  · have o := IOP.Opens.node (P := toy Dig Ch c₀) (l := (0 : Fin 1)) (y := fun j => (g (.leaf () 0 j () true)).1)
      (.leaf (mem_graph g (.leaf () 0 1 () true))) (mem_graph g _)
    exact .read (i := 0) (φ := true) rfl o .done
open Classical in
/-- A cheater with two queries: its list verifies a proof of the false statement once the challenge is c₀, so the term
in ε is needed. -/
theorem toy_lucky (rt : Dig) :
    let t : Tree (Point (toySorts Dig Ch)) (Dig × Ch) :=
      .ask (.init () false) fun a => .ask (.chal () 0 () a.1 rt) fun _ => .done
    t.Le 2 ∧ (∀ w, ¬ (toy Dig Ch c₀).Rel () false w) ∧ ((g (.chal () 0 () (g (.init () false)).1 rt)).2 = c₀ →
      ∃ s, (toy Dig Ch c₀).Verifies (graph (t.log g fun _ => none)) () false s) := by
  refine ⟨fun _ _ => trivial, by simp [toy], fun h => ⟨_, _, .chal (i := 0) (η := ()) (rt := rt)
    (a := g (.chal () 0 () (g (.init () false)).1 rt)) (.init (a := g (.init () false)) ?_) rfl ?_, rfl, ?_⟩⟩
  · simp [graph, Tree.log]
  · simp [graph, Tree.log]
  · change IOP.Passes _ _ _ _ (if _ then _ else _)
    rw [if_pos (by simp [h])]
    exact .done
end toy

/-- at ε = 2⁻¹²⁸ and σ = 256, the bounds are below 1 at 2¹²⁷ classical and 2⁶² quantum queries -/
theorem bounds_P1 : (2 : ℝ) ^ 127 * (1 / 2 ^ 128) + 1.5 * (2 ^ 127) ^ 2 / 2 ^ 256 < 1 ∧
    (8 : ℝ) * (2 ^ 62) ^ 2 * (1 / 2 ^ 128 + 3 * 2 ^ 62 / 2 ^ 256) + 2 * 2 ^ 62 / 2 ^ 256 < 1 := by norm_num

end HashProofs.CompressedOracleModel
#print axioms HashProofs.CompressedOracleModel.IOP.reading
#print axioms HashProofs.CompressedOracleModel.IOP.extraction_classical
#print axioms HashProofs.CompressedOracleModel.IOP.extraction_quantum
#print axioms HashProofs.CompressedOracleModel.IOP.soundness_quantum
#print axioms HashProofs.CompressedOracleModel.toy_complete
#print axioms HashProofs.CompressedOracleModel.toy_lucky
