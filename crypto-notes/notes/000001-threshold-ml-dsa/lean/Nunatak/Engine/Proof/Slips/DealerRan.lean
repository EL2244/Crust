import Nunatak.Engine.Proof.Slips.DealerTable
/-! # Paths that a table allows

A run under random oracles ends with a table that holds every answer that it got. So its result is one that the program
returns on some path whose calls get the answers of that last table (`Ran`). This file gives the rules of such paths and
reads off what the signer's programs of the exchange do on them: what a body that a signer takes or sends holds, and which
entries the table holds once a signer formed its first part. -/
noncomputable section
namespace Nunatak.Engine.Slips.Dealer
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

section Ran
variable {Q α β σ : Type} {R : Q → Type}
/-- The program returns the value on some path whose calls get answers that `ok` allows. -/
def Ran (ok : (x : Q) → R x → Prop) : Prog Q R α → α → Prop
  | .ret a, b => b = a
  | .draw _ k, b => ∃ x, Ran ok (k x) b
  | .ask x k, b => ∃ v, ok x v ∧ Ran ok (k v) b
variable {ok ok' : (x : Q) → R x → Prop}
theorem ran_pure {a b : α} : Ran ok (pure a : Prog Q R α) b ↔ b = a := Iff.rfl
theorem ran_bind {p : Prog Q R α} {f : α → Prog Q R β} {b : β} :
    Ran ok (p >>= f) b ↔ ∃ a, Ran ok p a ∧ Ran ok (f a) b := by
  induction p with
  | ret a => exact ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, e, h⟩ => (show _ = a from e) ▸ h⟩
  | draw l k ih =>
    exact ⟨fun ⟨x, h⟩ => let ⟨a, h₁, h₂⟩ := (ih x).1 h; ⟨a, ⟨x, h₁⟩, h₂⟩, fun ⟨a, ⟨x, h₁⟩, h₂⟩ => ⟨x, (ih x).2 ⟨a, h₁, h₂⟩⟩⟩
  | ask x k ih =>
    exact ⟨fun ⟨v, o, h⟩ => let ⟨a, h₁, h₂⟩ := (ih v).1 h; ⟨a, ⟨v, o, h₁⟩, h₂⟩,
      fun ⟨a, ⟨v, o, h₁⟩, h₂⟩ => ⟨v, o, (ih v).2 ⟨a, h₁, h₂⟩⟩⟩
theorem ran_map {p : Prog Q R α} {f : α → β} {b : β} : Ran ok (f <$> p) b ↔ ∃ a, Ran ok p a ∧ b = f a := by
  rw [map_eq_bind_pure_comp, ran_bind]; rfl
theorem ran_ite {c : Prop} {_ : Decidable c} {p p' : Prog Q R α} {a : α} :
    Ran ok (if c then p else p') a ↔ c ∧ Ran ok p a ∨ ¬ c ∧ Ran ok p' a := by split_ifs with h <;> simp [h]
theorem ran_call {x : Q} {v : R x} : Ran ok (call x) v ↔ ok x v :=
  ⟨fun ⟨_, o, e⟩ => (show v = _ from e) ▸ o, fun o => ⟨v, o, rfl⟩⟩
theorem Ran.mono (h : ∀ x v, ok x v → ok' x v) {p : Prog Q R α} {a : α} (r : Ran ok p a) : Ran ok' p a := by
  induction p with
  | ret b => exact r
  | draw l k ih => exact r.imp fun x => ih x
  | ask x k ih => exact r.imp fun v o => ⟨h _ _ o.1, ih v o.2⟩
/-- A run under a host whose states grow and record each answer ends on a path that its last state allows. -/
theorem ran_of_mem {h : (x : Q) → σ → PMF (R x × σ)} {le : σ → σ → Prop} {okOf : σ → (x : Q) → R x → Prop}
    (refl : ∀ s, le s s) (trans : ∀ s s' s'', le s s' → le s' s'' → le s s'')
    (mono : ∀ s s', le s s' → ∀ x v, okOf s x v → okOf s' x v)
    (hh : ∀ x s, ∀ r ∈ (h x s).support, le s r.2 ∧ okOf r.2 x r.1) (p : Prog Q R α) (s : σ) :
    ∀ r ∈ (lawWith h p s).support, le s r.2 ∧ Ran (okOf r.2) p r.1 := by
  induction p generalizing s with
  | ret a => intro r hr; rw [mem_lawWith_pure.1 hr]; exact ⟨refl s, rfl⟩
  | draw l k ih =>
    intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ⟨(ih b s r hb).1, b, (ih b s r hb).2⟩
  | ask x k ih =>
    intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    obtain ⟨l, hr⟩ := ih y.1 y.2 r hb
    exact ⟨trans _ _ _ (hh x s y hy).1 l, y.1, mono _ _ l _ _ (hh x s y hy).2, hr⟩
end Ran

variable {F : Field₂} {M : EtaMac}
/-- The answers that a table holds. -/
def Holds (T : Tab (Call.Reply F M)) : (x : Call F M) → Call.Reply F M x → Prop := fun x v => T x = some v
variable {T : Tab (Call.Reply F M)}
theorem ran_ask {x : Call F M} {v : Call.Reply F M x} : Ran (Holds T) (ask' x) v ↔ T x = some v := ran_call

/-- A program that draws nothing has one value on the paths that a table allows. -/
theorem ran_unique {α : Type} {p : Ask F M α} (hp : NoDraw p) {a b : α} (ha : Ran (Holds T) p a) (hb : Ran (Holds T) p b) :
    a = b := by
  induction p with
  | ret c => exact (show a = c from ha).trans (show b = c from hb).symm
  | draw l k _ => exact hp.elim
  | ask x k ih =>
    obtain ⟨v, h₁, ha⟩ := ha
    obtain ⟨v', h₂, hb⟩ := hb
    obtain rfl : v = v' := Option.some.inj ((show T x = some v from h₁).symm.trans h₂)
    exact ih v (hp v) ha hb

section Exchange
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)

/-- A signer's first body holds its first part. -/
theorem ran_nextBody {b : Body F} (h : Ran (Holds T) (I.nextBody P st) b) (hm : st.mine = []) :
    ∃ fp, b.first = some fp ∧ Ran (Holds T) (I.firstPart P st) fp := by
  unfold Inputs.nextBody at h
  obtain ⟨gs, -, h⟩ := ran_bind.1 h
  obtain ⟨first, h₁, h⟩ := ran_bind.1 h
  rw [if_pos hm] at h₁
  obtain ⟨fp, h₂, rfl⟩ := ran_map.1 h₁
  refine ⟨fp, ?_, h₂⟩
  obtain ⟨level, -, h⟩ := ran_bind.1 h
  dsimp only at h
  split_ifs at h
  all_goals first
    | (obtain ⟨t, -, h⟩ := ran_bind.1 h; rw [ran_pure.1 h])
    | rw [ran_pure.1 h]

/-- A signer takes the other's first body only if it holds a first part with the signer's own last point that passes the test. -/
theorem ran_accepts {b : Body F} {A : Prop} (h : Ran (Holds T) (I.accepts P st b) A) (hA : A) (ht : st.theirs = []) :
    ∃ fp fp', Ran (Holds T) (I.firstPart P st) fp ∧ b.first = some fp' ∧ fp'.1 = fp.1 ∧
      if I.me = 0 then Check.Field.test F fp.2 fp'.2 else Check.Field.test F fp'.2 fp.2 := by
  unfold Inputs.accepts at h
  obtain ⟨gs, -, h⟩ := ran_bind.1 h
  obtain ⟨fp, h₁, h⟩ := ran_bind.1 h
  have key : ∀ l e : Prop, A = ((b.first.isSome ∨ b.halves ≠ [] ∨ b.coin.isSome ∨ b.level.isSome ∨ b.fin.isSome) ∧
      (match b.first with
        | none => st.theirs ≠ []
        | some (pt, pair) => st.theirs = [] ∧ pt = fp.1 ∧
          (if I.me = 0 then Check.Field.test F fp.2 pair else Check.Field.test F pair fp.2)) ∧ l ∧ e) →
      ∃ fp', b.first = some fp' ∧ fp'.1 = fp.1 ∧
        if I.me = 0 then Check.Field.test F fp.2 fp'.2 else Check.Field.test F fp'.2 fp.2 := by
    rintro l e rfl
    have := hA.2.1
    rcases hb : b.first with _ | ⟨pt, pair⟩
    · rw [hb] at this; exact absurd ht this
    · rw [hb] at this; exact ⟨_, rfl, this.2⟩
  refine ⟨fp, ?_⟩
  simp only [exists_and_left]
  refine ⟨h₁, ?_⟩
  obtain ⟨first, halves, coin, level, fin⟩ := b
  cases level <;> cases fin <;> dsimp only at h <;>
    repeat (first | exact key _ _ (ran_pure.1 h) | obtain ⟨_, -, h⟩ := ran_bind.1 h)

/-- What a signer's sending does to its state. -/
theorem ran_send {r : Body F × RunState F M} (h : Ran (Holds T) (I.send P st) r) :
    r.2 = { st with mine := st.mine ++ [r.1] } ∧ Ran (Holds T) (I.nextBody P st) r.1 := by
  unfold Inputs.send at h
  obtain ⟨b, h₁, h⟩ := ran_bind.1 h
  rw [ran_pure.1 h]
  exact ⟨rfl, h₁⟩

/-- What a signer's taking of a body does to its state: its part stays, it adds the body only if it accepts it, and it adds
at most its next body. -/
theorem ran_take {b : Body F} {r : Option (Option (Body F) × Bool) × RunState F M} (h : Ran (Holds T) (I.take P st b) r) :
    r.2.part = st.part ∧
    (r.2.theirs = st.theirs ∨ r.2.theirs = st.theirs ++ [b] ∧ ∃ A : Prop, Ran (Holds T) (I.accepts P st b) A ∧ A) ∧
    (r.2.mine = st.mine ∨ ∃ b' st', r.2.mine = st.mine ++ [b'] ∧ st'.mine = st.mine ∧
      Ran (Holds T) (I.nextBody P st') b') := by
  unfold Inputs.take at h
  obtain ⟨A, hA, h⟩ := ran_bind.1 h
  dsimp only at h
  split_ifs at h with h₁ h₂
  · obtain rfl := ran_pure.1 h; exact ⟨rfl, .inr ⟨rfl, A, hA, h₁⟩, .inl rfl⟩
  · obtain ⟨⟨out, st'⟩, h₃, h⟩ := ran_bind.1 h
    obtain ⟨e, h₄⟩ := ran_send _ _ _ h₃
    dsimp only at h e h₄
    split_ifs at h
    · obtain rfl := ran_pure.1 h; exact ⟨rfl, .inr ⟨rfl, A, hA, h₁⟩, .inl rfl⟩
    · obtain rfl := ran_pure.1 h
      refine ⟨(congrArg RunState.part e :), .inr ⟨(congrArg RunState.theirs e :), A, hA, h₁⟩,
        .inr ⟨out, { st with theirs := st.theirs ++ [b] }, (congrArg RunState.mine e :), rfl, h₄⟩⟩
  · obtain rfl := ran_pure.1 h; exact ⟨rfl, .inl rfl, .inl rfl⟩

/-- The coins of the dealer's proof are the answers at the six points of a trace with these digests. -/
theorem ran_dealerCoins {gs : Fin 6 → B64} {r : (ℕ → F.E) × (Fin 5 → F.E)} (h : Ran (Holds T) (I.dealerCoins gs) r)
    (rq : Request) (d : Dealt) (lv : Fin 5 → LevelVals F) :
    ∃ w : Weights F, r.1 = Check.weights w ∧ ∀ j ≤ 5, let t : Trace F := ⟨rq, I.sid, d, lv, gs, w, r.2⟩
      ∃ a, T (.coin t.s (t.gsTo j) (t.csTo j)) = some a ∧ t.Gets j a := by
  unfold Inputs.dealerCoins at h
  simp only [ran_bind, ran_pure] at h
  obtain ⟨a₀, h₀, _, ⟨a₁, h₁, rfl⟩, _, ⟨a₂, h₂, rfl⟩, _, ⟨a₃, h₃, rfl⟩, _, ⟨a₄, h₄, rfl⟩, _, ⟨a₅, h₅, rfl⟩, rfl⟩ := h
  refine ⟨a₀.1, rfl, fun j hj => ?_⟩
  intro t
  have e : List.ofFn t.pts = [a₁.2.1, a₂.2.1, a₃.2.1, a₄.2.1, a₅.2.1] := by simp [t, List.ofFn_succ]
  have g (k : Fin 5) (a : Weights F × F.Point) (ha : a.2.1 = t.pts k) : t.Gets (k.val + 1) a :=
    ⟨fun h => absurd h (by omega), fun k' hk => by rw [show k' = k from Fin.ext (by omega)]; exact ha⟩
  interval_cases j
  · exact ⟨a₀, by rw [t.gsTo_first, t.csTo_first]; exact ran_ask.1 h₀, fun _ => rfl, fun k hk => absurd hk (by omega)⟩
  · exact ⟨a₁, by rw [Trace.csTo, e]; exact ran_ask.1 h₁, g 0 _ rfl⟩
  · exact ⟨a₂, by rw [Trace.csTo, e]; exact ran_ask.1 h₂, g 1 _ rfl⟩
  · exact ⟨a₃, by rw [Trace.csTo, e]; exact ran_ask.1 h₃, g 2 _ rfl⟩
  · exact ⟨a₄, by rw [Trace.csTo, e]; exact ran_ask.1 h₄, g 3 _ rfl⟩
  · exact ⟨a₅, by rw [Trace.csTo, e]; exact ran_ask.1 h₅, g 4 _ rfl⟩

/-- The digests that the second signer computes are the answers at the digests of its dealt halves and levels. -/
theorem ran_digests {p : PartTwo F M} {gs : Fin 6 → B64} (h : Ran (Holds T) (I.digests (.inr p)) gs) :
    T (.digest (I.seedD I.sid).salt I.sid (.dealt p.1)) = some (gs 0) ∧
      ∀ i : Fin 5, T (.digest (I.seedD I.sid).salt I.sid (.level i (p.2.1 i))) = some (gs i.succ) := by
  unfold Inputs.digests at h
  simp only [ran_bind, ran_pure] at h
  obtain ⟨g₀, h₀, g₁, h₁, g₂, h₂, g₃, h₃, g₄, h₄, g₅, h₅, rfl⟩ := h
  refine ⟨ran_ask.1 h₀, fun i => ?_⟩
  fin_cases i
  exacts [ran_ask.1 h₁, ran_ask.1 h₂, ran_ask.1 h₃, ran_ask.1 h₄, ran_ask.1 h₅]
theorem noDraw_digests : NoDraw (I.digests P) := by
  rcases P with p | p
  · trivial
  · exact fun _ _ _ _ _ _ => trivial
theorem noDraw_dealerCoins (gs : Fin 6 → B64) : NoDraw (I.dealerCoins gs) := fun _ _ _ _ _ _ => trivial
end Exchange
end Nunatak.Engine.Slips.Dealer
