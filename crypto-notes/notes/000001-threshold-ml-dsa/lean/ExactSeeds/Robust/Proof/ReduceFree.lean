import ExactSeeds.Robust.Proof.Requests
import ExactSeeds.Proof.ReduceRun
/-! # The parties as a reader of the ledger

The parties take each value from the ledger after a call. This file ties the ledger to their bookkeeping. The ledger reads the number of
holders, the number of corrupt holders, the slots and the rule on kept parts, and no other field of a profile. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Reduce
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn Sim simValues)
open ExactSeeds.Proof.Reduce
open scoped ENNReal

/-- The profile of the robust form over the data of a game, with the messages that it admits. -/
abbrev prof (X : Ctx) (ad : Bytes → Prop) : Profile := ⟨X.Γ.N, X.Γ.f, X.Γ.σ, X.Γ.carry, ad⟩
/-- `c t₀` from a request and its first reply. -/
abbrev hints (X : Ctx) (ad : Bytes → Prop) := hintOf (Γ := prof X ad) X.H X.pk
variable {X : Ctx} {ad : Bytes → Prop} (C : Finset (Fin (prof X ad).N)) (cap : ℕ)
/-- The state after party `i` has taken the reply `y` in its run `n`. -/
def afterReply {τ : Type} (st : State (prof X ad) τ) (i : Fin (prof X ad).N) (n : ℕ) (r : Request (prof X ad)) (v : List Reply)
    (y : Reply) : State (prof X ad) τ := put st i (replyAt (st.party i) n r (hints X ad r (v ++ [y]).head?) v y)
/-- The functionalities and the honest parties, as a reader. Low shows all places. -/
def freeHost (x : Empty ⊕ Ask (prof X ad) X.ρ) (st : State (prof X ad) (Ledger X)) :
    Reader X (Two (fun _ => Unit) (fun _ => Answer X.ρ) x × State (prof X ad) (Ledger X)) :=
  host (prof X ad) X.ρ C cap (fun y => y.elim) (fun x => pure (X.H x)) X.pk (freeValues univ) x st
/-- The same state with other values. -/
def withValues {Γ : Profile} {τ τ' : Type} (st : State Γ τ) (t : τ') : State Γ τ' := { st with values := t }

/-- The ledger agrees with the bookkeeping. -/
structure Link (st : State (prof X ad) (Ledger X)) : Prop where
  batch : ∀ b r, st.values.req b = some r ↔ Going st b ∧ reqOf st b = some r
  spoils : ∀ b, st.values.spoils b ≠ none → Spoiled st b
  used : ∀ b, st.values.used b → Passed st b
  owner : st.values.owner = st.owner
  settled : ∀ a, (st.values.settled a).map Prod.fst = st.settled a
  errors : ∀ a side, st.errors a side = (st.values.shift a side).map (·.2.1)
  shift : ∀ x side c δ y, st.values.shift x side = some (c, δ, y) → ∃ r w, ∃ a : ℕ, 2 * X.Γ.f + 1 ≤ #r.O ∧
    Sent C st r [.tops w] ∧ r.attempts[a]? = some x ∧ c = (X.chal r.msg (w a)).2
  mark : ∀ x side w c y φ, st.values.mark x side = some (w, c, y, φ) → ∃ r v, ∃ a : ℕ, 2 * X.Γ.f + 1 ≤ #r.O ∧
    Sent C st r v ∧ r.attempts[a]? = some x ∧ w = topsIn v a ∧ MarkOn v a y side
  seenShift : ∀ r v a y, (r, v, a, .shifts y) ∈ st.seen →
    ∃ x c δ, r.attempts[a]? = some x ∧ st.values.shift x (v.length == 3) = some (c, δ, y)
  seenMark : ∀ r v a y, (r, v, a, .marks y) ∈ st.seen →
    ∃ x w c s, r.attempts[a]? = some x ∧ st.values.mark x (v.length == 4) = some (w, c, s, y)
  seenLow : ∀ r v a y x, (r, v, a, .residues y) ∈ st.seen → r.attempts[a]? = some x →
    (∀ g, stepAt (hints X ad) r v = .low a g → ∃ m, st.values.whole x = some (y, m)) ∧
      ∀ g D, stepAt (hints X ad) r v = .band a g D → ∃ V, st.values.whole x = some (V, y)
  low : ∀ x y, st.values.low x = some y → ∃ r v a g, Holds C st r v ∧ stepAt (hints X ad) r v = .low a g ∧
    r.attempts[a]? = some x ∧ r.gates[g]? = some y
  signed : ∀ a m w, st.values.settled a = some (m, w) → m ∈ st.signed
  given : ∀ a z, st.values.response a = some z → ∃ m w, st.values.settled a = some (m, w) ∧
    (m, assemble X.a.2 X.pk.2 w (X.chal m w).1 (X.chal m w).2 z) ∈ st.given

variable {C}
section Grow
variable {τ τ' : Type} {st : State (prof X ad) τ} {st' : State (prof X ad) τ'} (g : ∀ j r v, HasSent st j r v → HasSent st' j r v)
include g
theorem sent_grow {r v} (h : Sent C st r v) : Sent C st' r v := fun j hj hc => g j r v (h j hj hc)
theorem holds_grow {r v} (h : Holds C st r v) : Holds C st' r v := h.imp fun j h => ⟨h.1, g j r v h.2⟩
end Grow
theorem sent_prefix {τ : Type} {st : State (prof X ad) τ} {r u v} (h : Sent C st r v) (p : u <+: v) : Sent C st r u :=
  fun j hj hc => (h j hj hc).imp fun _ h => ⟨h.1, h.2.1, p.trans h.2.2⟩
theorem holds_prefix {τ : Type} {st : State (prof X ad) τ} {r u v} (h : Holds C st r v) (p : u <+: v) : Holds C st r u :=
  h.imp fun _ h => ⟨h.1, h.2.imp fun _ h => ⟨h.1, h.2.1, p.trans h.2.2⟩⟩
theorem Link.start : Link C (State.start (Ledger.empty X)) := by
  constructor <;> simp [State.start, Ledger.empty, Ledger.req, Going, reqOf]
/-- A step that makes no call and shows nothing keeps the link. -/
theorem Link.frame {st st' : State (prof X ad) (Ledger X)} (h : Link C st)
    (g : ∀ j r v, HasSent st j r v → HasSent st' j r v) (hv : st'.values = st.values)
    (hb : ∀ b r, Going st' b ∧ reqOf st' b = some r ↔ Going st b ∧ reqOf st b = some r)
    (hs : ∀ b, Spoiled st b → Spoiled st' b) (hp : ∀ b, Passed st b → Passed st' b) (ho : st'.owner = st.owner)
    (h1 : st'.settled = st.settled) (h2 : st'.errors = st.errors) (h3 : st'.seen = st.seen) (h4 : st'.signed = st.signed)
    (h5 : st'.given = st.given) : Link C st' where
  batch b r := by rw [hv, hb]; exact h.batch b r
  spoils b := by rw [hv]; exact fun e => hs b (h.spoils b e)
  used b := by rw [hv]; exact fun e => hp b (h.used b e)
  owner := by rw [hv, ho]; exact h.owner
  settled := by rw [hv, h1]; exact h.settled
  errors := by rw [hv, h2]; exact h.errors
  shift x side c δ y e := by
    rw [hv] at e; obtain ⟨r, w, a, h1, h2, h3⟩ := h.shift x side c δ y e; exact ⟨r, w, a, h1, sent_grow g h2, h3⟩
  mark x side w c y φ e := by
    rw [hv] at e; obtain ⟨r, v, a, h1, h2, h3⟩ := h.mark x side w c y φ e; exact ⟨r, v, a, h1, sent_grow g h2, h3⟩
  seenShift := by rw [hv, h3]; exact h.seenShift
  seenMark := by rw [hv, h3]; exact h.seenMark
  seenLow := by rw [hv, h3]; exact h.seenLow
  low x y e := by
    rw [hv] at e; obtain ⟨r, v, a, k, h1, h2⟩ := h.low x y e; exact ⟨r, v, a, k, holds_grow g h1, h2⟩
  signed := by rw [hv, h4]; exact h.signed
  given := by rw [hv, h5]; exact h.given
/-- So does a step that changes the memory of one party only. -/
theorem Link.put {st : State (prof X ad) (Ledger X)} (h : Link C st) {i p}
    (g : ∀ j r v, HasSent st j r v → HasSent (put st i p) j r v) : Link C (put st i p) :=
  h.frame g rfl (fun _ _ => Iff.rfl) (fun _ h => h) (fun _ h => h) rfl rfl rfl rfl rfl rfl

/-! ## A reader that follows a program on values -/

section Tracks
variable {Q τ κ A β : Type} {R : Q → Type} (val : Values Q R X.Γ.N X.ρ τ) (g : (y : Q) → κ → PMF (R y × κ)) (C)
/-- The reader `p`, served from the values, gives the answer and the state of `p'`, and keeps the link. -/
def Tracks (p : Reader X (A × State (prof X ad) (Ledger X))) (p' : Prog Q R (A × State (prof X ad) τ)) (L : Ledger X) (t : τ × κ) : Prop :=
  (lawWith (guard (opOf val g)) p (L, t)).map (fun r => ((r.1.1, withValues r.1.2 r.2.2.1), r.2.2.2)) = lawWith g p' t.2 ∧
    ∀ r ∈ (lawWith (guard (opOf val g)) p (L, t)).support, r.1.2.values = r.2.1 ∧ Link C r.1.2
variable {val g C} {L : Ledger X} {t : τ × κ}
theorem tracks_pure {a : A} {st : State (prof X ad) (Ledger X)} (e : st.values = L) (h : Link C st) :
    Tracks C val g (pure (a, st)) (pure (a, withValues st t.1)) L t :=
  ⟨PMF.pure_map _ _, fun r hr => by rw [mem_lawWith_pure.1 hr]; exact ⟨e, h⟩⟩
theorem tracks_ite {c c' : Prop} {d : Decidable c} {d' : Decidable c'} (e : c' ↔ c)
    {p q : Reader X (A × State (prof X ad) (Ledger X))} {p' q' : Prog Q R (A × State (prof X ad) τ)}
    (h : c → Tracks C val g p p' L t) (h' : ¬ c → Tracks C val g q q' L t) :
    Tracks C val g (@ite _ c d p q) (@ite _ c' d' p' q') L t := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (e.2 hc)]; exact h hc
  · rw [if_neg hc, if_neg (mt e.1 hc)]; exact h' hc
/-- An admitted call. -/
theorem tracks_call (x : VCall X) (hx : L.Allowed x) (q : Prog Q R β) (j : β → x.Ans × τ) (hq : rawOp val x L t.1 = j <$> q)
    {k : Ledger X → Reader X (A × State (prof X ad) (Ledger X))} {k' : β → Prog Q R (A × State (prof X ad) τ)}
    (h : ∀ r ∈ (lawWith g q t.2).support,
      Tracks C val g (k (L.record x (j r.1).1)) (k' r.1) (L.record x (j r.1).1) ((j r.1).2, r.2)) :
    Tracks C val g (put' x >>= k) (q >>= k') L t := by
  have e : lawWith (guard (opOf val g)) (put' x >>= k) (L, t) = (lawWith g q t.2).bind fun r =>
      lawWith (guard (opOf val g)) (k (L.record x (j r.1).1)) (L.record x (j r.1).1, (j r.1).2, r.2) := by
    rw [lawWith_call_seq, ExactSeeds.Proof.Reduce.guard, if_pos hx]
    simp only [opOf, hq, lawWith_map, PMF.bind_map]
    rfl
  constructor
  · rw [e, lawWith_seq, PMF.map_bind]
    exact bind_congr_support _ fun r hr => (h r hr).1
  · rw [e]
    intro r hr
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (h u hu).2 r hr
/-- A call that repeats an earlier one. -/
theorem tracks_skip (x : VCall X) (hx : ¬ L.Allowed x) (q : Prog Q R β) (b : β) (hq : lawWith g q t.2 = .pure (b, t.2))
    {k : Ledger X → Reader X (A × State (prof X ad) (Ledger X))} {k' : β → Prog Q R (A × State (prof X ad) τ)}
    (h : Tracks C val g (k L) (k' b) L t) : Tracks C val g (put' x >>= k) (q >>= k') L t := by
  have e : lawWith (guard (opOf val g)) (put' x >>= k) (L, t) = lawWith (guard (opOf val g)) (k L) (L, t) := by
    rw [lawWith_call_seq, ExactSeeds.Proof.Reduce.guard, if_neg hx, PMF.pure_bind]
  unfold Tracks
  rw [e, lawWith_seq, hq, PMF.pure_bind]
  exact h
end Tracks
end ExactSeeds.Robust.Proof.Reduce
