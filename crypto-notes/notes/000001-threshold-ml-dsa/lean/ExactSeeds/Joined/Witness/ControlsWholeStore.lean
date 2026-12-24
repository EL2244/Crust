import ExactSeeds.Joined.Statement.Keys
import ExactSeeds.Joined.Proof.GuessTools
/-! # Control: a key is stored at the pass

A party refuses an ask under a key that it has not stored. In play with many keys it stores a key only from a result that the engine
gave to it, right after its Verdict. For the whole game only the step at Verdict is covered. The public tests of key generation in this model read neither the seed nor `t`, so they alone do not keep the
coordinator from choosing the key. The specification has one test on the seed, for ExpandA. No claim here says that Verdict refuses false replies, which is part of the theorem on the engine. -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call)
open Proof.Guess (leaves_seq leaves_all leaves_any leaves_map leaves_mono)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Q τ : Type} {R : Q → Type}
  (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c)) (C : Finset G.H)
  (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog Q R (kid.J.Answers x × τ))

/-- **No ask before the store.** A party refuses each ask under a key that it has not stored, and the ask goes no further. Calls of the
oracles under such a key do go on. -/
theorem unstored_refused (m : S.Memory) (w : τ) (kid : S.Kid) (x : kid.J.Ask) (i : G.H) (party : x.party = some i)
    (none' : m.keys i kid = none) : host engine C below (.inr (.under kid (.inr x))) (m, w) = pure (none, m, w) :=
  if_neg fun k => by simp only [Memory.Takes, party, Option.elim_some] at k; exact k none'

/-- **What Verdict stores.** On each engine, also that of the whole game, the ask for Verdict on an open run calls Verdict and then the
result. With no result the keys stay. With a result, the keys change only at this party and at the name of this run with the seed
and `t` of the result. -/
theorem verdict_stores (m : S.Memory) (w : τ) (i : G.H) (n run : ℕ) (rid : S.E.Dg) (y : S.E.Ver)
    (open' : (m.runs i)[n]? = some (run, rid, true)) : ∃ k : Option S.E.Result → S.Answer × S.Memory × τ,
      host engine C below (.inr (.verdict i n y)) (m, w) = (engine (.verdict (S.holder i) run y) >>= fun _ =>
        (engine (.result (S.holder i) run) : Prog Q R (Option S.E.Result)) >>= fun a => pure (k a)) ∧
      (k none).2.1.keys = m.keys ∧ ∀ o j kid, (k (some o)).2.1.keys j kid ≠ m.keys j kid →
        j = i ∧ kid = (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0) := by
  let shut : S.Memory := { m with runs := update m.runs i ((m.runs i).modify n fun y => (y.1, y.2.1, false)) }
  refine ⟨fun a => a.elim (.stopped, shut, w) fun o => (.done, { shut with keys := update m.keys i (update (m.keys i)
    (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0) (some (S.spread fun s x => (o.held s x).elim 0 (·.point)))) }, w),
    ?_, rfl, fun o j kid (h : update m.keys i _ j kid ≠ _) => ?_⟩
  · simp only [host, open']
    exact congrArg _ (funext fun _ => congrArg _ (funext fun a => by cases a <;> rfl))
  · by_cases hj : j = i
    · subst hj
      rw [update_self] at h
      exact ⟨rfl, by_contra fun k => h (update_of_ne k _ _)⟩
    · exact (h (congrFun (update_of_ne hj _ _) kid)).elim

namespace Stored
variable (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog S.E.Call (Call.Ans S.E) (kid.J.Answers x × τ))
/-- The holder and run of the last call if it was a Verdict, and the results that came right after a Verdict on the same run. -/
abbrev Log (S : Suite Γ G) := Option (S.E.H × ℕ) × List (S.E.H × S.E.Result)
/-- Passes each call on, and keeps this log. -/
def logs : (c : S.E.Call) → Log S → Prog S.E.Call (Call.Ans S.E) (Call.Ans S.E c × Log S)
  | .verdict j n y, L => .ask (.verdict j n y) fun a => .ret (a, some (j, n), L.2)
  | .result j n, L => .ask (.result j n) fun a => .ret (a, none, (if L.1 = some (j, n) then a.toList.map (j, ·) else []) ++ L.2)
  | c, L => .ask c fun a => .ret (a, none, L.2)
/-- Each stored key has the seed, `t` and points of a result in the log for the party that stores it. -/
def From (m : S.Memory) (L : Log S) : Prop := ∀ i kid w, m.keys i kid = some w → ∃ o, (S.holder i, o) ∈ L.2 ∧
  kid.2 = ((S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0) ∧ w = S.spread fun s x => (o.held s x).elim 0 (·.point)
theorem grows {α : Type} {P : α → Prop} {p : Prog S.E.Call (Call.Ans S.E) α} (h : Leaves P p) (L : Log S) :
    Leaves (fun r => P r.1 ∧ L.2 ⊆ r.2.2) (p.serve logs L) := by
  induction p generalizing L with
  | ret a => exact ⟨h, List.Subset.refl _⟩
  | draw l f ih => exact fun b => ih b (h b) L
  | ask x f ih =>
    cases x
    case result j n => exact fun a => leaves_mono (ih a (h a) _) fun r e => ⟨e.1, fun o k => e.2 (List.mem_append_right _ k)⟩
    case verdict j n y => exact fun a => ih a (h a) (some (j, n), L.2)
    all_goals exact fun a => ih a (h a) (none, L.2)
theorem seq {α β : Type} (p : Prog S.E.Call (Call.Ans S.E) α) (f : α → Prog S.E.Call (Call.Ans S.E) β) (L : Log S) {P}
    (h : Leaves (fun r => Leaves P ((f r.1).serve logs r.2)) (p.serve logs L)) : Leaves P ((p >>= f).serve logs L) := by
  induction p generalizing L with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b L (h b)
  | ask x k ih => cases x <;> exact fun a => ih a _ (h a)
theorem step (c : S.Calls) (m : S.Memory) (w : τ) (L : Log S) (h : From m L) :
    Leaves (fun r => From r.1.2.1 r.2) ((host call C below c (m, w)).serve logs L) := by
  have keep {β : Type} {p : Prog S.E.Call (Call.Ans S.E) (β × S.Memory × τ)} (k : Leaves (fun r => r.2.1.keys = m.keys) p) :
      Leaves (fun r => From r.1.2.1 r.2) (p.serve logs L) :=
    leaves_mono (grows k L) fun r e i kid v held => (h i kid v (e.1 ▸ held)).imp fun _ q => ⟨e.2 q.1, q.2⟩
  rcases c with z | ask
  · exact keep (leaves_map (leaves_all (fun _ => rfl) _))
  cases ask with
  | fix t => exact keep (leaves_map (leaves_all (fun _ => rfl) _))
  | draw i => exact keep (leaves_map (leaves_all (fun a => by cases a <;> rfl) _))
  | start i x => exact keep (leaves_map (leaves_all (fun a => by rcases a with _ | ⟨_, _⟩ <;> rfl) _))
  | join i n y | round i n y =>
    refine keep ?_
    simp only [host]
    split
    · exact leaves_map (leaves_all (fun a => by cases a <;> rfl) _)
    · exact rfl
  | verdict i n y =>
    simp only [host]
    split
    · rename_i run rid _
      intro _ a
      rcases a with _ | o
      · exact fun j kid v held => (h j kid v held).imp fun _ q => ⟨List.mem_append_right _ q.1, q.2⟩
      · intro j kid v (held : update m.keys i _ j kid = _)
        have old (e : m.keys j kid = some v) {l} : ∃ o, (S.holder j, o) ∈ l ++ L.2 ∧ _ :=
          (h j kid v e).imp fun _ q => ⟨List.mem_append_right _ q.1, q.2⟩
        by_cases hj : j = i
        · subst hj
          rw [update_self] at held
          by_cases k : kid = (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)
          · subst k
            rw [update_self] at held
            exact ⟨o, List.mem_append_left _ (by simp), rfl, (Option.some.inj held).symm⟩
          · exact old ((update_of_ne k _ _).symm.trans held)
        · exact old ((congrFun (update_of_ne hj _ _) kid).symm.trans held)
    · exact h
  | under kid x =>
    refine keep ?_
    simp only [host]
    split
    · exact leaves_map (leaves_all (fun _ => rfl) _)
    · exact rfl
end Stored
open Stored in
/-- **A key comes from a result.** In play on the calls of the engine, as in `Suite.play`, and on all answers, each stored key has the seed, `t`
and points of a result that the engine gave to this party right after its Verdict on the same run. -/
theorem stored_from_result
    (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog S.E.Call (Call.Ans S.E) (kid.J.Answers x × τ))
    (B : S.Forger) (w : τ) : Leaves (fun r => From r.1.2.1 r.2)
      ((B.serve (host call C below) (⟨0, fun _ => [], fun _ _ => none⟩, w)).serve logs (none, [])) := by
  have run (B : S.Forger) : ∀ (s : S.Memory × τ) L, From s.1 L →
      Leaves (fun r => From r.1.2.1 r.2) ((B.serve (host call C below) s).serve logs L) := by
    induction B with
    | ret a => exact fun _ _ h => h
    | draw p k ih => exact fun s L h b => ih b s L h
    | ask x k ih => exact fun s L h => seq _ _ L (leaves_mono (Stored.step C below x s.1 s.2 L h) fun r e => ih r.1.1 r.1.2 r.2 e)
  exact run B _ _ fun _ _ _ k => by cases k

/-- A variant: at each store, all parties get all keys. -/
def loose (x : S.Calls) (s : S.Memory × τ) : Prog Q R (S.Answers x × S.Memory × τ) :=
  (fun r => if r.2.1.keys = s.1.keys then r else (r.1, { r.2.1 with keys := fun _ _ => some 0 }, r.2.2)) <$> host engine C below x s
open Stored in
/-- **This claim fails for the variant,** among two or more holders. -/
theorem loose_fails
    (below : (kid : S.Kid) → (G.H → G.Wires) → (x : kid.J.Calls) → τ → Prog S.E.Call (Call.Ans S.E) (kid.J.Answers x × τ))
    {i j : G.H} (ne : j ≠ i) (x : S.E.Name) (w : τ) : ∃ B : S.Caller Unit, ¬ Leaves (fun r => From r.1.2.1 r.2)
      ((B.serve (loose call C below) (⟨0, fun _ => [], fun _ _ => none⟩, w)).serve logs (none, [])) := by
  refine ⟨.ask (.inr (.start i x)) fun _ => .ask (.inr (.verdict i 0 0)) fun _ => .ret (), fun h => ?_⟩
  let rid : S.E.Dg := Classical.arbitrary _
  let o : S.E.Result := ⟨rid, fun _ => 0, fun _ _ => none⟩
  let m : S.Memory := ⟨0, update (fun _ => []) i [(0, rid, true)], fun _ _ => none⟩
  have one : Leaves (fun r => From r.1.2.1 r.2) (((loose call C below (.inr (.verdict i 0 0)) (m, w)).bind fun r =>
      .ret ((), r.2)).serve logs (none, [])) := by
    have := h (some (rid, 0))
    dsimp only [Prog.bind, Function.comp] at this
    rw [if_pos rfl] at this
    exact this
  simp only [loose, host, m, update_self, List.getElem?_cons_zero] at one
  have two := one () (some o)
  dsimp only [Prog.bind, Prog.serve, bind, pure, Functor.map, Function.comp] at two
  rw [if_neg fun e => by simpa using congrFun (congrFun e i) (rid, (S.K.decode o.shown).rho, (S.K.decode o.shown).t.getD 0)] at two
  obtain ⟨o', k, -⟩ := two j (rid, 0, 0) 0 rfl
  simp [ne] at k

/-- The replies `e` with the bits of the seed from `e'`, and with `t` replaced. -/
def withKey (e e' : S.E.Replies) (t : Vec 6 Fq) : S.E.Replies
  | .seed i k => e' (.seed i k)
  | .image k => S.K.toQ (t k)
  | p => e p
/-- **The public tests read neither the seed nor `t`.** Replies with any seed and any `t` pass the same public tests as `e`, and they name this seed
and this `t`. The other stops of a party (its own message, the reading of strings, ties and Verdict) are no part of this claim. -/
theorem tests_ignore_key (y : S.K.Order) (e e' : S.E.Replies) (t : Vec 6 Fq) :
    (∀ r, (Prep.Key.Design.program y).test r (withKey e e' t) ↔ (Prep.Key.Design.program y).test r e) ∧
    (S.K.decode (withKey e e' t)).rho = (S.K.decode e').rho ∧ (S.K.decode (withKey e e' t)).t = some t :=
  ⟨fun _ => Iff.rfl, rfl, congrArg some (funext fun _ => S.K.toQ.symm_apply_apply _)⟩
end ExactSeeds.Joined.Witness
