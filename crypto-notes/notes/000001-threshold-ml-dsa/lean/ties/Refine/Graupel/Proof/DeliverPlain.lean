import Refine.Graupel.Proof.DeliverSpec
/-! # Programs with no draw, and rules for comparing the two coordinators -/
noncomputable section
namespace Refine.Graupel.Deliver
open Classical Finset Function Common Common.Threshold Rust _root_.Graupel _root_.Graupel.Control _root_.Graupel.Live

section
variable {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type}
/-- The program draws nothing. -/
def Plain : Prog Q R α → Prop
  | .ret _ => True
  | .draw .. => False
  | .ask _ k => ∀ r, Plain (k r)
theorem Plain.sure {p : Prog Q R α} (h : Plain p) (g : (x : Q) → R x) : Sure g p (· = value g 0 p) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem Plain.eq {p : Prog Q R α} (h : Plain p) {g : (x : Q) → R x} {v} (h' : Sure g p (· = v)) : value g 0 p = v := by
  obtain ⟨_, ⟨rfl, e⟩, -⟩ := ((h.sure g).and h').may.exists
  exact e
theorem plain_pure (a : α) : Plain (pure a : Prog Q R α) := trivial
theorem plain_call (x : Q) : Plain (call x : Prog Q R (R x)) := fun _ => trivial
theorem Plain.bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Plain p) (h' : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem Plain.map {p : Prog Q R α} (f : α → β) (h : Plain p) : Plain (f <$> p) := h.bind fun _ => trivial
theorem plain_each : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Plain (f i)) → Plain (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, h => (h 0).bind fun _ => (plain_each fun i => h i.succ).bind fun _ => trivial
theorem plain_mapM {f : α → Prog Q R β} (h : ∀ a, Plain (f a)) : ∀ l : List α, Plain (l.mapM f)
  | [] => trivial
  | a :: l => by rw [List.mapM_cons]; exact (h a).bind fun _ => (plain_mapM h l).bind fun _ => trivial
end

variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {O : Table'} {t : Task} {msg : Bytes}
theorem answers_eq (keys : Party → Key) : Control.answers F O keys = Refine.Graupel.answers O F keys := by
  funext x; cases x <;> rfl
theorem plain_unmask (r : ByParty Output) (j a) : Plain (unmask (E := E) r j a) := by
  unfold unmask
  cases (openersIn (r j)).2.1 a
  exacts [trivial, (plain_call _).map _]
theorem plain_pick (A μ w) : Plain (pickOffset (E := E) A μ w) := by
  unfold pickOffset
  with_reducible refine Plain.bind (plain_each fun _ => ?_) fun _ => Plain.bind (plain_each fun _ => Plain.map _ ?_) fun _ => plain_pure _
  exacts [plain_call _, plain_call _]
theorem plain_combine (pk S rid a y shares) : Plain (combine pk S rid a y shares) :=
  (plain_each fun j => by split; exacts [plain_call _, trivial]).bind fun _ => trivial
theorem plain_accepts (pk : PK) (s : Sig) : Plain (accepts (fun x => call (Oracle.H x)) 55 pk msg s : Prog Oracle Oracle.Ans Prop) :=
  fun _ _ _ _ => trivial
/-- The offset of the model is the pick of the specification. -/
theorem offsetOf_eq (F : Primitives E) (A μ w) : offsetOf O A μ w = (Refine.Graupel.chosen O A μ w).map (picked O A μ w) := by
  rw [← Match.value_pick (F := F) (fun _ => 0), ← answers_eq]
  with_reducible exact (Plain.eq (plain_pick A μ w) (sure_offset A μ w)).symm

variable {α β : Type} {win : Goal (scheme F T N) α} {w : Conf F T N} {pk : PK}
/-- Calls of the oracles that surely give v. -/
theorem chance_asks {q : Prog Oracle Oracle.Ans β} {v} {k : β → Player F T N α} (h : Sure O q (· = v)) :
    chance F T N O win (asks F T N q >>= k) w ≤ chance F T N O win (k v) w := by
  rw [chance_bind]
  refine (fixed_mono (f' := fun _ => (k v).serve (model F T N).answer w >>= fun r => win r.1 r.2)
    (Sure.mono (plays_asks h w) ?_)).trans_eq ?_
  · rintro ⟨_, _⟩ ⟨rfl, rfl⟩; exact le_rfl
  · rw [Common.Threshold.Witness.fixed_bind, PMF.bind_const]; rfl
/-- One round of both coordinators. After it the first has no chance left, or the test passes and the runs go on. -/
theorem chance_heard [Nonempty β] {run x} {P} {Q : ByParty Output → β → Prop} {k : ByParty Output → Player F T N α}
    {k' : β → Player F T N (List Bytes)} (h : Plays O (Control.round F T N run x t.signers.toList) w P)
    (h' : ∀ r, P r → chance F T N O win (k r.1) r.2 = 0 ∨ (∃ y, Q r.1 y) ∧ ∀ y, Q r.1 y →
      chance F T N O win (k r.1) r.2 ≤ chance F T N O (listWin F T N O msg pk) (k' y) r.2) :
    chance F T N O win (Control.round F T N run x t.signers.toList >>= k) w ≤
      chance F T N O (listWin F T N O msg pk) (heard F T N t run x Q k') w := by
  refine chance_both h fun r u => ?_
  rcases h' r u with e | ⟨e, e'⟩
  · rw [e]; exact zero_le
  · rw [if_pos e]; exact e' _ (pick_spec e)
theorem listed_of {f : Party → Output} {r : ByParty Output} (yes : ∀ j ∈ t.signers, r j = some (f j))
    (no : ∀ j ∉ t.signers, r j = none) : r = listed t f := funext fun j => by
  unfold listed; split
  exacts [yes j ‹_›, no j ‹_›]
theorem listed_in {γ : Type} (f : Party → γ) {j} (h : j ∈ t.signers) : listed t f j = some (f j) := if_pos h
theorem listed_out {γ : Type} (f : Party → γ) {j} (h : j ∉ t.signers) : listed t f j = none := if_neg h
/-- What Stocks asks of V. -/
def Encodes (O : Table') (pk : PK) (msg : Bytes) (V : Bytes → Bytes → Seed → Vec 5 ℤ → Vec 6 (ZMod 16) → Option Bytes) : Prop :=
  ∀ (ct : Seed) w₁ z, let c := sampleInBall (O (.H (List.ofFn ct))); let s := candidate pk (ct, c) w₁ z
  Valid O pk msg s → (fun i => useHint (s.h i) ((pk.A.app z - scale c fun i => ((pk.t1 i).val * 2 ^ 13 : Fq)) i)) = w₁ →
  #{k | c k ≠ 0} = 49 → V pk.encode (take 64 (O (.H (take 64 (O (.H pk.encode)) ++ msg)))) ct (centred z) w₁ =
    some (Fips204.encodeSig s)
theorem picked_ball (O : Table') (A μ w j) :
    (picked O A μ w j).2.2 = sampleInBall (O (.H (List.ofFn (picked O A μ w j).2.1))) := by
  unfold picked
  dsimp only
  rw [ofFn_fix _ _ (by rw [take, List.length_take, List.length_ofFn]; rfl)]
attribute [local irreducible] picked response sampleInBall in
/-- The goal on picks and candidates, and on the encoded list. -/
theorem chance_list {V} (hV : Encodes O pk msg V) (rid live z) :
    chance F T N O (strong F T N O msg pk) (pure (fun a => Option.map
      (fun p => (p.1, picked O pk.A (digestOf O pk msg) p.1 p.2)) (live a), candidates O t msg pk rid live z)) w ≤
    chance F T N O (listWin F T N O msg pk) (pure (entries (encoded O t msg V pk rid live z))) w := by
  by_cases h : Strong O msg pk (fun a => Option.map
      (fun p => (p.1, picked O pk.A (digestOf O pk msg) p.1 p.2)) (live a), candidates O t msg pk rid live z)
  · refine (PMF.coe_le_one ..).trans_eq (fixed_one ?_).symm
    show Accepted O pk msg _
    obtain ⟨a, y, s, e1, e2, valid, back, full⟩ := h
    obtain ⟨p, ep, rfl⟩ := Option.map_eq_some_iff.1 e1
    have e3 : s = candidate pk (picked O pk.A (digestOf O pk msg) p.1 p.2).2
        (roundedHigh (offsetPoint pk.A p.1 (picked O pk.A (digestOf O pk msg) p.1 p.2).1))
        (response O t rid a (picked O pk.A (digestOf O pk msg) p.1 p.2).1 fun j => (z j a).getD 0) := by
      simp only [candidates, ep, Option.map_some, Option.some.injEq] at e2
      exact e2.symm
    refine ⟨s, List.mem_filterMap.2 ⟨a, List.mem_finRange a, ?_⟩, valid⟩
    have ball := picked_ball O pk.A (digestOf O pk msg) p.1 p.2
    simp only [encoded, ep, Option.bind_some]
    dsimp only at back full
    generalize picked O pk.A (digestOf O pk msg) p.1 p.2 = y at ball e3 back full ⊢
    obtain ⟨k, ct, c⟩ := y
    dsimp only at ball e3 back full ⊢
    generalize (response O t rid a k fun j => (z j a).getD 0) = u at e3 ⊢
    subst ball e3
    have := hV ct (roundedHigh (offsetPoint pk.A p.1 k)) u
    unfold digestOf
    exact this valid back (by convert full)
  · exact (fixed_zero (show Sure O (pure _ : Prog Oracle Oracle.Ans Prop) Not from h)).trans_le zero_le
/-- The candidates that the model's coordinator forms from the replies to W3. -/
theorem sure_candidates (F : Primitives E) (pk : PK) (r : Live.Record) (z : Party → ByAttempt (LockShare × ResponseShare)) :
    Sure O (each 56 fun a => (r.picks a).elim (pure none) fun c => some <$> combine pk t.signers r.rid a c
      fun j => (responsesIn (listed t (fun j => Output.responseShares (z j)) j) a).getD 0)
    (· = fun a => (r.picks a).map fun p => candidate pk p.2.2
      (roundedHigh (offsetPoint pk.A p.1 p.2.1)) (response O t r.rid a p.2.1 fun j => (z j a).getD 0)) := by
  let g : Answers F 0 0 := fun
    | .oracle z => O z | .step j _ _ => some (.responseShares (z j), []) | .corrupt _ => none | .ideal _ x => x.elim
  have hs : Says t g 1 (.inr (.values r.values)) fun j => .responseShares (z j) := fun _ _ => rfl
  have e := Match.lasts (O := O) (g := g) (fun _ => rfl) (pk := pk) hs
  rw [lastRound, value_bind, Match.heard hs, Match.value_asks (O := O) fun _ => rfl] at e
  rw [← e]
  refine Plain.sure (plain_each fun a => ?_) O
  cases r.picks a
  exacts [trivial, (plain_combine ..).map _]
end Refine.Graupel.Deliver
