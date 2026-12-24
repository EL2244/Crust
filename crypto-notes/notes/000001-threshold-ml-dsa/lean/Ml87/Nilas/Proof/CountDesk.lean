import Ml87.Nilas.Proof.CountPlan
-- A copy of `Nilas.Proof.CountDesk` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What a move does to run `u` on the desk -/
noncomputable section
namespace Nilas.Count
open Common Common.Hop ShortLived Classical Function Nilas.Plan Nilas.Steps
variable {P : Params} {I : SigScheme Bytes fun _ => Out} {u ℓ : ℕ} {a : Rho × Mat} {d d' d'' : Desk P I} {r r' r'' : Run I.PK P.b}

/-! ## The run and its slots -/
/-- The later record has the same counts, ledger and used-up nonces, and binds no further nonce. -/
structure Alike (r r' : Run I.PK P.b) : Prop where
  (count : r'.count = r.count) (answered : r'.answered = r.answered) (ledger : r'.ledger = r.ledger) (spent : r'.spent = r.spent)
  bound : ∀ n e', r'.nonces n = some e' → e'.bound ≠ none → ∃ e, r.nonces n = some e ∧ e.bound ≠ none
theorem Alike.refl (r : Run I.PK P.b) : Alike r r := ⟨rfl, rfl, rfl, rfl, fun _ e h b => ⟨e, h, b⟩⟩
theorem Alike.trans (h : Alike r r') (k : Alike r' r'') : Alike r r'' :=
  ⟨k.count.trans h.count, k.answered.trans h.answered, k.ledger.trans h.ledger, k.spent.trans h.spent, fun n e c b =>
    let ⟨e', c', b'⟩ := k.bound n e c b; h.bound n e' c' b'⟩
/-- The slots stay, and run `u` stays alike. -/
structure Still (u : ℕ) (d d' : Desk P I) : Prop where
  slots : d'.slots = d.slots
  empty : d.g.runs u = none → d'.g.runs u = none
  stays : ∀ r, d.g.runs u = some r → ∃ r', d'.g.runs u = some r' ∧ Alike r r'
theorem Still.of_runs (s : d'.slots = d.slots) (e : d'.g.runs u = d.g.runs u) : Still u d d' :=
  ⟨s, fun h => e.trans h, fun r h => ⟨r, e.trans h, .refl r⟩⟩
theorem Still.refl (d : Desk P I) : Still u d d := .of_runs rfl rfl
theorem Still.trans (h : Still u d d') (k : Still u d' d'') : Still u d d'' :=
  ⟨k.slots.trans h.slots, fun e => k.empty (h.empty e), fun r e =>
    let ⟨r', e', x⟩ := h.stays r e; let ⟨r'', e'', y⟩ := k.stays r' e'; ⟨r'', e'', x.trans y⟩⟩
theorem Still.put (hr : d.g.runs ℓ = some r) (x : ℓ = u → Alike r r') (s : d'.slots = d.slots)
    (e : d'.g.runs = update d.g.runs ℓ (some r')) : Still u d d' := by
  by_cases c : ℓ = u
  · subst c
    refine ⟨s, fun h => (nomatch hr.symm.trans h), fun q h => ?_⟩
    obtain rfl := Option.some.inj (hr.symm.trans h)
    exact ⟨r', by rw [e, update_self], x rfl⟩
  · exact .of_runs s (by rw [e, update_of_ne (Ne.symm c)])
theorem Still.keeps (h : Still u d d') : DeskKeeps u d d' := by
  unfold DeskKeeps
  cases e : d.g.runs u with
  | none => rw [h.empty e]; trivial
  | some r =>
    obtain ⟨r', e', x⟩ := h.stays r e
    rw [e']
    exact ⟨x.count.ge, x.answered, x.ledger, x.spent, fun n y c b =>
      let ⟨z, c', b'⟩ := x.bound n y c b; .inl ⟨z, c', b', congrFun h.slots n⟩⟩

/-! ## The parties' steps -/
theorem alike_open (S ds salt sum terms) (r : Run I.PK P.b) : Leaves (fun y => Alike r y.2) («open» P S ds salt sum terms r) := by
  unfold «open»
  exact leaves_ite (fun _ => .refl r) fun _ => leaves_ite (fun _ => .refl r) fun _ => leaves_ite (fun _ => .refl r) fun _ =>
    leaves_ite (fun _ => .refl r) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ =>
      ⟨rfl, rfl, rfl, rfl, fun _ e h b => ⟨e, h, b⟩⟩
theorem alike_finish (ops) (r : Run I.PK P.b) : Leaves (fun y => Alike r y.2) (finish P a ops r) := by
  unfold finish
  split
  · exact leaves_ite (fun _ => .refl r) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => .refl r) fun _ =>
      ⟨rfl, rfl, rfl, rfl, fun _ e h b => ⟨e, h, b⟩⟩
  · exact .refl r
/-- A Reveal refuses and leaves the run, or passes and binds nonce `n`. -/
theorem shape_reveal (n salt ds sum ctx M) (r : Run I.PK P.b) :
    Leaves (fun y => (∃ e, y = (.error e, r)) ∨ ∃ s o y' op cm β, r.opened = some o ∧
      y = (.ok s, { r with nonces := update r.nonces n (some ⟨y', op, cm, some β⟩), count := r.count + 1 }))
      (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  next o t e ho _ _ =>
    exact leaves_ite (fun _ => .inl ⟨_, rfl⟩) fun _ => leaves_ite (fun _ => .inl ⟨_, rfl⟩) fun _ =>
      leaves_ite (fun _ => .inl ⟨_, rfl⟩) fun _ => leaves_ite (fun _ => .inl ⟨_, rfl⟩) fun _ =>
      leaves_seq _ fun _ => leaves_seq _ fun _ => .inr ⟨_, o, _, _, _, _, ho, rfl⟩
  · exact .inl ⟨_, rfl⟩

/-! ## The desk's steps -/
theorem still_generic {x : Move P I} (h : Leaves (fun y => Still u d { d with g := y.2 }) (host P I a x d.g)) :
    Leaves (fun y => Still u d y.2) (generic P I a x d) := Leaves.map _ (Nilas.leaves_via h _)
theorem still_onRun {α : Type} {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
    (h : ℓ = u → ∀ r, Leaves (fun y => Alike r y.2) (f r)) :
    Leaves (fun y => Still u d { d with g := y.2 }) (onRun P I ℓ d.g f) := by
  refine (leaves_onRun (X := fun r y => ℓ = u → Alike r y.2) ℓ d.g fun r => ?_).mono fun y hy => ?_
  · by_cases c : ℓ = u
    · exact (h c r).mono fun _ k _ => k
    · exact Leaves.of_forall (fun _ k => absurd k c) _
  · rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
    · exact .refl d
    · exact .put e k rfl (by rw [e'])
theorem still_share (hr : d.g.runs ℓ = some r) (x : ℓ = u → Alike r r') (t) :
    Leaves (fun y => Still u d y.2) (showShare P I ℓ r' t d) :=
  leaves_seq _ fun op => Still.put (r' := { r' with op := op }) hr
    (fun c => (x c).trans ⟨rfl, rfl, rfl, rfl, fun _ e h b => ⟨e, h, b⟩⟩) rfl rfl
theorem still_nonce (hr : d.g.runs ℓ = some r) {k e} (he : r.nonces k = some e) (kid t) :
    Leaves (fun y => Still u d y.2) (showNonce P I ℓ r kid k e t d) :=
  leaves_seq _ fun op => Still.put (r' := { r with nonces := update r.nonces k (some { e with op := op }) }) hr
    (fun _ => ⟨rfl, rfl, rfl, rfl, fun n y h b => by
      by_cases c : n = k
      · subst c
        obtain rfl := Option.some.inj ((update_self n _ r.nonces).symm.trans h)
        exact ⟨e, he, b⟩
      · exact ⟨y, (update_of_ne c ..).symm.trans h, b⟩⟩) rfl rfl
theorem still_fold {β : Type} {f : Desk P I → β → Low P I (Desk P I)} (hf : ∀ d b, Leaves (Still u d) (f d b)) (l : List β)
    (d : Desk P I) : Leaves (Still u d) (l.foldlM f d) := by
  induction l generalizing d with
  | nil => exact .refl d
  | cons b l ih => exact Leaves.bind (hf d b) fun d' h => (ih d').mono fun _ k => h.trans k
theorem still_showRun (d : Desk P I) (ℓ : ℕ) : Leaves (Still u d) (showRun P I a d ℓ) := by
  unfold showRun
  split
  · exact .refl d
  next r hr =>
    split
    · exact Leaves.map _ (still_share hr (fun _ => .refl r) _)
    · refine still_fold (fun d k => ?_) _ d
      split
      next q hq =>
        split
        next e he => exact leaves_ite (fun _ => .refl d) fun _ => Leaves.map _ (still_nonce hq he _ _)
        · exact .refl d
      · exact .refl d

theorem keeps_offer (U p L i) (lt : ∀ r, d.g.runs u = some r → u < d.g.next) :
    Leaves (fun y => DeskKeeps u d y.2) (coreHost P I U u a (.offer p L i) d) := by
  have same : DeskKeeps u d d := (Still.refl d).keeps
  unfold coreHost; dsimp only; split
  · refine leaves_ite (fun _ => leaves_seq _ fun h => leaves_ite (fun _ => (Still.of_runs rfl rfl).keeps) fun _ => ?_) fun _ => same
    have fin (s : Pair) (v : Dig × Vec 8 Fq) (d' : Desk P I) (sl : d'.slots = d.slots) (e : d'.g.runs = update d.g.runs d.g.next
        (some ⟨p, L, h, i, s, 0, v.1, none, none, fun _ => none, 0, 0, 0, fun _ => 0, []⟩)) : DeskKeeps u d d' := by
      by_cases c : u = d.g.next
      · unfold DeskKeeps
        cases k : d.g.runs u with
        | none => rw [e, c, update_self]; exact ⟨rfl, rfl⟩
        | some r => exact absurd c (lt r k).ne
      · exact (Still.of_runs sl (by rw [e, update_of_ne c])).keeps
    exact leaves_ite (fun _ => leaves_seq _ fun s => leaves_seq _ fun v => fin s v _ rfl rfl)
      fun _ => leaves_seq _ fun s => leaves_seq _ fun v => fin s v _ rfl rfl
  · exact same
theorem still_open (U S ds salt sum terms) :
    Leaves (fun y => Still u d y.2) (coreHost P I U u a (.open ℓ S ds salt sum terms) d) := by
  unfold coreHost; dsimp only; split
  next r hr =>
    refine leaves_ite (fun _ => .refl d) fun _ => Leaves.bind (Nilas.leaves_via (alike_open S ds salt sum terms r) _) fun y k => ?_
    split
    · exact leaves_ite (fun _ => leaves_seq _ fun t => Leaves.map _ (still_share hr (fun _ => k) t)) fun _ =>
        leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t => Leaves.map _ (still_share hr (fun _ => k) t)
    · exact .put hr (fun _ => k) rfl rfl
  · exact .refl d
theorem still_commit (U) : Leaves (fun y => Still u d y.2) (coreHost P I U u a (.commit ℓ) d) := by
  unfold coreHost; dsimp only; split
  next r hr =>
    refine leaves_ite (fun _ => .refl d) fun _ => ?_
    have fin (y : Pair) (cm : Dig) : Alike r { r with nonces := update r.nonces r.made (some ⟨y, 0, cm, none⟩), made := r.made + 1 } :=
      ⟨rfl, rfl, rfl, rfl, fun n e h b => by
        by_cases c : n = r.made
        · subst c
          obtain rfl := Option.some.inj ((update_self r.made _ r.nonces).symm.trans h)
          exact absurd rfl b
        · exact ⟨e, (update_of_ne c ..).symm.trans h, b⟩⟩
    split
    · exact leaves_ite (fun _ => leaves_ite
        (fun _ => leaves_seq _ fun y => leaves_seq _ fun v => .put hr (fun _ => fin y v.1) rfl rfl)
        fun _ => leaves_seq _ fun y => leaves_seq _ fun v => .put hr (fun _ => fin y v.1) rfl rfl) fun _ => .refl d
    · exact .refl d
  · exact .refl d
theorem keeps_reveal' (U n salt ds sum ctx M) :
    Leaves (fun y => DeskKeeps u d y.2) (coreHost P I U u a (.reveal ℓ n salt ds sum ctx M) d) := by
  have same : DeskKeeps u d d := (Still.refl d).keeps
  unfold coreHost; dsimp only; split
  next r hr =>
    refine leaves_ite (fun _ => same) fun _ => Leaves.bind (Nilas.leaves_via (shape_reveal n salt ds sum ctx M r) _) fun y k => ?_
    rcases k with ⟨e, rfl⟩ | ⟨s, o, y', op, cm, β, ho, rfl⟩
    · exact (Still.put (d' := d.put ℓ r) hr (fun _ => .refl r) rfl rfl).keeps
    simp only [ho, update_self]
    have fin (q : Run I.PK P.b) (d' : Desk P I) (e : d'.g.runs = update d.g.runs ℓ (some q)) (h1 : q.count = r.count + 1) (h2 : q.answered = r.answered)
        (h3 : q.ledger = r.ledger) (h4 : q.spent = r.spent) (h5 : ∀ k, k ≠ n → q.nonces k = r.nonces k)
        (sl : d'.slots = if ℓ = u then update d.slots n r.count else d.slots) : DeskKeeps u d d' := by
      by_cases c : ℓ = u
      · subst c
        unfold DeskKeeps
        rw [hr, e, update_self]
        rw [if_pos rfl] at sl
        refine ⟨by omega, h2, h3, h4, fun k z hz b => ?_⟩
        by_cases c : k = n
        · exact .inr (by rw [sl, c, update_self])
        · exact .inl ⟨z, (h5 k c).symm.trans hz, b, by rw [sl, update_of_ne c]⟩
      · exact (Still.of_runs (by rw [sl, if_neg c]) (by rw [e, update_of_ne (Ne.symm c)])).keeps
    have off (z z' : Option (Nonce P.b)) (k : ℕ) (c : k ≠ n) : update (update r.nonces n z) n z' k = r.nonces k := by
      rw [update_of_ne c, update_of_ne c]
    exact leaves_ite (fun _ => leaves_seq _ fun t => Leaves.map _ (leaves_seq _ fun _ => fin _ _ rfl rfl rfl rfl rfl (off _ _) rfl))
      fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => leaves_seq _ fun t =>
        Leaves.map _ (leaves_seq _ fun _ => fin _ _ rfl rfl rfl rfl rfl (off _ _) rfl)
  · exact same

/-! ## No request for a response -/
section Quiet
variable {α β : Type}
theorem mute_via {Q : Type} {R : Q → Type} {f : (x : Q) → Low P I (R x)} (hf : ∀ x, (f x).Calls (asksAnswer P I) 0)
    (p : Prog Q R α) : (p.via f).Calls (asksAnswer P I) 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact Prog.Calls.bind (a := 0) (b := 0) (hf x) ih
theorem mute_bind {p : Low P I α} {f : α → Low P I β} (h : p.Calls (asksAnswer P I) 0) (k : ∀ x, (f x).Calls (asksAnswer P I) 0) :
    (p >>= f).Calls (asksAnswer P I) 0 := Prog.Calls.bind (a := 0) (b := 0) h k
theorem mute_priv (z : Priv I.PK P.b) : (priv P I z).Calls (asksAnswer P I) 0 := ⟨le_rfl, fun _ => trivial⟩
theorem mute_pure (x : α) : (pure x : Low P I α).Calls (asksAnswer P I) 0 := trivial
theorem mute_sample (p : PMF α) : (sample p : Low P I α).Calls (asksAnswer P I) 0 := Prog.Calls.sample _ _
theorem mute_ite {c : Prop} [Decidable c] {p q : Low P I α} (h : c → p.Calls (asksAnswer P I) 0)
    (h' : ¬ c → q.Calls (asksAnswer P I) 0) : (if c then p else q).Calls (asksAnswer P I) 0 := by
  split_ifs with e
  · exact h e
  · exact h' e
theorem mute_mapM {f : α → Low P I β} (hf : ∀ x, (f x).Calls (asksAnswer P I) 0) (l : List α) :
    (l.mapM f).Calls (asksAnswer P I) 0 := by
  induction l with
  | nil => trivial
  | cons x l ih => rw [List.mapM_cons]; exact mute_bind (hf x) fun _ => mute_bind ih fun _ => trivial
theorem mute_answerG (d : Desk P I) (x : Point I.PK P.b) : (answerG P I d x).Calls (asksAnswer P I) 0 := by
  cases x with
  | h y => exact ⟨le_rfl, fun _ => trivial⟩
  | share h i op =>
    unfold answerG; dsimp only; split
    · trivial
    · exact mute_bind (mute_priv _) fun _ => mute_bind (mute_priv _) fun _ => trivial
  | nonce h i op =>
    unfold answerG; dsimp only; split
    · trivial
    · exact mute_bind (mute_priv _) fun _ => mute_bind (mute_priv _) fun _ => trivial
  | _ => exact mute_priv _
theorem mute_generic (x : Move P I) (d : Desk P I) : (generic P I a x d).Calls (asksAnswer P I) 0 := by
  rw [generic_eq]; exact (mute_via (mute_answerG d) _).map
theorem mute_others (d : Desk P I) (h S ds g place) : (othersShare P I d h S ds g place).Calls (asksAnswer P I) 0 ∧
    (othersNonce P I d h S ds g place).Calls (asksAnswer P I) 0 := by
  constructor
  · refine mute_bind (mute_mapM (fun x => mute_ite (fun _ => mute_pure _) fun _ => Prog.Calls.map ?_) _) fun _ => mute_pure _
    cases d.sharePads (h, x.1) with
    | none => exact mute_priv _
    | some _ => trivial
  · refine mute_bind (mute_mapM (fun x => mute_ite (fun _ => mute_pure _) fun _ => Prog.Calls.map ?_) _) fun _ => mute_pure _
    cases d.noncePads (h, x.1) with
    | none => exact mute_priv _
    | some _ => trivial
theorem mute_coreHost (U : ℕ) {x : Move P I} (hx : ∀ n ops, x ≠ .answer u n ops) (d : Desk P I) :
    (coreHost P I U u a x d).Calls (asksAnswer P I) 0 := by
  cases x with
  | offer p L i =>
    unfold coreHost; dsimp only; split
    · exact mute_ite (fun _ => mute_bind (mute_priv _) fun _ => mute_ite (fun _ => trivial) fun _ => mute_ite
        (fun _ => mute_bind (mute_pure _) fun _ => mute_bind (mute_sample _) fun _ => trivial)
        fun _ => mute_bind (mute_sample _) fun _ => mute_bind (mute_sample _) fun _ => trivial) fun _ => trivial
    · trivial
  | «open» ℓ S ds salt sum τ =>
    unfold coreHost; dsimp only; split
    · refine mute_ite (fun _ => trivial) fun _ => mute_bind (mute_via (mute_answerG d) _) fun y => ?_
      split
      · exact mute_ite (fun _ => mute_bind (mute_pure _) fun _ => (calls_showShare _ _ _ _).map) fun _ =>
          mute_bind (mute_others ..).1 fun _ => mute_bind ⟨le_rfl, fun _ => trivial⟩ fun _ =>
            mute_bind (mute_pure _) fun _ => (calls_showShare _ _ _ _).map
      · trivial
    · trivial
  | commit ℓ =>
    unfold coreHost; dsimp only; split
    · refine mute_ite (fun _ => trivial) fun _ => ?_
      split
      · exact mute_ite (fun _ => mute_ite (fun _ => mute_bind (mute_pure _) fun _ => mute_bind (mute_sample _) fun _ => trivial)
          fun _ => mute_bind (mute_sample _) fun _ => mute_bind (mute_sample _) fun _ => trivial) fun _ => trivial
      · trivial
    · trivial
  | reveal ℓ n salt ds sum ctx M =>
    unfold coreHost; dsimp only; split
    · refine mute_ite (fun _ => trivial) fun _ => mute_bind (mute_via (mute_answerG d) _) fun y => ?_
      split
      · exact mute_ite (fun _ => mute_bind (mute_pure _) fun _ => (calls_showNonce _ _ _ _ _ _ _).map) fun _ =>
          mute_bind (mute_others ..).2 fun _ => mute_bind ⟨le_rfl, fun _ => trivial⟩ fun _ =>
            mute_bind (mute_pure _) fun _ => (calls_showNonce _ _ _ _ _ _ _).map
      · trivial
    · trivial
  | answer ℓ n ops =>
    unfold coreHost
    refine mute_bind (mute_generic _ d) fun y => ?_
    split
    · rw [if_pos fun c : ℓ = u => hx n ops (c ▸ rfl)]; trivial
    · trivial
  | corrupt p =>
    unfold coreHost
    exact mute_bind (calls_foldlM _ _ (fun d ℓ => calls_showRun a d ℓ) d) fun d' => mute_generic _ d'
  | _ => exact mute_generic _ d
end Quiet

theorem deskEffects : DeskEffects := by
  intro P I U u a x d hx lt
  refine ⟨?_, mute_coreHost U hx d⟩
  have up {α : Type} {p : Low P I (α × Desk P I)} (h : Leaves (fun y => Still u d y.2) p) :
      Leaves (fun y => DeskKeeps u d y.2) p := h.mono fun _ k => k.keeps
  cases x with
  | point x => exact up (still_generic (Leaves.map _ (Leaves.of_forall (fun _ => .refl d) _)))
  | offer p L i => exact keeps_offer U p L i lt
  | «open» ℓ S ds salt sum terms => exact up (still_open U S ds salt sum terms)
  | commit ℓ => exact up (still_commit U)
  | finish ℓ ops =>
    refine up (still_generic (x := .finish ℓ ops) (Leaves.bind (still_onRun (u := u) (d := d) (ℓ := ℓ) (f := finish P a ops)
      fun _ r => alike_finish ops r) fun y k => ?_))
    split
    · exact leaves_seq _ fun _ => k
    · exact k
  | reveal ℓ n salt ds sum ctx M => exact keeps_reveal' U n salt ds sum ctx M
  | answer ℓ n ops =>
    have ne : ℓ ≠ u := fun c => hx n ops (c ▸ rfl)
    unfold coreHost
    refine up (Leaves.bind (still_generic (x := .answer ℓ n ops) (still_onRun fun c => absurd c ne)) fun y k => ?_)
    split
    · rw [if_pos ne]; exact k
    · exact k
  | other p ctx M =>
    refine up (still_generic (x := .other p ctx M) ?_)
    simp only [host]; split
    · exact leaves_ite (fun _ => Leaves.map _ (Leaves.of_forall (fun _ => .refl d) _)) fun _ => .refl d
    · exact .refl d
  | corrupt p =>
    unfold coreHost
    refine up (Leaves.bind (still_fold (fun d ℓ => still_showRun d ℓ) _ d) fun d' k =>
      (still_generic (u := u) (x := .corrupt p) ?_).mono fun _ k' => k.trans k')
    simp only [host]; split
    · exact .of_runs rfl rfl
    · exact .refl d'
end Nilas.Count
