import Nilas.Proof.Steps.Core
import Nilas.Proof.Runs
/-! # The cells that `Nilas.toCore` writes

Each written cell belongs to a shown opening that a run still records: a share's, if the run opened or its party is
corrupt, or a nonce's, if it is bound, used up, or its party is corrupt. Runs are fewer than `U` and make at most `cap`
nonces each, so at most `U (cap + 1)` cells are written. -/
noncomputable section
namespace Nilas.Steps
open Common ShortLived Classical Function Nilas.Plan
variable {IK : Type} {b : ℕ} {P : Params} {I : SigScheme Bytes fun _ => Out}

/-- The openings of a run's nonces that count as shown: bound, used up, or nonce `k` if `c k`. -/
def shownOps (c : ℕ → Prop) (r : Run IK b) : List Seed :=
  (List.range r.made).filterMap (fun k => (r.nonces k).bind fun e => if e.bound.isSome ∨ c k then some e.op else none) ++
    r.spent.map (·.op)
/-- The nonces that the run still holds. -/
def live (r : Run IK b) : ℕ := ((List.range r.made).filter fun k => (r.nonces k).isSome).length
/-- A run's bookkeeping of nonces. -/
def Sound (P : Params) (r : Run IK b) : Prop :=
  r.made ≤ P.cap ∧ live r + r.spent.length ≤ r.made ∧ (∀ k, r.made ≤ k → r.nonces k = none) ∧ (r.opened = none → r.made = 0)
/-- The invariant. A share of a run in `sS`, and nonce `k` of run `ℓ` if `sN ℓ k`, count as shown too. -/
structure Cells (U : ℕ) (sS : ℕ → Prop) (sN : ℕ → ℕ → Prop) (d : Desk P I) : Prop where
  runs : ∀ ℓ r, d.g.runs ℓ = some r → ℓ < U ∧ ℓ < d.g.next ∧ Sound P r ∧ (d.g.keys[r.p]?).isSome
  share : ∀ x, d.shareCells x ≠ none → ∃ ℓ r, d.g.runs ℓ = some r ∧ x = (r.h, r.i, r.op) ∧
    (r.opened.isSome ∨ r.p ∈ d.g.corrupt ∨ sS ℓ)
  nonce : ∀ x, d.nonceCells x ≠ none → ∃ ℓ r o, d.g.runs ℓ = some r ∧ r.opened = some o ∧ x.1 = o.kid ∧ x.2.1 = r.i ∧
    x.2.2 ∈ shownOps (fun k => r.p ∈ d.g.corrupt ∨ sN ℓ k) r

theorem length_shownOps (c : ℕ → Prop) (r : Run IK b) (h : Sound P r) : (shownOps c r).length ≤ P.cap := by
  unfold shownOps
  rw [List.length_append, List.length_map]
  have : ((List.range r.made).filterMap fun k => (r.nonces k).bind fun e =>
      if e.bound.isSome ∨ c k then some e.op else none).length ≤ live r := by
    unfold live
    rw [List.length_filterMap_eq_countP, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun k _ hk => ?_
    cases e : r.nonces k <;> simp_all
  have := h.2.1
  have := h.1
  omega

theorem encard_biUnion_range {β : Type} (t : ℕ → Set β) (n : ℕ) :
    (⋃ ℓ ∈ Finset.range n, t ℓ).encard ≤ ∑ ℓ ∈ Finset.range n, (t ℓ).encard := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have e : (⋃ ℓ ∈ Finset.range (n + 1), t ℓ) = (⋃ ℓ ∈ Finset.range n, t ℓ) ∪ t n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range, exists_prop]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact Or.inl ⟨i, h, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
    rw [e]
    exact (Set.encard_union_le _ _).trans (add_le_add ih le_rfl)
/-- At most `U (cap + 1)` cells are written. -/
theorem Cells.small {U : ℕ} {sS : ℕ → Prop} {sN : ℕ → ℕ → Prop} {d : Desk P I} (h : Cells U sS sN d) :
    {x | d.shareCells x ≠ none}.encard + {x | d.nonceCells x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ) := by
  have s1 : {x | d.shareCells x ≠ none} ⊆ ⋃ ℓ ∈ Finset.range U, ((d.g.runs ℓ).elim ∅ fun r => {(r.h, r.i, r.op)}) := by
    intro x hx
    obtain ⟨ℓ, r, e, rfl, -⟩ := h.share x hx
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨ℓ, (h.runs ℓ r e).1, by simp [e]⟩
  have s2 : {x | d.nonceCells x ≠ none} ⊆ ⋃ ℓ ∈ Finset.range U, ((d.g.runs ℓ).elim ∅ fun r =>
      (r.opened.elim ∅ fun o => (fun op => (o.kid, r.i, op)) '' {op | op ∈ shownOps (fun k => r.p ∈ d.g.corrupt ∨ sN ℓ k) r})) := by
    intro x hx
    obtain ⟨ℓ, r, o, e, eo, h1, h2, h3⟩ := h.nonce x hx
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨ℓ, (h.runs ℓ r e).1, ?_⟩
    simp only [e, eo, Option.elim]
    exact ⟨x.2.2, h3, by rw [← h1, ← h2]⟩
  have c1 : {x | d.shareCells x ≠ none}.encard ≤ U := by
    refine (Set.encard_le_encard s1).trans ((encard_biUnion_range _ _).trans ?_)
    calc ∑ ℓ ∈ Finset.range U, ((d.g.runs ℓ).elim ∅ fun r => ({(r.h, r.i, r.op)} : Set _)).encard
        ≤ ∑ ℓ ∈ Finset.range U, (1 : ℕ∞) := Finset.sum_le_sum fun ℓ _ => by
          cases d.g.runs ℓ <;> simp
      _ = U := by simp
  have c2 : {x | d.nonceCells x ≠ none}.encard ≤ (U * P.cap : ℕ) := by
    refine (Set.encard_le_encard s2).trans ((encard_biUnion_range _ _).trans ?_)
    calc _ ≤ ∑ ℓ ∈ Finset.range U, (P.cap : ℕ∞) := Finset.sum_le_sum fun ℓ hℓ => by
          cases e : d.g.runs ℓ with
          | none => simp
          | some r =>
            simp only [Option.elim]
            cases eo : r.opened with
            | none => simp
            | some o =>
              dsimp only
              refine (Set.encard_image_le _ _).trans ?_
              refine (Set.encard_le_encard (t := ((shownOps (fun k => r.p ∈ d.g.corrupt ∨ sN ℓ k) r).toFinset : Set Seed))
                fun z hz => by simpa using hz).trans ?_
              rw [Set.encard_coe_eq_coe_finsetCard]
              exact Nat.cast_le.2 ((List.toFinset_card_le _).trans (length_shownOps _ r (h.runs ℓ r e).2.2.1))
      _ = (U * P.cap : ℕ) := by simp
  calc _ ≤ (U : ℕ∞) + (U * P.cap : ℕ) := add_le_add c1 c2
    _ = (U * (P.cap + 1) : ℕ) := by push_cast; ring

/-! ## What a run's steps keep -/
theorem length_filter_range (m : ℕ) (p : ℕ → Bool) :
    ((List.range m).filter p).length = ((Finset.range m).filter fun k => p k).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
  congr 1
  ext k
  simp
theorem live_update {r : Run IK b} {n : ℕ} (hn : n < r.made) (h : (r.nonces n).isSome)
    (f : (ℕ → Option (Nonce b)) → ℕ → Option (Nonce b)) (hf : f r.nonces = update r.nonces n none) :
    live { r with nonces := f r.nonces } + 1 = live r := by
  unfold live
  simp only [hf]
  rw [length_filter_range, length_filter_range]
  have e : ((Finset.range r.made).filter fun k => (update r.nonces n none k).isSome = true) =
      ((Finset.range r.made).filter fun k => (r.nonces k).isSome = true).erase n := by
    ext k
    by_cases c : k = n
    · subst c; simp
    · simp [c]
  rw [e, Finset.card_erase_of_mem (by simp [hn, h])]
  have : 0 < ((Finset.range r.made).filter fun k => (r.nonces k).isSome = true).card :=
    Finset.card_pos.2 ⟨n, by simp [hn, h]⟩
  omega

theorem live_congr {r r' : Run IK b} (hm : r'.made = r.made) (hn : ∀ k, (r'.nonces k).isSome = (r.nonces k).isSome) :
    live r' = live r := by
  unfold live; rw [hm]; congr 1; exact List.filter_congr fun k _ => by rw [hn k]
/-- What a step keeps of a run: its party, hash, place and opening, its opened key once set, sound bookkeeping, and the
openings that count as shown. -/
structure Step (P : Params) (r r' : Run IK P.b) : Prop where
  p : r'.p = r.p
  h : r'.h = r.h
  i : r'.i = r.i
  op : r'.op = r.op
  opened : ∀ o, r.opened = some o → r'.opened = some o
  sound : Sound P r → Sound P r'
  shown : ∀ c, ∀ x ∈ shownOps c r, x ∈ shownOps c r'
theorem Step.refl (r : Run IK P.b) : Step P r r := ⟨rfl, rfl, rfl, rfl, fun _ h => h, id, fun _ _ h => h⟩
theorem Step.trans {r r' r'' : Run IK P.b} (h : Step P r r') (h' : Step P r' r'') : Step P r r'' :=
  ⟨h'.p.trans h.p, h'.h.trans h.h, h'.i.trans h.i, h'.op.trans h.op, fun o e => h'.opened o (h.opened o e),
    fun s => h'.sound (h.sound s), fun c x m => h'.shown c x (h.shown c x m)⟩
theorem step_same {α : Type} (r : Run IK P.b) (e : Except Abort α) : (fun y : Result IK P.b α => Step P r y.2) (e, r) :=
  Step.refl r
theorem step_open (S ds salt sum terms) (r : Run IK P.b) :
    Leaves (fun y => Step P r y.2) («open» P S ds salt sum terms r) := by
  unfold «open»
  refine leaves_ite (fun _ => step_same ..) fun h1 => leaves_ite (fun _ => step_same ..) fun _ =>
    leaves_ite (fun _ => step_same ..) fun _ => leaves_ite (fun _ => step_same ..) fun _ =>
    leaves_seq _ fun _ => leaves_seq _ fun _ => ?_
  refine ⟨rfl, rfl, rfl, rfl, fun o ho => by simp [ho] at h1, fun s => ⟨s.1, s.2.1, s.2.2.1, fun e => by simp at e⟩,
    fun _ _ m => m⟩
theorem step_finish (a) (ops) (r : Run IK P.b) : Leaves (fun y => Step P r y.2) (finish P a ops r) := by
  unfold finish
  split
  · exact leaves_ite (fun _ => step_same ..) fun _ => leaves_seq _ fun _ =>
      leaves_ite (fun _ => step_same ..) fun _ => ⟨rfl, rfl, rfl, rfl, fun _ h => h, id, fun _ _ m => m⟩
  · exact step_same ..
theorem step_reveal (a) (n salt ds sum ctx M) (r : Run IK P.b) :
    Leaves (fun y => Step P r y.2) (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · rename_i o t e _ _ en
    refine leaves_ite (fun _ => step_same ..) fun _ => leaves_ite (fun _ => step_same ..) fun hb =>
      leaves_ite (fun _ => step_same ..) fun _ => leaves_ite (fun _ => step_same ..) fun _ =>
      leaves_seq _ fun mu => leaves_seq _ fun g => ?_
    have hnb : e.bound = none := (not_not.1 hb).1
    refine ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun s => ⟨s.1, ?_, fun k hk => ?_, s.2.2.2⟩, fun c x m => ?_⟩
    · dsimp only
      refine (le_of_eq ?_).trans s.2.1
      congr 1
      exact live_congr rfl fun k => by
        by_cases c : k = n
        · subst c; simp [en]
        · simp [update_of_ne c]
    · have := s.2.2.1 k hk
      by_cases c : k = n
      · subst c; rw [en] at this; cases this
      · simpa [update_of_ne c] using this
    · simp only [shownOps, List.mem_append, List.mem_filterMap, List.mem_map] at m ⊢
      rcases m with ⟨k, hk, hx⟩ | hx
      · refine .inl ⟨k, hk, ?_⟩
        by_cases c' : k = n
        · subst c'; rw [en] at hx; simp [hnb] at hx; simp [hx.2]
        · simpa [update_of_ne c'] using hx
      · exact .inr hx
  · exact step_same ..
theorem step_answer (a) (n ops) (r : Run IK P.b) : Leaves (fun y => Step P r y.2) (answer P a n ops r) := by
  unfold answer
  split
  · rename_i o y op cm β eo en
    have keep (r' : Run IK P.b) (e1 : r'.h = r.h ∧ r'.p = r.p ∧ r'.i = r.i ∧ r'.op = r.op ∧ r'.opened = r.opened ∧
        r'.made = r.made ∧ r'.nonces = update r.nonces n none ∧ r'.spent = ⟨y, op, cm, some β⟩ :: r.spent) :
        Step P r r' := by
      obtain ⟨eh, ep, ei, eop, eop', em, en', es⟩ := e1
      refine ⟨ep, eh, ei, eop, fun o h => eop' ▸ h, fun s => ?_, fun c x m => ?_⟩
      · have hn : n < r.made := by
          by_contra hc; have := s.2.2.1 n (by omega); rw [en] at this; cases this
        have lv := live_update (r := r) hn (by simp [en]) (fun _ => update r.nonces n none) rfl
        refine ⟨em ▸ s.1, ?_, fun k hk => ?_, fun h => by rw [em]; exact s.2.2.2 (eop' ▸ h)⟩
        · have : live r' = live { r with nonces := update r.nonces n none } := by
            unfold live; rw [em, en']
          rw [this, es, List.length_cons, em]; have := s.2.1; omega
        · rw [en']; by_cases c : k = n
          · subst c; simp
          · rw [update_of_ne c]; exact s.2.2.1 k (em ▸ hk)
      · simp only [shownOps, List.mem_append, List.mem_filterMap, List.mem_map, em, en', es, List.map_cons,
          List.mem_cons] at m ⊢
        rcases m with ⟨k, hk, hx⟩ | hx
        · by_cases c' : k = n
          · subst c'; rw [en] at hx; simp at hx; exact .inr (.inl hx.symm)
          · exact .inl ⟨k, hk, by simpa [update_of_ne c'] using hx⟩
        · exact .inr (.inr hx)
    refine leaves_ite (fun _ => step_same ..) fun _ => leaves_ite (fun _ => step_same ..) fun _ =>
      leaves_seq _ fun got => leaves_ite (fun _ => keep _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) fun _ =>
      leaves_seq _ fun x => leaves_ite (fun _ => keep _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        fun _ => keep _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact step_same ..

theorem shownOps_mono {c c' : ℕ → Prop} (h : ∀ k, c k → c' k) (r : Run IK b) :
    ∀ x ∈ shownOps c r, x ∈ shownOps c' r := by
  intro x m
  simp only [shownOps, List.mem_append, List.mem_filterMap] at m ⊢
  rcases m with ⟨k, hk, hx⟩ | hx
  · refine .inl ⟨k, hk, ?_⟩
    cases e : r.nonces k with
    | none => simp [e] at hx
    | some n =>
      simp only [e, Option.bind_some] at hx ⊢
      split_ifs at hx with c1
      · rw [if_pos (c1.imp id (h k))]; exact hx
  · exact .inr hx

/-! ## What a move keeps of the state -/
/-- Runs that existed go on by `Step`, no run is made, corrupt parties stay corrupt, and the count stays. -/
structure Rises (P : Params) (g g' : State P I) : Prop where
  runs : ∀ ℓ r, g.runs ℓ = some r → ∃ r', g'.runs ℓ = some r' ∧ Step P r r'
  back : ∀ ℓ r', g'.runs ℓ = some r' → ∃ r, g.runs ℓ = some r
  corrupt : ∀ p ∈ g.corrupt, p ∈ g'.corrupt
  next : g'.next = g.next
  keys : g'.keys = g.keys
theorem Rises.refl (g : State P I) : Rises P g g :=
  ⟨fun _ r h => ⟨r, h, .refl r⟩, fun _ r h => ⟨r, h⟩, fun _ h => h, rfl, rfl⟩
theorem grows_put {g : State P I} {ℓ r r'} (e : g.runs ℓ = some r) (s : Step P r r') (l) :
    Rises P g { g with runs := update g.runs ℓ (some r'), log := l } := by
  refine ⟨fun m q hq => ?_, fun m q hq => ?_, fun _ h => h, rfl, rfl⟩
  · by_cases c : m = ℓ
    · subst c; rw [e] at hq; obtain rfl := Option.some.inj hq; exact ⟨r', update_self .., s⟩
    · exact ⟨q, (update_of_ne c ..).trans hq, .refl q⟩
  · by_cases c : m = ℓ
    · subst c; exact ⟨r, e⟩
    · exact ⟨q, (update_of_ne c ..).symm.trans hq⟩
variable {U : ℕ} {sS : ℕ → Prop} {sN : ℕ → ℕ → Prop}
/-- The invariant holds of the runs, hence of a desk whose runs grew, with its cells. -/
theorem Cells.grow {d : Desk P I} (h : Cells U sS sN d) {g' : State P I} (gr : Rises P d.g g') :
    Cells U sS sN { d with g := g' } := by
  refine ⟨fun ℓ r' e => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, er⟩ := gr.back ℓ r' e
    obtain ⟨r'', e'', st⟩ := gr.runs ℓ r er
    rw [e] at e''; obtain rfl := Option.some.inj e''
    obtain ⟨h1, h2, h3, h4⟩ := h.runs ℓ r er
    exact ⟨h1, gr.next ▸ h2, st.sound h3, by rw [gr.keys, st.p]; exact h4⟩
  · obtain ⟨ℓ, r, e, rfl, c⟩ := h.share x hx
    obtain ⟨r', e', st⟩ := gr.runs ℓ r e
    refine ⟨ℓ, r', e', by rw [st.h, st.i, st.op], ?_⟩
    rcases c with c | c | c
    · refine .inl ?_
      obtain ⟨o, eo⟩ := Option.isSome_iff_exists.1 c
      rw [st.opened o eo]; rfl
    · exact .inr (.inl (st.p ▸ gr.corrupt _ c))
    · exact .inr (.inr c)
  · obtain ⟨ℓ, r, o, e, eo, h1, h2, h3⟩ := h.nonce x hx
    obtain ⟨r', e', st⟩ := gr.runs ℓ r e
    refine ⟨ℓ, r', o, e', st.opened o eo, h1, st.i ▸ h2, ?_⟩
    exact st.shown _ _ (shownOps_mono (fun k hk => hk.imp (fun c => st.p ▸ gr.corrupt _ c) id) r _ h3)
theorem Cells.put {d : Desk P I} (h : Cells U sS sN d) {ℓ r r'} (e : d.g.runs ℓ = some r) (s : Step P r r') :
    Cells U sS sN (d.put ℓ r') := h.grow (grows_put e s d.g.log)

/-- The game's host on the moves that `toCore` leaves to it. -/
theorem grows_host (a : Rho × Mat) (x : Move P I) (hx : match x with
      | .point _ | .finish .. | .answer .. | .other .. | .corrupt _ => True | _ => False) (g : State P I) :
    Leaves (fun y => Rises P g y.2) (host P I a x g) := by
  have onRun_grows {α : Type} (ℓ : ℕ) {f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α)}
      (hf : ∀ r, Leaves (fun y => Step P r y.2) (f r)) : Leaves (fun y => Rises P g y.2) (onRun P I ℓ g f) :=
    (leaves_onRun ℓ g hf).mono fun y hy => by
      rcases hy with rfl | ⟨r, r', e, -, k, e'⟩
      · exact Rises.refl g
      · rw [e']; exact grows_put e k g.log
  cases x with
  | point x => exact Leaves.map _ (Leaves.of_forall (fun _ => Rises.refl g) _)
  | finish ℓ ops =>
    refine Leaves.bind (onRun_grows ℓ (step_finish a ops)) fun y hy => ?_
    split
    · exact leaves_seq _ fun _ => hy
    · exact hy
  | answer ℓ n ops => exact onRun_grows ℓ (step_answer a n ops)
  | other p ctx M =>
    simp only [host]
    split
    · split_ifs
      · exact Leaves.map _ (Leaves.of_forall (fun _ => Rises.refl g) _)
      · exact Rises.refl g
    · exact Rises.refl g
  | corrupt p =>
    simp only [host]
    split
    · exact ⟨fun _ r h => ⟨r, h, .refl r⟩, fun _ r h => ⟨r, h⟩, fun _ h => List.mem_cons_of_mem _ h, rfl, rfl⟩
    · exact Rises.refl g
  | _ => exact hx.elim
theorem Cells.generic {d : Desk P I} (h : Cells U sS sN d) (a : Rho × Mat) (x : Move P I) (hx : match x with
      | .point _ | .finish .. | .answer .. | .other .. | .corrupt _ => True | _ => False) :
    Leaves (fun y => Cells U sS sN y.2) (generic P I a x d) :=
  Leaves.map _ (Nilas.leaves_via ((grows_host a x hx d.g).mono fun _ hy => h.grow hy) _)

/-! ## Showing an opening -/
theorem sound_congr {r r' : Run IK b} (hm : r'.made = r.made) (hs : r'.spent = r.spent) (ho : r'.opened = r.opened)
    (hn : ∀ k, (r'.nonces k).isSome = (r.nonces k).isSome) (s : Sound P r) : Sound P r' := by
  refine ⟨hm ▸ s.1, ?_, fun k hk => ?_, fun h => hm ▸ s.2.2.2 (ho ▸ h)⟩
  · rw [live_congr hm hn, hs, hm]; exact s.2.1
  · have := hn k; rw [s.2.2.1 k (hm ▸ hk)] at this; simpa using this
/-- A run `r` whose share no cell belongs to becomes `r'` and shows its share: the invariant holds after, with `sS'`. -/
theorem Cells.showShare {d : Desk P I} (h : Cells U sS sN d) {ℓ : ℕ} {r r' : Run I.PK P.b} (e : d.g.runs ℓ = some r)
    (no : ¬ (r.opened.isSome ∨ r.p ∈ d.g.corrupt ∨ sS ℓ)) (st : Step P r r') {sS' : ℕ → Prop} (hS : ∀ m, sS m → sS' m)
    (yes : r'.opened.isSome ∨ r'.p ∈ d.g.corrupt ∨ sS' ℓ) (t : Vec 6 Fq) :
    Leaves (fun y => Cells U sS' sN y.2) (showShare P I ℓ r' t d) := by
  refine leaves_seq _ fun op => ?_
  have ro : r.opened = none := by cases c : r.opened <;> simp_all
  refine ⟨fun m q hq => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Desk.put] at hq ⊢
    by_cases c : m = ℓ
    · subst c; simp only [update_self] at hq; obtain rfl := Option.some.inj hq
      obtain ⟨h1, h2, h3, h4⟩ := h.runs m r e
      exact ⟨h1, h2, sound_congr rfl rfl rfl (fun _ => rfl) (st.sound h3), by simp only [st.p]; exact h4⟩
    · exact h.runs m q ((update_of_ne c ..).symm.trans hq)
  · simp only [Desk.put] at hx ⊢
    by_cases cx : x = (r'.h, r'.i, op)
    · exact ⟨ℓ, { r' with op := op }, update_self .., cx, yes⟩
    · rw [update_of_ne cx] at hx
      obtain ⟨m, q, eq, rfl, cq⟩ := h.share x hx
      have c : m ≠ ℓ := fun c => by subst c; rw [e] at eq; obtain rfl := Option.some.inj eq; exact no (cq.imp_right (·.imp_right id))
      exact ⟨m, q, (update_of_ne c ..).trans eq, rfl, cq.imp_right (·.imp_right (hS m))⟩
  · simp only [Desk.put] at hx ⊢
    obtain ⟨m, q, o, eq, eo, h1, h2, h3⟩ := h.nonce x hx
    have c : m ≠ ℓ := fun c => by subst c; rw [e] at eq; obtain rfl := Option.some.inj eq; rw [ro] at eo; cases eo
    exact ⟨m, q, o, (update_of_ne c ..).trans eq, eo, h1, h2, h3⟩
/-- Run `ℓ`'s nonce `k`, which no cell belongs to, is shown as `e'` in a run `r'` that agrees with `r` elsewhere. -/
theorem Cells.showNonce {d : Desk P I} (h : Cells U sS sN d) {ℓ k : ℕ} {r r' : Run I.PK P.b} {o : Opened} {e e' : Nonce P.b}
    (er : d.g.runs ℓ = some r) (eo : r.opened = some o) (ek : r.nonces k = some e) (hk : e.bound = none)
    (no : ¬ (r.p ∈ d.g.corrupt ∨ sN ℓ k))
    (agree : r'.h = r.h ∧ r'.i = r.i ∧ r'.op = r.op ∧ r'.p = r.p ∧ r'.opened = r.opened ∧ r'.made = r.made ∧
      r'.spent = r.spent ∧ ∀ j ≠ k, r'.nonces j = r.nonces j)
    (ek' : r'.nonces k = some e') {sN' : ℕ → ℕ → Prop} (hN : ∀ m j, sN m j → sN' m j) (yes : e'.bound.isSome ∨ sN' ℓ k)
    (t : Pad P.b) (d' : Desk P I) (hd : d'.g.runs = d.g.runs ∧ d'.g.corrupt = d.g.corrupt ∧ d'.g.next = d.g.next ∧
      d'.g.keys = d.g.keys ∧ d'.shareCells = d.shareCells ∧ d'.nonceCells = d.nonceCells) :
    Leaves (fun y => Cells U sS sN' y.2) (showNonce P I ℓ r' o.kid k e' t d') := by
  obtain ⟨ah, ai, aop, ap, aopen, am, as, aj⟩ := agree
  obtain ⟨dr, dc, dn, dk, ds, dnc⟩ := hd
  refine leaves_seq _ fun op => ?_
  have kmade : k < r.made := by
    by_contra c; have := (h.runs ℓ r er).2.2.1.2.2.1 k (by omega); rw [ek] at this; cases this
  have shown (c c' : ℕ → Prop) (hc : ∀ j, c j → c' j) (nk : ¬ c k) : ∀ x ∈ shownOps c r,
      x ∈ shownOps c' { r' with nonces := update r'.nonces k (some { e' with op := op }) } := by
    intro x m
    simp only [shownOps, List.mem_append, List.mem_filterMap, List.mem_map] at m ⊢
    rcases m with ⟨j, hj, hx⟩ | hx
    · refine .inl ⟨j, am ▸ hj, ?_⟩
      by_cases cj : j = k
      · subst cj; rw [ek] at hx; simp [hk, nk] at hx
      · rw [update_of_ne cj, aj j cj]
        cases ej : r.nonces j with
        | none => simp [ej] at hx
        | some n =>
          simp only [ej, Option.bind_some] at hx ⊢
          split_ifs at hx with c1
          · rw [if_pos (c1.imp id (hc j))]; exact hx
    · exact .inr (as ▸ hx)
  refine ⟨fun m q hq => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Desk.put] at hq ⊢; rw [dr] at hq; rw [dn, dk]
    by_cases c : m = ℓ
    · subst c; simp only [update_self] at hq; obtain rfl := Option.some.inj hq
      obtain ⟨h1, h2, h3, h4⟩ := h.runs m r er
      refine ⟨h1, h2, sound_congr am as aopen (fun j => ?_) h3, by simp only [ap]; exact h4⟩
      by_cases cjk : j = k
      · subst cjk; simp [ek]
      · simp [update_of_ne cjk, aj j cjk]
    · exact h.runs m q ((update_of_ne c ..).symm.trans hq)
  · simp only [Desk.put] at hx ⊢; rw [ds] at hx
    obtain ⟨m, q, eq, rfl, cq⟩ := h.share x hx
    by_cases c : m = ℓ
    · subst c; rw [er] at eq; obtain rfl := Option.some.inj eq
      exact ⟨m, _, update_self .., by simp [ah, ai, aop], by rw [dc]; simpa [aopen, ap] using cq⟩
    · exact ⟨m, q, (update_of_ne c ..).trans (dr ▸ eq), rfl, by rw [dc]; exact cq⟩
  · simp only [Desk.put] at hx ⊢
    by_cases cx : x = (o.kid, r'.i, op)
    · refine ⟨ℓ, _, o, update_self .., aopen ▸ eo, by rw [cx], by rw [cx], ?_⟩
      rw [cx]
      simp only [shownOps, List.mem_append, List.mem_filterMap]
      refine .inl ⟨k, List.mem_range.2 (am ▸ kmade), ?_⟩
      simp only [update_self, Option.bind_some]
      rw [if_pos (yes.imp id Or.inr)]
    · rw [update_of_ne cx, dnc] at hx
      obtain ⟨m, q, o', eq, eo', h1, h2, h3⟩ := h.nonce x hx
      by_cases c : m = ℓ
      · subst c; rw [er] at eq; obtain rfl := Option.some.inj eq
        refine ⟨m, _, o', update_self .., aopen ▸ eo', h1, ai ▸ h2, ?_⟩
        rw [dc, ap]
        exact shown _ _ (fun j hj => hj.imp id (hN m j)) (fun c => no c) _ h3
      · exact ⟨m, q, o', (update_of_ne c ..).trans (dr ▸ eq), eo', h1, h2,
          (by rw [dc]; exact shownOps_mono (fun j hj => hj.imp id (hN m j)) q _ h3)⟩

/-! ## The moves of `toCore` -/
theorem open_ok (S ds salt sum terms) (r : Run IK P.b) :
    Leaves (fun y => ∀ s, y.1 = .ok s → r.opened = none) («open» P S ds salt sum terms r) := by
  unfold «open»
  refine leaves_ite (fun _ _ e => nomatch e) fun h1 => leaves_ite (fun _ _ e => nomatch e) fun _ =>
    leaves_ite (fun _ _ e => nomatch e) fun _ => leaves_ite (fun _ _ e => nomatch e) fun _ =>
    leaves_seq _ fun _ => leaves_seq _ fun _ => fun _ _ => by simpa using h1
theorem reveal_ok (a) (n salt ds sum ctx M) (r : Run IK P.b) :
    Leaves (fun y => ∀ s, y.1 = .ok s → ∃ e β, r.nonces n = some e ∧ e.bound = none ∧
      y.2 = { r with nonces := update r.nonces n (some { e with bound := some β }), count := r.count + 1 })
      (reveal P a n salt ds sum ctx M r) := by
  unfold reveal
  split
  · rename_i o t e _ _ en
    refine leaves_ite (fun _ _ e => nomatch e) fun _ => leaves_ite (fun _ _ e => nomatch e) fun hb =>
      leaves_ite (fun _ _ e => nomatch e) fun _ => leaves_ite (fun _ _ e => nomatch e) fun _ =>
      leaves_seq _ fun mu => leaves_seq _ fun g => fun _ _ => ⟨e, _, en, (not_not.1 hb).1, rfl⟩
  · intro _ e; cases e
theorem live_extend (r : Run IK b) (v : Nonce b) :
    live { r with nonces := update r.nonces r.made (some v), made := r.made + 1 } = live r + 1 := by
  unfold live
  simp only
  rw [length_filter_range, length_filter_range, Finset.range_add_one, Finset.filter_insert]
  simp only [update_self, Option.isSome_some, if_true]
  rw [Finset.card_insert_of_notMem (by simp)]
  congr 2
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, h⟩; exact ⟨hk, by rwa [update_of_ne (by omega)] at h⟩
  · rintro ⟨hk, h⟩; exact ⟨hk, by rwa [update_of_ne (by omega)]⟩
theorem step_commit {r : Run IK P.b} (hc : r.made < P.cap) (ho : r.opened.isSome) (v : Nonce P.b) :
    Step P r { r with nonces := update r.nonces r.made (some v), made := r.made + 1 } := by
  refine ⟨rfl, rfl, rfl, rfl, fun _ h => h, fun s => ⟨?_, ?_, fun k hk => ?_, fun h => ?_⟩, fun c x m => ?_⟩
  · show r.made + 1 ≤ P.cap; omega
  · rw [live_extend]; have := s.2.1; show live r + 1 + r.spent.length ≤ r.made + 1; omega
  · change r.made + 1 ≤ k at hk
    show update r.nonces r.made (some v) k = none
    rw [update_of_ne (by omega)]; exact s.2.2.1 k (by omega)
  · change r.opened = none at h; simp [h] at ho
  · simp only [shownOps, List.mem_append, List.mem_filterMap, List.mem_map, List.mem_range] at m ⊢
    rcases m with ⟨k, hk, hx⟩ | hx
    · exact .inl ⟨k, by omega, by rwa [update_of_ne (by omega)]⟩
    · exact .inr hx

/-! ## Corruption -/
theorem leaves_foldlM {Q α β : Type} {R : Q → Type} (f : α → β → Prog Q R α) (Inv : List β → α → Prop)
    (h : ∀ b rest d, Inv (b :: rest) d → Leaves (Inv rest) (f d b)) :
    ∀ (l : List β) (d : α), Inv l d → Leaves (Inv []) (l.foldlM f d) := by
  intro l
  induction l with
  | nil => intro d hd; exact hd
  | cons b rest ih => intro d hd; exact Leaves.bind (h b rest d hd) fun d' hd' => ih d' hd'
theorem Cells.absorb {d : Desk P I} (h : Cells U sS sN d) (hS : ∀ m r, sS m → d.g.runs m = some r → r.p ∈ d.g.corrupt)
    (hN : ∀ m j r, sN m j → d.g.runs m = some r → r.p ∈ d.g.corrupt) :
    Cells U (fun _ => False) (fun _ _ => False) d := by
  refine ⟨h.runs, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨m, r, e, rfl, c⟩ := h.share x hx
    exact ⟨m, r, e, rfl, by rcases c with c | c | c; exacts [.inl c, .inr (.inl c), .inr (.inl (hS m r c e))]⟩
  · obtain ⟨m, r, o, e, eo, h1, h2, h3⟩ := h.nonce x hx
    exact ⟨m, r, o, e, eo, h1, h2, shownOps_mono (fun j hj => by
      rcases hj with c | c; exacts [.inl c, .inl (hN m j r c e)]) r _ h3⟩
/-- What the folds of a corruption keep: the parties, keys, count and corrupt parties, and all runs but one. -/
structure Same (d d' : Desk P I) (ℓ : ℕ) : Prop where
  corrupt : d'.g.corrupt = d.g.corrupt
  keys : d'.g.keys = d.g.keys
  next : d'.g.next = d.g.next
  others : ∀ m, m ≠ ℓ → d'.g.runs m = d.g.runs m
  run : ∀ r, d.g.runs ℓ = some r → ∃ r', d'.g.runs ℓ = some r' ∧ r'.p = r.p ∧ r'.opened = r.opened ∧ r'.made = r.made
theorem Same.refl (d : Desk P I) (ℓ : ℕ) : Same d d ℓ :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun r h => ⟨r, h, rfl, rfl, rfl⟩⟩
theorem Same.trans {d d' d'' : Desk P I} {ℓ : ℕ} (h : Same d d' ℓ) (h' : Same d' d'' ℓ) : Same d d'' ℓ :=
  ⟨h'.corrupt.trans h.corrupt, h'.keys.trans h.keys, h'.next.trans h.next,
    fun m c => (h'.others m c).trans (h.others m c), fun r e => by
      obtain ⟨r', e', p', o', m'⟩ := h.run r e
      obtain ⟨r'', e'', p'', o'', m''⟩ := h'.run r' e'
      exact ⟨r'', e'', p''.trans p', o''.trans o', m''.trans m'⟩⟩
theorem leaves_and {Q α : Type} {R : Q → Type} {X Y : α → Prop} {p : Prog Q R α} (h1 : Leaves X p) (h2 : Leaves Y p) :
    Leaves (fun a => X a ∧ Y a) p := by
  induction p with
  | ret a => exact ⟨h1, h2⟩
  | draw q k ih => exact fun b => ih b (h1 b) (h2 b)
  | ask x k ih => exact fun r => ih r (h1 r) (h2 r)
theorem showNonce_shape {d : Desk P I} {ℓ : ℕ} {r : Run I.PK P.b} (er : d.g.runs ℓ = some r) (kid : Dig) (k : ℕ)
    (e : Nonce P.b) (t : Pad P.b) :
    Leaves (fun y => Same d y.2 ℓ ∧ y.2.g.runs ℓ = some { r with nonces := update r.nonces k (some { e with op := y.1 }) })
      (showNonce P I ℓ r kid k e t d) :=
  leaves_seq _ fun op => ⟨⟨rfl, rfl, rfl, fun m c => by simp [Desk.put, update_of_ne c], fun r' e' => by
    rw [er] at e'; obtain rfl := Option.some.inj e'
    exact ⟨{ r with nonces := update r.nonces k (some { e with op := op }) }, by simp [Desk.put], rfl, rfl, rfl⟩⟩,
    by simp [Desk.put]⟩
theorem showShare_shape {d : Desk P I} {ℓ : ℕ} {r : Run I.PK P.b} (er : d.g.runs ℓ = some r) (t : Vec 6 Fq) :
    Leaves (fun y => Same d y.2 ℓ ∧ y.2.g.runs ℓ = some { r with op := y.1 }) (showShare P I ℓ r t d) :=
  leaves_seq _ fun op => ⟨⟨rfl, rfl, rfl, fun m c => by simp [Desk.put, update_of_ne c], fun r' e' => by
    rw [er] at e'; obtain rfl := Option.some.inj e'
    exact ⟨{ r with op := op }, by simp [Desk.put], rfl, rfl, rfl⟩⟩, by simp [Desk.put]⟩

/-- A corruption's showing of run `ℓ`, of party `p`, which is not yet shown. -/
theorem Cells.showRun {d : Desk P I} (h : Cells U sS sN d) (a : Rho × Mat) (ℓ p : ℕ) (hp : p ∉ d.g.corrupt)
    (party : ∀ r, d.g.runs ℓ = some r → r.p = p) (nS : ¬ sS ℓ) (nN : ∀ j, ¬ sN ℓ j) :
    Leaves (fun d' => ∃ sS' : ℕ → Prop, ∃ sN' : ℕ → ℕ → Prop, Cells U sS' sN' d' ∧ (∀ m, sS' m → sS m ∨ m = ℓ) ∧
      (∀ m j, sN' m j → sN m j ∨ m = ℓ) ∧ Same d d' ℓ) (showRun P I a d ℓ) := by
  unfold Nilas.showRun
  split
  · exact ⟨sS, sN, h, fun m c => .inl c, fun m j c => .inl c, Same.refl d ℓ⟩
  · rename_i r er
    split
    · rename_i eo
      have no : ¬ (r.opened.isSome ∨ r.p ∈ d.g.corrupt ∨ sS ℓ) := by
        rintro (c | c | c)
        · simp [eo] at c
        · exact hp (party r er ▸ c)
        · exact nS c
      exact Leaves.map _ ((leaves_and (h.showShare (sS' := fun m => sS m ∨ m = ℓ) er no (.refl r) (fun m c => .inl c)
        (.inr (.inr (.inr rfl))) _) (showShare_shape er _)).mono fun y hy =>
          ⟨_, sN, hy.1, fun m c => c, fun m j c => .inl c, hy.2.1⟩)
    · rename_i o eo
      let Inv : List ℕ → Desk P I → Prop := fun rest d' => rest.Nodup ∧ ∃ sN' : ℕ → ℕ → Prop, Cells U sS sN' d' ∧
        (∀ m j, sN' m j → sN m j ∨ m = ℓ) ∧ (∀ j ∈ rest, ¬ sN' ℓ j) ∧ Same d d' ℓ ∧
        ∀ r', d'.g.runs ℓ = some r' → r'.opened = some o ∧ r'.p = p ∧ r'.made = r.made
      refine (leaves_foldlM _ Inv (fun k rest d' hI => ?_) _ _ ⟨List.nodup_range, sN, h, fun m j c => .inl c,
          fun j _ => nN j, Same.refl d ℓ, fun r' e' => by
            rw [er] at e'; obtain rfl := Option.some.inj e'; exact ⟨eo, party r er, rfl⟩⟩).mono
        fun d' hd' => ?_
      · obtain ⟨nd, sN', h', hN, hrest, same, hr⟩ := hI
        have nk : ¬ sN' ℓ k := hrest k (List.mem_cons_self ..)
        have nd' := (List.nodup_cons.1 nd)
        have keep : Inv rest d' := ⟨nd'.2, sN', h', hN, fun j hj => hrest j (List.mem_cons_of_mem _ hj), same, hr⟩
        split
        · rename_i r' er'
          obtain ⟨ho', hp', hm'⟩ := hr r' er'
          split
          · rename_i e ek
            split_ifs with hb
            · exact keep
            · have hb' : e.bound = none := by simpa using hb
              have no : ¬ (r'.p ∈ d'.g.corrupt ∨ sN' ℓ k) := by
                rintro (c | c)
                · rw [same.corrupt] at c; exact hp (hp' ▸ c)
                · exact nk c
              refine Leaves.map _ ((leaves_and (h'.showNonce (sN' := fun m j => sN' m j ∨ (m = ℓ ∧ j = k)) er' ho' ek
                hb' no ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩ ek (fun m j c => .inl c)
                (.inr (.inr ⟨rfl, rfl⟩)) _ d' ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (showNonce_shape er' o.kid k e _)).mono
                fun y hy => ⟨nd'.2, _, hy.1, fun m j c => ?_, fun j hj c => ?_, same.trans hy.2.1, fun r'' e'' => ?_⟩)
              · rcases c with c | ⟨rfl, -⟩
                · exact hN m j c
                · exact .inr rfl
              · rcases c with c | ⟨-, rfl⟩
                · exact hrest j (List.mem_cons_of_mem _ hj) c
                · exact nd'.1 hj
              · rw [hy.2.2] at e''; obtain rfl := Option.some.inj e''
                exact ⟨ho', hp', hm'⟩
          · exact keep
        · exact keep
      · obtain ⟨-, sN', h', hN, -, same, -⟩ := hd'
        exact ⟨sS, sN', h', fun m c => .inl c, hN, same⟩
end Nilas.Steps
