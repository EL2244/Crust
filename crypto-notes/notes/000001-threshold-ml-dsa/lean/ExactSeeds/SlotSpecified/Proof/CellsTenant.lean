import ExactSeeds.SlotSpecified.Proof.Filter
import ExactSeeds.SlotBatch.Proof.Joined.WholeStoreTap
import ExactSeeds.SlotBatch.Proof.Joined.WholeMirror
/-! # The parties under a key ask for answers under their own keys only, and only after streams are named -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof.Cells
open Classical Finset Function Common Suite
open Joined.Proof.Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call Hash Has asks)
open SeedEngine.Specified (Hashing Streaming taking salted stream clocked realStage)
open SeedEngine.Keyed (fetch)
open SeedEngine.Keyed.Proof (Inv IsFix)
open Joined.Proof.Whole.Glass (Blank Names Within earlyNeed refusingNeed asking_other asking_blank asking_frame names_fix)
open Joined.Proof.Whole.Store (holderOf Owns owns_of_wanted host_quiet act_quiet holder_of_wanted diag_map mem_map_sym)
open Joined.Proof.WholeCounts (calls_gathers)

section Engine
variable {E : SeedEngine.Setting} [E.Chosen] (X : E.Profile) (fill : E.Fill)
/-- A step with no private reply is a step in query form for the same holder. -/
theorem taking_eq (c : E.Call) (s : E.Real) : taking X (filling fill) c s = asks X c s ∨
    ∃ i n e e' y, c = .reply i n e y ∧ ∀ (P : E.Asking (E.Sent × E.Real) → Prop), P (asks X (.reply i n e' y) s) →
      P (taking X (filling fill) (.reply i n e y) s) := by
  cases c
  case reply i n e y =>
    simp only [taking]
    split
    · exact .inr ⟨i, n, e, _, y, rfl, fun P h => by simp only [taking, *]; exact h⟩
    · exact .inl rfl
  all_goals exact .inl rfl
variable {X fill} {s : E.Real} {c : E.Call}
theorem taking_leaves (hs : Inv X s) (hc : ¬ IsFix c) :
    Leaves (fun r => Inv X r.2 ∧ r.2.known.isSome = s.known.isSome) (taking X (filling fill) c s) := by
  have one {c : E.Call} (hc : ¬ IsFix c) := leaves_and (SeedEngine.Keyed.Proof.inv_asks hs c) (SeedEngine.Keyed.Proof.known_asks s hc)
  obtain e | ⟨i, n, e, e', y, rfl, h⟩ := taking_eq X fill c s
  · rw [e]; exact one hc
  · exact h _ (one (c := .reply i n e' y) (by rintro ⟨_, ⟨⟩⟩))
theorem taking_only (hs : Inv X s) : Only (Sum.elim (fun _ => True) fun y => holderOf c = some y.1 ∧ s.known.isSome ∧ Has y.1 y.2.2.key)
    (taking X (filling fill) c s) := by
  have one (c : E.Call) : Only (Sum.elim (fun _ => True) fun y => holderOf c = some y.1 ∧ s.known.isSome ∧ Has y.1 y.2.2.key)
      (asks X c s) := by
    refine only_mono (only_of_calls (SeedEngine.Keyed.Proof.asks_reads (n := 0) (o := Sum.elim (fun _ => false) fun y =>
      ¬ (holderOf c = some y.1 ∧ s.known.isSome ∧ Has y.1 y.2.2.key)) (fun _ => rfl) fun i Q _ h =>
        SeedEngine.Keyed.Proof.reading_zero fun u hu _ => ?_)) ?_
    · simp only [Sum.elim_inr, decide_eq_false_iff_not, not_not]
      exact ⟨holder_of_wanted h, (h.good hs).2.1, hu⟩
    · rintro (z | y) h
      · trivial
      · simpa using h
  obtain e | ⟨i, n, e, e', y, rfl, h⟩ := taking_eq X fill c s
  · rw [e]; exact one c
  · exact h _ (one (.reply i n e' y))
end Engine

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Z : Paging S} {H : Bytes → Out} {C : Finset G.H} {kid : S.Kid}
variable (Z kid) in
/-- Calls of the hash, and requests for an answer under a label. -/
abbrev Ask := (Z.Y (mat kid)).Raw ⊕ kid.J.E.H × Z.Label (mat kid)
abbrev Ask.Ans : Ask Z kid → Type := Two (Z.Y (mat kid)).Ans fun y => Z.Short _ y.2
abbrev askHash (z : (Z.Y (mat kid)).Raw) : Prog (Ask Z kid) Ask.Ans ((Z.Y _).Ans z) := call (R := Ask.Ans) (.inl z)
abbrev askUnder (j : kid.J.E.H) (l : Z.Label (mat kid)) : Prog (Ask Z kid) Ask.Ans (Z.Short _ l) := call (R := Ask.Ans) (.inr (j, l))

section Via
variable {Q : Type} {R : Q → Type} (k : (c : Ask Z kid) → Prog Q R c.Ans)
theorem stream_via (j l) : (stream (Z.low _) askHash askUnder j l).via k =
    stream (Z.low _) (fun z => k (.inl z)) (fun j l => k (.inr (j, l))) j l := by
  simp only [stream, via_bind, via_call, via_via]
theorem supplies_via (salt c s) : (supplies Z kid askHash askUnder salt c s).via k =
    supplies Z kid (fun z => k (.inl z)) (fun j l => k (.inr (j, l))) salt c s := by
  have step (c s) : (SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) askHash askUnder c s).via k =
      SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) (fun z => k (.inl z)) (fun j l => k (.inr (j, l))) c s := by
    simp only [SeedEngine.Specified.step, via_via]
    refine congrArg (fun q => Prog.via q _) (funext ?_)
    rintro (z | ⟨j, Q, u⟩)
    · simp only [via_via, via_call]
    · exact (via_map ..).trans (congrArg _ (stream_via k j (.inl u)))
  obtain ⟨s, T⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · cases c
    case fix => rfl
    case draw j =>
      cases salt
      · rfl
      · simp only [supplies, Option.elim_some, via_map, salted]
        split
        · simp only [via_bind, via_sample, via_call, via_pure]
        · rfl
    all_goals simp only [supplies, via_map, step]
  · simp only [supplies, via_map, fetch]
    split <;> simp only [via_pure, via_map, via_sample]
  · exact (via_map ..).trans (congrArg _ (stream_via k _ (Z.spot _ u)))
theorem tenant_via (key x w) : (tenant Z H C kid askHash askUnder key x w).via k =
    tenant Z H C kid (fun z => k (.inl z)) (fun j l => k (.inr (j, l))) key x w := by
  cases x with
  | hash z => simp only [tenant, via_map, via_call]
  | oracle z =>
    simp only [tenant, via_map, fetch]
    split <;> simp only [via_pure, via_map, via_sample]
  | draw i z => simp only [tenant, via_map, via_serve, supplies_via]
  | ask y => simp only [tenant, via_map, via_serve, supplies_via]
  | clock i b u =>
    simp only [tenant, via_map]
    cases (w.1.party i).books[b]? with
    | none => rfl
    | some K =>
      simp only [Option.elim_some, clocked]
      split
      · split
        · exact congrArg _ ((via_map ..).trans (congrArg _ (stream_via k _ (.inl u))))
        · rfl
      · rfl
end Via

variable (kid) in
/-- Keys for covers of runs are keys for covers of batches. -/
def Covers : Prop := ∀ K ∈ G.family, K.map kid.J.holder.toEmbedding ∈ kid.J.E.family
variable (ad : kid.J.E.H → Prop) (ok : Prop)
/-- A request comes from an admitted holder that has the key, after streams are named. -/
def Fine : Ask Z kid → Prop
  | .inl _ => True
  | .inr (j, l) => ok ∧ ad j ∧ (Covers kid → Has j ((Z.low _).short.keyOf l))
/-- The calls of honest code that may lead to another request. -/
def odd : Needs kid → Bool
  | .inl (.inl c) => IsFix c ∨ ∃ j ∈ holderOf c, ¬ ad j
  | .inl (.inr _) => false
  | .inr (i, u) => ¬ ok ∨ ¬ ad (kid.J.holder i) ∨ ¬ Owns i u
variable {ad ok}
theorem has_spot (fam : Covers kid) {i : G.H} {u : Use G} (h : Owns i u) : Has (G := kid.J.E) (kid.J.holder i) (Z.keyAt (mat kid) u) := by
  unfold Owns at h
  simp only [Paging.keyAt]
  split <;> rename_i e <;> rw [e] at h
  · simpa [Has] using h
  · exact ⟨(mem_map_sym _ _ _).2 h.1, fun d => h.2 ((diag_map _ _).1 d)⟩
  · exact ⟨(mem_map' kid.J.holder.toEmbedding).2 h.1, fam _ h.2⟩
theorem stream_fine {j l} (h : Fine (Z := Z) ad ok (.inr (j, l))) : Only (Fine ad ok) (stream (Z.low _) askHash askUnder j l) :=
  only_seq (only_call h) fun _ => only_via (fun z => only_call (S := Fine ad ok) (x := .inl z) trivial) _
/-- The engine keeps its invariant, and it has its mark only if streams are named. -/
def Calm (ok : Prop) (s : kid.J.E.Real × ((z : G.Hash) → Option z.Ans)) : Prop := Inv kid.J.X s.1 ∧ (ok ∨ s.1.known = none)
theorem inv_salt {s : kid.J.E.Real} (hs : Inv kid.J.X s) {j a} (h : j ∉ kid.J.E.corrupt ∧ s.known.isSome) : Inv kid.J.X { s with
    count := update s.count j (s.count j + 1), salt := update s.salt j (some a), stood := update s.stood j s.store } :=
  ⟨fun i e => by
    by_cases c : i = j
    · exact c ▸ h
    · exact hs.salt i (by simpa only [update_of_ne c] using e), hs.runs, hs.joined⟩
theorem supplies_fine (salt) (c : Needs kid) (s) (q : odd ad ok c = false) (hs : Calm ok s) :
    Only (Fine ad ok) (supplies Z kid askHash askUnder salt c s) ∧
      Leaves (fun r => Calm ok r.2) (supplies Z kid askHash askUnder salt c s) := by
  obtain ⟨s, T⟩ := s
  rcases c with (c | z) | ⟨i, u⟩
  · simp only [odd, decide_eq_false_iff_not, not_or, not_exists, not_and, not_not] at q
    have step : Only (Fine ad ok) (SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) askHash askUnder c s) ∧
        Leaves (fun r => Calm ok (r.2, T))
          (SeedEngine.Specified.step kid.J.X (filling (Z.fill _)) (Z.low _) askHash askUnder c s) := by
      refine ⟨?_, Joined.Proof.Guess.leaves_via (leaves_mono (taking_leaves hs.1 q.1) fun r h => ⟨h.1, hs.2.imp_right fun n => ?_⟩) _⟩
      · have := taking_only (fill := Z.fill _) (c := c) hs.1
        unfold SeedEngine.Specified.step
        generalize taking kid.J.X (filling (Z.fill _)) c s = p at this
        induction p with
        | ret a => trivial
        | draw l f ih => exact fun b => ih b (this b)
        | ask x f ih =>
          refine only_seq ?_ fun r => ih r (this.2 r)
          rcases x with z | ⟨j, Q, u⟩
          · exact only_via (fun z => only_call (S := Fine ad ok) (x := .inl z) trivial) _
          · obtain ⟨a, b, d⟩ := this.1
            exact only_map (stream_fine ⟨hs.2.resolve_right fun n => by simp [show s.known = none from n] at b, q.2 j a, fun _ => d⟩)
      · simpa [show s.known = none from n] using h.2
    cases c
    case fix => exact absurd ⟨_, rfl⟩ q.1
    case draw j =>
      cases salt
      · exact ⟨trivial, hs⟩
      · simp only [supplies, Option.elim_some, salted]
        split
        · rename_i h
          exact ⟨fun _ => ⟨trivial, fun _ => trivial⟩, fun _ _ => ⟨inv_salt hs.1 h, hs.2⟩⟩
        · exact ⟨trivial, hs⟩
    all_goals exact ⟨only_map step.1, leaves_map.2 step.2⟩
  · exact ⟨only_map (only_fetch ..), leaves_map.2 (leaves_all (fun _ => hs) _)⟩
  · simp only [odd, decide_eq_false_iff_not, not_or, not_not] at q
    exact ⟨only_map (stream_fine ⟨q.1, q.2.1, fun fam => has_spot (Z := Z) fam q.2.2⟩), leaves_map.2 (leaves_all (fun _ => hs) _)⟩

variable {key : G.H → G.Wires}
theorem asking_odd {y : kid.J.Ask} {st : kid.J.State} (n : ¬ Names (.inr y : kid.J.Calls)) (a : ∀ i ∈ y.party, ad (kid.J.holder i))
    (h : ok ∨ ∀ j, Blank (st.party j)) : (asking H C kid key (.inr y) st).Calls (odd ad ok) 0 := by
  rw [asking_other n]
  by_cases r : Joined.Proof.Whole.Glass.Runs (.inr y : kid.J.Calls)
  · rcases h with o | b
    · refine act_quiet (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (read := gathers kid)
        (fun _ => Prog.Calls.call_zero rfl _) (by cases y <;> first | exact r.elim | rfl) fun i hi u =>
        (calls_gathers kid _ st i u).mono (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ q => ?_)))
      simpa [odd, o, a i hi, owns_of_wanted q.1] using q.2
    · obtain ⟨_, _, e, -⟩ := Joined.Proof.Whole.Glass.hostOn_blank (lift := fun c => call (R := Needs.Ans kid) (.inl c)) (H := H)
        (C := C) (pk := kid.pk) (key := key) (key' := key) (read := gathers kid) r fun i _ => b i
      rw [e]; trivial
  · rw [Joined.Proof.Whole.Glass.hostOn_other r]
    refine Prog.Calls.via (o := Joined.Proof.onEngine fun c => odd ad ok (.inl (.inl c))) (k := 1) (m := 0) (fun c => ?_)
      (host_quiet (fun z => ?_) (fun t u v e => ?_) (fun y' e i hi c hc => ?_) st)
    · rcases c with c | z
      exacts [(Prog.Calls.call _).mono (Nat.one_mul _).ge, Prog.Calls.call_zero rfl _]
    · simp [odd, IsFix, holderOf]
    · cases e; exact absurd trivial n
    · cases e
      have m : ¬ IsFix c := by rintro ⟨_, rfl⟩; cases hc
      simpa [odd, m, hc] using a i hi
theorem supplies_shut (salt) (c : Needs kid) (s) (e : earlyNeed c) (hs : Inv kid.J.X s.1 ∧ s.1.known = none) :
    Leaves (fun r => refusingNeed c r.1 ∧ Inv kid.J.X r.2.1 ∧ r.2.1.known = none) (supplies Z kid askHash askUnder salt c s) := by
  obtain ⟨s, T⟩ := s
  have u : Joined.Proof.Whole.Glass.Unopened s := ⟨hs.2, fun j => by
    by_contra c
    have := (hs.1.salt j (Option.isSome_iff_ne_none.2 c)).2
    simp [show s.known = none from hs.2] at this⟩
  rcases c with (c | z) | ⟨i, l⟩
  · have := Joined.Proof.Whole.Glass.asks_shut c e u
    cases c
    case draw j =>
      cases salt
      · exact ⟨rfl, hs⟩
      · simp only [supplies, Option.elim_some, salted]
        rw [if_neg fun h => by simp [u.1] at h]
        exact ⟨rfl, hs⟩
    case hash | start =>
      exact leaves_map.2 (Joined.Proof.Guess.leaves_via (leaves_mono this fun r h => ⟨h.1, h.2 ▸ hs⟩) _)
    all_goals exact e.elim
  · exact leaves_map.2 (leaves_all (fun _ => ⟨trivial, hs⟩) _)
  · exact leaves_map.2 (leaves_all (fun _ => ⟨trivial, hs⟩) _)

theorem serve_both {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {A : Q → Prop}
    {A' : Q' → Prop} {I : σ → Prop} (c : ∀ x s, A x → I s → Only A' (h x s) ∧ Leaves (fun r => I r.2) (h x s)) {p : Prog Q R α}
    (o : Only A p) {s : σ} (i : I s) : Only A' (p.serve h s) := by
  have seq {β γ : Type} {P : β → Prop} {p : Prog Q' R' β} {f : β → Prog Q' R' γ} (a : Only A' p) (l : Leaves P p)
      (b : ∀ x, P x → Only A' (f x)) : Only A' (p >>= f) := by
    induction p with
    | ret x => exact b x l
    | draw d k ih => exact fun y => ih y (a y) (l y)
    | ask x k ih => exact ⟨a.1, fun y => ih y (a.2 y) (l y)⟩
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (o b) i
  | ask x k ih => exact seq (c x s o.1 i).1 (c x s o.1 i).2 fun r hr => ih r.1 (o.2 r.1) hr

/-- Before streams are named nothing has happened. -/
def Sound (w : Lodger kid) : Prop :=
  Inv kid.J.X w.2.1 ∧ (w.1.known = none → w.2.1.known = none ∧ ∀ j, Blank (w.1.party j))
/-- The call names streams. -/
def Fixes {A : Mat} : Under Z A → Prop
  | .ask (.fix ..) => True
  | _ => False
/-- The party that a call is for. -/
def whose {A : Mat} : Under Z A → Option G.H
  | .draw i _ | .clock i .. => some i
  | .ask x => x.party
  | _ => none
theorem tenant_fine {x : Under Z (mat kid)} {w : Lodger kid} (s : Sound w) (a : ∀ i ∈ whose x, ad (kid.J.holder i)) :
    Only (Fine ad (w.1.known ≠ none)) (tenant Z H C kid askHash askUnder key x w) ∧
      Leaves (fun r => Sound r.2 ∧ (r.2.1.known = w.1.known ∨ Fixes x ∧ w.1.known = none) ∧ (Fixes x → r.2.1.known ≠ none))
        (tenant Z H C kid askHash askUnder key x w) := by
  have calm : Calm (w.1.known ≠ none) w.2 := ⟨s.1, (ne_or_eq _ _).imp_right fun k => (s.2 k).1⟩
  have run {y : kid.J.Ask} (n : ¬ Names (.inr y : kid.J.Calls)) (a : ∀ i ∈ y.party, ad (kid.J.holder i)) (salt) :
      let p := (asking H C kid key (.inr y) w.1).serve (supplies Z kid askHash askUnder salt) w.2
      Only (Fine ad (w.1.known ≠ none)) p ∧ Leaves (fun r => Sound (r.1.2, r.2) ∧ r.1.2.known = w.1.known) p := by
    have o := only_of_calls (asking_odd (H := H) (C := C) (key := key) n a
      ((ne_or_eq w.1.known none).imp_right fun k => (s.2 k).2))
    have same := leaves_serve_result (leaves_mono (asking_frame (H := H) (C := C) (key := key) (.inr y) w.1)
      fun _ f => f.2.1.resolve_right fun h => n h.1) (supplies Z kid askHash askUnder salt) w.2
    refine ⟨serve_both (supplies_fine salt) o calm, ?_⟩
    by_cases k : w.1.known = none
    · exact leaves_mono (leaves_and same ((asking_blank (H := H) (C := C) (key := key) n (s.2 k).2).serve
        (I := fun s => Inv kid.J.X s.1 ∧ s.1.known = none) (supplies_shut salt) ⟨s.1, (s.2 k).1⟩))
        fun r h => ⟨⟨h.2.2.1, fun _ => ⟨h.2.2.2, h.2.1⟩⟩, h.1⟩
    · exact leaves_mono (leaves_and same (leaves_serve (fun x s q i => (supplies_fine salt x s q i).2) o calm))
        fun r h => ⟨⟨h.2.1, fun e => absurd (h.1.symm.trans e) k⟩, h.1⟩
  cases x with
  | hash z => exact ⟨⟨trivial, fun _ => trivial⟩, fun _ => ⟨s, .inl rfl, nofun⟩⟩
  | oracle z => exact ⟨only_map (only_fetch ..), leaves_map.2 (leaves_all (fun _ => ⟨s, .inl rfl, nofun⟩) _)⟩
  | draw i z =>
    have := run (y := .draw i) id a (some z)
    exact ⟨only_map this.1, leaves_map.2 (leaves_mono this.2 fun _ h => ⟨h.1, .inl h.2, nofun⟩)⟩
  | ask y =>
    by_cases n : Names (.inr y : kid.J.Calls)
    · obtain ⟨_, _, _, e⟩ := names_fix n
      cases e
      simp only [tenant, asking, Setup.hostOn, Setup.host]
      split
      · rename_i k
        exact ⟨trivial, ⟨s.1.dressed _ fun _ => rfl, nofun⟩, .inr ⟨trivial, k⟩, fun _ => nofun⟩
      · rename_i k
        exact ⟨trivial, s, .inl rfl, fun _ => k⟩
    · have := run n a none
      exact ⟨only_map this.1, leaves_map.2 (leaves_mono this.2 fun _ h => ⟨h.1, .inl h.2, fun f => by
        cases y <;> first | exact f.elim | exact absurd trivial n⟩)⟩
  | clock i b u =>
    refine ⟨only_map ?_, leaves_map.2 (leaves_all (fun _ => ⟨s, .inl rfl, nofun⟩) _)⟩
    cases (w.1.party i).books[b]? with
    | none => trivial
    | some K =>
      simp only [Option.elim_some, clocked]
      split
      · rename_i t e
        split
        · rename_i due
          refine only_map (stream_fine ⟨calm.2.resolve_right fun k => ?_, a i rfl, fun _ => due.1⟩)
          have : w.2.1.known.isSome := by
            unfold realStage at e
            split at e
            · exact (s.1.runs _ _ _ (.inl ‹_›)).2.1
            · exact (s.1.runs _ _ _ (.inr ‹_›)).2.1
            · cases e
          simp [show w.2.1.known = none from k] at this
        · trivial
      · trivial
end ExactSeeds.SlotBatch.Joined.Specified.Proof.Cells
