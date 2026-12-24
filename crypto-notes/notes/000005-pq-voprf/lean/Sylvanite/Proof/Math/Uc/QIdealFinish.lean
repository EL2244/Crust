import Sylvanite.Proof.Math.Uc.QIdealBase
import Sylvanite.Spec.Lemmas.Eqns.Spec.Uc.QWrap
/-! The delivery of a response, in both worlds. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Model
open Sylvanite.Comp hiding pure
variable {Q O Leak : Type} {R : Q → Type} [Fintype O] [Nonempty O] {S : Scheme Q R Leak} {K : Kit S O}
  {M : Model Q R} {Q' : Type} {R' : Q' → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] {X : Final.Simulator M (rom Q' R') Leak} {lim : ℕ∞} {α β γ : Type}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {v : Bool} {T : Triple → O}

variable {ex : ℕ → Bytes → ℕ} {hs : List Triple} {f₀ F : Fn} {s : PSt X} {n : Inner (O := O) X}
  {u : Tr Q R}

theorem values_lift (i t) (xs : List Bytes) (h : RM S T ex hs f₀ s n F u) :
    Lift (fun o o' => DM S ex hs o.2 ∨ none ∈ o.1 ∨ (o.1 = xs.map (fun x => some (K.bytes (T (i, t, x)))) ∧
        RM S T ex hs f₀ o.2 o'.1.1 o'.1.2 o'.2 ∧ s.1.1.given ⊆ o.2.1.1.given ∧
        ∀ x ∈ xs, (i, t, x) ∈ o.2.1.1.given)) 0
      (evS K X T (xs.mapM fun x => Prod.snd <$> srv (M := M) (.value i t x)) s)
      (exU K T (permits (S := S) X i t (xs.map List.length) n) F u) := by
  induction xs generalizing s n F u with
  | nil => exact .pure (.inr (.inr ⟨rfl, h, fun _ a => a, by simp⟩))
  | cons x xs ih =>
    rw [List.mapM_cons, List.map_cons]
    erw [evS_bind, exU_bind, evS_map, evS_srv]
    simp only [Scheme.idealCallO, exP_bind, PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
      Function.comp_def]
    refine zero_add (0 : ℝ≥0∞) ▸ (RM.step h (.inr (.permit i t x.length))).bind ?_
    rintro a - c - (e | ⟨-, r⟩)
    · refine Lift.of_forall fun o ho _ _ => .inl ?_
      obtain ⟨d, hd, ho⟩ := (PMF.mem_support_bind_iff _ _ _).1 ho
      refine ((Keeps.values i t xs).bind fun _ => .pure _) _ _ _ ?_ o ho
      split_ifs at hd <;> simp [PMF.pure_map] at hd <;> subst hd <;> exact e
    split_ifs
    · refine Lift.of_forall fun o ho _ _ => .inr (.inl ?_)
      simp only [exP_pure, PMF.pure_bind, evS_bind, evS_pure', PMF.mem_support_bind_iff,
        PMF.support_pure, Set.mem_singleton_iff] at ho
      obtain ⟨d, -, rfl⟩ := ho
      exact .head _
    · simp only [exP_map, exP_read, PMF.pure_map, PMF.pure_bind, evS_bind, evS_pure']
      have r' : ∀ g, RM S T ex hs f₀
          (({ s.1.1 with given := (i, t, x) :: s.1.1.given }, a.1.2), a.2, g) c.1.1.2 c.1.2 c.2 := fun _ =>
        ⟨(r False).1, (r False).2.book rfl rfl rfl rfl (List.subset_cons_self ..) fun _ a => a⟩
      refine Lift.map_left (Lift.mono (ih (r' _)) ?_ le_rfl)
      rintro o o' (e | e | ⟨e, r, g, m⟩)
      exacts [.inl e, .inr (.inl (.tail _ e)), .inr (.inr ⟨congrArg _ e, r,
        fun _ a => g (.tail _ a), List.forall_mem_cons.2 ⟨g (.head _), m⟩⟩)]

theorem evW_reads (i : ℕ) (t : Bytes) (xs : List Bytes) (u : Tr Q R) : ∃ w, evW K T
    (((xs.map fun _ => Index.own i).zip xs).mapM fun p => (Wr K).bytes <$> read (p.1, t, p.2)) u =
      PMF.pure (xs.map fun x => K.bytes (T (i, t, x)), u.1, w) ∧
      ∀ m ∈ w, m ∈ u.2 ∨ ∃ x ∈ xs, m = (.own i, t, x) := by
  induction xs generalizing u with
  | nil => exact ⟨u.2, rfl, fun _ => .inl⟩
  | cons x xs ih =>
    obtain ⟨w, e, hw⟩ := ih (u.1, (.own i, t, x) :: u.2)
    refine ⟨w, ?_, fun m hm => ?_⟩
    · rw [List.map_cons, List.zip_cons_cons, List.mapM_cons, evW_bind, evW_map, evW_read, PMF.pure_map,
        PMF.pure_bind, evW_bind, e, PMF.pure_bind]
      rfl
    · rcases hw m hm with a | ⟨y, a, e⟩
      · exact (List.mem_cons.1 a).elim (fun e => .inr ⟨x, .head _, e⟩) .inl
      · exact .inr ⟨y, .tail _ a, e⟩

theorem touch_all (i : ℕ) (t : Bytes) (xs : List Bytes) (o : Outer S) :
    xs.foldl (fun s x => s.touch (i, t, x)) o =
      { o with off := o.off || xs.any fun x => (i, t, x) ∈ o.low.2 } := by
  induction xs generalizing o with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [Outer.touch, Bool.or_assoc]; rfl

theorem countP_lookup {A : Type} (p : ℕ × A → Bool) {l : List (ℕ × A)} (hn : (l.map Prod.fst).Nodup)
    {j w} (h : l.lookup j = some w) :
    l.countP p = (l.filter (·.1 ≠ j)).countP p + if p (j, w) then 1 else 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    obtain ⟨k, z⟩ := a
    rw [List.map_cons, List.nodup_cons] at hn
    by_cases e : j = k
    · subst e
      obtain rfl : z = w := by simpa using h
      have : l.filter (·.1 ≠ j) = l := List.filter_eq_self.2 fun a ha => by
        simpa using fun e : a.1 = j => hn.1 (List.mem_map.2 ⟨a, ha, e⟩)
      rw [List.filter_cons_of_neg (by simp), this, List.countP_cons]
    · rw [List.lookup_cons, show (j == k) = false by simpa using e] at h
      rw [List.filter_cons_of_pos (by simpa using Ne.symm e), List.countP_cons, List.countP_cons, ih hn.2 h]
      omega

theorem exS_put {c c' : Core S} (hn : (c.sessions.map Prod.fst).Nodup) {j w w'}
    (h : c.sessions.lookup j = some w) (hc : c'.sessions = (c.put j w').sessions)
    (hi : w'.i = w.i) (ht : w'.tag = w.tag) :
    (w'.reply.isSome = w.reply.isSome → exS c' = exS c) ∧ (w'.reply.isSome → w.reply = none →
      exS c' = fun i t => exS c i t + if (i, t) = (w.i, w.tag) then S.nOut else 0) := by
  constructor
  · intro e; funext i t
    rw [exS, exS, cntS, cntS, hc, countP_lookup _ hn h, Core.put, List.countP_cons, hi, ht, e]
  · intro e e'; funext i t
    rw [exS, exS, cntS, cntS, hc, countP_lookup _ hn h, Core.put, List.countP_cons, hi, ht, e, e']
    by_cases x : (i, t) = (w.i, w.tag)
    · cases x; simp [Nat.mul_add]
    · simp [x, Ne.symm x]

theorem Rel.spend {b f g w} (h : Rel S T ex hs f₀ b f g F w) (i : ℕ) (t : Bytes) :
    match F.spend i t S.nOut with
    | some G => Rel S T (fun j r => ex j r + if (j, r) = (i, t) then S.nOut else 0) hs f₀ b f g G w
    | none => Doom S (fun j r => ex j r + if (j, r) = (i, t) then S.nOut else 0) hs b f := by
  unfold Fn.spend
  split_ifs with c z
  · refine { h with tick := fun j hj r => ?_ }
    have : (j, r) ≠ (i, t) := fun e => hj (by cases e; exact (h.corrupt_iff _).1 c)
    simpa [this] using h.tick j hj r
  · have c' := fun a => c ((h.corrupt_iff i).2 a)
    refine ⟨i, c', t, ?_⟩
    have := h.tick i c' t
    simp only [if_true]; omega
  · refine { h with fn := by rw [h.fn], tick := fun j hj r => ?_ }
    have := h.tick j hj r
    by_cases e : (j, r) = (i, t)
    · cases e; simp only [if_true]; omega
    · simp only [e, if_false]; omega

variable (K) in
/-- Finalize; if it accepts, the comparison with the known reply, or else the tests. -/
noncomputable def finCore (w : Own S.St) (resp : Bytes) :
    M.Adv Low (Low.Ans Leak) ((Leak × S.St) × Option Bool) :=
  alone (hon (S.finalize w.st resp)) >>= fun o => match o.1.2 with
    | none => pure ((o.1.1, o.2), none)
    | some ys => (fun b => ((o.1.1, o.2), some b)) <$> match w.reply with
      | some a => pure (decide (resp = a))
      | none => tests w ys

variable (K) in
def finPost (c : Core S) (j : ℕ) (w : Own S.St) (resp : Bytes) : (Leak × S.St) × Option Bool →
    (SimQ.finish j resp).Ans Leak × Core S
  | (a, none) => (([K.relenFin w.lens a.1], none), c.put j { w with st := a.2 })
  | (a, some ok) => (([K.relenFin w.lens a.1], some (w.lens.map fun _ => none)),
      { c.put j { w with st := a.2, reply := some (w.reply.getD resp) } with failed := c.failed || !ok })

theorem core_finish {c : Core S} {j w} (h : c.sessions.lookup j = some w) (resp) :
    core (M := M) K (.finish j resp) c = finPost K c j w resp <$> finCore w resp := by
  simp only [core, h, finCore, map_bind]
  congr 1; funext ⟨⟨l, ys⟩, st⟩
  cases ys with
  | none => rfl
  | some ys => cases e : w.reply <;> simp only [finPost, map_def, bind_assoc', pure_bind', e] <;> rfl

theorem quiet_finCore {w : Own S.St} (h : ∀ x ∈ w.xs, (w.i, w.tag, x) ∈ hs) (resp) :
    Mild hs (finCore (M := M) w resp) := by
  refine (Mild.alone _).bind fun o => ?_
  split
  · exact .pure _
  · refine Mild.map ?_ _
    split
    exacts [.pure _, .tests h _]

theorem settle_none {f : Fn} {e : Session} {i resp} (pre) (ho : f.owner e.ref = some i)
    (h : ((i, e.tag, e.req), resp) ∉ f.answers) : f.settle pre v e resp none = none := by
  simp [Fn.settle, ho, h]

theorem settle_some {f : Fn} {e : Session} {i resp} (pre) (ho : f.owner e.ref = some i) :
    f.settle pre v e resp (some (e.inputs.map fun _ => none)) =
      (if f.served pre i e.tag (pre e.req) then some f else f.spend i e.tag e.inputs.length).map
        (e.inputs.map fun _ => .own i, ·) := by
  simp only [Fn.settle, ho, ite_self, Option.bind_eq_bind, Option.bind_some]
  simp [guard, Fn.index, ho]
  split_ifs <;> simp [Option.map_eq_bind]

theorem alike_finish (j resp) : Answered K X lim v T (.cli (.finish j resp)) := by
  intro o s n F u hb hi h
  obtain ⟨tk, rfl⟩ := h.fn
  simp only [outer, functionality]
  cases he : o.f.sessions[j]?.join with
  | none => exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  | some e =>
  obtain ⟨w, hw, ho, ht, hr, hl, hlen, hsv⟩ := hi.sess j e he
  dsimp only
  by_cases hl' : lim ≤ o.f.rejected
  · simp only [hl', if_true]; exact .pure (.inr (.inr (.inr ⟨rfl, rfl, h⟩)))
  simp only [hl', if_false]
  have mem : (j, w) ∈ o.core.sessions := by
    obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hw
    simp [e]
  rw [evS_bind, evS_run, evW_bind, evW_sim]
  erw [exU_bind, onInner_eq]
  rw [core_finish hw]
  simp only [wrap_map, sim_map, evS_map, exU_map, PMF.map_comp, PMF.bind_map, PMF.map_bind, PMF.bind_bind,
    Function.comp_def]
  refine zero_add (0 : ℝ≥0∞) ▸ ((quiet_finCore (hi.points _ mem) resp).lift o.low h).bind ?_
  rintro ⟨⟨⟨a, ok⟩, _⟩, s'⟩ - ⟨⟨⟨_, n'⟩, F'⟩, u'⟩ - ⟨rfl, r⟩
  have ho₀ : o.f.keys.idxOf? (some e.ref) = some w.i := ho
  cases ok with
  | none =>
    have ex := (exS_put (c' := o.core.put j { w with st := a.2 }) hi.nodup hw rfl rfl rfl).1 rfl
    rcases r with r | ⟨rfl, r⟩
    · exact Lift.of_forall fun y hy _ _ => by
        obtain rfl : y = _ := by simpa [finPost] using hy
        exact .inr (.inr (.inl (ex ▸ r)))
    obtain ⟨tk', rfl⟩ := r.fn
    simp only [finPost, evS_pure', exU_pure', PMF.pure_bind, Fn.owner, ho₀]
    by_cases fo : e.isOpen = true ∧ ((w.i, e.tag, e.req), resp) ∈ o.f.answers
    · exact Lift.of_forall fun y hy _ _ => by
        obtain rfl : y = _ := by simpa using hy
        exact .inl (by simp [Outer.Bad, fo])
    have : (if e.isOpen = true then Fn.settle S.reqId { o.f with
        sessions := o.f.sessions.set j (some { e with isOpen := false }), tickets := tk' } v e resp none
        else none) = none := by
      split_ifs with op
      exacts [settle_none _ ho fun a => fo ⟨op, a⟩, rfl]
    simp only [this, evW_pure']
    exact .pure (.inr (.inr (.inr ⟨rfl, rfl, ex ▸ r.set rfl rfl⟩)))
  | some ok =>
    obtain ⟨ex, ex'⟩ := exS_put (c' := { o.core.put j { w with
      st := a.2, reply := some (w.reply.getD resp) } with failed := o.core.failed || !ok }) hi.nodup hw rfl rfl rfl
    generalize hc : ({ o.core.put j { w with st := a.2, reply := some (w.reply.getD resp) } with
      failed := o.core.failed || !ok } : Core S) = c' at ex ex'
    have dm : ∀ {s : PSt X}, DM S (exS o.core) o.low.2 s → DM S (exS c') o.low.2 s := by
      rintro s ⟨i, h1, t, h2⟩
      refine ⟨i, h1, t, h2.trans_le ?_⟩
      cases hh : w.reply with
      | none => rw [ex' rfl hh]; exact Nat.add_le_add_left (Nat.le_add_right ..) _
      | some _ => rw [ex (by simp [hh])]
    have tk₀ : e.inputs.take S.nOut = e.inputs := List.take_of_length_le hlen.le
    simp only [finPost, Fn.owner, ho₀, hc, touch_all, tk₀, evS_bind, evS_pure']
    refine Lift.map_left ?_
    rcases r with r | ⟨rfl, r⟩
    · exact Lift.of_forall fun y hy _ _ => .inr (.inr (.inl (dm (Keeps.values _ _ _ _ _ _ r y hy))))
    by_cases op : e.isOpen = true
    swap
    · exact Lift.of_forall fun y hy _ _ => .inl (by simp [Outer.Bad, op])
    by_cases tc : ∃ x ∈ e.inputs, (w.i, e.tag, x) ∈ o.low.2
    · exact Lift.of_forall fun y hy _ _ => .inl (by simp [Outer.Bad, tc])
    have lk : ∀ z, (o.core.put j z).sessions.lookup j = some z := fun z => by simp [Core.put]
    have tk₁ : w.lens.take S.nOut = e.inputs.map List.length := by
      rw [hl]; exact List.take_of_length_le (by simp [hlen])
    have ls : (w.lens.map fun _ => (none : Option Bytes)) = e.inputs.map fun _ => none := by
      rw [hl, List.map_map]; rfl
    dsimp only
    rw [hc, lk]
    simp only [tk₁, ls, exU_map, PMF.bind_map, Function.comp_def, op, if_true, ht]
    rw [← PMF.bind_pure (evS ..)]
    refine zero_add (0 : ℝ≥0∞) ▸ (values_lift w.i e.tag e.inputs r).bind ?_
    rintro ⟨ys, s₂⟩ - ⟨⟨n₂, F₂⟩, u₂⟩ - (d | d | ⟨rfl, r, -, gv⟩)
    · exact Lift.of_forall fun y hy _ _ => by
        obtain rfl : y = _ := by simpa using hy
        exact .inr (.inr (.inl (dm d)))
    · exact Lift.of_forall fun y hy _ _ => by
        obtain rfl : y = _ := by simpa using hy
        exact .inl (by simp [Outer.Bad, show none ∈ ys from d])
    obtain ⟨tk', rfl⟩ := r.fn
    have r₁ := r.set (f₁ := { o.f with sessions := o.f.sessions.set j (some { e with isOpen := false }) })
      rfl rfl
    obtain ⟨m, em, hm⟩ := evW_reads (K := K) (T := T) w.i e.tag e.inputs u₂
    have fin : ∀ {f₁} G, Rel S T (exS c') o.low.2 f₁ s₂.1.1 s₂.1.2.2 n₂.2 G u₂.2 →
        RM S T (exS c') o.low.2 f₁ s₂ n₂ G (u₂.1, m) := fun G g => ⟨r₁.1, { g with
      trace := fun p hp => (hm p hp).elim (g.trace p) fun ⟨x, hx, q⟩ => ⟨(w.i, e.tag, x),
        .inl ⟨q, fun a => tc ⟨x, hx, g.hid _ a⟩, .inr (.inr (.inl (gv x hx)))⟩⟩ }⟩
    dsimp only
    rw [settle_some _ (i := w.i) (by exact ho)]
    rw [ht, hr] at hsv
    cases hh : w.reply with
    | some z =>
      have sv := (hsv op).1 (by simp [hh])
      rw [if_pos (by exact sv)]
      simp only [Option.map_some, evW_map, em, PMF.pure_map]
      exact .pure (.inr (.inr (.inr ⟨by simp, rfl, fin _ (ex (by simp [hh]) ▸ r₁.2)⟩)))
    | none =>
      have sv : ¬ _ := fun a => by simpa [hh] using (hsv op).2 a
      have sp := r₁.2.spend w.i e.tag
      rw [if_neg (by exact sv), hlen]
      rw [← ht, ← ex' rfl hh, ht] at sp
      split at sp <;> rename_i q <;> erw [q]
      · simp only [Option.map_some, evW_map, em, PMF.pure_map]
        exact .pure (.inr (.inr (.inr ⟨by simp, rfl, fin _ sp⟩)))
      · exact Lift.of_forall fun y hy _ _ => by
          obtain rfl : y = _ := by simpa using hy
          exact .inr (.inr (.inl sp))

end Sylvanite.Final.Uc.Wrap
