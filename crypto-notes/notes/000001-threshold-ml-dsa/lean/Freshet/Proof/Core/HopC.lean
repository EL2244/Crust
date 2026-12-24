import Freshet.Proof.Core.Games
/-! # From the game that draws `v` at showing to the game that draws it at binding

Both games draw the value `v` of each slot once and read it first when the slot is bound, so the draw may move. The step
goes through banks of values drawn at the start (`ShortLived.Steps.ahead_same`). -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function

variable {S : Signer}

/-- The state with the values of unbound slots forgotten. -/
def eraseV (st : W) : W :=
  { st with slots := fun k => (st.slots k).map fun e => if e.bound.isNone then { e with v := none } else e }

/-- The game that draws at showing, and the one that draws at binding, read one bank: the second has forgotten the values of
unbound slots, which the first holds as the bank's. -/
def RelCD (bank : Fin S.cap → Out) (sC sD : W) : Prop :=
  sD = eraseV sC ∧ ∀ k e, sC.slots k = some e → e.bound = none → e.v = some (bankAt S bank k)

theorem eraseV_hides (st : W) (x : Bytes) : (eraseV st).Hides x ↔ st.Hides x := by
  unfold W.Hides eraseV
  constructor
  · rintro ⟨k, e, h, hx⟩
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨e0, h0, rfl⟩ := h
    refine ⟨k, e0, h0, ?_⟩
    split at hx <;> exact hx
  · rintro ⟨k, e, h, hx⟩
    refine ⟨k, if e.bound.isNone then { e with v := none } else e, by simp [h], ?_⟩
    split <;> exact hx

/-- The view of `H` on related states gives one answer and related states. -/
theorem along_look {bank : Fin S.cap → Out} {sC sD : W} (h : RelCD (S := S) bank sC sD) (x : Bytes) :
    Along (RelCD (S := S) bank) (look sC x) (look sD x) := by
  obtain ⟨rfl, hv⟩ := h
  unfold look
  have ht : (eraseV sC).table = sC.table := rfl
  have ho : (eraseV sC).own = sC.own := rfl
  rw [ht, ho]
  split
  · exact Along.pure ⟨rfl, hv⟩
  · by_cases hh : sC.Hides x
    · rw [if_pos hh, if_pos ((eraseV_hides sC x).2 hh)]
      split
      · exact Along.pure ⟨rfl, hv⟩
      · exact Along.seq _ fun v => Along.pure ⟨rfl, hv⟩
    · rw [if_neg hh, if_neg (fun c => hh ((eraseV_hides sC x).1 c))]
      exact Along.map _ ⟨rfl, hv⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

theorem Along.bind' {σ τ α β : Type} {Rel : σ → τ → Prop} {q : Prg (α × σ)} {q' : Prg (α × τ)}
    {f : α × σ → Prg (β × σ)} {f' : α × τ → Prg (β × τ)} (h : Along Rel q q')
    (hf : ∀ r s t, Rel s t → Along Rel (f (r, s)) (f' (r, t))) : Along Rel (q >>= f) (q' >>= f') := fun F F' e => by
  simp only [LawfulMonad.bind_assoc]
  exact h (fun r => f r >>= F) (fun r => f' r >>= F') fun r s t hr => hf r s t hr F F' e

/-- The slot as the game that draws at binding keeps it. -/
def eraseSlot (e : WSlot) : WSlot := if e.bound.isNone then { e with v := none } else e

theorem eraseV_slots (st : W) (k : ℕ) : (eraseV st).slots k = (st.slots k).map eraseSlot := rfl

theorem eraseV_update (st : W) (k : ℕ) (e : WSlot) :
    eraseV { st with slots := update st.slots k (some e) } =
      { eraseV st with slots := update (eraseV st).slots k (some (eraseSlot e)) } := by
  unfold eraseV; congr 1; funext i
  by_cases h : i = k
  · subst h; simp [eraseSlot]
  · simp [update_of_ne h]

theorem relCD_update {bank : Fin S.cap → Out} {sC : W} (h : RelCD (S := S) bank sC (eraseV sC)) (k : ℕ) (e : WSlot)
    (he : e.bound = none → e.v = some (bankAt S bank k)) :
    RelCD (S := S) bank { sC with slots := update sC.slots k (some e) }
      { eraseV sC with slots := update (eraseV sC).slots k (some (eraseSlot e)) } := by
  refine ⟨(eraseV_update sC k e).symm, fun i e' hi hb => ?_⟩
  by_cases c : i = k
  · subst c; simp at hi; subst hi; exact he hb
  · simp only [update_of_ne c] at hi; exact h.2 i e' hi hb
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

@[simp] theorem eraseSlot_bound (e : WSlot) : (eraseSlot e).bound = e.bound := by unfold eraseSlot; split <;> rfl
@[simp] theorem eraseSlot_u (e : WSlot) : (eraseSlot e).u = e.u := by unfold eraseSlot; split <;> rfl
@[simp] theorem eraseSlot_g (e : WSlot) : (eraseSlot e).g = e.g := by unfold eraseSlot; split <;> rfl
@[simp] theorem eraseSlot_y (e : WSlot) : (eraseSlot e).y = e.y := by unfold eraseSlot; split <;> rfl

/-- The binding's first part on related states. -/
theorem along_bindPre {bank : Fin S.cap → Out} {sC sD : W} (h : RelCD (S := S) bank sC sD) (a : Rho × Mat)
    (t : Vec 6 Fq) (msg : Bytes) : Along (RelCD (S := S) bank) (bindPre a t msg sC) (bindPre a t msg sD) := by
  unfold bindPre
  refine Along.seq _ fun salt => Along.bind' (along_look h _) ?_
  intro r1 s1 s1' h1
  refine Along.bind' (along_look h1 _) ?_
  intro r2 s2 s2' h2
  exact Along.pure h2

/-- **Each step keeps the relation**: the game that draws at showing and the one that draws at binding, on one bank. -/
theorem along_CD (a : Rho × Mat) (o₀ : S.Off) (bank : Fin S.cap → Out) (x : Move S.X S.Off) (sC sD : W)
    (h : RelCD (S := S) bank sC sD) :
    Along (RelCD (S := S) bank) (host S a o₀ true false false (some bank) x sC) (host S a o₀ false false false (some bank) x sD) := by
  have h0 := h
  obtain ⟨rfl, hv⟩ := h
  cases x with
  | hash y => exact along_look h0 y
  | key r o =>
    obtain ⟨s, t, r', tb, ow, sl⟩ := sC
    cases t with
    | none => exact Along.pure ⟨rfl, hv⟩
    | some _ => exact Along.pure ⟨rfl, hv⟩
  | «show» k g =>
    obtain ⟨s, t, r', tb, ow, sl⟩ := sC
    cases t with
    | none => exact Along.pure h0
    | some t =>
      have htD : (eraseV ⟨s, some t, r', tb, ow, sl⟩).t = some t := rfl
      rcases hs : sl k with _ | e
      · have hD : (eraseV ⟨s, some t, r', tb, ow, sl⟩).slots k = none := by simp [eraseV_slots, hs]
        simp only [host, showing, hs, hD, htD]
        split
        · refine Along.seq _ fun c => ?_
          simp only [fresh, if_true, Bool.false_eq_true, if_false, map_pure, pure_bind, showPost]
          exact Along.of_same (Prog.Same.refl _) (Prog.Same.of_eq (by simp [eraseSlot, eraseV]))
            (Along.pure (relCD_update h0 k _ fun _ => rfl))
        · exact Along.pure h0
      · have hD : (eraseV ⟨s, some t, r', tb, ow, sl⟩).slots k = some (eraseSlot e) := by simp [eraseV_slots, hs]
        simp only [host, showing, hs, hD, htD]; exact Along.pure h0
  | bind k msg w1 =>
    obtain ⟨s, t, r', tb, ow, sl⟩ := sC
    cases t with
    | none => exact Along.pure h0
    | some t =>
      have htD : (eraseV ⟨s, some t, r', tb, ow, sl⟩).t = some t := rfl
      rcases hs : sl k with _ | e
      · have hD : (eraseV ⟨s, some t, r', tb, ow, sl⟩).slots k = none := by simp [eraseV_slots, hs]
        simp only [host, common, hs, hD, htD]; exact Along.pure h0
      · have hD : (eraseV ⟨s, some t, r', tb, ow, sl⟩).slots k = some (eraseSlot e) := by simp [eraseV_slots, hs]
        simp only [host, common, hs, hD, htD, eraseSlot_bound]
        rcases hb : e.bound with _ | bb
        · have hev : e.v = some (bankAt S bank k) := hv k e hs hb
          have hed : (eraseSlot e).v = none := by simp [eraseSlot, hb]
          simp only [hev, hed, fresh, Bool.and_false, Bool.false_and, Bool.not_false, pure_bind]
          refine Along.bind' (along_bindPre h0 a t msg) ?_
          intro c s2 s2' h2
          obtain ⟨rfl, hv2⟩ := h2
          simp only [bindPost, if_true, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
          refine Along.seq _ fun u => Along.of_same (Prog.Same.refl _) (Prog.Same.of_eq ?_) (Along.pure ⟨rfl, ?_⟩)
          · congr 2
            unfold eraseV; congr 1; funext i
            by_cases c' : i = k
            · subst c'; simp [eraseSlot, hb]
            · simp [update_of_ne c']
          · intro i e' hi hb'
            by_cases c' : i = k
            · subst c'; simp at hi; subst hi; simp at hb'
            · simp only [update_of_ne c'] at hi; exact hv2 i e' hi hb'
        · exact Along.pure h0
  | answer k =>
    obtain ⟨s, t, r', tb, ow, sl⟩ := sC
    rcases hs : sl k with _ | e
    · have hD : (eraseV ⟨s, t, r', tb, ow, sl⟩).slots k = none := by simp [eraseV_slots, hs]
      simp only [host, common, hs, hD]; exact Along.pure h0
    · have hD : (eraseV ⟨s, t, r', tb, ow, sl⟩).slots k = some (eraseSlot e) := by simp [eraseV_slots, hs]
      have hiff : (∀ i ≤ k, ((eraseV ⟨s, t, r', tb, ow, sl⟩).slots i).isSome) ↔ ∀ i ≤ k, (sl i).isSome := by
        simp [eraseV_slots]
      simp only [host, common, hs, hD, eraseSlot_bound, eraseSlot_g, eraseSlot_y, eraseSlot_u]
      by_cases c : e.bound.isSome ∧ ∀ i ≤ k, (sl i).isSome
      · rw [if_pos c, if_pos ⟨c.1, hiff.2 c.2⟩]
        refine Along.of_same (Prog.Same.refl _) (Prog.Same.of_eq ?_) (Along.pure ⟨rfl, ?_⟩)
        · congr 2
          unfold eraseV; congr 1; funext i
          by_cases c' : i = k
          · subst c'; simp only [update_self, Option.map_some]
            unfold eraseSlot; split <;> rfl
          · simp [update_of_ne c']
        · intro i e' hi hb'
          by_cases c' : i = k
          · subst c'; simp at hi; subst hi; exact hv _ e hs hb'
          · simp only [update_of_ne c'] at hi; exact hv i e' hi hb'
      · rw [if_neg c, if_neg (fun c2 => c ⟨c2.1, hiff.1 c2.2⟩)]
        exact Along.pure h0
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

theorem same_right_leaves {Q α β : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} {f f' : α → Prog Q R β}
    (hp : Leaves P p) (e : ∀ a, P a → (f a).Same (f' a)) : (p >>= f).Same (p >>= f') := fun σ h s => by
  rw [lawWith_seq, lawWith_seq]; exact bind_congr_support _ fun r hr => e r.1 (lawWith_leaves hp s r hr) σ h r.2

theorem along_refl {σ α : Type} {Rel : σ → σ → Prop} {p : Prg (α × σ)} (hp : Leaves (fun r => Rel r.2 r.2) p) :
    Along Rel p p := fun F F' e => same_right_leaves hp fun r hr => e r.1 r.2 r.2 hr

/-- Every shown slot holds its value. -/
def FullV (st : W) : Prop := ∀ k e, st.slots k = some e → e.v.isSome
/-- Slot `i` is shown and holds its value. -/
def FullAt (i : ℕ) (st : W) : Prop := ∃ e, st.slots i = some e ∧ e.v.isSome

theorem bankAt_const (b : Out) {k : ℕ} (hk : k < S.cap) : bankAt S (fun _ => b) k = b := by simp [bankAt, hk]
theorem bankAt_lt (bank : Fin S.cap → Out) {k : ℕ} (hk : k < S.cap) : bankAt S bank k = bank ⟨k, hk⟩ := by
  simp [bankAt, hk]
theorem bankAt_update (bank : Fin S.cap → Out) (i : Fin S.cap) (b : Out) {k : ℕ} (hk : k ≠ i.val) :
    bankAt S (update bank i b) k = bankAt S bank k := by
  unfold bankAt; split
  · rename_i h; rw [update_of_ne]; intro c; exact hk (congrArg Fin.val c)
  · rfl

/-- The look keeps the slots. -/
theorem look_leaves (st : W) (x : Bytes) : Leaves (fun r : Out × W => r.2.slots = st.slots ∧ r.2.t = st.t) (look st x) := by
  unfold look
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split
      · exact ⟨rfl, rfl⟩
      · exact fun _ => ⟨rfl, rfl⟩
    · exact leaves_map _ fun _ => ⟨rfl, rfl⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

/-- One step's effect on the slots: a shown slot stays shown and keeps a drawn value, and a new slot is below `cap`, was not
shown, and holds a value exactly when `vNow`. -/
def StepOK (S : Signer) (vNow : Bool) (st st' : W) : Prop :=
  (∀ k e, st.slots k = some e → ∃ e', st'.slots k = some e' ∧ (e.v.isSome → e'.v.isSome)) ∧
  (∀ k e', st'.slots k = some e' → (∃ e, st.slots k = some e) ∨ (k < S.cap ∧ st.slots k = none ∧ e'.v.isSome = vNow))

theorem leaves_weaken {Q α : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (hP : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hP a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)

theorem fresh_leaves (src : Option (Fin S.cap → Out)) (k : ℕ) (vNow : Bool) :
    Leaves (fun v : Option Out => v.isSome = vNow)
      (if vNow then some <$> fresh S src k else pure none : Prg (Option Out)) := by
  cases vNow
  · exact rfl
  · simp only [if_true]; exact leaves_map _ fun _ => rfl

theorem stepOK_refl (vNow : Bool) (st : W) : StepOK S vNow st st :=
  ⟨fun k e h => ⟨e, h, id⟩, fun k e' h => .inl ⟨e', h⟩⟩
theorem stepOK_of_slots {vNow : Bool} {st st' : W} (h : st'.slots = st.slots) : StepOK S vNow st st' := by
  refine ⟨fun k e hk => ⟨e, by rw [h]; exact hk, id⟩, fun k e' hk => .inl ⟨e', by rw [← h]; exact hk⟩⟩
theorem stepOK_update {vNow : Bool} {st st' : W} (h : st'.slots = st.slots) (k : ℕ) (e : WSlot) (e' : WSlot)
    (hk : st.slots k = some e) (hv : e.v.isSome → e'.v.isSome) :
    StepOK S vNow st { st' with slots := update st'.slots k (some e') } := by
  refine ⟨fun i ei hi => ?_, fun i ei hi => ?_⟩
  · by_cases c : i = k
    · subst c; rw [hk] at hi; cases hi; exact ⟨e', by simp, hv⟩
    · exact ⟨ei, by simp [update_of_ne c, h, hi], id⟩
  · by_cases c : i = k
    · subst c; exact .inl ⟨e, hk⟩
    · simp only [update_of_ne c, h] at hi; exact .inl ⟨ei, hi⟩
theorem stepOK_new {vNow : Bool} {st : W} (k : ℕ) (hk : k < S.cap) (hs : st.slots k = none) (e' : WSlot)
    (hv : e'.v.isSome = vNow) : StepOK S vNow st { st with slots := update st.slots k (some e') } := by
  refine ⟨fun i ei hi => ?_, fun i ei hi => ?_⟩
  · by_cases c : i = k
    · subst c; rw [hs] at hi; cases hi
    · exact ⟨ei, by simp [update_of_ne c, hi], id⟩
  · by_cases c : i = k
    · subst c; simp at hi; subst hi; exact .inr ⟨hk, hs, hv⟩
    · simp only [update_of_ne c] at hi; exact .inl ⟨ei, hi⟩

theorem look_stepOK (vNow : Bool) (st : W) (x : Bytes) : Leaves (fun r : Out × W => StepOK S vNow st r.2 ∧ r.2.t = st.t)
    (look st x) := by
  unfold look
  split
  · exact ⟨stepOK_refl _ _, rfl⟩
  · split
    · split
      · exact ⟨stepOK_refl _ _, rfl⟩
      · exact fun _ => ⟨stepOK_of_slots rfl, rfl⟩
    · exact leaves_map _ fun _ => ⟨stepOK_refl _ _, rfl⟩

theorem bindPre_leaves (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (st : W) :
    Leaves (fun c : (Salt × Out) × W => c.2.slots = st.slots) (bindPre a t msg st) := by
  unfold bindPre
  refine leaves_seq' _ fun salt => leaves_seq (look_leaves st _) fun r1 h1 => ?_
  obtain ⟨h0, st1⟩ := r1
  exact leaves_seq (look_leaves st1 _) fun r2 h2 => (h2.1.trans h1.1 : _)

/-- **Each step of each game keeps the slots in order.** -/
theorem host_stepOK (a : Rho × Mat) (o₀ : S.Off) (vNow uNow uKeep : Bool) (src : Option (Fin S.cap → Out))
    (x : Move S.X S.Off) (st : W) : Leaves (fun r => StepOK S vNow st r.2) (host S a o₀ vNow uNow uKeep src x st) := by
  cases x with
  | hash y => exact leaves_weaken (look_stepOK vNow st y) fun r h => h.1
  | key r o =>
    show Leaves _ (pure _)
    cases st.t <;> exact stepOK_of_slots rfl
  | «show» k g =>
    simp only [host, showing]
    split
    · split
      · rename_i t hs hk
        refine leaves_seq' _ fun c => leaves_seq (fresh_leaves src k vNow) fun v hv => ?_
        dsimp only [showPost]
        split
        · exact leaves_seq' _ fun u => stepOK_new k hk hs _ hv
        · exact leaves_seq' _ fun u => stepOK_new k hk hs _ hv
      · exact stepOK_refl _ _
    · exact stepOK_refl _ _
  | bind k msg w1 =>
    simp only [host, common]
    rcases ht : st.t with _ | t
    · exact stepOK_refl _ _
    rcases hs : st.slots k with _ | e
    · exact stepOK_refl _ _
    dsimp only
    rcases hb : e.bound with _ | bb
    · refine leaves_seq (bindPre_leaves a t msg st) fun c hc => leaves_seq' _ fun v => ?_
      dsimp only [bindPost]
      split
      · exact leaves_seq' _ fun u => stepOK_update hc k e _ hs fun _ => rfl
      · exact leaves_seq' _ fun u => stepOK_update hc k e _ hs fun _ => rfl
    · exact stepOK_refl _ _
  | answer k =>
    simp only [host, common]
    show StepOK S vNow st (match st.slots k with
      | some e => if e.bound.isSome ∧ ∀ i ≤ k, (st.slots i).isSome then
          (some (rot e.g e.y.1 + scale ((e.u.map sampleInBall).getD 0) (rot st.r st.s.1)),
            { st with slots := update st.slots k (some { e with answered := true }) })
        else (none, st)
      | none => (none, st)).2
    rcases hs : st.slots k with _ | e
    · exact stepOK_refl _ _
    · dsimp only
      split
      · exact stepOK_update rfl k e _ hs id
      · exact stepOK_refl _ _
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

/-- Only slots below `cap` are shown. -/
def Bounded (S : Signer) (st : W) : Prop := ∀ k, (st.slots k).isSome → k < S.cap

theorem fullV_step {st st' : W} (h : StepOK S true st st') (hf : FullV st) : FullV st' := fun k e' hk => by
  rcases h.2 k e' hk with ⟨e, he⟩ | ⟨_, _, hv⟩
  · obtain ⟨e'', h1, h2⟩ := h.1 k e he
    rw [hk] at h1; cases h1; exact h2 (hf k e he)
  · exact hv
theorem bounded_step {vNow : Bool} {st st' : W} (h : StepOK S vNow st st') (hb : Bounded S st) : Bounded S st' :=
  fun k hk => by
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hk
  rcases h.2 k e' he' with ⟨e, he⟩ | ⟨hk', _, _⟩
  · exact hb k (by simp [he])
  · exact hk'
theorem fullAt_step {vNow : Bool} {st st' : W} (h : StepOK S vNow st st') {i : ℕ} (hi : FullAt i st) : FullAt i st' := by
  obtain ⟨e, he, hv⟩ := hi
  obtain ⟨e', h1, h2⟩ := h.1 i e he
  exact ⟨e', h1, h2 hv⟩

theorem bankAt_const' (bank : Fin S.cap → Out) {k : ℕ} (hk : k < S.cap) :
    bankAt S (fun _ => bank ⟨k, hk⟩) k = bankAt S bank k := by simp [bankAt, hk]

end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

/-- A showing that does not fill a slot does nothing, with any source. -/
theorem showing_nofill (a : Rho × Mat) (o₀ : S.Off) (src : Option (Fin S.cap → Out)) (vNow uNow uKeep : Bool) (k : ℕ)
    (g : ZMod 512) (st : W) (h : ¬ ((∃ t, st.t = some t) ∧ st.slots k = none ∧ k < S.cap)) :
    showing S a o₀ src vNow uNow uKeep k g st = pure (none, st) := by
  unfold showing
  rcases ht : st.t with _ | t
  · rfl
  rcases hs : st.slots k with _ | e
  · have hk : ¬ k < S.cap := fun hk => h ⟨⟨t, ht⟩, hs, hk⟩
    simp [hk]
  · rfl

/-- A binding whose slot holds its value reads no source. -/
theorem common_bind_src (a : Rho × Mat) (src src' : Option (Fin S.cap → Out)) (late : Bool) (k : ℕ) (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) (st : W)
    (h : ∀ t e, st.t = some t → st.slots k = some e → e.bound = none → e.v.isSome) :
    common S a src late (.bind k msg w1) st = common S a src' late (.bind k msg w1) st := by
  simp only [common]
  rcases ht : st.t with _ | t
  · rfl
  rcases hs : st.slots k with _ | e
  · rfl
  dsimp only
  rcases hb : e.bound with _ | bb
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h t e ht hs hb)
    simp [hw]
  · rfl

/-- The same with sources that agree on the slot. -/
theorem common_bind_at (a : Rho × Mat) (bank bank' : Fin S.cap → Out) (late : Bool) (k : ℕ) (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) (st : W) (h : bankAt S bank k = bankAt S bank' k) :
    common S a (some bank) late (.bind k msg w1) st = common S a (some bank') late (.bind k msg w1) st := by
  simp only [common]
  rcases ht : st.t with _ | t
  · rfl
  rcases hs : st.slots k with _ | e
  · rfl
  dsimp only
  rcases hb : e.bound with _ | bb
  · simp [fresh, h]
  · rfl

theorem showing_at (a : Rho × Mat) (o₀ : S.Off) (bank bank' : Fin S.cap → Out) (vNow uNow uKeep : Bool) (k : ℕ)
    (g : ZMod 512) (st : W) (h : bankAt S bank k = bankAt S bank' k) :
    showing S a o₀ (some bank) vNow uNow uKeep k g st = showing S a o₀ (some bank') vNow uNow uKeep k g st := by
  unfold showing
  rcases ht : st.t with _ | t
  · rfl
  rcases hs : st.slots k with _ | e
  · simp [fresh, h]
  · rfl
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

theorem host_show_fills (a : Rho × Mat) (o₀ : S.Off) (b : Out) (k : ℕ) (g : ZMod 512) (st : W) (t : Vec 6 Fq)
    (ht : st.t = some t) (hs : st.slots k = none) (hk : k < S.cap) :
    Leaves (fun r => FullAt k r.2) (host S a o₀ true false false (some fun _ => b) (.show k g) st) := by
  simp only [host, showing, ht, hs, if_pos hk]
  refine leaves_seq' _ fun c => leaves_seq (fresh_leaves (S := S) _ k true) fun v hv => ?_
  dsimp only [showPost]
  exact leaves_seq' _ fun u => ⟨_, Function.update_self _ _ _, hv⟩

/-- **The game that draws `v` at showing, as one on a bank drawn at the start.** -/
theorem ahead_C (a : Rho × Mat) (o₀ : S.Off) {α : Type} (fin' : α × W → Prg Prop)
    (p : Prog (Move S.X S.Off) Move.Reply α) (st : W) (hf : FullV st) (hb : Bounded S st) :
    (p.serve (host S a o₀ true false false none) st >>= fin').Same
      (sample (each S.cap fun _ => unif Out) >>= fun v => p.serve (host S a o₀ true false false (some v)) st >>= fin') := by
  refine ahead_same (Rel := fun s t => s = t ∧ FullV t ∧ Bounded S t) (full := fun i t => FullAt i.val t)
    (fun _ => unif Out) ?step ?unread ?stay (fun a s t h => h.1 ▸ Prog.Same.refl _) p ⟨rfl, hf, hb⟩
  case step =>
    intro x s t ⟨rfl, hf, hb⟩
    have refl_along : ∀ (src : Option (Fin S.cap → Out)),
        Along (fun s t => s = t ∧ FullV t ∧ Bounded S t) (host S a o₀ true false false src x s)
          (host S a o₀ true false false src x s) := fun src =>
      along_refl (leaves_weaken (host_stepOK a o₀ true false false src x s) fun r h =>
        ⟨rfl, fullV_step h hf, bounded_step h hb⟩)
    cases x with
    | hash y => exact .inl ⟨_, fun v => rfl, refl_along none⟩
    | key r o => exact .inl ⟨_, fun v => rfl, refl_along none⟩
    | answer k => exact .inl ⟨_, fun v => rfl, refl_along none⟩
    | bind k msg w1 =>
      refine .inl ⟨_, fun v => common_bind_src a _ none _ k msg w1 s fun _ e _ he _ => hf k e he, refl_along none⟩
    | «show» k g =>
      by_cases fill : (∃ t, s.t = some t) ∧ s.slots k = none ∧ k < S.cap
      · obtain ⟨⟨t, ht⟩, hs, hk⟩ := fill
        refine .inr ⟨⟨k, hk⟩, fun b => host S a o₀ true false false (some fun _ => b) (.show k g) s, fun v => ?_,
          fun b => host_show_fills a o₀ b k g s t ht hs hk, ?_⟩
        · exact showing_at a o₀ v _ true false false k g s (bankAt_const' v hk).symm
        · refine Along.of_same ?_ (Prog.Same.refl _) (along_refl (leaves_seq' _ fun b =>
            leaves_weaken (host_stepOK a o₀ true false false _ _ s) fun r h => ⟨rfl, fullV_step h hf, bounded_step h hb⟩))
          simp only [host, showing, ht, hs, if_pos hk, fresh, if_true, bankAt_const _ hk]
          refine Prog.Same.trans (Prog.Same.of_eq ?_) (Prog.Same.sample_comm (unif Out) (showPre S a t)
            (fun b c => showPost S a o₀ false false k g s c (some b))).symm
          simp only [map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
      · exact .inl ⟨_, fun v => by simp only [host, showing_nofill a o₀ _ true false false k g s fill], refl_along none⟩
  case unread =>
    intro i v b x t hi
    obtain ⟨ei, hie, hiv⟩ := hi
    cases x with
    | hash y => rfl
    | key r o => rfl
    | answer k => rfl
    | «show» k g =>
      by_cases c : k = i.val
      · subst c
        show showing S a o₀ _ true false false _ g t = showing S a o₀ _ true false false _ g t
        rw [showing_nofill a o₀ _ true false false _ g t (fun h => by simp [hie] at h),
          showing_nofill a o₀ _ true false false _ g t (fun h => by simp [hie] at h)]
      · exact showing_at a o₀ _ _ true false false k g t (bankAt_update v i b c)
    | bind k msg w1 =>
      by_cases c : k = i.val
      · subst c
        exact common_bind_src a _ _ _ _ msg w1 t fun _ e _ he _ => by rw [hie] at he; cases he; exact hiv
      · exact common_bind_at a _ _ _ k msg w1 t (bankAt_update v i b c)
  case stay =>
    intro i v x t hi
    exact leaves_weaken (host_stepOK a o₀ true false false (some v) x t) fun r h => fullAt_step h hi
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

theorem host_bind_fills (a : Rho × Mat) (o₀ : S.Off) (src : Option (Fin S.cap → Out)) (k : ℕ) (msg : Bytes)
    (w1 : Vec 6 (ZMod 16)) (st : W) (t : Vec 6 Fq) (e : WSlot) (ht : st.t = some t) (hs : st.slots k = some e)
    (hb : e.bound = none) : Leaves (fun r => FullAt k r.2) (host S a o₀ false false false src (.bind k msg w1) st) := by
  simp only [host, common, ht, hs, hb, Bool.and_false, Bool.false_and, Bool.not_false]
  refine leaves_seq' _ fun c => leaves_seq' _ fun v => ?_
  dsimp only [bindPost]
  exact leaves_seq' _ fun u => ⟨_, Function.update_self _ _ _, rfl⟩

/-- **The game that draws `v` at binding, as one on a bank drawn at the start.** -/
theorem ahead_D (a : Rho × Mat) (o₀ : S.Off) {α : Type} (fin' : α × W → Prg Prop)
    (p : Prog (Move S.X S.Off) Move.Reply α) (st : W) (hb : Bounded S st) :
    (p.serve (host S a o₀ false false false none) st >>= fin').Same
      (sample (each S.cap fun _ => unif Out) >>= fun v => p.serve (host S a o₀ false false false (some v)) st >>= fin') := by
  refine ahead_same (Rel := fun s t => s = t ∧ Bounded S t) (full := fun i t => FullAt i.val t)
    (fun _ => unif Out) ?step ?unread ?stay (fun a s t h => h.1 ▸ Prog.Same.refl _) p ⟨rfl, hb⟩
  case step =>
    intro x s t ⟨rfl, hb⟩
    have refl_along : ∀ (src : Option (Fin S.cap → Out)),
        Along (fun s t => s = t ∧ Bounded S t) (host S a o₀ false false false src x s)
          (host S a o₀ false false false src x s) := fun src =>
      along_refl (leaves_weaken (host_stepOK a o₀ false false false src x s) fun r h => ⟨rfl, bounded_step h hb⟩)
    cases x with
    | hash y => exact .inl ⟨_, fun v => rfl, refl_along none⟩
    | key r o => exact .inl ⟨_, fun v => rfl, refl_along none⟩
    | answer k => exact .inl ⟨_, fun v => rfl, refl_along none⟩
    | «show» k g =>
      refine .inl ⟨_, fun v => ?_, refl_along none⟩
      simp only [host, showing]
      rcases ht : s.t with _ | t
      · rfl
      rcases hs : s.slots k with _ | e
      · by_cases hk : k < S.cap <;> simp [hk]
      · rfl
    | bind k msg w1 =>
      by_cases fill : ∃ t e, s.t = some t ∧ s.slots k = some e ∧ e.bound = none ∧ e.v = none
      · obtain ⟨t, e, ht, hs, hbd, hv⟩ := fill
        have hk : k < S.cap := hb k (by simp [hs])
        refine .inr ⟨⟨k, hk⟩, fun b => host S a o₀ false false false (some fun _ => b) (.bind k msg w1) s, fun v => ?_,
          fun b => host_bind_fills a o₀ _ k msg w1 s t e ht hs hbd, ?_⟩
        · exact common_bind_at a v _ _ k msg w1 s (bankAt_const' v hk).symm
        · refine Along.of_same ?_ (Prog.Same.refl _) (along_refl (leaves_seq' _ fun b =>
            leaves_weaken (host_stepOK a o₀ false false false _ _ s) fun r h => ⟨rfl, bounded_step h hb⟩))
          simp only [host, common, ht, hs, hbd, hv, Bool.and_false, Bool.false_and, Bool.not_false, fresh, bankAt_const _ hk]
          refine Prog.Same.trans (Prog.Same.of_eq ?_) (Prog.Same.sample_comm (unif Out) (bindPre a t msg s)
            (fun b c => bindPost true k msg w1 e c b)).symm
          simp only [LawfulMonad.bind_assoc, pure_bind]
      · refine .inl ⟨_, fun v => common_bind_src a _ none _ k msg w1 s fun t e ht he hbd => ?_, refl_along none⟩
        by_contra hv
        exact fill ⟨t, e, ht, he, hbd, by simpa using hv⟩
  case unread =>
    intro i v b x t hi
    obtain ⟨ei, hie, hiv⟩ := hi
    cases x with
    | hash y => rfl
    | key r o => rfl
    | answer k => rfl
    | «show» k g =>
      by_cases c : k = i.val
      · subst c
        show showing S a o₀ _ false false false _ g t = showing S a o₀ _ false false false _ g t
        rw [showing_nofill a o₀ _ false false false _ g t (fun h => by simp [hie] at h),
          showing_nofill a o₀ _ false false false _ g t (fun h => by simp [hie] at h)]
      · exact showing_at a o₀ _ _ false false false k g t (bankAt_update v i b c)
    | bind k msg w1 =>
      by_cases c : k = i.val
      · subst c
        exact common_bind_src a _ _ _ _ msg w1 t fun _ e _ he _ => by rw [hie] at he; cases he; exact hiv
      · exact common_bind_at a _ _ _ k msg w1 t (bankAt_update v i b c)
  case stay =>
    intro i v x t hi
    exact leaves_weaken (host_stepOK a o₀ false false false (some v) x t) fun r h => fullAt_step h hi
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

theorem eraseV_t' (st : W) : (eraseV st).t = st.t := rfl
theorem consentW_eraseV (st : W) (out : Bytes × Salt × Sig) : consentW (eraseV st) out ↔ consentW st out := by
  unfold consentW; simp only [eraseV_slots, Option.map_eq_some_iff]
  constructor
  · intro h k e hk b hb; exact h k (eraseSlot e) ⟨e, hk, rfl⟩ b (by simpa using hb)
  · rintro h k e ⟨e0, hk, rfl⟩ b hb; exact h k e0 hk b (by simpa using hb)
/-- The end on related states. -/
theorem fin_same (bank : Fin S.cap → Out) (a : Rho × Mat) (out : Bytes × Salt × Sig) {sC sD : W}
    (h : RelCD (S := S) bank sC sD) : (fin a out sC).Same (fin a out sD) := by
  obtain ⟨rfl, hv⟩ := h
  unfold fin
  rw [eraseV_t']
  cases sC.t with
  | none => exact Prog.Same.refl _
  | some t =>
    simp only [← bind_pure_comp]
    refine along_same (Rel := RelCD (S := S) bank) (fun x s s' hs => along_look hs x) (fun b s s' hs => ?_) _
      ⟨rfl, hv⟩
    exact Prog.Same.of_eq (by rw [consentW_eraseV])
theorem sessions_eraseV (st : W) : (eraseV st).sessions = st.sessions := by
  funext k; simp only [W.sessions, eraseV_slots, Option.map_map]
  congr 1; funext e; simp only [Function.comp, eraseSlot]; split <;> rfl

/-- **Hop C.** Drawing each slot's value at its showing or at its binding gives one game. -/
theorem game_C_same_D (o₀ : S.Off) (𝒜 : Adversary S) : (game S o₀ true false false 𝒜).Same (game S o₀ false false false 𝒜) := by
  unfold game
  refine Prog.Same.right _ fun a => Prog.Same.right _ fun s => ?_
  have hf : FullV (W.start s) := fun k e h => by simp [W.start] at h
  have hb : Bounded S (W.start s) := fun k h => by simp [W.start] at h
  refine (ahead_C a o₀ (fun r => fin a r.1 r.2) (𝒜 a) (W.start s) hf hb).trans
    (Prog.Same.trans ?_ (ahead_D a o₀ (fun r => fin a r.1 r.2) (𝒜 a) (W.start s) hb).symm)
  refine Prog.Same.right _ fun v => ?_
  refine along_same (Rel := RelCD (S := S) v) (fun x sC sD h => along_CD a o₀ v x sC sD h) ?_ (𝒜 a)
    (s := W.start s) (t := W.start s) ⟨rfl, fun k e h _ => by simp [W.start] at h⟩
  intro r sC sD h
  exact fin_same v a r h

theorem pr_C_eq_D (o₀ : S.Off) (𝒜 : Adversary S) : Pr (game S o₀ true false false 𝒜) = Pr (game S o₀ false false false 𝒜) :=
  pr_of_same (game_C_same_D o₀ 𝒜)
end Freshet.Core.Games
