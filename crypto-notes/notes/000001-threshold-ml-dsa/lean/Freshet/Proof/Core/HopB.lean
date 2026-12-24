import Freshet.Proof.Core.HopA
import Common.Tools.Encoding
/-! # From the core game to the game that draws `v` at binding

The core game reads `H` at the salted point when a slot is bound; the game on `W` draws `v` there and writes it in the
reductions' table. The adversary sees one oracle in both: `H` in the core game, and the written values, the reductions' own
answers at hidden points and `H` in the other. The two games agree call by call until the game on `W` meets a bad state: a
salted point or a hidden point that `H` had already answered, or a salted point that is another slot's salted or hidden
point. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- The oracle that the adversary sees in the game on `W`. -/
def view (w : W) (T : Tb) (x : Bytes) : Option Out :=
  match w.table x with
  | some v => some v
  | none => if w.Hides x then w.own x else T x

theorem hides_own (w : W) (o : Bytes → Option Out) (x : Bytes) : ({ w with own := o } : W).Hides x ↔ w.Hides x := Iff.rfl
theorem hides_table (w : W) (o : Bytes → Option Out) (x : Bytes) : ({ w with table := o } : W).Hides x ↔ w.Hides x :=
  Iff.rfl

theorem view_own {w : W} {T : Tb} {x : Bytes} (v : Out) (hh : w.Hides x) (htab : w.table x = none) (y : Bytes) :
    view { w with own := update w.own x (some v) } T y = update (view w T) x (some v) y := by
  by_cases e : y = x
  · subst e; simp [view, htab, hides_own, hh]
  · simp only [update_of_ne e]; unfold view; simp only [hides_own, update_of_ne e]

theorem view_T {w : W} {T : Tb} {x : Bytes} (v : Out) (hh : ¬ w.Hides x) (htab : w.table x = none) (y : Bytes) :
    view w (update T x (some v)) y = update (view w T) x (some v) y := by
  by_cases e : y = x
  · subst e; simp [view, htab, hh]
  · simp only [update_of_ne e]; unfold view; simp only [update_of_ne e]


/-- The adversary's call of `H` in the core game and its view in the game on `W`, on tables that agree, give one answer
and tables that agree; the game on `W` changes only its own answers. -/
theorem rc_call_look {T₀ T : Tb} {w : W} (h : ∀ y, T₀ y = view w T y) (x : Bytes) :
    RC (fun r r' => r.1 = r'.1.1 ∧ (∀ y, r.2 y = view r'.1.2 r'.2 y) ∧ r'.1.2.slots = w.slots ∧ r'.1.2.t = w.t ∧
      r'.1.2.table = w.table ∧ r'.1.2.s = w.s ∧ r'.1.2.r = w.r ∧
      ∀ z, r'.1.2.own z ≠ none → w.own z ≠ none ∨ w.Hides z) (call x) (look w x) T₀ T := by
  unfold RC look
  have hx := h x
  rcases htab : w.table x with _ | v
  · by_cases hh : w.Hides x
    · simp only [view, htab, if_pos hh] at hx
      simp only [if_pos hh]
      rcases hown : w.own x with _ | v
      · rw [hown] at hx
        rw [lawWith_call, lawWith_sample_seq, roH_none hx]
        simp only [lawWith_pure]
        refine Coupled.of_joint ((unif Out).map fun v => ((v, update T₀ x (some v)),
          ((v, { w with own := update w.own x (some v) }), T))) (by rw [PMF.map_comp]; rfl)
          (by rw [PMF.map_comp]; rfl) fun c hc => ?_
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
        refine ⟨rfl, fun y => ?_, rfl, rfl, rfl, rfl, rfl, fun z hz => ?_⟩
        swap
        · by_cases e : z = x
          · subst e; exact .inr hh
          · left; simpa [update_of_ne e] using hz
        dsimp only
        rw [view_own v hh htab y]
        by_cases e : y = x
        · subst e; simp
        · simp only [update_of_ne e, h y]
      · rw [hown] at hx
        rw [lawWith_call, lawWith_pure, roH_some hx]
        exact Coupled.pure ⟨rfl, h, rfl, rfl, rfl, rfl, rfl, fun z hz => .inl hz⟩
    · simp only [view, htab, if_neg hh] at hx
      simp only [if_neg hh]
      rw [lawWith_call, lawWith_map, lawWith_call]
      rcases hT : T x with _ | v
      · rw [hT] at hx
        rw [roH_none hx, roH_none hT, PMF.map_comp]
        refine Coupled.of_joint ((unif Out).map fun v => ((v, update T₀ x (some v)), ((v, w), update T x (some v))))
          (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
        obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
        refine ⟨rfl, fun y => ?_, rfl, rfl, rfl, rfl, rfl, fun z hz => .inl hz⟩
        dsimp only
        rw [view_T v hh htab y]
        by_cases e : y = x
        · subst e; simp
        · simp only [update_of_ne e, h y]
      · rw [hT] at hx
        rw [roH_some hx, roH_some hT, PMF.pure_map]
        exact Coupled.pure ⟨rfl, h, rfl, rfl, rfl, rfl, rfl, fun z hz => .inl hz⟩
  · have hx' : T₀ x = some v := by rw [hx]; simp [view, htab]
    rw [lawWith_call, lawWith_pure, roH_some hx']
    exact Coupled.pure ⟨rfl, h, rfl, rfl, rfl, rfl, rfl, fun z hz => .inl hz⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- A binding of the core game and a slot of the game on `W` that agree: the same message and salt, the salted point, and
the challenge from `u`. An unbound slot has no value yet. -/
def BoundRel : Option Binding → WSlot → Prop
  | none, we => we.bound = none ∧ we.v = none ∧ we.salted = none
  | some b, we => we.bound = some (b.msg, b.salt) ∧ we.salted = some (b.mu ++ w1Encode b.w1) ∧
      ∃ v u, we.v = some v ∧ we.u = some u ∧ b.c = sampleInBall u
/-- Slots that agree. -/
def SlotRel : Option Slot → Option WSlot → Prop
  | none, none => True
  | some ce, some we => ce.y = we.y ∧ ce.g = we.g ∧ ce.answered = we.answered ∧ BoundRel ce.bound we
  | _, _ => False

/-- The core game's state and table, and the game on `W`'s state and table, agree: the same key and share, slots that
agree, and one oracle as the adversary sees it. The reductions' table holds only salted points, their own answers only
hidden points, and hidden points have the lengths of a digest's input or of a point. -/
def RelB (cs : State S) (T₀ : Tb) (w : W) (T : Tb) : Prop :=
  cs.s = w.s ∧ cs.t = w.t ∧ cs.r = w.r ∧ (∀ y, T₀ y = view w T y) ∧ (∀ k, SlotRel (cs.slots k) (w.slots k)) ∧
  (∀ x, w.table x ≠ none → x.length = 832) ∧ (∀ x, w.Hides x → x.length = 129 ∨ x.length = 832) ∧
  (∀ x, w.own x ≠ none → w.Hides x) ∧
  (∀ x, w.table x ≠ none → ∃ j e, w.slots j = some e ∧ e.bound.isSome ∧ e.salted = some x)

/-- A bad state of the game on `W`: `H` answered a hidden point before it was hidden, or a salted point before its binding,
or the adversary met a salted point while it was hidden, or two slots have one salted point. -/
def BadD (w : W) (T : Tb) : Prop :=
  ∃ k e, w.slots k = some e ∧ (T e.inp ≠ none ∨ T e.pt ≠ none ∨
    ∃ pt, e.bound.isSome ∧ e.salted = some pt ∧ (T pt ≠ none ∨ w.own pt ≠ none ∨
      ∃ j e', j ≠ k ∧ w.slots j = some e' ∧ e'.bound.isSome ∧ e'.salted = some pt))

theorem view_plain {w : W} {T : Tb} {x : Bytes} (hl1 : ∀ x, w.table x ≠ none → x.length = 832)
    (hl2 : ∀ x, w.Hides x → x.length = 129 ∨ x.length = 832) (hx : x.length ≠ 129 ∧ x.length ≠ 832) :
    view w T x = T x := by
  have h1 : w.table x = none := by by_contra c; exact hx.2 (hl1 x c)
  have h2 : ¬ w.Hides x := fun c => by rcases hl2 x c with e | e <;> [exact hx.1 e; exact hx.2 e]
  simp [view, h1, h2]

/-- A call of `H` on both sides at a point that is neither written nor hidden. -/
theorem rc_call_plain {T₀ T : Tb} {w : W} (h : ∀ y, T₀ y = view w T y)
    (hl1 : ∀ x, w.table x ≠ none → x.length = 832) (hl2 : ∀ x, w.Hides x → x.length = 129 ∨ x.length = 832)
    {x : Bytes} (hx : x.length ≠ 129 ∧ x.length ≠ 832) :
    RC (fun r r' => r.1 = r'.1 ∧ ∀ y, r.2 y = view w r'.2 y) (call x) (call x) T₀ T := by
  unfold RC
  rw [lawWith_call, lawWith_call]
  have hv := view_plain hl1 hl2 hx (T := T)
  have htab : w.table x = none := by by_contra c; exact hx.2 (hl1 x c)
  have hh : ¬ w.Hides x := fun c => by rcases hl2 x c with e | e <;> [exact hx.1 e; exact hx.2 e]
  rcases hT : T x with _ | v
  · have h0 : T₀ x = none := by rw [h x, hv, hT]
    rw [roH_none h0, roH_none hT]
    refine Coupled.of_joint ((unif Out).map fun v => ((v, update T₀ x (some v)), (v, update T x (some v))))
      (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    refine ⟨rfl, fun y => ?_⟩
    dsimp only
    rw [view_T v hh htab y]
    by_cases e : y = x
    · subst e; simp
    · simp only [update_of_ne e, h y]
  · have h0 : T₀ x = some v := by rw [h x, hv, hT]
    rw [roH_some h0, roH_some hT]
    exact Coupled.pure ⟨rfl, h⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

theorem hides_of_slots {w w' : W} (h : w'.slots = w.slots) (x : Bytes) : w'.Hides x ↔ w.Hides x := by
  unfold W.Hides; rw [h]

/-- The relation after the adversary's call of `H`. -/
theorem relB_look {cs : State S} {T₀ T₀' T T' : Tb} {w w' : W} (hr : RelB cs T₀ w T) (hv : ∀ y, T₀' y = view w' T' y)
    (hs : w'.slots = w.slots) (ht : w'.t = w.t) (htab : w'.table = w.table) (hss : w'.s = w.s) (hrr : w'.r = w.r)
    (hown : ∀ z, w'.own z ≠ none → w.own z ≠ none ∨ w.Hides z) : RelB cs T₀' w' T' := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9⟩ := hr
  refine ⟨h1.trans hss.symm, h2.trans ht.symm, h3.trans hrr.symm, hv, fun k => hs ▸ h5 k, fun x hx => h6 x (htab ▸ hx),
    fun x hx => h7 x ((hides_of_slots hs x).1 hx), fun z hz => (hides_of_slots hs z).2 ?_, fun x hx => hs ▸ h9 x (htab ▸ hx)⟩
  rcases hown z hz with c | c
  · exact h8 z c
  · exact c

/-- The goal of each step: one reply, and states that agree or a bad state of the game on `W`. -/
abbrev GoalB (x : Move S.X S.Off) : (x.Reply × State S) × Tb → (x.Reply × W) × Tb → Prop :=
  fun r r' => r.1.1 = r'.1.1 ∧ (RelB r.1.2 r.2 r'.1.2 r'.2 ∨ BadD r'.1.2 r'.2)

theorem rcB_hash (a : Rho × Mat) (o₀ : S.Off) {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (y : Bytes) :
    RC (GoalB (.hash y)) (step' S a (.hash y) cs) (host S a o₀ false false false none (.hash y) w) T₀ T := by
  show RC _ ((·, cs) <$> call y) (look w y) T₀ T
  refine rc_map_left (rc_mono (rc_call_look hr.2.2.2.1 y) fun r r' h => ⟨h.1, .inl ?_⟩)
  obtain ⟨e1, hv, hs, ht, htab, hss, hrr, hown⟩ := h
  exact relB_look hr hv hs ht htab hss hrr hown

theorem rcB_key (a : Rho × Mat) (o₀ : S.Off) {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (r : ZMod 512)
    (o : Vec 6 Fq) :
    RC (GoalB (.key r o)) (step' S a (.key r o) cs) (host S a o₀ false false false none (.key r o) w) T₀ T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  show RC _ (pure _) (pure _) T₀ T
  refine rc_pure ?_
  rcases hcs : cs.t with _ | t
  · have hw : w.t = none := h2 ▸ hcs
    simp only [hw]
    refine ⟨by rw [h1], .inl ⟨h1, ?_, rfl, h4, h5, h6, h7, h8, h9⟩⟩
    show some (image a.2 (rotP r cs.s) + o) = some (image a.2 (rotP r w.s) + o)
    rw [h1]
  · have hw : w.t = some t := h2 ▸ hcs
    simp only [hw]
    exact ⟨rfl, .inl ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

theorem slotRel_isSome {o : Option Slot} {o' : Option WSlot} (h : SlotRel o o') : o.isSome = o'.isSome := by
  cases o <;> cases o' <;> simp_all [SlotRel]

/-- Changing one slot of each side to slots that agree, with the same hidden points, keeps the relation. -/
theorem relB_update {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (k : ℕ) (ce : Slot) (we we' : WSlot)
    (hw : w.slots k = some we) (hi : we'.inp = we.inp) (hp : we'.pt = we.pt) (hsa : we'.salted = we.salted)
    (hsb : we'.bound = we.bound) (hs : SlotRel (some ce) (some we')) :
    RelB ({ cs with slots := update cs.slots k (some ce) } : State S) T₀ { w with slots := update w.slots k (some we') } T := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  have hh : ∀ x, ({ w with slots := update w.slots k (some we') } : W).Hides x ↔ w.Hides x := fun x => by
    unfold W.Hides
    constructor
    · rintro ⟨j, e, hj, hx⟩
      by_cases c : j = k
      · subst c; simp at hj; subst hj; exact ⟨j, we, hw, by rw [hi, hp] at hx; exact hx⟩
      · simp only [update_of_ne c] at hj; exact ⟨j, e, hj, hx⟩
    · rintro ⟨j, e, hj, hx⟩
      by_cases c : j = k
      · subst c; rw [hw] at hj; cases hj; exact ⟨j, we', by simp, by rw [hi, hp]; exact hx⟩
      · exact ⟨j, e, by simp only [update_of_ne c]; exact hj, hx⟩
  have hv : ∀ y, view { w with slots := update w.slots k (some we') } T y = view w T y := fun y => by
    unfold view; simp only [hh]
  refine ⟨h1, h2, h3, fun y => (h4 y).trans (hv y).symm, fun j => ?_, h6, fun x hx => h7 x ((hh x).1 hx),
    fun z hz => (hh z).2 (h8 z hz), fun x hx => ?_⟩
  · by_cases c : j = k
    · subst c; simpa using hs
    · simpa [update_of_ne c] using h5 j
  · obtain ⟨j, e, hj, hx⟩ := h9 x hx
    by_cases c : j = k
    · subst c; rw [hw] at hj; cases hj; exact ⟨j, we', by simp, by rw [hsb]; exact hx.1, by rw [hsa]; exact hx.2⟩
    · exact ⟨j, e, by simp only [update_of_ne c]; exact hj, hx⟩

theorem rcB_answer (a : Rho × Mat) (o₀ : S.Off) {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (k : ℕ) :
    RC (GoalB (.answer k)) (step' S a (.answer k) cs) (host S a o₀ false false false none (.answer k) w) T₀ T := by
  have hr0 := hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  show RC _ (pure _) (pure _) T₀ T
  refine rc_pure ?_
  have hk := h5 k
  rcases hc : cs.slots k with _ | ce <;> rcases hw : w.slots k with _ | we <;> rw [hc, hw] at hk <;> simp only [SlotRel] at hk
  · exact ⟨rfl, .inl hr0⟩
  · obtain ⟨hy, hg, ha, hb⟩ := hk
    have hshown : cs.shownTo k ↔ ∀ i ≤ k, (w.slots i).isSome := by
      unfold State.shownTo; exact forall₂_congr fun i _ => by rw [slotRel_isSome (h5 i)]
    obtain ⟨cy, cg, cbound, cans⟩ := ce
    cases cbound with
    | none =>
      simp only [BoundRel] at hb
      simp only [hb.1, Option.isSome_none, Bool.false_eq_true, false_and, if_false]
      exact ⟨rfl, .inl hr0⟩
    | some b =>
      simp only [BoundRel] at hb
      obtain ⟨hb1, hb2, v, u, hv, hu, hcc⟩ := hb
      simp only at hy hg ha
      simp only [hb1, Option.isSome_some, true_and]
      by_cases c : cs.shownTo k
      · rw [if_pos c, if_pos (hshown.1 c)]
        refine ⟨?_, .inl (relB_update hr0 k _ we _ hw rfl rfl rfl (by simp [hb1]) ?_)⟩
        · simp only [hu, Option.map_some, Option.getD_some, hcc, h1, h3, hy, hg]
        · exact ⟨hy, hg, rfl, by simp [BoundRel, hb2, hv, hu, hcc]⟩
      · rw [if_neg c, if_neg (fun c' => c (hshown.2 c'))]
        exact ⟨rfl, .inl hr0⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- The first part of a showing on both sides: one draw of each kind and one call at the key. -/
theorem rc_showPre (a : Rho × Mat) (t : Vec 6 Fq) {T₀ T : Tb} {w : W} (h : ∀ y, T₀ y = view w T y)
    (hl1 : ∀ x, w.table x ≠ none → x.length = 832) (hl2 : ∀ x, w.Hides x → x.length = 129 ∨ x.length = 832) :
    RC (fun r r' => r.1 = r'.1 ∧ ∀ y, r.2 y = view w r'.2 y) (showPre S a t) (showPre S a t) T₀ T := by
  unfold showPre
  refine rc_bind (rc_sample _ _ _) fun r1 r1' h1 => ?_
  obtain ⟨e1, t1, t1'⟩ := h1
  rw [e1, t1, t1']
  refine rc_bind (rc_sample _ _ _) fun r2 r2' h2 => ?_
  obtain ⟨e2, t2, t2'⟩ := h2
  rw [e2, t2, t2']
  have hlen : (PK.of a t).encode.length ≠ 129 ∧ (PK.of a t).encode.length ≠ 832 := by
    rw [PK.length_encode]; omega
  refine rc_bind (rc_call_plain h hl1 hl2 hlen) fun r3 r3' h3 => ?_
  obtain ⟨e3, v3⟩ := h3
  rw [e3]
  refine rc_bind (rc_sample _ _ _) fun r4 r4' h4 => ?_
  obtain ⟨e4, t4, t4'⟩ := h4
  rw [e4, t4, t4']
  exact rc_pure ⟨rfl, v3⟩

theorem length_inp (h0 : Out) (d : Fin 64 → Fin 256) : (take 64 h0 ++ ([1] ++ List.ofFn d)).length = 129 := by
  simp [length_take64]
theorem length_pt (hD : Out) (w1 : Vec 6 (ZMod 16)) : (take 64 hD ++ w1Encode w1).length = 832 := by
  simp [length_take64, length_w1Encode]

/-- A new slot whose hidden points `H` has not answered leaves the adversary's view as it was. -/
theorem view_newslot {w : W} {T : Tb} {k : ℕ} (hk : w.slots k = none) (e : WSlot)
    (hl3 : ∀ x, w.own x ≠ none → w.Hides x) (hi : T e.inp = none) (hp : T e.pt = none) (y : Bytes) :
    view { w with slots := update w.slots k (some e) } T y = view w T y := by
  have hh : ({ w with slots := update w.slots k (some e) } : W).Hides y ↔ w.Hides y ∨ y = e.inp ∨ y = e.pt := by
    unfold W.Hides
    constructor
    · rintro ⟨j, e', hj, hx⟩
      by_cases c : j = k
      · subst c; simp at hj; subst hj; exact .inr hx
      · simp only [update_of_ne c] at hj; exact .inl ⟨j, e', hj, hx⟩
    · rintro (⟨j, e', hj, hx⟩ | hx)
      · by_cases c : j = k
        · subst c; rw [hk] at hj; cases hj
        · exact ⟨j, e', by simp only [update_of_ne c]; exact hj, hx⟩
      · exact ⟨k, e, by simp, hx⟩
  unfold view
  simp only []
  split
  · rfl
  · rename_i htab
    by_cases h0 : w.Hides y
    · rw [if_pos (hh.2 (.inl h0)), if_pos h0]
    · rw [if_neg h0]
      by_cases h1 : y = e.inp ∨ y = e.pt
      · rw [if_pos (hh.2 (.inr h1))]
        have ho : w.own y = none := by by_contra c; exact h0 (hl3 y c)
        rw [ho]
        rcases h1 with rfl | rfl
        · exact hi.symm
        · exact hp.symm
      · rw [if_neg (fun c => by rcases hh.1 c with c | c <;> [exact h0 c; exact h1 c])]
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

theorem rcB_show (a : Rho × Mat) (o₀ : S.Off) {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (k : ℕ)
    (g : ZMod 512) :
    RC (GoalB (.show k g)) (step' S a (.show k g) cs) (host S a o₀ false false false none (.show k g) w) T₀ T := by
  have hr0 := hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  obtain ⟨s0, t0, r0, sl0⟩ := cs
  obtain ⟨ws, wt, wr, wtab, wown, wsl⟩ := w
  simp only at h1 h2 h3 h5
  subst h2
  have hk := h5 k
  show RC _ (step' S a (.show k g) _) (showing S a o₀ none false false false k g _) T₀ T
  cases t0 with
  | none => exact rc_pure ⟨rfl, .inl hr0⟩
  | some t =>
  rcases hc : sl0 k with _ | ce <;> rcases hw : wsl k with _ | we <;> rw [hc, hw] at hk <;>
    simp only [SlotRel] at hk
  · by_cases hcap : k < S.cap
    · simp only [step', showing, hc, hw, if_pos hcap]
      refine rc_bind (rc_showPre a t h4 h6 h7) fun r r' hrr => ?_
      obtain ⟨e1, hv⟩ := hrr
      obtain ⟨c, T₀'⟩ := r
      obtain ⟨c', T'⟩ := r'
      simp only at e1 hv
      subst e1
      simp only [if_false, Bool.false_eq_true, pure_bind, showPost]
      refine rc_pure ⟨rfl, ?_⟩
      simp only
      set e : WSlot := ⟨c.2.1, g, take 64 c.2.2.1 ++ ([1] ++ List.ofFn c.1),
        take 64 c.2.2.2 ++ w1Encode (S.point o₀ (S.form (image a.2 (rotP g c.2.1)))), take 64 c.2.2.2, c.2.2.2,
        none, none, none, none, false⟩ with he
      by_cases fresh : T' e.inp = none ∧ T' e.pt = none
      · refine .inl ⟨h1, rfl, h3, fun y => (hv y).trans (view_newslot hw e h8 fresh.1 fresh.2 y).symm, fun j => ?_,
          h6, fun x hx => ?_, fun z hz => ?_, fun x hx => ?_⟩
        · by_cases cj : j = k
          · subst cj; simp [SlotRel, BoundRel, he]
          · simpa [update_of_ne cj] using h5 j
        · obtain ⟨j, e', hj, hx⟩ := hx
          by_cases cj : j = k
          · subst cj; simp at hj; subst hj
            rcases hx with rfl | rfl
            · exact .inl (length_inp _ _)
            · exact .inr (length_pt _ _)
          · exact h7 x ⟨j, e', by simpa [update_of_ne cj] using hj, hx⟩
        · obtain ⟨j, e', hj, hx⟩ := h8 z hz
          by_cases cj : j = k
          · subst cj; simp at hj; rw [hw] at hj; cases hj
          · exact ⟨j, e', by simp only [update_of_ne cj]; exact hj, hx⟩
        · obtain ⟨j, e', hj, hx⟩ := h9 x hx
          by_cases cj : j = k
          · subst cj; simp at hj; rw [hw] at hj; cases hj
          · exact ⟨j, e', by simp only [update_of_ne cj]; exact hj, hx⟩
      · refine .inr ⟨k, e, by simp, ?_⟩
        by_contra c'
        push Not at c'
        exact fresh ⟨c'.1, c'.2.1⟩
    · simp only [step', showing, hc, hw, if_neg hcap]; exact rc_pure ⟨rfl, .inl hr0⟩
  · simp only [step', showing, hc, hw]; exact rc_pure ⟨rfl, .inl hr0⟩
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- The core game's call at the salted point and the other game's draw of `v`: one value if `H` lacks the point. -/
theorem rc_call_sample (x : Bytes) (T₀ T : Tb) :
    RC (fun r r' => (r.1 = r'.1 ∧ T₀ x = none ∧ r.2 = update T₀ x (some r.1) ∧ r'.2 = T) ∨ (T₀ x ≠ none ∧ r'.2 = T))
      (call x) (sample (unif Out)) T₀ T := by
  unfold RC
  rw [lawWith_call, lawWith_sample]
  rcases h : T₀ x with _ | o
  · rw [roH_none h]
    refine Coupled.of_joint ((unif Out).map fun v => ((v, update T₀ x (some v)), (v, T)))
      (by rw [PMF.map_comp]; rfl) (by rw [PMF.map_comp]; rfl) fun c hc => ?_
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
    exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · rw [roH_some h]
    refine Coupled.of_forall _ fun b hb a => .inr ⟨by simp, ?_⟩
    obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    rfl

/-- Any two runs, with what the second keeps of its table. -/
theorem rc_grow {α β} (q : P α) (q' : P β) (T₀ T : Tb) :
    RC (fun _ r' => ∀ y, T y ≠ none → r'.2 y ≠ none) q q' T₀ T := by
  unfold RC
  refine Coupled.of_forall _ fun b hb a y hy => ?_
  have := ro_keeps (fun _ : Bytes => unif Out) q' (T := T) (z := y) (o := (T y).get (Option.ne_none_iff_isSome.1 hy))
    (by simp) b hb
  rw [this]; exact Option.some_ne_none _
theorem hides_update_same {w : W} {k : ℕ} {we we' : WSlot} (hw : w.slots k = some we) (hi : we'.inp = we.inp)
    (hp : we'.pt = we.pt) (x : Bytes) : ({ w with slots := update w.slots k (some we') } : W).Hides x ↔ w.Hides x := by
  unfold W.Hides
  constructor
  · rintro ⟨j, e, hj, hx⟩
    by_cases c : j = k
    · subst c; simp at hj; subst hj; exact ⟨j, we, hw, by rw [hi, hp] at hx; exact hx⟩
    · simp only [update_of_ne c] at hj; exact ⟨j, e, hj, hx⟩
  · rintro ⟨j, e, hj, hx⟩
    by_cases c : j = k
    · subst c; rw [hw] at hj; cases hj; exact ⟨j, we', by simp, by rw [hi, hp]; exact hx⟩
    · exact ⟨j, e, by simp only [update_of_ne c]; exact hj, hx⟩
theorem view_update_same {w : W} {T : Tb} {k : ℕ} {we we' : WSlot} (hw : w.slots k = some we) (hi : we'.inp = we.inp)
    (hp : we'.pt = we.pt) (y : Bytes) : view { w with slots := update w.slots k (some we') } T y = view w T y := by
  unfold view; simp only [hides_update_same hw hi hp]
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- The state of the game on `W` after a binding: `v` written at the salted point, and the slot bound. -/
def bound' (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) : W :=
  ⟨w2.s, w2.t, w2.r, update w2.table pt (some v), w2.own,
    update w2.slots k (some { we with v := some v, u := some u, bound := some (msg, salt), salted := some pt })⟩
/-- The slot after its binding. -/
def boundSlot (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) : WSlot :=
  { we with v := some v, u := some u, bound := some (msg, salt), salted := some pt }
theorem bound'_eq (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    bound' w2 k we msg salt pt v u = { ({ w2 with table := update w2.table pt (some v) } : W) with
      slots := update w2.slots k (some (boundSlot we msg salt pt v u)) } := rfl
@[simp] theorem bound'_slots (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    (bound' w2 k we msg salt pt v u).slots = update w2.slots k (some (boundSlot we msg salt pt v u)) := rfl
@[simp] theorem bound'_table (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    (bound' w2 k we msg salt pt v u).table = update w2.table pt (some v) := rfl
@[simp] theorem bound'_own (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    (bound' w2 k we msg salt pt v u).own = w2.own := rfl
@[simp] theorem bound'_s (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    (bound' w2 k we msg salt pt v u).s = w2.s := rfl
@[simp] theorem bound'_t (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    (bound' w2 k we msg salt pt v u).t = w2.t := rfl
@[simp] theorem bound'_r (w2 : W) (k : ℕ) (we : WSlot) (msg : Bytes) (salt : Salt) (pt : Bytes) (v u : Out) :
    (bound' w2 k we msg salt pt v u).r = w2.r := rfl

/-- **After a binding whose salted point was new, the relation holds.** -/
theorem relB_bind_good {s0 : Pair} {t : Vec 6 Fq} {r0 : ZMod 512} {sl0 : ℕ → Option Slot} {T₀ T T₀' T' : Tb} {w w2 : W}
    {k : ℕ} {ce : Slot} {we : WSlot} {msg : Bytes} {w1 : Vec 6 (ZMod 16)} {salt : Salt} {hX v u : Out}
    (hr : RelB (⟨s0, some t, r0, sl0⟩ : State S) T₀ w T) (hw : w.slots k = some we) (hc : sl0 k = some ce)
    (hb3 : we.salted = none) (hy : ce.y = we.y) (hg : ce.g = we.g) (ha : ce.answered = we.answered)
    (hs2 : w2.slots = w.slots) (htab2 : w2.table = w.table) (hss : w2.s = w.s) (ht : w2.t = w.t) (hrr : w2.r = w.r)
    (hown : ∀ z, w2.own z ≠ none → w.own z ≠ none ∨ w.Hides z)
    (hv : ∀ y, T₀' y = view { w2 with table := update w2.table (take 64 hX ++ w1Encode w1) (some v) } T' y) :
    RelB (⟨s0, some t, r0, update sl0 k (some { ce with bound := some ⟨msg, w1, salt, take 64 hX, sampleInBall u⟩ })⟩ :
      State S) T₀' (bound' w2 k we msg salt (take 64 hX ++ w1Encode w1) v u) T' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  simp only at h1 h2 h3 h5
  set pt := take 64 hX ++ w1Encode w1 with hpt
  have hw2k : w2.slots k = some we := by rw [hs2]; exact hw
  have hH : ∀ x, w2.Hides x ↔ w.Hides x := fun x => hides_of_slots hs2 x
  have hHf : ∀ x, (bound' w2 k we msg salt pt v u).Hides x ↔ w.Hides x := fun x => by
    rw [bound'_eq]
    exact (hides_update_same (w := { w2 with table := update w2.table pt (some v) })
      (we' := boundSlot we msg salt pt v u) hw2k rfl rfl x).trans (hH x)
  refine ⟨by simp [hss, h1], by simp [ht, h2], by simp [hrr, h3], fun y => ?_, fun j => ?_, fun x hx => ?_,
    fun x hx => ?_, fun z hz => (hHf z).2 ?_, fun x hx => ?_⟩
  · rw [hv y, bound'_eq]
    exact (view_update_same (w := { w2 with table := update w2.table pt (some v) })
      (we' := boundSlot we msg salt pt v u) hw2k rfl rfl y).symm
  · by_cases cj : j = k
    · subst cj
      simp only [bound'_slots, update_self, SlotRel, BoundRel, boundSlot]
      exact ⟨hy, hg, ha, trivial, rfl, v, u, rfl, rfl, rfl⟩
    · simp only [bound'_slots, update_of_ne cj]; rw [hs2]; exact h5 j
  · by_cases ex : x = pt
    · rw [ex, hpt]; exact length_pt _ _
    · exact h6 x (by simpa [update_of_ne ex, htab2] using hx)
  · exact h7 x ((hHf x).1 hx)
  · rcases hown z hz with c | c
    · exact h8 z c
    · exact c
  · by_cases ex : x = pt
    · exact ⟨k, boundSlot we msg salt pt v u, by simp, by simp [boundSlot], by simp [boundSlot, ex]⟩
    · have hx' : w.table x ≠ none := by simpa [update_of_ne ex, htab2] using hx
      obtain ⟨j, e, hj, hbj, hsj⟩ := h9 x hx'
      have cj : j ≠ k := fun c => by subst c; rw [hw] at hj; cases hj; rw [hb3] at hsj; cases hsj
      exact ⟨j, e, by simp only [bound'_slots, update_of_ne cj]; rw [hs2]; exact hj, hbj, hsj⟩

/-- **After a binding whose salted point the adversary had met, the state is bad.** -/
theorem badD_bind {T₀2 T2 T4 : Tb} {w w2 : W} {k : ℕ} {we : WSlot} {msg : Bytes} {salt : Salt} {pt : Bytes}
    {v u : Out} (hw : w.slots k = some we) (hb3 : we.salted = none)
    (h9 : ∀ x, w.table x ≠ none → ∃ j e, w.slots j = some e ∧ e.bound.isSome ∧ e.salted = some x)
    (hs2 : w2.slots = w.slots) (htab2 : w2.table = w.table) (hv2 : ∀ y, T₀2 y = view w2 T2 y) (hpt0 : T₀2 pt ≠ none)
    (hgrow : ∀ y, T2 y ≠ none → T4 y ≠ none) : BadD (bound' w2 k we msg salt pt v u) T4 := by
  have hv : view w2 T2 pt ≠ none := by rw [← hv2 pt]; exact hpt0
  refine ⟨k, boundSlot we msg salt pt v u, by simp, .inr (.inr ⟨pt, by simp [boundSlot], rfl, ?_⟩)⟩
  unfold view at hv
  rcases htb : w2.table pt with _ | o
  · rw [htb] at hv
    by_cases hh : w2.Hides pt
    · rw [if_pos hh] at hv; exact .inr (.inl (by simpa using hv))
    · rw [if_neg hh] at hv; exact .inl (hgrow pt hv)
  · have hx' : w.table pt ≠ none := by rw [← htab2, htb]; simp
    obtain ⟨j, e, hj, hbj, hsj⟩ := h9 pt hx'
    have cj : j ≠ k := fun c => by subst c; rw [hw] at hj; cases hj; rw [hb3] at hsj; cases hsj
    exact .inr (.inr ⟨j, e, cj, by simp only [bound'_slots, update_of_ne cj]; rw [hs2]; exact hj, hbj, hsj⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

theorem rcB_bind (a : Rho × Mat) (o₀ : S.Off) {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (k : ℕ)
    (msg : Bytes) (w1 : Vec 6 (ZMod 16)) :
    RC (GoalB (.bind k msg w1)) (step' S a (.bind k msg w1) cs) (host S a o₀ false false false none (.bind k msg w1) w)
      T₀ T := by
  have hr0 := hr
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hr
  obtain ⟨s0, t0, r0, sl0⟩ := cs
  obtain ⟨ws, wt, wr, wtab, wown, wsl⟩ := w
  simp only at h1 h2 h3 h5
  subst h2
  have hk := h5 k
  show RC _ (step S a (.bind k msg w1) _) (common S a none true (.bind k msg w1) _) T₀ T
  cases t0 with
  | none => exact rc_pure ⟨rfl, .inl hr0⟩
  | some t =>
  rcases hc : sl0 k with _ | ce <;> rcases hw : wsl k with _ | we <;> rw [hc, hw] at hk <;>
    simp only [SlotRel] at hk
  · simp only [step, common, hc, hw]; exact rc_pure ⟨rfl, .inl hr0⟩
  · obtain ⟨hy, hg, ha, hb⟩ := hk
    obtain ⟨cy, cg, cbound, cans⟩ := ce
    cases cbound with
    | some b =>
      simp only [BoundRel] at hb
      simp only [step, common, hc, hw, hb.1]; exact rc_pure ⟨rfl, .inl hr0⟩
    | none =>
      simp only [BoundRel] at hb
      obtain ⟨hb1, hb2, hb3⟩ := hb
      simp only [step, common, hc, hw, hb1, hb2, fresh, bindPre, bindPost, digest, challengeOf, if_true,
        LawfulMonad.bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp]
      simp only at hy hg ha
      set w0 : W := { s := ws, t := some t, r := wr, table := wtab, own := wown, slots := wsl } with hw0
      refine rc_bind (rc_sample _ _ _) fun r0' r0'' h0' => ?_
      obtain ⟨e0, t0e, t0e'⟩ := h0'
      rw [e0, t0e, t0e']
      refine rc_bind (rc_call_look h4 _) fun r1 r1' h1' => ?_
      obtain ⟨e1, hv1, hs1, ht1, htab1, hss1, hrr1, hown1⟩ := h1'
      rw [e1]
      refine rc_bind (rc_call_look hv1 _) fun r2 r2' h2' => ?_
      obtain ⟨e2, hv2, hs2, ht2, htab2, hss2, hrr2, hown2⟩ := h2'
      rw [e2]
      set pt := take 64 r2'.1.1 ++ w1Encode w1 with hpt
      set w2 := r2'.1.2 with hw2
      have hs2' : w2.slots = wsl := hs2.trans hs1
      have htab2' : w2.table = wtab := htab2.trans htab1
      refine rc_bind (rc_call_sample pt r2.2 r2'.2) fun r3 r3' h3 => ?_
      rcases h3 with ⟨e3, hpt0, t3, t3'⟩ | ⟨hpt0, t3'⟩
      · -- the salted point is new: one value, written on both sides
        rw [e3]
        set w'' : W := { w2 with table := update w2.table pt (some r3'.1) } with hw''
        have hv3 : ∀ y, r3.2 y = view w'' r3'.2 y := fun y => by
          rw [t3, t3']
          by_cases ey : y = pt
          · subst ey; simp [view, hw'', e3]
          · rw [update_of_ne ey, hv2 y]; unfold view; simp [hw'', update_of_ne ey, hides_table]
        have hl1'' : ∀ x, w''.table x ≠ none → x.length = 832 := fun x hx => by
          by_cases ex : x = pt
          · rw [ex, hpt]; exact length_pt _ _
          · exact h6 x (by simpa [hw'', update_of_ne ex, htab2'] using hx)
        have hl2'' : ∀ x, w''.Hides x → x.length = 129 ∨ x.length = 832 := fun x hx =>
          h7 x ((hides_of_slots hs2' x).1 hx)
        have hct : (take 48 r3'.1).length ≠ 129 ∧ (take 48 r3'.1).length ≠ 832 := by rw [length_take48]; omega
        refine rc_bind (rc_call_plain hv3 hl1'' hl2'' hct) fun r4 r4' h4' => ?_
        obtain ⟨e4, hv4⟩ := h4'
        rw [e4]
        refine rc_pure ⟨rfl, .inl ?_⟩
        exact relB_bind_good hr0 hw hc hb3 hy hg ha hs2' htab2' (hss2.trans hss1) (ht2.trans ht1) (hrr2.trans hrr1)
          (fun z hz => by
            rcases hown2 z hz with c | c
            · exact hown1 z c
            · exact .inr ((hides_of_slots hs1 z).1 c)) hv4
      · -- the salted point was answered before: a bad state
        refine rc_bind (rc_grow _ _ _ _) fun r4 r4' h4' => rc_pure ⟨rfl, .inr ?_⟩
        exact badD_bind hw hb3 h9 hs2' htab2' hv2 hpt0 (fun y hy' => h4' y (by rw [t3']; exact hy'))
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- One step keeps every slot with its hidden points, a bound slot's binding and salted point, and the reductions' own
answers. -/
def WMono (w w' : W) : Prop :=
  (∀ k e, w.slots k = some e → ∃ e', w'.slots k = some e' ∧ e'.inp = e.inp ∧ e'.pt = e.pt ∧
    (e.bound.isSome → e'.bound = e.bound ∧ e'.salted = e.salted)) ∧ ∀ z, w.own z ≠ none → w'.own z ≠ none

theorem wMono_refl (w : W) : WMono w w := ⟨fun k e h => ⟨e, h, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, fun _ h => h⟩
theorem wMono_of {w w' : W} (hs : w'.slots = w.slots) (ho : ∀ z, w.own z ≠ none → w'.own z ≠ none) : WMono w w' :=
  ⟨fun k e h => ⟨e, by rw [hs]; exact h, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩, ho⟩
theorem wMono_trans {w1 w2 w3 : W} (h1 : WMono w1 w2) (h2 : WMono w2 w3) : WMono w1 w3 := by
  refine ⟨fun k e h => ?_, fun z hz => h2.2 z (h1.2 z hz)⟩
  obtain ⟨e2, hk2, i2, p2, s2⟩ := h1.1 k e h
  obtain ⟨e3, hk3, i3, p3, s3⟩ := h2.1 k e2 hk2
  refine ⟨e3, hk3, i3.trans i2, p3.trans p2, fun hb => ?_⟩
  obtain ⟨b2, sa2⟩ := s2 hb
  obtain ⟨b3, sa3⟩ := s3 (by rw [b2]; exact hb)
  exact ⟨b3.trans b2, sa3.trans sa2⟩
theorem wMono_update {w w' : W} (hm : WMono w w') (k : ℕ) (e' : WSlot)
    (he : ∀ e, w.slots k = some e → e'.inp = e.inp ∧ e'.pt = e.pt ∧ (e.bound.isSome → e'.bound = e.bound ∧ e'.salted = e.salted)) :
    WMono w { w' with slots := update w'.slots k (some e') } := by
  refine ⟨fun j e h => ?_, hm.2⟩
  by_cases c : j = k
  · subst c; obtain ⟨h1, h2, h3⟩ := he e h; exact ⟨e', by simp, h1, h2, h3⟩
  · obtain ⟨e'', h1, h2⟩ := hm.1 j e h
    exact ⟨e'', by simp only [update_of_ne c]; exact h1, h2⟩

theorem look_mono (w : W) (x : Bytes) : Leaves (fun r : Out × W => WMono w r.2) (look w x) := by
  unfold look
  split
  · exact wMono_refl w
  · split
    · split
      · exact wMono_refl w
      · exact fun v => wMono_of rfl fun z hz => by
          by_cases e : z = x
          · subst e; simp
          · simpa [update_of_ne e] using hz
    · exact leaves_map _ fun _ => wMono_refl w

theorem bindPre_mono (a : Rho × Mat) (t : Vec 6 Fq) (msg : Bytes) (w : W) :
    Leaves (fun c : (Salt × Out) × W => WMono w c.2) (bindPre a t msg w) := by
  unfold bindPre
  refine leaves_seq' _ fun salt => leaves_seq (look_mono w _) fun r1 h1 => ?_
  obtain ⟨h0, st1⟩ := r1
  exact leaves_seq (look_mono st1 _) fun r2 h2 => wMono_trans h1 h2

/-- **Each step of the game that draws at binding keeps slots, bindings, salted points and own answers.** -/
theorem hostD_mono (a : Rho × Mat) (o₀ : S.Off) (x : Move S.X S.Off) (w : W) :
    Leaves (fun r => WMono w r.2) (host S a o₀ false false false none x w) := by
  cases x with
  | hash y => exact look_mono w y
  | key r o =>
    show Leaves _ (pure _)
    cases w.t <;> exact wMono_of rfl fun _ h => h
  | «show» k g =>
    simp only [host, showing]
    rcases ht : w.t with _ | t
    · exact wMono_refl w
    rcases hs : w.slots k with _ | e
    · dsimp only
      by_cases hk : k < S.cap
      · rw [if_pos hk]
        refine leaves_seq' _ fun c => leaves_seq' _ fun v => ?_
        dsimp only [showPost]
        exact leaves_seq' _ fun u => wMono_update (wMono_refl w) k _ fun e' he => by rw [hs] at he; cases he
      · rw [if_neg hk]; exact wMono_refl w
    · exact wMono_refl w
  | bind k msg w1 =>
    simp only [host, common]
    rcases ht : w.t with _ | t
    · exact wMono_refl w
    rcases hs : w.slots k with _ | e
    · exact wMono_refl w
    dsimp only
    rcases hb : e.bound with _ | bb
    · refine leaves_seq (bindPre_mono a t msg w) fun c hc => leaves_seq' _ fun v => ?_
      dsimp only [bindPost]
      refine leaves_seq' _ fun u => wMono_update hc k _ fun e' he => ?_
      rw [hs] at he; cases he
      exact ⟨rfl, rfl, fun h => by rw [hb] at h; cases h⟩
    · exact wMono_refl w
  | answer k =>
    show Leaves _ (pure _)
    rcases hs : w.slots k with _ | e
    · exact wMono_refl w
    · dsimp only
      split
      · exact wMono_update (wMono_refl w) k _ fun e' he => by rw [hs] at he; cases he; exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
      · exact wMono_refl w

/-- **A bad state stays bad.** -/
theorem badD_mono {w w' : W} {T T' : Tb} (hm : WMono w w') (hT : ∀ y, T y ≠ none → T' y ≠ none) (hb : BadD w T) :
    BadD w' T' := by
  obtain ⟨k, e, hk, hc⟩ := hb
  obtain ⟨e', hk', hi, hp, hs⟩ := hm.1 k e hk
  refine ⟨k, e', hk', ?_⟩
  rcases hc with c | c | ⟨pt, hbd, hsa, c⟩
  · exact .inl (by rw [hi]; exact hT _ c)
  · exact .inr (.inl (by rw [hp]; exact hT _ c))
  · obtain ⟨hb', hs'⟩ := hs hbd
    refine .inr (.inr ⟨pt, by rw [hb']; exact hbd, by rw [hs']; exact hsa, ?_⟩)
    rcases c with c | c | ⟨j, ej, hj, hjk, hbj, hsj⟩
    · exact .inl (hT _ c)
    · exact .inr (.inl (hm.2 _ c))
    · obtain ⟨ej', hj', -, -, hsj'⟩ := hm.1 j ej hjk
      obtain ⟨hbj', hsj''⟩ := hsj' hbj
      exact .inr (.inr ⟨j, ej', hj, hj', by rw [hbj']; exact hbj, by rw [hsj'']; exact hsj⟩)
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
variable {S : Signer}

/-- A test run on `H` in the core game and the same test on the adversary's view in the other game give one result. -/
theorem rc_serve_look {β : Type} (p : P β) {T₀ T : Tb} {w : W} (h : ∀ y, T₀ y = view w T y) :
    RC (fun r r' => r.1 = r'.1.1) p (p.serve (fun x s => look s x) w) T₀ T := by
  induction p generalizing T₀ T w with
  | ret a => exact rc_pure rfl
  | draw l k ih =>
    show RC _ (sample l >>= k) (sample l >>= fun b => (k b).serve _ w) T₀ T
    refine rc_bind (rc_sample _ _ _) fun r r' hr => ?_
    obtain ⟨e, t1, t2⟩ := hr
    rw [e, t1, t2]; exact ih r'.1 h
  | ask x k ih =>
    show RC _ (call x >>= k) (look w x >>= fun r => (k r.1).serve _ r.2) T₀ T
    refine rc_bind (rc_call_look h x) fun r r' hr => ?_
    rw [hr.1]; exact ih r'.1.1 hr.2.1

theorem consent_iff {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (out : Bytes × Salt × Sig) :
    noReuse cs.slots out ↔ consentW w out := by
  have h5 := hr.2.2.2.2.1
  unfold noReuse consentW
  constructor
  · intro h k e hk b hb
    have := h5 k
    rw [hk] at this
    rcases hc : cs.slots k with _ | ce <;> rw [hc] at this <;> simp only [SlotRel] at this
    obtain ⟨-, -, -, hbr⟩ := this
    rcases hcb : ce.bound with _ | bb <;> rw [hcb] at hbr <;> simp only [BoundRel] at hbr
    · rw [hbr.1] at hb; cases hb
    · rw [hbr.1] at hb; cases hb
      exact h k ce hc bb (by rw [hcb]; rfl)
  · intro h k ce hc b hb
    have := h5 k
    rw [hc] at this
    rcases hw : w.slots k with _ | we <;> rw [hw] at this <;> simp only [SlotRel] at this
    obtain ⟨-, -, -, hbr⟩ := this
    rw [Option.mem_def] at hb
    rw [hb] at hbr; simp only [BoundRel] at hbr
    exact h k we hw (b.msg, b.salt) (by rw [hbr.1]; rfl)

/-- **The end agrees.** -/
theorem fin_le {cs : State S} {T₀ T : Tb} {w : W} (hr : RelB cs T₀ w T) (a : Rho × Mat) (out : Bytes × Salt × Sig) :
    oddsAt (winsE noReuse a out cs) T₀ ≤ oddsAt (fin a out w) T := by
  have h2 := hr.2.1
  unfold winsE fin
  rw [← h2]
  cases cs.t with
  | none => exact (le_refl (oddsAt (pure False) T₀)).trans (by simp [oddsAt])
  | some t =>
    have c := rc_bind (rc_serve_look (accepts call 55 (PK.of a t) (formatted out.2.1 out.1) out.2.2) hr.2.2.2.1)
      (f := fun ok => pure (ok ∧ noReuse cs.slots out))
      (f' := fun r => pure (r.1 ∧ consentW w out)) (R := fun r r' => r.1 = r'.1) fun r r' e => rc_pure (by
        rw [e, consent_iff hr])
    have := Coupled.mean_fst_le c (fun _ _ h => h) (F := fun p : Prop => ind p) (fun _ => ind_le_one _)
    simp only [one_mul, add_zero] at this
    unfold oddsAt
    dsimp only
    rw [map_eq_bind_pure_comp]
    exact this
end Freshet.Core.Games

namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Freshet.Tools Classical Finset Function
open scoped ENNReal
variable {S : Signer}

theorem oddsAt_serve_eq {σ α : Type} (k : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ))
    (p : Prog (Move S.X S.Off) Move.Reply α) (s : σ) (fin' : α × σ → Prg Prop) (T : Tb) :
    oddsAt (p.serve k s >>= fin') T = mean (lawWith (under roH k) p (s, T)) fun r => oddsAt (fin' (r.1, r.2.1)) r.2.2 := by
  rw [oddsAt_seq, mean_lawWith_serve]

/-- What the game that draws at binding ends with: the chance of a bad state. -/
def badD (o₀ : S.Off) (𝒜 : Adversary S) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean S.share fun s =>
    mean (lawWith (under roH (host S a o₀ false false false none)) (𝒜 a) (W.start s, fun _ => none))
      fun r => ind (BadD r.2.1 r.2.2)

/-- **Hop B.** The core game with the reductions' draws wins at most as often as the game that draws at binding, plus
the chance that the latter meets a bad state. -/
theorem odds_game'_le (o₀ : S.Off) (𝒜 : Adversary S) :
    oddsAt (game' S noReuse 𝒜) (fun _ => none) ≤
      oddsAt (game S o₀ false false false 𝒜) (fun _ => none) + badD o₀ 𝒜 := by
  unfold game' game badD
  rw [oddsAt_sample, oddsAt_sample, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [oddsAt_sample, oddsAt_sample, ← mean_add]
  refine mean_mono _ fun s _ => ?_
  rw [oddsAt_serve_eq, oddsAt_serve_eq, ← mean_add]
  refine mean_lawWith_rel_until_bad (h := under roH (step' S a)) (h' := under roH (host S a o₀ false false false none))
    (fun u v => RelB u.1 u.2 v.1 v.2) (fun v => BadD v.1 v.2) ?step ?stays (fun r => by
      unfold oddsAt; exact mean_le_one _ fun _ => ind_le_one _)
    (fun out u v h => fin_le h a out) (𝒜 a) (.inl ?start)
  case start =>
    refine ⟨rfl, rfl, rfl, fun y => ?_, fun k => trivial, fun x h => by simp [W.start] at h,
      fun x h => by obtain ⟨k, e, h, -⟩ := h; simp [W.start] at h, fun x h => by simp [W.start] at h,
      fun x h => by simp [W.start] at h⟩
    simp [view, W.start, W.Hides]
  case step =>
    intro x u v hr _
    obtain ⟨cs, T₀⟩ := u
    obtain ⟨w, T⟩ := v
    have c : RC (GoalB x) (step' S a x cs) (host S a o₀ false false false none x w) T₀ T := by
      cases x with
      | hash y => exact rcB_hash a o₀ hr y
      | key r o => exact rcB_key a o₀ hr r o
      | «show» k g => exact rcB_show a o₀ hr k g
      | bind k msg w1 => exact rcB_bind a o₀ hr k msg w1
      | answer k => exact rcB_answer a o₀ hr k
    unfold under
    exact Coupled.map (c.mono (fun r r' h => h) le_rfl le_rfl)
  case stays =>
    intro x v hb r hr
    obtain ⟨w, T⟩ := v
    rw [under, PMF.mem_support_map_iff] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hm := lawWith_leaves (hostD_mono a o₀ x w) T r0 hr0
    refine badD_mono hm (fun y hy => ?_) hb
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hy
    rw [ro_keeps _ _ ho r0 hr0]; simp
end Freshet.Core.Games
