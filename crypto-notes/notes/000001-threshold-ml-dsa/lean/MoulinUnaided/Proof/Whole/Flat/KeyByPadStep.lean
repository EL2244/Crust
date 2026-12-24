import Moulin.Proof.Majority.Roster.FlatPadBase
import Moulin.Proof.Majority.Roster.FlatPadStep
import MoulinUnaided.Proof.Whole.Flat.KeyByPadBase
open Common.Hop MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open Common.Hop (fixed_bind fixed_map)
variable {G : Setup} {gs : Gates G} {x : Lanes} {s : Bool} {r r' : ℕ} {O : (z : Ora) → z.Ans}

theorem fixed_draw {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF β) : fixed g (sample p : Prog Z V β) = p := PMF.bind_pure p
theorem fixed_then {Z β γ : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V β} {a : β} (e : fixed g p = .pure a)
    (f : β → Prog Z V γ) : fixed g (p >>= f) = fixed g (f a) := by rw [Hop.fixed_bind, e, PMF.pure_bind]
abbrev PadMap (G : Setup) := Key G → Option (Streams G Long)
structure Pads (gs : Gates G) (p : PadMap G) (t : Bool → PadMap G) : Prop where
  past : ∀ P r L, gs.length ≤ r → p (P, r, L) = none
  own : ∀ s P r r' L, gs.pick s r = some r' → t s (P, r', L) = p (P, r, L)
  past' : ∀ s P r' L, gs.count s ≤ r' → t s (P, r', L) = none
theorem Pads.set {p : PadMap G} {t : Bool → PadMap G} (h : Pads gs p t) (hp : gs.pick s r = some r') (P L v) :
    Pads gs (update p (P, r, L) v) (update t s (update (t s) (P, r', L) v)) := by
  have lt := (Gates.pick_iff.1 hp).1
  refine ⟨fun P' k L' hk => ?_, fun s' => ?_, fun s' => ?_⟩
  · rw [update_of_ne (by simp; omega)]; exact h.past P' k L' hk
  · refine each_side (p := fun s' (b : PadMap G) => ∀ P' k k' L', gs.pick s' k = some k' → b (P', k', L') = update p (P, r, L) v (P', k, L'))
      (fun P' k k' L' hk => ?_) (fun s' e P' k k' L' hk => ?_) s'
    · have i : k' = r' ↔ k = r := ⟨fun e => Gates.pick_inj (e ▸ hk) hp, fun e => Option.some.inj ((e ▸ hk).symm.trans hp)⟩
      simp only [update_apply, Prod.mk.injEq, i, h.own s P' k k' L' hk]
    · rw [update_of_ne, h.own s' P' k k' L' hk]
      intro e'
      cases e'
      rw [pick_ne hp e] at hk; cases hk
  · refine each_side (p := fun s' (b : PadMap G) => ∀ P' k' L', gs.count s' ≤ k' → b (P', k', L') = none)
      (fun P' k L' hk => ?_) (fun s' _ => h.past' s') s'
    have := Gates.pick_lt hp
    rw [update_of_ne (by simp; omega)]; exact h.past' s P' k L' hk

def Trips (gs : Gates G) (s : Bool) (a b : Option (Key G × Party G × Long)) : Prop :=
  (a = none ∧ b = none) ∨ ∃ P r r' L y, gs.pick s r = some r' ∧ a = some ((P, r, L), y) ∧ b = some ((P, r', L), y)
theorem trips {z z' : Box.State G} (h : Marked gs x z) (k : Holding gs s z z') (y y' : Call G) (o : Option Msg)
    (hm : o.isSome → (PadLayer.moved y z.requests = none ∧ PadLayer.moved y' z'.requests = none) ∨ ∃ a r', gs.pick s a.run = some r' ∧
      PadLayer.moved y z.requests = some a ∧ PadLayer.moved y' z'.requests = some { a with run := r' }) :
    Trips gs s (trip y o z) (trip y' o z') := by
  rcases o with _ | o
  · exact .inl ⟨by simp [trip], by simp [trip]⟩
  rcases hm rfl with ⟨e, e'⟩ | ⟨a, r', hp, e, e'⟩
  · exact .inl ⟨by simp [trip, e], by simp [trip, e']⟩
  have d : due { a with run := r' } o = due a o := rfl
  have hr := k.run h hp
  rcases hu : z.runs[a.run]? with _ | u
  · exact .inl ⟨by simp [trip, e, hu], by simp [trip, e', hr, hu]⟩
  rcases hd : due a o with _ | v
  · exact .inl ⟨by simp [trip, e, hd], by simp [trip, e', d, hd]⟩
  · exact .inr ⟨u.parties, a.run, r', a.seen, (a.party, vec (field a.seen v)), hp, by simp [trip, e, hu, hd],
      by simp [trip, e', hr, hu, d, hd]⟩
theorem trip_some {y : Call G} {o z v} (h : trip y o z = some v) : o.isSome := by
  cases o
  · simp [trip] at h
  · rfl
theorem stepped_couples {z z' : PadLayer.State G} {t : Bool → PadMap G} (h : Pads gs z.pads t) (e : t s = z'.pads) {y y' : Call G} {o w w'}
    (hw : Trips gs s (trip y o w.1) (trip y' o w'.1)) :
    Couples (fixed O (z.stepped y (o, w))) (fixed O (z'.stepped y' (o, w'))) fun a b => a.1 = b.1 ∧ (a.1.1 = o ∨ o.isSome ∧ a.1.1 = some .quiet) ∧
      a.2.w = w ∧ b.2.w = w' ∧ Pads gs a.2.pads (update t s b.2.pads) := by
  unfold State.stepped
  rcases hw with ⟨a, b⟩ | ⟨P, r, r', L, v, hp, a, b⟩
  · simp only [a, b, Option.elim]
    exact .pure ⟨rfl, .inl rfl, rfl, rfl, by rw [← e, update_eq_self]; exact h⟩
  · simp only [a, b, Option.elim, Hop.fixed_map, fixed_draw]
    have := h.own s P r r' L hp
    refine (Couples.same _).map fun π _ q => ?_
    subst q
    rw [← e, this]
    exact ⟨rfl, .inr ⟨trip_some a, rfl⟩, rfl, rfl, h.set hp P L _⟩
theorem join_up {y : Call G} (hy : Outer y) {w : Box.State G × Moulin.Engine.Tossed (eng G)} {o z₁}
    (e : fixed O (Box.answer y w.1) = .pure (o, z₁)) : fixed O (Join.answer (.up ⟨y, hy⟩) w) = .pure (o, z₁, w.2) := by
  show fixed O (_ <$> Box.answer y w.1) = _
  rw [Hop.fixed_map, e, PMF.pure_map]
theorem pure_inj {β : Type} {a b : β} (h : PMF.pure a = PMF.pure b) : a = b := by
  have : a ∈ (PMF.pure b).support := h ▸ (PMF.mem_support_pure_iff a a).2 rfl
  exact (PMF.mem_support_pure_iff b a).1 this

variable {z : PadLayer.State G} {t : Bool → PadLayer.State G}
def Below (gs : Gates G) (x : Lanes) (s : Bool) (r : ℕ) (relay : Bool) (must : Prop) (n : Option ℕ) (z : PadLayer.State G) (t : Bool → PadLayer.State G)
    (a b : PadLayer.State G) : Prop := Seven gs x a.w.1 (update (fun s => (t s).w.1) s b.w.1) ∧
  Pads gs a.pads (update (fun s => (t s).pads) s b.pads) ∧ Grew gs r relay must z.w.1 a.w.1 ∧ Waved r n z.w.1 a.w.1
theorem pad_net (U : UpNet) (h : Seven gs x z.w.1 fun s => (t s).w.1) (hp : Pads gs z.pads fun s => (t s).pads) (r j y)
    (cap : ¬ ∃ n ∈ gs.tries r j y, G.N < z.w.1.met + n) :
    Couples (fixed O (PadLayer.answer (CheckLayer.net r j y) z)) (fixed O (PadLayer.answer (CheckLayer.net (gs.rank r) j y) (t (gs.side r)))) fun a b =>
      a.1 = b.1 ∧ (a.1.1.isSome → r < gs.length) ∧ Below gs x (gs.side r) r false (∃ σ, a.1.1 = some (.opening σ))
        (if a.1.1.isSome then gs.tries r j y else none) z t a.2 b.2 := by
  obtain ⟨o, z₁, z₂, e₁, e₂, sv, gr, wv⟩ := (U G O gs x _ _ h r j y).2 cap
  have lt : o.isSome → r < gs.length := fun ho => by
    by_contra hr
    have : z.w.1.runs[r]? = none := List.getElem?_eq_none (by rw [h.1.length]; omega)
    have e : fixed O (Box.answer (.net r j y) z.w.1) = .pure (none, z.w.1) := by
      simp only [Box.answer, State.inRun, State.tried, this, Option.elim]; rfl
    cases pure_inj (e₁.symm.trans e); cases ho
  have tr : Trips gs (gs.side r) (trip (.net r j y) o z₁) (trip (.net (gs.rank r) j y) o z₂) := by
    refine trips sv.1 sv.own _ _ o fun ho => ?_
    cases y <;> try exact .inl ⟨rfl, rfl⟩
    have w := wv.1
    simp only [ho, if_true, Gates.tries, Option.map_some, Option.toList_some] at w
    obtain ⟨l, a, el⟩ : ∃ l a, z₁.requests = l ++ [a] := by
      rcases List.eq_nil_or_concat z₁.requests with e | ⟨l, a, e⟩
      · simp [e] at w
      · exact ⟨l, a, by simp [e]⟩
    have ha : a.run = r := by
      have := congrArg List.getLast? w
      simpa [el] using this
    have pk := Gates.pick_side (lt ho)
    exact .inr ⟨a, gs.rank r, ha ▸ pk, by simp [PadLayer.moved, el], by simp [PadLayer.moved, sv.own.waves, el, ha, pk]⟩
  refine .of_eq (fixed_then (join_up (by exact trivial) e₁) _) (fixed_then (join_up (by exact trivial) e₂) _) ?_
  refine (stepped_couples (w := (z₁, _)) (w' := (z₂, _)) hp rfl tr).mono fun a b ⟨e, ho, ea, eb, pd⟩ => ?_
  have i : a.1.1.isSome = o.isSome := by
    rcases ho with e | ⟨e, e'⟩
    exacts [by rw [e], by rw [e', e]; rfl]
  refine ⟨e, fun q => lt (i ▸ q), ?_⟩
  rw [Below, ea, eb, i]
  refine ⟨sv, pd, gr.weak fun ⟨σ, q⟩ => ⟨σ, ?_⟩, wv⟩
  rcases ho with e | ⟨_, e'⟩
  exacts [e ▸ q, by cases e'.symm.trans q]
theorem pad_relay (U : UpRelay) (h : Seven gs x z.w.1 fun s => (t s).w.1) (hp : Pads gs z.pads fun s => (t s).pads) (r j L) :
    Couples (fixed O (PadLayer.answer (.up ⟨.relay r j L, trivial⟩) z)) (fixed O (PadLayer.answer (.up ⟨.relay (gs.rank r) j L, trivial⟩) (t (gs.side r))))
      fun a b => a.1 = b.1 ∧ Below gs x (gs.side r) r true False none z t a.2 b.2 := by
  obtain ⟨o, z₁, z₂, e₁, e₂, sv, gr, wv⟩ := U G O gs x _ _ h r j L
  refine .of_eq (fixed_then (join_up (by exact trivial) e₁) _) (fixed_then (join_up (by exact trivial) e₂) _) ?_
  exact .pure ⟨rfl, sv, by rw [update_eq_self]; exact hp, gr, wv⟩
theorem pad_turn (U : UpTurn) (h : Seven gs x z.w.1 fun s => (t s).w.1) (hp : Pads gs z.pads fun s => (t s).pads) (c y) :
    let l := z.w.1.requests.map fun a => (gs.side a.run, a.run); let w := l.getD c (false, 0)
    Couples (fixed O (PadLayer.answer (.up ⟨.turn c y, trivial⟩) z)) (fixed O (PadLayer.answer (.up ⟨.turn (rank (l.map (·.1)) c) y, trivial⟩) (t w.1)))
      fun a b => a.1 = b.1 ∧ Below gs x w.1 w.2 false False none z t a.2 b.2 := by
  intro l w
  obtain ⟨o, z₁, z₂, e₁, e₂, sv, gr, wv⟩ := U G O gs x _ _ h c y
  have el : l = z₁.requests.map fun a => (gs.side a.run, a.run) := by
    have := congrArg (List.map fun k => (gs.side k, k)) wv.1
    simpa [Function.comp_def] using this.symm
  have el' : l.map (·.1) = z₁.requests.map fun a => gs.side a.run := by simp [el]
  have tr : Trips gs w.1 (trip (.turn c y) o z₁) (trip (.turn (rank (l.map (·.1)) c) y) o z₂) := by
    refine trips sv.1 sv.own _ _ o fun _ => ?_
    rcases e : z₁.requests[c]? with _ | a
    · have hc := List.getElem?_eq_none_iff.1 e
      have w1 : w.1 = false := by simp [w, el, e]
      refine .inl ⟨e, List.getElem?_eq_none ?_⟩
      rw [sv.own.waves, length_filterMap_side (sv.1.wave_side _), el', rank_past (by simpa using hc), w1]
    · have w1 : w.1 = gs.side a.run := by simp [w, el, e]
      obtain ⟨g, hg, -⟩ := sv.1.waves a (List.mem_of_getElem? e)
      have pk := Gates.pick_side (List.getElem?_eq_some_iff.1 hg).1
      refine .inr ⟨a, gs.rank a.run, w1 ▸ pk, e, ?_⟩
      show z₂.requests[_]? = _
      rw [sv.own.waves, el', getElem?_rank (sv.1.wave_side _) e w1.symm, w1, pk]; rfl
  refine .of_eq (fixed_then (join_up (by exact trivial) e₁) _) (fixed_then (join_up (by exact trivial) e₂) _) ?_
  refine (stepped_couples (w := (z₁, _)) (w' := (z₂, _)) hp rfl tr).mono fun a b ⟨e, _, ea, eb, pd⟩ => ⟨e, ?_⟩
  rw [Below, ea, eb]
  exact ⟨sv, pd, gr, wv⟩
end MoulinUnaided.Whole.Marking.Spot.Pairs
