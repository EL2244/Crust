import Moulin.Proof.Majority.Link.FullPost
import Moulin.Proof.Majority.Link.FullPostBase
import Moulin.Proof.Majority.Roster.LoneFull
import Moulin.Proof.Majority.Roster.LoneFullHost
open Common.Hop Moulin.Proof.Real.Full MoulinUnaided.Box MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace Moulin.Proof.Strung.Lone.Full
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine (Task)
open Moulin.Engine.Maj.Full (Later Side Redraws Weighs Sighted)
open Moulin.Engine.Maj.Dig (merge Pairs)
open Moulin.Engine.Maj.Full.Strung.Lone (Sound)
open Moulin.Proof.Real.Full hiding Post seats side call
open MoulinUnaided.Whole.CheckKeys (Post)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : Setup} {α β γ : Type}

variable (last : α → MoulinUnaided.Box.State G → X Bool) (pk : Shared.Gauss.Key → Vec 6 Fq → Bytes)
def Good (z : MoulinUnaided.Whole.CheckKeys.Post G) : Prop := ∀ P g L, (z.2.2.2.pads (P, g, L)).isSome → g < z.2.2.2.w.1.runs.length
def view (z : MoulinUnaided.Whole.CheckKeys.Post G) : Sighted (eng G) (Item G) :=
  (fun r j => (z.2.2.2.w.1.place r j).seen, z.2.2.2.w.1.requests.map fun a => (a.party, a.run, a.seen))
abbrev into (z : MoulinUnaided.Whole.CheckKeys.Post G) (p : MoulinUnaided.Whole.PadLayer.State G) : MoulinUnaided.Whole.CheckKeys.Post G := (z.1, z.2.1, z.2.2.1, p)
theorem still {z z' : MoulinUnaided.Whole.CheckKeys.Post G} (hz : Good z) (h : z'.2.2.2.w.1.runs = z.2.2.2.w.1.runs) (h' : z'.2.2.2.pads = z.2.2.2.pads) :
    Good z' ∧ (side pk).pads z' = (side pk).pads z :=
  ⟨fun P g L => by rw [h, h']; exact hz P g L, funext₂ fun g L => by simp only [side, seats, h, h']⟩
theorem waved {y : Later (eng G) (Item G)} {x} (h : Waved y = some x) (z : MoulinUnaided.Whole.CheckKeys.Post G) : ∃ p : X (Option Msg × MoulinUnaided.Box.State G),
    Leaves (Ran z.2.2.2.w.1 x) p ∧ ∀ (f : Option Shown × MoulinUnaided.Whole.CheckKeys.Post G → β), (fun r => f (Real.Full.shown y r.1, r.2)) <$>
      (MoulinUnaided.Whole.CheckKeys.bound true last).answer (Real.Full.call y, none) z = p >>= fun o => (fun r => f (r.1.1.map fun m => ((m, r.1.2), []), into z r.2)) <$>
        z.2.2.2.stepped x (o.1, o.2, z.2.2.2.w.2) := by
  rcases y with ⟨r, j, _ | _ | _ | _ | _ | ⟨ts, m⟩ | _ | _ | _⟩ | _ | ⟨c, y⟩ <;> simp only [Waved] at h <;> try cases h
  · split at h <;> cases h
    rename_i hj
    refine ⟨_, ran_inRun (r := r) _ fun u => kept_step _ r j u (.request ts m), fun f => ?_⟩
    simp only [MoulinUnaided.Whole.CheckKeys.bound, naming, MoulinUnaided.Whole.CheckKeys.host, Real.Full.call, MoulinUnaided.Whole.CheckKeys.layer, if_neg hj]
    show _ <$> _ <$> _ <$> (fun r : _ × _ => (((r.1, []), z.2.1), r.2)) <$> _ <$> (_ <$> MoulinUnaided.Box.answer (.net r j (.request ts m)) _ >>= _) = _
    erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, bind_map_left, _root_.map_bind]
    rfl
  · refine ⟨_, ran_turn _ c y, fun f => ?_⟩
    show _ <$> _ <$> _ <$> (fun r : _ × _ => (((r.1, []), z.2.1), r.2)) <$> _ <$> (_ <$> MoulinUnaided.Box.answer (.turn c y) _ >>= _) = _
    erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, bind_map_left, _root_.map_bind]
    rfl
theorem calm {y : Later (eng G) (Item G)} (h : Waved y = none) (z : MoulinUnaided.Whole.CheckKeys.Post G) : Leaves (fun r => (Real.Full.shown y r.1).any (·.1.2.isSome) = false ∨
      (∀ l : List β, Engine.Maj.Dig.moved wave y.deed l = none)) ((MoulinUnaided.Whole.CheckKeys.bound true last).answer (Real.Full.call y, none) z) ∧
    Leaves (fun r => r.2.2.2.2.w.1.runs = z.2.2.2.w.1.runs ∧ r.2.2.2.2.pads = z.2.2.2.pads) ((MoulinUnaided.Whole.CheckKeys.bound true last).answer (Real.Full.call y, none) z) := by
  have go (hw : Weighs Real.Full.weight (MoulinUnaided.Whole.CheckKeys.layer 0 (z.1.keys id) (Real.Full.call y) z.2.1) 0) : Leaves (fun r => r.2.2.2.2.w.1.runs = z.2.2.2.w.1.runs ∧
      r.2.2.2.2.pads = z.2.2.2.pads) ((MoulinUnaided.Whole.CheckKeys.bound true last).answer (Real.Full.call y, none) z) := by
    rw [show (MoulinUnaided.Whole.CheckKeys.bound true last).answer (Real.Full.call y, none) z = (fun r => (r.1, z.1, r.2)) <$>
      MoulinUnaided.Whole.CheckKeys.host 0 (z.1.keys id) true MoulinUnaided.Whole.CheckLayer.padded (Real.Full.call y) z.2 by cases y <;> rfl]
    refine leaves_to (leaves_to (leaves_serve (fun w : Notes G × MoulinUnaided.Whole.PadLayer.State G => w.2.w.1.runs = z.2.2.2.w.1.runs ∧
      w.2.pads = z.2.2.2.pads) ?_ hw ⟨rfl, rfl⟩))
    rintro (⟨⟨_ | _ | _ | _ | _ | ⟨r, j, x⟩ | ⟨r, j, L⟩ | _ | _ | _, _⟩ | _ | _⟩ | _ | _ | _ | ⟨r, j, l⟩) w h0 hw <;> try cases h0
    · refine leaves_to (leaves_bind (P := fun o => o.2.1.runs = w.2.w.1.runs)
        (leaves_to (leaves_imp (ran_inRun _ fun u => kept_step _ r j u x) fun _ h => h.1)) fun o ho => ?_)
      have : trip (.net r j x) o.1 o.2.1 = none := by cases x <;> first | rfl | simp [Real.Full.weight, wave] at h0
      rw [State.stepped, this]; exact ⟨ho.trans hw.1, hw.2⟩
    · exact leaves_to (leaves_to (leaves_to (leaves_imp (ran_inRun _ fun u => kept_follow _ r j u L)
        fun _ h => ⟨h.1.trans hw.1, hw.2⟩)))
    · exact hw
    · exact hw
    · exact fun _ _ => hw
    · exact hw
    · refine ⟨Eq.trans ?_ hw.1, hw.2⟩
      show (waived _ r j l).runs = _
      unfold waived; split <;> rfl
  rcases y with ⟨r, j, x⟩ | ⟨r, j, L⟩ | _
  · by_cases hj : j ∈ G.C
    · simp only [MoulinUnaided.Whole.CheckKeys.bound, naming, MoulinUnaided.Whole.CheckKeys.host, Real.Full.call, MoulinUnaided.Whole.CheckKeys.layer, if_pos hj]; exact ⟨.inl rfl, rfl, rfl⟩
    have hx : wave x = none := by cases x <;> first | rfl | simp [Waved, hj] at h
    refine ⟨leaves_map _ fun _ => .inr fun _ => if_neg (by rw [hx]; nofun), go ?_⟩
    simp only [Real.Full.call, MoulinUnaided.Whole.CheckKeys.layer, if_neg hj]
    refine ⟨le_rfl, fun v => ⟨le_rfl, fun P => ?_⟩⟩
    change Weighs Real.Full.weight (takes 0 (z.1.keys id r) r j x (v.1.1 r j) P z.2.1) 0
    cases x <;> try cases hx
    all_goals
      simp only [takes]
      try split_ifs
    all_goals first
      | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | exact Weighs.bind ⟨le_rfl, fun _ => trivial⟩ fun m => by split <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨leaves_map _ fun _ => .inr fun _ => rfl, go ⟨le_rfl, fun _ => trivial⟩⟩
  · cases h
theorem side_lawful : Sound (MoulinUnaided.Whole.CheckKeys.bound true last) (side pk) Good view (·.1 matches .coin ..) where
  init := ⟨nofun, fun _ _ => rfl⟩
  outer := ⟨⟨_, rfl⟩, fun y => by cases y <;> exact ⟨_, rfl⟩⟩
  look z := ⟨_, rfl, by simp only [side, Real.Full.side, Pi.zero_apply, up_zero, List.map_id_fun, id]; exact Prod.ext rfl (List.map_map ..)⟩
  free y z h := by
    rcases y with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> try cases h
    exact fun _ => rfl
  box _ _ := ⟨le_rfl, fun _ => trivial⟩
  quiet y z h hz := by
    rcases y with _ | _ | _ <;> try cases h
    refine leaves_to (leaves_to (leaves_bind (P := fun r => r.2.2.w.1.runs = z.2.2.2.w.1.runs ∧ r.2.2.pads = z.2.2.2.pads)
      (leaves_to (leaves_to ?_)) fun _ h => still pk hz h.1 h.2))
    exact leaves_if (fun _ _ => ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
  enter v e z hz := by
    refine leaves_to (leaves_bind (Real.Full.entered _ v.1 e) fun ⟨f, s⟩ h => ?_)
    cases f
    · exact still pk hz (congrArg (·.runs) (h.1 rfl)) rfl
    · obtain ⟨u, hu, -⟩ := h.2 rfl
      intro π
      have e : (shared s fun a b => (π a b).2).runs = _ := (shared_runs ..).trans hu
      refine ⟨fun P g L hp => (hz P g L hp).trans_le (e ▸ by simp), funext₂ fun g L => ?_⟩
      show z.2.2.2.pads ((shared s _).runs[g]?.elim ∅ _, g, L) = z.2.2.2.pads (seats z g, g, L)
      by_cases hg : g < z.2.2.2.w.1.runs.length
      · rw [e, List.getElem?_append_left hg]; rfl
      · exact (Option.not_isSome_iff_eq_none.1 (hg <| hz _ _ _ ·)).trans (Option.not_isSome_iff_eq_none.1 (hg <| hz _ _ _ ·)).symm
  gate v e (z : MoulinUnaided.Whole.CheckKeys.Post G) π₀ := by
    refine Redraws.map (κ := fun r => if r.1.isSome then (unif _).map (r.2.finalOn true e.t.old <| merge e.t · π₀) else .pure r)
      (.after (Real.Full.entered _ v.1 e) fun ⟨f, s⟩ h => ?redraw) _ fun ⟨o, p⟩ => ?commutes
    case redraw =>
      cases f
      · exact .ret _ rfl
      refine .last _ _ ?_
      rw [PMF.bind_map]
      refine Eq.trans (congrArg _ (funext fun π => ?_)) (PMF.bind_const _ _)
      refine congrArg (PMF.map · _) (funext fun π' => ?_)
      obtain ⟨u, hu, hb⟩ := h.2 rfl
      refine Prod.ext (congrArg some (funext fun j => ?_)) ?_
      · split
        · exact congrArg (some <| _ + ·) ((congrArg (pad · _ j) (funext₂ fun a b => by simp only [merge]; split <;> rfl)).trans
            (pad_merge ‹_› (fun a b => (π' a b).1) fun a b => (π₀ a b).1))
        · rfl
      · simp only [State.finalOn, if_true, shared_shared]
        congr 2
        have hl : s.runs.getLast? = some u := by rw [show s.runs = _ from hu, List.getLast?_concat]
        cases u <;> simp only [shared, hl]
        obtain ⟨rfl, hb⟩ := hb _ _ rfl
        congr 2
        funext j
        split
        · next h' =>
          rw [show s.runs = _ from hu, List.length_append, List.length_singleton, Nat.add_sub_cancel] at h'
          rw [← pad_merge (hb _ _ _ _ h') (fun a b => (π' a b).2) fun a b => (π₀ a b).2]
          congr 5
          exact funext₂ fun a b => by simp only [merge]; split <;> rfl
        · rfl
    case commutes =>
      cases o
      · rw [if_neg (by exact Bool.false_ne_true), if_neg (by exact Bool.false_ne_true)]
        exact Eq.symm ((PMF.pure_map _ _).trans rfl)
      · rw [if_pos (by rfl), if_pos (by rfl)]; exact Eq.symm ((PMF.map_comp _ _ _).trans rfl)
  step y (z : MoulinUnaided.Whole.CheckKeys.Post G) hz := by
    rcases hy : Waved y with _ | x
    · have := calm (β := Party G × ℕ × MoulinUnaided.Box.Seen G) last hy z
      refine leaves_imp (leaves_and this.1 this.2) fun r hr => ?_
      have k := still pk hz hr.2.1 hr.2.2
      refine ⟨k.1, ?_⟩
      unfold Side.Stepped
      rw [show Option.filter _ _ = none from hr.1.elim (fun h => by simp [side, Real.Full.side, h]) fun h => by
        simp only [side, Real.Full.side, h, Option.filter_none]]
      exact k.2
    obtain ⟨p, hp, e⟩ := waved last hy z
    refine leaves_of_map (f := fun r : MoulinUnaided.Whole.CheckLayer.Reply (Real.Full.call y) × MoulinUnaided.Whole.CheckKeys.Post G => (Real.Full.shown y r.1, r.2))
      (P := fun r => Good r.2 ∧ (side pk).Stepped z view y r) ((e id).symm ▸ leaves_bind hp fun o ho => ?_)
    rw [State.stepped]
    rcases ht : trip x o.1 o.2 with _ | t
    · have k := still (z' := into z { z.2.2.2 with w := (o.2, z.2.2.2.w.2) }) pk hz ho.1 rfl
      refine ⟨k.1, ?_⟩
      unfold Side.Stepped
      rw [show Option.filter _ _ = none by cases o.1 <;> simp [side, Real.Full.side]]
      exact k.2
    obtain ⟨hm, a, ha, u, hu, e1, e2⟩ := trip_some ht
    obtain ⟨_, j, f⟩ := t
    cases e1; cases e2
    have hs : z.2.2.2.w.1.runs[a.run]?.elim ∅ (·.parties) = u.parties := by rw [← ho.1, hu]; rfl
    intro π
    refine ⟨fun P g L h => ?_, ?_⟩
    · by_cases e : (P, g, L) = (u.parties, a.run, a.seen)
      · cases e; exact (List.getElem?_eq_some_iff.1 hu).1
      · exact ho.1 ▸ hz P g L ((congrArg Option.isSome (update_of_ne e _ _)).symm.trans h)
    simp only [Side.Stepped, side, Real.Full.side, view, id, moved_eq hy, State.sentOn, seats, ho.1, show MoulinUnaided.Whole.PadLayer.moved x o.2.requests = some a from ha,
      Option.map_some, Option.any_some, Option.isSome_some, Option.filter_some, if_true, hs]
    refine ⟨fun g L h => update_of_ne (fun e => h (congrArg Prod.snd e)) _ _, ⟨_, update_self .., fun π₀ h => by rw [h]; rfl,
      _, rfl, by simp only [update_idem]⟩, ?_⟩
    have := ho.2 hm a ha
    rcases y with ⟨r, j, _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | ⟨c, _⟩ <;> simp only [Waved] at hy <;> try cases hy
    · split at hy <;> cases hy; exact this
    · obtain ⟨b, hb, e⟩ := this; exact ⟨_, List.getElem?_map.trans (congrArg _ hb), e⟩
  fresh y (z : MoulinUnaided.Whole.CheckKeys.Post G) t := by
    rcases hy : Waved y with _ | x
    · refine .after (calm (β := Party G × ℕ × MoulinUnaided.Box.Seen G) last hy z).1 fun r hr => .ret _ ?_
      unfold Side.again
      rw [show Option.filter _ _ = none from hr.elim (fun h => by simp [side, Real.Full.side, h]) fun h => by
        simp only [side, Real.Full.side, h, Option.filter_none]]
    obtain ⟨p, hp, e⟩ := waved last hy z
    refine (e id).symm ▸ .after hp fun o ho => ?_
    rw [State.stepped]
    rcases ht : trip x o.1 o.2 with _ | t
    · refine .ret _ ?_
      unfold Side.again
      rw [show Option.filter _ _ = none by cases o.1 <;> simp [side, Real.Full.side]]
    obtain ⟨hm, a, ha, u, hu, e1, e2⟩ := trip_some ht
    obtain ⟨_, j, f⟩ := t
    cases e1; cases e2
    have hs : z.2.2.2.w.1.runs[a.run]?.elim ∅ (·.parties) = u.parties := by rw [← ho.1, hu]; rfl
    refine .last _ _ ((PMF.bind_map _ _ _).trans ?_)
    unfold Function.comp
    simp only [Side.again, side, Real.Full.side, view, id, moved_eq hy, State.sentOn, seats, ho.1,
      show MoulinUnaided.Whole.PadLayer.moved x o.2.requests = some a from ha, Option.map_some, Option.any_some, Option.isSome_some, Option.filter_some, hs]
    cases z.2.2.2.pads (u.parties, a.run, a.seen)
    · simp only [true_and, decide_true, if_true, update_self, update_idem, Option.getD_some, Option.getD_none, hs]
      exact flat_merge t fun b => (some ((Msg.quiet, some (f + pad b u.parties a.party)), []), into z
        ⟨(o.2, z.2.2.2.w.2), update z.2.2.2.pads (u.parties, a.run, a.seen) (some b), fun _ => f⟩)
    · simp only [reduceCtorEq, and_false, decide_false, Bool.false_eq_true, if_false]
      exact PMF.bind_pure_comp _ _
  refits z g L j π := ⟨update_self .., rfl⟩
  views _ _ _ _ _ := rfl
end Moulin.Proof.Strung.Lone.Full
