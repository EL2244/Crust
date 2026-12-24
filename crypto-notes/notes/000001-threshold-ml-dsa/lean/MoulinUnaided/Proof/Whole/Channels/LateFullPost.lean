import MoulinUnaided.Proof.Whole.Channels.LateFullHost
import MoulinUnaided.Whole.ProtocolBase
open Common.Hop Moulin.Base Moulin.Engine MoulinUnaided.Box MoulinUnaided.Whole.CheckLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.BaseLayer
open Classical Finset Function Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join Shared.Gauss.Tool
open Moulin.Engine (Task Rules)
open MoulinUnaided.Whole.BaseView (Later Side Redraws Weighs Sighted)
open MoulinUnaided.Whole.DigestLayer (merge Pairs)
open MoulinUnaided.Whole.PadLayer (Long)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α β γ : Type}

theorem flat_merge [Fintype β] [Nonempty β] (t : Moulin.Engine.Task (eng G)) (g : Pairs (eng G) β → γ) :
    ((unif (Pairs (eng G) β)).bind fun π₀ => (unif (Pairs (eng G) β)).map fun π => g (merge t π π₀)) = (unif _).map g := by
  have i : Involutive fun p : Pairs (eng G) β × Pairs (eng G) β => (merge t p.2 p.1, merge t p.1 p.2) := fun p =>
    Prod.ext (funext₂ fun a b => by simp only [merge]; split <;> rfl) (funext₂ fun a b => by simp only [merge]; split <;> rfl)
  have e := congrArg (PMF.map (g ∘ Prod.fst)) (flat_map_equiv i.toPerm)
  rw [PMF.map_comp, flat_prod, PMF.map_bind, PMF.map_bind] at e
  simp only [PMF.map_comp] at e
  exact e.trans (congrArg _ (funext fun a => PMF.map_const _ (g a)))
theorem pad_merge [AddCommGroup β] {t : Moulin.Engine.Task (eng G)} {j} (hj : j ∈ t.old \ G.C) (π π₀ : Pairs (eng G) β) :
    pad (merge t π π₀) t.old j = pad π t.old j := sum_congr rfl fun i hi => by
  simp only [merge, hi, hj, and_true]
  split_ifs <;> rfl
theorem leaves_if {Q : Type} {R : Q → Type} {p p' : Prog Q R β} {P : β → Prop} {b : Prop} {i : Decidable b}
    (h : b → Leaves P p) (h' : Leaves P p') : Leaves P (@ite _ b i p p') := by cases i; exacts [h', h ‹_›]
theorem leaves_and {Q : Type} {R : Q → Type} {p : Prog Q R β} {P P' : β → Prop} (h : Leaves P p) (h' : Leaves P' p) :
    Leaves (fun a => P a ∧ P' a) p := by
  induction p with
  | ret b => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)
theorem leaves_of_map {Q : Type} {R : Q → Type} {p : Prog Q R β} {f : β → γ} {P : γ → Prop} (h : Leaves P (f <$> p)) :
    Leaves (fun a => P (f a)) p := by
  induction p with
  | ret b => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_to {Q : Type} {R : Q → Type} {p : Prog Q R β} {f : β → γ} {P : γ → Prop} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := leaves_bind h fun _ h => h
theorem leaves_imp {Q : Type} {R : Q → Type} {p : Prog Q R β} {P P' : β → Prop} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := bind_pure p ▸ leaves_bind h i
theorem leaves_serve {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {wt : Q → ℕ} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (Inv : σ → Prop) (hh : ∀ x s, wt x = 0 → Inv s → Leaves (Inv ·.2) (h x s)) {p : Prog Q R β} (hp : Weighs wt p 0) {s}
    (hs : Inv s) : Leaves (Inv ·.2) (p.serve h s) := by
  induction p generalizing s with
  | ret b => exact hs
  | draw q k ih => exact fun b => ih b (hp b) hs
  | ask x k ih => exact leaves_bind (hh x s (Nat.le_zero.1 hp.1) hs) fun r hr => ih r.1 (by simpa using hp.2 r.1) hr

def Kept (s : Box.State G) (x : Box.Call G) (o : Option (Msg × Box.State G)) : Prop := ∀ y ∈ o, y.2.runs = s.runs ∧
  ∀ a ∈ PadLayer.moved x y.2.requests, match x with | .net r .. => a.run = r | .turn c _ => ∃ b ∈ s.requests[c]?, a.run = b.run | _ => True
variable (s : Box.State G)
theorem kept_if {x o o'} {b : Prop} {i : Decidable b} (h : Kept s x o) (h' : Kept s x o') : Kept s x (@ite _ b i o o') := by
  cases i <;> assumption
theorem kept_some {x m s'} (h : s'.runs = s.runs) (hx : ∀ l : List (Request G), PadLayer.moved x l = none) : Kept s x (some (m, s')) :=
  fun _ e => by cases e; exact ⟨h, fun a ha => by rw [hx] at ha; cases ha⟩
theorem kept_step (r j u x) : Leaves (Kept s (.net r j x)) (s.step r j u x) := by
  unfold State.step
  dsimp only
  split
  iterate 4 exact kept_some s rfl fun _ => rfl
  · exact kept_if s (kept_some s rfl fun _ => rfl) nofun
  · refine leaves_if (fun _ => ?_) nofun
    cases ‹Then G›
    exacts [fun _ _ => kept_some s rfl fun _ => rfl, kept_if s (kept_some s rfl fun _ => rfl) nofun, kept_some s rfl fun _ => rfl,
      fun _ => kept_some s rfl fun _ => rfl, kept_if s (kept_some s rfl fun _ => rfl) nofun]
  · exact kept_if s (kept_some s rfl fun _ => rfl) nofun
  · refine leaves_if (fun _ => leaves_map _ fun _ _ e => ?_) nofun
    cases e
    exact ⟨rfl, fun a ha => by simp only [PadLayer.moved, List.getLast?_concat, Option.mem_def, Option.some.injEq] at ha; rw [← ha]⟩
  · exact kept_some s rfl fun _ => rfl
  · nofun
theorem kept_follow (r j u L) : Leaves (Kept s (.relay r j L)) (s.follow r j u L) := by
  unfold State.follow
  split
  exacts [leaves_if (fun _ _ => kept_some s rfl fun _ => rfl) nofun, kept_if s (kept_some s rfl fun _ => rfl) nofun, nofun]
theorem kept_turn (u c a x) (ha : s.requests[c]? = some a) : Leaves (Kept s (.turn c x)) (s.turn u c a x) := by
  have k {m b τ} (h : b.run = a.run) : Kept s (.turn c x) (some (m, { s.request c b with tags := τ })) := fun _ e => by
    cases e
    refine ⟨rfl, fun a' ha' => ⟨a, ha, ?_⟩⟩
    rw [PadLayer.moved, State.request, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at ha'
    cases ha'; exact h
  unfold State.turn
  dsimp only
  split
  exacts [leaves_map _ fun _ => kept_if s (k rfl) (k rfl), k rfl, k rfl, nofun]
def Ran (x : Box.Call G) (o : Option Msg × Box.State G) : Prop := o.2.runs = s.runs ∧ (o.1.isSome → ∀ a ∈ PadLayer.moved x o.2.requests,
  match x with | .net r .. => a.run = r | .turn c _ => ∃ b ∈ s.requests[c]?, a.run = b.run | _ => True)
theorem ran_inRun {x r} {f : Box.Run G → X (Option (Msg × Box.State G))} (h : ∀ u, Leaves (Kept s x) (f u)) : Leaves (Ran s x) (s.inRun r f) := by
  refine leaves_bind (P := Kept s x) (by cases s.runs[r]?; exacts [nofun, h _]) ?_
  rintro (_ | y) hy
  exacts [⟨rfl, nofun⟩, ⟨(hy y rfl).1, fun _ => (hy y rfl).2⟩]
theorem ran_turn (c x) : Leaves (Ran s (.turn c x)) (Box.answer (.turn c x) s) := by
  rw [Box.answer, State.inRequest]
  rcases h : s.requests[c]? with _ | a
  exacts [⟨rfl, nofun⟩, ran_inRun s fun u => kept_turn s u c a x h]
def Entered (t : Moulin.Engine.Task (eng G)) (o : Firsts G × Box.State G) : Prop := (o.1 = none → o.2 = s) ∧ (o.1.isSome → ∃ u,
  o.2.runs = s.runs ++ [u] ∧ ∀ P key, u = .batch P key → P = t.old ∧
    ∀ j L k pool, o.2.place s.runs.length j = ⟨L, .entered k pool⟩ → j ∈ P \ G.C)
theorem entered (rid e) : Leaves (Entered s e.t) (Join.enter rid e s) := by
  refine leaves_if (fun _ => ?_) ⟨fun _ => rfl, nofun⟩
  split
  · exact ⟨nofun, fun _ => ⟨_, rfl, nofun⟩⟩
  · next P _ _ _ h =>
    refine fun _ _ _ => ⟨nofun, fun _ => ⟨_, rfl, fun P' _ e' => ?_⟩⟩
    cases e'
    refine ⟨by rw [Task.old, h], fun j L k pool hj => ?_⟩
    simp only [State.addBatch, State.start, update_self] at hj
    split_ifs at hj with h1 h2 <;> cases hj
    exact mem_sdiff.2 ⟨h2, h1⟩
  · exact fun _ => ⟨nofun, fun _ => ⟨_, rfl, nofun⟩⟩
theorem shared_shared (π π' : Streams G (Vec 5 Common.Fq)) : shared (shared s π) π' = shared s π' := by
  rcases h : s.runs.getLast? with _ | _ | _ | _ <;> simp only [shared, h, update_idem, update_self]
  congr 2
  funext j
  rcases s.place (s.runs.length - 1) j with ⟨L, _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _⟩ <;> rfl
theorem shared_runs (π : Streams G (Vec 5 Common.Fq)) : (shared s π).runs = s.runs := by unfold shared; split <;> rfl

variable (last : α → Box.State G → X Bool) (pk : Shared.Gauss.Key → Vec 6 Common.Fq → Bytes)
def Good (z : Post G) : Prop := ∀ P g L, (z.2.2.2.pads (P, g, L)).isSome → g < z.2.2.2.w.1.runs.length
def view (z : Post G) : Sighted (eng G) (Item G) :=
  (fun r j => (z.2.2.2.w.1.place r j).seen, z.2.2.2.w.1.requests.map fun a => (a.party, a.run, a.seen))
abbrev into (z : Post G) (p : PadLayer.State G) : Post G := (z.1, z.2.1, z.2.2.1, p)
theorem up_zero : CheckLayer.up (-(0 : Reading G)) = id := funext fun x => by cases x <;> simp [CheckLayer.up, CheckLayer.valued]
theorem still {z z' : Post G} (hz : Good z) (h : z'.2.2.2.w.1.runs = z.2.2.2.w.1.runs) (h' : z'.2.2.2.pads = z.2.2.2.pads) :
    Good z' ∧ (side pk).pads z' = (side pk).pads z :=
  ⟨fun P g L => by rw [h, h']; exact hz P g L, funext₂ fun g L => by simp only [side, parties, h, h']⟩
def Waved : Later (eng G) (Item G) → Option (Box.Call G)
  | .net r j (.request ts m) => if j ∈ G.C then none else some (.net r j (.request ts m)) | .turn c x => some (.turn c x) | _ => none
theorem moved_eq {y : Later (eng G) (Item G)} {x} (h : Waved y = some x) (l : List (Request G)) (f : Request G → β) :
    DigestLayer.moved request y.deed (l.map f) = (PadLayer.moved x l).map f := by
  rcases y with ⟨r, j, _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | _ <;> simp only [Waved] at h <;> try cases h
  · split at h <;> cases h; exact List.getLast?_map
  · exact List.getElem?_map
theorem waved {y : Later (eng G) (Item G)} {x} (h : Waved y = some x) (z : Post G) : ∃ p : X (Option Msg × Box.State G),
    Leaves (Ran z.2.2.2.w.1 x) p ∧ ∀ (f : Option Shown × Post G → β), (fun r => f (shown y r.1, r.2)) <$>
      (CheckLayer.bound true last).K.answer (call y) z = p >>= fun o => (fun r => f (r.1.1.map fun m => ((m, r.1.2), []), into z r.2)) <$>
        z.2.2.2.stepped x (o.1, o.2, z.2.2.2.w.2) := by
  rcases y with ⟨r, j, _ | _ | _ | _ | _ | ⟨ts, m⟩ | _ | _ | _⟩ | _ | ⟨c, y⟩ <;> simp only [Waved] at h <;> try cases h
  · split at h <;> cases h
    rename_i hj
    refine ⟨_, ran_inRun (r := r) _ fun u => kept_step _ r j u (.request ts m), fun f => ?_⟩
    simp only [CheckLayer.bound, CheckLayer.host, call, CheckLayer.layer, if_neg hj]
    show _ <$> _ <$> _ <$> (fun r : _ × _ => (((r.1, []), z.2.1), r.2)) <$> _ <$> (_ <$> Box.answer (.net r j (.request ts m)) _ >>= _) = _
    erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, bind_map_left, _root_.map_bind]
    rfl
  · refine ⟨_, ran_turn _ c y, fun f => ?_⟩
    show _ <$> _ <$> _ <$> (fun r : _ × _ => (((r.1, []), z.2.1), r.2)) <$> _ <$> (_ <$> Box.answer (.turn c y) _ >>= _) = _
    erw [Functor.map_map, Functor.map_map, Functor.map_map, Functor.map_map, bind_map_left, _root_.map_bind]
    rfl
def weight : CheckLayer.Low G → ℕ
  | .pass (.up ⟨.net _ _ y, _⟩) => if (request y).isSome then 1 else 0 | .pass (.up ⟨.look, _⟩) | .pass (.up ⟨.relay .., _⟩) => 0
  | .pass _ => 1 | _ => 0
theorem calm {y : Later (eng G) (Item G)} (h : Waved y = none) (z : Post G) : Leaves (fun r => (shown y r.1).any (·.1.2.isSome) = false ∨
      (∀ l : List β, DigestLayer.moved request y.deed l = none)) ((CheckLayer.bound true last).K.answer (call y) z) ∧
    Leaves (fun r => r.2.2.2.2.w.1.runs = z.2.2.2.w.1.runs ∧ r.2.2.2.2.pads = z.2.2.2.pads) ((CheckLayer.bound true last).K.answer (call y) z) := by
  have go (hw : Weighs weight (CheckLayer.layer 0 z.1 (call y) z.2.1) 0) : Leaves (fun r => r.2.2.2.2.w.1.runs = z.2.2.2.w.1.runs ∧
      r.2.2.2.2.pads = z.2.2.2.pads) ((CheckLayer.bound true last).K.answer (call y) z) := by
    refine leaves_to (leaves_to (leaves_serve (fun w : Notes G × PadLayer.State G => w.2.w.1.runs = z.2.2.2.w.1.runs ∧
      w.2.pads = z.2.2.2.pads) ?_ hw ⟨rfl, rfl⟩))
    rintro (⟨⟨_ | _ | _ | _ | _ | ⟨r, j, x⟩ | ⟨r, j, L⟩ | _ | _ | _, _⟩ | _ | _⟩ | _ | _ | _ | ⟨r, j, l⟩) w h0 hw <;> try cases h0
    · refine leaves_to (leaves_bind (P := fun o => o.2.1.runs = w.2.w.1.runs)
        (leaves_to (leaves_imp (ran_inRun _ fun u => kept_step _ r j u x) fun _ h => h.1)) fun o ho => ?_)
      have : trip (.net r j x) o.1 o.2.1 = none := by cases x <;> first | rfl | simp [weight, request] at h0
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
    · simp only [CheckLayer.bound, CheckLayer.host, call, CheckLayer.layer, if_pos hj]; exact ⟨.inl rfl, rfl, rfl⟩
    have hx : request x = none := by cases x <;> first | rfl | simp [Waved, hj] at h
    refine ⟨leaves_map _ fun _ => .inr fun _ => if_neg (by rw [hx]; nofun), go ?_⟩
    simp only [call, CheckLayer.layer, if_neg hj]
    refine ⟨le_rfl, fun v => ⟨le_rfl, fun P => ?_⟩⟩
    change Weighs weight (takes 0 z.1 r j x (v.1.1 r j) P z.2.1) 0
    cases x <;> try cases hx
    all_goals
      simp only [takes]
      try split_ifs
    all_goals first
      | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | exact Weighs.bind ⟨le_rfl, fun _ => trivial⟩ fun m => by split <;> first | trivial | exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨leaves_map _ fun _ => .inr fun _ => rfl, go ⟨le_rfl, fun _ => trivial⟩⟩
  · cases h
theorem trip_some {x m} {s : Box.State G} {y} (h : trip x m s = some y) : m.isSome ∧ ∃ a ∈ PadLayer.moved x s.requests, ∃ u ∈ s.runs[a.run]?,
    y.1 = (u.parties, a.run, a.seen) ∧ y.2.1 = a.party := by
  simp only [trip, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨a, ha, u, hu, _, rfl, _, -, rfl⟩ := h
  exact ⟨rfl, a, ha, u, hu, rfl, rfl⟩
theorem side_lawful : (side pk).Lawful (CheckLayer.bound true last) Good view (· matches .coin ..) where
  init _ := ⟨nofun, fun _ _ => rfl⟩
  outer := ⟨⟨_, rfl⟩, fun y => by cases y <;> exact ⟨_, rfl⟩⟩
  look z := ⟨_, rfl, by simp only [side, up_zero, List.map_id_fun, id]; exact Prod.ext rfl (List.map_map ..)⟩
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
    refine leaves_to (leaves_bind (entered _ v e) fun ⟨f, s⟩ h => ?_)
    cases f
    · exact still pk hz (congrArg (·.runs) (h.1 rfl)) rfl
    · obtain ⟨u, hu, -⟩ := h.2 rfl
      intro π
      have e : (shared s fun a b => (π a b).2).runs = _ := (shared_runs ..).trans hu
      refine ⟨fun P g L hp => (hz P g L hp).trans_le (e ▸ by simp), funext₂ fun g L => ?_⟩
      show z.2.2.2.pads ((shared s _).runs[g]?.elim ∅ _, g, L) = z.2.2.2.pads (parties z g, g, L)
      by_cases hg : g < z.2.2.2.w.1.runs.length
      · rw [e, List.getElem?_append_left hg]; rfl
      · exact (Option.not_isSome_iff_eq_none.1 (hg <| hz _ _ _ ·)).trans (Option.not_isSome_iff_eq_none.1 (hg <| hz _ _ _ ·)).symm
  gate v e (z : Post G) π₀ := by
    refine Redraws.map (κ := fun r => if r.1.isSome then (unif _).map (r.2.finalOn true e.t.old <| merge e.t · π₀) else .pure r)
      (.after (entered _ v e) fun ⟨f, s⟩ h => ?redraw) _ fun ⟨o, p⟩ => ?commutes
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
      · simp only [Function.comp_apply, State.finalOn, if_true, shared_shared]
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
  step y (z : Post G) hz := by
    rcases hy : Waved y with _ | x
    · have := calm (β := Box.Party G × ℕ × Box.Seen G) last hy z
      refine leaves_imp (leaves_and this.1 this.2) fun r hr => ?_
      have k := still pk hz hr.2.1 hr.2.2
      refine ⟨k.1, ?_⟩
      unfold Side.Stepped
      rw [show Option.filter _ _ = none from hr.1.elim (fun h => by simp [side, h]) fun h => by
        simp only [side, h, Option.filter_none]]
      exact k.2
    obtain ⟨p, hp, e⟩ := waved last hy z
    refine leaves_of_map (f := fun r : CheckLayer.Reply (call y) × Post G => (shown y r.1, r.2))
      (P := fun r => Good r.2 ∧ (side pk).Stepped z view y r) ((e id).symm ▸ leaves_bind hp fun o ho => ?_)
    rw [State.stepped]
    rcases ht : trip x o.1 o.2 with _ | t
    · have k := still (z' := into z { z.2.2.2 with w := (o.2, z.2.2.2.w.2) }) pk hz ho.1 rfl
      refine ⟨k.1, ?_⟩
      unfold Side.Stepped
      rw [show Option.filter _ _ = none by cases o.1 <;> simp [side]]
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
    simp only [Side.Stepped, side, view, id, moved_eq hy, State.sentOn, parties, ho.1, show PadLayer.moved x o.2.requests = some a from ha,
      Option.map_some, Option.any_some, Option.isSome_some, Option.filter_some, if_true, hs]
    refine ⟨fun g L h => update_of_ne (fun e => h (congrArg Prod.snd e)) _ _, ⟨_, update_self .., fun π₀ h => by rw [h]; rfl,
      _, rfl, by simp only [update_idem]⟩, ?_⟩
    have := ho.2 hm a ha
    rcases y with ⟨r, j, _ | _ | _ | _ | _ | _ | _ | _ | _⟩ | _ | ⟨c, _⟩ <;> simp only [Waved] at hy <;> try cases hy
    · split at hy <;> cases hy; exact this
    · obtain ⟨b, hb, e⟩ := this; exact ⟨_, List.getElem?_map.trans (congrArg _ hb), e⟩
  fresh y (z : Post G) t := by
    rcases hy : Waved y with _ | x
    · refine .after (calm (β := Box.Party G × ℕ × Box.Seen G) last hy z).1 fun r hr => .ret _ ?_
      unfold Side.again
      rw [show Option.filter _ _ = none from hr.elim (fun h => by simp [side, h]) fun h => by
        simp only [side, h, Option.filter_none]]
    obtain ⟨p, hp, e⟩ := waved last hy z
    refine (e id).symm ▸ .after hp fun o ho => ?_
    rw [State.stepped]
    rcases ht : trip x o.1 o.2 with _ | t
    · refine .ret _ ?_
      unfold Side.again
      rw [show Option.filter _ _ = none by cases o.1 <;> simp [side]]
    obtain ⟨hm, a, ha, u, hu, e1, e2⟩ := trip_some ht
    obtain ⟨_, j, f⟩ := t
    cases e1; cases e2
    have hs : z.2.2.2.w.1.runs[a.run]?.elim ∅ (·.parties) = u.parties := by rw [← ho.1, hu]; rfl
    refine .last _ _ ((PMF.bind_map _ _ _).trans ?_)
    unfold Function.comp
    simp only [Function.comp_def, Side.again, side, view, id, moved_eq hy, State.sentOn, parties, ho.1,
      show PadLayer.moved x o.2.requests = some a from ha, Option.map_some, Option.any_some, Option.isSome_some, Option.filter_some, hs]
    cases z.2.2.2.pads (u.parties, a.run, a.seen)
    · simp only [true_and, decide_true, if_true, update_self, update_idem, Option.getD_some, Option.getD_none, hs]
      exact flat_merge t fun b => (some ((Msg.quiet, some (f + pad b u.parties a.party)), []), into z
        ⟨(o.2, z.2.2.2.w.2), update z.2.2.2.pads (u.parties, a.run, a.seen) (some b), fun _ => f⟩)
    · simp only [reduceCtorEq, and_false, decide_false, Bool.false_eq_true, if_false]
      exact PMF.bind_pure_comp _ _
  refits z g L j π := ⟨update_self .., rfl⟩
  views _ _ _ _ _ := rfl
theorem waves : Waves := fun _ x y hx e => by
  cases x <;> cases hx
  cases y <;> simp only [request, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e
  obtain ⟨e, rfl⟩ := e
  have i : Injective fun i : Tn => 4 * i.1.val + i.2.val := fun a b h => Prod.ext (Fin.ext (by simp at h; omega)) (Fin.ext (by simp at h; omega))
  exact congrArg (Item.request · _) (image_injective i (by simpa using congrArg List.toFinset e))
end MoulinUnaided.Whole.BaseLayer
