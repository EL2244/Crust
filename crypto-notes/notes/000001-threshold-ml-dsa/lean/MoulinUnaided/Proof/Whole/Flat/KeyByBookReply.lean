import MoulinUnaided.Proof.Whole.Flat.KeyByBookOpens
open MoulinUnaided.Whole.DigestLayer
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot.Pairs
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Common)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys Bits Pledge number opening piece)
open MoulinUnaided.Engine.Shared (noStr)
open MoulinUnaided.Whole.CrsLayer (Book Tell Telling pledges opens look)
open MoulinUnaided.Engine.Shared.Sides (heads act retask Wider Starts Replies Audits)
open Moulin.Engine.Maj.Sides (Aim Renames renum mid)
open MoulinUnaided.Whole.KeyStore (Source)
open MoulinUnaided.Whole.Parts (rules)
variable {G : Setup} {l : Places} {g : Table G} {nb : ℕ} {x : Lanes} {m : Marks G} {z : St G} {t : Bool → St G}
abbrev Said (G : Setup) := Moulin.Engine.Seen (eng G) × List ℕ
variable (c : ℕ) (r : Common (eng G)) (held : Fin 192 → Moulin.Engine.Cell → Moulin.Fp) (off : Moulin.Engine.Dealt)
def goes (u : Notebook G) : Told G (Said G × Notebook G) := do
  let y : Moulin.Engine.Seen (eng G) ← call (Tell.move (.reply c r held off))
  (fun z => ((y, z.1), z.2)) <$> opens c u
def drops (u : Notebook G) : Told G (Said G × Notebook G) := (fun _ => ((none, []), u)) <$> call (Tell.move (.audit c))
def replyOn (u : Notebook G) : Option (Shown G) → Told G (Said G × Notebook G)
  | none => goes c r held off u
  | some (j, d, e) => if d.2 = [] ∧ u.notes.made.lookup c ≠ some (r.aux j) then drops c u else match e with
    | none => goes c r held off u
    | some e => match u.rings.lookup c with
      | none => drops c u
      | some k => if u.notes.Passes (if e = .four then k.four else k.two) j e d r then
          if e = .four ∨ j ∈ d.1.old then do
            let s := ∑ i ∈ e.pieces d.1, piece (r.aux i)
            let y : Moulin.Engine.Val (eng G) ← call (Tell.ask (sidOf d.near, e, s))
            call (Tell.fix e d y); goes c r held off (if e = .two then { u with totals := (c, s) :: u.totals } else u)
          else goes c r held off u
        else drops c u
theorem law_reply (strict : Bool) (u : Notebook G) (w : Under G) : lawWith (cell g nb) (lay l nb strict (.move (.reply c r held off)) u) w =
    lawWith (cell g nb) (replyOn c r held off u (shown w.1)[c]?) w := by
  refine (law_bind look _ w).trans ?_
  rw [law_look, PMF.pure_bind]
  dsimp only
  rcases (shown w.1)[c]? with _ | ⟨j, d, _ | e⟩
  · rfl
  · rfl
  simp only [replyOn]
  rcases u.rings.lookup c <;> rfl
variable {c}
abbrev Kept (l : Places) (x : Lanes) (m : Marks G) (t : Bool → St G) (s : Bool) {β : Type} (o o' : (β × Notebook G) × Under G) : Prop :=
  o.1.1 = o'.1.1 ∧ Rel l x (o.1.2, o.2) (m, update t s (o'.1.2, o'.2))
theorem kept_update {β : Type} (s : Bool) (v : St G) : Kept (β := β) l x m (update t s v) s = Kept l x m t s := by
  funext o o'; simp only [Kept, update_idem]
theorem Rel.same (h : Rel l x z (m, t)) (s : Bool) : Rel l x (z.1, z.2) (m, update t s ((t s).1, (t s).2)) := by
  rwa [show ((t s).1, (t s).2) = t s from rfl, update_eq_self]
variable {a : Moulin.Engine.Run (eng G)} {s : Bool} {y' : Moulin.Engine.Task (eng G)}
theorem aims_keep {y b} {z' v : St G} (h : aimsAt l x z (m, t) y = b) (e : z'.1.gates = z.1.gates) (e' : v.1.gates = (t s).1.gates) :
    aimsAt l x z' (m, update t s v) y = b := (congrFun (aimsAt_congr rfl e (gates_update e')) y).trans h
theorem drops_sim (A : Audits) (h : Rel l x z (m, t)) (e : z.2.1.runs[c]? = some a) (h2 : aimsAt l x z (m, t) a.dg.1 = some (s, y')) :
    Couples (lawWith (cell g nb) (drops c z.1) z.2) (lawWith (cell g nb) (drops c (t s).1) (t s).2) (Kept l x m t s) := by
  obtain ⟨o, w₁, w₂, e₁, e₂, hw, hh⟩ := A _ (Lower G) (rules G nb) _ _ _ (lay_renum nb) renames h.world c a s _ e h2
  rw [drops, drops, law_map, law_map, law_call, law_call, cell_move g nb (y := .audit c) e₁, cell_move g nb (y := .audit c) e₂,
    PMF.pure_map, PMF.pure_map]
  exact .pure ⟨rfl, h.under s rfl rfl (by rw [update_eq_self]; exact h.later) hw hh⟩
theorem goes_sim (A : Replies) (h : Rel l x z (m, t)) (e : z.2.1.runs[c]? = some a) (h2 : aimsAt l x z (m, t) a.dg.1 = some (s, y'))
    (four : a.wait.bind (·.1) = some .four → ∃ y, z.2.1.fours.lookup a.dg.near = some y ∧
      (t s).2.1.fours.lookup (retask a y').dg.near = some y) :
    Couples (lawWith (cell g nb) (goes c r held off z.1) z.2) (lawWith (cell g nb) (goes c r held off (t s).1) (t s).2) (Kept l x m t s) := by
  have C := A _ (Lower G) (rules G nb) _ _ _ (lay_renum nb) renames h.world _ (bare G) g.ora z.2.2 (t s).2.2 c r held off a s _ e h2 four
  rw [goes, goes, law_bind, law_bind, law_call, law_call, cell_mid, cell_mid]
  refine Couples.bind (r := fun o o' => o.1 = o'.1 ∧ Rel l x (z.1, o.2) (m, update t s ((t s).1, o'.2)) ∧ heads o.2.1 = heads z.2.1)
    (C.map ?_) ?_
  · rintro ⟨⟨o, w₁⟩, p₁⟩ ⟨⟨o', w₂⟩, p₂⟩ ⟨rfl, rfl, rfl, hw, hh⟩
    exact ⟨rfl, h.under s (w := (w₁, z.2.2)) (v := (w₂, (t s).2.2)) rfl rfl (by rw [update_eq_self]; exact h.later) hw hh, hh⟩
  rintro ⟨o, w₁⟩ ⟨o', w₂⟩ ⟨rfl, h', hh⟩
  have := heads_task hh c
  rw [e] at this
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.1 this
  have eb' : b.dg.1 = a.dg.1 := congrArg Prod.snd eb
  have same : aimsAt l x (z.1, w₁) (m, update t s ((t s).1, w₂)) = aimsAt l x z (m, t) := aimsAt_congr rfl rfl (gates_update rfl)
  obtain ⟨o, u₁, u₂, e₁, e₂, h''⟩ := opens_sim (g := g) (nb := nb) (s := s) (y' := y') h' hb (by rw [same, eb']; exact h2)
  simp only [update_self, update_idem] at e₁ e₂ h''
  simp only [law_map, e₁, e₂, PMF.pure_map]
  exact .pure ⟨rfl, h''⟩
theorem goes_past (u : Notebook G) {w : Under G} (e : w.1.runs[c]? = none) :
    lawWith (cell g nb) (goes c r held off u) w = .pure (((none, []), u), w) := by
  have : act (F := Lower G) (rules G nb) noStr (.reply c r held off) w.1 = pure (none, w.1) := by
    simp only [act, Engine.Shared.answer, Moulin.Engine.answer, e]
  obtain ⟨o, e'⟩ := law_opens (g := g) (nb := nb) c u w
  rw [shown_none e] at e'
  rw [goes, law_bind, law_call, cell_move g nb this, PMF.pure_bind, law_map]
  exact (congrArg _ e').trans (PMF.pure_map ..)
theorem Rel.total (h : Rel l x z (m, t)) (e : z.2.1.runs[c]? = some a) (h2 : aimsAt l x z (m, t) a.dg.1 = some (s, y'))
    (v : Moulin.Engine.Piece) :
    Rel l x ({ z.1 with totals := (c, v) :: z.1.totals }, z.2) (m, update t s ({ (t s).1 with totals := (c, v) :: (t s).1.totals }, (t s).2)) := by
  have B : Booked m.gates ((aimsAt l x z (m, t)).on s) s z (t s).1 := h.book s
  have B' : Booked m.gates ((aimsAt l x z (m, t)).on (!s)) (!s) z (t (!s)).1 := h.book (!s)
  have hoff : (aimsAt l x z (m, t)).on (!s) a.dg.1 = none := on_other h2
  refine h.one s rfl rfl (by rw [update_eq_self]; exact h.later) (by rw [update_eq_self]; exact h.world) rfl rfl h.sent rfl rfl
    ⟨B.count, B.leads, B.sent, B.gates, fun c' hc => ?_⟩ ⟨B'.count, B'.leads, B'.sent, B'.gates, fun c' hc => ?_⟩
  · obtain ⟨r1, r2, r3, r4⟩ := B.runs c' hc
    exact ⟨r1, r2, by simp only [List.lookup_cons, r3], r4⟩
  · obtain ⟨r1, r2, r3, r4⟩ := B'.runs c' hc
    have ne : (c' == c) = false := by rw [beq_eq_false_iff_ne]; rintro rfl; simpa [hoff] using hc a e
    exact ⟨r1, r2, by simp only [List.lookup_cons, r3, ne], r4⟩
theorem Booked.passes {gs f u'} (B : Booked gs f s z u') (hf : ∀ a b c, f a = some c → f b = some c → a = b) {d : Digest (eng G)} {n}
    (ho : f d.1 = some (renum d.1 n)) (K j k) : u'.notes.Passes K j k (renum d.1 n, d.2) r ↔ z.1.notes.Passes K j k d r := by
  have q (i o) := (B.lookup hf i k (d := Digest.under (d.1, o) k) (by rw [under_task]; exact ho)).1
  simp only [LatticeCommit.Notes.Passes, renum_pieces, renum_old]
  refine and_congr_left' (forall₂_congr fun i _ => ⟨fun ⟨⟨y, o⟩, e, k'⟩ => ?_, fun ⟨⟨y, o⟩, e, k'⟩ => ?_⟩)
  · obtain rfl : y = renum d.1 n := by simpa only [held_task] using congrArg Prod.fst e
    rw [renum_held, renum_held] at e
    refine ⟨(d.1, o), Prod.ext (by simp only [held_task]) (Prod.mk.inj e).2, ?_⟩
    rw [← q, ← renum_under]; exact k'
  · obtain rfl : y = d.1 := by simpa only [held_task] using congrArg Prod.fst e
    refine ⟨(renum d.1 n, o), by rw [renum_held, renum_held, e], ?_⟩
    rw [renum_under, q]; exact k'
theorem fix_sim (W : Wider) (A : Replies) (h : Rel l x z (m, t)) (e : z.2.1.runs[c]? = some a)
    (h2 : aimsAt l x z (m, t) a.dg.1 = some (s, y')) {k} (hk : a.wait.bind (·.1) = some k) (v) :
    Couples (lawWith (cell g nb) (goes c r held off z.1) (z.2.1.fix k a.dg v, z.2.2))
      (lawWith (cell g nb) (goes c r held off (t s).1) ((t s).2.1.fix k (y', a.dg.2) v, (t s).2.2)) (Kept l x m t s) := by
  have h' := h.under s (w := (z.2.1.fix k a.dg v, z.2.2)) (v := ((t s).2.1.fix k (y', a.dg.2) v, (t s).2.2)) rfl rfl
    (by rw [update_eq_self]; exact h.later) ((W _ (Lower G) (rules G nb) _ _ _ (lay_renum nb) renames h.world).2 _ _ _ _ _ h2) rfl
  have := goes_sim (g := g) (nb := nb) r held off A h' e (s := s) (y' := y') (aims_keep h2 rfl rfl)
  simp only [update_self, kept_update] at this
  refine this fun q => ?_
  obtain rfl : k = .four := Option.some.inj (hk.symm.trans q)
  refine ⟨v.2, ?_, ?_⟩ <;> simp only [Moulin.Engine.World.fix, retask, if_true, List.lookup_cons_self]
theorem reply_sim (W : Wider) (A : Replies) (A' : Audits) (h : Rel l x z (m, t)) (e : z.2.1.runs[c]? = some a)
    (h2 : aimsAt l x z (m, t) a.dg.1 = some (s, y')) :
    Couples (lawWith (cell g nb) (replyOn c r held off z.1 (shown z.2.1)[c]?) z.2)
      (lawWith (cell g nb) (replyOn c r held off (t s).1 (shown (t s).2.1)[c]?) (t s).2) (Kept l x m t s) := by
  have h4 := h.side_run e h2
  obtain ⟨n, hn⟩ : ∃ n, y' = renum a.dg.1 n := renames.1 _ _ h2
  have ho : (aimsAt l x z (m, t)).on s a.dg.1 = some y' := on_iff.2 h2
  have B : Booked m.gates ((aimsAt l x z (m, t)).on s) s z (t s).1 := h.book s
  obtain ⟨r1, -, -, r4⟩ := B.runs c fun b hb => by cases e.symm.trans hb; rw [ho]; rfl
  have D := drops_sim (g := g) (nb := nb) A' h e h2
  have P := goes_sim (g := g) (nb := nb) r held off A h e h2
  have X {k} := fix_sim (g := g) (nb := nb) r held off W A h e h2 (k := k)
  have Y {k} (v) := fix_sim (g := g) (nb := nb) r held off W A (h.total e h2 v) e (s := s) (y' := y') (k := k)
    (aims_keep h2 rfl rfl)
  rw [shown_run e, shown_run h4]
  show Couples _ (lawWith _ (replyOn c r held off _ (some (a.party, (y', a.dg.2), a.wait.bind (·.1)))) _) _
  simp only [replyOn, r1]
  split_ifs
  · exact D
  generalize a.wait.bind (·.1) = k at P X Y
  rcases k with _ | k
  · exact P nofun
  dsimp only
  rcases e₁ : z.1.rings.lookup c with _ | y <;> rcases e₂ : (t s).1.rings.lookup c with _ | y₂ <;> rw [e₁, e₂] at r4 <;>
    simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at r4
  · exact D
  subst hn
  simp only [B.passes r (on_inj renames s) ho, r4.1, r4.2.2, renum_old, renum_pieces]
  by_cases hp : z.1.notes.Passes (if k = .four then y.four else y.two) a.party k a.dg r
  swap
  · rw [if_neg hp, if_neg hp]; exact D
  rw [if_pos hp, if_pos hp]
  by_cases h4' : k = .four ∨ a.party ∈ a.dg.1.old
  swap
  · rw [if_neg h4', if_neg h4']; exact P fun c => absurd (.inl (Option.some.inj c)) h4'
  rw [if_pos h4', if_pos h4']
  simp only [law_bind, law_call, cell_ask, cell_fix, PMF.pure_bind]
  rw [show sidOf (Digest.near (renum a.dg.1 n, a.dg.2)) = sidOf a.dg.near by rw [renum_near]; rfl, renum_pieces]
  split_ifs with h2'
  · have := Y (∑ i ∈ k.pieces a.dg.1, piece (r.aux i)) rfl
    simp only [update_self, kept_update] at this
    exact this _
  · exact X rfl _
theorem simReply (W : Wider) (A : Replies) (A' : Audits) : SimReply := by
  rintro G l x g nb idle - c r held off z ⟨m, t⟩ h
  rw [both_send l g nb x idle (·, m) rfl, step_eq, step_eq, law_reply, law_reply, PMF.map_comp]
  cases e : z.2.1.runs[c]? with
  | none =>
    obtain ⟨e₁, e₂⟩ := h.past e
    rw [shown_none e, shown_none (e₂ _), replyOn, replyOn, goes_past r held off _ e, goes_past r held off _ (e₂ _), PMF.pure_map, PMF.pure_map]
    exact .pure ⟨rfl, h.same _⟩
  | some a =>
    obtain ⟨s, y', h2, h3, -⟩ := h.run e
    rw [h3]
    exact (reply_sim r held off W A A' h e h2).map fun _ _ k => k
end MoulinUnaided.Whole.Marking.Spot.Pairs
