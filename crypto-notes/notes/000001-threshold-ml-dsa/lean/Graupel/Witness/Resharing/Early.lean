import Graupel.Proof.Resharing.OutCount
import Graupel.Witness.Resharing.EarlySpec
import Graupel.Witness.Resharing.Move
/-! # Graupel across resharing: a share that comes early, and the steps around the tags on a dealing -/
noncomputable section
namespace Graupel.Reshare.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control hiding Shape Plays Conf Player round request breaker Won Honestly honest_iff sure_wins plays_breaker won
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {C : Finset (Seat L)}
  {g : (z : Oracles) → z.Ans} {α β γ : Type} {tested : Bool}
attribute [local irreducible] rings Model.game

/-! ## The steps -/
section
variable {ek : Seat L → kem.EK} {i : Party} {ρ : Ring kem} {r : ℕ} {o : Role L} {rid view : Digest} {name : TagName}
theorem acts_skip {p : Steps E L kem.CT β} {f : β → Steps E L kem.CT γ} {P} (h : ∀ a ρ', Acts F g ek i (f a) ρ' P) :
    Acts F g ek i (p >>= f) ρ P := Acts.next (P := fun _ => True) (sure_all _ fun _ => trivial) fun _ _ => h ..
theorem acts_end {p : Steps E L kem.CT β} {f : β → γ} {P : γ × Ring kem → Prop} (h : ∀ a ρ', P (f a, ρ')) :
    Acts F g ek i (f <$> p) ρ P := acts_skip h
theorem acts_ite {c : Prop} {_ : Decidable c} {p q : Steps E L kem.CT β} {P} (h : c → Acts F g ek i p ρ P)
    (h' : ¬ c → Acts F g ek i q ρ P) : Acts F g ek i (if c then p else q) ρ P := by split_ifs with u; exacts [h u, h' u]
theorem answer_tag (ref x) : (ρ.answer F ek i (.tag ref x)).1 = F.prf (keyAt ρ ref) (.tag x) := by cases ref <;> rfl
/-- A list that passes holds the tags that are due. -/
theorem acts_heard {P : Number → Prop} {t} : Acts F g ek i (o.heard r P rid name view t) ρ fun y => y.2 = ρ ∧
    (y.1 → ∀ k, P k → k ≠ o.me → t k = some (F.prf (keyAt ρ (o.ref r k)) (.tag (o.tagIn rid name view k k)))) := by
  unfold Role.heard
  refine Gets.last (gets_whenever fun k => gets_test _ _ _) ⟨rfl, fun ok k p ne => ?_⟩
  have a := ok.2 k
  rw [marked_pos ⟨p, ne⟩] at a
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((ok.1 k).2 ⟨p, ne⟩)
  rw [hv] at a ⊢
  exact congrArg some (Eq.symm (by simpa using a))
end
attribute [local irreducible] each whenever in
theorem gated : Gated := fun E L kem F ek i ρ c r x => chance_one _ fun g => sure_map.2 (by
  show Acts F g ek i _ ρ _
  unfold advance
  dsimp only
  split
  case h_2 o rid t h =>
    refine acts_ite (fun _ => nofun) fun old => acts_heard.next fun y u => acts_ite (fun ok => ?_) fun _ => nofun
    exact acts_skip fun _ _ => acts_skip fun _ _ => acts_end fun _ _ _ _ _ =>
      ⟨o, rid, t, h, rfl, Nat.not_le.1 old, fun k m ne => (answer_tag ..).symm ▸ u.2 ok k m ne⟩
  all_goals repeat' first
    | with_reducible refine acts_ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine acts_end fun _ _ => ?_
    | with_reducible refine acts_skip fun _ _ => ?_
    | exact nofun)
attribute [local irreducible] each whenever in
theorem tested_step : Tested := fun E L kem F ek i ρ c r x => chance_one _ fun g => sure_map.2 (by
  show Acts F g ek i _ ρ _
  unfold advance
  dsimp only
  split
  case h_3 o rid p t h =>
    refine acts_ite (fun new => acts_heard.next fun y u => acts_ite (fun ok => ?_) fun _ => nofun) fun _ => nofun
    exact acts_skip fun _ _ => acts_skip fun _ _ _ _ => ⟨o, rid, p, t, h, rfl, new.1, fun k m =>
      (answer_tag ..).symm ▸ u.2 ok k m fun e => new.1.not_gt (e ▸ m.1)⟩
  all_goals repeat' first
    | with_reducible refine acts_ite (fun _ => ?_) fun _ => ?_
    | with_reducible refine acts_end fun _ _ => ?_
    | with_reducible refine acts_skip fun _ _ => ?_
    | exact nofun)
theorem closed_step : Closed := fun E L kem F ek i ρ c r o rid t h => chance_one _ fun g => sure_map.2 (by
  show Acts F g ek i _ ρ _
  simp only [advance, h]
  refine acts_ite (fun _ => .inl rfl) fun _ => acts_heard.next fun y u => acts_ite (fun _ => ?_) fun _ => .inl rfl
  rw [u.1]
  have e : tagsAt F ρ r o o.q.New rid .dealt rid (fun _ => o.me) = fun k => if o.q.New k ∧ k ≠ o.me then
      some (ρ.answer F ek i (.tag (o.ref r k) (o.tagIn rid .dealt rid k o.me))).1 else none := by
    funext k
    simp only [tagsAt, marked, answer_tag]
  rw [← e]
  exact (gets_draw ..).next (Gets.next (gets_whenever fun _ => gets_point _ _ _) (Gets.last gets_tags (Or.inr ⟨_, rfl⟩))))
open Common.Hop Graupel.Proof.Hops Graupel.Proof.Hops.Tool Graupel.Reshare.Out in
theorem sole : Sole := fun E L CT EK c r x => by
  have tags (o : Role L) (P rid name view) (h : name ≠ .dealt) : Law.Calls (dealing (E := E) (CT := CT)) (o.tags r P rid name view) 0 :=
    free_whenever fun _ => free_call (by cases name <;> first | rfl | exact (h rfl).elim)
  have heard (o : Role L) (P rid name view t) : Law.Calls (dealing (E := E) (CT := CT)) (o.heard r P rid name view t) 0 :=
    Law.calls_map.2 (free_whenever fun _ => free_call rfl)
  have links (caps : Number → Option CT) (me tid) : Law.Calls (dealing (L := L))
      (each 256 fun j => (caps j).elim (pure ()) fun got => keys (E := E) (.link r me j tid got)) 0 :=
    calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call rfl]
  unfold Core.step
  dsimp only
  split
  · exact .inl (calls_pure _)
  · refine .inl ?_
    cases c.held
    exacts [calls_pure _, Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (Out.calls_none _) fun y => by
      cases y <;> exact calls_call _ le_rfl) (Nat.zero_le _))]
  · refine .inl (calls_ite ?_ (calls_pure _))
    cases c.role _
    exacts [calls_pure _, Law.calls_map.2 (calls_add (n := 0) (m := 0) (calls_sample _) fun _ =>
      calls_add (n := 0) (m := 0) (free_call rfl) fun _ => calls_add (n := 0) (m := 0) (free_call rfl) fun _ =>
        calls_add (n := 0) (m := 0) (free_whenever fun _ => free_call rfl) fun _ => calls_pure _)]
  next y e =>
    obtain rfl : x = .inr (.inr y) := by
      unfold action at e
      split at e <;> first | cases e; rfl | cases e | (split_ifs at e <;> cases e) | (dsimp only at e; split_ifs at e <;> cases e)
    rw [Law.calls_map]
    unfold advance
    dsimp only
    split
    case h_2 o rid t h =>
      split_ifs with new
      exacts [.inl (calls_pure _), .inr ⟨o, rid, t, h, rfl, Nat.not_le.1 new⟩]
    all_goals
      refine .inl ?_
      repeat' first
        | exact calls_pure _ | exact free_call rfl | exact free_whenever fun _ => free_call rfl
        | exact Law.calls_map.2 (tags _ _ _ _ _ nofun) | exact heard .. | exact links ..
        | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_

/-! ## The game of the variant -/
variable (F C tested) in
def startC (k : Rings L kem) (κ : Keys) (a : Fin (L.t 0 - 1) → RQ) : Config (cutting F tested) :=
  ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, (start F C k κ a).state, ()⟩
theorem game_eqC (win : Goal (cutting F tested) α) (A) : (unlimited F tested).game C win A =
    (rings L kem).via (·.elim) >>= fun k => dealer >>= fun κ => sample (unif _) >>= fun a =>
      (A ((κ.table, k.1), shown C (start F C k κ a).state)).serve (unlimited F tested).answer (startC F C tested k κ a) >>= fun y =>
        win y.1 y.2 := by
  have e : (dealt L).via (fun z => call (Sum.inl z)) =
      dealer >>= fun κ => sample (unif _) >>= fun a => (pure (κ.table, shares κ a) : Prog Oracles Oracles.Ans _) :=
    Hop.via_bind ..
  have e' : (cutting F tested).setup = (rings L kem).via (·.elim) >>= fun k => (dealt L).via (fun z => call (Sum.inl z)) >>= fun d =>
      pure ((d.1, k.1), fun s => (cores F k.1 d.1 d.2 s, k.2 s, k.1), ()) := rfl
  simp only [Model.game, Model.play, e', e, LawfulMonad.bind_assoc, pure_bind]
  exact (LawfulMonad.bind_assoc ..).trans ((LawfulMonad.bind_assoc ..).trans (bind_congr fun k => (LawfulMonad.bind_assoc ..).trans
    (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans (bind_congr fun a => rfl))))
abbrev Hasty (F : Prims E L kem.CT) (tested : Bool) := Prog (Move (cutting F tested)) Move.Reply
variable (g) in
def PlaysC (p : Hasty F tested α) (w : Config (cutting F tested)) (P : α × Config (cutting F tested) → Prop) : Prop :=
  Sure g (p.serve (unlimited F tested).answer w) P
theorem PlaysC.bind {p : Hasty F tested α} {f : α → Hasty F tested β} {w P P'} (h : PlaysC g p w P)
    (h' : ∀ r, P r → PlaysC g (f r.1) r.2 P') : PlaysC g (p >>= f) w P' := sure_serve_bind.2 (Sure.mono h h')
variable (g tested) in
def DoesC (m : (scheme F).State) (x : Given' L kem) (Q : (Output ⊕ Reply kem.CT) × (scheme F).State → Prop) : Prop :=
  Acts F g m.2.2 m.1.seat.2 (trusting tested m.1 0 x) m.2.1 fun y => Q (y.1.1, y.1.2, y.2, m.2.2)
theorem Does.cut {m : (scheme F).State} {x Q} (h : Does g m x Q) (no : tested ∨ ∀ p t, x ≠ .inr (.inr (.points p t))) :
    DoesC g tested m x Q := by
  have e : trusting tested m.1 0 x = m.1.step 0 x := by
    unfold trusting
    split_ifs with u
    · rfl
    · split
      exacts [(no.resolve_left u _ _ rfl).elim, rfl]
  unfold DoesC
  rw [e]
  exact h
variable {r : L.Place} {pub : Table × (Seat L → kem.EK)}
variable (pub r) in
/-- Party 0 of committee r is honest, and it alone has taken steps. -/
structure Lone (w : Log (cutting F tested)) : Prop where
  (pub : w.pub = pub) (good : ¬ w.Corrupt (r, 0)) (steps : ∀ s run x o n, .step s run x o n ∈ w.events → s = (r, 0))
theorem plays_first {w : Config (cutting F tested)} {x : Given' L kem} {Q} (h : Lone r pub w.log)
    (fresh : x.isLeft → ∀ t, ¬ w.log.Started (r, 0) 0 t) (spec : DoesC (F := F) g tested (w.state (r, 0)) x Q) :
    PlaysC g (toFirst F tested r x) w fun y => Lone r pub y.2.log ∧ ∃ o, y.1 = some o ∧ Q (o, y.2.state (r, 0)) ∧
      .step (r, 0) 0 x o (notes (Core.table (w.state (r, 0)).1).pk o) ∈ y.2.log.events := by
  refine Sure.bind (P := fun y => ∃ o, Q (o, y.2.state (r, 0)) ∧ y.1.map (·.1) = some o ∧
    y.2.log = w.log.add (.step (r, 0) 0 x o (notes (Core.table (w.state (r, 0)).1).pk o))) ?_ ?_
  · show Sure g ((unlimited F tested).answer (.step (r, 0) 0 (x : Command (types L kem.EK) ⊕ (cutting F tested).In)) w) _
    rw [Model.answer.eq_def]
    dsimp only
    rw [if_pos ⟨h.good, trivial, fresh⟩]
    refine sure_skip fun _ => Sure.bind (Sure.serve (g := fun | .inl z => g z | .inr e => e.elim) (P := fun y => ∃ o s, Q (o, s) ∧
      y = ((o, notes (Core.table (w.state (r, 0)).1).pk o), s)) (by rintro (_ | e); exacts [rfl, e.elim])
      (Sure.via (g := g) (fun _ => sure_call.2 rfl) (sure_map.2 (Sure.mono spec fun y u => ⟨_, _, u, rfl⟩)))) ?_
    rintro ⟨_, _⟩ ⟨⟨o, s, u, rfl⟩, rfl⟩
    exact ⟨o, (congrArg (fun s => Q (o, s)) (dif_pos rfl)).mpr u, rfl, rfl⟩
  · rintro ⟨y, w'⟩ ⟨o, v, said, log⟩
    dsimp only at v said log
    refine ⟨⟨log ▸ h.pub, by have := h.good; rw [log]; simpa [Log.Corrupt, Log.add] using this, fun s run x' o' n m => ?_⟩,
      o, said, v, log ▸ List.mem_cons_self⟩
    rw [log] at m
    rcases List.mem_cons.1 m with e | e
    · injection e
    · exact h.steps _ _ _ _ _ e

/-! ## The run -/
variable {k : Rings L kem} {κ : Keys} {a : Fin (L.t 0 - 1) → RQ} {S : Finset Party}
theorem fixed_bound {Z : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V α} {f : α → Prog Z V Prop} {c : ℝ≥0∞}
    (h : Sure g p fun a => fixed g (f a) True ≤ c) : fixed g (p >>= f) True ≤ c := by
  induction p with
  | ret a => exact h
  | draw q k ih =>
    refine (PMF.bind_apply ..).trans_le ((ENNReal.tsum_le_tsum (g := fun b => q b * c) fun b => ?_).trans_eq
      (by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]))
    by_cases m : b ∈ q.support
    · exact mul_le_mul_right (ih b (h b m)) _
    · rw [not_not.1 m, zero_mul]; exact zero_le
  | ask z k ih => exact ih _ h
theorem PlaysC.bound {p : Hasty F tested α} {f : α → Hasty F tested β} {w P} {win : β × Config (cutting F tested) → Prog Oracles Oracles.Ans Prop}
    {c : ℝ≥0∞} (h : PlaysC g p w P) (h' : ∀ y, P y → fixed g ((f y.1).serve (unlimited F tested).answer y.2 >>= win) True ≤ c) :
    fixed g ((p >>= f).serve (unlimited F tested).answer w >>= win) True ≤ c := by
  rw [Proof.Text.serve_then, LawfulMonad.bind_assoc]
  exact fixed_bound (Sure.mono h h')
/-- Round 1 at party 0 of the new committee. -/
theorem plays_start (h : FairL {(r, (1 : Party))} S r) (two : L.n r = 2) :
    PlaysC g (toFirst F tested r (.inl (order F κ.table S r))) (startC F {(r, 1)} tested k κ a) fun y =>
      Lone r (κ.table, k.1) y.2.log ∧ ∃ u, let s : Scene F := ⟨k, κ, a, S, r, fun _ => u⟩; let b := newNo 0
        y.1 = some (.inr (.greeting (s.nonce b) (marked (s.q.Keyed b) fun c => (s.sent b c).1))) ∧
        s.At (y.2.state (r, 0)) b (.greeted (s.role b) s.tid (s.nonce b)) fun ρ => ρ.dk = (k.2 (r, 0)).dk ∧
          ∀ c, s.q.Keyed b c → ρ.sent 0 c = some (s.sent b c) := by
  have seat : (request F κ.table S r).seat (newNo 0) = (r, 0) := seat_new 0
  have := does_startL (F := F) (g := g) (k := k) (κ := κ) (a := a) h (newNo 0) (.inr (new_iff.2 (two.symm ▸ Nat.two_pos)))
  rw [seat] at this
  refine Sure.mono (plays_first ⟨rfl, by simp [Log.Corrupt, startC], fun _ _ _ _ _ m => by simp [startC] at m⟩
    (fun _ _ ⟨_, _, m⟩ => by simp [startC] at m) (this.cut (.inr nofun))) ?_
  rintro ⟨y, w⟩ ⟨lone, o, said, ⟨u, e, ρ, st, l⟩, -⟩
  exact ⟨lone, u, said.trans (congrArg some e), ρ, st, l.1.1.trans (congrArg (fun z => (k.2 z).dk) seat), l.2⟩
/-- Round 2, on nonces and capsules that the coordinator made up. -/
theorem plays_join {s : Scene F} {w : Config (cutting F tested)} {dk got} {v : Number → Option Digest} (lone : Lone r pub w.log)
    (full : On (In s.q) v) (mine : v (newNo 0) = some (s.nonce (newNo 0)))
    (h : s.At (w.state (r, 0)) (newNo 0) (.greeted (s.role (newNo 0)) s.tid (s.nonce (newNo 0))) fun ρ => ρ.dk = dk ∧
      ∀ c, s.q.Keyed (newNo 0) c → ρ.sent 0 c = some (s.sent (newNo 0) c)) :
    PlaysC g (toFirst F tested r (.inr (.inr (.greetings v (marked (s.q.Keyed (newNo 0)) fun _ => got))))) w fun y =>
      Lone r pub y.2.log ∧ s.At (y.2.state (r, 0)) (newNo 0) (.joined (s.role (newNo 0)) (F.hash (.inr (.run s.tid v)))) fun ρ =>
        ∀ c, s.q.Keyed (newNo 0) c → ρ.made 0 c = pairKey F dk (newNo 0) c s.tid (s.sent (newNo 0) c) got :=
  Sure.mono (plays_first lone nofun (Does.cut (Scene.does_msg (Q := fun z => s.At z.2 (newNo 0) _ _) h fun ρ l =>
    Sure.mono (acts_join (Scene.put_run ..) full mine l.2) fun z ⟨e, _, d⟩ =>
      ⟨z.2, by rw [e, Scene.put_put], fun c u => l.1 ▸ d c u⟩) (.inr nofun))) fun _ ⟨u, _, _, z, _⟩ => ⟨u, z⟩
theorem two_cases {p : Party → Prop} (h : ∀ i, p i ↔ i.val < 2) {y z : β} :
    On p fun i => if i = 0 then some y else if i = 1 then some z else none := fun i => by
  rw [h]
  dsimp only
  split_ifs with u v
  · exact ⟨fun _ => u ▸ Nat.two_pos, fun _ => rfl⟩
  · exact ⟨fun _ => v ▸ Nat.one_lt_two, fun _ => rfl⟩
  · refine ⟨nofun, fun lt => ?_⟩
    have : i.val ≠ 0 := fun e => u (Fin.ext e)
    have : i.val ≠ 1 := fun e => v (Fin.ext e)
    omega
variable {s : Scene F} {rid : Digest} {key guess : Key}
/-- Without the test, party 0 stores a share. -/
theorem plays_hurried {w : Config (cutting F false)} (later : 0 < s.r) (t₂ : L.t s.r = 2) (n₂ : L.n s.r = 2)
    (lone : Lone s.r (s.κ.table, s.k.1) w.log)
    (h : s.At (w.state (s.r, 0)) (newNo 0) (.joined (s.role (newNo 0)) rid) fun ρ => ρ.made 0 (newNo 1) = key) :
    PlaysC g (hurried F false s.q rid key guess) w fun y => Sure g (alone F false s.r y.1 y.2) id := by
  let o := s.role (newNo 0)
  have first : (newNo 0).party = 0 := party_new 0
  have sizes (i : Party) : i.val < L.n s.q.new ↔ i.val < 2 := by rw [show s.q.new = s.r from rfl, n₂]
  refine PlaysC.bind (plays_first lone nofun (Q := fun z => ∃ p b, z.1 = .inr (.bytes b) ∧
    s.At z.2 (newNo 0) (.added o rid p b) fun ρ => ρ.made 0 (newNo 1) = key) ?_) ?_
  · obtain ⟨ρ, e, made⟩ := h
    refine (congrArg (fun m => DoesC g false m _ _) e).mpr ?_
    unfold DoesC
    simp only [trusting, Bool.false_eq_true, if_false, Scene.put_run, untested]
    rw [if_pos ⟨new_high 0, fun j => ⟨nofun, fun u => (u.2 (by
      rw [show L.t (s.role (newNo 0)).q.new = 2 from t₂]; exact first.symm ▸ by decide)).elim⟩⟩]
    exact Acts.next (P := fun y => ∃ p b, y = ((.bytes b, ((s.core (newNo 0)).put 0 (.joined o rid)).put 0 (.added o rid p b)), ρ))
      (Gets.next (gets_whenever fun _ => gets_point _ _ _) ((gets_draw ..).next ⟨_, _, rfl⟩))
      (by rintro _ ⟨p, b, rfl⟩; exact ⟨p, b, rfl, ρ, congrArg (·, ρ, s.k.1) (Scene.put_put ..), made⟩)
  rintro ⟨_, w⟩ ⟨lone, _, rfl, ⟨p, b, rfl, h⟩, -⟩
  let x (i : Party) : Option Digest := if i = 0 then some b else if i = 1 then some 0 else none
  refine PlaysC.bind (plays_first lone nofun (Does.cut (Scene.does_msg (y := .bytes x) (Q := fun z => ∃ ws,
    s.At z.2 (newNo 0) (.weighed o rid (F.hash (.inr (.view rid x))) p ws) fun ρ => ρ.made 0 (newNo 1) = key) h fun ρ made =>
      Sure.mono (acts_weigh (Scene.put_run ..) (two_cases sizes) (if_pos first)) (by
        rintro _ rfl; exact ⟨_, ρ, by rw [Scene.put_put], made⟩)) (.inr nofun))) ?_
  rintro ⟨_, w⟩ ⟨lone, _, _, ⟨ws, h⟩, -⟩
  refine PlaysC.bind (plays_first lone nofun (Does.cut (Scene.does_gets (o := .list (listOf s.κ.table ws p))
    (x' := .listed o rid (F.hash (.inr (.view rid x))) p.1 (listOf s.κ.table ws p)) h fun ρ made => ?_) (.inr nofun))) ?_
  · have := acts_list (F := F) (g := g) (ek := s.k.1) (i := (newNo 0).party) (ρ := ρ)
      (Scene.put_run (s.core (newNo 0)) (.weighed o rid (F.hash (.inr (.view rid x))) p ws))
    refine (congrArg (fun t => Gets F g s.k.1 _ (advance _ 0 (.tags t)) ρ _) (funext fun b => ?_)).mp this
    have new : o.q.New (newNo 1) := new_iff.2 ((sizes 1).2 Nat.one_lt_two)
    have ne : newNo 1 ≠ o.me := by show newNo 1 ≠ newNo 0; decide
    by_cases e : b = newNo 1
    · rw [e, if_pos rfl, tagsAt, marked_pos ⟨new, ne⟩, Role.ref, if_pos ⟨ne, .inl new⟩, keyAt, made]
      rfl
    · rw [if_neg e, tagsAt, marked_neg]
      rintro ⟨m, ne⟩
      have one := m.1
      have two := (sizes _).1 m.2
      have : b.val ≠ 128 := fun z => ne (Fin.ext z)
      have : b.val ≠ 129 := fun z => e (Fin.ext z)
      simp only [Number.party, Fin.ofNat] at two
      omega
  rintro ⟨_, w⟩ ⟨lone, _, rfl, ⟨rfl, h⟩, -⟩
  generalize listOf s.κ.table ws p = v at h
  have bare : (s.core (newNo 0)).held = none := if_neg (by rw [seat_new]; exact later.ne')
  refine PlaysC.bind (plays_first lone nofun (Does.cut (Scene.does_msg
    (y := .lists fun i => if i = 0 then some v else if i = 1 then some ((2 : ZQ) • v) else none)
    (Q := fun z => (∃ t, z.1 = .inr (.stored t)) ∧ (Core.held z.2.1).isSome) h fun ρ _ =>
      Sure.mono (acts_store (Scene.put_run ..) ⟨two_cases sizes, if_pos first, ?_, Option.isNone_iff_eq_none.2 bare⟩) fun z u =>
        ⟨u.1.imp fun _ => congrArg _, by have := congrArg Option.isSome u.2.1; simpa using this⟩) (.inr nofun))) ?_
  · rw [show L.t o.q.new = 2 from t₂, show L.n o.q.new = 2 from n₂]
    refine Low.passes (f := fun a => a • v) (by simpa using low_poly (T := 2) Polynomial.X (by simp) v) le_rfl (by omega)
      (fun i lt => ?_) fun _ => by simp
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 lt with z | z
      exacts [.inl (Fin.ext (Nat.lt_one_iff.1 z)), .inr (Fin.ext z)]
    · simp [point]
    · rw [if_neg (by decide), if_pos rfl, Option.getD_some]
      exact congrArg (· • v) (by simp [point])
  rintro ⟨_, w'⟩ ⟨lone', _, rfl, ⟨⟨t, rfl⟩, held⟩, e⟩
  obtain ⟨ρ, st, -⟩ := h
  refine ⟨⟨_, _, _, e, ?_⟩, held, lone'.steps⟩
  exact List.mem_singleton.2 (congrArg Note.key ((congrArg (·.1.pk) lone'.pub).trans (congrArg (·.1.table.pk) st).symm))
/-- A machine whose run has ended takes no message. -/
theorem plays_idle {w : Config (cutting F true)} {x} (lone : Lone r pub w.log)
    (h : (w.state (r, 0)).1.runs 0 = .idle ∧ (w.state (r, 0)).1.held = none) :
    PlaysC g (toFirst F true r (.inr (.inr x))) w fun y =>
      Lone r pub y.2.log ∧ (y.2.state (r, 0)).1.runs 0 = .idle ∧ (y.2.state (r, 0)).1.held = none :=
  Sure.mono (plays_first lone nofun (Q := fun z => z.2.1 = (w.state (r, 0)).1) (Does.cut (by
    unfold Does
    simp only [action, Core.step, advance, h.1]
    exact rfl) (.inl rfl))) fun _ ⟨u, _, _, e, _⟩ => ⟨u, (show _ = _ from e) ▸ h⟩
/-- With the test, a wrong guess ends the run. -/
theorem loses_hurried {w : Config (cutting F true)} {ρ j} (later : 0 < s.r) (m : j ∈ s.S) (lone : Lone s.r pub w.log)
    (h : s.At (w.state (s.r, 0)) (newNo 0) (.joined (s.role (newNo 0)) rid) (· = ρ))
    (wrong : guess ≠ F.prf (keyAt ρ ((s.role (newNo 0)).ref 0 (oldNo j)))
      (.tag ((s.role (newNo 0)).tagIn rid .dealt rid (oldNo j) (oldNo j)))) :
    PlaysC g (hurried F true s.q rid key guess) w fun y => Sure g (alone F true s.r y.1 y.2) Not := by
  have bare : (s.core (newNo 0)).held = none := if_neg (by rw [seat_new]; exact later.ne')
  refine PlaysC.bind (plays_first lone nofun (Does.cut (Scene.does_msg
    (Q := fun z => z.2.1.runs 0 = .idle ∧ Core.held z.2.1 = none) h ?_) (.inl rfl))) ?_
  · rintro _ rfl
    simp only [advance, Scene.put_run]
    refine acts_ite (fun _ => acts_heard.next fun y u => acts_ite (fun ok => ?_) fun _ => ⟨Scene.put_run .., bare⟩)
      fun _ => ⟨Scene.put_run .., bare⟩
    have old : s.q.Old (oldNo j) := old_iff.2 m
    exact (wrong (Option.some.inj ((if_pos old).symm.trans (u.2 ok _ old fun e => (new_high 0).not_gt ((show oldNo j = newNo 0 from e) ▸ old.1))))).elim
  rintro ⟨_, w⟩ ⟨lone, _, _, h, -⟩
  refine (plays_idle lone h).bind fun _ u => (plays_idle u.1 u.2).bind fun _ u => (plays_idle u.1 u.2).bind fun y u => ?_
  exact fun z => Bool.noConfusion ((congrArg Option.isSome u.2.2).symm.trans z.2.1)
theorem early : Early := fun E L kem F S r fits opened later t₂ n₂ many inside => by
  have fair : FairL {(r, (1 : Party))} S r := ⟨fits, later, many, fun j m => ⟨inside j m, fun u =>
    later.ne (congrArg Prod.fst (mem_singleton.1 u))⟩⟩
  have full (s : Scene F) (e : s.r = r) (y : Digest) :
      On (In s.q) fun b => if b = newNo 0 then some y else if s.q.Old b ∨ s.q.New b then some 0 else none := fun b => by
    dsimp only
    split_ifs with u v
    · exact ⟨fun _ => .inr (u ▸ new_iff.2 (show (0 : Party).val < L.n s.r from e ▸ n₂ ▸ Nat.two_pos)), fun _ => rfl⟩
    · exact ⟨fun _ => v, fun _ => rfl⟩
    · exact ⟨nofun, fun z => (v z).elim⟩
  refine ⟨rfl, chance_one _ fun g => ?_, ?_⟩
  · rw [game_eqC]
    refine (sure_rings opened).bind fun k m => sure_skip fun κ a _ => (sure_bind (p := Prog.serve _ _ _)).2 ?_
    refine PlaysC.bind (plays_start fair n₂) ?_
    rintro ⟨_, w₁⟩ ⟨lone, u, rfl, st⟩
    let s : Scene F := ⟨k, κ, a, S, r, fun _ => u⟩
    refine PlaysC.bind (plays_join (s := s) lone (full s rfl _) (if_pos rfl) st) ?_
    rintro ⟨_, w₂⟩ ⟨lone, ρ, st, made⟩ guess -
    refine plays_hurried (s := s) later t₂ n₂ lone ⟨ρ, st, ?_⟩
    have keyed : s.q.Keyed (newNo 0) (newNo 1) := ⟨by decide, .inl (new_iff.2 (show (1 : Party).val < L.n r from n₂ ▸ Nat.one_lt_two))⟩
    have one : kem.decaps (k.2 (r, 1)).dk (s.sent (newNo 0) (newNo 1)).1 = (s.sent (newNo 0) (newNo 1)).2 := by
      have := m.1 (s.q.seat (newNo 1))
      rw [seat_new] at this
      unfold Scene.sent capsule
      rw [show (s.role (newNo 0)).q.seat (newNo 1) = (r, 1) from seat_new 1]
      exact this _
    have sent : capsulesIn (some (.inr (.greeting (s.nonce (newNo 0)) (marked (s.q.Keyed (newNo 0)) fun c => (s.sent (newNo 0) c).1))))
        (newNo 1) = some (s.sent (newNo 0) (newNo 1)).1 := marked_pos (v := fun c => (s.sent (newNo 0) c).1) keyed
    have held : shown {(r, (1 : Party))} (start F {(r, 1)} k κ a).state (r, 1) = some ((start F {(r, 1)} k κ a).state (r, 1)) :=
      if_pos (mem_singleton_self _)
    refine (made _ keyed).trans (Eq.trans ?_ (congrArg₂ (fun c (z : Option (scheme F).State) => (Option.bind c fun c => z.map fun m =>
      xor (F.prf (kem.decaps (Ring.dk m.2.1) c) (.pair (newNo 0) (newNo 1) s.tid c (kem.encaps (k.1 (r, 0)) 0).1))
        (F.prf (kem.encaps (k.1 (r, 0)) 0).2 (.pair (newNo 1) (newNo 0) s.tid c (kem.encaps (k.1 (r, 0)) 0).1))).getD 0) sent held).symm)
    rw [pairKey, m.1, if_pos (by decide), if_pos (by decide), ← one]
    rfl
  · obtain ⟨j, mem⟩ := card_pos.1 ((fits.2 0).1.trans_le many)
    have hit (g : (z : Oracles) → z.Ans) (t : Key) :
        fixed g (sample (unif Key) >>= fun y => pure (y = t) : Prog Oracles Oracles.Ans Prop) True = (2 ^ 256)⁻¹ := by
      refine (PMF.bind_apply ..).trans ?_
      rw [tsum_eq_single t fun y h => by rw [Live.fixed_zero (by exact h), mul_zero], Live.fixed_one (by exact rfl), mul_one]
      simp only [PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      norm_num
    have whole : (Env.random Oracles.dist).Pr (sample (unif Key) >>= fun y => pure (y = 0)) = 1 / 2 ^ 256 := by
      rw [Env.Pr, Out.law_random, show lazy Oracles.dist (sample (unif Key) >>= fun y => pure (y = 0)) (fun _ => none) =
        fixed (fun z : Oracles => z.dist.support_nonempty.some) (sample (unif Key) >>= fun y => pure (y = 0)) from rfl, hit]
      simp
    refine (Live.random_le Oracles.dist (p' := sample (unif Key) >>= fun y => pure (y = 0)) (p'' := pure False) fun g => ?_).trans
      (by rw [whole, chance_zero _ fun _ => by exact id, add_zero])
    rw [hit, game_eqC]
    refine le_add_right (fixed_bound (sure_all _ fun k => fixed_bound (sure_all _ fun κ => fixed_bound (sure_all _ fun a => ?_))))
    refine PlaysC.bound (plays_start fair n₂) ?_
    rintro ⟨_, w₁⟩ ⟨lone, u, rfl, st⟩
    let s : Scene F := ⟨k, κ, a, S, r, fun _ => u⟩
    refine PlaysC.bound (plays_join (s := s) lone (full s rfl _) (if_pos rfl) st) ?_
    rintro ⟨_, w₂⟩ ⟨lone, ρ, st, -⟩
    let rid := F.hash (.inr (.run s.tid fun b => if b = newNo 0 then some (s.nonce (newNo 0)) else
      if s.q.Old b ∨ s.q.New b then some 0 else none))
    let due : Key := F.prf (keyAt ρ ((s.role (newNo 0)).ref 0 (oldNo j))) (.tag ((s.role (newNo 0)).tagIn rid .dealt rid (oldNo j) (oldNo j)))
    refine le_of_le_of_eq ((PMF.bind_apply ..).trans_le (le_of_le_of_eq (ENNReal.tsum_le_tsum fun guess => mul_le_mul_right ?_ _)
      (PMF.bind_apply ..).symm)) (hit g due)
    by_cases e : guess = due
    · exact (PMF.coe_le_one ..).trans (Live.fixed_one (by exact e)).ge
    · exact (Live.fixed_zero ((sure_bind (p := Prog.serve _ _ _)).2
        (loses_hurried (s := s) later mem lone ⟨ρ, st, rfl⟩ e))).trans_le zero_le
theorem earlyMet : EarlyMet := by
  refine ⟨⟨1, fun _ => 2, fun _ => 2⟩, ⟨Unit, Unit, Key, .pure ((), ()), fun _ c => (c, c), fun _ c => c, fun _ => []⟩, {0, 1}, 1,
    ⟨(card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ ⟨p, e, m⟩ => ?_)).trans_lt Nat.two_pos, fun _ => ⟨Nat.two_pos, le_rfl, by show 2 ≤ 128; omega⟩⟩, fun _ _ _ => rfl,
    by decide, rfl, rfl, by decide, by decide⟩
  rw [(Prod.mk.inj (mem_singleton.1 m)).1] at e
  cases e
end Graupel.Reshare.Control
