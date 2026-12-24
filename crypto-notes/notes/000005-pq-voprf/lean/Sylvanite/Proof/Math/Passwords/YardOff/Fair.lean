import Sylvanite.Proof.Math.Passwords.YardOff.Defs
import Sylvanite.Proof.Math.Passwords.Yard.Costs
import Sylvanite.Spec.Passwords.YardOffline
/-! The layer that plays the web server finishes its own sessions only, and what it costs with aid. -/
namespace Sylvanite.Pw
open Final Harden Web
open Sylvanite.Comp hiding pure
variable {G α β : Type} {RG : G → Type}

/-- A Finalize on a session of the game. -/
def Act.loose : Act G ℕ Tagged ℕ → ℕ | .own (.oprf (.finalize st _)) => if st.2 then 0 else 1 | _ => 0

abbrev Tight (P : α → Prop) (c : Acts G RG ℕ Tagged ℕ α) : Prop := SP Act.loose Act.tagged P c 0

theorem tight_of_nat {m : α → β} {c : Hon ℕ ℕ ℕ α} {c' : Hon ℕ Tagged ℕ β} (h : Nat' flagged m c c') :
    Tight (RG := RG) (fun o => ∃ a, o = m a) (Acts.own c') := by
  induction c generalizing c' with
  | pure a => cases h; exact ⟨a, rfl⟩
  | sample p k ih => obtain ⟨k', rfl, h⟩ := h; exact fun b _ => ih b (h b)
  | query q k ih =>
    obtain ⟨k', rfl, h⟩ := h
    rcases q with _ | _ | _ | (_ | _ | _ | _ | _ | _)
    case gen => exact ⟨le_rfl, fun r _ => ih r (by
      have := h r; rwa [show Call.ans flagged (.oprf .gen) r = r by cases r <;> rfl] at this)⟩
    case validate => exact ⟨le_rfl, fun r _ => ih r (by
      have := h r; rwa [show Call.ans flagged (.oprf (.validate ..)) r = r from Option.map_id_apply] at this)⟩
    case blind =>
      refine ⟨le_rfl, fun r e => ?_⟩
      have : r = Call.ans flagged (.oprf (.blind ‹_› ‹_› ‹_›)) (Option.map (Prod.map id Prod.fst) r) := by
        rcases r with _ | ⟨x, j, b⟩
        · rfl
        · obtain rfl : b = true := e _ rfl
          rfl
      exact ih _ (this ▸ h _)
    all_goals exact ⟨le_rfl, fun r _ => ih r (h r)⟩

open Classical in
theorem owns_of_tight {ok : G → Prop} {x : G → ℕ} (hx : ∀ q, x q = 0 → ok q) {P Q : α → Prop} {c : Acts G RG ℕ Tagged ℕ α}
    (h : Spa serverPrice x P c 0) (h' : Tight Q c) : SP (Act.alien ok) Act.tagged (fun o => P o ∧ Q o) c 0 := by
  induction c with
  | pure a => exact ⟨h, h'⟩
  | sample p k ih => exact fun b e => ih b (h b e) (h' b e)
  | query q k ih =>
    obtain ⟨w, h⟩ := h
    obtain ⟨w', h'⟩ := h'
    have next r (e : q.tagged (RG := RG) r) (f : q.fit (RG := RG) r) :
        SP (Act.alien ok) Act.tagged (fun o => P o ∧ Q o) (k r) (0 - Act.alien ok q) := by
      rw [Nat.zero_sub]
      exact ih r (by simpa using h r f) (by simpa using h' r e)
    rcases q with q | (_ | _ | _ | (_ | _ | _ | _ | _ | _)) | _
    case game => exact ⟨(if_pos (hx q (Nat.le_zero.1 w))).le, fun r e => next r e e⟩
    case gen | corrupt | evaluate => exact (Nat.not_succ_le_zero 0 w).elim
    case blind => exact ⟨le_rfl, fun r e => next r e trivial⟩
    case finalize => exact ⟨w', fun r e => next r e e⟩
    all_goals exact ⟨le_rfl, fun r e => next r e e⟩

namespace Yard
variable [Raid.Channel] (shape : Bytes → Option Shape)

def Op.soft (q : Op) : Bool := q matches .answer ..

def Flagged (p : Waiting Tagged) : Prop := ∃ p₀ : Waiting ℕ, p = p₀.map flagged.st
def Errand.Mine (e : Errand Tagged) : Prop := match e.task with
  | .check (.inl p) .. | .set (.inl p) .. => Flagged p
  | _ => True
def Mine : Way.Next Tagged → Prop | .send e => e.Mine | _ => True
def Ways.Mine (s : Ways ℕ Tagged) : Prop := ∀ e, some e ∈ s.jobs → e.Mine

/-- The calls that wait stay as they are. -/
def TW (P : α → Prop) (p : Way ℕ Tagged ℕ α) : Prop :=
  ∀ s, Tight (fun o => o.2.2.jobs = s.2.jobs ∧ ∀ v, o.1 = .ok v → P v) (p.run s)

namespace TW
omit [Raid.Channel]
variable {P : α → Prop} {T : β → Prop} {p : Way ℕ Tagged ℕ α}
abbrev any : α → Prop := fun _ => True
theorem bind {f : α → Way ℕ Tagged ℕ β} (h : TW P p) (hf : ∀ v, P v → TW T (f v)) : TW T (p >>= f) := fun s => by
  refine SP.bind (h s) ?_ le_rfl
  rintro ⟨_ | v, t⟩ e
  · exact ⟨e.1, nofun⟩
  · exact (hf v (e.2 v rfl) t).mono (fun _ z => ⟨z.1.trans e.1, z.2⟩) le_rfl
theorem mk (r : Except Why α) : TW any (ExceptT.mk (pure r)) := fun _ => ⟨rfl, fun _ _ => trivial⟩
theorem pure' {v : α} (h : P v) : TW P (pure v) := fun _ => ⟨rfl, by rintro _ ⟨⟩; exact h⟩
theorem throw' (e) : TW P (throw e) := fun _ => ⟨rfl, nofun⟩
theorem map {f : α → β} (h : TW P p) (hf : ∀ v, P v → T (f v)) : TW T (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun v e => pure' (hf v e)
theorem lift (h : TW P p) : TW any (ExceptT.lift p.run : Way ℕ Tagged ℕ _) :=
  fun s => SP.map (h s) (fun _ e => ⟨e.1, fun _ _ => trivial⟩) le_rfl
theorem ite {c : Prop} [Decidable c] {q : Way ℕ Tagged ℕ α} (h : TW P p) (h' : TW P q) : TW P (if c then p else q) := by
  split_ifs; exacts [h, h']
theorem own {m : β → α} {q q'} (h : NatA flagged m q q') : TW (fun v => ∃ a, v = m a) (Way.own q') := fun s =>
  SP.map (tight_of_nat (h s.1)) (by
    rintro _ ⟨⟨_ | a, _⟩, rfl⟩
    exacts [⟨rfl, nofun⟩, ⟨rfl, by rintro _ ⟨⟩; exact ⟨a, rfl⟩⟩]) le_rfl
theorem weak (h : TW P p) : TW any p := fun s => (h s).mono (fun _ e => ⟨e.1, fun _ _ => trivial⟩) le_rfl
theorem still {y : ∀ K St SK, Web.Act K St SK α} (h : Deskly y) : TW any (Way.own (y ℕ Tagged ℕ)) :=
  (own (NatA.still h)).weak
theorem ask (q) : TW any (Way.ask q) := fun _ => ⟨le_rfl, fun _ _ => ⟨rfl, fun _ _ => trivial⟩⟩
theorem luck : TW any Way.luck := fun _ => ⟨rfl, fun _ _ => trivial⟩
theorem get' : TW any (get : Way ℕ Tagged ℕ _) := fun _ => ⟨rfl, fun _ _ => trivial⟩
theorem opens (q h) : TW any (Way.opens q h) :=
  (ask q).bind fun _ _ => bind (P := any) (fun _ => ⟨rfl, fun _ _ => trivial⟩) fun _ _ => (mk _).map fun _ _ => trivial
theorem lucks (l : List Unit) : TW any (l.mapM fun _ => Way.luck) := by
  induction l with
  | nil => exact pure' trivial
  | cons _ l ih => rw [List.mapM_cons]; exact luck.bind fun _ _ => ih.bind fun _ _ => pure' trivial
theorem discard' (h : TW P p) : TW any (discard p) := h.map fun _ _ => trivial
theorem closed (r k z) : TW any (Way.closed r k z) := by
  have back := (still (Deskly.read'.bind fun x => Deskly.get'.bind fun d => Deskly.write' (x - d.rate.every))).lift.discard'
  have fin (y : Except Why Unit) : TW any ((ExceptT.mk (pure y) : Way ℕ Tagged ℕ Unit) >>= fun _ =>
      (ExceptT.mk (pure (r.mapError some)) : Way ℕ Tagged ℕ Unit)) := (mk _).bind fun _ _ => mk _
  have rest (b : Bool) := (ite (c := b = true) (pure' (v := ()) trivial) (lucks (List.replicate k ())).discard').lift.bind
    fun y _ => ite (c := b = true) (fin y) (back.bind fun _ _ => fin y)
  unfold Way.closed
  exact ite (bind (P := any) (fun _ => ⟨by cases z <;> rfl, fun _ _ => trivial⟩) fun _ _ => rest _) (rest _)
theorem swap (y c z) : TW any (Way.swap y c z) := fun s => by
  obtain ⟨⟨_, _, _, _, w, _⟩, _⟩ := s
  cases w <;> cases c <;> exact ⟨rfl, fun _ _ => trivial⟩
theorem none' (e) {f : α → Way ℕ Tagged ℕ β} : TW T (throw e >>= f) := (throw' (P := fun _ => False) e).bind nofun
theorem again (c z) : TW any (Way.still c z) :=
  get'.bind fun _ _ => ite (none' _) (ite (throw' _) (pure' trivial))
end TW

section
omit [Raid.Channel]
variable (c : Cfg) (w : Web ℕ)

theorem web_id : w.map flagged.k = w := by
  cases w; simp [Web.map, flagged]

theorem set_mine (y pw k) : TW Mine (Way.set shape c w y pw k) := by
  cases pw
  · refine TW.bind (P := TW.any) ?_ fun z _ => TW.luck.bind fun _ _ => (TW.opens _ _).bind fun _ _ => .pure' trivial
    cases k
    exacts [(TW.own (.party (NatP.rand 32))).weak, .pure' trivial]
  · have := TW.own (NatA.party (nat_enrol (F := flagged) shape w y ‹_› k))
    rw [web_id] at this
    exact this.map (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)

theorem move_mine (y k v) : TW Mine (Way.move shape c w y k v) := by
  rcases v with o | i
  · have := TW.own (NatA.party (nat_rekey (F := flagged) shape w o))
    rw [web_id] at this
    exact this.map (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)
  · exact (TW.opens _ _).map fun _ _ => trivial

theorem against_mine (y pw z kref rec new mv) : TW Mine (Way.against shape c w y pw z kref rec new mv) := by
  cases pw
  · exact (TW.opens _ _).map fun _ _ => trivial
  · have := TW.own (NatA.party (nat_verify (F := flagged) shape w y ‹_› z))
    rw [web_id] at this
    exact this.map (by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩)

theorem test_mine (y pw new) : TW Mine (Way.test shape c w y pw new) := by
  unfold Way.test
  refine TW.get'.bind fun s _ => .ite (.none' _) ?_
  dsimp only
  split
  swap; · exact against_mine shape c w _ _ _ _ _ _ _
  refine .ite (.none' _) ?_
  split
  swap; · exact .throw' _
  refine .ite ?_ ((TW.still (Account.still_lift _)).bind fun _ _ => against_mine shape c w _ _ _ _ _ _ _)
  split
  · exact (TW.opens _ _).map fun _ _ => trivial
  · exact against_mine shape c w _ _ _ _ _ _ _

theorem mine_opened (y new k v) : Mine (Way.opened y new k v) := by cases new <;> trivial

theorem own_mine {e : Errand Tagged} (he : e.Mine) (r k) : TW Mine (Way.resumeOwn e r k) := by
  obtain ⟨y, msg, kref, ⟨p | _, rec, new, mv⟩ | ⟨p | _, z⟩⟩ := e
  · obtain ⟨p, rfl⟩ := he
    refine (TW.own (.sbind (Account.still_heard r) fun _ => .guarded (nat_verified p ..))).bind fun o _ => ?_
    cases rec
    · exact .throw' _
    exact (TW.again _ _).bind fun _ _ => .pure' (mine_opened ..)
  · exact .throw' _
  · obtain ⟨p, rfl⟩ := he
    exact (TW.own (.sbind (Account.still_heard r) fun _ => .guarded (nat_enrolled p ..))).bind fun _ _ =>
      (TW.swap _ _ _).bind fun _ _ => .pure' trivial
  · exact .throw' _

theorem raid_mine (e : Errand Tagged) (r z k) : TW Mine (Way.resumeRaid e r z k) := by
  have e₀ : (discard (Account.heard r) >>= fun _ => Way.reserve : Web.Act ℕ Tagged ℕ Unit) =
      Account.heard r >>= fun _ => reserved := bind_map_left ..
  unfold Way.resumeRaid
  refine TW.bind (P := TW.any) (by rw [e₀]; exact .still ((Account.still_heard r).bind fun _ => still_reserved)) fun _ _ => ?_
  obtain ⟨y, msg, kref, ⟨p, rec, new, mv⟩ | ⟨p, z⟩⟩ := e
  · refine (TW.closed _ _ _).bind fun _ _ => ?_
    rcases rec with _ | rec
    · exact .throw' _
    exact (TW.again _ _).bind fun _ _ => TW.get'.bind fun s _ => (TW.ask _).map fun _ _ => mine_opened ..
  · exact (TW.closed _ _ _).bind fun _ _ => TW.get'.bind fun _ _ => (TW.swap _ _ _).bind fun _ _ => .pure' trivial

theorem run_mine {s : Ways ℕ Tagged} (h : s.Mine) (d) {p} (hp : TW Mine p) : Tight (·.2.Mine) (s.run d p) := by
  refine SP.map (hp _) ?_ le_rfl
  rintro ⟨r, _, t⟩ ⟨e, z⟩
  replace h : t.Mine := fun j m => h j (e ▸ m)
  rcases r with _ | y | y | _
  · exact h
  · exact fun j hj => (List.mem_append.1 hj).elim (h j) fun m => by cases List.mem_singleton.1 m; exact z _ rfl
  · exact h
  · exact h

theorem start_mine {s : Ways ℕ Tagged} (h : s.Mine) (tenant c d) {p} (hp : ∀ c w, TW Mine (p c w)) :
    Tight (·.2.Mine) (s.start tenant c d p) := by
  have := tight_of_nat (RG := Loud.Ans) (Nat'.run (nat_web (F := flagged) { c with tenant } s.keys))
  rw [show s.keys.map (Prod.map id flagged.k) = s.keys by simp [flagged]] at this
  refine SP.bind this ?_ le_rfl
  rintro (_ | w) -
  exacts [h, run_mine h d (hp _ w)]

theorem game_tight (q : Raid.Op) : Tight (fun _ => True) (Ways.game q) := ⟨le_rfl, fun _ _ => trivial⟩

theorem answer_mine {s : Ways ℕ Tagged} (h : s.Mine) {e : Errand Tagged} (he : e.Mine) (tenant d src k) :
    Tight (·.2.Mine) (s.answer tenant d e src k) := by
  unfold Ways.answer
  extract_lets rest
  have r (y z) {γ} {f : Out → γ} : Tight (·.2.Mine) (Prod.map f id <$> rest y z) :=
    SP.map (run_mine h d (.ite (own_mine he _ _) (raid_mine _ _ _ _))) (fun _ => id) le_rfl
  split
  · refine (game_tight _).bind (fun o _ => ?_) le_rfl
    split <;> exact r _ _
  · exact (game_tight _).bind (fun o _ => r _ _) le_rfl
  · exact .ite (fun _ => (game_tight _).bind (fun o _ => r _ _) le_rfl) fun _ => r _ _
  all_goals exact r _ _

theorem sized_mine (l) : TW TW.any (Ways.sized l) := .ite (.throw' _) (.pure' trivial)
end

theorem step_mine (tenant q) {s : Ways ℕ Tagged} (h : s.Mine) : Tight (·.2.Mine) (Ways.step shape tenant q s) := by
  have again (p r) : Tight (RG := Loud.Ans) (fun _ => True) (Acts.again p r) := ⟨le_rfl, fun _ _ => trivial⟩
  cases q <;> dsimp only [Ways.step]
  case key =>
    refine (game_tight _).bind ?_ le_rfl
    rintro (_ | ⟨_, _⟩) -
    exacts [h, (again ..).map (fun _ _ => h) le_rfl]
  case load => exact (game_tight _).bind (fun _ _ => (again ..).map (fun _ _ => h) le_rfl) le_rfl
  case corrupt | send => exact (game_tight _).map (fun _ _ => h) le_rfl
  case draw => split; exacts [(game_tight _).map (fun _ _ => h) le_rfl, h]
  case enrol =>
    exact .ite (fun _ => h) fun _ => start_mine h _ _ _ fun c w => (sized_mine _).bind fun _ _ => (TW.still .ready').bind
      fun _ _ => .ite (.none' _) (.ite (.throw' _) (set_mine shape c w _ _ _))
  case check | change =>
    exact .ite (fun _ => h) fun _ => start_mine h _ _ _ fun c w => (sized_mine _).bind fun _ _ => (TW.still .ready').bind
      fun _ _ => test_mine shape c w _ _ _
  case renew c d i =>
    rcases s.renewals[i]?.join with _ | z
    · exact h
    rw [Option.elim_some]
    refine start_mine (s := { s with renewals := s.renewals.set i none }) h _ _ _ fun c w =>
      (TW.still .ready').bind fun _ _ => ?_
    obtain ⟨_, _, k, _ | v⟩ := z
    exacts [set_mine shape c w _ _ _, move_mine shape c w _ _ _]
  case answer d j src k =>
    rcases e : s.jobs[j]?.join with _ | job
    · exact h
    exact .ite (fun _ => h) fun _ => answer_mine (s := { s with jobs := s.jobs.set j none })
      (fun z m => h z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)))
      (h _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))) ..
  case steal =>
    split
    exacts [(game_tight _).map (fun _ _ => h) le_rfl, h]
  case plant => exact h
  case restore i => cases s.past[i]? <;> exact h

theorem step_prices (tenant : Bytes) (q) {w : Ways ℕ Tagged} (h : w.Small) :
    Spa { fin := 1 } (fun _ => 0) (·.2.Small) (Ways.step (SK := ℕ) shape tenant q w) (if q.soft then q.toll else 0) ∧
    Spa serverPrice Loud.weights.theft (·.2.Small) (Ways.step (SK := ℕ) shape tenant q w) (Op.weights.theft q) ∧
    Spa serverPrice (fun _ => 0) (·.2.Small) (Ways.step (SK := ℕ) shape tenant q w) 0 := by
  refine ⟨(costs shape tenant _ (u := 0) ?_ (fun q => if q.soft then q.toll else 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).step q w h,
    (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).step q w h,
    (costs shape tenant _ (u := 0) ?_ (fun _ => 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).step q w h⟩
  all_goals first
    | (constructor <;> simp [Loud.weights, Raid.Op.weights]; done)
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) |
        (simp [Op.runs, Op.soft, Op.toll, Op.weights, serverPrice, Op.price, starts]; done) |
        (simp only [Op.price, starts]; rename_i pw; cases pw <;> simp [Op.runs, Op.weights, Op.soft, serverPrice]; done) |
        (simp only [Op.price, starts]; rename_i pw _; cases pw <;> simp [Op.runs, Op.weights, Op.soft, serverPrice]))
    | simp [Loud.weights, Raid.Op.weights, Op.weights, Op.runs, Op.soft, Op.toll, serverPrice]

noncomputable def castFair (tenant : Bytes) : (cast shape tenant).Fair Op.soft Op.toll Loud.mild where
  I w := w.Small ∧ w.Mine
  init := ⟨⟨nofun, nofun⟩, nofun⟩
  fins q w h := fins_of_spa (step_prices shape tenant q h.1).1
  owns q w h := by
    by_cases e : q.soft
    · have := (step_prices shape tenant q h.1).2.1
      rw [show Op.weights.theft q = 0 by cases q <;> first | rfl | cases e] at this
      refine owns_of_tight (fun x z _ => ?_) this (step_mine shape tenant q h.2)
      rcases x with x | _ | _
      · cases x <;> trivial
      all_goals trivial
    · exact owns_of_tight (fun _ _ z => absurd z e) (step_prices shape tenant q h.1).2.2 (step_mine shape tenant q h.2)

theorem helped_bounds {Leak} {M : Model Bytes H} (hard) (tenant) {A : Adv M Leak Op Op.Ans α} {b} (h : Op.weights.Bounds A b) :
    Loud.weights.Bounds ((cast shape tenant).helped hard Op.soft Op.toll junkLoud A) (b.aided 2 8) := by
  refine ⟨(castFair shape tenant).helped h.hash ((Cost.smul 2 h.own).mono_weight ?_),
    (costs shape tenant {} (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).helped (by simp [Loud.weights, Raid.Op.weights, junkLoud, Raid.junkOp]) h.keys,
    (costs shape tenant {} (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).helped (by simp [Loud.weights, Raid.Op.weights, junkLoud, Raid.junkOp]) h.thefts,
    (costs shape tenant {} (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).helped (by simp [Loud.weights, Raid.Op.weights, junkLoud, Raid.junkOp]) h.own,
    (costs shape tenant { block := 1, load := 1, start := 1 } (u := 1) ?_ (fun _ => 8) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).helped
      (by simp [Loud.weights, junkLoud]) ((Cost.smul 8 h.calls).mono_weight ?_), h.pos⟩
  · rintro (_ | q | _) <;> first | exact Nat.zero_le _ | (cases q <;> simp [Op.toll, Op.weights, Op.runs])
  rotate_right
  · rintro (_ | _ | _) <;> simp [Op.weights]
  all_goals first
    | (constructor <;> simp [Loud.weights, Raid.Op.weights]; done)
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) |
        (simp [Op.runs, Op.soft, Op.toll, Op.weights, serverPrice, Op.price, starts]; done) |
        (simp only [Op.price, starts]; rename_i pw; cases pw <;> simp [Op.runs, Op.weights, Op.soft, serverPrice]; done) |
        (simp only [Op.price, starts]; rename_i pw _; cases pw <;> simp [Op.runs, Op.weights, Op.soft, serverPrice]))
    | simp [Loud.weights, Raid.Op.weights, Op.weights, Op.runs, Op.soft, Op.toll, serverPrice]

end Yard
end Sylvanite.Pw
