import Sylvanite.Proof.Math.Passwords.LimitKit
import Sylvanite.Spec.Passwords.LimitRaid
import Sylvanite.Spec.Passwords.RaidClaims
/-! With the ledgers, the hardening games refuse a bounded number of responses. -/
namespace Sylvanite.Pw
open Final Limit Sylvanite.Comp
set_option linter.unusedSectionVars false
variable {K St SK α β : Type}

/-- No response is read, and `P` holds of the result. -/
def Deaf (P : α → Prop) : Hon K St SK α → Prop
  | .pure a => P a
  | .query q k => (∀ r, missed q r = 0) ∧ ∀ r, Deaf P (k r)
  | .sample _ k => ∀ b, Deaf P (k b)
structure DeafE (P : α → Prop) (p : Party K St SK α) : Prop where
  run : Deaf (fun o => ∀ a, o = .ok a → P a) p.run
abbrev Mute (p : Party K St SK α) : Prop := DeafE (fun _ => True) p

namespace Deaf
variable {P P' : α → Prop} {Q : β → Prop} {c : Hon K St SK α}
theorem bind {f : α → Hon K St SK β} (h : Deaf P c) (hf : ∀ a, P a → Deaf Q (f a)) : Deaf Q (c >>= f) := by
  induction c with
  | pure a => exact hf a h
  | query q k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
  | sample p k ih => exact fun b => ih b (h b)
theorem map {f : α → β} (h : Deaf P c) (hf : ∀ a, P a → Q (f a)) : Deaf Q (f <$> c) := h.bind fun a x => hf a x
theorem mono (h : Deaf P c) (hf : ∀ a, P a → P' a) : Deaf P' c := by simpa using h.map (f := id) hf
theorem ask (q : Call K St SK) (h : ∀ r, missed q r = 0 := by intro; rfl) :
    Deaf (fun _ => True) (Comp.ask (R := Call.Ans) q) := ⟨h, fun _ => trivial⟩
theorem spends (h : Deaf P c) (m) : c.Spends missed (fun a m' => m' = m ∧ P a) m := by
  induction c with
  | pure a => exact ⟨rfl, h⟩
  | query q k ih => exact fun r => by rw [h.1 r]; exact ⟨Nat.zero_le _, ih r (h.2 r)⟩
  | sample p k ih => exact fun b => ih b (h b)
theorem logged {c : Hon K St (Key SK) α} (h : Deaf P c) (l) : Deaf (fun _ => True) (c.sim logged l) := by
  induction c generalizing l with
  | pure a => trivial
  | sample p k ih => exact fun b => ih b (h b) _
  | query q k ih =>
    rcases q with _ | _ | _ | _ | _ | _ | _ | _ | _
    case finalize => exact nomatch h.1 none
    all_goals exact ⟨fun _ => rfl, fun r => ih _ (h.2 _) _⟩
end Deaf

namespace DeafE
variable {P P' : α → Prop} {Q : β → Prop} {p : Party K St SK α}
theorem pure {a} (h : P a) : DeafE P (Pure.pure a : Party K St SK α) := ⟨by rintro _ ⟨⟩; exact h⟩
theorem throw (e) : DeafE P (throw e : Party K St SK α) := ⟨by rintro _ ⟨⟩⟩
theorem bind {f : α → Party K St SK β} (h : DeafE P p) (hf : ∀ a, P a → DeafE Q (f a)) : DeafE Q (p >>= f) :=
  ⟨Deaf.bind h.run fun o x => by cases o; exacts [(throw _).run, (hf _ (x _ rfl)).run]⟩
theorem seq {f : α → Party K St SK β} (h : Mute p) (hf : ∀ a, DeafE Q (f a)) : DeafE Q (p >>= f) := h.bind fun a _ => hf a
theorem map {f : α → β} (h : DeafE P p) (hf : ∀ a, P a → Q (f a)) : DeafE Q (f <$> p) := by
  rw [← bind_pure_comp]; exact h.bind fun a x => .pure (hf a x)
theorem mute (h : DeafE P p) : Mute p := ⟨h.run.mono fun _ _ _ _ => trivial⟩
theorem lift (e : Except Err α) : DeafE (e = .ok ·) (lift e : Party K St SK α) := ⟨fun _ h => h⟩
theorem need (e) (o : Option α) : DeafE (o = some ·) (need e o : Party K St SK α) := by
  cases o; exacts [throw _, pure rfl]
theorem check (e b) : Mute (check e b : Party K St SK _) := by cases b; exacts [throw _, pure trivial]
theorem call (q : Call K St SK) (h : ∀ r, missed q r = 0 := by intro; rfl) : Mute (call q) := ⟨h, fun _ _ _ => trivial⟩
theorem hash (n l f) : Mute (hash n l f : Party K St SK _) := (call _).map fun _ _ => trivial
theorem mapM {ι} {f : ι → Party K St SK α} (l : List ι) (h : ∀ i, Mute (f i)) : Mute (l.mapM f) := by
  induction l with
  | nil => exact pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).seq fun _ => ih.seq fun _ => pure trivial
theorem mask (l f d) : Mute (mask l f d : Party K St SK _) := (mapM _ fun _ => hash ..).seq fun _ => pure trivial
theorem once (h : DeafE P p) : Once p := fun _ => (h.run.spends _).mono fun _ _ e => by omega

theorem answers (seen tag) (ws : List (SK × Bytes × Bytes × ℕ)) : Mute (answers seen tag ws : Party K St SK _) := by
  induction ws with
  | nil => exact pure trivial
  | cons w ws ih =>
    unfold Pw.answers
    split
    · exact ih.map fun _ _ => trivial
    refine (call _).seq ?_
    rintro (_ | r)
    · exact pure trivial
    dsimp only; split
    exacts [pure trivial, ih.map fun _ _ => trivial]

theorem spend (r n t f k c q) : Mute (spend r n t f k c q : Party K St SK _) :=
  (hash ..).seq fun _ => (lift _).mute.seq fun _ => (check ..).seq fun _ => pure trivial

theorem serve (shape keys seen rates tenant msg now full q) :
    Mute (Harden.serve shape keys seen rates tenant msg now full q : Party K St SK _) := by
  refine (lift _).mute.seq fun _ => (lift _).mute.seq fun _ => ?_
  refine (mapM _ fun _ => (need ..).mute.seq fun _ => (need ..).mute.seq fun _ => (check ..).seq fun _ =>
    (hash ..).seq fun _ => pure trivial).seq fun _ => ?_
  dsimp only
  split
  on_goal 1 => refine ((spend ..).map fun _ _ => trivial).seq fun _ => ?_
  all_goals
    refine (answers ..).seq fun _ => ?_
    split
    exacts [(pure trivial).seq fun _ => pure trivial, (spend ..).seq fun _ => pure trivial]

/-- The reference in a message. -/
abbrev Names (m : Bytes) (p : Harden.Waiting St) : Prop :=
  p.record.handle.length = 32 → (m.drop 33).take (m.getD 32 0).toNat = p.record.kref

theorem start (shape) (w : Harden.Web K) (a x r n) :
    DeafE (fun o => Names o.1 o.2) (Harden.start shape w a x r n : Party K St SK _) :=
  (need ..).mute.seq fun _ => (lift _).mute.seq fun _ => (lift _).bind fun k e =>
    (mapM _ fun _ => (need ..).mute.seq fun _ => (call _).seq fun _ => (need ..).mute.seq fun _ => (check ..).seq fun _ =>
      pure trivial).seq fun _ => pure fun l => by
    dsimp only at l ⊢
    simp only [put8] at e
    split at e <;> cases e
    rename_i h
    have : (BitVec.ofNat 8 r.kref.length).toNat = r.kref.length := Nat.mod_eq_of_lt h
    simp [List.drop_append, l, List.drop_eq_nil_of_le, Nat.mod_eq_of_lt h]

variable (shape) (w : Harden.Web K)
theorem enrolment (k) : Mute (enrolment shape k : Party K St SK _) := (need ..).mute.seq fun _ => pure trivial
theorem enrol (a pw x) : DeafE (fun o => Names o.1 o.2.1) (Harden.enrol shape w a pw (some x) : Party K St SK _) :=
  (pure trivial).seq fun _ => (call _).seq fun _ => (enrolment ..).seq fun _ => (hash ..).seq fun _ =>
    (start ..).bind fun _ h => pure h
theorem rekey (o) : DeafE (fun o => Names o.1 o.2.1) (Harden.rekey shape w o : Party K St SK _) :=
  (enrolment ..).seq fun _ => (need ..).mute.seq fun _ => (start ..).bind fun _ h => pure h
theorem verify (a pw x) : DeafE (fun o => Names o.1 o.2.1) (Harden.verify shape w a pw x : Party K St SK _) :=
  (hash ..).seq fun _ => DeafE.seq (by cases x; exacts [pure trivial, (lift _).mute]) fun _ => (hash ..).seq fun _ =>
    (start ..).bind fun _ h => pure h
theorem web (c : Harden.Cfg) (keys) : Mute (c.web keys : Party K St SK _) :=
  (check ..).seq fun _ => (need ..).mute.seq fun _ => pure trivial
end DeafE

theorem once_rw (p : Harden.Waiting St) (b) : Once (p.rw b : Party K St SK _) :=
  Once.bind (once_agree _ _) fun _ => ((DeafE.hash ..).seq fun _ => (DeafE.call _).seq fun _ => DeafE.hash ..).once
theorem once_enrolled (p : Harden.Waiting St) (x b) : Once (Harden.enrolled p x b : Party K St SK _) :=
  Once.bind (once_rw _ _) fun _ => (DeafE.seq ((DeafE.call (.rand 32)).seq fun _ => (DeafE.mask ..).seq fun _ =>
    (DeafE.hash ..).seq fun _ => .pure trivial) fun _ => (DeafE.lift _).mute).once
theorem once_verified (p : Harden.Waiting St) (x b) : Once (Harden.verified p x b : Party K St SK _) :=
  Once.bind (once_rw _ _) fun _ => (DeafE.seq ((DeafE.check ..).seq fun _ => (DeafE.hash ..).seq fun _ =>
    (DeafE.check ..).seq fun _ => DeafE.mask ..) fun _ => .pure (P := fun _ => True) trivial).once

theorem bad_map (f : α → β) (o : Except Err α) : bad (o.map f) = bad o := by rcases o with (_|_|_|_|_|_|_|_) | _ <;> rfl

/-- One guarded step keeps the bound. -/
theorem spends_guarded {r : Rate} {t₀ t₁ u m} (W : Window (r, r) t₀ t₁) {L : Fin u → Limit.Ledger} {l L'} {now : Set.Icc t₀ t₁}
    (h : reserve r now (L l) 0 = .ok L') (hm : rooms r t₀ t₁ 1 L ≤ m) {c : Hon K St SK α} {b : α → Bool}
    (hc : ∀ m, c.Spends missed (fun o m' => m + 1 ≤ m' + (b o).toNat) (m + 1)) :
    c.Spends missed (fun o m' => rooms r t₀ t₁ 1 (Function.update L l (settle r L' 0 (b o))) ≤ m' ∧
      (b o = false → rooms r t₀ t₁ 1 L ≤ m')) m := by
  have x := fun b => settle_room W now.2.1 now.2.2 h b
  have y := fun b => rooms_update (L := L) one_pos (x b).2.1 (x b).2.2
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := (x true).1; have := (y true).2; omega⟩
  exact (hc k).mono fun o _ e => ⟨by have := (y (b o)).1; omega, fun z => by simp [z] at e; omega⟩

variable (shape : Bytes → Option Shape) {r : Rate} (u : ℕ) {t₀ t₁ : ℕ}

namespace Raid
variable [Channel] (rates : Rate × Rate)

def Kind.sets : Kind → Bool | .set _ => true | _ => false
/-- What the front knows of the state. -/
def Site.seen (s : Site K St SK) : Seen :=
  ⟨s.jobs.map (·.map fun j => (j.tenant, j.msg, j.kind.sets)), s.made.map (·.tenant), s.secrets.map (·.1), s.corrupt.map (·.1)⟩
def Site.Named (s : Site K St SK) : Prop := ∀ j, some j ∈ s.jobs → DeafE.Names j.msg j.p

def Op.last : Op → Bool | .deliver .. | .reply .. => true | _ => false

theorem send_calm (s : Site K St SK) (t m n) : Deaf (fun o => o.2.seen = s.seen ∧ o.2.jobs = s.jobs) (s.send shape rates t m n) :=
  ((DeafE.serve ..).run.logged _).bind fun ⟨r, _⟩ _ => by cases r <;> exact ⟨rfl, rfl⟩

theorem begin_calm (s : Site K St SK) (c x) {f} (hf : ∀ w, DeafE (fun o => DeafE.Names o.1 o.2.1 ∧ o.2.2.sets = x) (f w)) :
    Deaf (fun o => o.2.seen = s.seen.begin c.tenant x o.1 ∧ (s.Named → o.2.Named)) (s.begin c f) := by
  refine ((DeafE.web c _).seq hf).run.bind ?_
  rintro (e | ⟨m, p, k⟩) h
  · exact ⟨by simp [Site.seen, Seen.begin, Except.toOption], fun n j hj => n j (by simpa using hj)⟩
  · obtain ⟨a, rfl⟩ := h _ rfl
    refine ⟨by simp [Site.seen, Seen.begin, Except.toOption], fun n j hj => ?_⟩
    simp only [List.mem_append, List.mem_singleton, Option.some.injEq] at hj
    rcases hj with hj | rfl
    exacts [n j hj, a]

theorem step_calm (b q) (hq : Op.last q = false) (s : Site K St SK) :
    Deaf (fun o => o.2.seen = s.seen.note q o.1 ∧ (s.Named → o.2.Named)) (Site.step shape rates b q s) := by
  cases q <;> simp only [Site.step] <;> try cases hq
  · refine (Deaf.ask _).bind ?_
    rintro (_ | k) -
    · exact ⟨by simp [Seen.note], id⟩
    · exact (Deaf.ask _).bind fun _ _ => ⟨by simp [Seen.note, Site.seen], id⟩
  · exact (Deaf.ask _).map fun _ _ => ⟨rfl, id⟩
  · rename_i i
    rcases e : s.secrets[i]? with _ | k
    · exact ⟨by simp [Seen.note, Site.seen, e], id⟩
    · exact (Deaf.ask _).map fun _ _ => ⟨by simp [Seen.note, Site.seen, e], id⟩
  · split
    exacts [⟨rfl, id⟩, fun _ => ⟨rfl, id⟩]
  · exact (send_calm ..).mono fun _ h => ⟨h.1, fun n j hj => n j (h.2 ▸ hj)⟩
  · exact begin_calm _ _ _ fun w => (DeafE.check ..).seq fun _ => (DeafE.need ..).mute.seq fun _ =>
      (DeafE.enrol ..).map fun _ h => ⟨h, rfl⟩
  · exact begin_calm _ _ _ fun w => (DeafE.need ..).mute.seq fun _ => (DeafE.verify ..).map fun _ h => ⟨h, rfl⟩
  · exact begin_calm _ _ _ fun w => (DeafE.need ..).mute.seq fun _ => (DeafE.rekey ..).map fun _ h => ⟨h, rfl⟩
  · rename_i c i g
    rcases e : s.made[i]? with _ | m
    · exact ⟨by simp [Seen.note, Site.seen, e], id⟩
    · refine (begin_calm s { c with tenant := m.tenant } false fun w => (DeafE.need ..).mute.seq fun _ =>
        (DeafE.verify ..).map fun _ h => ⟨h, rfl⟩).mono fun o h => ⟨h.1.trans ?_, h.2⟩
      simp [Seen.note, Site.seen, e]
  · rename_i i
    rcases s.made[i]? with _ | m <;> exact ⟨rfl, id⟩

variable (W : Window (r, r) t₀ t₁)
variable {Leak : Type} {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes)
/-! Facts for the tie to the code. -/

/-- `raid` and `failing` in one form. -/
noncomputable def raidD {α} (b drift : Bool) (win : ∀ {K St SK}, α → Site K St SK → Prop) : Game Op Op.Ans α :=
  { raid shape rates b win with
    step := fun q s => (fun o => (o.1, { o.2 with failed := o.2.failed || (drift && o.2.drifts false q s) })) <$>
      Site.step shape rates b q s }
theorem raidD_false {α} (b) (win : ∀ {K St SK}, α → Site K St SK → Prop) :
    raidD shape rates b false win = raid shape rates b win := by
  simp only [raidD, raid, Bool.false_and, Bool.or_false]
  congr; funext _ _ _ q s; exact id_map _
theorem drifts_last {q} (hq : Op.last q) {s old : Site K St SK} (e : s.opened = old.opened) : s.drifts false q old = false := by
  cases q <;> first | (cases hq; done) | simp [Site.drifts, Site.given, e]
theorem seen_job (s : Site K St SK) (j : ℕ) :
    s.seen.jobs[j]?.join = s.jobs[j]?.join.map fun j => (j.tenant, j.msg, j.kind.sets) := by
  simp only [Site.seen, List.getElem?_map]; rcases s.jobs[j]? with _ | _ | _ <;> rfl
theorem send_calm' (s : Site K St SK) (t m n) :
    Deaf (fun o => o.2.seen = s.seen ∧ o.2.jobs = s.jobs ∧ o.2.opened = s.opened) (s.send shape rates t m n) :=
  ((DeafE.serve ..).run.logged _).bind fun ⟨r, _⟩ _ => by cases r <;> exact ⟨rfl, rfl, rfl⟩
theorem seen_lets {s : Site K St SK} {j} (n : s.Named) (hj : some j ∈ s.jobs) (l : j.p.record.handle.length = 32) :
    s.seen.lets shape j.msg = decide (s.holds j.p.record.kref ∨ (shape j.p.record.kref).any Channel.lets) := by
  simp only [Seen.lets, n j hj l, Site.holds, decide_eq_true_eq]; rfl
theorem finish_form (s : Site K St SK) {i j} (h : s.jobs[i]?.join = some j) (resp x) : ∃ β, ∃ (p : Hon K St SK β) (f : β → _),
    (s.close i).finish j resp x = f <$> p ∧ ∀ a, (f a).2.seen = s.seen.finish i (f a).1 ∧ (s.Named → (f a).2.Named) := by
  have e := seen_job s i
  rw [h] at e
  have n : s.Named → (s.close i).Named := fun n x hx => n x ((List.mem_or_eq_of_mem_set hx).resolve_right (by simp))
  obtain ⟨_, _, p, _ | _ | _⟩ := j <;> refine ⟨_, _, _, rfl, fun a => ⟨?_, n⟩⟩ <;> rw [Seen.finish, e] <;>
    cases a <;> simp [Site.seen, Site.close, Kind.sets, List.map_set, Except.map, Except.isOk, Except.toBool, Except.toOption,
      Option.filter]
end Raid

namespace Harden
def Shop.open (s : Shop K St) : List Bool := s.jobs.map Option.isSome

theorem begin_calm (s : Shop K St) (c) {f : Web K → Party K St SK _} (hf : ∀ w, Mute (f w)) :
    Deaf (fun o => o.2.open = s.open ++ [o.1.isOk]) (s.begin c f) :=
  ((DeafE.web c _).seq hf).run.map fun o _ => by cases o <;> simp [Shop.open, Except.toOption, Except.map, Except.isOk, Except.toBool]

theorem enrol_calm (s : Shop K St) (c a p x) :
    Deaf (fun o => o.2.open = s.open ++ [o.1.isOk]) (Shop.step (SK := SK) shape (.enrol c a p x) s) :=
  begin_calm _ _ fun _ => (DeafE.check ..).seq fun _ => (DeafE.enrol ..).mute.seq fun _ => .pure trivial
theorem verify_calm (s : Shop K St) (c a p x) :
    Deaf (fun o => o.2.open = s.open ++ [o.1.isOk]) (Shop.step (SK := SK) shape (.verify c a p x) s) :=
  begin_calm _ _ fun _ => (DeafE.verify ..).mute.seq fun _ => .pure trivial
theorem rekey_calm (s : Shop K St) (c i) :
    Deaf (fun o => o.2.open = s.open ++ [o.1.isOk]) (Shop.step (SK := SK) shape (.rekey c i) s) :=
  begin_calm _ _ fun _ => (DeafE.need ..).mute.seq fun _ => (DeafE.rekey ..).mute.seq fun _ => .pure trivial

theorem rogueFront_light : (rogueFront r u t₀ t₁).Light Rogue.weights (Rogue.weights.timed u t₀ t₁) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨q, l, now⟩ ⟨w, L⟩
  cases q <;> simp only [rogueFront] <;> (try split) <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first | exact .pure .. | exact ((Cost.ask _).map _).mono (by simp [Rogue.weights, Weights.timed])

def rogue_sparing (W : Window (r, r) t₀ t₁) (win : ∀ {K St}, Shop K St → Bool) :
    ((rogue shape win).through (rogueFront r u t₀ t₁)).Sparing (u * 1 * allowance (r, r) t₀ t₁) where
  J m s := rooms r t₀ t₁ 1 s.1.2 ≤ m
  init := (rooms_init ..).le
  tick _ _ _ e := e
  step := by
    rintro ⟨q, l, now⟩ m ⟨⟨w, L⟩, s⟩ e
    refine Spends.map (Φ := fun o m' => rooms r t₀ t₁ 1 o.1.2.2 ≤ m') ?_ fun _ _ => id
    cases q <;> simp only [rogueFront]
    case finish j resp =>
      split
      · exact e
      · exact e
      rename_i hr
      rw [sim_map, sim_ask]
      refine (spends_guarded W hr e (b := fun o : Except Err Bytes × _ => bad o.1) fun k => ?_).map fun _ _ y => y.1
      simp only [rogue, Shop.step]
      split
      · exact Nat.le_add_right ..
      · exact (once_enrolled _ _ _ k).map fun _ _ => id
      · exact (once_verified _ _ _ k).map fun o _ h => by rcases o with (_|_|_|_|_|_|_|_) | _ <;> exact h
    all_goals rw [sim_map, sim_ask]
    · exact (((Deaf.ask _).map (Q := fun _ => True) fun _ _ => trivial).spends m).map fun _ _ y => y.1 ▸ e
    · exact ((enrol_calm ..).spends m).map fun _ _ y => y.1 ▸ e
    · exact ((verify_calm ..).spends m).map fun _ _ y => y.1 ▸ e
    · exact ((rekey_calm ..).spends m).map fun _ _ y => y.1 ▸ e

variable {Leak : Type} {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes)
theorem rogueFront_bounds {α b} {A : Adv M Leak _ _ α} (h : (Rogue.weights.timed u t₀ t₁).Bounds A b) :
    Rogue.weights.Bounds ((rogueFront r u t₀ t₁).adv A) b := (Front.bounds (rogueFront_light u) h).1
end Harden
end Sylvanite.Pw
