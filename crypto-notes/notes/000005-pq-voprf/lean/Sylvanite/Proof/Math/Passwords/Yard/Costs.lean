import Sylvanite.Spec.Math.Passwords.Yard.Defs
import Sylvanite.Proof.Math.Passwords.WebRaid.HallDefs
import Sylvanite.Proof.Math.Passwords.AccountSteps
/-! The costs of the layer that plays the machine. -/
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Sylvanite.Comp
variable [Raid.Channel] {K St SK α β : Type} (shape : Bytes → Option Shape) {a : Price} {x : Loud → ℕ} {m n : ℕ}

omit [Raid.Channel] in
theorem faulty_cost {P : α → Prop} {c : Hon K St SK α} (h : Sp a P c n) (f) :
    Sp a (fun o => ∀ v, o.1 = some v → P v) (faulty c f) n := by
  induction c generalizing n f with
  | pure v => rintro _ ⟨⟩; exact h
  | sample p k ih => exact fun r e => ih r (h r e) f
  | query q k ih =>
    have this (f) : Sp a (fun o => ∀ v, o.1 = some v → P v) (.query q fun r => faulty (k r) f) n :=
      ⟨h.1, fun r e => ih r (h.2 r e) f⟩
    rcases q with _ | _ | _ | _
    case rand => simp only [faulty]; split; exacts [nofun, this _]
    case hard => simp only [faulty]; split; exacts [nofun, this _]
    all_goals exact this _

def SpA (a : Price) (P : α → Prop) (p : Web.Act K St SK α) (n : ℕ) : Prop :=
  ∀ d, Sp a (fun o => ∀ v, o.1 = .ok v → P v) (p.run d) n

omit [Raid.Channel] in
theorem SpA.still {y : ∀ K St SK, Web.Act K St SK α} (h : Deskly y) : SpA a (fun _ => True) (y K St SK) 0 := fun d => by
  obtain ⟨g, h⟩ := h; rw [h]; exact fun _ _ => trivial
omit [Raid.Channel] in
theorem SpA.party {P : α → Prop} {c : Party K St SK α} (h : SpP a P c n) : SpA a P (party c) n := fun d =>
  (faulty_cost h.run d.faults).map (by
    rintro ⟨_ | _ | _, _⟩ e v ⟨⟩
    exact e _ rfl) le_rfl
omit [Raid.Channel] in
theorem SpA.guarded {P : α → Prop} {c : Party K St SK α} (h : SpP a P c n) : SpA a P (guarded c) n := fun d => by
  obtain ⟨g, e⟩ := still_reserved
  rw [guarded_split, act_bind, e, pure_bind]
  split
  swap; · exact nofun
  rw [act_bind, act_lift]
  refine SP.bind (m := n) (SP.map (T := fun o => ∃ r, o.1 = .ok r ∧ ∀ v, r = .ok v → P v) (SpA.party h _)
    (fun _ e => ⟨_, rfl, e⟩) le_rfl) ?_ le_rfl
  rintro ⟨_, ⟨_, _, _ | ⟨_ | _, _⟩, _⟩⟩ ⟨r, rfl, e⟩ <;> unfold settled <;>
    rcases r with (_ | (_|_|_|_|_|_|_|_)) | _ <;> exact e

omit [Raid.Channel] in
theorem SpA.heard {P : α → Prop} (r) {f : Bytes → Web.Act K St SK α} (h : ∀ y, SpA a P (f y) n) :
    SpA a P (Account.heard r >>= f) n := fun d => by
  obtain ⟨g, e⟩ := Account.still_heard r
  rw [act_bind, e, pure_bind]
  split
  exacts [h _ _, nofun]

/-- The calls that wait stay as they are. -/
def SpW (a : Price) (x : Loud → ℕ) (P : α → Prop) (p : Way K St SK α) (n : ℕ) : Prop :=
  ∀ s, Spa a x (fun o => (o.2.2.jobs, o.2.2.renewals) = (s.2.jobs, s.2.renewals) ∧ ∀ v, o.1 = .ok v → P v) (p.run s) n

namespace SpW
variable {P P' : α → Prop} {T : β → Prop} {p : Way K St SK α}
omit [Raid.Channel]
theorem mono (h : SpW a x P p n) (hP : ∀ v, P v → P' v) (le : n ≤ m := by omega) : SpW a x P' p m :=
  fun s => (h s).mono (fun _ e => ⟨e.1, fun v z => hP v (e.2 v z)⟩) le
theorem bind {f : α → Way K St SK β} (h : SpW a x P p m) (hf : ∀ v, P v → SpW a x T (f v) (n - m))
    (le : m ≤ n := by omega) : SpW a x T (p >>= f) n := fun s => by
  refine SP.bind (h s) ?_ le
  rintro ⟨_ | v, t⟩ e
  · exact ⟨e.1, nofun⟩
  · exact (hf v (e.2 v rfl) t).mono (fun _ z => ⟨z.1.trans e.1, z.2⟩) le_rfl
theorem zb {f : α → Way K St SK β} (h : SpW a x P p 0) (hf : ∀ v, P v → SpW a x T (f v) n) : SpW a x T (p >>= f) n :=
  h.bind hf
theorem mk (r : Except Why α) : SpW (K := K) (St := St) (SK := SK) a x (r = .ok ·) (ExceptT.mk (pure r)) n :=
  fun _ => ⟨rfl, fun _ e => e⟩
theorem pure' {v : α} (h : P v) : SpW (K := K) (St := St) (SK := SK) a x P (pure v) n :=
  fun _ => ⟨rfl, by rintro _ ⟨⟩; exact h⟩
theorem throw' (e) : SpW (K := K) (St := St) (SK := SK) a x P (throw e) n := fun _ => ⟨rfl, nofun⟩
theorem map {f : α → β} (h : SpW a x P p m) (hf : ∀ v, P v → T (f v)) (le : m ≤ n := by omega) :
    SpW a x T (f <$> p) n := by
  rw [map_eq_pure_bind]; exact h.bind (fun v e => pure' (hf v e)) le
theorem lift (h : SpW a x P p n) : SpW a x (fun _ => True) (ExceptT.lift p.run : Way K St SK _) n :=
  fun s => SP.map (h s) (fun _ e => ⟨e.1, fun _ _ => trivial⟩) le_rfl
theorem ite {c : Prop} [Decidable c] {q : Way K St SK α} (h : SpW a x P p n) (h' : SpW a x P q n) :
    SpW a x P (if c then p else q) n := by split_ifs; exacts [h, h']
theorem own {q : Web.Act K St SK α} (h : SpA a P q n) : SpW a x P (Way.own q) n :=
  fun s => SP.map (Spa.own (h s.1)) (fun _ e => ⟨rfl, e⟩) le_rfl
theorem still {y : ∀ K St SK, Web.Act K St SK α} (h : Deskly y) : SpW a x (fun _ => True) (Way.own (y K St SK)) 0 :=
  own (.still h)
theorem ask (q) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Way.ask q) (x q) :=
  fun _ => SP.map (Spa.game a x q) (fun _ _ => ⟨rfl, fun _ _ => trivial⟩) le_rfl
theorem luck : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) Way.luck 0 := fun _ => ⟨rfl, fun _ _ => trivial⟩
theorem get' : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) get 0 := fun _ => ⟨rfl, fun _ _ => trivial⟩
theorem opens (q h) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Way.opens q h) (x q) :=
  (ask q).bind (fun _ _ => bind (m := 0) (P := fun _ => True) (fun _ => ⟨rfl, fun _ _ => trivial⟩) fun _ _ =>
    (mk (n := 0) _).map fun _ _ => trivial) le_rfl
theorem lucks (l : List Unit) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (l.mapM fun _ => Way.luck) 0 := by
  induction l with
  | nil => exact pure' trivial
  | cons _ l ih => rw [List.mapM_cons]; exact luck.zb fun _ _ => ih.zb fun _ _ => pure' trivial
theorem discard' (h : SpW a x P p n) : SpW a x (fun _ => True) (discard p) n := h.map (fun _ _ => trivial) le_rfl
theorem closed (r k z) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Way.closed r k z) 0 := by
  have back := (still (a := a) (x := x) (K := K) (St := St) (SK := SK)
    (Deskly.read'.bind fun x => Deskly.get'.bind fun d => Deskly.write' (x - d.rate.every))).lift.discard'
  have fin (y : Except Why Unit) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True)
      (ExceptT.mk (pure y) >>= fun _ => ExceptT.mk (pure (r.mapError some))) 0 :=
    (mk y).zb fun _ _ => (mk (n := 0) _).mono fun _ _ => trivial
  have rest (b : Bool) := (ite (c := b = true) (pure' (v := ()) trivial)
    (lucks (a := a) (x := x) (K := K) (St := St) (SK := SK) (List.replicate k ())).discard').lift.zb fun y _ =>
      ite (c := b = true) (fin y)
        (back.zb fun _ _ => fin y)
  unfold Way.closed
  exact ite (zb (P := fun _ => True) (fun _ => ⟨by cases z <;> rfl, fun _ _ => trivial⟩) fun _ _ => rest _) (rest _)
theorem again (c z) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Way.still c z) 0 :=
  get'.zb fun _ _ => ite ((throw' (P := fun _ => False) (n := 0) _).zb nofun) (ite (throw' _) (pure' trivial))
theorem swap (y c z) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Way.swap y c z) 0 := fun s => by
  obtain ⟨⟨_, _, _, _, w, _⟩, _⟩ := s
  cases w <;> cases c <;> exact ⟨rfl, fun _ _ => trivial⟩
end SpW

def Errand.Small (e : Errand St) : Prop := match e.task with
  | .check (.inl p) .. => p.states.length ≤ 2
  | .set (.inl p) r => p.states.length ≤ 2 ∧ r.secret.length ≤ 32
  | _ => True
def Small : Way.Next St → Prop | .send e => e.Small | .passed n => n.2.2.1.length ≤ 32 ∧ ∀ o, n.2.2.2 = some (.inl o) → o.secret.length ≤ 32 | .done _ => True

omit [Raid.Channel] in
theorem small_opened (y new) {k : Bytes} (h : k.length ≤ 32) {v} (h' : ∀ o, v = some (.inl o) → o.secret.length ≤ 32) :
    Small (Way.opened y new k v : Way.Next St) := by
  cases new; exacts [trivial, ⟨h, h'⟩]

/-- The price of a first step with this password, and of each call. -/
def starts (a : Price) (pw : Option Bytes) : ℕ := pw.elim a.rand fun _ => a.rand * 2 + a.block * 2 + a.start * 2
def Op.price (a : Price) : Op → ℕ
  | .enrol _ _ _ pw | .check _ _ _ pw | .change _ _ _ pw _ => starts a pw
  | .renew .. => starts a (some [])
  | _ => a.fin * 2 + a.block * 4 + a.hard + a.rand

/-- Calls that begin or end weigh at most `u`, and looks nothing. -/
structure Weighs (x : Loud → ℕ) (u : ℕ) : Prop where
  enrol : ∀ c a k k', x (.call (.enrol c a k k')) ≤ u
  rekey : ∀ c i, x (.call (.rekey c i)) ≤ u
  verify : ∀ c a r, x (.call (.verify c a r)) ≤ u
  again : ∀ c i g, x (.call (.again c i g)) ≤ u
  look : ∀ k, x (.look k) = 0
  deliver : ∀ j n, x (.call (.deliver j n)) ≤ u
  send : ∀ t m n, x (.call (.send t m n)) ≤ u
  reply : ∀ j r, x (.call (.reply j r)) ≤ u

omit [Raid.Channel] in
theorem enrol_cost' (w : Web K) (y pw) {k : Option Bytes} (hk : ∀ z ∈ k, z.length ≤ 32) :
    SpP a (fun o => o.2.1.states.length ≤ 2 ∧ o.2.2.length ≤ 32) (enrol shape w y pw k : Party K St SK _) ((a.rand * 2 + a.block * 2 + a.start * 2)) := by
  cases k with
  | some z => exact (enrol_cost shape ..).mono fun _ e => ⟨e.1, e.2 ▸ hk z rfl⟩
  | none =>
    exact SpP.bind (SpP.rand 32) fun z e => SpP.mono (enrol_cost shape w y pw (s := z)) fun _ e' => ⟨e'.1, e'.2 ▸ e.le⟩

section
variable {u : ℕ} (W : Weighs x u) (c : Cfg) (w : Web K)
include W
omit [Raid.Channel]

theorem set_cost (y pw) {k : Option Bytes} (hk : ∀ z ∈ k, z.length ≤ 32) :
    SpW a x Small (Way.set shape c w y pw k : Way K St SK _) (starts a pw + u) := by
  cases pw <;> simp only [starts, Option.elim]
  rotate_left
  · exact (SpW.own (.party (enrol_cost' shape w _ _ hk))).map fun _ e => e
  · refine SpW.bind (m := a.rand) (P := fun _ => True) ?_ fun z _ => SpW.luck.zb fun _ _ =>
      (SpW.opens _ _).bind (fun _ _ => .pure' trivial) (by have := W.enrol c y z z; omega)
    cases k
    exacts [(SpW.own (.party (SpP.rand 32))).mono fun _ _ => trivial, .pure' trivial]

theorem move_cost (y k) {v} (h : ∀ o, v = .inl o → o.secret.length ≤ 32) :
    SpW a x Small (Way.move shape c w y k v : Way K St SK _) (starts a (some []) + u) := by
  simp only [starts, Option.elim]
  rcases v with o | i
  · exact (SpW.own (.party (rekey_cost shape w o))).map fun _ e => ⟨e.1, e.2 ▸ h o rfl⟩
  · exact (SpW.opens _ _).map (fun _ _ => trivial) (le_add_left (W.rekey ..))

theorem against_cost (y pw z kref rec new mv) : SpW a x Small (Way.against shape c w y pw z kref rec new mv : Way K St SK _)
    (starts a pw + u) := by
  cases pw <;> simp only [starts, Option.elim]
  · exact (SpW.opens _ _).map (fun _ _ => trivial) (le_add_left (W.verify ..))
  · exact (SpW.own (.party (verify_cost shape ..))).map fun _ e => e.trans one_le_two

theorem test_cost (y pw new) : SpW a x Small (Way.test shape c w y pw new : Way K St SK _)
    (starts a pw + u) := by
  unfold Way.test
  refine SpW.get'.zb fun s _ => ?_
  refine .ite ((SpW.throw' (P := fun _ => False) (n := 0) _).zb nofun) ?_
  dsimp only
  split
  swap; · exact against_cost shape W c w _ _ _ _ _ _ _
  refine .ite ((SpW.throw' (P := fun _ => False) (n := 0) _).zb nofun) ?_
  split
  swap; · exact .throw' _
  refine .ite ?_ ((SpW.still (Account.still_lift _)).zb fun _ _ => against_cost shape W c w _ _ _ _ _ _ _)
  split
  · exact (SpW.opens _ _).map (fun _ _ => trivial) (le_add_left (W.again ..))
  · exact against_cost shape W c w _ _ _ _ _ _ _

omit W in
theorem own_cost {e : Errand St} (he : e.Small) (r k) :
    SpW a x Small (Way.resumeOwn e r k : Way K St SK _) (a.fin * 2 + a.block * 4 + a.hard + a.rand) := by
  obtain ⟨y, msg, kref, ⟨p | _, rec, new, mv⟩ | ⟨p | _, z⟩⟩ := e
  · refine (SpW.own (.heard r fun _ => .guarded (verified_cost 2 _ _ he))).bind fun o ho => ?_
    cases rec
    · exact .throw' _
    exact (SpW.again _ _).zb fun _ _ => .pure' (small_opened _ _ ho (by cases mv <;> rintro _ ⟨⟩; exact ho))
  · exact .throw' _
  · exact (SpW.own (.heard r fun _ => .guarded (enrolled_cost 2 _ he.1 he.2))).bind fun _ _ =>
      (SpW.swap _ _ _).zb fun _ _ => .pure' trivial
  · exact .throw' _

theorem raid_cost (e : Errand St) (r z k) : SpW a x Small (Way.resumeRaid e r z k : Way K St SK _) 0 := by
  have look (z) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Way.ask (.look z)) 0 := W.look z ▸ SpW.ask _
  have e₀ : (discard (Account.heard r) >>= fun _ => Way.reserve : Web.Act K St SK Unit) =
      Account.heard r >>= fun _ => reserved := bind_map_left ..
  unfold Way.resumeRaid
  refine SpW.zb (P := fun _ => True) (by rw [e₀]; exact .own (.heard r fun _ => .still still_reserved)) fun _ _ => ?_
  obtain ⟨y, msg, kref, ⟨p, rec, new, mv⟩ | ⟨p, z⟩⟩ := e
  · refine (SpW.closed _ _ _).zb fun _ _ => ?_
    rcases rec with _ | rec
    · exact .throw' _
    exact (SpW.again _ _).zb fun _ _ => SpW.get'.zb fun s _ => (look _).map fun _ _ =>
      small_opened _ _ (List.length_take_le ..) (by cases mv <;> rintro _ ⟨⟩)
  · exact (SpW.closed _ _ _).zb fun _ _ => SpW.get'.zb fun _ _ => (SpW.swap _ _ _).zb fun _ _ => .pure' trivial
end

def Ways.Small (s : Ways K St) : Prop :=
  (∀ e, some e ∈ s.jobs → e.Small) ∧ ∀ r, some r ∈ s.renewals → Yard.Small (St := St) (.passed r)

omit [Raid.Channel] in
theorem run_cost {s : Ways K St} (h : s.Small) (d) {p} (hp : SpW a x Small p n) :
    Spa a x (·.2.Small) (s.run (SK := SK) d p) n := by
  refine SP.map (hp _) ?_ le_rfl
  rintro ⟨r, _, t⟩ ⟨e, z⟩
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  replace h : t.Small := ⟨e₁ ▸ h.1, e₂ ▸ h.2⟩
  rcases r with _ | y | y | _
  · exact h
  · exact ⟨fun j hj => (List.mem_append.1 hj).elim (h.1 j) fun m => by
      cases List.mem_singleton.1 m; exact z _ rfl, h.2⟩
  · exact ⟨h.1, fun j hj => (List.mem_append.1 hj).elim (h.2 j) fun m => by
      cases List.mem_singleton.1 m; exact z _ rfl⟩
  · exact h

omit [Raid.Channel] in
theorem start_cost {s : Ways K St} (h : s.Small) (tenant c d) {p} (hp : ∀ c w, SpW a x Small (p c w) n) :
    Spa a x (·.2.Small) (s.start (SK := SK) tenant c d p) n := by
  refine SP.bind (m := 0) (Spa.own (web_cost _ _).run) ?_
  rintro (_ | w) -
  exacts [h, run_cost h d (hp _ w)]

omit [Raid.Channel] in
theorem answer_cost {u} (W : Weighs x u) {s : Ways K St} (h : s.Small) {e : Errand St} (he : e.Small) (tenant d src k) :
    Spa a x (·.2.Small) (s.answer (SK := SK) tenant d e src k) (u + (a.fin * 2 + a.block * 4 + a.hard + a.rand)) := by
  have g (q : Raid.Op) : Spa (K := K) (St := St) (SK := SK) a x (fun _ => True) (Ways.game q) (x (.call q)) :=
    SP.map (Spa.game a x _) (fun _ _ => trivial) le_rfl
  unfold Ways.answer
  extract_lets rest
  have r (y z) {γ} {f : Out → γ} {n} (le : a.fin * 2 + a.block * 4 + a.hard + a.rand ≤ n) :
      Spa a x (·.2.Small) (Prod.map f id <$> rest y z) n :=
    SP.map (run_cost h d (.ite (own_cost he _ _) ((raid_cost W _ _ _ _).mono fun _ => id))) (fun _ => id) le
  split
  · rename_i t j _
    have := W.deliver j t
    refine (g _).bind fun o _ => ?_
    split <;> exact r _ _ (by omega)
  · rename_i t _
    have := W.send tenant e.msg t
    exact (g _).bind fun o _ => r _ _ (by omega)
  · rename_i t j _
    have := W.reply j t
    exact .ite (fun _ => (g _).bind fun o _ => r _ _ (by omega)) fun _ => r _ _ (by omega)
  all_goals exact r _ _ (by omega)

omit [Raid.Channel] in
theorem sized_cost (l) : SpW (K := K) (St := St) (SK := SK) a x (fun _ => True) (Ways.sized l) 0 :=
  .ite (.throw' _) (.pure' trivial)

def costs (tenant) (a : Price) {u} (W : Weighs x u) (y : Op → ℕ)
    (key : x (.call .key) + a.load ≤ y .key) (load : ∀ p r, x (.call (.load p r)) + a.load ≤ y (.load p r))
    (corrupt : ∀ i, x (.call (.corrupt i)) ≤ y (.corrupt i)) (draw : ∀ D, x (.call (.draw D)) ≤ y (.draw D))
    (send : ∀ t m n, x (.call (.send t m n)) ≤ y (.send t m n)) (steal : ∀ i t, x (.call (.steal i)) ≤ y (.steal t))
    (runs : ∀ q : Op, q.runs = 1 → u + q.price a ≤ y q) (K St SK : Type) :
    (cast shape tenant).Costs a x y K St SK where
  I := Ways.Small
  init := ⟨nofun, nofun⟩
  step q s h := by
    have g (q : Raid.Op) : Spa (K := K) (St := St) (SK := SK) a x (fun _ => True) (Ways.game q) (x (.call q)) :=
      SP.map (Spa.game a x _) (fun _ _ => trivial) le_rfl
    have runs := runs q
    change Spa a x (·.2.Small) (Ways.step shape tenant q s) _
    cases q <;> dsimp only [Ways.step]
    case key =>
      refine (g _).bind ?_
      rintro (_ | ⟨_, _⟩) -
      exacts [h, (Spa.again a x ..).map fun _ _ => h]
    case load p r => have := load p r; exact (g _).bind fun _ _ => (Spa.again a x ..).map fun _ _ => h
    case corrupt => exact (g _).map (fun _ _ => h) (corrupt _)
    case draw => split; exacts [(g _).map (fun _ _ => h) (draw _), h]
    case send => exact (g _).map (fun _ _ => h) (send ..)
    case enrol =>
      have := runs rfl
      dsimp only [Op.price] at this
      exact .ite (fun _ => h) fun _ => start_cost h _ _ _ fun c w => (sized_cost _).zb fun _ _ => (SpW.still .ready').zb fun _ _ =>
        .ite ((SpW.throw' (P := fun _ => False) (n := 0) _).zb nofun)
          (.ite (.throw' _) ((set_cost shape W c w _ _ (by simp)).mono fun _ => id))
    case check | change =>
      have := runs rfl
      dsimp only [Op.price] at this
      exact .ite (fun _ => h) fun _ => start_cost h _ _ _ fun c w => (sized_cost _).zb fun _ _ => (SpW.still .ready').zb fun _ _ =>
        (test_cost shape W c w _ _ _).mono fun _ => id
    case renew c d i =>
      have := runs rfl
      dsimp only [Op.price] at this
      rcases e : s.renewals[i]?.join with _ | z
      · exact h
      have : starts a z.2.1 ≤ starts a (some []) := by cases z.2.1 <;> simp [starts]; omega
      rw [Option.elim_some]
      refine start_cost (s := { s with renewals := s.renewals.set i none })
        ⟨h.1, fun z m => h.2 z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp))⟩ _ _ _ fun c w => ?_
      refine (SpW.still .ready').zb fun _ _ => ?_
      have sm := h.2 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))
      obtain ⟨_, _, k, _ | v⟩ := z
      · exact (set_cost (a := a) shape W c w _ _ (k := some k) (by rintro _ ⟨⟩; exact sm.1)).mono fun _ => id
      · exact (move_cost (a := a) shape W c w _ _ fun o e => sm.2 o (congrArg _ e)).mono fun _ => id
    case answer d j src k =>
      have := runs rfl
      dsimp only [Op.price] at this
      rcases e : s.jobs[j]?.join with _ | job
      · exact h
      exact .ite (fun _ => h) fun _ => (answer_cost W (s := { s with jobs := s.jobs.set j none })
        ⟨fun z m => h.1 z ((List.mem_or_eq_of_mem_set m).resolve_right (by simp)), h.2⟩
        (h.1 _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 e))) ..).mono (fun _ => id) (by omega)
    case steal =>
      split
      exacts [(g _).map (fun _ _ => h) (steal ..), h]
    case plant => exact h
    case restore i => cases s.past[i]? <;> exact h

theorem cast_bounds {Leak} {M : Model Bytes H} (T : Scheme Bytes H Leak) (hard) (tenant)
    (p : Affords T hard (fun _ => 1) lazyPrice) {A : Adv M Leak _ _ α} {b m}
    (hb : Op.weights.Bounds A b) (hm : Calls A (Sum.elim Op.fee fun _ => 0) m) :
    Loud.weights.Bounds ((cast shape tenant).adv T hard A) (b.playing m) := by
  refine ⟨(costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).hashes p hb.hash hm,
    (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).calls hb.keys,
    (costs shape tenant _ (u := 0) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).calls hb.thefts,
    (costs shape tenant _ (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).calls hb.own,
    (costs shape tenant _ (u := 1) ?_ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ..).calls hb.calls, hb.pos⟩
  all_goals first
    | (constructor <;> simp [Loud.weights, Raid.Op.weights]; done)
    | (intro (q : Op) (e : q.runs = 1); cases q <;> first | (cases e; done) | (simp [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; done) |
        (simp only [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; rename_i pw; cases pw <;> simp; done) |
        (simp only [Op.runs, Op.fee, Op.weights, lazyPrice, Op.price, starts]; rename_i pw _; cases pw <;> simp))
    | simp [Loud.weights, Raid.Op.weights, Op.weights, Op.fee, Op.runs, lazyPrice]

end Sylvanite.Pw.Yard
