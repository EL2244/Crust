import Sylvanite.Proof.Math.Passwords.Sure.YardActs
import Sylvanite.Proof.Math.Passwords.LiveRaidKeeps
import Sylvanite.Proof.Math.Passwords.LimitCap
/-! Behind `keeper`: a unit is lost only for a refused answer, and a step waits only with an excuse. -/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Harden Web Limit Sylvanite.Comp
variable [Raid.Channel] {K St SK α : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)
  {r : Rate} {now x : ℕ}
set_option linter.unusedSectionVars false

def Op.out : ∀ q : Op, q.Ans → Out
  | .enrol .., o | .check .., o | .change .., o | .renew .., o | .answer .., (_, o) => o
  | _, _ => none
def Op.first : Op → Bool | .enrol .. | .check .. | .change .. | .renew .. => true | _ => false
/-- An answer came. -/
def Op.came : ∀ q : Op, q.Ans → Bool
  | .answer _ _ (.service _) _, a => a.1.any (·.isOk)
  | .answer _ _ (.given _) _, _ => true
  | _, _ => false

variable (r now x) in
/-- What the call does to the ledger's number `x`. Either it stays, the answer is not refused, and a first step
or an answer that came waits only if the fee fails; or an answer came without a wait and a unit was taken, which
came back unless the answer was refused. -/
def Fate (q : Op) (a : q.Ans) : Prop :=
  let y := (q.written a).getLastD x
  (y = x ∧ refused (q.out a) = false ∧ (waited (q.out a) → q.first ∨ q.came a → ∃ e, fee r now x = .error e)) ∨
  (q.came a ∧ waited (q.out a) = false ∧ ∃ n, fee r now x = .ok n ∧ y = if refused (q.out a) then n.1 else n.1 - r.every)

theorem is_map (e) (o : Except Why (Account.Next St)) (ws st) : Out.is e (some (o.map seen, ws, st)) = errIs e o := by
  rcases o with (_ | _) | _ <;> rfl

def Still' (x : ℕ) (c : Prop) (o : Out) : Prop :=
  (o.elim [] (·.2.1)).getLastD x = x ∧ refused o = false ∧ (waited o → c)

theorem start_idle (s : State K St SK) (c d) {p} (hp : ∀ w d, Holding r now x d →
    Deaf (fun o => Unspent r now x False o.1 o.2.written) ((p w : Act K St SK _).run d)) (m n) :
    Deaf (fun o => Still' x (∃ e, fee r now x = .error e) o.1) (s.start tenant c (holding r now x d) p m n) := by
  refine (DeafE.web ..).run.bind ?_
  rintro (_ | w) -
  · exact ⟨rfl, rfl, nofun⟩
  · refine (hp w _ ⟨rfl, rfl, rfl, rfl⟩).map fun o e => ⟨e.1, (is_map ..).trans e.2.1, fun z => ?_⟩
    exact (e.2.2 ((is_map ..).symm.trans z)).resolve_left id

theorem reply_fate (s : State K St SK) (d j job y a g k) (m) (hm : ∀ n, fee r now x = .ok n → 1 ≤ m) :
    (s.reply tenant (holding r now x d) j job y a g k).Spends missed (fun o m' =>
      (Still' x (a.isOk → ∃ e, fee r now x = .error e) o.1 ∨ a.isOk ∧ waited o.1 = false ∧ ∃ n, fee r now x = .ok n ∧
        (o.1.elim [] (·.2.1)).getLastD x = if refused o.1 then n.1 else n.1 - r.every) ∧ m ≤ m' + (refused o.1).toNat) m := by
  unfold State.reply State.run
  simp only [bind_map_left]
  refine (resume_fate a job ⟨rfl, rfl, rfl, rfl⟩ m hm).bind fun o m' e => ?_
  have b : refused (some (o.1.map seen, o.2.written, o.2.stored)) = badW o.1 := is_map ..
  have w : waited (some (o.1.map seen, o.2.written, o.2.stored)) = waitW o.1 := is_map ..
  refine ⟨?_, b ▸ e.2⟩
  change Still' _ _ (some _) ∨ _ ∧ waited (some _) = false ∧ ∃ n, _ ∧ _ = if refused (some _) then _ else _
  unfold Still'
  rw [b, w]
  exact e.1.imp (fun e => ⟨e.1, e.2.1, fun z c => (e.2.2 z).resolve_left (· c)⟩)
    fun ⟨c, n, u, v, z⟩ => ⟨c, z, n, u, v⟩

theorem raid_deaf (s : State K St SK) (q) (h : Raid.Op.last q = false) : Deaf (fun _ => True) (s.raid shape rates q) :=
  (Raid.step_calm shape rates false q h _).map fun _ _ => trivial

theorem step_fate (q : Op) (s : State K St SK) (m) (hm : ∀ n, fee r now x = .ok n → 1 ≤ m) :
    (State.step shape rates tenant (q.desk (holding r now x)) s).Spends missed (fun o m' =>
      let a := cast (q.desk_ans _) o.1
      Fate r now x q a ∧ m ≤ m' + (refused (q.out a)).toNat) m := by
  have calm {β} {c : Hon K St SK β} {P Φ} (h : Deaf P c) (e : ∀ o, P o → Φ o m) : c.Spends missed Φ m :=
    (h.spends m).mono fun o _ z => z.1 ▸ e o z.2
  have nil {q : Op} {a : q.Ans} (h : q.written a = []) (h' : q.out a = none) :
      Fate r now x q a ∧ m ≤ m + (refused (q.out a)).toNat :=
    ⟨.inl ⟨by rw [h]; rfl, by rw [h']; rfl, by rw [h']; nofun⟩, Nat.le_add_right ..⟩
  cases q <;> simp only [Op.desk, State.step]
  case key => exact calm (raid_deaf shape rates s .key rfl) fun _ _ => nil rfl rfl
  case load => exact calm (raid_deaf shape rates s (.load ..) rfl) fun _ _ => nil rfl rfl
  case corrupt => exact calm (raid_deaf shape rates s (.corrupt _) rfl) fun _ _ => nil rfl rfl
  case send => exact calm (raid_deaf shape rates s (.send ..) rfl) fun _ _ => nil rfl rfl
  case draw => split_ifs; exacts [calm (raid_deaf shape rates s (.draw _) rfl) fun _ _ => nil rfl rfl, nil rfl rfl]
  case steal | plant | restore => exact nil rfl rfl
  case enrol c d a pw | check c d a pw =>
    cases s.word pw
    · exact nil rfl rfl
    · exact calm (start_idle _ _ _ _ (fun w d h => begin_idle shape w _ h) ..) fun _ e =>
        ⟨.inl ⟨e.1, e.2.1, fun z _ => e.2.2 z⟩, Nat.le_add_right ..⟩
  case change c d a pw new =>
    cases (s.word pw).bind _
    · exact nil rfl rfl
    · exact calm (start_idle _ _ _ _ (fun w d h => begin_idle shape w _ h) ..) fun _ e =>
        ⟨.inl ⟨e.1, e.2.1, fun z _ => e.2.2 z⟩, Nat.le_add_right ..⟩
  case renew c d i =>
    cases s.renewals[i]?.join
    · exact nil rfl rfl
    · exact calm (start_idle _ _ _ _ (fun w d h => renew_idle shape w _ h) ..) fun _ e =>
        ⟨.inl ⟨e.1, e.2.1, fun z _ => e.2.2 z⟩, Nat.le_add_right ..⟩
  case answer d j src k =>
    rcases s.jobs[j]?.join with _ | ⟨job, y⟩
    · exact nil rfl rfl
    cases src <;> simp only [Option.elim]
    · refine ((raid_deaf _ _ _ _ rfl).spends m).bind ?_
      rintro ⟨a, s'⟩ _ ⟨rfl, -⟩
      refine (reply_fate tenant s' d j job y _ _ _ _ hm).map fun o _ e => ⟨?_, e.2⟩
      exact e.1.imp (fun e => ⟨e.1, e.2.1, fun z c => e.2.2 z (c.resolve_left nofun)⟩) id
    · split_ifs
      · refine (reply_fate tenant s d j job y _ _ _ _ hm).map fun o _ e => ⟨?_, e.2⟩
        exact e.1.imp (fun e => ⟨e.1, e.2.1, fun z _ => e.2.2 z rfl⟩) id
      · exact nil rfl rfl
    · refine (reply_fate tenant s d j job y _ _ _ _ hm).map fun o _ e => ⟨?_, e.2⟩
      exact e.1.imp (fun e => ⟨e.1, e.2.1, fun z c => nomatch c⟩) fun e => nomatch e.1

theorem step_fated (q : Op) (s : State K St SK) : Surely (fun o => Fate r now x q (cast (q.desk_ans _) o.1))
    (State.step shape rates tenant (q.desk (holding r now x)) s) :=
  spends_free ((step_fate shape rates tenant q s 1 fun _ _ => le_rfl).mono fun _ _ e => e.1)

theorem fee_reserve (L : Limit.Ledger) (h : L 0 = x) : reserve r now L 0 = (fun n => Function.update L 0 n.1) <$> fee r now x := by
  rw [reserve, h]

/-- The ledgers of `keeper` as those of Spec/Passwords/Limit. -/
def books {u} (L : Fin u → ℕ) : Fin u → Limit.Ledger := fun l => Function.update (fun _ => 0) 0 (L l)

theorem Fate.settles {q a} (h : Fate r now x q a) : let L : Limit.Ledger := Function.update (fun _ => 0) 0 x
    let L' : Limit.Ledger := Function.update (fun _ => 0) 0 ((q.written a).getLastD x)
    (L' = L ∧ refused (q.out a) = false ∧ (waited (q.out a) → q.first ∨ q.came a → ∃ e, reserve r now L 0 = .error e)) ∨
    (q.came a ∧ waited (q.out a) = false ∧ ∃ L₁, reserve r now L 0 = .ok L₁ ∧ L' = settle r L₁ 0 (refused (q.out a))) := by
  intro L L'
  have e := fee_reserve (r := r) (now := now) L (Function.update_self ..)
  refine h.imp (fun h => ⟨by simp only [L', L, h.1], h.2.1, fun z c => ?_⟩) fun ⟨c, z, n, f, y⟩ => ⟨c, z, _, by rw [e, f]; rfl, ?_⟩
  · obtain ⟨_, f⟩ := h.2.2 z c; exact ⟨_, by rw [e, f]; rfl⟩
  · simp only [L', L, y, settle]; split_ifs <;> simp

theorem books_update {u} (L : Fin u → ℕ) (l y) :
    books (Function.update L l y) = Function.update (books L) l (Function.update (fun _ => 0) 0 y) := by
  funext k; by_cases c : k = l
  · subst c; simp [books]
  · simp [books, c]

variable {u t₀ t₁ : ℕ}

theorem Fate.room_le (W : Window (r, r) t₀ t₁) {L : Fin u → ℕ} {l} {now : Set.Icc t₀ t₁} {q a} (h : Fate r now (L l) q a) :
    rooms r t₀ t₁ 1 (books (Function.update L l ((q.written a).getLastD (L l)))) + (refused (q.out a)).toNat ≤
      rooms r t₀ t₁ 1 (books L) := by
  rw [books_update]
  obtain ⟨e, b, -⟩ | ⟨-, -, L₁, e, b⟩ := h.settles
  · rw [e, b]; exact (congrArg (rooms r t₀ t₁ 1) (Function.update_eq_self l (books L))).le
  · have := settle_room W now.2.1 now.2.2 e (refused (q.out a))
    exact b ▸ (rooms_update (L := books L) one_pos this.2.1 this.2.2).1

theorem fee_room (W : Window (r, r) t₀ t₁) {L : Fin u → ℕ} {l} {now : Set.Icc t₀ t₁} {m} (h : rooms r t₀ t₁ 1 (books L) ≤ m)
    (n) (e : fee r now (L l) = .ok n) : 1 ≤ m := by
  have := settle_room W now.2.1 now.2.2 (L := books L l) (i := 0)
    (L' := Function.update (books L l) 0 n.1) (by rw [fee_reserve (x := L l) (books L l) (Function.update_self ..), e]; rfl) true
  exact this.1.trans ((rooms_update (L := books L) one_pos this.2.1 this.2.2).2.trans h)

theorem rooms_zero : rooms r t₀ t₁ 1 (books fun _ : Fin u => 0) = units 1 r u t₀ t₁ := by
  rw [units, ← rooms_init]; congr 1; funext l; simp [books]

theorem keeper_light : (keeper r u t₀ t₁).Light Op.weights (Op.weights.timed u t₀ t₁) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  rintro ⟨q, l, now⟩ L
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ((Cost.ask _).map _).mono (by cases q <;> exact le_rfl)

/-- For any game whose steps are those of the yard up to a change of the state. -/
def sparing (W : Window (r, r) t₀ t₁) (g : Game Op Op.Ans α)
    (h₀ : ∀ m, (g.init : Hon ℕ ℕ ℕ _).Spends missed (fun _ m' => m' = m) m)
    (h : ∀ q (s : g.σ ℕ ℕ ℕ), ∃ (t : State ℕ ℕ ℕ) (f : _ → _),
      g.step q s = (fun o => (o.1, f o)) <$> State.step shape rates tenant q t) :
    (g.through (keeper r u t₀ t₁)).Sparing (units 1 r u t₀ t₁) where
  J m s := rooms r t₀ t₁ 1 (books s.1) ≤ m
  init := (h₀ _).map fun _ _ e => e ▸ rooms_zero.le
  tick _ _ _ e := e
  step := by
    rintro ⟨q, l, now⟩ m ⟨L, s⟩ e
    obtain ⟨t, f, z⟩ := h (q.desk (holding r now (L l))) s
    simp only [Game.through, keeper]
    rw [sim_map, sim_ask, z, Functor.map_map, Functor.map_map]
    refine (step_fate shape rates tenant q t m (fee_room W e)).map fun o m' y => ?_
    have := y.1.room_le W
    have := y.2
    dsimp only at *
    omega

variable (W : Window (r, r) t₀ t₁)
variable (firm : Bool)
noncomputable def failing_sparing : ((failing shape rates tenant firm).through (keeper r u t₀ t₁)).Sparing (units 1 r u t₀ t₁) :=
  sparing shape rates tenant W _ (fun _ => rfl) fun _ s => ⟨s.1, _, rfl⟩

noncomputable def keeps (K St SK : Type) : (eye shape rates tenant firm).Keeps r (keeper r u t₀ t₁) K St SK where
  J w s T := s.2 ∨ (∀ l, Sound r (books w l) (T.1 l)) ∧ T.2 = false
  init := .inr ⟨fun _ => by simpa [books, keeper] using Sound.init, rfl⟩
  tick _ _ _ _ h := h
  judge _ _ _ h x := .inr (h.resolve_right fun h => by simp [h.2] at x)
  step := by
    rintro ⟨q, l, now⟩ L ⟨s, z⟩ ⟨T, y⟩ h
    simp only [keeper, Eye.heeded, failing, Game.watch, yard]
    rw [sim_map, sim_ask, Functor.map_map, Functor.map_map]
    refine ((step_fated shape rates tenant (r := r) (now := now) (x := L l) q s.1).out 0).map ?_
    rintro ⟨a, s'⟩ _ f
    dsimp only at f ⊢
    refine h.elim (fun e => .inl (by simp [show z = true from e])) fun h => ?_
    have key : ∀ {K St SK} (t t' : (failing shape rates tenant firm).σ K St SK), let e := eye shape rates tenant firm
        let a' := cast (q.desk_ans _) a
        (e.snub q a' t t' ↔ e.snub _ a t t') ∧ (∀ X, e.starved q a' t t' X → waited (q.out a') ∧ (q.first ∨ q.came a') ∧ ¬ X 0) ∧
        (q.came a' → refused (q.out a') → e.snub q a' t t' ∨ 0 ∈ e.lied q a' t t') := by
      intro K St SK t t'
      cases q
      case answer d j src k =>
        cases src
        · exact ⟨.rfl, fun _ e => ⟨e.2.1, .inr e.1, e.2.2⟩, fun _ e => .inl e⟩
        · exact ⟨.rfl, fun _ e => ⟨e.1, .inr rfl, e.2⟩, fun _ e => .inr (by
            change 0 ∈ if refused a.2 then _ else _
            rw [if_pos (show refused a.2 = true from e)]; simp)⟩
        · exact ⟨.rfl, nofun, nofun⟩
      case enrol | check | change | renew => exact ⟨.rfl, fun _ e => ⟨e.1, .inl rfl, e.2⟩, nofun⟩
      all_goals exact ⟨.rfl, nofun, nofun⟩
    obtain ⟨k₁, k₂, k₃⟩ := key s (s', Notes.after firm s.2 s.1 s' _ a)
    by_cases c : (eye shape rates tenant firm).snub q (cast (q.desk_ans _) a) s (s', Notes.after firm s.2 s.1 s' _ a)
    · exact .inl (by simpa using .inr (k₁.1 c))
    refine .inr ⟨?_, Bool.or_eq_false_iff.2 ⟨h.2, @decide_eq_false _ (_) fun v => v.elim c fun v => ?_⟩⟩
    · erw [books_update]
      refine Raid.sound_update h.1 l ?_
      obtain ⟨e, -⟩ | ⟨b, -, L₁, e, e'⟩ := f.settles
      · exact e ▸ (h.1 l).after _ _
      · exact e' ▸ (h.1 l).settle W now.2.2 e fun v => (k₃ b v).resolve_left c
    · obtain ⟨v₁, v₂, v₃⟩ := k₂ _ v
      obtain ⟨-, -, e⟩ | ⟨-, e, -⟩ := f.settles
      · obtain ⟨_, e⟩ := e v₁ v₂
        exact v₃ ((h.1 l 0).excuses W now.2.2 e)
      · cases e.symm.trans v₁

include W in
theorem live_of {Leak} {M : Model Bytes H} {S : Scheme Bytes H Leak} {hard} {o' o : Oprf M Leak} {δ}
    (c : o'.Caps hard o (units 1 r u t₀ t₁))
    (h : (eye shape rates tenant firm).Heeded (fun g => g.play S hard) o' Op.weights δ) :
    (eye shape rates tenant firm).Live r (fun g => g.play S hard) o Op.weights δ (keeper r u t₀ t₁) :=
  Eye.live_of (keeps shape rates tenant W firm ..) c keeper_light (failing_sparing shape rates tenant W firm) h

end Sylvanite.Pw.Yard
