import MoulinHelped.Live.Proof.Link.Path
open MoulinMajority
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Engine (nth)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m : CoordRuns G} {z : St (Mid G g)} {t : Task G}

variable (g t) in
def WordOk (key : KeyInfo) (h : RoundLog G) : Prop := ∀ y ∈ h.rounds[3]?, y.2.broadcast.word = ofQ fun k =>
  nth (imageOf (g (.a key.rho)) (after (2816 * candidateOf t (h.rounds[2]?.elim {} (·.2.broadcast)) (k / 1536)) (h.roundingSum t))) (k % 1536)
theorem gives_any {p : Coordinator G α} : Gives (midMode g) p m z fun _ _ _ => True := Wp.trivial
theorem early_word (h0 : t.slots = 0) (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ h c m (z : St (Mid G g)), WordOk g t key h →
    Gives (midMode g) (coordBeforeCommit t key p h h.last c) m z fun y _ _ => ∀ q ∈ y.getRight?, WordOk g t key q.2.1 := by
  induction p with
  | ask x => exact x.elim
  | done κ => exact fun h c m z hw => Gives.pure fun q hq => by cases hq; exact hw
  | fail => exact fun h c m z _ => Gives.map (gives_any.mono fun _ _ _ _ => nofun)
  | send f k ih =>
    intro h c m z hw
    rw [early_fly_eq]
    refine Gives.bind (gives_any.mono fun y m₁ z₁ _ => ite_gives (fun _ => Gives.pure nofun) fun _ =>
      Gives.bind (bound_rule fun h₁ e₁ => Gives.bind ?_))
    have go (r : Broadcast G) (m₂ z₂) (hr : h.rounds.length = 3 → r.word = ofQ fun k =>
        nth (imageOf (g (.a key.rho)) (after (2816 * candidateOf t h.last.broadcast (k / 1536)) (h₁.roundingSum t))) (k % 1536)) : Gives (midMode g)
        (let v' := h₁.reply t y.1 (bodies y.2.1) r h.rounds.length
        if h.rounds.length = 3 ∧ (h₁.audit t h.last.broadcast (bodies y.2.1)).1 ≠ [] then pure (.inl { blamed := (h₁.audit t h.last.broadcast (bodies y.2.1)).1 }) else
        if h.rounds.length = 3 ∧ ¬ (h₁.audit t h.last.broadcast (bodies y.2.1)).2 ∨ h.rounds.length = 2 ∧ ¬ h₁.SquaresOk t (bodies y.2.1) then
          .inl <$> (h₁.push (bodies y.2.1) v').discloseAndReplay t (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c)
        else coordBeforeCommit t key (k v'.broadcast v'.broadcast.list) (h₁.push (bodies y.2.1) v') v' (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c))
        m₂ z₂ fun y _ _ => ∀ q ∈ y.getRight?, WordOk g t key q.2.1 := by
      refine ite_gives (fun _ => Gives.pure nofun) fun _ => ite_gives (fun _ => Gives.map (gives_any.mono fun _ _ _ _ => nofun)) fun _ => ?_
      generalize hv : h₁.reply t y.1 (bodies y.2.1) r h.rounds.length = v'
      have ef : (h₁.push (bodies y.2.1) v').rounds = h.rounds ++ [(bodies y.2.1, v')] := by rw [RoundLog.push, e₁]
      have := ih v'.broadcast v'.broadcast.list (h₁.push (bodies y.2.1) v') (if h.rounds.length = 0 then fun j => (y.2.2 j).1 else c) m₂ z₂ fun u hu => ?_
      · rwa [show (h₁.push (bodies y.2.1) v').last = v' by simp [RoundLog.last, ef]] at this
      rw [ef] at hu
      have lt := (List.getElem?_eq_some_iff.1 hu).1
      simp only [List.length_append, List.length_singleton] at lt
      have two : (h₁.push (bodies y.2.1) v').rounds[2]? = h.rounds[2]? := by rw [ef, List.getElem?_append_left (by omega)]
      have dy : (h₁.push (bodies y.2.1) v').roundingSum t = h.roundingSum t := funext fun n => by rw [RoundLog.roundingSum, two]; rfl
      rw [two, dy]
      by_cases e : h.rounds.length = 3
      · rw [List.getElem?_append_right (by omega), e] at hu
        cases hu
        rw [← hv, reply_r]
        refine (hr e).trans ?_
        rw [show h₁.roundingSum t = h.roundingSum t from funext fun n => by rw [RoundLog.roundingSum, e₁]; rfl,
          show h.last = h.rounds[2]?.elim {} (·.2) by rw [RoundLog.last, List.getLast?_eq_getElem?, e]]
        cases h.rounds[2]? <;> rfl
      · rw [List.getElem?_append_left (by omega)] at hu
        exact hw u hu
    unfold RoundLog.further
    rw [if_neg (by simp [h0]), if_neg (by simp [h0])]
    split
    · exact Gives.pure (go _ _ _ (by omega))
    · exact Gives.drawn fun r => go _ _ _ (by omega)
    · exact Gives.map (givesM_oracles (Hop.noDraw_call _) (go _ _ _ fun _ => rfl))
    · rename_i h3; exact Gives.pure (go _ _ _ fun e => absurd e h3)
theorem early_bad (hG : G.Ok) (ok : ¬ t.Ok) (ne : (t.parties \ G.corrupt).Nonempty) (key i) :
    Gives (midMode g) (coordBeforeCommit t key (t.plan.party t i) {} {} 0) m z fun y _ _ => y.getRight? = none := by
  obtain ⟨j, hj⟩ := ne
  obtain ⟨k, e⟩ : ∃ k, t.plan.party t i = .send {} k := ⟨_, rfl⟩
  rw [e, early_fly_eq]
  refine Gives.bind ((Gives.gather (fun _ _ => True) (fun _ _ _ => True) (fun _ y _ _ => y.1 = .quiet)
    (fun j hj m z _ _ => givesM_visit (Gives.move fun r hr => ⟨le_grown .., trivial, ?_, fun _ _ _ => ⟨id, fun _ => id⟩⟩))
    (fun _ _ _ _ _ _ _ => ⟨trivial, fun _ _ _ => id⟩) trivial fun _ _ => trivial).mono fun y m' z' ⟨_, _, said, hd, h⟩ => ?_)
  swap
  · exact (start_cases (moves_of hG (planned G hG) hr)).elim (fun h => absurd h.1.1 ok) fun h => (Prod.mk.inj h).1
  · have q : y.2.1 j = .quiet := by rw [hd.1 j, if_neg (mem_sdiff.1 hj).2, show said j = _ from h j hj, ite_self]
    dsimp only
    rw [if_pos (.inr (.inr (.inl (List.ne_nil_of_mem (List.mem_filter.2 ⟨mem_list.2 (mem_sdiff.1 hj).1, by rw [q]⟩)))))]
    exact Gives.pure rfl

def BatchRecord.late (b : BatchRecord G) : List (Broadcast G) := (b.opening.dropLast.map (·.view.broadcast)).reverse
def SessionRecord.«at» (w : SessionRecord G) : Transcript G := dOn w.batch.task w.batch.rounds ({ request := (w.attempts, w.msg), fast := w.fast } :: w.batch.late)
variable (g) in
structure Passing (b : BatchRecord G) (key : KeyInfo) (i : Party G) (κ : PrepResult G) (I : SessionId G) : Prop where
  task : ∃ S K, b.task = .batch S key K
  ok : b.task.Ok ∧ b.task.slots = 0 ∧ i ∈ b.task.parties
  told : κ.revealed = b.revealed
  rid : (dOn b.task b.rounds []).sid = some I
  word : WordOk g b.task key b.rounds
  load : b.opening.length = 3
def Pooled (g : Oracles) (b : BatchRecord G) (key : KeyInfo) (p : ReadyBatch) : Prop := p.key = key ∧ p.A = g (.a key.rho) ∧
  ∀ τ, p.image τ = none ∨ p.image τ = images b.task p.A (b.rounds.rounds[3]?.elim 0 (·.2.broadcast.word)) b.revealed τ
def Deposits (b : BatchRecord G) (I : SessionId G) (z : St (Mid G g)) : Prop :=
  ∀ j ∈ (b.task.among (b.task.parties \ b.task.signers)).parties \ G.corrupt, ∀ sn ∈ b.opening.getLast?, Deposited I (sn.messages j).sum j z
def Six (w : SessionRecord G) (key : KeyInfo) (i : Party G) (I : SessionId G) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∃ b full, Path g w.batch.task i (signing w.batch.task i w.ready w.attempts w.msg) w.seen b full ∧ (full = false → Snap w.batch.task I key w.at w.seen.dropLast z) ∧
    (full = true → ∀ j ∈ w.batch.task.parties \ G.corrupt, ∃ c, At I (dAt w.at w.seen.dropLast) (some (⊤, logs w.seen j)) j c m z)
def Four (w : SessionRecord G) (i : Party G) (I : SessionId G) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∃ full, PathS g w.batch.hub (fastSigning w.batch.task i w.ready w.attempts w.msg) w.seen full ∧ ∀ j ∈ (w.batch.task.among w.batch.task.signers).parties \ G.corrupt,
    ∃ c, Seat I w.at (dAt w.at (if full then w.seen.dropLast else w.seen)) w.seen (full = true) j c m z
def Keeps' (w : SessionRecord G) (m : CoordRuns G) (z : St (Mid G g)) : Prop := ∃ key i κ I, Passing g w.batch key i κ I ∧ Pooled g w.batch key w.ready ∧
  (∀ τ ∈ w.attempts, w.ready.image τ ≠ none) ∧ (∀ j ∈ w.batch.task.parties \ G.corrupt, Through w.batch.task w.batch.rounds κ j z.1) ∧ (∃ no, Numbered I no z.1) ∧
  Deposits w.batch I z ∧ (w.fast = false → Six w key i I m z) ∧ (w.fast = true → Four w i I m z)
theorem numbered_stays (hG : G.Ok) (I : SessionId G) (no) : Stays g fun z => Numbered I no z.1 := fun x z hz r hr =>
  ⟨reached_steadyM x z hz.1 r hr, hz.2.grows (grows_step hG (planned G hG) (midCore hG hz.1).1 hr).passed⟩
theorem Stays.gives {P : St (Mid G g) → Prop} (h : Stays g P) (hz : Reached z) (hp : P z) {p : Coordinator G α} :
    Gives (midMode g) p m z fun _ _ z' => P z' := Gives.steady h ⟨hz, hp⟩ fun _ _ _ h => h.2
theorem At.carry (hG : G.Ok) (hz : Reached z) {I d l j c} (h : At I d l j c m z) {p : Coordinator G α} {R}
    (lv : ∀ no, Leaves g c (fun a _ => IsRun g j no d l a) p R) : Gives (midMode g) p m z fun _ m' z' => At I d l j c m' z' :=
  let ⟨no, h1, h2⟩ := h
  (((numbered_stays hG I no).gives hz h1).and (lv no m z h2)).mono fun _ _ _ h => ⟨no, h.1, h.2.2.1⟩
theorem Seat.carry (hG : G.Ok) (hz : Reached z) {I d D l ex j c} (h : Seat I d D l ex j c m z) {p : Coordinator G α}
    (lv : ∀ P, Leaves g c P p) : Gives (midMode g) p m z fun _ m' z' => Seat I d D l ex j c m' z' :=
  let ⟨no, a, h1, h2, h3, h4, h5, h6, h7⟩ := h
  ((((numbered_stays hG I no).gives hz h1).and (lv _ m z h2)).and (Gives.steady (sides_steady z.2.1) (.of_eq rfl) fun _ _ _ h => h)).mono
    fun _ _ _ h => ⟨no, a, h.1.1, h.1.2.2.1, h3, h4, h5, h6.mono h.2, h7⟩
theorem deposits_stay (hG : G.Ok) (b : BatchRecord G) (I) : Stays g (Deposits b I) := fun x z hz r hr =>
  ⟨reached_steadyM x z hz.1 r hr, fun j hj sn hs => (deposited_stays hG I _ j x z ⟨hz.1, hz.2 j hj sn hs⟩ r hr).2⟩
theorem Keeps'.carry (hG : G.Ok) (hz : Reached z) {w : SessionRecord G} (h : Keeps' w m z) {p : Coordinator G α}
    (lv : ∀ I l l' j c, At I (dAt w.at l) l' j c m z → ∀ P, Leaves g c P p) : Gives (midMode g) p m z fun _ m' z' => Keeps' w m' z' := by
  obtain ⟨key, i, κ, I, h1, h2, h3, h4, ⟨no, h5⟩, dp, six, four⟩ := h
  have a1 := (through_stays hG _ κ).gives (p := p) (m := m) hz h4
  have a2 := (numbered_stays hG I no).gives (p := p) (m := m) hz h5
  have a3 := (deposits_stay hG _ I).gives (p := p) (m := m) hz dp
  have a4 : Gives (midMode g) p m z fun _ m' z' => w.fast = false → Six w key i I m' z' := gives_all fun e => by
    obtain ⟨b, full, h6, h7, h8⟩ := six e
    have b3 : Gives (midMode g) p m z fun _ _ z' => full = false → Snap w.batch.task I key w.at w.seen.dropLast z' :=
      gives_all fun e => (snap_stays hG _ _ _).gives hz (h7 e)
    have b4 : Gives (midMode g) p m z fun _ m' z' => full = true → ∀ j ∈ w.batch.task.parties \ G.corrupt,
        ∃ c, At I (dAt w.at w.seen.dropLast) (some (⊤, logs w.seen j)) j c m' z' :=
      gives_all fun e => gives_all fun j => gives_all fun hj => let ⟨c, h⟩ := h8 e j hj
        (h.carry hG hz fun _ => lv _ _ _ _ _ h _).mono fun _ _ _ h => ⟨c, h⟩
    exact (b3.and b4).mono fun _ _ _ h => ⟨b, full, h6, h⟩
  have a5 : Gives (midMode g) p m z fun _ m' z' => w.fast = true → Four w i I m' z' := gives_all fun e => by
    obtain ⟨full, h6, h8⟩ := four e
    exact (gives_all fun j => gives_all fun hj => let ⟨c, h⟩ := h8 j hj
      (h.carry hG hz (lv _ _ _ _ _ h.at)).mono fun _ _ _ h => Exists.intro c h).mono fun _ _ _ h => ⟨full, h6, h⟩
  exact ((((a1.and a2).and a3).and a4).and a5).mono fun _ _ _ h => ⟨key, i, κ, I, h1, h2, h3, h.1.1.1.1, ⟨no, h.1.1.1.2⟩, h.1.1.2, h.1.2, h.2⟩

theorem leaves_of_map {p : Coordinator G α} {f : α → β} {x P} (h : Leaves g x P (f <$> p)) : Leaves g x P p := fun m z h' => gives_of_map (h m z h')
theorem dropWaves_succ (br i S c n p signed) : forgetCommands (Recording.sessions t br i S c (n + 1) p signed) = askCorrupt {} >>= fun a =>
    (a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none).elim (pure ((none, signed), [])) fun y =>
      forgetCommands (if a.fast then (fun r => r.1.elim (.inr (none, c, r.2)) .inl) <$> Recording.fastSession t i S br.hub (fastSigning t i p y.1 y.2) {}
          (fun j => Recording.move (.online (.fastSign (c j) y.1 y.2 (a.plus j)))) true c a.plus
        else Recording.afterCommit t i S (signing t i p y.1 y.2) {} (some (.sign y.1 y.2)) (fun j => Recording.move (.online (.sign (c j) y.1 y.2))) true true c none) >>= fun r =>
        r.elim (fun f => pure ((some f, signed), [])) fun r => askCorrupt {} >>= fun s =>
          forgetCommands (Recording.sessions t br i S c n { p with image := fun τ => if τ ∈ y.1 then none else p.image τ } (signed ∨ s.signed)) >>= fun q =>
            pure (q.1, ⟨br, c, y.1, y.2, p, r.2.2, a.fast⟩ :: q.2) := by
  rw [Recording.sessions, drop_bind, drop_hearS]
  congr 1; funext a
  rcases a.request.filter _ with _ | ⟨ts, msg⟩
  · rfl
  dsimp only [Option.elim]
  rw [drop_bind]
  congr 1; funext r
  rcases r with f | r
  · rfl
  · simp only [drop_bind, drop_hearS, drop_pure]; rfl
theorem waves_task (br i S c) (n : ℕ) : ∀ p signed m (z : St (Mid G g)),
    Gives (midMode g) (forgetCommands (Recording.sessions t br i S c n p signed)) m z fun y _ _ => ∀ w ∈ y.2, w.batch = br := by
  induction n with
  | zero => exact fun _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z
    rw [dropWaves_succ]
    refine Gives.bind (gives_any.mono fun a _ _ _ => ?_)
    rcases a.request.filter _ with _ | y
    · exact Gives.pure nofun
    refine Gives.bind (gives_any.mono fun r _ _ _ => ?_)
    rcases r with f | r
    · exact Gives.pure nofun
    exact Gives.bind (gives_any.mono fun _ _ _ _ => Gives.bind ((ih _ _ _ _).mono fun q _ _ h => Gives.pure fun w hw =>
      (List.mem_cons.1 hw).elim (fun e => e ▸ rfl) (h w)))
theorem waves_ruleL (hG : G.Ok) {br : BatchRecord G} {key i κ I} (pa : Passing g br key i κ I) (S) {c : Party G → ℕ} (n : ℕ) :
    ∀ {p signed m} {z : St (Mid G g)}, Reached z → Pooled g br key p → (∀ j ∈ br.task.parties \ G.corrupt, Through br.task br.rounds κ j z.1) →
    (∀ j ∈ br.task.parties \ G.corrupt, At I (dOn br.task br.rounds br.late) none j (c j) m z) → Deposits br I z →
    Gives (midMode g) (forgetCommands (Recording.sessions br.task br i S c n p signed)) m z fun y m' z' => ∀ w ∈ y.2, Keeps' w m' z' := by
  obtain ⟨S', K, ht⟩ := pa.task
  obtain ⟨j₀, hj₀⟩ := honest_nonempty hG pa.ok.1
  have two : br.late.length = 2 := by simp [BatchRecord.late, pa.load]
  induction n with
  | zero => exact fun _ _ _ _ _ => Gives.pure nofun
  | succ n ih =>
    intro p signed m z hz po th rest dp
    rw [dropWaves_succ]
    refine Gives.bind (Gives.hear fun a z₁ hf => ?_)
    have hz₁ := reached_steadyM.free hf hz
    have th₁ := ((through_stays hG _ κ).free hf ⟨hz, th⟩).2
    have rest₁ (j) (hj : j ∈ br.task.parties \ G.corrupt) : At I (dOn br.task br.rounds br.late) none j (c j) m z₁ :=
      (rest j hj).keep (free_passed hG hz hf) (spares_freeM hf) (List.Subset.refl _) (rest j hj).choose_spec.2.1
    rcases e : a.request.filter _ with _ | ⟨ts, msg⟩
    · exact Gives.pure nofun
    have open' := (of_decide_eq_true (Option.filter_eq_some_iff.1 e).2).2.2
    have po' : Pooled g br key { p with image := fun τ => if τ ∈ ts then none else p.image τ } :=
      ⟨po.1, po.2.1, fun τ => by dsimp only; split_ifs; exacts [.inl rfl, po.2.2 τ]⟩
    rw [Option.elim]
    dsimp only
    generalize hq : forgetCommands (if a.fast then _ else _) = q
    have sub : br.task.signers ⊆ br.task.parties := Task.keepers_old _
    have kept : Gives (midMode g) q m z₁ fun _ m' z' => ∀ j ∈ br.task.parties \ G.corrupt, At I (dOn br.task br.rounds br.late) none j (c j) m' z' :=
      gives_all fun j => gives_all fun hj => (rest₁ j hj).carry hG hz₁ (R := fun _ => True) fun no => leaves_of_map (f := Sum.map id fun q => (q.1, q.2.1)) (by
        rw [← hq, drop_either]
        refine .ite ((Leaves.fast i S _ _ _ true _ (fun j' _ m z h => ?_) nofun).map _) fun m z h =>
          (Leaves.late i S _ _ _ true _ _ _ (fun j' _ m z h => ?_) nofun (.inr (signing_flies ..)) m z h).mono fun _ _ _ h => ⟨h.1, h.2.1, trivial⟩
        · by_cases e : c j' = c j
          · rw [e]; exact Gives.move fun r hr => by obtain ⟨u, hu, rfl⟩ := late_memM hr; exact ⟨.refl _, brief_run h u hu, trivial⟩
          · exact Leaves.after (y := .fastSign ..) (Ne.symm e) m z h
        · by_cases e : c j' = c j
          · rw [e]; exact givesM_after ⟨.refl _, (wave_run h).1, trivial⟩
          · exact Leaves.wave e m z h)
    have link : Gives (midMode g) q m z₁ fun r m' z' => ∀ y ∈ r.getRight?, let w : SessionRecord G := ⟨br, c, ts, msg, p, y.2.2, a.fast⟩
        (w.fast = false → Six w key i I m' z') ∧ (w.fast = true → Four w i I m' z') := by
      rw [← hq]
      cases fa : a.fast
      · rw [if_neg nofun]
        refine (late_ruleL (d := dOn br.task br.rounds ({ request := (ts, msg) } :: br.late)) (pre := []) hG (through_stays hG _ κ)
          (snap_stays hG key _) (fun l m z c _ hz th h => snap_of hG ht pa.ok.1 pa.ok.2.1 pa.rid (by simp [two]) hz th h) _ hz₁
          (by simp only [drop_wave']; exact door_waveL hG (through_stays hG _ κ) hz₁ th₁ ts msg rest₁) (brief_top _) (absurd rfl) (.inr (signing_flies ..))).mono
          fun r _ _ h y hy => ⟨fun _ => ?_, nofun⟩
        obtain ⟨-, full, pt, h1, h2⟩ := h.2 y hy
        exact ⟨y.1, full, pt, fun e => (h2 e).1, fun e j hj => ⟨_, h1 e j hj⟩⟩
      rw [if_pos rfl, drop_map]
      refine Gives.map ((short_ruleL (I := I) (d := dOn br.task br.rounds ({ request := (ts, msg), fast := true } :: br.late)) (pre := []) hG _ _ hz₁ (by
        simp only [drop_brief']; exact door_brief hG hz₁ ts msg rfl a.plus fun j hj => rest₁ j (Leaves.among_sub sub hj))
        (.inr ⟨_, _, by rw [short_eq]; rfl⟩)).mono fun ⟨y, l⟩ _ _ h r hr => ?_)
      cases y <;> cases hr
      exact ⟨nofun, fun _ => h rfl⟩
    refine Gives.bind (((((link.and kept).and ((through_stays hG _ κ).gives hz₁ th₁)).and ((deposits_stay hG _ I).gives hz₁
      ((deposits_stay hG _ I).free hf ⟨hz, dp⟩).2)).both reached_steadyM hz₁ fun r m₂ z₂ hz₂ ⟨⟨⟨h, rest₂⟩, th₂⟩, dp₂⟩ => ?_))
    rcases r with f | r
    · exact Gives.pure nofun
    have k₂ : Keeps' ⟨br, c, ts, msg, p, r.2.2, a.fast⟩ m₂ z₂ := ⟨key, i, κ, I, pa, po, open', th₂, (rest₂ j₀ hj₀).imp fun _ h => h.1, dp₂, h r rfl⟩
    refine Gives.bind (p := askCorrupt {}) (((k₂.carry hG hz₂ fun _ _ _ _ _ _ _ => Leaves.hear _).and (Gives.hear (Q := fun _ m' z' => m' = m₂ ∧ Free (midMode g) m₂ z₂ z')
      fun _ _ hf => ⟨rfl, hf⟩)).mono ?_)
    rintro s _ z₃ ⟨k₃, rfl, hf⟩
    have hz₃ := reached_steadyM.free hf hz₂
    have rest₃ (j) (hj : j ∈ br.task.parties \ G.corrupt) : At I (dOn br.task br.rounds br.late) none j (c j) _ z₃ :=
      (rest₂ j hj).keep (free_passed hG hz₂ hf) (spares_freeM hf) (List.Subset.refl _) (rest₂ j hj).choose_spec.2.1
    refine Gives.bind (((ih hz₃ po' ((through_stays hG _ κ).free hf ⟨hz₂, th₂⟩).2 rest₃ ((deposits_stay hG _ I).free hf ⟨hz₂, dp₂⟩).2).and
      (k₃.carry hG hz₃ fun I' l l' j x hx P => leaves_of_map (drop_waves _ _ _ _ _ _ _ _ ▸ Leaves.waves i S (fun j' hj' e => ?_) n _ _))).mono
        fun q _ _ h => Gives.pure fun w hw => (List.mem_cons.1 hw).elim (fun e => e ▸ h.2) (h.1 w))
    obtain ⟨_, -, -, a₁, h₁, -, -, d₁, -⟩ := rest₃ j' hj'
    obtain ⟨_, -, -, a₂, h₂, -, -, d₂, -⟩ := hx
    cases (e ▸ h₁).symm.trans h₂
    have := congrArg (·.past.length) (d₁.symm.trans d₂)
    simp [dOn, dAt, SessionRecord.«at»] at this
    omega
def AllKept (l : List (SessionRecord G)) (m : CoordRuns G) (z : St (Mid G g)) : Prop :=
  ∀ w ∈ l, w.batch.task.slots = 0 → Disjoint w.batch.task.rounders G.corrupt → Keeps' w m z
theorem batch_ruleL (hG : G.Ok) (hz : Reached z) {S : List (Party G)} {i} (hi : i ∈ S) (key K n) :
    Gives (midMode g) (forgetCommands (Recording.batch S i key K n)) m z fun y m' z' => AllKept y.2 m' z' := by
  obtain ⟨t, ht⟩ : ∃ t : Task G, t = .batch S.toFinset key K := ⟨_, rfl⟩
  rw [Recording.batch, ← ht, drop_bind, drop_early]
  by_cases good : t.slots = 0 ∧ Disjoint t.rounders G.corrupt
  swap
  · refine Gives.bind (gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨κ, h, c⟩
    · exact Gives.pure nofun
    dsimp only
    rw [drop_bind]
    refine Gives.bind (gives_any.mono fun y _ _ _ => ?_)
    rcases y with y | ⟨_ | p, c, l⟩
    · exact Gives.pure nofun
    · exact Gives.pure nofun
    · exact (waves_task _ _ _ _ _ _ _ _ _).mono fun _ _ _ h w hw h1 h2 => absurd (by rw [h w hw] at h1 h2; exact ⟨h1, h2⟩) good
  obtain ⟨h0, hon⟩ := good
  have io : i ∈ t.parties := by rw [ht]; exact List.mem_toFinset.2 hi
  have ne : (t.parties \ G.corrupt).Nonempty := by
    obtain ⟨j, l, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ((mem_sort (· ≤ ·)).2 io))
    exact ⟨j, mem_sdiff.2 ⟨(mem_sort (· ≤ ·)).1 (e ▸ List.mem_cons_self), disjoint_left.1 hon (by simp [Task.rounders, show t.holders = t.parties by rw [ht] at h0 ⊢; rcases K with ⟨_, _ | _, _⟩; exacts [rfl, nomatch h0], e])⟩⟩
  by_cases ok : t.Ok
  swap
  · refine Gives.bind ((early_bad hG ok ne key i).mono fun y _ _ h => ?_)
    rcases y with y | y
    · exact Gives.pure nofun
    · cases h
  have hb : t.Batch := ⟨ok, _, _, _, ht⟩
  have ha : t.afterCommit = t := Task.after_plain h0
  refine Gives.bind (((earlyAll G _ (midMode g) t m z hG (planned G hG) hb (midCore hG hz).1 key i (absurd h0)).and
    (early_word h0 key _ {} 0 m z nofun)).both reached_steadyM hz fun y m₁ z₁ hz₁ ⟨⟨_, h⟩, wd⟩ => ?_)
  rcases y with y | ⟨κ, h', c⟩
  · exact Gives.pure nofun
  obtain ⟨I, hI⟩ : ∃ I, (dOn t h' []).sid = some I := by
    obtain ⟨y, l, e⟩ := List.exists_cons_of_ne_nil h.1.some
    simp [dOn, Transcript.sid, e]
  dsimp only
  rw [drop_bind, ha, if_pos h0]
  refine Gives.bind ((late_ruleL (N := 2) (t := t) (I := I) (d := dOn t h' []) (pre := []) (Φ := fun _ _ => True) hG (through_stays (t := t) hG h' κ)
    (fun _ x z h r hr => ⟨reached_steadyM x z h.1 r hr, trivial⟩) (fun _ _ _ _ _ _ _ _ => trivial) _ hz₁
    (by simp only [drop_reply']; exact door_passL hG hb h0 hz₁ h.1 h.2 hI) (brief_load _ _ _ _ _) (absurd rfl) (.inr (loading_flies ..))).both reached_steadyM hz₁
    fun y m₂ z₂ hz₂ ⟨_, h₂⟩ => ?_)
  rcases y with y | ⟨_ | p, c', l⟩
  · exact Gives.pure nofun
  · exact Gives.pure nofun
  obtain ⟨th, full, pt, -, h₃⟩ := h₂ _ rfl
  obtain ⟨l3, rfl, p1, p2, p3⟩ := path_load io pt
  exact (waves_ruleL (br := ⟨t, h', l, κ.revealed⟩) hG ⟨⟨_, _, ht⟩, ⟨ok, h0, io⟩, rfl, hI, wd _ rfl, l3⟩ _ n hz₂
    ⟨p1, p2, fun τ => .inr (congrFun p3 τ)⟩ th (fun j hj => by simpa [dAt, dOn, BatchRecord.late] using ((h₃ rfl).2 j hj).1) fun j hj sn hs =>
      let ⟨no, h1, _, h2⟩ := ((h₃ rfl).2 j (sdiff_subset_sdiff (Task.among_old t sdiff_subset) subset_rfl hj)).2 rfl (mem_sdiff.1 hj).1 (by simp [l3]) sn hs
      ⟨no, h1, _, h2⟩).mono
    fun _ _ _ h w hw _ _ => h w hw
end MoulinHelped.Live
