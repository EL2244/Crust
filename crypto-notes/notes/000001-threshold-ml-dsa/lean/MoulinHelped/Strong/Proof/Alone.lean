import MoulinHelped.Strong.Proof.Simulated
import MoulinHelped.Strong.Witness.Frame
/-! # With no phase of six rounds, only short phases count -/
open Common Common.Hop Moulin Moulin.Proof
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset Function MoulinHelped Shared.Games
open MoulinMajority (Vals)
variable {G : Setup} {g : Oracles} {s s' : State G} {a : OnlineRun G} {c : ℕ} {β : Type}

abbrev Spare (p : PostCommit G β) : Prop := EveryL (fun _ => True) (fun x => ∀ key A m, x ≠ .spend key A m) p
theorem spare_listing (i s e x) : Spare (listing i s e x : PostCommit G _) := EveryL.map _ (EveryL.flight trivial)
theorem spare_batched (t i n x more) : Spare (openBatched (G := G) t i n x more) := by
  unfold openBatched
  exact EveryL.bind (EveryL.flight trivial) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => EveryL.bind (spare_listing ..) fun _ =>
    EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial
theorem spare_storing (s key share) : Spare (storing (G := G) s key share) := by
  unfold storing
  exact EveryL.bind (EveryL.ask (by rintro _ _ _ ⟨⟩)) fun _ => EveryL.bind (EveryL.flight trivial) fun _ => EveryL.ask (by rintro _ _ _ ⟨⟩)
theorem spare_tags (t i of n x s more) : Spare (tagTest (G := G) t i of n x s more) := by
  have l (k : ℕ) (y : OutputShares → Vals) : Spare (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    EveryL.bind (EveryL.map _ (EveryL.flight trivial)) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial
  exact EveryL.bind (l ..) fun _ => EveryL.bind (l ..) fun _ => EveryL.bind (l ..) fun _ => EveryL.bind (l ..) fun _ => EveryL.require _
theorem spare_flow (e : Entry G) : Spare e.flow := by
  unfold Entry.flow; split <;> refine EveryL.map _ ?_
  · unfold keygenFinish openChecked
    exact EveryL.bind (EveryL.flight trivial) fun _ => EveryL.bind (EveryL.bind (spare_listing ..) fun _ => EveryL.bind (EveryL.fitted _ _ _) fun _ => trivial)
      fun _ => EveryL.bind (EveryL.ask (by rintro _ _ _ ⟨⟩)) fun _ => EveryL.bind (EveryL.ask (by rintro _ _ _ ⟨⟩)) fun _ => EveryL.bind (spare_batched ..) fun _ =>
        EveryL.bind (EveryL.require _) fun _ => EveryL.bind (EveryL.require _) fun _ => EveryL.bind (spare_tags ..) fun _ => spare_storing ..
  · unfold openMaskedKey
    exact EveryL.bind (spare_batched ..) fun _ => EveryL.bind (EveryL.ask (by rintro _ _ _ ⟨⟩)) fun _ => trivial
  · unfold resharing
    exact EveryL.bind (EveryL.flight trivial) fun _ => EveryL.bind (EveryL.require _) fun _ => EveryL.bind (spare_tags ..) fun _ => spare_storing ..
theorem spare_head {P : PostCommit G β} (h : Spare P) : Spare (P.head g) ∧ ∀ s : State G, (s.called g a P).sessions = s.sessions := by
  induction P with
  | ask x k ih => exact ⟨(ih _ (h.2 _)).1, fun s => ((ih _ (h.2 _)).2 _).trans (by cases x <;> first | rfl | exact (h.1 _ _ _ rfl).elim)⟩
  | _ => exact ⟨h, fun _ => rfl⟩
theorem spare_short (t i p ts mu w) : Spare (shortGv (G := G) t i p ts mu w) := by
  refine ⟨nofun, fun _ => ?_⟩
  dsimp only; split_ifs
  exacts [⟨trivial, fun _ _ => ⟨trivial, fun _ _ => ⟨trivial, fun _ _ => trivial⟩⟩⟩, trivial]
/-- Each session began a short phase, and no waiting run will begin another. -/
structure Short (s : State G) : Prop where
  began : ∀ y ∈ s.sessions, (y.2.1.past.headD {}).fast = true
  runs : ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Spare (k r l)
  waits : ∀ y ∈ s.fast.waits, ∀ r, Spare (y.2 r 0)
theorem Short.ends (h : Short s) (ha : s.runs[c]? = some a) (hw : a.wait = none) {P} (hP : Spare P) : Short (s.ends g c a P).2 := by
  obtain ⟨hd, ss⟩ := spare_head (g := g) (a := a) hP
  have r := called_runs g s a P
  refine ⟨?_, ?_, by rw [ends_waits]; exact h.waits⟩ <;> unfold State.ends <;> dsimp only <;> split
  iterate 3 exact ss s ▸ h.began
  · rename_i f k e
    exact fun b hb => (List.mem_or_eq_of_mem_set hb).elim (fun m => h.runs b (r ▸ m)) (by rintro rfl _ ⟨⟩; exact (e ▸ hd).2)
  · intro b hb
    rw [List.modify_eq_set_getElem?, r, ha] at hb
    exact (List.mem_or_eq_of_mem_set hb).elim (h.runs b) (by rintro rfl k hk; cases hw.symm.trans hk)
  · exact r ▸ h.runs
theorem Short.briefly {P : PostCommit G Unit} {y} (b : ∀ y ∈ (s.called g a P).sessions, (y.2.1.past.headD {}).fast = true)
    (r : ∀ a ∈ s.runs, ∀ k ∈ a.wait, ∀ r l, Spare (k r l)) (wt : ∀ y ∈ s.fast.waits, ∀ r, Spare (y.2 r 0)) (ha : s.runs[c]? = some a)
    (hP : Spare (P.head g)) (hy : s.Briefly g c a P y) : Short y.2 := by
  have e := called_runs g s a P
  have sd := congrArg (·.waits) (foldl_did_side (g := g) (a := a) (P.asks g) s)
  unfold State.Briefly at hy; split at hy
  · rename_i f k q
    obtain ⟨v, s', ⟨_, _, _, _, -, rfl⟩, rfl⟩ := hy
    exact ⟨b, fun x hx => (List.mem_or_eq_of_mem_set hx).elim (fun m => r x (e ▸ m)) (by rintro rfl; exact r a (List.mem_of_getElem? ha)),
      List.forall_mem_cons.2 ⟨fun r => (q ▸ hP).2 r 0, fun y hy => wt y (sd ▸ hy)⟩⟩
  · subst hy; exact ⟨b, e ▸ r, fun y hy => wt y (sd ▸ hy)⟩
theorem Short.enter (h : Short s) (e : Entry G) : ∀ q ∈ (fixed g (State.enter realHooks e s)).support, Short q.2 := by
  intro q hq
  rw [enter_eq, Up.fixed_bind, PMF.mem_support_bind_iff] at hq
  obtain ⟨u, -, hq⟩ := hq
  rw [show (realHooks : Hooks G _) = plainHooks (fun _ => drawWideMask) State.padded from rfl, fixed_settle g _ _ _ (add_get ..), PMF.mem_support_pure_iff] at hq
  exact hq ▸ Short.ends (s := s.add (e.run s u)) ⟨h.began, fun b hb => (List.mem_append.1 hb).elim (h.runs b) fun m => List.mem_singleton.1 m ▸ nofun, h.waits⟩
    (add_get ..) rfl (spare_flow e)
theorem Short.answer (h : Short s) (x : OnlineMove G) (hx : ∀ c ts m, x ≠ .sign c ts m) : ∀ q ∈ (fixed g (State.answer realHooks x s)).support, Short q.2 := by
  intro q hq
  have same {β : Type} {y : β} {q : β × State G} (e : q ∈ (fixed g (pure (y, s) : Box.X _)).support) : Short q.2 := (PMF.mem_support_pure_iff ..).1 e ▸ h
  have put {c} {a b : OnlineRun G} (ha : s.runs[c]? = some a) (e : b.wait = none ∨ b.wait = a.wait) : ∀ x ∈ s.runs.set c b, ∀ k ∈ x.wait, ∀ r l, Spare (k r l) :=
    fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.runs x) (by
      rintro rfl k hk; exact e.elim (fun e => by cases e.symm.trans hk) fun e => h.runs a (List.mem_of_getElem? ha) k (e ▸ hk))
  rw [show (realHooks : Hooks G _) = plainHooks (fun _ => drawWideMask) State.padded from rfl] at hq
  cases x with
  | ora z => exact same hq
  | look => exact same hq
  | peek c r => rw [fixed_peek] at hq; exact same hq
  | sign c ts msg => exact (hx _ _ _ rfl).elim
  | fastSign c ts msg x =>
    rw [answer_brief] at hq; split at hq
    · exact same hq
    rename_i a ha; split at hq
    swap; · exact same hq
    rename_i pool hp; split_ifs at hq
    swap; · exact same hq
    have br := briefly_of g _ (fits_padded g) (briefed_get ..) x _ q hq
    rw [short_eq] at br
    refine Short.briefly (s := s.briefed c a pool ts msg) ?_ (fun b hb => (List.mem_append.1 hb).elim (put (b := a.left pool ts) ha (.inr rfl) b)
      fun m => by rw [List.mem_singleton.1 m]; rintro k ⟨⟩) h.waits (briefed_get ..) ?_ br
    exacts [List.forall_mem_cons.2 ⟨rfl, h.began⟩, And.intro trivial fun _ _ => spare_short ..]
  | fastNext c r x =>
    rw [answer_onward] at hq; split at hq
    swap; · exact same hq
    rename_i a k ha hw
    obtain ⟨hd, ss⟩ := spare_head (g := g) (a := a.on r) (h.waits _ (pair_of_lookup hw) r)
    exact Short.briefly (s := s.onward c a r) (by rw [ss]; exact h.began) (put (b := a.on r) ha (.inr rfl)) (fun y hy => h.waits y (List.mem_of_mem_filter hy)) (onward_get ha r) hd
      (briefly_of g _ (fits_padded g) (onward_get ha r) x _ q hq)
  | next c y p =>
    rw [answer_next] at hq; split at hq
    · exact same hq
    rename_i a ha
    have took : Short (s.put c (a.took y)) := ⟨h.began, put ha (.inl rfl), h.waits⟩
    split at hq
    · exact same hq
    · cases (PMF.mem_support_pure_iff ..).1 hq; exact took
    · rename_i P ht
      obtain ⟨k, hk, hP⟩ := take_wait ht
      obtain ⟨l, rfl⟩ := hP P rfl
      rw [fixed_settle g _ _ _ (put_get ha _), PMF.mem_support_pure_iff] at hq
      exact hq ▸ took.ends (put_get ha _) rfl (h.runs a (List.mem_of_getElem? ha) k hk y l)
theorem alone : Strong.ShortAlone := by
  intro G A ok hA
  have : ∀ z : Box.Ora, Countable z.Ans := fun z => by cases z <;> infer_instance
  have fix (g : Oracles) : fixed g ((game Strong.shortWins).play A) true = fixed g ((game (Strong.wins false)).play A) true := by
    rw [Strong.ends, Strong.ends]
    suffices k : ∀ (p : Prog (Move G) Move.Reply _), Law.Calls (· matches .online (.sign ..)) p 0 → ∀ z : Play G, Held z → Short z.2.1 →
        Hop.val (step Task.plan (at' Task.plan g)) (fun o z => paid g Strong.shortWins o z.2) p z =
          Hop.val (step Task.plan (at' Task.plan g)) (fun o z => paid g (Strong.wins false) o z.2) p z from
      k _ (hA ()) _ (held (g := g) ok ⟨[], .nil _⟩) ⟨nofun, nofun, nofun⟩
    intro p
    induction p with
    | ret o =>
      refine fun _ z _ S => (val_ret ..).trans (.trans ?_ (val_ret ..).symm)
      have e (k m) : (fun _ => Strong.shortReleases z.2.1 k m) = Strong.releases false z.2.1 k m := funext fun _ => congrArg Set.encard (Set.ext fun x =>
        exists_congr fun y => and_congr_right fun hy => and_congr_right fun _ => and_congr_right fun _ => and_iff_right (S.began y hy))
      simp only [paid, Strong.shortWins, Strong.wins, e]
    | draw q k ih => exact fun n z H S => (val_draw ..).trans (.trans (Up.mean_congr _ fun b hb => ih b (n b hb) z H S) (val_draw ..).symm)
    | ask x k ih =>
      refine fun n z H S => (val_ask ..).trans (.trans (Up.mean_congr _ fun r hr => ih r.1 (by simpa using n.2 r.1) r.2 (held_step ok H hr) ?_) (val_ask ..).symm)
      obtain ⟨w, s, b⟩ := z; obtain ⟨r, y⟩ := r
      rcases step_cases ok H.sane hr with ⟨w', rfl, -⟩ | ⟨u, rfl, q, hq, rfl⟩ | ⟨w', a, κ, I, P, q, hq, rfl⟩
      exacts [S, S.answer u (by rintro c ts m rfl; exact absurd n.1 (Nat.not_succ_le_zero 0)) q hq, S.enter _ q hq]
  have l := lazy_le Box.Ora.law _ ((game (Strong.wins false)).play A) (pure false) 1 0 fun g => (fix g).le.trans (by simp)
  rw [Strong.forgery, chance_eq, chance_eq]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) (l.trans (by simp [lazy_pure]; exact le_rfl))
end MoulinHelped.Witness.More
