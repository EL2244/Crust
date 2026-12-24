import Refine.GraupelReshare.Proof.GameAct
import Refine.GraupelReshare.Proof.GameSign
import Refine.GraupelReshare.Proof.GameStart
import Refine.GraupelReshare.Proof.GameRounds
/-! # The game on the crates' calls against the model's game, move by move -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
open Refine.Graupel.Deployment (fixed_map')
variable {gC : Config (D.schemeWith (D.step W))} {w : D.Record} {gM : Config D.model}

theorem allowsC (v : Log (D.schemeWith (D.step W))) (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Sent) :
    (D.modelWith (D.step W)).allows v i r x ↔ D.Capped (x.getLeft?.toList ++ commandsOf v) := by
  refine iff_of_eq (congrArg (fun f => D.Capped (x.getLeft?.toList ++ v.events.filterMap f)) (funext fun e => ?_))
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> rfl

/-- Both games take a step. -/
theorem link_step (h : D.Link W gC w gM) (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Sent)
    (x' : Command D.τ ⊕ Input ⊕ Msg Capsule) (a : D.Outcome) (b : ((Output ⊕ Reply Capsule) × List (Note D.τ)) × D.model.State)
    (w' : D.Record) (hf : Leaves w w' i r) (hcmd : w'.commands = x.getLeft?.toList ++ w.commands) (hcap : D.Capped w'.commands)
    (hn : a.1.2 = b.1.2)
    (hx : (∃ c c', x = .inl c ∧ x' = .inl c' ∧ (¬ ∃ t, gC.log.Started i r t) ∧ (c' = c ∨ c' = dummy ∧ a.1.2 = [] ∧ w'.Dead i r)) ∨
      ∃ y y', x = .inr y ∧ x' = .inr y' ∧ (∃ t, gC.log.Started i r t) ∧ ¬ w.Dead i r)
    (hp : D.SeatRel W i a.2 b.2 w' (update (fun r => ∃ c, gC.log.Started i r c) r True))
    (h2 : ∀ o y, x' = .inr (.inl (.openers o)) → b.1.1 = .inl (.valueShares y) → ∃ m, x = .inr (.bytes (byParty o)) ∧ a.1.1 = some m)
    (h3 : ∀ v y, x' = .inr (.inl (.values v)) → b.1.1 = .inl (.responseShares y) →
      (∃ m, x = .inr (.bytes (valuesBytes v)) ∧ a.1.1 = some m) ∧ w'.Dead i r) :
    D.Link W ⟨gC.log.add (.step i r x a.1.1 a.1.2), update gC.state i a.2, gC.shared⟩ w'
      ⟨gM.log.add (.step i r x' b.1.1 b.1.2), update gM.state i b.2, gM.shared⟩ := by
  have sC := started_add (S := D.schemeWith (D.step W)) gC.log i r x a.1.1 a.1.2
  have sM := started_add (S := D.model) gM.log i r x' b.1.1 b.1.2
  have nC := noted_add (S := D.schemeWith (D.step W)) gC.log i r x a.1.1 a.1.2
  have nM := noted_add (S := D.model) gM.log i r x' b.1.1 b.1.2
  have cC := commandsOf_add (S := D.schemeWith (D.step W)) gC.log i r x a.1.1 a.1.2
  have cM := commandsOf_add (S := D.model) gM.log i r x' b.1.1 b.1.2
  have ended (h4 : w.Dead i r) (h5 : ∃ c, gC.log.Started i r c) : False := by
    rcases hx with ⟨c, c', -, -, hs, -⟩ | ⟨_, _, -, -, -, hd⟩
    exacts [hs h5, hd h4]
  refine ⟨h.pub, fun j => ?_, fun j => ?_, ?_, hcap, ?_, fun j q => ?_, fun j q c => ?_, fun j q c => ?_,
    fun j q y => ?_, fun j q y => ?_, fun j hj => ?_, fun j q o y he => ?_, fun j q v y he => ?_,
    fun j q o y v y' he he' => ?_⟩
  · rw [hf.corrupt]; exact (corrupt_add _ _ _ _ _ _ j).trans (h.corruptC j)
  · rw [hf.corrupt]; exact (corrupt_add _ _ _ _ _ _ j).trans (h.corruptM j)
  · rw [hcmd, h.commands]; exact cC.symm
  · refine cC ▸ cM ▸ ?_
    rcases hx with ⟨c, c', rfl, rfl, -, e⟩ | ⟨y, y', rfl, rfl, -⟩
    · exact .cons (e.imp id (·.1)) h.modelCommands
    · exact h.modelCommands
  · simp only [sC, sM, exists_or, h.started]
    rcases hx with ⟨c, c', rfl, rfl, -⟩ | ⟨y, y', rfl, rfl, -⟩
    · exact or_congr_left ⟨fun ⟨_, e⟩ => ⟨c', e.1, e.2.1, rfl⟩, fun ⟨_, e⟩ => ⟨c, e.1, e.2.1, rfl⟩⟩
    · simp
  · rw [sC, sM]
    rintro (⟨rfl, rfl, e⟩ | hs)
    · rcases hx with ⟨c₀, c', rfl, rfl, -, e'⟩ | ⟨y, y', rfl, rfl, -⟩
      · obtain rfl : c' = c := Sum.inl.inj e
        rcases e' with rfl | e'
        exacts [.inl (.inl ⟨rfl, rfl, rfl⟩), .inr e'.1]
      · exact absurd e (by simp)
    · exact (h.startedM j q c hs).imp .inr id
  · rw [sC, sM]
    simp only [nC]
    rintro (⟨rfl, rfl, e⟩ | hs)
    · rcases hx with ⟨c₀, c', rfl, rfl, hs, e'⟩ | ⟨y, y', rfl, rfl, -⟩
      · obtain rfl : c₀ = c := Sum.inl.inj e
        rcases e' with rfl | e
        · exact .inl (.inl ⟨rfl, rfl, rfl⟩)
        refine .inr ⟨fun y hy => ?_, e.2.2⟩
        rcases hy with ⟨-, -, hy⟩ | hy
        · simp [e.2.1] at hy
        · exact hs (h.notedStarted _ _ y hy)
      · exact absurd e (by simp)
    · refine (h.startedC j q c hs).imp .inr fun ⟨hn', d⟩ => ?_
      have ne : ¬ (j = i ∧ q = r) := fun ⟨e1, e2⟩ => ended (e1 ▸ e2 ▸ d) ⟨c, e1 ▸ e2 ▸ hs⟩
      exact ⟨fun y hy => hy.elim (fun e => ne ⟨e.1, e.2.1⟩) (hn' y), hf.dead ne d⟩
  · rw [nC, nM, h.noted, hn]
  · rw [nC]
    simp only [sC]
    rintro (⟨rfl, rfl, hy⟩ | hy)
    · rcases hx with ⟨c₀, c', rfl, -⟩ | ⟨_, _, -, -, hs, -⟩
      · exact ⟨c₀, .inl ⟨rfl, rfl, rfl⟩⟩
      · exact hs.imp fun _ => .inr
    · exact (h.notedStarted j q y hy).imp fun _ => .inr
  · by_cases e : j = i
    · subst e
      have es : (fun q => ∃ c, (gC.log.add (.step j r x a.1.1 a.1.2)).Started j q c) =
          update (fun r => ∃ c, gC.log.Started j r c) r True := by
        funext q
        simp only [sC, exists_or]
        by_cases hq : q = r
        · subst hq
          rcases hx with ⟨c₀, c', rfl, -⟩ | ⟨_, _, -, -, hs, -⟩
          · simp
          · simp [hs]
        · simp [hq]
      simp only [update_self]
      rw [es]
      exact hp
    · simp only [update_of_ne e, sC, e, false_and, false_or]
      exact (h.parties j fun c => hj ((hf.corrupt j).2 c)).frame hf e
  · rcases List.mem_cons.1 he with e | he
    · obtain ⟨rfl, rfl, e1, e2, e3⟩ := Event.step.inj e
      obtain ⟨m, rfl, e4⟩ := h2 o y e1.symm e2.symm
      exact ⟨m, List.mem_cons.2 (.inl (by rw [e4, hn, ← e3]))⟩
    · exact (h.second j q o y he).imp fun _ => List.mem_cons_of_mem _
  · simp only [sC]
    rcases List.mem_cons.1 he with e | he
    · obtain ⟨rfl, rfl, e1, e2, -⟩ := Event.step.inj e
      refine ⟨(h3 v y e1.symm e2.symm).2, ?_⟩
      rcases hx with ⟨c, c', -, rfl, -⟩ | ⟨_, _, -, -, hs, -⟩
      · cases e1
      · exact hs.imp fun _ => .inr
    · obtain ⟨h4, h5⟩ := h.last j q v y he
      exact ⟨hf.dead (fun ⟨e1, e2⟩ => ended (e1 ▸ e2 ▸ h4) (e1 ▸ e2 ▸ h5)) h4, h5.imp fun _ => .inr⟩
  · rcases List.mem_cons.1 he with e | g <;> rcases List.mem_cons.1 he' with e' | g'
    · cases (Event.step.inj (e.trans e'.symm)).2.2.1
    · obtain ⟨rfl, rfl, -⟩ := Event.step.inj e
      exact (ended (h.last _ _ v y' g').1 (h.last _ _ v y' g').2).elim
    · obtain ⟨rfl, rfl, e1, e2, e3⟩ := Event.step.inj e'
      obtain ⟨⟨m', rfl, e4⟩, -⟩ := h3 v y' e1.symm e2.symm
      obtain ⟨m, hm⟩ := h.second _ _ o y g
      refine ⟨m, m', ?_⟩
      rw [Log.add, e4, hn, ← e3]
      exact .cons_cons _ (List.singleton_sublist.2 hm)
    · exact (h.both j q o y v y' g g').imp fun _ => .imp fun _ => .cons _

/-- The machine takes a message, and the model's game does not move. -/
theorem link_local (h : D.Link W gC w gM) (i : Seat D.L) (r : ℕ) (x : Sent) (m : D.Machine) (w' : D.Record)
    (hf : Leaves w w' i r) (hcmd : w'.commands = w.commands) (hd : w.Dead i r → w'.Dead i r)
    (hp : D.SeatRel W i m (gM.state i) w' fun r => ∃ c, gC.log.Started i r c) :
    D.Link W ⟨gC.log.add (.step i r (.inr x) none []), update gC.state i m, gC.shared⟩ w' gM := by
  have sC : ∀ j q c, (gC.log.add (.step i r (.inr x) none [])).Started j q c ↔ gC.log.Started j q c := fun j q c => by
    simpa using started_add (S := D.schemeWith (D.step W)) gC.log i r (.inr x) none [] j q c
  have nC : ∀ j q y, (gC.log.add (.step i r (.inr x) none [])).Noted j q y ↔ gC.log.Noted j q y := fun j q y => by
    simpa using noted_add (S := D.schemeWith (D.step W)) gC.log i r (.inr x) none [] j q y
  have dead {j q} (d : w.Dead j q) : w'.Dead j q := by
    by_cases e : j = i ∧ q = r
    · obtain ⟨rfl, rfl⟩ := e; exact hd d
    · exact hf.dead e d
  refine ⟨h.pub, fun j => ?_, fun j => (h.corruptM j).trans (hf.corrupt j).symm, hcmd ▸ h.commands, hcmd ▸ h.capped,
    h.modelCommands, fun j q => ?_, fun j q c => ?_, fun j q c => ?_, fun j q y => ?_, fun j q y => ?_, fun j hj => ?_,
    fun j q o y he => (h.second j q o y he).imp fun _ => List.mem_cons_of_mem _, fun j q v y he => ?_,
    fun j q o y v y' he he' => (h.both j q o y v y' he he').imp fun _ => .imp fun _ => .cons _⟩
  · rw [hf.corrupt]; exact (corrupt_add _ _ _ _ _ _ j).trans (h.corruptC j)
  · simp only [sC]; exact h.started j q
  · simp only [sC]; exact h.startedM j q c
  · simp only [sC, nC]; exact fun hs => (h.startedC j q c hs).imp id (.imp id dead)
  · simp only [nC]; exact h.noted j q y
  · simp only [sC, nC]; exact h.notedStarted j q y
  · simp only [sC]
    by_cases e : j = i
    · subst e; simpa only [update_self] using hp
    · simp only [update_of_ne e]
      exact (h.parties j fun c => hj ((hf.corrupt j).2 c)).frame hf e
  · simp only [sC]
    exact ⟨dead (h.last j q v y he).1, (h.last j q v y he).2⟩

/-- A forwarded step, by its kind. -/
theorem seat_forward (hP : Parties) (hR : Participants) {s m x started r z y next} (h : D.SeatRel W s m x w started)
    (ha : act w s r z = .forward y next) (hs : z.isLeft ↔ ¬ started r) :
    Coupled (D.Same W s r w started next) 1 0 ((unif Seed).map (D.step W s r z · m)) ((unif Seed).map (D.modelStep W x r y)) := by
  rcases (act_forward ha).2 with ⟨c, rfl, -⟩ | ⟨b, y', rfl, -⟩
  · cases hq : D.request w.pub.1.pk c
    exacts [D.sign_command W h hP c (hs.1 rfl) hq ha, D.start_command W h hR c (hs.1 rfl) _ hq ha]
  · have hs : started r := by simpa using hs
    by_cases hr : w.runs s r = none
    exacts [D.sign_bytes W h hP b hs hr ha, D.round_bytes W h hR b hs hr ha]

/-- **One move.** -/
theorem move_coupled (hP : Parties) (hR : Participants) (x : D.Moves) (gC : Config (D.schemeWith (D.step W))) (w : D.Record)
    (gM : Config D.model) (h : D.Link W gC w gM) :
    Coupled (fun r r' => r.1 = r'.1 ∧ D.Link W r.2 r'.2.1 r'.2.2) 1 0 (D.hostC W x gC) (D.hostM W x (w, gM)) := by
  have stay {R : Type} (y : R) : Coupled (fun r (r' : R × D.Record × Config D.model) =>
      r.1 = r'.1 ∧ D.Link W r.2 r'.2.1 r'.2.2) 1 0 (.pure (y, gC)) (.pure (y, w, gM)) := .pure ⟨rfl, h⟩
  rcases x with z | ⟨i, r, x⟩ | i | ⟨_, y⟩
  · exact stay _
  swap
  · rw [hostC_corrupt]; exact stay _
  swap
  · exact y.elim
  unfold hostM
  rw [host_act, hostC_step]
  cases ha : act w i r x with
  | refuse =>
    rw [if_neg]
    · exact stay _
    rintro ⟨h1, h2, -⟩
    rcases act_refuse ha with ⟨c, rfl, hc⟩ | ⟨-, hc⟩
    exacts [hc (h.commands ▸ (D.allowsC W _ _ _ _).1 h2), h1 ((h.corruptC i).2 hc)]
  | silent w' =>
    obtain ⟨⟨z, rfl⟩, hi, hf, hc, hd⟩ := act_silent ha
    have hk (seed : Seed) : (D.step W i r (.inr z) seed (gC.state i)).1 = (none, []) ∧
        D.SeatRel W i (D.step W i r (.inr z) seed (gC.state i)).2 (gM.state i) w' fun r => ∃ c, gC.log.Started i r c := by
      by_cases e : (∃ d, z = .offer d) ∨ w.runs i r ≠ none
      · exact D.run_silent W (h.parties i hi) hR z e ha seed
      · rw [not_or, not_exists, not_not] at e
        exact D.sign_silent W (h.parties i hi) hP z e.1 e.2 ha seed
    rw [if_pos ⟨fun h1 => hi ((h.corruptC i).1 h1), (D.allowsC W _ _ _ _).2 (h.commands ▸ h.capped), fun e => absurd e (by simp)⟩]
    show Coupled _ 1 0 _ (PMF.pure (some (none, []), w', gM))
    rw [← PMF.map_const (unif Seed)]
    refine Coupled.map ((Coupled.refl _).mono (fun s _ _ => ⟨congrArg some (hk s).1, ?_⟩) le_rfl le_rfl)
    have := D.link_local W h i r z _ w' hf hc hd (hk s).2
    simp only [(hk s).1]
    exact this
  | forward y next =>
    obtain ⟨hf, hx⟩ := act_forward ha
    dsimp only
    rw [serve_map, serve_call, fixed_map', fixed_map', PMF.map_comp]
    by_cases hg : w.corrupt i ∨ x.isLeft ∧ ∃ t, gC.log.Started i r t
    · have yl : x.isLeft → y.isLeft := fun e => by
        rcases hx with ⟨c, -, -, rfl | ⟨rfl, -⟩⟩ | ⟨b, _, rfl, -⟩
        exacts [rfl, rfl, by simp at e]
      rw [if_neg, D.answerM_neg]
      · erw [PMF.pure_map]; exact stay _
      · rintro ⟨h1, -, h3⟩
        rcases hg with hg | ⟨hl, hg⟩
        · exact h1 ((h.corruptM i).2 hg)
        · obtain ⟨t, ht⟩ := (h.started i r).1 hg
          exact h3 (yl hl) t ht
      · rintro ⟨h1, -, h3⟩
        rcases hg with hg | ⟨hl, t, ht⟩
        exacts [h1 ((h.corruptC i).2 hg), h3 hl t ht]
    rw [not_or, not_and] at hg
    have hp := h.parties i hg.1
    have hs : x.isLeft ↔ ¬ ∃ t, gC.log.Started i r t := ⟨hg.2, fun e => by
      rcases hx with ⟨c, rfl, -⟩ | ⟨b, _, rfl, -, -, hd⟩
      exacts [rfl, (hd (hp.dead e)).elim]⟩
    have hcap : D.Capped (x.getLeft?.toList ++ w.commands) := by
      rcases hx with ⟨c, rfl, hc, -⟩ | ⟨b, _, rfl, -⟩
      exacts [hc, h.capped]
    have hM : ¬ gM.log.Corrupt i ∧ D.rules.allows gM.log i r y ∧ (y.isLeft → ∀ t, ¬ gM.log.Started i r t) := by
      refine ⟨fun e => hg.1 ((h.corruptM i).1 e), D.allows_of _ _ _ _ (D.capped_of ?_ hcap), fun e t ht => ?_⟩
      · rw [h.commands]
        rcases hx with ⟨c, rfl, -, rfl | ⟨rfl, -⟩⟩ | ⟨b, _, rfl, rfl, -⟩
        exacts [.cons (.inl rfl) h.modelCommands, .cons (.inr rfl) h.modelCommands, h.modelCommands]
      · rcases hx with ⟨c, rfl, -⟩ | ⟨b, _, -, rfl, -⟩
        · exact hg.2 rfl ((h.started i r).2 ⟨t, ht⟩)
        · simp at e
    rw [if_pos ⟨fun e => hg.1 ((h.corruptC i).1 e), (D.allowsC W _ _ _ _).2 (h.commands ▸ hcap), fun e t ht => hg.2 e ⟨t, ht⟩⟩,
      D.answerM_pos W i r y gM hM]
    refine Eq.mpr (congrArg (Coupled _ 1 0 _) (PMF.map_comp _ _ _)) ?_
    refine Coupled.map ((D.seat_forward W hP hR hp ha hs).of_map.mono (fun s s' e => ⟨congrArg some e.1, ?_⟩) le_rfl le_rfl)
    have hn : (D.step W i r x s (gC.state i)).1.2 = (D.modelStep W (gM.state i) r y s').1.2 := congrArg Prod.snd e.1
    refine D.link_step W h i r x y (D.step W i r x s (gC.state i)) (D.modelStep W (gM.state i) r y s') _ (hf _).1 (hf _).2
      ((hf _).2 ▸ hcap) hn ?_ e.2 (fun o v e1 e2 => ?_) fun v u e1 e2 => ?_
    · rcases hx with ⟨c, rfl, -, rfl | ⟨rfl, hd⟩⟩ | ⟨b, y', rfl, rfl, -, hd⟩
      · exact .inl ⟨c, c, rfl, rfl, hg.2 rfl, .inl rfl⟩
      · exact .inl ⟨c, dummy, rfl, rfl, hg.2 rfl, .inr ⟨rfl, hn.trans rfl, hd _ (hp.dead (hg.2 rfl))⟩⟩
      · exact .inr ⟨_, y', rfl, rfl, by simpa using hs, hd⟩
    · subst e1
      rcases hx with ⟨c, -, -, e | ⟨e, -⟩⟩ | ⟨b, _, rfl, -⟩
      · cases e
      · cases e
      · obtain rfl := Sent.bytes.inj (D.openers_bytes W hp ha e2)
        exact ⟨_, rfl, (congrArg Prod.fst e.1).trans (by rw [e2]; rfl)⟩
    · subst e1
      rcases hx with ⟨c, -, -, e | ⟨e, -⟩⟩ | ⟨b, _, rfl, -⟩
      · cases e
      · cases e
      · obtain ⟨e3, hd⟩ := D.values_bytes W hp ha e2
        obtain rfl := Sent.bytes.inj e3
        exact ⟨⟨_, rfl, (congrArg Prod.fst e.1).trans (by rw [e2]; rfl)⟩, show (next _).Dead i r by rw [e2]; exact hd⟩

/-- **A whole run of the adversary.** -/
theorem run_coupled (hP : Parties) (hR : Participants) {α : Type} (p : Prog D.Moves Move.Reply α) (gC : Config (D.schemeWith (D.step W))) (w : D.Record)
    (gM : Config D.model) (h : D.Link W gC w gM) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ _ : ℕ, D.Link W r.2 r'.2.1 r'.2.2) 1 0
      (lawWith (D.hostC W) p gC) (lawWith (D.hostM W) p (w, gM)) := by
  have := Coupled.run (κ := 1) (δ := 0) (c := fun _ => 0) (Inv := fun _ (a : Config (D.schemeWith (D.step W))) (b : D.Record × Config D.model) => D.Link W a b.1 b.2) le_rfl
    (fun x s (t : D.Record × Config D.model) n _ hs => by simpa using D.move_coupled W hP hR x s t.1 t.2 hs) (p := p) (n := 0)
    (by induction p with
      | ret a => trivial
      | draw l k ih => exact fun b => ih b
      | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩) (s := gC) (t := (w, gM)) h
  simpa using this
end Deployment
end Refine.GraupelReshare
