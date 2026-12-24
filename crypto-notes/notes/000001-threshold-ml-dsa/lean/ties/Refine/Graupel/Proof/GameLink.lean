import Refine.Graupel.Proof.GameHost
/-! # The game on the crate's calls against the model's game, move by move -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust graupel _root_.Graupel Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (O : Table') {gC : Config (D.schemeWith (D.codeStep O))} {w : Record}
  {gM : Config (scheme D.F D.T D.N)}

theorem allowsC (v : Log (D.schemeWith (D.codeStep O))) (i : Party) (r : ℕ) (x : Command types ⊕ Option Bytes) :
    (D.modelWith (D.codeStep O)).allows v i r x ↔ Capped (x.getLeft?.toList ++ commandsOf v) := by
  refine iff_of_eq (congrArg (fun f => Capped (x.getLeft?.toList ++ v.events.filterMap f)) (funext fun e => ?_))
  rcases e with ⟨_, _, _ | _, _, _⟩ | _ <;> rfl

/-- Both games take a step. -/
theorem link_step (h : D.Link O gC w gM) (i : Party) (r : ℕ) (x : Command types ⊕ Option Bytes)
    (x' : Command types ⊕ Input) (a : D.Outcome) (b : (Output × List (Note types)) × State D.E) (w' : Record)
    (hc : w'.corrupt = w.corrupt) (ho : ∀ j ≠ i, w'.run j = w.run j ∧ w'.ready j = w.ready j)
    (hcmd : w'.commands = x.getLeft?.toList ++ w.commands) (hcap : Capped w'.commands) (hn : a.1.2 = b.1.2)
    (hx : (∃ c c', x = .inl c ∧ x' = .inl c' ∧ (¬ ∃ t, gC.log.Started i r t) ∧ (c' = c ∨ c' = dummy ∧ a.1.2 = [])) ∨
      ∃ y y', x = .inr y ∧ x' = .inr y' ∧ (∃ t, gC.log.Started i r t) ∧ a.1.2 = [])
    (hp : D.PartyRel O (gM.state i).secrets a.2 b.2 (w'.run i) (w'.ready i)
      (update (fun r => ∃ c, gC.log.Started i r c) r True))
    (hq : ∀ q ≠ r, w'.run i q = w.run i q) (hm : x.isRight → w.run i r ≠ .idle)
    (h2 : ∀ o y, x' = .inr (.openers o) → b.1.1 = .valueShares y → ∃ m, x = .inr (some (byParty o)) ∧ a.1.1 = some m)
    (h3 : ∀ v y, x' = .inr (.values v) → b.1.1 = .responseShares y →
      (∃ m, x = .inr (some (valuesBytes v)) ∧ a.1.1 = some m) ∧ w'.run i r = .idle) (hfile : w'.file = w.file) :
    D.Link O ⟨gC.log.add (.step i r x a.1.1 a.1.2), update gC.state i a.2, gC.shared⟩ w'
      ⟨gM.log.add (.step i r x' b.1.1 b.1.2), update gM.state i b.2, gM.shared⟩ := by
  have sC := started_add (S := D.schemeWith (D.codeStep O)) gC.log i r x a.1.1 a.1.2
  have sM := started_add (S := scheme D.F D.T D.N) gM.log i r x' b.1.1 b.1.2
  have nC := noted_add (S := D.schemeWith (D.codeStep O)) gC.log i r x a.1.1 a.1.2
  have nM := noted_add (S := scheme D.F D.T D.N) gM.log i r x' b.1.1 b.1.2
  have cC := commandsOf_add (S := D.schemeWith (D.codeStep O)) gC.log i r x a.1.1 a.1.2
  have cM := commandsOf_add (S := scheme D.F D.T D.N) gM.log i r x' b.1.1 b.1.2
  have ended (h4 : w.run i r = .idle) (h5 : ∃ c, gC.log.Started i r c) : False := by
    rcases hx with ⟨c, c', -, -, hs, -⟩ | ⟨_, _, rfl, -⟩
    exacts [hs h5, hm rfl h4]
  refine ⟨h.pub, fun j => ?_, fun j => ?_, ?_, hcap, ?_, fun j q => ?_, fun j q c => ?_, fun j q c => ?_,
    fun j q y => ?_, fun j q y => ?_, fun j hj => ?_, fun j q o y he => ?_, fun j q v y he => ?_,
    fun j q o y v y' he he' => ?_, fun j => ?_⟩
  · rw [hc]; exact (corrupt_add _ _ _ _ _ _ j).trans (h.corruptC j)
  · rw [hc]; exact (corrupt_add _ _ _ _ _ _ j).trans (h.corruptM j)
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
        refine .inr fun y hy => ?_
        rcases hy with ⟨-, -, hy⟩ | hy
        · simp [e.2] at hy
        · exact hs (h.notedStarted _ _ y hy)
      · exact absurd e (by simp)
    · refine (h.startedC j q c hs).imp .inr fun hn' y hy => ?_
      rcases hy with ⟨rfl, rfl, hy⟩ | hy
      · rcases hx with ⟨c₀, c', -, -, hs', -⟩ | ⟨_, _, -, -, -, e⟩
        · exact hs' ⟨c, hs⟩
        · simp [e] at hy
      · exact hn' y hy
  · rw [nC, nM, h.noted, hn]
  · rw [nC]
    simp only [sC]
    rintro (⟨rfl, rfl, hy⟩ | hy)
    · rcases hx with ⟨c₀, c', rfl, -⟩ | ⟨_, _, -, -, -, e⟩
      · exact ⟨c₀, .inl ⟨rfl, rfl, rfl⟩⟩
      · simp [e] at hy
    · exact (h.notedStarted j q y hy).imp fun _ => .inr
  · by_cases e : j = i
    · subst e
      simp only [update_self]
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
      rw [es]
      erw [update_self]
      exact hp.secrets.symm ▸ hp
    · simp only [update_of_ne e, (ho j e).1, (ho j e).2, sC, e, false_and, false_or]
      erw [update_of_ne e]
      exact h.parties j (hc ▸ hj)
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
      refine ⟨?_, h5.imp fun _ => .inr⟩
      by_cases e : j = i
      · subst e
        by_cases e' : q = r
        · exact (ended (e' ▸ h4) (e' ▸ h5)).elim
        · rw [hq q e', h4]
      · rw [(ho j e).1, h4]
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
  · rw [hfile, h.file j]
    by_cases e : j = i
    · subst e
      have e2 : (update gM.state j b.2 j : State D.E) = b.2 := update_self ..
      exact congrArg (fun s : State D.E => D.file s.secrets.table) (e2.trans rfl) ▸ (by rw [hp.secrets])
    · have e2 : (update gM.state i b.2 j : State D.E) = gM.state j := update_of_ne e ..
      exact congrArg (fun s : State D.E => D.file s.secrets.table) e2.symm
/-- The machine takes a message, and the model's game does not move. -/

theorem link_local (h : D.Link O gC w gM) (i : Party) (r : ℕ) (x : Option Bytes) (m : D.Machine) (w' : Record)
    (hc : w'.corrupt = w.corrupt) (ho : ∀ j ≠ i, w'.run j = w.run j ∧ w'.ready j = w.ready j)
    (hcmd : w'.commands = w.commands)
    (hp : D.PartyRel O (gM.state i).secrets m (gM.state i) (w'.run i) (w'.ready i) fun r => ∃ c, gC.log.Started i r c)
    (hq : ∀ q, w.run i q = .idle → w'.run i q = .idle) (hfile : w'.file = w.file) :
    D.Link O ⟨gC.log.add (.step i r (.inr x) none []), update gC.state i m, gC.shared⟩ w' gM := by
  have sC : ∀ j q c, (gC.log.add (.step i r (.inr x) none [])).Started j q c ↔ gC.log.Started j q c := fun j q c => by
    simpa using started_add (S := D.schemeWith (D.codeStep O)) gC.log i r (.inr x) none [] j q c
  have nC : ∀ j q y, (gC.log.add (.step i r (.inr x) none [])).Noted j q y ↔ gC.log.Noted j q y := fun j q y => by
    simpa using noted_add (S := D.schemeWith (D.codeStep O)) gC.log i r (.inr x) none [] j q y
  refine ⟨h.pub, fun j => ?_, fun j => hc ▸ h.corruptM j, hcmd ▸ h.commands, hcmd ▸ h.capped, h.modelCommands,
    fun j q => ?_, fun j q c => ?_, fun j q c => ?_, fun j q y => ?_, fun j q y => ?_, fun j hj => ?_,
    fun j q o y he => (h.second j q o y he).imp fun _ => List.mem_cons_of_mem _, fun j q v y he => ?_,
    fun j q o y v y' he he' => (h.both j q o y v y' he he').imp fun _ => .imp fun _ => .cons _, fun j => hfile ▸ h.file j⟩
  · rw [hc]; exact (corrupt_add _ _ _ _ _ _ j).trans (h.corruptC j)
  · simp only [sC]; exact h.started j q
  · simp only [sC]; exact h.startedM j q c
  · simp only [sC, nC]; exact h.startedC j q c
  · simp only [nC]; exact h.noted j q y
  · simp only [sC, nC]; exact h.notedStarted j q y
  · simp only [sC]
    by_cases e : j = i
    · subst e; simpa only [update_self] using hp
    · simp only [update_of_ne e, (ho j e).1, (ho j e).2]
      exact h.parties j (hc ▸ hj)
  · simp only [sC]
    refine ⟨?_, (h.last j q v y he).2⟩
    by_cases e : j = i
    · subst e; exact hq q (h.last _ q v y he).1
    · rw [(ho j e).1]; exact (h.last j q v y he).1

/-- The relay passes x' on. -/
theorem forward_law {R : Type} (i : Party) (r : ℕ) (x' : Command types ⊕ Input)
    (G : Move.Reply (S := scheme D.F D.T D.N) (.step i r x') → R × Record) :
    Common.fixed O ((fun r => (r.1.1, r.1.2, r.2)) <$> (G <$> call (Q := Move (scheme D.F D.T D.N)) (R := Move.Reply)
      (.step i r x')).serve (model D.F D.T D.N).answer gM) =
      (Common.fixed O ((model D.F D.T D.N).answer (.step i r x') gM)).map fun r => ((G r.1).1, (G r.1).2, r.2) := by
  rw [serve_map, serve_call, fixed_map', fixed_map', PMF.map_comp]; rfl

/-- A step that both games take. -/
theorem forward_coupled (hP : Parties) (h : D.Link O gC w gM) (i : Party) (r : ℕ) (hi : ¬ w.corrupt i)
    (x : Command types ⊕ Option Bytes) (x' : Command types ⊕ Input) (w₁ : Record)
    (h₁ : w₁ = { w with commands := x.getLeft?.toList ++ w.commands }) (hcap : Capped w₁.commands)
    (hx : Forwarded w i (fun r => ∃ c, gC.log.Started i r c) (w.run i) r x x') :
    Coupled (fun r r' => r.1 = r'.1 ∧ D.Link O r.2 r'.2.1 r'.2.2) 1 0 (D.hostC O (.step i r x) gC)
      ((Common.fixed O ((model D.F D.T D.N).answer (.step i r x') gM)).map fun y =>
        (y.1.map fun y => (reply (w.run i r).signers y.1, y.2), y.1.elim w fun y => w₁.next i r x' y.1, y.2)) := by
  have hp := h.parties i hi
  have hcases : (∃ c, x = .inl c ∧ (¬ ∃ t, gC.log.Started i r t) ∧ (x' = .inl c ∨ x' = .inl dummy)) ∨
      ∃ y y', x = .inr y ∧ x' = .inr y' ∧ ∃ t, gC.log.Started i r t := by
    rcases x with c | (_ | y)
    · refine .inl ⟨c, rfl, hx.1, ?_⟩
      rw [hx.2]; split <;> simp [dummy]
    · exact hx.elim
    · exact .inr ⟨_, _, rfl, hx.2.2, by_contra fun e => hx.1 (hp.fresh r e).2.2⟩
  have hC : ¬ gC.log.Corrupt i ∧ (D.modelWith (D.codeStep O)).allows gC.log i r x ∧
      (x.isLeft → ∀ t, ¬ gC.log.Started i r t) := by
    refine ⟨fun e => hi ((h.corruptC i).1 e), ?_, fun e t ht => ?_⟩
    · rw [h₁, h.commands] at hcap; exact (D.allowsC O _ _ _ _).2 hcap
    · rcases hcases with ⟨c, -, hs, -⟩ | ⟨y, y', rfl, -⟩
      · exact hs ⟨t, ht⟩
      · simp at e
  have hM : ¬ gM.log.Corrupt i ∧ (model D.F D.T D.N).allows gM.log i r x' ∧ (x'.isLeft → ∀ t, ¬ gM.log.Started i r t) := by
    refine ⟨fun e => hi ((h.corruptM i).1 e), D.allows_of _ _ _ _ (capped_of ?_ hcap), fun e t ht => ?_⟩
    · rw [h₁, h.commands]
      rcases hcases with ⟨c, rfl, -, rfl | rfl⟩ | ⟨y, y', rfl, rfl, -⟩
      exacts [.cons (.inl rfl) h.modelCommands, .cons (.inr rfl) h.modelCommands, h.modelCommands]
    · rcases hcases with ⟨c, -, hs, -⟩ | ⟨y, y', -, rfl, -⟩
      · exact hs ((h.started i r).2 ⟨t, ht⟩)
      · simp at e
  rw [hostC_step, if_pos hC, D.answerM_pos O i r x' gM hM]
  refine Eq.mpr (congrArg (Coupled _ 1 0 _) (PMF.map_comp _ _ _)) ?_
  have hx₁ : Forwarded w₁ i (fun r => ∃ c, gC.log.Started i r c) (w.run i) r x x' := by
    subst h₁; rcases x with c | (_ | y) <;> exact hx
  have hstep := (D.step_forward O hP _ _ _ _ _ _ hp r x x' w₁ i (by rw [h₁]) (by rw [h₁]) hx₁ (by rw [h₁]; exact h.file i)).of_map
  refine Coupled.map (hstep.mono (fun s s' e => ⟨congrArg some e.1, ?_⟩) le_rfl le_rfl)
  have hf := next_frame w₁ i r x' (D.modelStep O (gM.state i) r x' s').1.1
  have hn : (D.step (D.X O) r x s (gC.state i)).1.2 = (D.modelStep O (gM.state i) r x' s').1.2 := congrArg Prod.snd e.1
  refine D.link_step O h i r x x' (D.step (D.X O) r x s (gC.state i)) (D.modelStep O (gM.state i) r x' s')
    (w₁.next i r x' (D.modelStep O (gM.state i) r x' s').1.1) (hf.1.trans (by rw [h₁]))
    (fun j hj => by rw [(hf.2.2 j hj).1, (hf.2.2 j hj).2, h₁]; exact ⟨rfl, rfl⟩)
    (hf.2.1.trans (by rw [h₁])) (hf.2.1 ▸ hcap) hn ?_ e.2
    (fun q hq => (next_other w₁ i r x' _ q hq).trans (by rw [h₁])) ?_ (fun o y e1 e2 => ?_) (fun v y e1 e2 => ?_)
    (by rw [next_file, h₁])
  all_goals clear hstep
  · rcases hcases with ⟨c, rfl, hs, rfl | rfl⟩ | ⟨y, y', rfl, rfl, hs⟩
    · exact .inl ⟨c, c, rfl, rfl, hs, .inl rfl⟩
    · exact .inl ⟨c, dummy, rfl, rfl, hs, .inr ⟨rfl, hn.trans rfl⟩⟩
    · exact .inr ⟨y, y', rfl, rfl, hs, D.step_message_notes _ _ _ _ _⟩
  · rcases x with c | (_ | y)
    exacts [fun e => absurd e (by simp), hx.elim, fun _ => hx.1]
  · subst e1
    rcases x with c | (_ | z)
    · cases hx.2
    · exact hx.elim
    · obtain rfl := D.decode_openers O hp (Sum.inr.inj hx.2.2).symm e2
      exact ⟨_, rfl, (congrArg Prod.fst e.1).trans (by rw [e2]; rfl)⟩
  · subst e1
    rcases x with c | (_ | z)
    · cases hx.2
    · exact hx.elim
    · obtain ⟨rfl, t, rid, I, hph⟩ := D.decode_values O hp (Sum.inr.inj hx.2.2).symm e2
      refine ⟨⟨_, rfl, (congrArg Prod.fst e.1).trans (by rw [e2]; rfl)⟩, ?_⟩
      have : w₁.run i r = .told t rid I := by rw [h₁]; exact hph
      simp [Record.next, this, e2]

/-- **One move.** -/
theorem move_coupled (hP : Parties) (x : D.Moves) (gC : Config (D.schemeWith (D.codeStep O))) (w : Record)
    (gM : Config (scheme D.F D.T D.N)) (h : D.Link O gC w gM) :
    Coupled (fun r r' => r.1 = r'.1 ∧ D.Link O r.2 r'.2.1 r'.2.2) 1 0 (D.hostC O x gC) (D.hostM O x (w, gM)) := by
  have stay {R : Type} (y : R) : Coupled (fun r (r' : R × Record × Config (scheme D.F D.T D.N)) =>
      r.1 = r'.1 ∧ D.Link O r.2 r'.2.1 r'.2.2) 1 0 (.pure (y, gC)) (.pure (y, w, gM)) := .pure ⟨rfl, h⟩
  rcases x with z | ⟨i, r, c | x⟩ | i | ⟨_, y⟩
  · exact stay _
  · by_cases hcap : Capped (c :: w.commands)
    · let x' : Command types ⊕ Input := .inl (if Passes w i c then c else .other (.inr (0, ∅)))
      have e : D.hostM O (.step i r (.inl c)) (w, gM) =
          (Common.fixed O ((model D.F D.T D.N).answer (.step i r x') gM)).map fun z =>
            (z.1.map fun z => (reply (w.run i r).signers z.1, z.2),
              z.1.elim w fun z => Record.next { w with commands := c :: w.commands } i r x' z.1, z.2) := by
        unfold hostM host
        simp only [if_pos hcap]
        exact D.forward_law O i r _ _
      rw [e]
      by_cases hg : w.corrupt i ∨ ∃ t, gC.log.Started i r t
      · rw [hostC_step, if_neg, D.answerM_neg]
        · erw [PMF.pure_map]; exact stay _
        · rintro ⟨h1, -, h3⟩
          rcases hg with hg | hg
          · exact h1 ((h.corruptM i).2 hg)
          · obtain ⟨t, ht⟩ := (h.started i r).1 hg
            exact h3 rfl t ht
        · rintro ⟨h1, -, h3⟩
          rcases hg with hg | ⟨t, ht⟩
          exacts [h1 ((h.corruptC i).2 hg), h3 rfl t ht]
      · rw [not_or] at hg
        exact D.forward_coupled O hP h i r hg.1 (.inl c) _ _ rfl hcap ⟨hg.2, rfl⟩
    · have e : D.hostM O (.step i r (.inl c)) (w, gM) = .pure (none, w, gM) := by
        unfold hostM host
        simp only [if_neg hcap]
        rfl
      rw [e, hostC_step, if_neg]
      · exact stay _
      · rintro ⟨-, h2, -⟩
        exact hcap (h.commands ▸ (D.allowsC O _ _ _ _).1 h2)
  · by_cases hi : w.corrupt i
    · have e : D.hostM O (.step i r (.inr x)) (w, gM) = .pure (none, w, gM) := by
        unfold hostM host
        simp only [if_pos hi]
        rfl
      rw [e, hostC_step, if_neg fun h1 => h1.1 ((h.corruptC i).2 hi)]
      exact stay _
    by_cases hx : w.run i r = .idle ∨ x = none ∨ ∃ y, x = some y ∧ Usize.max < y.length + 321
    · have hl := fun seed => D.step_local O _ _ _ _ _ _ hP (h.parties i hi) r x seed w i rfl rfl hx
      have key : ∃ w' : Record, D.hostM O (.step i r (.inr x)) (w, gM) = .pure (some (none, []), w', gM) ∧
          w'.file = w.file ∧ (w'.corrupt = w.corrupt ∧ w'.commands = w.commands ∧ ∀ j ≠ i, w'.run j = w.run j ∧ w'.ready j = w.ready j) ∧
          (∀ q, w.run i q = .idle → w'.run i q = .idle) ∧ ∀ seed, (D.step (D.X O) r (.inr x) seed (gC.state i)).1 = (none, []) ∧
            D.PartyRel O (gM.state i).secrets (D.step (D.X O) r (.inr x) seed (gC.state i)).2 (gM.state i) (w'.run i)
              (w'.ready i) fun r => ∃ c, gC.log.Started i r c := by
        have back (t : Task) (rid : Digest) := next_frame
          { w with run := update w.run i (update (w.run i) r (.bound t rid)) } i r (.inr (decode .idle [])) .done
        have keep (hn : w.run i r ≠ .idle) (x' y') (q : ℕ) (hq : w.run i q = .idle) : (w.next i r x' y').run i q = .idle :=
          (next_other w i r x' y' q fun e => hn (e ▸ hq)).trans hq
        have keep' (hn : w.run i r ≠ .idle) (p x' y') (q : ℕ) (hq : w.run i q = .idle) :
            (Record.next { w with run := update w.run i (update (w.run i) r p) } i r x' y').run i q = .idle :=
          (next_other _ i r x' y' q fun e => hn (e ▸ hq)).trans (by
            have e : q ≠ r := fun e => hn (e ▸ hq)
            simp only [update_self]; rw [update_of_ne e, hq])
        unfold hostM host
        simp only [if_neg hi]
        cases hp : w.run i r <;> rcases x with _ | y <;> simp only [hp] at hl hx ⊢
        all_goals first
          | exact ⟨w, rfl, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ => id, hl⟩
          | exact ⟨_, rfl, next_file .., next_frame .., keep (by simp [hp]) (.inr (decode .idle [])) .dropped, hl⟩
          | exact ⟨_, rfl, next_file .., ⟨(back _ _).1, (back _ _).2.1, fun j hj =>
              ⟨((back _ _).2.2 j hj).1.trans (update_of_ne hj ..), ((back _ _).2.2 j hj).2⟩⟩, keep' (by simp [hp]) (.bound ‹Task› ‹Digest›) (.inr (decode .idle [])) .done, hl⟩
          | (rw [if_neg (by simpa using hx)]; exact ⟨w, rfl, rfl, ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩, fun _ => id, hl⟩)
      obtain ⟨w', e, hfl, hf, hq, hk⟩ := key
      rw [e, hostC_step, if_pos ⟨fun h1 => hi ((h.corruptC i).1 h1), (D.allowsC O _ _ _ _).2 (h.commands ▸ h.capped),
        fun e => absurd e (by simp)⟩, ← PMF.map_const (unif Seed)]
      refine Coupled.map ((Coupled.refl _).mono (fun s _ _ => ⟨congrArg some (hk s).1, ?_⟩) le_rfl le_rfl)
      have := D.link_local O h i r x _ w' hf.1 hf.2.2 hf.2.1 (hk s).2 hq hfl
      simp only [codeStep, (hk s).1]
      exact this
    · simp only [not_or, not_exists, not_and, not_lt] at hx
      obtain ⟨y, rfl⟩ := Option.ne_none_iff_exists'.1 hx.2.1
      have hy := hx.2.2 y rfl
      have e : D.hostM O (.step i r (.inr (some y))) (w, gM) =
          (Common.fixed O ((model D.F D.T D.N).answer (.step i r (.inr (decode (w.run i r) y))) gM)).map fun z =>
            (z.1.map fun z => (reply (w.run i r).signers z.1, z.2),
              z.1.elim w fun z => w.next i r (.inr (decode (w.run i r) y)) z.1, z.2) := by
        unfold hostM host
        simp only [if_neg hi]
        have := hx.1
        cases hp : w.run i r <;> simp only [hp, if_pos hy] at this ⊢
        all_goals first | exact D.forward_law O i r _ _ | exact absurd trivial this
      rw [e]
      exact D.forward_coupled O hP h i r hi (.inr (some y)) _ w rfl h.capped ⟨hx.1, hy, rfl⟩
  · rw [hostC_corrupt]; exact stay _
  · exact y.elim

/-- **A whole run of the adversary.** -/
theorem run_coupled (hP : Parties) {α : Type} (p : Prog D.Moves Move.Reply α) (gC : Config (D.schemeWith (D.codeStep O))) (w : Record)
    (gM : Config (scheme D.F D.T D.N)) (h : D.Link O gC w gM) :
    Coupled (fun r r' => r.1 = r'.1 ∧ ∃ _ : ℕ, D.Link O r.2 r'.2.1 r'.2.2) 1 0
      (lawWith (D.hostC O) p gC) (lawWith (D.hostM O) p (w, gM)) := by
  have := Coupled.run (κ := 1) (δ := 0) (c := fun _ => 0) (Inv := fun _ (a : Config (D.schemeWith (D.codeStep O))) (b : Record × Config (scheme D.F D.T D.N)) => D.Link O a b.1 b.2) le_rfl
    (fun x s (t : Record × Config (scheme D.F D.T D.N)) n _ hs => by simpa using D.move_coupled O hP x s t.1 t.2 hs) (p := p) (n := 0)
    (by induction p with
      | ret a => trivial
      | draw l k ih => exact fun b => ih b
      | ask x k ih => exact ⟨le_rfl, fun r => ih r⟩) (s := gC) (t := (w, gM)) h
  simpa using this
end Deployment
end Refine.Graupel
