import MoulinUnaided.Requests.Many.Proof.Steps
/-! # The scheme with lists and many keys is the game that draws at the first fetch -/
noncomputable section
namespace MoulinUnaided.Requests.Many
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open MoulinUnaided.Lists (τ' rounds' State lists model' wide)
open IdealSigner (Oracle)
open Common.Threshold.Refused.Proof (new_bearing protects_bearing)
attribute [local irreducible] Prog.Same
variable {G : ℕ} {Q : Caps} {C : Finset ℕ}
def upEvent (G : ℕ) : Event (lists Q) → Event (Lists.Keys.lists G Q) | .step i n x o l => .step i n x o l | .corrupt i => .corrupt i
def up (G : ℕ) (w : Log (lists Q)) : Log (Lists.Keys.lists G Q) := ⟨(), w.events.map (upEvent G)⟩
variable (w : Log (lists Q))
theorem up_step (i n x o l) : Event.step (S := Lists.Keys.lists G Q) i n x o l ∈ (up G w).events ↔ Event.step (S := lists Q) i n x o l ∈ w.events :=
  ⟨fun h => by obtain ⟨e, he, c⟩ := List.mem_map.1 h; cases e <;> cases c; exact he, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
theorem up_corrupt : (up G w).Corrupt = w.Corrupt := funext fun i => propext
  ⟨fun h => by obtain ⟨e, he, c⟩ := List.mem_map.1 h; cases e <;> cases c; exact he, fun h => List.mem_map.2 ⟨_, h, rfl⟩⟩
theorem up_started : (up G w).Started = w.Started := by funext i n t; simp only [Log.Started, up_step]
theorem up_noted : (up G w).Noted = w.Noted := by funext i n t; simp only [Log.Noted, up_step]
theorem up_honest : (Lists.Keys.model' G Q).Honest (up G w) = (model' Q).Honest w := by
  funext x c; simp only [Model.Honest, Log.Party, up_corrupt, up_noted]; rfl
theorem up_enough : (Lists.Keys.model' G Q).Enough (up G w) = (model' Q).Enough w := by funext x P; simp only [Model.Enough, up_honest]
theorem up_agreed : (Lists.Keys.model' G Q).Agreed (up G w) = (model' Q).Agreed w := by
  funext s x c; simp only [Model.Agreed, Log.Party, up_enough, up_started]
theorem up_line {s x y} : (Lists.Keys.model' G Q).Line (up G w) s x y ↔ (model' Q).Line w s x y :=
  ⟨fun r => by
    induction r with
    | first => exact .first
    | next _ a c p ih => exact .next ih (up_agreed w ▸ a) c (by simpa only [Log.Party, up_started, up_noted] using p),
  fun r => by
    induction r with
    | first => exact .first
    | next _ a c p ih => exact .next ih (up_agreed (G := G) w ▸ a) c (by simpa only [Log.Party, up_started, up_noted] using p)⟩
theorem up_answered : (up G w).Answered = w.Answered := by
  funext c r; simp only [Log.Answered, Log.Released, Log.Party, up_started, up_noted]
theorem up_verdict (f : Forgery τ') (s z) : (Lists.Keys.model' G Q).bearing.unanswered 4 f ⟨up G w, s, z⟩ = verdict f w := by
  have p : (Lists.Keys.model' G Q).bearing.Protects (up G w) (strictAt 4) f.origin = (model' Q).bearing.Protects w (strictAt 4) f.origin := by
    refine propext (protects_bearing.trans (Iff.trans (Eq.to_iff ?_) protects_bearing.symm))
    simp only [Log.Born, Log.Party, up_started, up_noted]
    all_goals rfl
  have n : (Lists.Keys.model' G Q).bearing.New (up G w) (up G w).Answered true 4 f = (model' Q).bearing.New w w.Answered true 4 f := by
    refine propext (new_bearing.trans (Iff.trans (Eq.to_iff ?_) new_bearing.symm))
    simp only [Model.New, up_line, up_answered]
    refine forall_congr fun h => congrArg (_ → ¬ ·) ?_
    show (∃ r, _ ∧ _ ∧ _ ∧ (_ → ∀ c, _ → _ → _ ∧ (false = true → _))) = ∃ r, _ ∧ _ ∧ _ ∧ (_ → ∀ c, _ → _ → _ ∧ (false = true → _))
    simp only [up_enough, up_honest, up_answered, Bool.false_eq_true, false_imp_iff]
  simp only [verdict, Model.unanswered, Model.forged, Model.valid, p, n]
def St.up (G : ℕ) (u : St Q) : Config (Lists.Keys.lists G Q) := ⟨Many.up G u.1, u.2.1, (u.2.2.1.1, u.2.2.1.2.1), u.2.2.2⟩
def Bare (C : Finset ℕ) (u : St Q) : Prop := (∀ sid, u.2.2.1.2.2 sid = none) ∧ ∀ i, u.1.Corrupt i ↔ i ∈ C
theorem move_up (x : Move (lists Q)) {u : St Q} (hu : Bare C u) : Leaves (fun r => Bare C r.2) (lazily G Q C x u) ∧
    ((Lists.Keys.toMany x).serve (Lists.Keys.model' G Q).answer (u.up G)).Same ((fun r => (r.1, r.2.up G)) <$> lazily G Q C x u) := by
  have bad : u.1.Corrupt = (· ∈ C) := funext fun i => propext (hu.2 i)
  refine ⟨?_, ?_⟩
  · by_cases hn : Move.names x
    · rcases x with _ | _ | _ | ⟨c, (_ | _) | _⟩ <;> first | exact hn.elim | skip
      rw [lazily]; split_ifs <;> exact hu
    · rw [(lazily_of hn).1]
      exact (host_stays x u).mono fun r hr => ⟨fun sid => hr.1.2.2.2.2 sid (hu.1 sid), fun i => (hr.2 i).trans (hu.2 i)⟩
  rcases x with z | ⟨j, n, x⟩ | j | ⟨c, y⟩ <;> rw [Lists.Keys.toMany, serve_call]
  · exact .refl _
  · have e : (¬ (u.up G).log.Corrupt j ∧ (Lists.Keys.model' G Q).allows (u.up G).log j n x ∧ (x.isLeft → ∀ t, ¬ (u.up G).log.Started j n t)) ↔
        ¬ u.1.Corrupt j ∧ (model' Q).allows u.1 j n x ∧ (x.isLeft → ∀ t, ¬ u.1.Started j n t) := by
      simp only [St.up, up_corrupt, up_started, model', Lists.Keys.model']
    by_cases c : ¬ u.1.Corrupt j ∧ (model' Q).allows u.1 j n x ∧ (x.isLeft → ∀ t, ¬ u.1.Started j n t)
    swap
    · rw [Model.answer, if_neg (mt e.1 c), lazily, host, if_neg c]; exacts [.refl _, nofun]
    rw [Model.answer, if_pos (e.2 c), lazily, host, if_pos c]
    swap
    · nofun
    refine Prog.Same.right (sample (PMF.pure ())) fun _ => ?_
    have hj : j ∉ C := fun h => c.1 (bad ▸ h)
    have := (serve_hosts (B := fun z : Sh => ∀ sid, z.1.2.2 sid = none) (φ := fun z => ((z.1.1, z.1.2.1), z.2)) (h := link (· ∈ C) j)
      (h' := fun y z => ((Lists.Keys.protocol' G Q).route y).serve ((Lists.Keys.lists G Q).link (· ∈ C) j) z) (mark := isName)
      (fun y z m h => (link_stays z.1 y z m (.refl _)).mono fun r hr sid => hr.2.2.2.2 sid (h sid)) (fun y z m h => ?_) _
      (noName j n x (u.2.1 j)).law u.2.2 hu.1).left fun r => pure (some r.1.1, (⟨Many.up G (u.1.add (.step j n x r.1.1.1 r.1.1.2)),
        @update _ _ (fun _ _ => propDecidable _) u.2.1 j r.1.2, r.2⟩ : Config (Lists.Keys.lists G Q)))
    · simp only [St.up, up_corrupt, bad]
      erw [serve_via]
      refine this.trans (.of_eq ?_)
      simp only [← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc]); rfl
    rcases y with (y | _ | ⟨sid, t, new⟩) | y
    · rfl
    · cases m
    · simp only [link, fetchE, Protocol.route, Prog.serve, Scheme.link, Prep.answer, h sid]
      cases z.1.1.may (· ∈ C) j sid t new
      · rfl
      · cases z.1.1.drawn sid
        · simp only [Option.elim_none, Option.elim_some, Keys.draw, ← bind_pure_comp, Prog.bind_eq]; (repeat erw [Prog.bind_assoc])
        · rfl
    · simp only [link, Protocol.route, Prog.serve, Scheme.link]; erw [if_neg hj]; rfl
  · rw [Model.answer, if_neg fun c => c.1]; exact .refl _
  · by_cases h : ∀ i ∈ c, u.1.Corrupt i
    swap
    · rw [Model.answer, if_neg (by simpa only [St.up, up_corrupt] using h)]
      rcases y with (_ | _) | _ | _ <;> simp only [lazily, host] <;> erw [if_neg h] <;> exact .refl _
    rw [Model.answer, if_pos (by simpa only [St.up, up_corrupt] using h)]
    refine .of_eq ?_
    rcases y with (_ | _) | _ | _ <;> simp only [lazily, host, St.up, up_corrupt] <;> erw [if_pos h]
    · simp only [bad]; rfl
    · rcases c with _ | c
      · rfl
      · simp only [Prep.answer, Prep.may, h c rfl, not_true, false_and, and_false, if_false, Option.bind_fun_none]; rfl
    · rcases c with _ | c
      · rfl
      · dsimp only; erw [if_pos (h c rfl)]; rfl
    · simp only [bad]; rfl
theorem play_up (p : Prog (Move (lists Q)) Move.Reply (Forgery τ')) (u : St Q) (hu : Bare C u) :
    ((p.via Lists.Keys.toMany).serve (Lists.Keys.model' G Q).answer (u.up G) >>= fun r => (Lists.Keys.model' G Q).bearing.unanswered 4 r.1 r.2).Same
      (p.serve (lazily G Q C) u >>= fun r => verdict r.1 r.2.1) := by
  rw [serve_via]
  induction p generalizing u with
  | ret a => exact .of_eq (up_verdict ..)
  | draw d f ih => exact Prog.Same.right (sample d) fun b => ih b u hu
  | ask x f ih =>
    obtain ⟨h1, h2⟩ := move_up (G := G) x hu
    have e {σ : Type} (h) (w : σ) (k : Forgery τ' × σ → Prog Oracle Oracle.Answer Prop) : ((Prog.ask x f).serve h w >>= k) =
        h x w >>= fun r => (f r.1).serve h r.2 >>= k := LawfulMonad.bind_assoc (h x w) _ _
    rw [e, e]
    refine (h2.left _).trans ?_
    rw [bind_map_left]
    exact same_leaves h1 fun r hr => ih r.1 r.2 hr
end MoulinUnaided.Requests.Many
