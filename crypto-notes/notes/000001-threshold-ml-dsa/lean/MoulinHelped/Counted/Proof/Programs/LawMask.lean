import MoulinHelped.Counted.Proof.Programs.LawMaskWire
open MoulinHelped MoulinHelped.Counted.Programs MoulinHelped.Counted.Programs.Mask
noncomputable section
namespace Cost
namespace Nm
namespace Mask
open Classical Shared.Games Moulin.Proof MoulinHelped Common
variable {G : Setup} {α β γ : Type} {k : Kit G} {T : Tasks G}

theorem _root_.MoulinHelped.Counted.Programs.Mask.stays_fork {c : Prop} [Decidable c] {m m' : W G β} {f : β → W G γ} {P P'} (h : Stays T m P) (h' : Stays T m' P)
    (u : ∀ b, P b → Stays T (f b) P') : Stays T (if c then m >>= f else m' >>= f) P' := by
  split
  exacts [h.bind u, h'.bind u]
theorem _root_.MoulinHelped.Counted.Programs.Mask.calm_fork {c : Prop} [Decidable c] {m : W G Unit} {f : Unit → W G γ} (h : Calm T m)
    (u : ∀ b, Calm T (f b)) : Calm T (if c then m >>= f else f ()) := by
  split
  exacts [calm_bind h u, u _]
theorem _root_.MoulinHelped.Counted.Programs.Mask.calm_reply {l : Link G} (h : Fine T l) (c x y) : Calm T (l.reply k c x y) := by
  unfold Link.reply
  refine stays_get.bind fun s _ => calm_bind (calm_need _) fun _ => calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ => ?_
  split
  swap
  · exact stays_fail
  extract_lets -merge +onlyGivenNames j
  have h1 : ∀ u, Calm T (j u) := by
    intro u
    refine calm_bind (calm_spoiled ..) fun bad => stays_fork (calm_hash ..) (calm_pure _) fun rid _ => calm_bind (calm_facts ..) fun m => calm_bind (calm_hash ..) fun dg => ?_
    refine stays_fork (stays_keyed (by exact h) ..) (stays_pure (by exact h)) fun l₁ h₁ => stays_fork (calm_sec ..) (calm_pure _) fun a _ => ?_
    refine (stays_owing (by exact h₁) _).bind fun l' h' => ?_
    refine calm_bind calm_look fun before => calm_bind (calm_step ..) fun said => calm_bind calm_look fun now => ?_
    refine calm_fork (calm_modify fun s i => by exact i) fun _ => ?_
    dsimp only
    refine calm_put (fun e u => ?_) ..
    by_cases p : before.1.length < now.1.length
    · simp only [p, if_true] at u; cases u
    · simp only [p, false_and, if_false] at u ⊢; exact h' e u
  split
  · exact calm_bind (calm_entry ..) fun _ => calm_bind (calm_need _) h1
  · exact h1 ()
theorem _root_.MoulinHelped.Counted.Programs.Mask.holds_fail : Holds T (failure : W G β) := (stays_fail (P := fun _ => True)).holds
theorem _root_.MoulinHelped.Counted.Programs.Mask.stays_count : Stays T (MoulinHelped.down (G := G) .count) (· = T.length) :=
  ⟨fun _ i => ⟨nofun, fun _ => rfl, fun _ _ e => ⟨e.2, i, fun _ u => Option.some.inj u ▸ e.1⟩⟩⟩
theorem _root_.MoulinHelped.Counted.Programs.Mask.holds_start {j : Party G} {t : MoulinHelped.Task G} {f : Response G → W G γ} (h : ∀ y, Holds (T ++ [t]) (f y)) (h' : Holds T (f .quiet)) :
    Holds T (MoulinHelped.down (.start j t) >>= f) := ⟨fun s i => ⟨nofun, fun _ => rfl, fun y T' e => by
  rcases e with rfl | ⟨rfl, rfl⟩
  · refine (h y).out s fun l m e a => ?_
    have := i l m e a
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, this]
  · exact h'.out s i⟩⟩
theorem _root_.MoulinHelped.Counted.Programs.Mask.holds_opening (j : Party G) (d) : Holds T (startRun k j d) := by
  unfold startRun
  refine stays_get.then fun s _ => ?_
  split
  swap
  · exact holds_fail
  extract_lets -merge +onlyGivenNames home
  split
  swap
  · exact holds_fail
  extract_lets -merge +onlyGivenNames S numbers points held jp
  have h1 : ∀ u, Holds T (jp u) := by
    rintro ⟨t, keys⟩
    refine calm_then (calm_need _) fun _ => stays_count.then fun c hc => holds_start (fun y => ?_) holds_fail
    cases y
    case sent b =>
      have f (l : Link G) (a : l.runBelow = .inl c) (e : l.task = t) : Fine (T ++ [t]) l := fun n u => by
        cases a.symm.trans u; simp [hc, e]
      refine Stays.holds (calm_bind (calm_sec ..) fun _ => calm_bind (calm_mapM (fun i => calm_bind (calm_need _) fun _ =>
        calm_bind (calm_sec ..) fun y => ?_) _) fun sent => calm_fork (calm_sec ..) fun _ => calm_bind (calm_sec ..) fun _ =>
          calm_bind (calm_mapM (fun _ => calm_sec ..) _) fun _ =>
            calm_bind (calm_modify fun s i => by exact inv_add i (f _ rfl rfl)) fun _ => calm_put (f _ rfl rfl) ..)
      cases y
      exacts [stays_fail, calm_pure _]
    all_goals exact holds_fail
  split
  · exact calm_then (calm_need _) fun _ => calm_then (calm_pure _) h1
  · exact calm_then (calm_keyHash _) fun _ => calm_then (calm_need _) fun _ => calm_then (calm_pure _) h1
  · exact calm_then (calm_keyHash _) fun _ => calm_then (calm_need _) fun _ => calm_then (calm_pure _) h1
  · split
    · exact calm_then (calm_keyHash _) fun _ => calm_then (calm_need _) fun _ => calm_then (calm_pure _) h1
    · exact calm_then stays_fail h1
  · exact calm_then stays_fail h1
theorem _root_.MoulinHelped.Counted.Programs.Mask.calm_elim {A B : Type} {y : A ⊕ B} {f : A → W G β} {g : B → W G β} (h : ∀ a, Calm T (f a)) (h' : ∀ a, Calm T (g a)) :
    Calm T (y.elim f g) := by cases y; exacts [h _, h' _]
theorem _root_.MoulinHelped.Counted.Programs.Mask.holds_act (x : ByteMove G) : Holds T (act k x) := by
  cases x with
  | ora | fn => exact holds_fail
  | start j d => exact holds_opening j d
  | committee ρ d =>
    exact Stays.holds (P := fun _ => True) (stays_get.bind fun s i => calm_bind (calm_hash ..) fun _ => calm_bind (calm_need _) fun _ =>
      calm_bind (calm_set (by exact i)) fun _ => calm_pure _)
  | outside h ct y i j u v =>
    exact Stays.holds (P := fun _ => True) (stays_get.bind fun s i => calm_bind (calm_elim (fun _ => calm_hash ..) fun _ => calm_hash ..) fun _ =>
      calm_bind (calm_need _) fun _ => calm_bind (calm_set (by exact i)) fun _ => calm_sec ..)
  | hedge y n => exact Stays.holds (calm_bind (calm_sec ..) fun _ => calm_pure _)
  | refused c o =>
    refine Stays.holds (P := fun _ => True) (stays_get.bind fun s i => ?_)
    split
    · exact calm_bind (calm_need _) fun _ => calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _)
    · exact stays_fail
  | reply c u v =>
    refine Stays.holds (P := fun _ => True) (stays_get.bind fun s i => ?_)
    split
    · exact calm_reply (i _ (List.mem_of_getElem? ‹_›)) ..
    · exact stays_fail
  | abort c =>
    refine Stays.holds (P := fun _ => True) (stays_get.bind fun s i => ?_)
    split
    · have h := i _ (List.mem_of_getElem? ‹_›)
      refine calm_bind (calm_need _) fun _ => calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ =>
        calm_bind (calm_stop h) fun y => ?_
      cases y
      exacts [stays_fail, calm_pure _]
    · exact stays_fail
  | sign c d =>
    refine Stays.holds (P := fun _ => True) (stays_get.bind fun s i => ?_)
    split
    swap
    · exact stays_fail
    split
    swap
    · exact stays_fail
    refine calm_bind (calm_need _) fun _ => calm_bind calm_look fun _ => calm_bind (calm_hash ..) fun _ =>
      stays_fork (calm_brief ..) (calm_wave ..) fun y _ => ?_
    cases y
    case sent b =>
      exact calm_bind (calm_set (by exact inv_add i (by exact nofun))) fun _ => calm_put (by exact nofun) ..
    all_goals exact stays_fail
theorem _root_.MoulinHelped.Counted.Programs.Mask.wire_blind (x : ByteMove G) (s : Wires G) (i : Mask.Inv T s) : Blind (vaults G) (Wires.answer k x s) T fun r T' => Mask.Inv T' r.2 := by
  cases x with
  | ora z => exact ⟨nofun, fun _ => rfl, fun _ _ e => (show _ = T from e) ▸ i⟩
  | fn f =>
    refine Blind.map ?_
    cases f with
    | g w y =>
      refine ⟨nofun, fun _ => rfl, fun _ _ e => (show _ = T from e) ▸ ?_⟩
      dsimp only
      split
      · exact ⟨nofun, fun _ => rfl, fun _ _ e => (show _ = T from e) ▸ i⟩
      · exact i
    | hash | prf => exact ⟨nofun, fun _ => rfl, fun _ _ e => (show _ = T from e) ▸ i⟩
  | _ => simp only [Wires.answer]; exact (holds_act _).out s i
theorem _root_.MoulinHelped.Counted.Programs.Mask.wire_run (B : ByteAdversary G α) (i) : Blind (vaults G) ((wire k α).run B i) [] fun _ _ => True :=
  Blind.aside _ ((Blind.serve (h := (wire k α).host) (I := fun s T => Mask.Inv T s) (fun x s _ j => (wire_blind x s j).below) (B i) _ _
    fun _ m => absurd m List.not_mem_nil).bind fun _ _ _ => trivial)
end Mask
theorem _root_.MoulinHelped.Counted.Programs.masked_same {G : Setup} {k : Kit G} (B : ByteAdversary G Win) :
    (simM G).run ((relay k _).run ((vault true _ _).run ((wire k _).run B))) =
      (simulator G).run ((relay k _).run ((vault true _ _).run ((wire k _).run B))) :=
  Mask.sim_same (Mask.relay_run fun i => Mask.vault_run true (Mask.wire_run B i))
end Nm
end Cost
