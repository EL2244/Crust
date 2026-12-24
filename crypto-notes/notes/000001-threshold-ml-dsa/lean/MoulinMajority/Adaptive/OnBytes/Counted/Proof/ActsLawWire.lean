import MoulinMajority.Adaptive.OnBytes.Counted.Proof.ActsLawLow
/-! # The wire aborts a run through the link that began it -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Code.Mask
open Classical Shared.Games Moulin.Proof Common MoulinMajority.Counted.Programs.Mask
variable {G : Setup} {α β γ : Type} {k : Kit G} {T : Begun G}

/-- Each link names the party and the task of its run. -/
def Inv (T : Begun G) (s : Wires G) : Prop := ∀ l ∈ s.links, Fine T l
/-- The step begins no run, keeps Inv and gives a value that meets P. -/
structure Stays (T : Begun G) (m : W G β) (P : β → Prop) : Prop where
  out : ∀ s, Inv T s → Blind (vaults G) (m s) T fun r T' => T' = T ∧ Inv T r.2 ∧ ∀ b, r.1 = some b → P b
/-- The step keeps Inv. -/
structure Holds (T : Begun G) (m : W G β) : Prop where
  out : ∀ s, Inv T s → Blind (vaults G) (m s) T fun r T' => Inv T' r.2
abbrev Calm (T : Begun G) (m : W G β) : Prop := Stays T m fun _ => True
variable {m : W G β} {f : β → W G γ} {P : β → Prop} {P' : γ → Prop}
theorem Stays.bind (h : Stays T m P) (u : ∀ b, P b → Stays T (f b) P') : Stays T (m >>= f) P' := ⟨fun s i =>
  Blind.bind (h.out s i) fun
    | (some b, s'), _, ⟨e, j, p⟩ => e ▸ (u b (p b rfl)).out s' j
    | (none, _), _, ⟨e, j, _⟩ => ⟨e, j, nofun⟩⟩
theorem Stays.then (h : Stays T m P) (u : ∀ b, P b → Holds T (f b)) : Holds T (m >>= f) := ⟨fun s i =>
  Blind.bind (h.out s i) fun
    | (some b, s'), _, ⟨e, j, p⟩ => e ▸ (u b (p b rfl)).out s' j
    | (none, _), _, ⟨e, j, _⟩ => e ▸ j⟩
theorem Stays.holds (h : Stays T m P) : Holds T m := ⟨fun s i => (h.out s i).mono fun _ _ ⟨e, j, _⟩ => e ▸ j⟩
theorem calm_bind (h : Calm T m) (u : ∀ b, Stays T (f b) P') : Stays T (m >>= f) P' := Stays.bind h fun b _ => u b
theorem calm_then (h : Calm T m) (u : ∀ b, Holds T (f b)) : Holds T (m >>= f) := Stays.then h fun b _ => u b
theorem stays_pure {b : β} (h : P b) : Stays T (pure b : W G β) P := ⟨fun _ i => ⟨rfl, i, fun _ e => Option.some.inj e ▸ h⟩⟩
theorem calm_pure (b : β) : Calm T (pure b : W G β) := stays_pure trivial
theorem stays_fail : Stays T (failure : W G β) P := ⟨fun _ i => ⟨rfl, i, nofun⟩⟩
theorem calm_map (g : β → γ) (h : Calm T m) : Calm T (g <$> m) := calm_bind (f := fun b => pure (g b)) h fun _ => calm_pure _
theorem stays_get : Stays T (get : W G (Wires G)) (Inv T) := ⟨fun _ i => ⟨rfl, i, fun _ e => Option.some.inj e ▸ i⟩⟩
theorem calm_modify {g : Wires G → Wires G} (h : ∀ s, Inv T s → Inv T (g s)) : Calm T (modify g : W G Unit) :=
  ⟨fun s i => ⟨rfl, h s i, fun _ _ => trivial⟩⟩
theorem calm_set {s : Wires G} (h : Inv T s) : Calm T (set s : W G Unit) := ⟨fun _ _ => ⟨rfl, h, fun _ _ => trivial⟩⟩
theorem calm_need (p : Prop) : Calm T (need' p : W G Unit) := by
  unfold need'; split
  exacts [calm_pure _, stays_fail]
theorem calm_down {x : Vault G} (g : (vaults G).good T x) (h : ∀ y T', stepV x T y T' → T' = T) : Calm T (down x) :=
  ⟨fun _ i => ⟨g, fun _ => rfl, fun y T' e => ⟨h y T' e, i, fun _ _ => trivial⟩⟩⟩
theorem calm_sec (x : SecretCall G) (h) : Calm T (down (.sec x h)) := calm_down nofun fun _ _ => id
theorem calm_ora (z) : Calm T (down (G := G) (.ora z)) := calm_down nofun fun _ _ => id
theorem calm_look : Calm T (down (G := G) .look) := calm_down nofun fun _ _ => id
theorem calm_audit (l : Link G) (b) : Calm T (down (.audit l b)) := calm_down nofun fun _ _ => id
theorem calm_step (l : Link G) (r p) : Calm T (down (.step l r p)) := calm_down nofun fun _ _ => id
theorem calm_wave (c ts y) : Calm T (down (G := G) (.sign c ts y)) := calm_down nofun fun _ _ => id
theorem calm_stop {l : Link G} (h : Fine T l) : Calm T (down (.abort l)) :=
  calm_down (fun _ e => by cases e; exact h) fun _ _ => id
theorem calm_hash (s parts) : Calm T (Hash (G := G) s parts) := calm_sec ..
theorem calm_mapM {ι : Type} {g : ι → W G β} (h : ∀ i, Calm T (g i)) : ∀ L : List ι, Calm T (L.mapM g)
  | [] => calm_pure _
  | i :: L => by rw [List.mapM_cons]; exact calm_bind (h i) fun _ => calm_bind (calm_mapM h L) fun _ => calm_pure _
theorem calm_filterAuxM {ι : Type} {g : ι → W G Bool} (h : ∀ i, Calm T (g i)) : ∀ L L' : List ι, Calm T (List.filterAuxM g L L')
  | [], _ => calm_pure _
  | i :: L, _ => calm_bind (h i) fun _ => calm_filterAuxM h L _
theorem calm_filterM {ι : Type} {g : ι → W G Bool} (h : ∀ i, Calm T (g i)) (L : List ι) : Calm T (L.filterM g) :=
  calm_bind (calm_filterAuxM h L []) fun _ => calm_pure _
theorem inv_set {s : Wires G} (i : Inv T s) {l : Link G} (h : Fine T l) (c : ℕ) : ∀ l' ∈ s.links.set c l, Fine T l' :=
  fun l' e => (List.mem_or_eq_of_mem_set e).elim (i l') (· ▸ h)
theorem inv_add {s : Wires G} (i : Inv T s) {l : Link G} (h : Fine T l) : ∀ l' ∈ s.links ++ [l], Fine T l' :=
  fun l' e => (List.mem_append.1 e).elim (i l') fun e => List.mem_singleton.1 e ▸ h

theorem calm_entry (l : Link G) (b f) : Calm T (l.entry b f) := by
  cases f <;> try exact calm_pure _
  simp only [Link.entry]
  split
  exacts [calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_audit ..]
theorem calm_message (l : Link G) (b) : Calm T (l.message b) := by
  refine calm_map _ (calm_mapM (fun f => calm_bind (calm_entry ..) fun x => ?_) _)
  dsimp only
  split
  exacts [calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_map _ (calm_mapM (fun _ => by exact calm_sec ..) _), calm_pure _]
theorem calm_put {l : Link G} (h : Fine T l) (c x) : Calm T (l.put c x) := by
  cases x
  case sent b => exact calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ => calm_message ..
  all_goals exact calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ => calm_pure _
theorem calm_spoiled (l : Link G) (x) : Calm T (l.spoiled x) := by
  refine calm_map _ (calm_filterM (fun ((f, j), y) => ?_) _)
  dsimp only
  split
  exacts [calm_map _ (calm_sec ..), calm_map _ (calm_sec ..), calm_pure _]
theorem stays_keyed {l : Link G} (h : Fine T l) (x s) : Stays T (l.keyed k x s) (Fine T) := by
  unfold Link.keyed
  dsimp only
  split
  all_goals
    refine calm_bind (by first | exact calm_pure _ | exact calm_hash ..) fun y => calm_bind (calm_need _) fun _ => calm_bind (calm_mapM (fun _ => ?_) _) fun _ =>
      calm_bind (calm_mapM (fun _ => calm_map _ (calm_sec ..)) _) fun _ => stays_pure (by exact h)
    exact calm_bind (calm_need _) fun _ => calm_map _ (calm_sec ..)
theorem calm_keyHash (key : KeyInfo) : Calm T (keyHash (G := G) key) :=
  calm_bind (calm_ora _) fun _ => calm_bind (calm_hash ..) fun _ => calm_hash ..
theorem stays_fork {c : Prop} [Decidable c] {m m' : W G β} {f : β → W G γ} {P P'} (h : Stays T m P) (h' : Stays T m' P)
    (u : ∀ b, P b → Stays T (f b) P') : Stays T (if c then m >>= f else m' >>= f) P' := by
  split
  exacts [h.bind u, h'.bind u]
theorem calm_fork {c : Prop} [Decidable c] {m : W G Unit} {f : Unit → W G γ} (h : Calm T m)
    (u : ∀ b, Calm T (f b)) : Calm T (if c then m >>= f else f ()) := by
  split
  exacts [calm_bind h u, u _]
theorem calm_reply {l : Link G} (h : Fine T l) (c x y) : Calm T (l.reply k c x y) := by
  unfold Link.reply
  refine stays_get.bind fun s _ => calm_bind (calm_need _) fun _ => calm_bind (calm_modify fun s i => by exact inv_set i (by exact h) c) fun _ => ?_
  split
  swap
  · exact stays_fail
  extract_lets -merge +onlyGivenNames j
  have h1 : ∀ u, Calm T (j u) := by
    intro u
    refine calm_bind (calm_spoiled ..) fun bad => stays_fork (calm_hash ..) (calm_pure _) fun rid _ => calm_bind (calm_hash ..) fun dg => ?_
    refine stays_fork (stays_keyed (by exact h) ..) (stays_pure (by exact h)) fun l' h' => stays_fork (calm_sec ..) (calm_pure _) fun a _ => ?_
    refine stays_fork (calm_bind (calm_sec ..) fun _ => calm_map _ (calm_sec ..)) (calm_pure _) fun wide _ => ?_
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
theorem holds_fail : Holds T (failure : W G β) := (stays_fail (P := fun _ => True)).holds
theorem stays_count : Stays T (down (G := G) .count) (· = T.length) :=
  ⟨fun _ i => ⟨nofun, fun _ => rfl, fun _ _ e => ⟨e.2, i, fun _ u => Option.some.inj u ▸ e.1⟩⟩⟩
theorem holds_start {j : Party G} {t : Task G} {f : Response G → W G γ} (h : ∀ y, Holds (T ++ [(j, t)]) (f y))
    (h' : ∀ y, (∀ b, y ≠ .sent b) → Holds T (f y)) :
    Holds T (down (.start j t) >>= f) := ⟨fun s i => ⟨nofun, fun _ => rfl, fun y T' e => by
  rcases e with rfl | ⟨rfl, e⟩
  · refine (h y).out s fun l m e a => ?_
    have := i l m e a
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1, this]
  · exact (h' y e).out s i⟩⟩
theorem holds_opening (j : Party G) (d) : Holds T (startRun k j d) := by
  unfold startRun
  refine stays_get.then fun s _ => ?_
  split
  swap
  · exact holds_fail
  extract_lets -merge +onlyGivenNames home
  split
  swap
  · exact holds_fail
  extract_lets -merge +onlyGivenNames S numbers held jp
  have h1 : ∀ u, Holds T (jp u) := by
    rintro ⟨t, keys⟩
    refine calm_then (calm_need _) fun _ => stays_count.then fun c hc => holds_start (fun y => ?_) fun y e => by
      cases y <;> first | exact holds_fail | exact absurd rfl (e _)
    cases y
    case sent b =>
      have f (l : Link G) (a : l.runBelow = .inl c) (e : (l.party, l.task) = (j, t)) : Fine (T ++ [(j, t)]) l := fun n u => by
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
theorem calm_elim {A B : Type} {y : A ⊕ B} {f : A → W G β} {g : B → W G β} (h : ∀ a, Calm T (f a)) (h' : ∀ a, Calm T (g a)) :
    Calm T (y.elim f g) := by cases y; exacts [h _, h' _]
theorem holds_act (x : ByteMove G) : Holds T (act k x) := by
  cases x with
  | ora | fn | fall => exact holds_fail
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
    refine calm_bind (calm_need _) fun _ => calm_bind calm_look fun _ => calm_bind (calm_wave ..) fun y => ?_
    cases y
    case sent b =>
      exact calm_bind (calm_hash ..) fun _ => calm_bind (calm_set (by exact inv_add i (by exact nofun))) fun _ => calm_put (by exact nofun) ..
    all_goals exact stays_fail
theorem calm_fall (h : Party G) : Calm T (fallHost k h) :=
  stays_get.bind fun s i => calm_bind (calm_need _) fun _ => calm_bind (calm_set fun _ m => by
    obtain ⟨l, m', rfl⟩ := List.mem_map.1 m
    split <;> exact i l m') fun _ => calm_down (fun _ e => by cases e) fun _ _ => id
theorem wire_blind (x : ByteMove G) (s : Wires G) (i : Inv T s) : Blind (vaults G) (Wires.answer k x s) T fun r T' => Inv T' r.2 := by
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
  | fall h => exact (calm_fall h).holds.out s i
  | _ => simp only [Wires.answer]; exact (holds_act _).out s i
theorem wire_run (B : ByteAdversary G α) (i) : Blind (vaults G) ((wire k α).run B i) [] fun _ _ => True :=
  Blind.aside _ ((Blind.serve (h := (wire k α).host) (I := fun s T => Inv T s) (fun x s _ j => (wire_blind x s j).below) (B i) _ _
    fun _ m => absurd m List.not_mem_nil).bind fun _ _ _ => trivial)
end MoulinMajority.Adaptive.OnBytes.Code.Mask
