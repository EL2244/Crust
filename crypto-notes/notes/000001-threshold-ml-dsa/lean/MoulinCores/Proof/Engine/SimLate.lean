import MoulinCores.Proof.Engine.SimLateBook
import MoulinCores.Proof.Engine.SimLateValues

/-! # The two sides agree on the steps after the message -/
noncomputable section
namespace MoulinCores.Run
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
namespace AfterMessage
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'} {key : Key} {α : Type}
  {s : F.Home C C'} {f : (F.setting C C').Func} {name : ℕ → Option F.Dg}

/-- Calls of the hash that were made give the same result again. -/
theorem again (q : P α) (hq : NoDraw q) {T : Tab (ZV F C C')} : ∀ r ∈ (law (q.via hashed) T).support, ∀ T', Grows r.2 T' →
    law (q.via hashed : O F C C' α) T' = .pure (r.1, T') := by
  induction q generalizing T with
  | ret a => intro r hr T' _; rw [show r = (a, T) from (PMF.mem_support_pure_iff _ _).1 hr]; rfl
  | draw => exact hq.elim
  | ask z k ih =>
    intro r hr T' g
    have e (T) : law ((Prog.ask z k).via hashed : O F C C' α) T = (ro ν (.inl (.inr z)) T).bind fun u => law ((k u.1).via hashed) u.2 := by
      show law (hashed z >>= fun u => (k u).via hashed) T = _
      rw [law_bind]; exact congrArg (PMF.bind · _) (lawWith_call ..)
    rw [e] at hr ⊢
    obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    rw [ro_some ν (g _ _ (law_grows _ r hr _ _ (ro_grows hu).2)), PMF.pure_bind]
    exact ih u.1 (hq u.1) r hr T' g
theorem hashes_noDraw (x : MoulinCores.Call p) (B : Book p) : NoDraw (hashes x B) := by
  unfold hashes
  split
  · split
    · exact fun _ _ _ _ => trivial
    · trivial
  · trivial

theorem names_keep (h : Names N s f name) {D : Desk F.rings} (k : Keeps s.desk.book D.book) : Names N { s with desk := D } f name where
  key := by simp only [k.key, k.keyed]; exact h.key
  plain := by simp only [k.spoiled, k.agreed]; exact h.plain
  orders := by simp only [k.requests]; exact h.orders
  salts := h.salts
  named := h.named
  request := by simp only [k.requests]; exact h.request
  unlisted := h.unlisted
  status := by simp only [ne_eq, k.idle]; exact h.status
  runs := h.runs
  batch := by simp only [k.passed]; exact h.batch
  results := by simp only [k.passed]; exact h.results
  held j y e := by simpa only [k.passed, k.requests] using h.held j y (k.held j y e)
  carried := by simp only [ne_eq, k.idle, k.passed, k.requests]; exact h.carried
  phase j a t v e := by
    obtain ⟨t₀, v₀, e₀, z⟩ := k.phase j a t v e
    obtain ⟨a₁, a₂, a₃⟩ := h.phase j a t₀ v₀ e₀
    simp only [k.passed, k.rounded, k.requests]
    refine ⟨a₁, a₂, fun w => ?_⟩
    rcases z w with ⟨w, e⟩ | w
    · rw [e]; exact a₃ w
    · exact h.held j _ w
  rounded := by simp only [k.passed, k.rounded]; exact h.rounded
  tries := by simp only [k.tries]; exact h.tries
theorem desks_keep {W W' D : Desk F.rings} (h : Desks s f name W) (k : Keeps s.desk.book D.book) (e₀ : W'.book = graft D.book W.book)
    (e₁ : W'.named = W.named) (e₂ : W'.lead = W.lead) (e₃ : W'.marks = D.marks) (e₄ : W'.tested = D.tested) :
    Desks { s with desk := D } f name W' := by
  have r : W'.book.rounded = W.book.rounded := by rw [e₀, h.book]; exact k.rounded
  refine ⟨by rw [e₀]; rfl, e₃, e₄, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [e₀, k.requests]; exact h.made
  · simp only [e₀]; exact h.started
  · simp only [e₀]; exact h.entered
  · simp only [e₀]; exact h.tries
  · simp only [e₁, k.keyed]; exact h.key
  · simp only [e₀, e₁, ne_eq, k.passed]; exact h.passed
  · simp only [r, e₂]; exact h.lead
theorem secrets_keep {W W' D : Desk F.rings} {V y} (h : Secrets key s f name W V y) (hd : Desks s f name W) (k : Keeps s.desk.book D.book)
    (e₀ : W'.book = graft D.book W.book) (e₂ : W'.lead = W.lead) : Secrets key { s with desk := D } f name W' V y := by
  have r : W'.book.rounded = W.book.rounded := by rw [e₀, hd.book]; exact k.rounded
  refine { h with tries := ?_, noise := ?_, rounded := ?_ }
  · simp only [e₀, k.requests]; exact h.tries
  · simp only [e₀]; exact h.noise
  · simp only [r, e₂]; exact h.rounded

/-- The sender and label of a message, with the request of its batch. -/
def target (B : Book p) (sends : Option (p.Party × Label)) : Option ((p.Party × Label) × MoulinCores.Request p) :=
  sends.bind fun m => (B.requests[m.2.attempt.1]?).map (m, ·)
/-- The message on the left. -/
def mine (key : Key) (s : F.Home C C') : Option ((p.Party × Label) × MoulinCores.Request p) → O F C C' (Option (Message F.rings))
  | some ((j, l), r) => (fun m => some ⟨l, m⟩) <$> outer (ownSend C C'.1 ⟨r.crew, s.slots r l.attempt l.kit, (s.desk.setting r l).marks, s.lead j l.attempt⟩
      (s.points key j l.attempt (r.nonce l.attempt.2) l.kit) (s.noise l.attempt j) j l)
  | none => pure none
/-- The message on the right. -/
def theirs (key : Key) (W : Desk F.rings) (V : Vault p) (y : Name → p.Party → Vec 5 Fq) :
    Option ((p.Party × Label) × MoulinCores.Request p) → O F C C' (Option (Message F.rings))
  | some ((j, l), r) => (fun m => some ⟨l, m⟩) <$> outer (send C C'.1 (W.setting r l) (values key W V l.attempt l.kit) (y l.attempt j) j l)
  | none => pure none
theorem left_late {x : MoulinCores.Call p} {marks} (h : Late x ∧ s.desk.Admits N x) : lateLeft N X key (.late x marks) (s, f) =
    (hashes x s.desk.book).via hashed >>= fun c =>
      let e := effect C s.desk.book c x; let o := s.desk.note (fun _ => default) marks e.2 x e.1
      (fun m => ((e.1, m), { s with desk := o.1 }, f)) <$> mine key { s with desk := o.1 } (target e.2 o.2) := by
  show Over.left N X key _ _ = _
  simp only [Over.left, turnWith, Frame.turn, if_pos h]
  rw [serveRuns_bind]
  erw [serveRuns_refused]
  rw [refused, via_step C N hashed _ (fun _ => rfl) (fun _ => rfl) h.1]
  simp only [Functor.map_map, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun c => ?_)
  simp only [target]
  generalize Option.bind _ _ = o
  rcases o with _ | ⟨⟨j, l⟩, r⟩
  · rfl
  · simp only [mine, serveRuns_bind, serveRuns_pure, _root_.map_bind, map_pure, Functor.map_map]
    erw [serveRuns_outer]
    simp only [bind_map_left, bind_pure_comp, Functor.map_map]
    rfl
theorem right_late {x : MoulinCores.Call p} {marks} {c : F.Copy C C'} {W V y} (h : Late x ∧ c.desk.Admits N x) (hW : W.Admits N x) :
    served N key (lateMove N X) (.late x marks) (c, W, V, y) = (hashes x W.book).via hashed >>= fun u =>
      let e := effect C W.book u x; let o := W.note (fun _ => default) marks e.2 x e.1
      theirs key o.1 V y (target e.2 o.2) >>= fun m => (fun u' =>
        let e' := effect C c.desk.book u' x
        ((e.1, m), { c with desk := (c.desk.note (fun _ => default) marks e'.2 x e'.1).1 }, o.1, V, y)) <$> (hashes x c.desk.book).via hashed := by
  have mv : Wire.move C C'.1 N key (.call x (fun _ => default) marks) (W, V, y) =
      (hashes x W.book).via (fun z => call (R := Two (fun _ => Out) Table.Val) (.inl z)) >>= fun u =>
        let e := effect C W.book u x; let o := W.note (fun _ => default) marks e.2 x e.1
        match target e.2 o.2 with
        | some ((j, l), r) => (fun m => ((e.1, some ⟨l, m⟩), o.1, V, y)) <$>
            send C C'.1 (o.1.setting r l) (values key o.1 V l.attempt l.kit) (y l.attempt j) j l
        | none => pure ((e.1, none), o.1, V, y) := by
    rw [Wire.move, if_pos hW, serve_step C N (fun z => call (R := Two (fun _ => Out) Table.Val) (.inl z)) _ V (fun _ => rfl)
      (fun z hz => by simp [hz]) h.1, bind_map_left]
    refine congrArg _ (funext fun u => ?_)
    dsimp only [target]
    have := h.1
    cases x with
    | act n x =>
      cases x <;> first
        | exact this.elim
        | (generalize Option.bind _ _ = o; rcases o with _ | ⟨⟨j, l⟩, r⟩ <;> first | rfl | exact bind_pure_comp ..)
    | _ => generalize Option.bind _ _ = o; rcases o with _ | ⟨⟨j, l⟩, r⟩ <;> first | rfl | exact bind_pure_comp ..
  simp only [served, lateMove, starMove, Copy.move, if_pos h, serveWire_bind]
  erw [serveWire_move]
  rw [Draws.other _ _ _ _ _ _ _ _ (by have := h.1; rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> first | trivial | (cases x <;> first | trivial | exact this.elim)), mv]
  simp only [outer, via_bind, via_via, via_call, _root_.map_bind, bind_assoc]
  refine congrArg _ (funext fun u => ?_)
  have rest (w : Wire.State (R := F.rings)) := serveWire_refused (C := C) (C' := C') (N := N) (key := key) w (Book.step C N x c.desk.book)
  rw [refused, via_step C N hashed _ (fun _ => rfl) (fun _ => rfl) h.1] at rest
  generalize target _ _ = o
  rcases o with _ | ⟨⟨j, l⟩, r⟩
  · simp only [theirs, via_pure, pure_bind]
    erw [rest]
    simp
  · simp only [theirs, outer, via_map, bind_map_left]
    refine congrArg _ (funext fun m => ?_)
    erw [rest]
    simp
end AfterMessage
open AfterMessage

theorem simLate (vs : ValuesShown) (vo : ValuesOut) : SimLate := by
  intro p F C C' X N key x G hx
  obtain ⟨x, marks, rfl⟩ : ∃ x' m, x = .late x' m := by cases x <;> first | exact hx.elim | exact ⟨_, _, rfl⟩
  refine agree_of fun s f c W V y T R => ?_
  have hc : c.toFront = s.toFront := R.front
  have hdesk : c.desk = s.desk := congrArg (·.desk) hc
  have hd : Desks s f c.name W := R.desks
  have adm : W.Admits N x ↔ s.desk.Admits N x := by unfold Desk.Admits; rw [hd.tested]
  by_cases h : Late x ∧ s.desk.Admits N x
  · rw [left_late h, right_late (hdesk ▸ h) (adm.2 h.2), hd.book, hashes_graft, hdesk]
    refine coupled_same _ fun u hu g => ?_
    dsimp only
    rw [effect_graft]
    dsimp only
    set e := effect C s.desk.book u.1 x with he
    obtain ⟨p₁, p₂, p₃⟩ := note_pair s.desk W (fun _ => default) (fun _ => default) marks (B := e.2) (B' := W.book) x e.1 hd.marks hd.tested
    obtain ⟨q₁, -, -⟩ := note_late C s.desk (fun _ => default) marks s.desk.book u.1 h.1 e.2
    obtain ⟨w₁, w₂, w₃⟩ := note_late C W (fun _ => default) marks s.desk.book u.1 h.1 (graft e.2 W.book)
    rw [← he] at q₁ w₁ w₂ w₃
    set D := s.desk.note (fun _ => default) marks e.2 x e.1 with hD
    set W' := W.note (fun _ => default) marks (graft e.2 W.book) x e.1
    have k : Keeps s.desk.book D.1.book := q₁ ▸ keeps_effect C s.desk.book u.1 x
    have same : theirs (C := C) (C' := C') key W'.1 V y (target (graft e.2 W.book) W'.2) = mine key { s with desk := D.1 } (target e.2 D.2) := by
      rw [p₁, show target (graft e.2 W.book) D.2 = target e.2 D.2 from rfl]
      rcases ht : target e.2 D.2 with _ | ⟨⟨j, l⟩, r⟩
      · rfl
      obtain ⟨⟨j', l'⟩, z₁, z₂⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨r', z₄, z₃⟩ := Option.map_eq_some_iff.1 z₂
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (j' = j ∧ l' = l) ∧ r' = r := by simpa using z₃
      obtain ⟨t, v, ph, kit⟩ := sends_late C s.desk _ marks s.desk.book u.1 x z₁
      refine congrArg (fun m => _ <$> outer m) (send_eq G vs vo R.sound R.names hd R.secrets W'.1 w₂ w₃ l'
        (by rw [← k.requests, q₁]; exact z₄) ph (fun hl => ?_) _ (by simp only [Desk.setting, p₂])).symm
      cases l' with
      | top => exact hl.elim
      | stage a t' v' => exact R.names.held j' _ (kit hl)
      | release a v' => obtain ⟨rfl, rfl⟩ := kit; exact (R.names.phase j' _ _ _ ph).2.2 (.inr rfl)
    rw [same, ← bind_pure_comp]
    refine coupled_same _ fun m _ g' => ?_
    rw [law_map, again _ (hashes_noDraw x _) u hu m.2 g', PMF.pure_map]
    refine Coupled.pure ⟨rfl, ?_⟩
    have R' := R.grow (g.trans g')
    have b : W'.1.book = graft D.1.book W.book := by rw [w₁, q₁]
    exact { R' with
      front := by show ({ c.toFront with desk := D.1 } : F.Front) = { s.toFront with desk := D.1 }; rw [hc]
      pub := fun k' e => R.pub k' (k.key ▸ e)
      names := names_keep R.names k
      desks := desks_keep hd k b w₂ w₃ p₂ p₃
      secrets := secrets_keep R.secrets hd k b w₃ }
  · have e₁ : lateLeft N X key (.late x marks) (s, f) = pure ((Call.refuse x, none), s, f) := by
      show Over.left N X key _ _ = _
      simp only [Over.left, turnWith, Frame.turn, if_neg h]; rfl
    have e₂ : served N key (lateMove N X) (.late x marks) (c, W, V, y) = pure ((Call.refuse x, none), c, W, V, y) := by
      simp only [served, lateMove, starMove, Copy.move, hdesk, if_neg h]; rfl
    rw [e₁, e₂]
    exact Coupled.pure ⟨rfl, R⟩

end MoulinCores.Run
