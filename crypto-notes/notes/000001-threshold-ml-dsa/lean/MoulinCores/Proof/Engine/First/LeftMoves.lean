import MoulinCores.Proof.Engine.First.Left

/-! # The honest parties of the first kind, move by move -/
noncomputable section
namespace MoulinCores.Run.Client.Left
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Frame Over Core AfterMessage
open Wire.First (Lot Label Tag Twin Named tagKey tagOf testing)
open First (More desk Pooled Deposits lot ownGive replies moved poolOf)
open Unread (leaves_bind leaves_map leaves_mono leaves_all leaves_via)

section Own
variable {p : Profile} {R : Wire.Rings p} (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party)
/-- The message reads the kit. -/
def ReadsKit : Label R → Prop | .top .. => False | .stage _ t _ => t = p.last | _ => True
theorem send_kit {l : Label R} (h : ¬ ReadsKit l) (c m s₂) (x : R.Values) (a b ζ y ν j) :
    First.ownSend panel C C' c m s₂ { x with mask := a, cells := b } ζ y ν j l = First.ownSend panel C C' c m s₂ x ζ y ν j l := by
  cases l with
  | top => rfl
  | stage a t v => simp only [First.ownSend, Label.gather, if_neg (show ¬ t = p.last from h)]; rfl
  | _ => exact (h trivial).elim
theorem give_congr (c m) {x x' : R.Values} (h₁ : x.product = x'.product) (h₂ : x.gamma = x'.gamma) (h₃ : x.mask = x'.mask) (h₄ : x.cells = x'.cells)
    (κ j y) : ownGive panel C C' c m x κ j y = ownGive panel C C' c m x' κ j y := by
  simp only [ownGive, First.ownProducts, Wire.Rings.Outputs.zip, h₁, h₂, h₃, h₄]
end Own

variable [D : Draws] {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
  (X : F.Rules C C') {α β : Type} (key : Key) (s : First.Home F C C') (f : (F.setting C C').Func)
/-- The memory of the client. -/
def mem : Mem F := ⟨s.more, s.kept, fun j n => (s.helped j n).map helped, False⟩
def abs (u : A F C C') : Mem F × Left F C C' := (mem u.1, u.1.base, u.2)

omit D in
theorem top_phase {B : Book p} {c n i j msg r} (h : (effect C B c (.act n (.top i j msg))).1 = some r) :
    ∃ v, (effect C B c (.act n (.top i j msg))).2.phase j (n, i) = some (.topped, v) := by
  simp only [effect] at h ⊢
  split at h
  · simp only [acted] at h ⊢
    split_ifs at h ⊢ <;> exact ⟨{ msg }, by simp [Book.setPhase]⟩
  · cases h
omit D in
theorem owns_label {t : F.Front} (g : Owned C t) (W : Wire.First.Desk F.rings) (named pool) {x : MoulinCores.Call p} (hx : Late x) {B c j l}
    (ht : t.desk.book = (effect C B c x).2) (e : (W.note named pool t.desk.book x (effect C B c x).1).2 = some (j, l)) :
    Owns t j l.attempt .attempts ∧ (ReadsKit l → Owns t j l.kit .kits) := by
  generalize hr : (effect C B c x).1 = r at e
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try (simp [Wire.First.Desk.note] at e; done)
  cases x <;> first | exact hx.elim | skip
  all_goals rcases r with _ | r <;> simp only [Wire.First.Desk.note, reduceCtorEq] at e
  · cases e
    obtain ⟨v, z⟩ := top_phase hr
    exact ⟨(g.phase _ _ _ _ (ht ▸ z)).1, False.elim⟩
  · split at e
    · next z => cases e; exact ⟨(g.phase _ _ _ _ z).1, fun w => (g.phase _ _ _ _ z).2 (.inl (congrArg _ w))⟩
    · cases e
  · obtain ⟨v, z, e⟩ := Option.map_eq_some_iff.1 e
    cases e; exact ⟨(g.releases _ _ _ z).1, fun _ => (g.releases _ _ _ z).2⟩
omit D in
theorem testing_phase {B : Book p} {c x a j v} (e : testing (effect C B c x).2 x (effect C B c x).1 = some (a, j, v)) :
    ∃ t w, B.phase j a = some (t, w) := by
  rcases x with _ | _ | ⟨m, x⟩ | _ | _ <;> try (simp [testing] at e; done)
  generalize h : effect C B c (.act m x) = o at e ⊢
  obtain ⟨r, B'⟩ := o
  cases x <;> rcases r with _ | r <;> try (simp [testing] at e; done)
  obtain ⟨u, -, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  simp only [effect] at h
  split at h
  swap
  · cases h
  simp only [acted] at h
  split at h
  · exact ⟨_, _, ‹_›⟩
  · cases h
theorem a_send (r j l) : serveA X (s.send panel key r j l) f = (·, f) <$> onFirst (First.ownSend panel C C'.1 ((desk s.base.toFront s.more).crew r l)
    (s.named r l.attempt (r.nonce l.attempt.2) l.kit) (fun i => F.embQ (key.2.2 i)) (s.base.points key j l.attempt (r.nonce l.attempt.2) l.kit)
    (s.masks j l.attempt) (s.base.noise l.attempt j) (r.nonce l.attempt.2) j l) := a_after ..
theorem send_eq (g : Owned C s.base.toFront) {r j} {l : Label F.rings} (hr : s.base.desk.book.requests[l.attempt.1]? = some r)
    (h : Owns s.base.toFront j l.attempt .attempts ∧ (ReadsKit l → Owns s.base.toFront j l.kit .kits)) :
    (send panel key s.base.toFront s.more r j l).serve (serviceL N X key) (s.base, f) =
      (fun y => (y.1, s.base, y.2)) <$> serveA X (s.send panel key r j l) f := by
  rw [a_send, send, serve_seq, b_extra, extraL, up_pure, pure_bind, serviceL, b_after, Functor.map_map]
  simp only [Core.guard, if_pos h.1, if_pos (g.attempt h.1 hr).2]
  by_cases k : ReadsKit l
  · simp only [if_pos (h.2 k)]; rfl
  · exact congrArg (fun y => _ <$> onFirst y) (send_kit panel C C'.1 k ..)
theorem a_low (v : F.Las .low → F.F.Λ) (y : F.Las .low → p.Party → F.F.Λ) (l : List (F.Las .low)) : serveA X (l.forM fun i => First.port ((First.runPorts F C C').low i (v i) (y i))) f =
    pure ((), { f with store := l.foldl (fun t i => t.put .low i (v i) (y i)) f.store }) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, a_bind, ← List.forM_eq_forM]
    exact (congrArg (· >>= _) (a_user X _ f)).trans (ih _)
theorem a_high (v : F.Las .high → F.K.Λ) (y : F.Las .high → p.Party → F.K.Λ) (l : List (F.Las .high)) : serveA X (l.forM fun i => First.port ((First.runPorts F C C').high i (v i) (y i))) f =
    pure ((), { f with store := l.foldl (fun t i => t.put .high i (v i) (y i)) f.store }) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [List.forM_eq_forM, List.forM_cons, a_bind, ← List.forM_eq_forM]
    exact (congrArg (· >>= _) (a_user X _ f)).trans (ih _)
omit D in
theorem stored_other (short) (l) {k : Sort'} (hk : k ≠ .short ⟨16, by omega⟩) : LateLeft.stored key f short l k = f.store k := by
  unfold LateLeft.stored
  generalize f.store = t
  induction l generalizing t with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldl_cons, ih, Store.put]
    split_ifs
    · exact update_of_ne hk ..
    · rfl
omit D in
theorem tested_eq (W : Wire.Desk F.rings) (V : Wire.First.Desk F.rings) (e : V.tested = W.tested) (B) {x : MoulinCores.Call p} (r) (a b c d) :
    (W.note a b B x r).1.tested = (V.note c d B x r).1.tested := by
  rcases x with _ | _ | ⟨n, x⟩ | _ | _ <;> try exact e.symm
  cases x <;> rcases r with _ | r <;> first | exact e.symm | exact congrArg (insert _) e.symm

/-- The move, on both sides, with the invariant at its end. -/
def Meets (x : First.Turn F (F.setting C C').Adv) : Prop :=
  (fun r => (r.1.1, abs (r.1.2, r.2))) <$> serveA X (First.turn panel N (D.law p) (First.runPorts F C C') key x s) f =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (act panel N key s.base.toFront x (mem s)).serve (serviceL N X key) (s.base, f) ∧
  Leaves (fun r => Good (r.1.2.base, r.2)) (serveA X (First.turn panel N (D.law p) (First.runPorts F C C') key x s) f)
variable {s f} (g : Good (s.base, f))
include g
theorem common_leaves {x : F.Turn (F.setting C C').Adv} (h : Batch x) :
    Leaves (fun r => Good (r.1.2.base, r.2)) (serveA X (First.common N (D.law p) (First.runPorts F C C') key x s) f) := by
  rw [a_common N X key h]; exact leaves_map (leaves_via (good_left N X key h g) _)
theorem meets_hash (z) : Meets panel N X key s f (.hash z) := by
  simp only [Meets, First.turn, act]
  rw [a_map, a_look, serve_map, serviceL, b_after]
  simp only [Functor.map_map]
  exact ⟨rfl, leaves_map (leaves_all _ fun _ => g)⟩
theorem meets_draw (j) : Meets panel N X key s f (.draw j) := ⟨by
  simp only [First.turn, act, a_common N X key (x := .draw j) trivial, serve_map, Functor.map_map]
  exact congrArg (Functor.map _) (b_batch N X key _ _).symm, common_leaves N X key g (x := .draw j) trivial⟩
theorem meets_fail (j n) : Meets panel N X key s f (.fail j n) := ⟨by
  simp only [First.turn, act, a_common N X key (x := .fail j n) trivial, serve_map, Functor.map_map]
  exact congrArg (Functor.map _) (b_batch N X key _ _).symm, common_leaves N X key g (x := .fail j n) trivial⟩
theorem meets_engine (z) : Meets panel N X key s f (.engine z) := ⟨by
  simp only [First.turn, act, a_common N X key (x := .engine z) trivial, serve_map, Functor.map_map]
  exact congrArg (Functor.map _) (b_batch N X key _ _).symm, common_leaves N X key g (x := .engine z) trivial⟩
theorem meets_start (j x) : Meets panel N X key s f (.start j x) := by
  simp only [Meets, First.turn, act]
  split_ifs
  · refine ⟨?_, ?_⟩
    · simp only [a_map, a_common N X key (x := .start j x) trivial, serve_map, b_batch, Functor.map_map]
      refine congrArg₂ _ (funext fun r => ?_) (b_batch N X key _ _).symm
      split_ifs <;> rfl
    · rw [a_map]; refine leaves_map (leaves_mono (common_leaves N X key g (x := .start j x) trivial) fun r e => ?_)
      dsimp only; split_ifs <;> exact e
  · exact ⟨rfl, g⟩
theorem meets_collect (j n y) : Meets panel N X key s f (.collect j n y) := by
  simp only [Meets, First.turn, act, show (mem s).more = s.more from rfl]
  rcases s.more.helping s.base.toFront j n with _ | b
  · refine ⟨?_, ?_⟩
    · simp only [a_map, a_common N X key (x := .collect j n) trivial, serve_map, b_batch, Functor.map_map]
      refine congrArg₂ _ (funext fun r => ?_) (b_batch N X key _ _).symm
      split_ifs <;> rfl
    · dsimp only; rw [a_map]; refine leaves_map (leaves_mono (common_leaves N X key g (x := .collect j n) trivial) fun r e => ?_)
      dsimp only; split_ifs <;> exact e
  · have e : serveA X (First.port ((First.runPorts F C C').result j n)) f = pure (match f.stand j n with | .passed o => some o | _ => none, f) :=
      (a_user X (.result j n) f).trans (by simp only [user]; cases f.stand j n <;> rfl)
    have e' : (extra (.helper j n)).serve (serviceL N X key) (s.base, f) =
        pure (match f.stand j n with | .passed o => some (helped o) | _ => none, s.base, f) := b_extra ..
    simp only [a_bind, serve_seq]
    erw [e, e']
    simp only [pure_bind]
    cases f.stand j n <;> refine ⟨?_, g⟩ <;> try rfl
    refine congrArg (fun y => (pure (True, y, s.base, f) : W F C C' _)) ?_
    simp only [mem, Mem.mk.injEq, true_and, and_true]
    funext l m
    by_cases z : l = j
    · subst z; simp only [update_self, update_apply]; split_ifs <;> rfl
    · simp only [update_of_ne z]
theorem meets_key (d) : Meets panel N X key s f (.key d) := by
  simp only [Meets, First.turn, act]
  split_ifs with k
  · exact ⟨rfl, g⟩
  obtain ⟨k₁, k₂, k₃⟩ := g.2 k
  simp only [a_bind, serve_seq]
  erw [a_look, b_after]
  simp only [bind_map_left, _root_.map_bind]
  erw [a_common N X key (x := .key d.named.holds d.short) trivial, b_batch]
  simp only [LateLeft.left_key, if_neg k, up_pure, pure_bind, map_pure]
  have e (k' u) : (extra (.tags k' d)).serve (serviceL N X key) u = pure ((), u.1, if MayTag u.1.toFront u.2 then
    tagged (fun i => F.keyLow (k' i.1) i.2) (fun i => F.keyTop (k' i.2.1) i.2.2) d u.2 else u.2) := b_extra ..
  simp only [e, pure_bind, serve_pure, map_pure]
  by_cases t : KeyTest key.2.1
  · simp only [if_pos t, Option.isSome_some, if_true, a_bind, a_low, a_high, pure_bind, a_pure, map_pure]
    generalize hc : MayTag _ _ = c
    have : c := hc ▸ ⟨nofun, k₂, fun i => congrFun ((stored_other key f _ _ (k := .low) nofun).trans (congrFun k₃ _)) i,
      fun i => congrFun ((stored_other key f _ _ (k := .high) nofun).trans (congrFun k₃ _)) i⟩
    simp only [if_pos this]
    refine ⟨congrArg _ (funext fun k => ?_), leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => ?_⟩
    all_goals erw [a_low, pure_bind, a_high, pure_bind]
    exacts [rfl, ⟨g.1.same rfl rfl rfl rfl rfl rfl, fun z => (z trivial).elim⟩]
  · simp only [if_neg t, Option.isSome_none, Bool.false_eq_true, if_false, a_bind, a_pure, pure_bind, map_pure]
    simp only [if_neg (show ¬ MayTag (C' := C') { s.base.book { s.base.desk.book with key := none, keyed := True } with named := d.named.holds } f
      from fun z => z.1 rfl)]
    exact ⟨rfl, leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ =>
      ⟨g.1.same rfl rfl rfl rfl rfl rfl, fun z => (z trivial).elim⟩⟩
theorem meets_deposit (j y n) : Meets panel N X key s f (.deposit j y n) := by
  simp only [Meets, First.turn, act, show (mem s).more = s.more from rfl]
  split_ifs with h
  · simp only [a_map, a_after, serve_map, serviceL, b_after, Functor.map_map]
    refine ⟨congrArg (fun c => _ <$> onFirst c) (give_congr panel C C'.1 _ _ ?_ ?_ ?_ ?_ _ _ _), leaves_map (leaves_all _ fun _ => g)⟩
    rotate_left; rfl
    all_goals
      simp only [Frame.Home.points, Frame.Home.point, helperPoints, mem]
      try funext c
      split_ifs <;> [cases s.helped j _; skip] <;> rfl
  · exact ⟨rfl, g⟩
theorem meets_answer (a j e) : Meets panel N X key s f (.answer a j e) := by
  simp only [Meets, First.turn, act, show (mem s).more = s.more from rfl]
  rcases h₁ : s.base.desk.book.releases a j with _ | v
  · exact ⟨rfl, g⟩
  rcases h₂ : s.base.desk.book.requests[a.1]? with _ | r
  · exact ⟨rfl, g⟩
  dsimp only
  split_ifs
  · exact ⟨rfl, g⟩
  rw [serve_map, send_eq panel N X key s f g.1 (l := .answer a v e) h₂ ⟨(g.1.releases _ _ _ h₁).1, fun _ => (g.1.releases _ _ _ h₁).2⟩, a_map, a_send]
  simp only [Functor.map_map]
  exact ⟨rfl, leaves_map (leaves_all _ fun _ => g)⟩
theorem meets_late (x y) : Meets panel N X key s f (.late x y) := by
  simp only [Meets, First.turn, act, show (mem s).more = s.more from rfl]
  split_ifs with h
  swap
  · exact ⟨rfl, g⟩
  have e₁ (c : P Chal) : serveA X (c.via fun z => First.outer (.inr z)) f = (·, f) <$> c.via hashY := by
    rw [serveA, serve_via, ← serve_still]; congr 1
  have e₂ : (extra (.book x)).serve (serviceL N X key) (s.base, f) = (fun c => let r := effect C s.base.desk.book c x
      (r, { s.base with desk := { s.base.desk with
        book := r.2, tested := ((desk s.base.toFront s.more).note (fun _ => {}) 0 r.2 x r.1).1.tested } }, f)) <$> (hashes x s.base.desk.book).via hashY := by
    rw [b_extra, extraL, booked, if_pos h.1, via_step C N hashed _ (fun _ => rfl) (fun _ => rfl) h.1]
    simp only [up_map, Functor.map_map, tested_eq s.base.desk (desk s.base.toFront s.more) rfl _ _ _ _ (fun _ => {}) 0]
    rw [up, via_via]; simp only [hashed, via_call]; rfl
  rw [via_step C N (fun z => First.outer (.inr z)) _ (fun _ => rfl) (fun _ => rfl) h.1, a_bind, a_map, e₁, serve_seq]
  erw [e₂]
  simp only [Functor.map_map, bind_map_left, _root_.map_bind, show (desk s.base.toFront s.more).book = s.base.desk.book from rfl]
  suffices ∀ c, _ = _ ∧ Leaves _ _ from ⟨congrArg _ (funext fun c => (this c).1),
    leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun c _ => (this c).2⟩
  intro c
  have k := keeps_effect C s.base.desk.book c x
  generalize hs : ({ s with base := { s.base with desk := { s.base.desk with book := (effect C s.base.desk.book c x).2, tested :=
    ((desk s.base.toFront s.more).note (fun _ => {}) 0 (effect C s.base.desk.book c x).2 x (effect C s.base.desk.book c x).1).1.tested } } } : First.Home F C C') = s'
  have hb : s'.base.desk.book = (effect C s.base.desk.book c x).2 := hs ▸ rfl
  have g' : Good (s'.base, f) := ⟨g.1.effect c x (hs ▸ rfl) hb, fun z => by
    have := g.2 fun w => z (by rw [hb, k.keyed]; exact w)
    exact ⟨by rw [hb, k.key]; exact this.1, hs ▸ this.2.1, this.2.2⟩⟩
  have lab {j l} := owns_label g'.1 (desk s.base.toFront s.more) (fun _ => {}) 0 h.1 (j := j) (l := l) hb
  have se {j l r} hr h := send_eq panel N X key s' f g'.1 (r := r) (j := j) (l := l) hr h
  simp only [a_send] at se
  have sa := fun r j l => a_send panel X key s' f r j l
  rw [hb] at lab se
  subst hs
  generalize hn : ((desk s.base.toFront s.more).note (fun _ => {}) 0 (effect C s.base.desk.book c x).2 x (effect C s.base.desk.book c x).1).2 = o at lab
  rcases ho : o.bind fun u => ((effect C s.base.desk.book c x).2.requests[u.2.attempt.1]?).map (u, ·) with _ | ⟨⟨j, l⟩, req⟩
  · rcases ht : testing (effect C s.base.desk.book c x).2 x (effect C s.base.desk.book c x).1 with _ | ⟨a, j, v⟩
    · exact ⟨rfl, g'⟩
    obtain ⟨_, _, ph⟩ := testing_phase ht
    have ow := owns_mono (s' := ({ s.base.toFront with desk := { s.base.desk with book := (effect C s.base.desk.book c x).2, tested :=
      ((desk s.base.toFront s.more).note (fun _ => {}) 0 (effect C s.base.desk.book c x).2 x (effect C s.base.desk.book c x).1).1.tested } } : F.Front))
      (g.1.phase _ _ _ _ ph).1 (fun _ _ z => k.requests ▸ z) fun n => (k.passed j n).2
    simp only [a_bind, serve_seq]
    erw [a_look, b_after]
    simp only [bind_map_left, _root_.map_bind]
    refine ⟨congrArg _ (funext fun k => ?_), leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => g'⟩
    erw [b_extra]
    simp only [extraL, up_pure, pure_bind, Core.guard, if_pos ow]
    rfl
  · obtain ⟨u, h₁, h₂⟩ := Option.bind_eq_some_iff.1 ho
    obtain ⟨r, h₂, h₃⟩ := Option.map_eq_some_iff.1 h₂
    cases h₃
    simp only [a_bind, serve_seq]
    erw [se h₂ (lab h₁), sa]
    simp only [Functor.map_map, bind_map_left, _root_.map_bind]
    exact ⟨rfl, leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun _ _ => g'⟩
theorem meets (x) : Meets panel N X key s f x := by
  cases x
  exacts [meets_hash panel N X key g _, meets_key panel N X key g _, meets_draw panel N X key g _, meets_start panel N X key g _ _,
    meets_collect panel N X key g _ _ _, meets_fail panel N X key g _ _, meets_late panel N X key g _ _, meets_deposit panel N X key g _ _ _,
    meets_answer panel N X key g _ _ _, meets_engine panel N X key g _]
omit g

theorem code_abs (x) (u : A F C C') (g : Good (u.1.base, u.2)) :
    (fun r => (r.1, abs r.2)) <$> codeA panel N X key x u = codeB panel N X key x (abs u) := by
  rcases x with z | x
  · simp only [codeA, upon, client, serve_map, hashC, core, serve_call, serviceL, service, Functor.map_map]
  · simp only [codeA, upon, client, serve_seq, Functor.map_map]
    erw [b_extra, extraL, up_pure, pure_bind, b_extra, extraL, up_pure, pure_bind]
    refine (meets panel N X key g x).1.trans ?_
    simp only [abs, mem, not_true, or_self]
theorem _root_.MoulinCores.Run.clientLeft : ClientLeft := fun p F panel C C' X N key P t k _ => by
  have := serve_inv abs (Inv := fun u => Good (u.1.base, u.2)) (code_abs panel N X key) (fun x u g => by
    rcases x with z | x
    exacts [leaves_map (leaves_all _ fun _ => g), leaves_map (meets panel N X key g x).2]) P (s := ({}, first t))
    ⟨owned_start, fun _ => ⟨rfl, rfl, rfl⟩⟩
  refine le_of_eq ?_
  rw [wins, wins, show (({}, {}, first t) : Mem F × Left F C C') = abs ({}, first t) from rfl, ← this, mean_lawWith_map]
  simp only [abs, mem, not_false_eq_true, and_true]

end MoulinCores.Run.Client.Left
