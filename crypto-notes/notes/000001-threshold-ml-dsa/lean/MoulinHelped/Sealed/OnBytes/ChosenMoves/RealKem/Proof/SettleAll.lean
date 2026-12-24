import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.SettleRuns
/-! # The books and their dictionary -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
set_option linter.unusedSectionVars false
variable [RealKem.Data]
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open MoulinHelped.Sealed.OnBytes.Settle (Shows shows_party modeX tabling Draws owned rest Exit reply_cases Settled settled)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type} {k : Kern G} {s s' : St G}

/-- The books with the tasks of the game. -/
def Kern.at (k : Kern G) (f : Dig → Task G) : Kern G := { k with roots := k.roots.map fun x => (x.1, f x.1, x.2.2) }
theorem lookup_at (f : Dig → Task G) (rid) : (k.at f).roots.lookup rid = (k.roots.lookup rid).map fun x => (f rid, x.2) := by
  show List.lookup rid (k.roots.map _) = _
  induction k.roots with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.lookup_cons, List.lookup_cons]
    split
    · rename_i e; rw [eq_of_beq e]; rfl
    · exact ih
/-- The tasks differ in the numbers of keys alone. -/
def Alike (t t' : Task G) : Prop := t'.rounders = t.rounders ∧ (t' matches .batch ..) = (t matches .batch ..)
theorem alike_task (d : Dict G) (t : Task G) : Alike t (d.task false t) ∧ (d.task false t).parties ∪ (d.task false t).receivers = everyone t := by
  rcases t with _ | ⟨S, key, K, _ | n, w, T⟩ | _ <;> exact ⟨⟨rfl, rfl⟩, rfl⟩
/-- What the dictionary holds of the runs that the books name. -/
structure Dk (k : Kern G) (s : St G) : Prop where
  alike : ∀ rid t root, k.roots.lookup rid = some (t, root) → Alike t (s.γ.real rid)
  tasks : ∀ rid t root j c, k.roots.lookup rid = some (t, root) → root j = .inl c → s.d.tasks.lookup c = some t
  sids : ∀ rid x, s.d.sids.lookup rid = some x → k.roots.lookup rid = some x
  rids : ∀ rid j, ∀ p ∈ k.base.lookup (rid, j), (s.d.rids.lookup p.no).isSome
def All (k : Kern G) (s : St G) : Prop := Inv (k.at s.γ.real) s ∧ Dk k s
def Keep (s s' : St G) : Prop := s'.γ.real = s.γ.real ∧ s'.d.tasks = s.d.tasks ∧ s'.d.rids = s.d.rids ∧ s'.d.sids = s.d.sids
theorem Dk.keep (h : Dk k s) (u : Keep s s') : Dk k s' := ⟨u.1 ▸ h.alike, u.2.1 ▸ h.tasks, u.2.2.2 ▸ h.sids, u.2.2.1 ▸ h.rids⟩
theorem All.wider (h : All k s) (u : Wider s s') (o : ∀ j rid, (j, rid) ∈ s'.γ.opened → (j, rid) ∈ s.γ.opened ∨
    ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no) (kp : Keep s s') : All k s' := ⟨kp.1 ▸ h.1.wider u o, h.2.keep kp⟩
def Still' (s s' : St G) : Prop := Still₀ s s' ∧ Keep s s'
theorem Still'.refl : Still' s s := ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem Keep.trans {s'' : St G} (h : Keep s s') (h' : Keep s' s'') : Keep s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩
theorem Still'.trans {s'' : St G} (h : Still' s s') (h' : Still' s' s'') : Still' s s'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem All.still (h : All k s) (u : Still' s s') : All k s' := ⟨u.2.1 ▸ h.1.still u.1, h.2.keep u.2⟩
theorem All.grown (h : All k s) (u : Grown s s') : All k s' := by
  have kp : Keep s s' := by obtain ⟨l, rfl⟩ := u; exact ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨kp.1 ▸ h.1.grown u, h.2.keep kp⟩
theorem Filled.keep (h : Filled s s') : Keep s s' := by obtain ⟨l, l', rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
theorem Inv.dict (h : Inv k s) (d : Dict G) : Inv k { s with d := d } := h.still ⟨rfl, rfl, rfl⟩
theorem Dk.base (h : Dk k s) {y dealt} (n : (s.d.rids.lookup y.2.no).isSome) : Dk { k with base := y :: k.base, dealt := dealt } s :=
  ⟨h.alike, h.tasks, h.sids, fun rid j p m => (lookup_new (a' := y.1) (b' := y.2) m).elim (fun e => e.2 ▸ n) fun e => h.rids rid j p e.2⟩
theorem All.rooted (h : All k s) {rid t l} (n : k.roots.lookup rid = none) (b : Begun (s.d.task false t) (honest (everyone t)) s l s') (d : Noted t s l s') :
    All { k with roots := (rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots } { s' with γ.real := update s'.γ.real rid (s.d.task false t) } := by
  have g := b.2.1
  have off {y} (u : y ≠ rid) : ((rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots).lookup y = k.roots.lookup y := by
    rw [List.lookup_cons, beq_false_of_ne u]
  have ne {y x} (e : k.roots.lookup y = some x) : y ≠ rid := fun c => by rw [c, n] at e; cases e
  obtain ⟨⟨x, e⟩, old, new⟩ := d
  constructor
  · have i := h.1.rooted (rid := rid) (by rw [lookup_at, n]; rfl) ((alike_task s.d t).2 ▸ b)
    have : (k.roots.map fun x => (x.1, update s'.γ.real rid (s.d.task false t) x.1, x.2.2)) = k.roots.map fun x => (x.1, s.γ.real x.1, x.2.2) :=
      List.map_congr_left fun x m => by
        rw [update_of_ne, g]
        intro c
        have : (k.roots.lookup rid).isSome := List.lookup_isSome_iff.2 ⟨x, m, by simp [c]⟩
        rw [n] at this; cases this
    simp only [Kern.at, List.map_cons, update_self, this]
    exact i.wider { Wider.refl (s := s') with } fun _ _ => .inl
  refine ⟨fun y t' root m => ?_, fun y t' root j c m m' => ?_, fun y z m => ?_, fun y j p m => ?_⟩
  · rcases lookup_new m with ⟨rfl, z⟩ | ⟨u, m⟩
    · cases z; simpa using (alike_task s.d t).1
    · simpa [update_of_ne u, g] using h.2.alike _ _ _ m
  · rcases lookup_new m with ⟨rfl, z⟩ | ⟨u, m⟩
    · cases z
      rcases z : l.lookup j with _ | v <;> simp only [z] at m'
      · cases m'
      · exact new j c ((show v = _ from m') ▸ mem_of_lookup z)
    · exact (old c ((h.1.root y _ root j c (by rw [lookup_at, m]; rfl) m').2.2.2.2.1 _ _ m')).trans (h.2.tasks _ _ _ _ _ m m')
  · have m := h.2.sids y z (by rw [e] at m; exact m)
    exact (off (ne m)).trans m
  · have := h.2.rids y j p m; rw [e]; exact this
theorem tr_ghost {p : Deeds G α} {Q : α → St G → Prop} (f) (h : Tr p { s with γ.real := f } Q) : Tr p s Q :=
  Sim.mono h (fun _ _ t => { t with }) fun _ _ _ _ q => q

/-! ## The moves through the dictionary -/
theorem tr_ora (z) : Tr (deed (.ora z)) s fun _ => Still' s := tr_deed _ (.map _ ((tc_online _).mono fun _ _ _ q => ⟨q, by rw [q.2.2], rfl, rfl, rfl⟩))
theorem tr_next (c r h) : Tr (deed (.next c r h)) s fun _ => Still' s := tr_deed _ <|
  tc_stores.bind fun l _ _ u => (tc_online _).bind fun _ _ _ v => tc_stores.bind fun l' s₃ _ w => .ret <| by
    have q := u.trans (v.trans w)
    refine ⟨q, by show s₃.γ.real = _; rw [q.2.2], ?_⟩
    dsimp only
    split
    · split_ifs <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
theorem tr_sign (c ts m) : Tr (deed (.sign c ts m)) s fun _ => Still' s := tr_deed _ <|
  tc_late.bind fun _ _ _ u => (tc_online _).bind fun _ s₂ _ v => .ret ⟨u.trans v, by show s₂.γ.real = _; rw [(u.trans v).2.2], rfl, rfl, rfl⟩
theorem tr_fast (c ts m x) : Tr (deed (.fast c ts m x)) s fun _ => Still' s := tr_deed _ <|
  tc_late.bind fun _ _ _ u => (tc_online _).bind fun _ s₂ _ v => .ret ⟨u.trans v, by show s₂.γ.real = _; rw [(u.trans v).2.2], rfl, rfl, rfl⟩
theorem tr_onward (c r x) : Tr (deed (.onward c r x)) s fun _ => Still' s :=
  tr_deed _ (.map _ ((tc_online _).mono fun _ _ _ q => ⟨q, by rw [q.2.2], rfl, rfl, rfl⟩))
theorem tr_test (c r) : Tr (deed (.test c r)) s fun _ => Still' s :=
  tr_deed _ (.map _ ((tc_online _).mono fun _ _ _ q => ⟨q, by rw [q.2.2], rfl, rfl, rfl⟩))
theorem tr_abort (h : All k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : Tr (deed (.abort p.no)) s fun y s' =>
    All k s' ∧ Over s' p.no ∧ ∀ keys d, y = .disclosed keys d → Shown'' s' rid j p keys d :=
  tr_deed _ (.map _ ((tc_abort h.1 e₀).mono fun _ s' _ ⟨⟨g, i⟩, q⟩ => ⟨⟨Inv.dict (show Inv (k.at s'.γ.real) s' by rw [g]; exact i) _, h.2.keep ⟨by show s'.γ.real = _; rw [g], rfl, rfl, rfl⟩⟩, q⟩))
/-- A reply reaches the game, between two looks. -/
theorem tr_reply {c r p o t} {P : Response G → St G → Prop} (tk : s.d.tasks.lookup c = some t)
    (ok : s.d.rids.lookup c = none → ∀ x ∈ s.d.sids.lookup r.sid, x = (t, r.nonces))
    (h : ∀ s₁, Still₀ s s₁ → Tc (move (.reply c r p) o) s₁ P) (still : ∀ y s₂ s₃, P y s₂ → Still₀ s₂ s₃ → P y s₃) :
    Tr (deed (.reply c r p o)) s fun y s' => P y.1 s' ∧ s'.d.tasks = s.d.tasks ∧ ((s.d.rids.lookup c).isSome ∧ s'.d.rids = s.d.rids ∧ s'.d.sids = s.d.sids ∨
      s'.d.rids = (c, r.sid) :: s.d.rids ∧ s'.d.sids = (r.sid, t, r.nonces) :: s.d.sids) := tr_deed _ <| by
  simp only [Step.translate, tk]
  rw [if_neg fun ⟨a, x, m, n⟩ => n (ok (Option.isNone_iff_eq_none.1 a) x m)]
  refine tc_late.bind fun n s₁ _ u => (h s₁ u).bind fun y s₂ _ v => tc_late.bind fun n' s₃ _ w => .ret ?_
  by_cases e : (s.d.rids.lookup c).isNone <;> simp only [e, if_true, if_false, Bool.false_eq_true] <;> split_ifs
  all_goals refine ⟨still _ _ _ v w, by trivial, ?_⟩
  all_goals first | exact .inr ⟨by trivial, by trivial⟩ | (refine .inl ⟨?_, by trivial, by trivial⟩; simpa [Option.isSome_iff_ne_none] using e)
theorem batch_attempts {t : Task G} : t.Ok → ((t matches .batch ..) = true ↔ t.attempts ≠ 0) := fun ok => by
  cases t with
  | batch S key K => have := ok.2.2.2.1; simp only [Task.attempts]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  | _ => simp [Task.attempts]
theorem tr_deal (h : All k s) {rid t root i no named} {x : Sown G} {v₀} (e : k.roots.lookup rid = some (t, root)) (e' : root i = .inl no)
    (n : k.dealt.lookup (rid, i) = none) (nm : ∀ j ∉ G.corrupt, named j = none) (xr : x.rid = rid) : let fl : Bool := ¬ t matches .batch ..
    Tr (deed (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩ (some (x, v₀, fl)))) s fun y s' =>
      All { k with base := ((rid, i), ⟨no, i ∈ t.rounders ∧ ¬ fl, none, false, none, 0⟩) :: k.base, dealt := ((rid, i), bodyOf y.1) :: k.dealt } s' := by
  intro fl
  have eK : (k.at s.γ.real).roots.lookup rid = some (s.γ.real rid, root) := by rw [lookup_at, e]; rfl
  have ba := batch_attempts (h.1.root _ _ _ _ _ eK e').1
  obtain ⟨al₁, al₂⟩ := h.2.alike _ _ _ e
  rw [al₂] at ba
  refine (tr_reply (P := fun y s' => s'.γ.real = s.γ.real ∧ Inv { k.at s.γ.real with
      base := ((rid, i), ⟨no, i ∈ t.rounders ∧ ¬ fl, none, false, none, 0⟩) :: k.base, dealt := ((rid, i), bodyOf y) :: k.dealt } s')
    (h.2.tasks _ _ _ _ _ e e') (fun _ y m => Option.some.inj ((h.2.sids _ _ m).symm.trans e)) (fun s₁ u => ?_)
    fun _ _ _ v w => ⟨by rw [w.2.2]; exact v.1, v.2.still w⟩).mono fun y s' ⟨⟨g, i⟩, tk, q⟩ => ⟨g ▸ i, ?_⟩
  · refine (tc_deal rfl ((h.1.still u).late _) (fun f => ?_) ?_ eK e' n nm xr).mono fun _ _ _ q => ⟨q.1.trans (congrArg _ u.2.2), q.2⟩
    · exact not_not.1 fun z => by simp [fl, ba.2 z] at f
    · simp only [fl, al₁, ← ba, decide_eq_true_eq, not_not]
  obtain ⟨z, a, b⟩ | ⟨a, b⟩ := q
  · exact (h.2.keep ⟨g, tk, a, b⟩).base (a ▸ z)
  · refine Dk.base ⟨g ▸ h.2.alike, tk ▸ h.2.tasks, fun y z m => ?_, fun y j p m => a ▸ lookup_more _ (h.2.rids y j p m)⟩ (by rw [a]; simp)
    rw [b] at m
    exact (lookup_new m).elim (fun q => by rw [q.1, q.2]; exact e) fun q => h.2.sids _ _ q.2
theorem All.task (h : All k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : ∃ t, s.d.tasks.lookup p.no = some t := by
  obtain ⟨t', root, e, e'⟩ := h.1.based _ _ _ e₀
  rw [lookup_at] at e
  obtain ⟨⟨t, _⟩, m, z⟩ := Option.map_eq_some_iff.1 e
  cases z
  exact ⟨t, h.2.tasks _ _ _ _ _ m e'⟩
/-- A later reply, to a run that has its identifier. -/
theorem tr_later {c r p o} {P : Response G → St G → Prop} (h : All k s) {rid j q} (e₀ : k.base.lookup (rid, j) = some q) (no : q.no = c)
    (mv : ∀ s₁, Still₀ s s₁ → Tc (move (.reply c r p) o) s₁ P) (still : ∀ y s₂ s₃, P y s₂ → Still₀ s₂ s₃ → P y s₃) :
    Tr (deed (.reply c r p o)) s fun y s' => P y.1 s' ∧ s'.d.tasks = s.d.tasks ∧ s'.d.rids = s.d.rids ∧ s'.d.sids = s.d.sids := tr_deed _ <| by
  subst no
  obtain ⟨t, tk⟩ := h.task e₀
  have e : (s.d.rids.lookup q.no).isNone = false := by simpa using h.2.rids _ _ _ e₀
  simp only [Step.translate, tk, e, Bool.false_eq_true, false_and, if_false]
  refine tc_late.bind fun n s₁ _ u => (mv s₁ u).bind fun y s₂ _ v => tc_late.bind fun n' s₃ _ w => .ret ?_
  split_ifs <;> exact ⟨still _ _ _ v w, rfl, rfl, rfl⟩
theorem tr_feed (h : All k s) {j p r handed salt} {x : Sown G} (e₀ : k.base.lookup (x.rid, j) = some p) (xi : x.i = j) (nf : k.failed.lookup (x.rid, j) = none)
    (reg : (s.u.sown.lookup x).isSome ∨ ¬ s.u.Free x) :
    Tr (deed (.reply p.no r ⟨fun _ => none, handed, ∅⟩ (some (x, salt, false)))) s fun y s' => ∀ load,
      let k' := { k with base := ((x.rid, j), { p with load := load, drawn := some (p.drawn.getD (x, salt)) }) :: k.base }
      All k' s' ∧ Can k' s' j x.rid (bodyOf y.1) (some (some (p.drawn.getD (x, salt)))) :=
  (tr_later (P := fun y s' => s'.γ.real = s.γ.real ∧ ∀ load,
      let k' := { k.at s.γ.real with base := ((x.rid, j), { p with load := load, drawn := some (p.drawn.getD (x, salt)) }) :: k.base }
      Inv k' s' ∧ Can k' s' j x.rid (bodyOf y) (some (some (p.drawn.getD (x, salt))))) h e₀ rfl
    (fun s₁ u => (tc_feed rfl ((h.1.still u).late _) e₀ xi nf (by show (s₁.u.sown.lookup x).isSome ∨ ¬ s₁.u.Free x; rw [u.2.1]; exact reg)).mono
      fun _ _ _ q => ⟨q.1.trans (congrArg _ u.2.2), q.2⟩)
    fun _ _ _ v w => ⟨by rw [w.2.2]; exact v.1, fun load => by
      have := v.2 load
      dsimp only at this ⊢
      exact ⟨this.1.still w, this.2.1, by rw [w.2.1, w.2.2]; exact this.2.2⟩⟩).mono
    fun _ _ ⟨⟨g, i⟩, q⟩ load => ⟨⟨g ▸ (i load).1, (h.2.keep ⟨g, q⟩).base (q.2.1 ▸ h.2.rids _ _ p e₀)⟩, (i load).2⟩
theorem tr_key (h : All k s) {j p r q v} {x : Sown G} (e₀ : k.base.lookup (x.rid, j) = some p) (nr : ¬ p.rounds) :
    Tr (deed (.reply p.no r q (some (x, v, true)))) s fun _ s' => ∀ load, All { k with base := ((x.rid, j), { p with load := load }) :: k.base } s' :=
  (tr_later (P := fun _ s' => s'.γ.real = s.γ.real ∧ ∀ load, Inv { k.at s.γ.real with base := ((x.rid, j), { p with load := load }) :: k.base } s') h e₀ rfl
    (fun s₁ u => (tc_key rfl ((h.1.still u).late _) e₀ nr).mono fun _ _ _ q => ⟨q.1.trans (congrArg _ u.2.2), q.2⟩)
    fun _ _ _ v w => ⟨by rw [w.2.2]; exact v.1, fun load => (v.2 load).still w⟩).mono
    fun _ _ ⟨⟨g, i⟩, q⟩ load => ⟨g ▸ i load, (h.2.keep ⟨g, q⟩).base (q.2.1 ▸ h.2.rids _ _ p e₀)⟩
theorem All.ready (h : All k s) {rid j p y} (e : k.base.lookup (rid, j) = some p) :
    All { k with base := ((rid, j), { p with ready := true, term := y }) :: k.base } s := by
  obtain ⟨t, root, x, x'⟩ := h.1.based _ _ _ e
  obtain ⟨-, -, -, -, -, y, my, -⟩ := h.1.root _ _ _ _ _ x x'
  exact ⟨h.1.rebase e rfl rfl rfl rfl rfl rfl (set_same my).symm fun _ m => .inl (by cases my.symm.trans m; rfl), h.2.base (h.2.rids _ _ p e)⟩
theorem All.fail (h : All k s) {rid j p keys} (e₀ : k.base.lookup (rid, j) = some p) (ov : Over s p.no)
    (st : ∀ i, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome)
    (dt : ∀ x ∈ p.drawn, p.rounds → ∀ c, (s.u.dithers.lookup (x.1, x.2, c)).isSome) : All { k with failed := ((rid, j), keys) :: k.failed } s :=
  ⟨h.1.fail e₀ ov st dt, { h.2 with }⟩
/-- Seeds of party j may be shown at place c. -/
theorem tr_show (h : All k s) {x : Sown G} {c} (o : ∃ p ∈ k.base.lookup (x.rid, x.i), p.drawn.isSome ∨ Over s p.no) (st : SetAt s x.i x.rid c) :
    Tr (aid (.showSeed x c)) s fun _ s' => All k s' ∧ Wider s s' ∧ s'.u.sown = s.u.sown := (tr_showSeed st).mono fun _ _ ⟨l, e⟩ => by
  subst e
  have w : Wider s ⟨s.z, { s.u with released := l }, s.γ.open (x.i, x.rid), s.d⟩ := { Wider.refl (s := s) with }
  exact ⟨h.wider w (fun _ _ m => m.elim (fun e => by cases e; exact .inr o) .inl) ⟨rfl, rfl, rfl, rfl⟩, w, rfl⟩
theorem tr_seeds (h : All k s) {j} {a : Proc G} {y o} (can : Can k s j a.rid y o) : Tr (each 64 fun c => match y.seeds c, o with
      | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
      | some _, some none => aid (.showSeed (a.sown j) c)
      | _, _ => pure 0) s fun _ => All k := by
  refine (tr_each (I := fun s => All k s ∧ Can k s j a.rid y o) (fun c s ⟨h, can⟩ => ?_) ⟨h, can⟩).mono fun _ _ q => q.1
  split
  · rename_i d o e _ _
    refine (tr_setDither (can.2 c d e)).bind fun _ s₁ ⟨⟨l, e₁⟩, set⟩ => ?_
    have f : Filled s s₁ := ⟨[], l, e₁⟩
    have h₁ := h.wider f.wider (fun _ _ m => .inl (by subst e₁; exact m)) f.keep
    obtain ⟨⟨p, m, dr⟩, v⟩ := can
    refine (tr_show h₁ ⟨p, m, .inl (by simp [dr])⟩ fun x salt z f₁ f₂ => ?_).mono fun _ s₂ ⟨h₂, w, sw⟩ => ⟨h₂, ⟨p, m, dr⟩, fun c d e => ?_⟩
    · obtain ⟨q, m', z⟩ := h₁.1.eat x salt z
      rw [f₁, f₂] at m'; cases m.symm.trans m'; cases dr.symm.trans z.1
      exact set
    · rw [w.eat, f.wider.eat]
      exact (v c d e).imp_left fun n z => n (f.wider.free _ (w.free _ z))
  · obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.1.failed _ _ can
    exact (tr_show h ⟨p, m, .inr ov⟩ (st c)).mono fun _ _ q => ⟨q.1, can⟩
  · exact .ret ⟨h, can⟩
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle.Wider
