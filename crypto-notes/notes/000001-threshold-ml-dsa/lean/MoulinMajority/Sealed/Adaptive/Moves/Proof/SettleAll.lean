import MoulinMajority.Sealed.Adaptive.Moves.Proof.SettleRuns
/-! # The books and their dictionary -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac fill_all puts_off puts_at)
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
abbrev isKey (t : Task G) : Bool := t matches .keygen _
abbrev isBatch (t : Task G) : Bool := t matches .batch ..
/-- The tasks differ in the numbers of keys alone. -/
structure Alike (t t' : Task G) : Prop where
  (rounders : t'.rounders = t.rounders) (attempts : t'.attempts = t.attempts) (parties : t'.parties = t.parties) (all : t'.parties ∪ t'.receivers = everyone t)
  (batch : isBatch t' ↔ isBatch t) (keygen : isKey t' ↔ isKey t)
theorem alike_task (d : Dict G) (t : Task G) : Alike t (d.task false t) := by cases t <;> exact ⟨rfl, rfl, rfl, rfl, .rfl, .rfl⟩
/-- What the dictionary holds of the runs that the books name. -/
structure Dk (k : Kern G) (s : St G) : Prop where
  alike : ∀ rid t root, k.roots.lookup rid = some (t, root) → Alike t (s.γ.real rid)
  tasks : ∀ rid t root j c, k.roots.lookup rid = some (t, root) → root j = .inl c →
    s.d.tasks.lookup c = some t ∧ s.γ.real rid = s.d.task false t ∧ ∀ x ∈ keyIn t, Has s.d x
  sids : ∀ rid x, s.d.sids.lookup rid = some x → k.roots.lookup rid = some x
  rids : ∀ rid j, ∀ p ∈ k.base.lookup (rid, j), (s.d.rids.lookup p.no).isSome
  back : ∀ c rid, s.d.rids.lookup c = some rid → (s.d.sids.lookup rid).isSome ∧ ∃ t root j, k.roots.lookup rid = some (t, root) ∧ root j = .inl c
  uniq : ∀ r ∈ k.roots, k.roots.lookup r.1 = some r.2
  listed : ∀ rid S, s.u.listed.lookup rid = some S → ∃ t root, k.roots.lookup rid = some (t, root) ∧ S ⊆ everyone t
structure Keep (s s' : St G) : Prop where
  (real : s'.γ.real = s.γ.real) (tasks : s'.d.tasks = s.d.tasks) (rids : s'.d.rids = s.d.rids) (sids : s'.d.sids = s.d.sids) (listed : s'.u.listed = s.u.listed)
  (key : ∀ x, Has s.d x → Has s'.d x ∧ s'.d.key false x = s.d.key false x) (lk : s.Lk → s'.Lk)
theorem Keep.refl : Keep s s := ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, id⟩
theorem Keep.trans {s'' : St G} (h : Keep s s') (h' : Keep s' s'') : Keep s s'' :=
  ⟨h'.real.trans h.real, h'.tasks.trans h.tasks, h'.rids.trans h.rids, h'.sids.trans h.sids, h'.listed.trans h.listed,
    fun x u => ⟨(h'.key x (h.key x u).1).1, (h'.key x (h.key x u).1).2.trans (h.key x u).2⟩, h'.lk ∘ h.lk⟩
theorem task_eq {d d' : Dict G} {t : Task G} (h : ∀ x ∈ keyIn t, d'.key false x = d.key false x) : d'.task false t = d.task false t := by
  cases t <;> simp only [Dict.task] <;> rw [h _ rfl]
theorem Dk.keep (h : Dk k s) (u : Keep s s') : Dk k s' :=
  ⟨u.real ▸ h.alike, fun _ _ _ _ _ e e' => let ⟨a, b, c⟩ := h.tasks _ _ _ _ _ e e'
    ⟨u.tasks ▸ a, by rw [u.real, b, task_eq fun x m => (u.key x (c x m)).2], fun x m => (u.key x (c x m)).1⟩,
    u.sids ▸ h.sids, u.rids ▸ h.rids, by rw [u.rids, u.sids]; exact h.back, h.uniq, u.listed ▸ h.listed⟩
theorem Dk.base (h : Dk k s) {y dealt} (n : (s.d.rids.lookup y.2.no).isSome) : Dk { k with base := y :: k.base, dealt := dealt } s :=
  { h with rids := fun rid j p m => (lookup_new (a' := y.1) (b' := y.2) m).elim (fun e => e.2 ▸ n) fun e => h.rids rid j p e.2 }
def Still' (s s' : St G) : Prop := Calm s s' ∧ Keep s s'
theorem Still'.refl : Still' s s := ⟨⟨rfl, ⟨rfl, rfl⟩, rfl⟩, .refl⟩
theorem Still'.trans {s'' : St G} (h : Still' s s') (h' : Still' s' s'') : Still' s s'' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem tr_ghost {p : Deeds G α} {Q : α → St G → Prop} (f) (h : Tr p { s with γ.real := f } Q) : Tr p s Q :=
  Sim.mono h (fun _ _ t => { t with }) fun _ _ _ _ q => q

/-- The values on the shelf grow, and nothing else changes. -/
def Filled (s s' : St G) : Prop := ∃ l l', s' = { s with u := { s.u with streams := l ++ s.u.streams, dithers := l' ++ s.u.dithers } }
theorem Filled.wider (h : Filled s s') : Wider s s' := by
  obtain ⟨l, l', rfl⟩ := h
  exact { Wider.refl (s := s) with streams := fun _ => lookup_after l, dithers := fun _ => lookup_after l' }
theorem Filled.trans {s'' : St G} (h : Filled s s') (h' : Filled s' s'') : Filled s s'' := by
  obtain ⟨l, l', rfl⟩ := h; obtain ⟨m, m', rfl⟩ := h'; exact ⟨m ++ l, m' ++ l', by simp⟩
theorem tr_fill {n : ℕ} {f : Fin n → Deeds G α} {P : Fin n → St G → Prop} (up : ∀ i s s', P i s → Filled s s' → P i s')
    (h : ∀ i s', Filled s s' → Tr (f i) s' fun _ s'' => Filled s' s'' ∧ P i s'') : Tr (each n f) s fun _ s' => Filled s s' ∧ ∀ i, P i s' := by
  induction n generalizing s with
  | zero => exact .ret ⟨⟨[], [], rfl⟩, nofun⟩
  | succ n ih =>
    exact (h 0 s ⟨[], [], rfl⟩).bind fun _ s₁ v => (ih (fun i => up i.succ) fun i s₂ w => h i.succ s₂ (v.1.trans w)).bind fun _ _ w =>
      .ret ⟨v.1.trans w.1, Fin.cases (up 0 _ _ v.2 w.1) w.2⟩
theorem Filled.keep (h : Filled s s') : Keep s s' := by obtain ⟨l, l', rfl⟩ := h; exact { Keep.refl (s := s) with }
theorem tr_dithers {x : Sown G × Dig} {d : ℕ → Pair} (h : ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat x = some v ∧ d = nth v) :
    Tr (each 64 fun c => aid (.setDither x.1 x.2 c (d c))) s fun _ s' => Filled s s' ∧ ∀ c, (s'.u.dithers.lookup (x.1, x.2, c)).isSome := by
  refine tr_fill (fun i _ _ u v => v.wider.dithers _ u) fun c s' ⟨l, l', e⟩ => ?_
  subst e
  have h' : ¬ s.u.Free x.1 ∨ ∃ v, s.γ.eat (x.1, x.2) = some v ∧ v c = d c := h.imp id fun ⟨v, e, e'⟩ => ⟨v, e, by rw [e', nth, dif_pos c.2]⟩
  exact (tr_setDither (by exact h')).mono fun _ _ ⟨⟨l, e⟩, q⟩ => ⟨⟨[], l, e⟩, q⟩

/-! ## The moves through the dictionary -/
theorem Tc.at {p : Calls G α} {f : α → Calls G β} {P : α → Prop} {R : β → St G → Prop} (h : Tc p s fun a s' => P a ∧ s' = s) (h' : ∀ a, P a → Tc (f a) s R) :
    Tc (p >>= f) s R := h.bind fun a _ _ q => q.2 ▸ h' a q.1
theorem tr_ora (z) : Tr (deed (.ora z)) s fun _ s' => s' = s := tr_deed _ (.map _ ((tc_ora z).mono fun _ _ _ q => by rw [q]))
theorem tr_next (c r h) : Tr (deed (.next c r h)) s fun _ => Still' s := tr_deed _ <| Tc.at (P := fun _ => True) (tc_stores.mono fun _ _ _ e => ⟨trivial, e⟩) fun l _ =>
  (tc_move (x := .online (.next c r _)) (fun _ _ _ e => by cases e) (ends_next c r _ _)).bind fun _ s₂ _ ⟨⟨w, z⟩, u, g⟩ => tc_stores.bind fun l' s₃ _ e => .ret <| by
    subst e
    dsimp only at w z
    have lk (d : Dict G) (h : Lk s.z s.γ.used s.γ.wide d) : Lk s₃.z s₃.γ.used s₃.γ.wide d :=
      ⟨w ▸ h.early, z ▸ h.later, w ▸ h.zero, g ▸ h.used, by rw [g, z]; exact h.wide, h.stored⟩
    have plain : Keep s { s₃ with d := s.d } := ⟨by rw [g], rfl, rfl, rfl, by rw [u.1], fun _ h => ⟨h, rfl⟩, lk _⟩
    refine ⟨⟨w, u, g⟩, ?_⟩
    dsimp only
    split
    swap; · exact plain
    split_ifs
    swap; · exact plain
    refine { plain with key := fun x h => ⟨⟨lookup_append h.1 ▸ h.1, lookup_append h.2 ▸ h.2⟩, by simp only [Dict.key]; rw [lookup_append h.1, lookup_append h.2]⟩,
                        lk := fun h => lk _ { h with stored := fun x m => (List.mem_cons.1 m).elim (fun e => ?_) fun m => ?_ } }
    · subst e; exact ⟨by simp [List.lookup_append], by simp [List.lookup_append]⟩
    · exact ⟨lookup_append (h.stored x m).1 ▸ (h.stored x m).1, lookup_append (h.stored x m).2 ▸ (h.stored x m).2⟩
theorem wide_more {l : List (Party G × Vals)} {c : ℕ} {y} (x) (h : l[c]? = some y) : (l ++ [x])[c]? = some y := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]
theorem tr_sign (c ts m) : Tr (deed (.sign c ts m)) s fun _ => Still' s := tr_deed _ <| tc_late.at fun n e₁ =>
  (tc_move (x := .online (.sign c ts m)) (fun _ _ _ e => by cases e) (ends_sign c ts m _)).bind fun _ s₂ _ ⟨⟨w, z⟩, u, g⟩ => tc_late.bind fun n' s₃ _ ⟨e₃, e⟩ => .ret <| by
    subst e
    dsimp only at w z
    refine ⟨⟨w, u, g⟩, ?_⟩
    obtain z | ⟨x, m, z⟩ := z
    · rw [if_neg (by rw [e₁, e₃, z]; exact lt_irrefl _)]
      exact ⟨by rw [g], rfl, rfl, rfl, by rw [u.1], fun _ h => ⟨h, rfl⟩, fun h => ⟨w ▸ h.early, z ▸ h.later, w ▸ h.zero, g ▸ h.used, by rw [g, z]; exact h.wide, h.stored⟩⟩
    rw [if_pos (by rw [e₁, e₃, z]; simp)]
    refine ⟨by rw [g], rfl, rfl, rfl, by rw [u.1], fun _ h => ⟨h, rfl⟩, fun h => ⟨w ▸ h.early, ?_, w ▸ h.zero, g ▸ h.used, fun y => ?_, h.stored⟩⟩
    · dsimp only; rw [z, List.map_append, h.later, List.getElem?_map, m]; rfl
    · dsimp only; rw [g, z]
      exact ⟨(h.wide y).1, fun c q => ((h.wide y).2 c q).imp fun _ v => ⟨wide_more _ v.1, v.2⟩⟩
/-- The dictionary follows a reply. -/
theorem Lk.reply (h : s.Lk) {c o} {kg : Bool} (m : Moved s c o s') (ht : ∀ a ∈ s.z.w.runs[c]?, a.party = o.1.i ∧ (a.transcript.task matches .keygen _ ↔ kg))
    {d : Dict G} (e₁ : d.early = s.d.early) (e₂ : d.stored = s.d.stored ∧ d.runs = s.d.runs ∧ d.keys = s.d.keys) {n n'} (hn : n = (lates s.z.s).length)
    (hn' : n' = (lates s'.z.s).length) (e₃ : d.later = if n < n' then s.d.later ++ s.d.early[c]?.toList else s.d.later)
    (e₄ : d.wides = s.d.wides ++ (((some o).filter (·.2.2)).map fun o => (trip o, if n < n' ∧ kg then some n else none)).toList) :
    Lk s'.z s'.γ.used s'.γ.wide d := by
  obtain ⟨-, -, st, us, ze, q⟩ := m
  have old {x} (u : x ∈ s.γ.used ∨ ¬ (o.2.2 ∧ x = trip o)) : d.wides.lookup x = s.d.wides.lookup x := by
    rw [e₄]
    by_cases v : x ∈ s.γ.used
    · exact lookup_append ((h.used x).1 v)
    by_cases f : o.2.2
    · simp [Option.filter_some, f, List.lookup_append, List.lookup_cons, beq_false_of_ne fun e => u.resolve_left v ⟨f, e⟩]
    · simp [Option.filter_some, f]
  have new (f : First o s.γ.used) : d.wides.lookup (trip o) = some (if n < n' ∧ kg then some n else none) := by
    rw [e₄, List.lookup_append, Option.not_isSome_iff_eq_none.1 ((h.used _).not.1 f.2)]; simp [Option.filter_some, f.1]
  have cases' (x) : (x ∈ s.γ.used ∨ ¬ (o.2.2 ∧ x = trip o)) ∨ First o s.γ.used ∧ x = trip o := by
    by_cases v : x ∈ s.γ.used
    · exact .inl (.inl v)
    by_cases f : o.2.2 ∧ x = trip o
    exacts [.inr ⟨⟨f.1, f.2 ▸ v⟩, f.2⟩, .inl (.inr f)]
  have none₀ (f : First o s.γ.used) : s.γ.wide (trip o) = none := (h.wide _).1 (by rw [Option.not_isSome_iff_eq_none.1 ((h.used _).not.1 f.2)]; rfl)
  refine ⟨by rw [e₁, st]; exact h.early, ?_, ze h.zero, fun x => ?_, fun x => ?_, fun x m => by rw [Has, e₂.2.1, e₂.2.2]; exact h.stored x (e₂.1 ▸ m)⟩
  · obtain ⟨z, -⟩ | ⟨a, ma, v, z, -⟩ := q
    · rw [e₃, if_neg (by rw [hn, hn', z]; exact lt_irrefl _), z]; exact h.later
    · rw [e₃, if_pos (by rw [hn, hn', z]; simp), z, List.map_append, h.later, h.early, List.getElem?_map, ma]; rfl
  · rw [us]
    obtain u | ⟨f, rfl⟩ := cases' x
    · rw [old u, ← h.used]
      refine ⟨fun m => (List.mem_append.1 m).elim (fun m => u.resolve_right fun v => v ?_) id, List.mem_append_right _⟩
      by_cases f : o.2.2 <;> simp [Option.filter_some, f] at m
      exact ⟨f, m⟩
    · rw [new f]; simp only [usedBy, Option.filter_some, f.1, if_true]; exact ⟨fun _ => rfl, fun _ => .head _⟩
  obtain ⟨z, w⟩ | ⟨a, ma, v, z, w⟩ := q
  · rw [z, w]
    obtain u | ⟨f, rfl⟩ := cases' x
    · rw [old u]; exact h.wide x
    · rw [new f, if_neg fun u => by rw [hn, hn', z] at u; exact lt_irrefl _ u.1]; exact ⟨fun _ => none₀ f, nofun⟩
  obtain ⟨pa, ik⟩ := ht a ma
  rw [z, (w h.zero).trans (if_congr (and_congr_left' ik) rfl rfl)]
  obtain u | ⟨f, rfl⟩ := cases' x
  · have : (if kg ∧ First o s.γ.used then update s.γ.wide (trip o) (some v) else s.γ.wide) x = s.γ.wide x := by
      split_ifs with g
      exacts [update_of_ne (fun e => u.elim (fun u => g.2.2 ((show x = trip o from e) ▸ u)) fun u => u ⟨g.2.1, e⟩) .., rfl]
    rw [old u, this]
    exact ⟨(h.wide x).1, fun c q => ((h.wide x).2 c q).imp fun _ v => ⟨wide_more _ v.1, v.2⟩⟩
  rw [new f]
  by_cases g : kg
  · rw [if_pos ⟨by rw [hn, hn', z]; simp, g⟩, if_pos ⟨g, f⟩]
    exact ⟨nofun, fun c q => by cases q; exact ⟨v, by rw [hn, pa]; simp, update_self ..⟩⟩
  · rw [if_neg fun u => g u.2, if_neg fun u => g u.1]; exact ⟨fun _ => none₀ f, nofun⟩
/-- A reply reaches the game, between two looks. -/
theorem tr_reply {c r p o t} {P : Response G → St G → Prop} (tk : s.d.tasks.lookup c = some t)
    (ok : s.d.rids.lookup c = none → ∀ x ∈ s.d.sids.lookup r.sid, x = (t, r.nonces))
    (ht : ∀ a ∈ s.z.w.runs[c]?, a.party = o.1.i ∧ (isKey a.transcript.task ↔ isKey t))
    (h : Tc (move (.reply c r p) (some o)) s fun y s' => Moved s c o s' ∧ P y s') :
    Tr (deed (.reply c r p (some o))) s fun y s' => P y.1 { s' with d := s.d } ∧ (if (s.d.rids.lookup c).isNone then
      Keep { s with d := { s.d with rids := (c, r.sid) :: s.d.rids, sids := (r.sid, t, r.nonces) :: s.d.sids } } s' else Keep s s') := tr_deed _ <| by
  simp only [Step.translate, tk]
  rw [if_neg fun ⟨a, x, m, n⟩ => n (ok (Option.isNone_iff_eq_none.1 a) x m)]
  refine tc_late.at fun n hn => h.bind fun y s₂ d₂ ⟨m, v⟩ => tc_late.bind fun n' s₃ _ ⟨hn', e⟩ => .ret ?_
  subst e
  refine ⟨by split_ifs <;> exact d₂ ▸ v, ?_⟩
  by_cases e : (s.d.rids.lookup c).isNone <;> simp only [e, if_true, if_false, Bool.false_eq_true] <;> by_cases q : n < n' <;> simp only [q, if_true, if_false]
  all_goals exact ⟨m.1, rfl, rfl, rfl, congrArg _ m.2.1, fun _ h => ⟨h, rfl⟩, fun h => Lk.reply (s := s) { h with } m ht rfl ⟨rfl, rfl, rfl⟩ hn hn'
    (by simp only [q, if_true, if_false]) (by simp only [q]; rfl)⟩
theorem batch_attempts {t : Task G} : t.Ok → (isBatch t ↔ t.attempts ≠ 0) := fun ok => by
  cases t with
  | batch S key K => have := ok.2.2.2.1; simp only [Task.attempts]; exact ⟨fun _ => by omega, fun _ => trivial⟩
  | _ => simp [Task.attempts]
variable [Bad]
def All (k : Kern G) (s : St G) : Prop := Inv (k.at s.γ.real) s ∧ Dk k s ∧ s.Lk
theorem All.wider (h : All k s) (u : Wider s s') (o : ∀ j rid, (j, rid) ∈ s'.γ.opened → (j, rid) ∈ s.γ.opened ∨ j ∈ s.z.falls ∨
    ∃ p ∈ k.base.lookup (rid, j), p.drawn.isSome ∨ Over s p.no) (kp : Keep s s') : All k s' := ⟨kp.real ▸ h.1.wider u o, h.2.1.keep kp, kp.lk h.2.2⟩
theorem All.still (h : All k s) (u : Still' s s') : All k s' := ⟨u.2.real ▸ h.1.still u.1, h.2.1.keep u.2, u.2.lk h.2.2⟩
theorem All.grown (h : All k s) (u : Grown s s') : All k s' := by
  obtain ⟨l, rfl⟩ := u
  exact h.wider { Wider.refl (s := s) with free := fun x f z m => f z (List.mem_append_left _ m) } (fun _ _ => .inl) { Keep.refl (s := s) with }
theorem Inv.dict (h : Inv k s) (d : Dict G) : Inv k { s with d := d } := h.still ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
theorem All.at (_ : All k s) {rid t root} (e : k.roots.lookup rid = some (t, root)) : (k.at s.γ.real).roots.lookup rid = some (s.γ.real rid, root) := by
  rw [lookup_at, e]; rfl
theorem All.rooted (h : All k s) {rid t l} (n : k.roots.lookup rid = none) {s₁} (e₁ : s₁ = { s with u := { s.u with listed := (rid, everyone t \ s.u.fallen.toFinset) :: s.u.listed } })
    (b : Begun (s.d.task false t) (honest (everyone t)) s₁ l s') (d : Noted t s₁ l s') :
    All { k with roots := (rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots } { s' with γ.real := update s'.γ.real rid (s.d.task false t) } := by
  subst e₁
  have g : s'.γ = s.γ := b.2.1
  have off {y} (u : y ≠ rid) : ((rid, t, fun j => (l.lookup j).getD (.inr 0)) :: k.roots).lookup y = k.roots.lookup y := by
    rw [List.lookup_cons, beq_false_of_ne u]
  have ne {y x} (e : k.roots.lookup y = some x) : y ≠ rid := fun c => by rw [c, n] at e; cases e
  obtain ⟨⟨x, x', e⟩, ⟨u, lk⟩, old, new⟩ := d
  refine ⟨?_, ⟨fun y t' root m => ?_, fun y t' root j c m m' => ?_, fun y z m => ?_, fun y j p m => ?_, fun c y m => ?_, fun r m => ?_, fun y S m => ?_⟩, lk h.2.2⟩
  · have i := (h.1.wider (s' := { s with u := { s.u with listed := (rid, everyone t \ s.u.fallen.toFinset) :: s.u.listed } })
      { Wider.refl (s := s) with list := fun _ => lookup_more _ } fun _ _ => .inl).rooted (rid := rid) (by rw [lookup_at, n]; rfl) (by simp) (t := s.d.task false t) (by rw [(alike_task s.d t).all]; exact b)
    have : (k.roots.map fun x => (x.1, update s'.γ.real rid (s.d.task false t) x.1, x.2.2)) = k.roots.map fun x => (x.1, s.γ.real x.1, x.2.2) :=
      List.map_congr_left fun x m => by rw [update_of_ne (ne (h.2.1.uniq x m)), g]
    simp only [Kern.at, List.map_cons, update_self, this]
    exact i.wider { Wider.refl (s := s') with } fun _ _ => .inl
  · rcases lookup_new m with ⟨rfl, z⟩ | ⟨u, m⟩
    · cases z; simpa using alike_task s.d t
    · simpa [update_of_ne u, g] using h.2.1.alike _ _ _ m
  · have dt (t : Task G) : s'.d.task false t = s.d.task false t := by rw [e]; cases t <;> rfl
    have hs (x) : Has s'.d x = Has s.d x := by rw [e]; rfl
    dsimp only
    rcases lookup_new m with ⟨rfl, z⟩ | ⟨u, m⟩
    · cases z
      rcases z : l.lookup j with _ | v <;> simp only [z] at m'
      · cases m'
      · have := new j c ((show v = _ from m') ▸ mem_of_lookup z)
        exact ⟨this.1, by rw [update_self, dt], fun x m => hs x ▸ h.2.2.stored x (this.2 x m)⟩
    · obtain ⟨a₁, a₂, a₃⟩ := h.2.1.tasks _ _ _ _ _ m m'
      exact ⟨(old c ((h.1.root y _ root j c (h.at m) m').2.2.2.2.1 _ _ m')).trans a₁, by rw [update_of_ne u, g, dt, a₂], fun x m => hs x ▸ a₃ x m⟩
  · have m := h.2.1.sids y z (by rw [e] at m; exact m)
    exact (off (ne m)).trans m
  · have := h.2.1.rids y j p m; rw [e]; exact this
  · obtain ⟨a, t', root, j, a₁, a₂⟩ := h.2.1.back c y (by rw [e] at m; exact m)
    exact ⟨by rw [e]; exact a, t', root, j, (off (ne a₁)).trans a₁, a₂⟩
  · rcases List.mem_cons.1 m with rfl | m
    exacts [List.lookup_cons_self, (off (ne (h.2.1.uniq r m))).trans (h.2.1.uniq r m)]
  · dsimp only at m; rw [u] at m
    rcases lookup_new m with ⟨rfl, rfl⟩ | ⟨u, m⟩
    · exact ⟨t, _, List.lookup_cons_self, sdiff_subset⟩
    · obtain ⟨t', root, a₁, a₂⟩ := h.2.1.listed y S m; exact ⟨t', root, (off u).trans a₁, a₂⟩
theorem tr_abort (h : All k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : Tr (deed (.abort p.no)) s fun y s' =>
    All k s' ∧ Over s' p.no ∧ ∀ keys d, y = .disclosed keys d → Shown'' s' rid j p keys d :=
  tr_deed _ (.map _ ((tc_abort h.1 e₀).mono fun _ s' d ⟨⟨g, u, l, i⟩, q⟩ => by
    rw [← d]
    exact ⟨⟨(show Inv (k.at s'.γ.real) s' from g ▸ i), h.2.1.keep ⟨by rw [g], by rw [d], by rw [d], by rw [d], by rw [u], fun _ h => by rw [d]; exact ⟨h, rfl⟩, l⟩, l h.2.2⟩, q⟩))
theorem All.run (h : All k s) {rid t root j c} (e : k.roots.lookup rid = some (t, root)) (e' : root j = .inl c) :
    ∀ a ∈ s.z.w.runs[c]?, a.party = j ∧ (isKey a.transcript.task ↔ isKey t) := fun a m => by
  obtain ⟨-, -, -, -, -, b, mb, r⟩ := h.1.root _ _ _ _ _ (h.at e) e'
  cases mb.symm.trans m
  exact ⟨r.seat, r.task ▸ (h.2.1.alike _ _ _ e).keygen⟩
theorem tr_deal (h : All k s) {rid t root i no named} {x : Sown G} {v₀} (e : k.roots.lookup rid = some (t, root)) (e' : root i = .inl no)
    (n : k.dealt.lookup (rid, i) = none) (nm : ∀ j ∉ G.corrupt, named j = none) (xr : x.rid = rid) (xi : x.i = i) :
    Tr (deed (.reply no { nonces := root, sid := rid } ⟨named, 0, ∅⟩ (some (x, v₀, ¬ isBatch t)))) s fun y s' =>
      All { k with base := ((rid, i), ⟨no, i ∈ t.rounders ∧ t.attempts ≠ 0, none, false, none⟩) :: k.base, dealt := ((rid, i), bodyOf y.1) :: k.dealt } s' := by
  have ba := batch_attempts (h.1.root _ _ _ _ _ (h.at e) e').1
  have al := h.2.1.alike _ _ _ e
  rw [al.batch] at ba
  refine (tr_reply (h.2.1.tasks _ _ _ _ _ e e').1 (fun _ y m => Option.some.inj ((h.2.1.sids _ _ m).symm.trans e)) (xi ▸ h.run e e')
    (tc_deal (rd := i ∈ t.rounders ∧ t.attempts ≠ 0) rfl (h.1.late ..) (fun f => not_not.1 fun z => by simp [ba.2 z] at f)
      (by rw [al.rounders, al.attempts]; exact decide_eq_true_iff) (h.at e) e' n nm xr xi)).mono fun y s' ⟨i, q⟩ => ?_
  split_ifs at q with z
  · refine ⟨q.real ▸ i.dict s'.d, (Dk.keep (s := { s with d := { s.d with rids := (no, rid) :: s.d.rids, sids := (rid, t, root) :: s.d.sids } })
      { h.2.1 with sids := fun y z m => ?_, rids := fun y j p m => lookup_more _ (h.2.1.rids y j p m), back := fun c y m => ?_ } q).base
      (by rw [q.rids]; simp), q.lk { h.2.2 with }⟩
    · exact (lookup_new m).elim (fun q => by rw [q.1, q.2]; exact e) fun q => h.2.1.sids _ _ q.2
    · exact (lookup_new m).elim (fun q => by rw [q.1, q.2]; exact ⟨by simp, _, _, _, e, e'⟩) fun q => (h.2.1.back _ _ q.2).imp_left (lookup_more _)
  · exact ⟨q.real ▸ i.dict s'.d, (h.2.1.keep q).base (by rw [q.rids]; simpa [Option.isSome_iff_ne_none] using z), q.lk h.2.2⟩
theorem All.based (h : All k s) {rid j p} (e₀ : k.base.lookup (rid, j) = some p) : ∃ t root, k.roots.lookup rid = some (t, root) ∧ root j = .inl p.no := by
  obtain ⟨t', root, e, e'⟩ := h.1.based _ _ _ e₀
  rw [lookup_at] at e
  obtain ⟨⟨t, _⟩, m, z⟩ := Option.map_eq_some_iff.1 e
  cases z
  exact ⟨t, _, m, e'⟩
/-- A later reply, to a run that has its identifier. -/
theorem tr_later {r p o} {P : Response G → St G → Prop} (h : All k s) {rid q} (e₀ : k.base.lookup (rid, o.1.i) = some q)
    (mv : Tc (move (.reply q.no r p) (some o)) s fun y s' => Moved s q.no o s' ∧ P y s') :
    Tr (deed (.reply q.no r p (some o))) s fun y s' => P y.1 { s' with d := s.d } ∧ Keep s s' := by
  obtain ⟨t, root, e, e'⟩ := h.based e₀
  have z := h.2.1.rids _ _ _ e₀
  exact (tr_reply (h.2.1.tasks _ _ _ _ _ e e').1 (fun n => by rw [n] at z; cases z) (h.run e e') mv).mono fun _ _ q => ⟨q.1, by
    have := q.2; rwa [if_neg (by simpa [Option.isSome_iff_ne_none] using z)] at this⟩
theorem tr_feed (h : All k s) {p r handed salt} {x : Sown G} (e₀ : k.base.lookup (x.rid, x.i) = some p) (nf : k.failed.lookup (x.rid, x.i) = none)
    (reg : (s.u.sown.lookup x).isSome ∨ ¬ s.u.Free x ∨ x.i ∈ s.u.fallen) :
    Tr (deed (.reply p.no r ⟨fun _ => none, handed, ∅⟩ (some (x, salt, false)))) s fun y s' => ∀ load (c : Bool), (c ↔ ∃ b, y.1 = .sent b) →
      let k' := { k with base := ((x.rid, x.i), { p with load := load, drawn := if c then some (p.drawn.getD (x, salt)) else p.drawn }) :: k.base }
      All k' s' ∧ Can k' s' x.i x.rid (bodyOf y.1) (some (some (p.drawn.getD (x, salt)))) :=
  (tr_later (o := (x, salt, false)) h e₀ (tc_feed rfl (h.1.late ..) e₀ rfl nf reg)).mono fun _ s' ⟨i, q⟩ load c hc =>
    ⟨⟨q.real ▸ (i load c hc).1.dict s'.d, (h.2.1.keep q).base (q.rids ▸ h.2.1.rids _ _ p e₀), q.lk h.2.2⟩, (i load c hc).2⟩
theorem tr_key (h : All k s) {p r q v} {x : Sown G} (e₀ : k.base.lookup (x.rid, x.i) = some p) (nr : ¬ p.rounds) :
    Tr (deed (.reply p.no r q (some (x, v, true)))) s fun _ s' => ∀ load, All { k with base := ((x.rid, x.i), { p with load := load }) :: k.base } s' :=
  (tr_later (o := (x, v, true)) (P := fun _ s' => ∀ load, Inv { k.at s.γ.real with base := ((x.rid, x.i), { p with load := load }) :: k.base } s') h e₀
    (tc_key rfl (h.1.late ..) e₀ rfl nr)).mono fun _ s' ⟨i, q⟩ load =>
      ⟨q.real ▸ (i load).dict s'.d, (h.2.1.keep q).base (q.rids ▸ h.2.1.rids _ _ p e₀), q.lk h.2.2⟩
theorem All.ready (h : All k s) {rid j p} (e : k.base.lookup (rid, j) = some p) : All { k with base := ((rid, j), { p with ready := true }) :: k.base } s := by
  obtain ⟨t, root, x, x'⟩ := h.1.based _ _ _ e
  obtain ⟨-, -, -, -, -, y, my, -⟩ := h.1.root _ _ _ _ _ x x'
  exact ⟨h.1.rebase e rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl (set_same my).symm fun _ m => .inl (by cases my.symm.trans m; rfl), h.2.1.base (h.2.1.rids _ _ p e), h.2.2⟩
theorem All.fail (h : All k s) {rid j p keys} (e₀ : k.base.lookup (rid, j) = some p) (ov : Over s p.no)
    (st : ∀ i ∉ s.z.falls, (s.u.streams.lookup (rid, j, i)).isSome ∧ (s.u.streams.lookup (rid, i, j)).isSome)
    (dt : ∀ x ∈ p.drawn, p.rounds → ∀ c, (s.u.dithers.lookup (x.1, x.2, c)).isSome) : All { k with failed := ((rid, j), keys) :: k.failed } s :=
  ⟨h.1.fail e₀ ov st dt, { h.2.1 with }, h.2.2⟩
theorem tr_sets {rid j p keys d} (h : Shown'' s rid j p keys d) : (∀ i, i ∈ G.corrupt ↔ i ∈ s.z.falls) → Tr (each G.n fun i => if i ∈ G.corrupt then pure () else do
      aid (.setStreams rid j i (keys i).1); aid (.setStreams rid i j (keys i).2)) s fun _ s' => Filled s s' ∧
      ∀ i, i ∉ G.corrupt → (s'.u.streams.lookup (rid, j, i)).isSome ∧ (s'.u.streams.lookup (rid, i, j)).isSome := fun now => by
  refine tr_fill (fun i _ _ u v n => ⟨v.wider.streams _ (u n).1, v.wider.streams _ (u n).2⟩) fun i s' ⟨l, l', e⟩ => ?_
  subst e
  split_ifs with c
  · exact .ret ⟨⟨[], [], rfl⟩, fun n => (n c).elim⟩
  obtain ⟨nf, τ, x, y⟩ := h.1 i fun m => c ((now i).2 m)
  rw [y]
  refine (tr_setStreams (by exact ⟨nf, τ, x, rfl⟩)).bind fun _ _ e => ?_
  subst e
  refine (tr_setStreams (by exact ⟨nf, τ, x, rfl⟩)).mono fun _ _ e => ?_
  subst e
  exact ⟨⟨[_, _], [], rfl⟩, fun _ => ⟨lookup_more _ (by simp), by simp⟩⟩
/-- Seeds of party j may be shown at place c. -/
theorem tr_show (h : All k s) {x : Sown G} {c} (o : ∃ p ∈ k.base.lookup (x.rid, x.i), p.drawn.isSome ∨ Over s p.no) (st : SetAt s x.i x.rid c) :
    Tr (aid (.showSeed x c)) s fun _ s' => All k s' ∧ Wider s s' ∧ s'.u.sown = s.u.sown := (tr_showSeed st).mono fun _ _ ⟨l, e⟩ => by
  subst e
  have w : Wider s ⟨s.z, { s.u with released := l }, s.γ.open (x.i, x.rid), s.d⟩ := { Wider.refl (s := s) with }
  exact ⟨h.wider w (fun _ _ m => m.elim (fun e => by cases e; exact .inr (.inr o)) .inl) { Keep.refl (s := s) with }, w, rfl⟩
theorem tr_seeds (h : All k s) {j} {a : Proc G} {y o} (can : Can k s j a.rid y o) : Tr (each 64 fun c => match y.seeds c, o with
      | some d, some (some o) => do aid (.setDither o.1 o.2 c d); aid (.showSeed (a.sown j) c)
      | some _, some none => aid (.showSeed (a.sown j) c)
      | _, _ => pure 0) s fun _ => All k := by
  refine (tr_each (I := fun s => All k s ∧ Can k s j a.rid y o) (fun c s ⟨h, can⟩ => ?_) ⟨h, can⟩).mono fun _ _ q => q.1
  split
  · rename_i d o e _ _
    refine (tr_setDither (can c d e).2).bind fun _ s₁ ⟨⟨l, e₁⟩, set⟩ => ?_
    have f : Filled s s₁ := ⟨[], l, e₁⟩
    have h₁ := h.wider f.wider (fun _ _ m => .inl (by subst e₁; exact m)) f.keep
    obtain ⟨⟨p, m, dr⟩, -⟩ := can c d e
    refine (tr_show h₁ ⟨p, m, .inl (by simp [dr])⟩ fun x salt z f₁ f₂ => ?_).mono fun _ s₂ ⟨h₂, w, sw⟩ => ⟨h₂, fun c d e => ⟨⟨p, m, dr⟩, ?_⟩⟩
    · obtain ⟨⟨q, m', z⟩, -⟩ := h₁.1.eat x salt z
      rw [f₁, f₂] at m'; cases m.symm.trans m'; cases dr.symm.trans z.1
      exact set
    · rw [w.eat, f.wider.eat]
      exact (can c d e).2.imp_left fun n z => n (f.wider.free _ (w.free _ z))
  · obtain ⟨-, ⟨p, m, ov⟩, st⟩ := h.1.failed _ _ can
    exact (tr_show h ⟨p, m, .inr ov⟩ (st c)).mono fun _ _ q => ⟨q.1, can⟩
  · exact .ret ⟨h, can⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Settle
