import MoulinMajority.Sealed.OnBytes.Ids.Counts
import MoulinMajority.Sealed.OnBytes.Fresh.Proof
/-! # With no copy, each identifier goes back to a start -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Ids
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions (types Shares Memory)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α : Type} {D : Form G V} {N : Setting G V}

/-- The task of each process, and its identifier once it has one. -/
abbrev Seen (G : Setup) := Party G → ℕ → Option (Task G × Option Dig)
/-- The identifiers in I and the processes that have none yet number at most k, among processes whose task meets P. -/
def Tallies (P : Party G → Task G → Prop) (U : Seen G) (I : Finset Dig) (k : ℕ) : Prop := ∃ l : List (Party G × ℕ),
  (∀ j p t o, U j p = some (t, o) → P j t → o.elim ((j, p) ∈ l) (· ∈ I)) ∧ #I + l.length ≤ k
/-- A step of machine i changes nothing, starts a process on a task that meets Q, or moves a process and shows its identifier. -/
def Changes (Q : Task G → Prop) (u u' : ℕ → Option (Task G × Option Dig)) (y : Option (Task G × Dig)) : Prop := u' = u ∧ y = none ∨
  (∃ p t, Q t ∧ u' = update u p (some (t, none)) ∧ y = none) ∨ ∃ p t o o', u p = some (t, o) ∧ u' = update u p (some (t, o')) ∧ (o.isSome → o' = o) ∧ y = o'.map (t, ·)
theorem Tallies.step {P Q} {U : Seen G} {I k w i u' y} (h : Tallies P U I k) (c : Changes Q (U i) u' y) (q : ∀ t, Q t → P i t → 1 ≤ w) {I'}
    (e : ∀ x, x ∈ I' ↔ (∃ t, y = some (t, x) ∧ P i t) ∨ x ∈ I) : Tallies P (update U i u') I' (k + w) := by
  obtain ⟨l, h, n⟩ := h
  have at' {p x j q z} (m : update U i (update (U i) p x) j q = some z) : (j, q) = (i, p) ∧ x = some z ∨ (j, q) ≠ (i, p) ∧ U j q = some z := by
    by_cases a : j = i
    · rw [a, update_self] at m
      by_cases b : q = p
      · rw [b, update_self] at m; exact .inl ⟨by rw [a, b], m⟩
      · rw [update_of_ne b] at m; exact .inr ⟨fun v => b (Prod.mk.inj v).2, a ▸ m⟩
    · rw [update_of_ne a] at m; exact .inr ⟨fun v => a (Prod.mk.inj v).1, m⟩
  have same (v : ∀ t x, y = some (t, x) → P i t → x ∈ I) : I' = I := ext fun x => (e x).trans (or_iff_right_of_imp fun ⟨t, a, b⟩ => v t x a b)
  rcases c with ⟨rfl, rfl⟩ | ⟨p, t, a, rfl, rfl⟩ | ⟨p, t, o, o', a, rfl, b, rfl⟩
  · rw [update_eq_self, same nofun]; exact ⟨l, h, n.trans (Nat.le_add_right ..)⟩
  · rw [same nofun]
    by_cases v : P i t
    · refine ⟨(i, p) :: l, fun j r s o m u => ?_, by have := q t a v; rw [List.length_cons]; omega⟩
      rcases at' m with ⟨e₁, ⟨⟩⟩ | ⟨-, m⟩
      · exact e₁ ▸ .head _
      · have := h j r s o m u
        cases o; exacts [.tail _ this, this]
    · refine ⟨l, fun j r s o m u => ?_, n.trans (Nat.le_add_right ..)⟩
      rcases at' m with ⟨⟨⟩, ⟨⟩⟩ | ⟨-, m⟩
      exacts [(v u).elim, h j r s o m u]
  by_cases v : ∀ x ∈ o', P i t → x ∈ I
  · rw [same fun s x m u => by obtain ⟨_, m, ⟨⟩⟩ := Option.map_eq_some_iff.1 m; exact v _ m u]
    refine ⟨l, fun j r s z m u => ?_, n.trans (Nat.le_add_right ..)⟩
    rcases at' m with ⟨⟨⟩, ⟨⟩⟩ | ⟨-, m⟩
    swap; · exact h j r s z m u
    cases o' with
    | some x => exact v x rfl u
    | none => cases o; exacts [h _ _ _ _ a u, nomatch b rfl]
  simp only [not_forall] at v
  obtain ⟨x, rfl, u, nx⟩ := v
  obtain rfl : o = none := by
    cases o with
    | none => rfl
    | some z => cases b rfl; exact (nx (h _ _ _ _ a u)).elim
  have m : (i, p) ∈ l := h _ _ _ _ a u
  obtain rfl : I' = insert x I := ext fun z => by simp [e, u, eq_comm]
  refine ⟨l.erase (i, p), fun j r s z m' u' => ?_, ?_⟩
  · rcases at' m' with ⟨-, ⟨⟩⟩ | ⟨ne, m'⟩
    · exact mem_insert_self ..
    · have := h j r s z m' u'
      cases z; exacts [(List.mem_erase_of_ne ne).2 this, mem_insert_of_mem this]
  · have := List.length_erase_add_one m; have := card_insert_le x I; omega

/-- What a process shows of itself. -/
def view (a : Proc G) : Task G × Option Dig := (a.t, if a.depth = 0 then none else some a.rid)
/-- A step keeps the task, and an identifier once there is one. -/
def Keeps (a : Proc G) (y : Option (Word G × Proc G)) : Prop := ∀ b ∈ y, Sane b.2.memory ∧ b.2.t = a.t ∧ (a.depth ≠ 0 → b.2.depth ≠ 0 ∧ b.2.rid = a.rid)
theorem leaves_take {a : Proc G} {i l} (h : Sane a.memory) (armed x) : Leaves (Keeps a) (a.take i D l armed x) := by
  have any {β γ : Type} {P : γ → Prop} {p : Steps G β} {f : β → Steps G γ} (u : ∀ x, Leaves P (f x)) : Leaves P (p >>= f) := Rule.leaves_bind (Rule.leaves_true _) fun x _ => u x
  have no : Leaves (Keeps a) (pure none : Steps G _) := nofun
  have drop (w) : Leaves (Keeps a) (a.drop w) := fun _ e => by cases e; exact ⟨h, rfl, fun c => ⟨c, rfl⟩⟩
  have kept {m : Memory G} (s : Sane m) (b : m.batch.isSome) {w} {c : Proc G} (e : c.memory = m ∧ c.t = a.t ∧ c.rid = a.rid) : Keeps a (some (w, c)) := fun _ v => by
    cases v; exact ⟨e.1 ▸ s, e.2.1, fun _ => ⟨Fresh.depth_ne.2 (e.1 ▸ b), e.2.2⟩⟩
  unfold Proc.take
  split
  · exact no
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact no
    rename_i d
    refine any fun _ => ?_
    split
    · exact drop _
    refine any fun _ => any fun _ => Rule.leaves_bind (Fresh.leaves_inner (P := Sane) (leaves_begin _ _ _ _ h _)) fun y u => any fun _ => any fun _ => any fun _ b e => ?_
    cases e
    exact ⟨u, rfl, fun v => (v d).elim⟩
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact no
    rename_i w
    refine any fun _ => ?_
    split
    · exact drop _
    have rest (ok : Bool) : Leaves (Keeps a) (if ¬ ok ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.signers ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => if ready a.memory then pure (some (.nothing, a)) else a.drop .nothing : Steps G _) := by
      split
      · exact drop _
      rename_i q
      have q : r.request.1 = [] := by by_contra c; exact q (.inr c)
      refine any fun _ => any fun _ => Rule.leaves_bind
        (Fresh.leaves_inner (P := fun m => Sane m ∧ m.batch.isSome) (leaves_imp (leaves_reply _ _ _ _ h w q handed tags) fun _ u => ⟨u.1, u.2.1⟩)) fun y u => ?_
      dsimp only
      split
      · exact any fun _ => any fun _ => kept u.1 u.2 ⟨rfl, rfl, rfl⟩
      · exact kept u.1 u.2 ⟨rfl, rfl, rfl⟩
      · split <;> exact kept u.1 u.2 ⟨rfl, rfl, rfl⟩
    dsimp only
    split
    · exact rest _
    · cases sum
      exacts [rest false, any rest]
  | handed marks =>
    dsimp only; split
    exacts [any fun _ => drop _, no]
  | stop =>
    dsimp only; split
    swap; · exact no
    unfold Proc.stop; split
    exacts [no, any fun _ => any fun _ => any fun _ => drop _]
  | sign k r =>
    dsimp only; split
    swap; · exact no
    rename_i w
    have b : a.memory.batch.isSome := h.after 0 (by have := w.1; unfold ready at this; cases e : a.memory.phases 0 <;> simp_all)
    unfold Proc.sign; split
    swap; · exact no
    refine any fun _ => Rule.leaves_bind (Fresh.leaves_inner (P := fun m => Sane m ∧ m.batch = a.memory.batch)
      (leaves_imp (leaves_phase _ _ _ _ h k _) fun _ u => ⟨u.1, u.2.1⟩)) fun y u => ?_
    show Keeps a (ite _ _ _)
    split
    exacts [kept u.1 (u.2 ▸ b) ⟨rfl, rfl, rfl⟩, nofun]
  | online k x tags =>
    dsimp only; unfold Proc.online; split
    swap; · exact no
    rename_i q
    split
    swap; · exact no
    exact any fun _ => Rule.leaves_bind (Fresh.leaves_inner (P := fun m => Sane m ∧ m.batch = a.memory.batch)
      (leaves_imp (leaves_phase _ _ _ _ h k _) fun _ u => ⟨u.1, u.2.1⟩)) fun y u => kept u.1 (u.2 ▸ h.after _ (by rw [q]; rfl)) ⟨rfl, rfl, rfl⟩
  | drop =>
    dsimp only; split
    exacts [drop _, no]
  | spoil k =>
    intro b e
    obtain ⟨y, q, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨h.setPhase (h.after _ (by rw [q]; rfl)) _ nofun, rfl, fun c => ⟨c, rfl⟩⟩
  | pass => exact no
def views (d : Desk G V) (p : ℕ) : Option (Task G × Option Dig) := (d.procs p).map view
def AllSane (d : Desk G V) : Prop := ∀ p, ∀ a ∈ d.procs p, Sane a.memory
theorem views_set (d : Desk G V) (p a) : views { d with procs := update d.procs p (some a) } = update (views d) p (some (view a)) := funext fun q => by
  by_cases c : q = p
  · subst c; simp [views]
  · simp [views, update_of_ne c]
theorem AllSane.set {d : Desk G V} (h : AllSane d) (p) {a : Proc G} (s : Sane a.memory) : AllSane { d with procs := update d.procs p (some a) } := fun q b m => by
  by_cases c : q = p
  · subst c; simp only [update_self] at m; cases m; exact s
  · simp only [update_of_ne c] at m; exact h q b m
theorem leaves_desk {d : Desk G V} (h : AllSane d) (i l) (x : Command (types G V) ⊕ Order G V) (copy : ∀ p p', x = .inr (.copy p p') → p = p') :
    Leaves (fun y => AllSane y.2 ∧ Changes (fun t => ∃ p s q, x = .inr (.start p t s q)) (views d) (views y.2) (y.1.2.map fun z => (z.1, z.2.1))) (d.step i D l x) := by
  have give {Q} (p z) : Leaves (fun y => AllSane y.2 ∧ Changes Q (views d) (views y.2) (y.1.2.map fun z => (z.1, z.2.1))) (d.give i D l p z) := by
    unfold Desk.give; split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    rename_i a e
    refine Rule.leaves_bind (leaves_take (h p a e) _ _) fun y u => ?_
    split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    rename_i w b
    obtain ⟨s, t, k⟩ := u _ rfl
    dsimp only at s t k
    refine ⟨h.set p s, .inr (.inr ⟨p, a.t, (view a).2, (view b).2, by rw [views, e]; rfl, (views_set ..).trans (by rw [← t]; rfl), fun c => ?_, ?_⟩)⟩
    · have c : a.depth ≠ 0 := fun z => by simp [view, z] at c
      simp [view, c, k c]
    · by_cases z : b.depth = 0 <;> simp [view, z, t]
  unfold Desk.step
  split
  · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
  · split
    swap; · exact ⟨h, .inl ⟨rfl, rfl⟩⟩
    exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ⟨h.set _ sane_fresh, .inr (.inl ⟨_, _, ⟨_, _, _, rfl⟩, views_set .., rfl⟩)⟩
  · cases copy _ _ rfl
    show _ ∧ _
    simp only [update_eq_self, ite_self]
    exact ⟨h, .inl ⟨rfl, rfl⟩⟩
  · exact give ..
  · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (give ..) fun _ u => u
/-- The identifiers of steps on tasks that meet P. -/
def idsBy (P : Party G → Task G → Prop) (w : Log (layered D)) : Finset Dig :=
  (w.events.filterMap fun | .step j _ _ (_, some (t, rid, _)) _ => if P j t then some rid else none | _ => none).toFinset
theorem idsBy_add {P} (w : Log (layered D)) (i run x) (y : Said G) (z) : z ∈ idsBy P (w.add (.step i run x y [])) ↔
    (∃ t, (y.2.map fun z => (z.1, z.2.1)) = some (t, z) ∧ P i t) ∨ z ∈ idsBy P w := by
  obtain ⟨_, _ | ⟨t, rid, n⟩⟩ := y
  · simp [idsBy, Log.add]
  · by_cases a : P i t <;> simp [idsBy, Log.add, a]
    exact or_congr_left eq_comm
theorem ids_eq (w : Log (layered D)) : ids w = idsBy (fun _ _ => True) w := by simp only [ids, idsBy, if_true]; rfl
theorem led_eq (w : Log (layered D)) : led w = idsBy Least w := rfl
theorem setup_blank (D : Form G V) : Leaves (fun r => ∀ i, (r.2.1 i).2 = {}) (layered D).setup :=
  Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ => by exact rfl
/-- The count on bytes. -/
def Counts (P : Party G → Task G → Prop) (c : Config (onBytes N)) (k : ℕ) : Prop :=
  (∀ i, AllSane (c.state i).2) ∧ Tallies P (fun i => views (c.state i).2) (idsBy P (asRead c).log) k
theorem Counts.card {P} {c : Config (onBytes N)} {k} (h : Counts P c k) : #(idsBy P (asRead c).log) ≤ k := let ⟨_, _, _, n⟩ := h; (Nat.le_add_right ..).trans n
theorem leaves_order (pub) (x : Command (types G V) ⊕ Bid) : Leaves (fun o => ∀ p t s q, o = .inr (.start p t s q) →
    ∃ p task period seed, x = .inr (.open p task period seed) ∧ (decodeParts task).bind (N.task pub) = some t) (ordered N pub x) := by
  rcases x with c | b
  · exact nofun
  refine Rule.leaves_bind (P := fun o => ∀ p t s q, o = .start p t s q → ∃ p task period seed, b = .open p task period seed ∧ (decodeParts task).bind (N.task pub) = some t)
    ?_ fun o h p t s q e => let ⟨_, _, _, _, u, v⟩ := h p t s q (Sum.inr.inj e); ⟨_, _, _, _, congrArg _ u, v⟩
  cases b with
  | copy => exact nofun
  | feed => exact nofun
  | «open» p task period seed =>
    simp only [Setting.order]
    split
    swap; · exact nofun
    rename_i e
    refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (Rule.leaves_true _) fun _ _ _ _ _ _ v => ⟨_, _, _, _, rfl, ?_⟩
    obtain ⟨parts, e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e₃, ⟨⟩⟩ := Option.map_eq_some_iff.1 e₂
    split at v <;> cases v
    rw [e₁]; exact e₃
theorem Counts.step {P} {c : Config (onBytes N)} {k w i run x} (h : Counts P c k) (copy : ∀ p p', x ≠ .inr (.copy p p'))
    (q : ∀ p task period seed pub t, x = .inr (.open p task period seed) → (decodeParts task).bind (N.task pub) = some t → P i t → 1 ≤ w) :
    Leaves (fun r => Counts P r.2 (k + w)) ((Model.static fun c => c.T - 1 : Model (onBytes N)).answer (.step i run x) c) := by
  rw [answer_left]
  refine leaves_via ?_ _
  rw [answering]; split_ifs
  swap; · exact ⟨h.1, let ⟨l, a, b⟩ := h.2; ⟨l, a, b.trans (Nat.le_add_right ..)⟩⟩
  refine fun _ => Rule.leaves_bind (leaves_via (Fresh.leaves_and (leaves_order _ x) (Fresh.leaves_carries _ x)) _) fun o u => ?_
  rw [map_eq_pure_bind]
  refine Rule.leaves_bind (leaves_via (leaves_via (leaves_desk (D := N.form) (h.1 i) i _ o fun p p' e => (u.2.2 p p' e).resolve_right (copy p p')) _) _) fun y v => ⟨fun j => ?_, ?_⟩
  · by_cases e : j = i
    · subst e; simpa only [stepped, update_self] using v.1
    · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e]; exact h.1 j
  · have e : (fun j => views ((stepped c i run x (y.1, []) ((c.state i).1, y.2) ()).state j).2) = update (fun j => views (c.state j).2) i (views y.2) := funext fun j => by
      by_cases e : j = i
      · subst e; simp only [stepped, update_self]
      · simp only [stepped]; rw [@update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ e, update_of_ne e]
    show Tallies P _ _ _
    rw [e]
    refine h.2.step v.2 (fun t ⟨p, s, r, e⟩ => let ⟨_, _, _, _, a, b⟩ := u.1 p t s r e; q _ _ _ _ _ t a b) fun z => ?_
    exact idsBy_add (asRead c).log i run _ y.1 z
end MoulinMajority.Sealed.OnBytes.Ids
