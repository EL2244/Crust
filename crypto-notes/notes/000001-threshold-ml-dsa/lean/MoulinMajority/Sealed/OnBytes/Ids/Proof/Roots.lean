import MoulinMajority.Sealed.OnBytes.Ids.Proof.Still
/-! # A step of the books starts the runs of one new identifier at most -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.Ids
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Spend
open MoulinMajority.Sessions (leads types pairOf)
open Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Core (Under)
variable {G : Setup} {V α β γ : Type} {D : Form G V}

theorem lvia {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (r : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun x => ih x (h x)
  | ask x k ih => exact lbind (lany (r x)) fun y _ => ih y (h y)
theorem plain_real : Plain (G := G) realHooks (mode realHooks fun _ _ _ => pure 0) :=
  ⟨⟨id, fun _ _ _ => rfl⟩, fun _ => ⟨_, _, rfl⟩, rfl, fun _ _ => lall _ fun _ => rfl, fun _ _ _ => lall _ fun _ => rfl, fun _ _ _ => ⟨rfl, id⟩, fun _ _ _ _ => rfl⟩
theorem plain_fed (u : Shelf G) (o) : Plain (lowHooks G) (fed false u o) := by
  refine ⟨⟨fun h => lvia h _, fun _ _ _ => rfl⟩, fun _ => ⟨_, _, rfl⟩, rfl, fun w s => ?_, fun w a s => ?_, fun _ _ _ => ⟨rfl, id⟩, fun _ _ _ _ => rfl⟩
  · show Leaves _ (o.elim _ _)
    cases o <;> exact lall _ fun _ => rfl
  · show Leaves _ (Option.elim (o.filter _) _ _)
    cases o.filter _ <;> exact lall _ fun _ => rfl
/-- Each end of the calls p over the game meets P. -/
def Over (p : Calls G α) (σ : Under G) (P : α → Under G → Prop) : Prop := Leaves (fun r => P r.1 r.2) (p.serve (lazyHost false) σ)
theorem Over.bind {p : Calls G α} {f : α → Calls G β} {σ P P'} (h : Over p σ P) (hf : ∀ a σ, P a σ → Over (f a) σ P') : Over (p >>= f) σ P' := by
  unfold Over; rw [Sessions.serve_bind']; exact lbind h fun r u => hf r.1 r.2 u
theorem Over.mono {p : Calls G α} {σ} {P P' : α → Under G → Prop} (h : Over p σ P) (u : ∀ a σ, P a σ → P' a σ) : Over p σ P' := lmono h fun r => u r.1 r.2
variable (hG : G.Ok)
include hG
theorem over_ask (x : Call G) (σ : Under G) (h : Within σ.1) : Leaves (fun r => Within r.2.1 ∧
    (seats r.2.1.1 = seats σ.1.1 ∨ ∃ j t o, x = .inl (.start j t, o) ∧ seats r.2.1.1 = seats σ.1.1 ++ [(j, t)])) (lazyHost false x σ) := by
  rcases x with ⟨x, o⟩ | x
  · exact lmap (host_within hG (plain_fed σ.2 o) x σ.1 h) fun r u => ⟨u.1, u.2.imp_right fun ⟨j, t, e, v⟩ => ⟨j, t, o, by rw [← e], v⟩⟩
  · exact lall _ fun _ => ⟨h, .inl rfl⟩
theorem Calm.over {P : α → Prop} {p : Calls G α} (h : Calm P p) : ∀ σ : Under G, Within σ.1 → Over p σ fun a σ' => P a ∧ Within σ'.1 ∧ seats σ'.1.1 = seats σ.1.1 := by
  induction h with
  | ret h => exact fun σ u => ⟨h, u, rfl⟩
  | draw _ ih => exact fun σ u b => ih b σ u
  | ask n _ ih =>
    refine fun σ u => lbind (over_ask hG _ σ u) fun r v => lmono (ih r.1 r.2 v.1) fun _ y => ⟨y.1, y.2.1, y.2.2.trans ?_⟩
    exact v.2.resolve_right fun ⟨_, _, _, e, _⟩ => n (e ▸ trivial)
omit hG in
theorem over_look (σ : Under G) : Over (move (G := G) .look) σ fun r σ' => r.2 = (seats σ.1.1).length ∧ σ' = σ := ⟨(List.length_map _).symm, rfl⟩
/-- The starts for one identifier add a run for some of the listed parties, and give its number. -/
theorem over_starts (t : Task G) (b : Books D) : ∀ (l : List (Party G)) (σ : Under G), Within σ.1 →
    Over ((l.mapM fun j => (liftM (do
      let c ← move .look; let _ ← move (.start j t); let c' ← move .look
      pure (j, if c.2 < c'.2 then Sum.inl c.2 else .inr 0) : Calls G (Party G × (ℕ ⊕ ℕ))) : Act D _)).run b) σ
      fun r σ' => r.2 = b ∧ Within σ'.1 ∧ r.1.map (·.1) = l ∧ ∃ new : List (Party G), new.Sublist l ∧ seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t) ∧
        ∀ k j, new[k]? = some j → (j, .inl ((seats σ.1.1).length + k)) ∈ r.1
  | [], σ, h => ⟨rfl, h, rfl, [], .slnil, by simp, nofun⟩
  | j :: l, σ, h => by
    rw [List.mapM_cons, StateT.run_bind]
    refine Over.bind (P := fun r σ' => r.2 = b ∧ Within σ'.1 ∧ r.1.1 = j ∧ ∃ new : List (Party G), seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t) ∧
      (new = [] ∨ new = [j] ∧ r.1.2 = .inl (seats σ.1.1).length)) ?_ fun r σ₁ ⟨e, u, ej, n₁, e₁, s₁⟩ => ?_
    · refine Over.bind (P := fun r σ' => Within σ'.1 ∧ r.1 = j ∧ ∃ new : List (Party G), seats σ'.1.1 = seats σ.1.1 ++ new.map (·, t) ∧
        (new = [] ∨ new = [j] ∧ r.2 = .inl (seats σ.1.1).length)) ?_ fun _ _ u => ⟨rfl, u⟩
      refine Over.bind (over_look σ) fun c σ₁ ⟨c₁, u₁⟩ => ?_
      subst u₁
      refine Over.bind (P := fun _ σ' => Within σ'.1 ∧ (seats σ'.1.1 = seats σ₁.1.1 ∨ seats σ'.1.1 = seats σ₁.1.1 ++ [(j, t)])) ?_ fun _ σ₂ u₂ => ?_
      · refine lbind (over_ask hG _ σ₁ h) fun r v => ⟨v.1, v.2.imp_right ?_⟩
        rintro ⟨_, _, _, ⟨⟩, v⟩; exact v
      · refine Over.bind (over_look σ₂) fun c' σ₃ ⟨c₂, u₃⟩ => ?_
        subst u₃
        refine ⟨u₂.1, rfl, u₂.2.elim (fun v => ⟨[], by simp [v], .inl rfl⟩) fun v => ⟨[j], v, .inr ⟨rfl, ?_⟩⟩⟩
        exact (if_pos (by rw [c₁, c₂, v]; simp)).trans (by rw [c₁])
    · rw [StateT.run_bind, e]
      refine Over.bind (over_starts t b l σ₁ u) fun r' σ₂ ⟨e, u, el, n₂, s₂, e₂, k₂⟩ => ⟨e, u, by simp [ej, el], n₁ ++ n₂, ?_, by rw [e₂, e₁]; simp, fun k x v => ?_⟩
      · rcases s₁ with rfl | ⟨rfl, -⟩
        exacts [s₂.cons _, s₂.cons_cons _]
      · rcases s₁ with rfl | ⟨rfl, s₁⟩
        · exact List.mem_cons_of_mem _ (by simpa [e₁] using k₂ k x v)
        · rcases k with _ | k
          · cases v; exact List.mem_cons.2 (.inl (Prod.ext ej.symm s₁.symm))
          · have := k₂ k x v
            rw [e₁, List.length_append, List.length_map, List.length_singleton, Nat.add_assoc, Nat.add_comm 1] at this
            exact .tail _ this
omit hG in
theorem grew {w w' : World G} {t : Task G} {s : Finset (Party G)} {new : List (Party G)} (h : new.Sublist (honest s)) (e : seats w' = seats w ++ new.map (·, t)) :
    leads w' ≤ leads w + 1 ∧ w'.runs.length ≤ w.runs.length + G.n := by
  have nd : new.Nodup := (sort_nodup ..).sublist h
  constructor
  · rw [leads_seats, leads_seats, e, List.countP_append, List.countP_map, List.countP_eq_length_filter (l := new), ← List.toFinset_card_of_nodup (nd.filter _)]
    refine Nat.add_le_add_left (card_le_one.2 fun a ha b hb => ?_) _
    have lead {a} (h : a ∈ (new.filter ((fun x : Party G × Task G => decide (x.2.IsLeader x.1 ∧ x.2.cap.1 = 1)) ∘ (·, t))).toFinset) : t.IsLeader a :=
      (of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 h)).2).1
    exact Option.some.inj ((lead ha).symm.trans (lead hb))
  · have := congrArg List.length e
    have := nd.length_le_card
    simp only [seats, List.length_map, List.length_append, Fintype.card_fin] at *; omega
omit hG in
theorem lookup_nodup {l : List (Party G × β)} (h : (l.map (·.1)).Nodup) {j y} (m : (j, y) ∈ l) : l.lookup j = some y := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    obtain ⟨k, z⟩ := x
    rcases List.mem_cons.1 m with e | m
    · cases e; simp
    · have : j ≠ k := fun e => (List.nodup_cons.1 h).1 (List.mem_map.2 ⟨_, m, e⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.2 this]; exact ih (List.nodup_cons.1 h).2 m
/-- The identifiers and the runs stay, or the identifier rid is new, with one more batch at most, whose runs it names. -/
def Rooted (rid : Dig) (ρ : Roots G) (w : World G) (ρ' : Roots G) (w' : World G) : Prop :=
  ρ' = ρ ∧ seats w' = seats w ∨ ρ.lookup rid = none ∧ ∃ t root, ρ' = (rid, t, root) :: ρ ∧ leads w' ≤ leads w + 1 ∧ w'.runs.length ≤ w.runs.length + G.n ∧
    ∀ c x, (seats w')[c]? = some x → (seats w)[c]? = some x ∨ x.2 = t ∧ root x.1 = .inl c
/-- Nothing that is counted changes, or a process of machine i has taken its first reply and the step shows it. -/
def Next (i : Party G) (o : Option (Task G × Dig × ℕ)) (b : Books D) (σ : Under G) (b' : Books D) (σ' : Under G) : Prop := Within σ'.1 ∧
  (b'.roots = b.roots ∧ b'.dealt = b.dealt ∧ seats σ'.1.1 = seats σ.1.1 ∨ ∃ p a n, (b'.desk i).procs p = some a ∧ a.live ∧ a.depth ≠ 0 ∧ o = some (a.t, a.rid, n) ∧
    Rooted a.rid b.roots σ.1.1 b'.roots σ'.1.1 ∧ (b'.dealt = b.dealt ∨ ∃ y, b'.dealt = ((a.rid, i), y) :: b.dealt))
omit hG in
theorem Rooted.seats {rid} {ρ ρ' : Roots G} {w₀ w w' w₁ : World G} (h : Rooted rid ρ w ρ' w') (e : seats w = seats w₀) (e' : seats w₁ = seats w') : Rooted rid ρ w₀ ρ' w₁ := by
  have l {w w' : World G} (e : Spend.seats w = Spend.seats w') : w.runs.length = w'.runs.length := by simpa only [Spend.seats, List.length_map] using congrArg List.length e
  unfold Rooted at h ⊢
  rwa [leads_seats w₀, leads_seats w₁, ← e, e', ← leads_seats, ← leads_seats, ← l e, l e']
omit hG in
theorem Next.after {i o} {b b₂ : Books D} {σ σ₁ σ₂ : Under G} {d} (h : Next i o { b with desk := d } σ₁ b₂ σ₂) (e : seats σ₁.1.1 = seats σ.1.1) : Next i o b σ b₂ σ₂ :=
  ⟨h.1, h.2.imp (fun u => ⟨u.1, u.2.1, u.2.2.trans e⟩) fun ⟨p, a, n, u₁, u₂, u₃, u₄, u₅, u₆⟩ => ⟨p, a, n, u₁, u₂, u₃, u₄, u₅.seats e rfl, u₆⟩⟩
theorem Still.over {p : Act D α} {b : Books D} (h : Still (spine b) p) (σ : Under G) (u : Within σ.1) :
    Over (p.run b) σ fun r σ' => spine r.2 = spine b ∧ Within σ'.1 ∧ seats σ'.1.1 = seats σ.1.1 := (h.1 b rfl).over hG σ u
theorem Still.next {p : Act D α} {b : Books D} (h : Still (spine b) p) (σ : Under G) (u : Within σ.1) (i o) : Over (p.run b) σ fun r σ' => Next i o b σ r.2 σ' :=
  (h.over hG σ u).mono fun _ _ v => ⟨v.2.1, .inl ⟨congrArg (·.1) v.1, congrArg (·.2.1) v.1, v.2.2⟩⟩
/-- What a deal does to the books. -/
def Dealt (i : Party G) (rid : Dig) (b : Books D) (σ : Under G) (b' : Books D) (σ' : Under G) : Prop := Within σ'.1 ∧ b'.desk = b.desk ∧
  Rooted rid b.roots σ.1.1 b'.roots σ'.1.1 ∧ (b'.dealt = b.dealt ∨ ∃ y, b'.dealt = ((rid, i), y) :: b.dealt)
theorem Dealt.still {i rid} {b b' : Books D} {σ σ' : Under G} (h : Dealt i rid b σ b' σ') {p : Act D α} (s : Still (spine b') p) :
    Over (p.run b') σ' fun r σ'' => Dealt i rid b σ r.2 σ'' :=
  (s.over hG σ' h.1).mono fun r _ v => by
    obtain ⟨e₁, e₂, e₃⟩ : r.2.roots = b'.roots ∧ r.2.dealt = b'.dealt ∧ r.2.desk = b'.desk := by simpa only [spine, Prod.mk.injEq] using v.1
    exact ⟨v.2.1, e₃.trans h.2.1, e₁ ▸ h.2.2.1.seats rfl v.2.2, e₂ ▸ h.2.2.2⟩
/-- The deal after the runs have started. -/
def dealTail (i : Party G) (a : Proc G) : Act D (Word G) := do
  let b ← get; let (t, root) := (b.roots.lookup a.rid).getD (a.t, fun _ => .inr 0)
  match b.dealt.lookup (a.rid, i), root i with
  | none, .inl no => do
    let named ← (each G.n fun j => if j ∈ G.corrupt then do
      let k ← b.runKey i j a.rid; pure (some (← cell (.base (.streams k i j)), ← cell (.base (.streams k j i)))) else pure none : Calls G _)
    let y ← move (.reply no { nonces := root, sid := a.rid } ⟨named, 0, ∅⟩) (some (a.sown i, 0))
    modify fun b => { b with dealt := ((a.rid, i), bodyOf y) :: b.dealt, base := ((a.rid, i), ⟨no, i ∈ t.rounders, none, false, none⟩) :: b.base }
  | _, _ => pure ()
  let y := ((← get).dealt.lookup (a.rid, i)).getD {}
  let u ← (places a.t i).mapM fun c => (aid (.bindSeed (a.sown i) c) : Calls G _)
  let v ← (partners a.t i).mapM fun j => (if j ∈ G.corrupt then do cell (.base (.bindKey (← b.runKey i j a.rid) a.rid (pairOf i j)))
    else aid (.bindKey a.rid (pairOf i j)) : Calls G _)
  pure (.deal y u v)
omit hG in
theorem calm_lift {Q : β × Books D → Prop} {p : Calls G α} {f : α → Act D β} {b} (h : Free p) (hf : ∀ x, Calm Q ((f x).run b)) : Calm Q ((liftM p >>= f).run b) :=
  Calm.bind (P := fun r => r.2 = b) (Calm.bind h.1 fun _ _ => .ret rfl) fun r e => by obtain ⟨x, _⟩ := r; cases e; exact hf x
omit hG in
theorem calm_get {Q : β × Books D → Prop} {f : Books D → Act D β} {b} (h : Calm Q ((f b).run b)) : Calm Q ((get >>= f).run b) := h
omit hG in
theorem calm_modify {Q : β × Books D → Prop} {g} {f : PUnit → Act D β} {b} (h : Calm Q ((f ⟨⟩).run (g b))) : Calm Q ((modify g >>= f).run b) := h
omit hG in
theorem Calm.mono {P P' : α → Prop} {p : Calls G α} (h : Calm P p) (u : ∀ a, P a → P' a) : Calm P' p := by
  induction h with
  | ret h => exact .ret (u _ h)
  | draw _ ih => exact .draw ih
  | ask n _ ih => exact .ask n ih
omit hG in
theorem calm_tail (i) (a : Proc G) (b : Books D) : Calm (fun r => r.2.roots = b.roots ∧ r.2.desk = b.desk ∧
    (r.2.dealt = b.dealt ∨ ∃ y, r.2.dealt = ((a.rid, i), y) :: b.dealt)) ((dealTail i a).run b) := by
  unfold dealTail
  refine calm_get ?_
  dsimp only
  split
  · refine calm_lift (by repeat' mute_walk) fun named => calm_lift (free_reply ..) fun y => calm_modify ?_
    refine (Still.out (ρ := (b.roots, ((a.rid, i), bodyOf y) :: b.dealt, b.desk)) ?_ _ rfl).mono fun r e =>
      ⟨congrArg (·.1) e, congrArg (·.2.2) e, .inr ⟨_, congrArg (·.2.1) e⟩⟩
    repeat' mute_walk
  · refine (Still.out (ρ := spine b) ?_ b rfl).mono fun r e => ⟨congrArg (·.1) e, congrArg (·.2.2) e, .inl (congrArg (·.2.1) e)⟩
    repeat' mute_walk
theorem over_dealing (i) (a : Proc G) (b : Books D) (σ : Under G) (h : Within σ.1) : Over ((dealing i a).run b) σ fun r σ' => Dealt i a.rid b σ r.2 σ' := by
  have rest (b' : Books D) (σ' : Under G) (u : Dealt i a.rid b σ b' σ') (e : b'.dealt = b.dealt) : Over ((dealTail i a).run b') σ' fun r σ'' => Dealt i a.rid b σ r.2 σ'' :=
    ((calm_tail i a b').over hG σ' u.1).mono fun r _ v => ⟨v.2.1, v.1.2.1.trans u.2.1, v.1.1 ▸ u.2.2.1.seats rfl v.2.2, e ▸ v.1.2.2⟩
  unfold dealing
  change Over (StateT.run (if (b.roots.lookup a.rid).isNone then _ else _) b) σ _
  split
  · next c =>
    rw [StateT.run_bind]
    refine Over.bind (over_starts hG a.t b _ σ h) fun r σ₁ ⟨e, u, el, new, s, e₁, k⟩ => ?_
    rw [e]
    refine rest { b with roots := _ :: b.roots } σ₁ ⟨u, rfl, .inr ⟨Option.isNone_iff_eq_none.1 c, _, _, rfl, (grew s e₁).1, (grew s e₁).2, fun n x v => ?_⟩, .inl rfl⟩ rfl
    · rw [e₁] at v
      by_cases lt : n < (seats σ.1.1).length
      · exact .inl ((List.getElem?_append_left lt).symm.trans v)
      rw [List.getElem?_append_right (not_lt.1 lt), List.getElem?_map] at v
      obtain ⟨j, m, rfl⟩ := Option.map_eq_some_iff.1 v
      have := lookup_nodup (el ▸ sort_nodup ..) (k _ j m)
      exact .inr ⟨rfl, by simp only [this, Option.getD_some]; congr 1; omega⟩
  · exact rest b σ ⟨h, rfl, .inl ⟨rfl, rfl⟩, .inl rfl⟩ rfl
omit hG in
theorem take_names (a : Proc G) (i l armed nonces list) : Leaves (fun y => ∀ z ∈ y, (∃ b u v, z.1 = .deal b u v) → z.2.live ∧ z.2.depth ≠ 0)
    (a.take i D l armed (.first nonces list)) := by
  unfold Proc.take
  split
  · exact nofun
  next lv =>
  dsimp only; split
  swap; · exact nofun
  refine lbind (lany _) fun _ _ => ?_
  split
  · rintro _ ⟨⟩; exact nofun
  refine lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => lbind (P := fun y => (∃ b, y.1.1 = .sent b) → y.2.batch.isSome) ?_ fun y v =>
    lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => ?_
  · refine lbind (P := fun y => (∃ b, y.1.1 = .sent b) → y.2.batch.isSome) (lvia ?_ _) fun y v => ?_
    · show Leaves _ (Sessions.begin ..)
      unfold Sessions.begin; split_ifs
      · refine lbind (lany _) fun _ _ => lbind (lany _) fun _ _ => ?_
        exact fun _ => rfl
      · exact nofun
    · dsimp only
      repeat' split
      all_goals exact lbind (lany _) fun _ _ => v
  · rintro _ ⟨⟩ c
    have : y.2.batch.isSome := v (by revert c; rcases y.1.1 with _ | b | _ | _ <;> first | exact fun _ => ⟨b, rfl⟩ | exact nofun)
    exact ⟨not_not.1 lv, by simp [Proc.depth, this]⟩
omit hG in
theorem give_names (d : Desk G V) (i l p nonces list) : Leaves (fun r => ∀ a' ∈ r.2.procs p, (∃ b u v, r.1.1 = .deal b u v) → a'.live ∧ a'.depth ≠ 0 ∧ ∃ n, r.1.2 = some (a'.t, a'.rid, n))
    (d.give i D l p (.first nonces list)) := by
  unfold Desk.give
  split
  swap; · exact fun _ _ => nofun
  next a _ =>
  refine lbind (take_names ..) fun y u => ?_
  · split
    swap; · exact fun _ _ => nofun
    next w b =>
    intro a' m c
    have := u _ rfl c
    simp only [update_self, Option.mem_def, Option.some.injEq] at m
    subst m
    exact ⟨this.1, this.2, _, if_neg this.2⟩
theorem over_giving (i x) (b : Books D) (σ : Under G) (h : Within σ.1) : Over ((giving i x).run b) σ fun r σ' => Next i r.1.2 b σ r.2 σ' := by
  rw [giving_run]
  have named : Leaves (fun r => ∀ p u v, x = .inr (.give p (.first u v)) → ∀ a' ∈ r.2.procs p, (∃ b u v, r.1.1 = .deal b u v) →
      a'.live ∧ a'.depth ≠ 0 ∧ ∃ n, r.1.2 = some (a'.t, a'.rid, n)) ((mendedDesk b i).step i D (b.kept.map fun z => (z.1, z.2, 0)) x) := by
    by_cases c : ∃ p u v, x = .inr (.give p (.first u v))
    · obtain ⟨p, u, v, rfl⟩ := c
      exact lmono (give_names _ i _ p u v) fun _ y _ _ _ e => by cases e; exact y
    · exact lmono (lany _) fun _ _ p u v e => (c ⟨p, u, v, e⟩).elim
  refine Over.bind ((Calm.via named (free_mock b i)).over hG σ h) fun y σ₁ ⟨n, u, e⟩ => ?_
  have base (o) : Next i o b σ { b with desk := update b.desk i y.2 } σ₁ := ⟨u, .inl ⟨rfl, rfl, e⟩⟩
  have still {p : Act D (Word G)} (s : Still (spine { b with desk := update b.desk i y.2 }) p) :
      Over (p.run { b with desk := update b.desk i y.2 }) σ₁ fun r σ' => Next i y.1.2 b σ r.2 σ' := (s.next hG σ₁ u i _).mono fun _ _ v => v.after e
  unfold afterShadow
  split
  swap; · exact base _
  split
  swap; · exact base _
  next a a' _ ha' =>
  rw [StateT.run_map, map_eq_pure_bind]
  refine Over.bind (P := fun r σ' => Next i y.1.2 b σ r.2 σ') ?_ fun _ _ v => by exact v
  obtain ⟨⟨w, o⟩, d⟩ := y
  dsimp only at n still ⊢
  unfold truly; split
  · obtain ⟨lv, dp, k, eo⟩ := n _ _ _ rfl a' ha' ⟨_, _, _, rfl⟩
    rw [StateT.run_bind]
    refine Over.bind (over_dealing hG i a' _ σ₁ u) fun r σ₂ v => (v.still hG ?_).mono fun r σ₃ v =>
      ⟨v.1, .inr ⟨_, a', k, by rw [v.2.1]; simpa only [update_self] using ha', lv, dp, eo, v.2.2.1.seats e rfl, v.2.2.2⟩⟩
    repeat' mute_walk
  · exact still (still_sealing ..)
  · exact still (still_stopping ..)
  · exact still (.map _ (still_tagged ..))
  · exact still (still_speaking ..)
  · exact base _
theorem over_stepping (i x) (b : Books D) (σ : Under G) (h : Within σ.1) : Over ((stepping i x).run b) σ fun r σ' => Next i r.1.2 b σ r.2 σ' := by
  rcases step_cases' (D := D) i x with ⟨p, y, rfl⟩ | ⟨-, e⟩
  swap; · exact e ▸ over_giving hG i x b σ h
  rw [feed_run]
  refine Over.bind ((Calm.via (lany _) (free_mock b i)).over hG σ h) fun x σ₁ ⟨_, u, e⟩ => ?_
  rw [map_eq_pure_bind]
  exact Over.bind (over_giving hG i _ b σ₁ u) fun r σ₂ v => by exact Next.after (d := b.desk) v e
end MoulinMajority.Sealed.OnBytes.Ids
