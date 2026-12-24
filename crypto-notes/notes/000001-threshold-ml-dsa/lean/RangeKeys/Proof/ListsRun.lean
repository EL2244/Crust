import RangeKeys.Proof.ListsTurn
import RangeKeys.Proof.ListsSplit
import RangeKeys.Proof.FullLate
/-! # The whole run with lists is a run on one list -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal

section Frame
variable {G : Setting} {X : Full.Dealing G} {κ κ' : Fin G.U} {s s' s'' : Full.State G}
/-- Session `κ` looks the same in both states. -/
def SameAt (κ : Fin G.U) (s s' : Full.State G) : Prop :=
  s'.1.proc κ = s.1.proc κ ∧ s'.1.dealt κ = s.1.dealt κ ∧ ∀ i, (κ, i) ∈ s'.2 ↔ (κ, i) ∈ s.2
def Off (κ : Fin G.U) (s s' : Full.State G) : Prop := ∀ κ' ≠ κ, SameAt κ' s s'
theorem Off.refl : Off κ s s := fun _ _ => ⟨rfl, rfl, fun _ => .rfl⟩
theorem Off.trans (h : Off κ s s') (h' : Off κ s' s'') : Off κ s s'' := fun k hk =>
  ⟨(h' k hk).1.trans (h k hk).1, (h' k hk).2.1.trans (h k hk).2.1, fun i => ((h' k hk).2.2 i).trans ((h k hk).2.2 i)⟩
theorem turn_off (a sk) (t : Turn G X) (s : Full.State G) : Leaves (fun r => Off κ s r.2) (Full.host a sk (t.move κ) s) := by
  cases t with
  | ask l x =>
    rw [host_ask]; split
    · exact .refl
    · refine RangeKeys.leaves_bind (leaves_via (leaves_via (act_next a s.1 κ l x) _) _) fun r n k hk => ⟨?_, ?_, fun _ => .rfl⟩
      · obtain ⟨_, u⟩ := r; cases n <;> first | rfl | exact update_of_ne hk ..
      · obtain ⟨_, u⟩ := r; cases n <;> first | rfl | exact update_of_ne hk ..
  | points i => simp only [Full.host]; split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => .refl, .refl]
  | seeds l => simp only [Full.host]; split; · split; exacts [RangeKeys.leaves_map _ fun _ => .refl, .refl]
               · exact .refl
  | scores i φ =>
    simp only [Full.host]; split
    · exact leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ k hk => ⟨rfl, rfl, fun _ => by simp [hk]⟩
    · exact .refl
/-- New requests stand at indexes in `S` alone. -/
def Within (S : Set ℕ) (κ : Fin G.U) (s s' : Full.State G) : Prop :=
  ∀ l v, (s'.1.proc κ l).req v ≠ none → (s.1.proc κ l).req v ≠ none ∨ v ∈ S
theorem turn_within {S : Set ℕ} (a sk) (t : Turn G X) (h : ∀ l v m u, t = .ask l (.request v m u) → v ∈ S) (s : Full.State G) :
    Leaves (fun r => Within S κ s r.2) (Full.host a sk (t.move κ) s) := by
  have same : Within S κ s s := fun _ _ => .inl
  cases t with
  | ask l x =>
    rw [host_ask]; split
    · exact same
    · refine RangeKeys.leaves_bind (leaves_via (leaves_via (P := fun r => Within S κ s (r.2, s.2)) ?_ _) _) fun _ => id
      by_cases q : ∃ v m u, x = .request v m u
      · obtain ⟨v, m, u, rfl⟩ := q
        simp only [act]; split
        · split
          · refine leaves_any _ fun _ j i z => ?_
            simp only [put_proc] at z; split at z
            · rename_i e
              by_cases d : i = v
              · exact .inr (d ▸ h l v m u rfl)
              · exact .inl (by rw [e.2]; simpa only [update_of_ne d] using z)
            · exact .inl z
          · exact same
        · exact same
      · exact leaves_mono (act_req a s.1 κ l x fun v m u e => q ⟨v, m, u, e⟩) fun r e j i z => .inl (e j ▸ z)
  | points i => simp only [Full.host]; split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => same, same]
  | seeds l => simp only [Full.host]; split; · split; exacts [RangeKeys.leaves_map _ fun _ => same, same]
               · exact same
  | scores i φ => simp only [Full.host]; split; exacts [leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => same, same]
def Blank (κ : Fin G.U) (s : Full.State G) : Prop := SameAt κ (.empty, ∅) s
theorem holds_at {s s' : RangeKeys.State G} (e : s'.proc κ = s.proc κ) {l π v r} (h : s.HoldsRequest κ l π v r) :
    s'.HoldsRequest κ l π v r := by
  unfold State.HoldsRequest State.Echoed at *; rw [e]; exact h
theorem walk_leaves {Q σ α : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ) {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (s) :
    P (walk h p s).1 := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact ih _ (hp _) s
  | ask x k ih => exact ih _ (hp _) _
end Frame
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {κ : Fin G.U} {α β : Type}
  {g : (z : Low G X) → Low.Ans G X z} {a : Rho × Mat} {L : Listing Y}
theorem Along.move {s s' : Full.State L.on} {n n' : Notes G} {c c' : Under G} (y : Along g a L κ s n c) (h : SameAt (G := L.on) κ s s')
    (h' : SameAt (G := bare G) κ c c') (e : n' κ = n κ) : Along g a L κ s' n' c' :=
  ⟨⟨fun i hi => by rw [h.2.1, h'.2.1]; exact y.sync.dealt i hi, fun l hl => by rw [h.1, h'.1]; exact y.sync.proc l hl,
    fun l hl v r x => (y.sync.req l hl v r (h'.1 ▸ x)).imp fun _ => Exists.imp fun _ z => ⟨holds_at h.1 z.1, z.2⟩,
    fun l => by rw [h.1]; exact y.sync.mu l⟩, fun i hi => by rw [e, h.2.1]; exact y.noted i hi,
    fun i hi => (h'.2.2 _).trans ((y.scored i hi).trans (h.2.2 i).symm)⟩
theorem Along.start {s : Full.State L.on} {n : Notes G} {c : Under G} (h : Blank (G := L.on) κ s) (h' : Blank (G := bare G) κ c)
    (e : n κ = fun _ => none) : Along g a L κ s n c :=
  Along.move (s := (.empty, ∅)) (n := fun _ _ => none) (c := (.empty, ∅))
    ⟨⟨fun _ _ => .rfl, fun _ _ => ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ x => (by cases x), fun _ _ _ _ x => (by cases x)⟩,
      fun _ _ => (if_neg id).symm, fun _ _ => .rfl⟩ h h' e

/-! ## The forger's calls stay in their session -/
def Tame (g : (z : Low G X) → Low.Ans G X z) (a : Rho × Mat) (κ : Fin G.U) (S : Set ℕ) (p : Lower G X α) : Prop :=
  Only (fun y => (∀ c, Off (G := bare G) κ c (lowOf g a y c).2 ∧ Within (G := bare G) S κ c (lowOf g a y c).2) ∧
    ∀ k ∈ y.elim askedFull fun _ => none, k = κ) p ∧ NoDraw p
variable {S : Set ℕ}
theorem tame_pure (x : α) : Tame g a κ S (pure x) := ⟨trivial, trivial⟩
theorem tame_bind {p : Lower G X α} {f : α → Lower G X β} (h : Tame g a κ S p) (h' : ∀ x, Tame g a κ S (f x)) : Tame g a κ S (p >>= f) :=
  ⟨only_seq h.1 fun x => (h' x).1, noDraw_bind h.2 fun x => (h' x).2⟩
theorem tame_map {p : Lower G X α} (f : α → β) (h : Tame g a κ S p) : Tame g a κ S (f <$> p) := tame_bind h fun _ => tame_pure _
theorem tame_each {m : ℕ} {f : Fin m → Lower G X α} (h : ∀ i, Tame g a κ S (f i)) : Tame g a κ S (each m f) :=
  ⟨only_each fun i => (h i).1, noDraw_each fun i => (h i).2⟩
theorem tame_ite {c : Prop} [Decidable c] {p p' : Lower G X α} (h : Tame g a κ S p) (h' : Tame g a κ S p') :
    Tame g a κ S (if c then p else p') := by split <;> assumption
theorem tame_dite {c : Prop} [Decidable c] {p : c → Lower G X α} {p'} (h : ∀ x, Tame g a κ S (p x)) (h' : ∀ x, Tame g a κ S (p' x)) :
    Tame g a κ S (dite c p p') := by split; exacts [h _, h' _]
theorem tame_send (t : Turn (bare G) (bareDealing X)) (h : ∀ l v m u, t = .ask l (.request v m u) → v ∈ S := by simp) :
    Tame g a κ S (send (t.move κ)) :=
  ⟨only_call ⟨fun c => ⟨eval_leaves (turn_off a _ t c), eval_leaves (turn_within a _ t h c)⟩,
    fun k hk => by cases t <;> cases hk <;> rfl⟩, noDraw_call _⟩
theorem tame_tell (l x) (h : ∀ v m u, x = .request v m u → v ∈ S := by simp) : Tame g a κ S (tell L κ l x) :=
  tame_send (.ask _ x) fun _ v m u e => h v m u (Turn.ask.inj e).2
theorem tame_via {Q : Type} {R : Q → Type} {r : (y : Q) → Lower G X (R y)} (h : ∀ y, Tame g a κ S (r y)) {p : Prog Q R α} (nd : NoDraw p) :
    Tame g a κ S (p.via r) := ⟨only_via (only_true p) fun y _ => (h y).1, noDraw_via nd fun y => (h y).2⟩
theorem tame_mine (z) : Tame g a κ S (mine L z) := by cases z <;> exact ⟨only_call ⟨fun _ => ⟨.refl, fun _ _ => .inl⟩, fun _ h => by cases h⟩, noDraw_call _⟩
theorem tame_own {p : O L.on α} (nd : NoDraw p) : Tame g a κ S (ownCode L p) := tame_via tame_mine (noDraw_via nd noDraw_route)
theorem tame_meet (n y x) : Tame g a κ S (meet L E a n y x) := by
  have fs (κ' l π u) : Tame g a κ S (filledShares L κ' l π u) :=
    tame_each fun _ => tame_ite (tame_map _ (tame_own (noDraw_call _))) (tame_pure _)
  cases x
  exacts [tame_own (noDraw_real ..), tame_own (noDraw_real ..), tame_own (noDraw_real ..),
    tame_ite (tame_own (noDraw_real _ (.sealed _))) (tame_pure _), tame_ite (tame_own (noDraw_real ..)) (tame_pure _),
    tame_ite (tame_own (noDraw_real ..)) (tame_pure _), tame_map _ (fs ..), tame_bind (fs ..) fun _ => tame_bind (fs ..) fun _ => tame_pure _]
theorem tame_forward (s l n x) (hS : ∀ v, (x = .open v ∨ ∃ ops, x = .answer v ops) → ∀ π r, s.HoldsRequest κ l π v r → v ∈ S) : Tame g a κ S (forward L a s κ l n x) ∧
    Leaves (fun r => ∀ k ≠ κ, r.2 k = n k) (forward (X := X) L a s κ l n x) := by
  have fl (v π r) (hv : v ∈ S) : Tame g a κ S (flush L s κ v π r) := tame_map (fun _ => ()) (tame_each fun j =>
    tame_ite (by cases (s.proc κ j).req v; exacts [tame_pure _, tame_tell _ _ fun _ _ _ e => (Ask.request.inj e).1 ▸ hv]) (tame_pure _))
  have z : Tame g a κ S (pure (⟨0, 0, 0⟩ : Got G)) := tame_pure _
  have oh (v p) (hv : ∀ π r, s.HoldsRequest κ l π v r → v ∈ S) (hp : Tame g a κ S p) : Tame g a κ S (onHold L s κ l v p) := by
    unfold onHold; split
    · split; exacts [tame_bind (fl _ _ _ (hv _ _ ‹_›)) fun _ => hp, z]
    · exact z
  cases x with
  | deal =>
    refine ⟨tame_ite (tame_map _ (tame_tell _ _)) (tame_pure _), ?_⟩
    rw [forward]; split; exacts [RangeKeys.leaves_map _ fun _ k hk => update_of_ne hk .., fun _ _ => rfl]
  | spares =>
    rw [forward]; cases firstWith _
    exacts [⟨tame_pure _, fun _ _ => rfl⟩, ⟨tame_map _ (tame_tell _ _), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩]
  | take i =>
    exact ⟨tame_map _ (tame_ite z (tame_map _ (tame_ite (tame_ite (tame_bind (tame_each fun _ => tame_own (noDraw_real _ (.sealed _)))
      fun _ => tame_tell _ _) (tame_tell _ _)) (tame_pure _)))), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩
  | give | echoPlan | vouch =>
    exact ⟨tame_map _ (tame_ite z (tame_map _ (tame_ite (tame_tell _ _) (tame_pure _)))), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩
  | echoDeal | openKey => exact ⟨tame_map _ (tame_ite z (tame_map _ (tame_tell _ _))), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩
  | request => exact ⟨tame_map _ (tame_ite z z), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩
  | «open» v => exact ⟨tame_map _ (tame_ite z (oh _ _ (hS v (.inl rfl)) (tame_map _ (tame_tell _ _)))), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩
  | answer v ops =>
    exact ⟨tame_map _ (tame_ite z (oh _ _ (hS v (.inr ⟨_, rfl⟩)) (tame_map _ (tame_tell _ _)))), RangeKeys.leaves_map _ fun _ _ _ => rfl⟩
theorem tame_turn (s n t) : Tame g a κ {v | t.Passes s.1 κ v} (playTurn L E a κ s n t) ∧
    Leaves (fun r => ∀ k ≠ κ, r.2 k = n k) (playTurn (X := X) L E a κ s n t) := by
  have same : ∀ k ≠ κ, n k = n k := fun _ _ => rfl
  cases t with
  | ask l x =>
    rw [playTurn]; split
    · exact ⟨tame_pure _, same⟩
    · rename_i hl
      have f := tame_forward (g := g) (a := a) (S := {v | (Turn.ask l x : Turn L.on (dealing X L)).Passes s.1 κ v}) s.1 l n x
        (by rintro v (rfl | ⟨ops, rfl⟩) π r z <;> exact ⟨rfl, hl, π, r, z⟩)
      exact ⟨tame_bind f.1 fun _ => tame_map _ (tame_via (tame_meet _ _) (act_here ..).2),
        RangeKeys.leaves_bind f.2 fun _ h => RangeKeys.leaves_map _ fun _ => h⟩
  | points i =>
    rw [playTurn]; split
    · exact ⟨tame_map _ (tame_send (.points _)), RangeKeys.leaves_map _ fun _ => same⟩
    · exact ⟨tame_map _ (tame_via tame_mine (turn_here (G := L.on) a _ κ (.points i) s).2), RangeKeys.leaves_map _ fun _ => same⟩
  | scores i φ =>
    rw [playTurn]; split
    · exact ⟨tame_map _ (tame_send (.scores _ φ)), RangeKeys.leaves_map _ fun _ => same⟩
    · exact ⟨tame_map _ (tame_via tame_mine (turn_here (G := L.on) a _ κ (.scores i φ) s).2), RangeKeys.leaves_map _ fun _ => same⟩
  | seeds l =>
    rw [playTurn]; split
    · split
      · exact ⟨tame_bind (tame_send (.seeds _)) fun _ => tame_bind (tame_each fun _ => tame_send (.points _)) fun _ => tame_map _
          (tame_each fun _ => tame_each fun _ => tame_ite (tame_ite (tame_map _ (tame_mine _)) (tame_pure _)) (tame_pure _)),
          leaves_any _ fun _ => leaves_any _ fun _ => RangeKeys.leaves_map _ fun _ => same⟩
      · exact ⟨tame_pure _, same⟩
    · exact ⟨tame_pure _, same⟩

/-! ## The relation over all sessions -/
structure Rel (g : (z : Low G X) → Low.Ans G X z) (a : Rho × Mat) (s : State Y) (n : Notes G) (c : Under G) : Prop where
  sure : Sure a s
  inv : Inv a c.1
  along : ∀ κ L, s.opened κ = some L → L.Sound ∧ Along g a L κ (s.steps L) n c
  named : ∀ κ L, s.opened κ = some L → L = Y.named κ
  other : ∀ κ (L : Listing Y), s.opened κ ≠ some L → Blank (G := L.on) κ (s.steps L)
  flagged : ∀ κ l v, (c.1.proc κ l).req v ≠ none → (κ, v) ∈ s.passed
  shut : ∀ κ, s.opened κ = none → Blank (G := bare G) κ c ∧ n κ = fun _ => none
theorem rel_start : Rel g a (State.empty : State Y) (fun _ _ => none) (.empty, ∅) :=
  ⟨sure_empty a, inv_empty, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ _ => ⟨rfl, rfl, fun _ => .rfl⟩, fun _ _ _ h => (h rfl).elim,
    fun _ _ => ⟨⟨rfl, rfl, fun _ => .rfl⟩, rfl⟩⟩
variable {s : State Y} {n : Notes G} {c : Under G}
theorem SameAt.trans {G : Setting} {κ : Fin G.U} {s s' s'' : Full.State G} (h : SameAt κ s s') (h' : SameAt κ s' s'') : SameAt κ s s'' :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, fun i => (h'.2.2 i).trans (h.2.2 i)⟩
theorem rel_turn (hY : Y.Fit E w) (h : Rel g a s n c) (o : s.opened κ = some L) (t : Turn L.on (dealing X L)) :
    let r := eval (gOn E g L) (Full.host a (fun _ => ()) (t.move κ) (s.steps L))
    let r' := walk (lowOf g a) (playTurn L E a κ (s.steps L) n t) c
    r'.1.1 = r ∧ Rel g a (s.after L κ t r.2) r'.1.2 r'.2 := by
  intro r r'
  obtain ⟨f1, f2⟩ := fine_all hY (h.along κ L o).1 (h.sure L) (h.along κ L o).2 t
  have o1 : Off (G := L.on) κ (s.steps L) r.2 := eval_leaves (turn_off a _ t _)
  have o2 : Off (G := bare G) κ c r'.2 ∧ Inv a r'.2.1 ∧ Within (G := bare G) {v | t.Passes (s.steps L).1 κ v} κ c r'.2 :=
    walk_inv (lowOf g a) (I := fun c' => Off (G := bare G) κ c c' ∧ Inv a c'.1 ∧ Within (G := bare G) _ κ c c')
    (fun y c' ok i => ⟨i.1.trans (ok.1 c').1, by
      rcases y with m | z; exacts [(eval_leaves (full_step a _ m i.2.1)).1, i.2.1],
      fun l v x => ((ok.1 c').2 l v x).elim (i.2.2 l v) .inr⟩) (tame_turn (g := g) ..).1.1 ⟨.refl, h.inv, fun _ _ => .inl⟩
  have o3 : ∀ k ≠ κ, r'.1.2 k = n k := walk_leaves _ (tame_turn (g := g) ..).2 c
  have st (k) (hk : k ≠ κ) (L' : Listing Y) : SameAt (G := L'.on) k (s.steps L') (update s.steps L r.2 L') := by
    by_cases e : L' = L
    · subst e; rw [update_self]; exact o1 k hk
    · rw [update_of_ne e]; exact ⟨rfl, rfl, fun _ => .rfl⟩
  refine ⟨f1, fun L' => ?_, o2.2.1, fun k L' e => ⟨(h.along k L' e).1, ?_⟩, h.named, fun k L' e => ?_, fun k l v x => ?_, fun k e => ?_⟩
  · by_cases e : L' = L
    · subst e; simpa [State.after] using (eval_leaves (full_step a _ (t.move κ) (h.sure L'))).1
    · simpa [State.after, update_of_ne e] using h.sure L'
  · by_cases q : k = κ
    · subst q; obtain rfl := Option.some.inj (e.symm.trans o); simpa [State.after] using f2
    · exact (h.along k L' e).2.move (st k q L') (o2.1 k q) (o3 k q)
  · by_cases q : k = κ
    · subst q; have : L' ≠ L := fun x => e (x ▸ o); simpa [State.after, update_of_ne this] using h.other k L' e
    · exact (h.other k L' e).trans (st k q L')
  · by_cases q : k = κ
    · subst q; exact (o2.2.2 l v x).imp (h.flagged k l v) fun z => ⟨rfl, z⟩
    · exact .inl (h.flagged k l v ((o2.1 k q).1 ▸ x))
  · have q : k ≠ κ := fun x => by subst x; cases o.symm.trans e
    exact ⟨(h.shut k e).1.trans (o2.1 k q), (o3 k q).trans (h.shut k e).2⟩
theorem rel_open (h : Rel g a s n c) (o : s.opened κ = none) (hn : L = Y.named κ) (hL : L.Sound) :
    Rel g a { s with opened := update s.opened κ (some L) } n c := by
  refine ⟨h.sure, h.inv, fun k L' e => ?_, fun k L' e => ?_, fun k L' e => h.other k L' fun x => ?_, h.flagged, fun k e => h.shut k ?_⟩
  · by_cases q : k = κ
    · subst q; obtain rfl : L = L' := by simpa using e
      exact ⟨hL, .start (h.other k L (by simp [o])) (h.shut k o).1 (h.shut k o).2⟩
    · exact h.along k L' (by simpa [q] using e)
  · by_cases q : k = κ
    · subst q; obtain rfl : L = L' := by simpa using e
      exact hn
    · exact h.named k L' (by simpa [q] using e)
  · by_cases q : k = κ
    · subst q; cases o.symm.trans x
    · exact e (by simpa [q] using x)
  · by_cases q : k = κ
    · exact q ▸ o
    · simpa [q] using e
end RangeKeys.Lists
