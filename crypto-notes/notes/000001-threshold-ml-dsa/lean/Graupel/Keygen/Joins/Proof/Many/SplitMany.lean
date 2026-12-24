import Graupel.Keygen.Joins.Proof.Many.JoinPlan
import Graupel.Keygen.Links.Proof.SplitMany
/-! # The sessions of the later rounds on both sides, where the key stores differ in the names of keys alone -/
noncomputable section
namespace Graupel.Keygen.Links.Joins.Split
open Classical Function Common Common.Channels Whole _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Links.Split
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {α : Type}
  {F : After J.late.Hist α} {Q : ℕ} {c rd : Side J → Prop} {s : J.late.Name}

/-! ## One session -/
variable (F) in
def Sess (c rd : Side J → Prop) (s : J.late.Name) (y y' : Floor J.late F × Ring J.late) : Prop :=
  y.1 = y'.1 ∧ ∃ n n', Rings n n' y.2 y'.2 ∧ Seats c rd s n n' y.1.1
def IsBegin : Call J.late F → Prop | .inr (.inr (.inr (_, .begin ..))) => True | _ => False
theorem plain_low {x : Call J.late F} (hx : ¬ IsBegin x) {y y'} (e : Sess F c rd s y y') :
    Low c rd (fun r r' => r.1 = r'.1 ∧ Sess F c rd s r.2 r'.2) ((wire J.late T N C loads F).answer x y) ((wire J.late T N C loads F).answer x y') := by
  obtain ⟨⟨p, g, l⟩, w⟩ := y; obtain ⟨_, w'⟩ := y'
  obtain ⟨rfl, n, n', e, h⟩ := e
  have run {G} (low : ∀ x w w', G x → Rings n n' w w' → Low c rd (fun r r' => r.1 = r'.1 ∧ Rings n n' r.2 r'.2)
      (below J.late N C x w) (below J.late N C x w')) (only : Only G (front J.late T N C loads F x (p, g, l)))
      (ends : Leaves (fun r => Seats c rd s n n' r.2.1) (front J.late T N C loads F x (p, g, l))) :
      Low c rd (fun r r' => r.1 = r'.1 ∧ Sess F c rd s r.2 r'.2) ((wire J.late T N C loads F).answer x ((p, g, l), w))
        ((wire J.late T N C loads F).answer x ((p, g, l), w')) :=
    ((Along.serve low (.of_only only) e).leaves (leaves_serve ends _ _)).map fun a b ⟨⟨q, r⟩, t⟩ =>
      ⟨congrArg (·.1) q, congrArg (·.2) q, n, n', r, t⟩
  rcases x with x | z | x | ⟨i, o⟩
  · exact run bare_low (.map _ (Only.via (fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) (.all _))) (leaves_bind _ fun _ => h)
  · exact run bare_low ⟨trivial, fun _ => trivial⟩ fun _ => h
  · exact run bare_low ⟨trivial, fun _ => trivial⟩ fun _ => h
  cases o with
  | begin => exact (hx trivial).elim
  | reply x sealed tags =>
    by_cases hi : i ∈ honest N C
    swap; · exact run bare_low (only_ite (fun _ => trivial) fun a => (a hi).elim) (leaves_ite (fun _ => h) fun a => (a hi).elim)
    obtain ⟨me, idle | k⟩ := h i hi
    · refine run bare_low (only_ite (fun _ => trivial) fun _ => ?_) (leaves_ite (fun _ => h) fun _ => ?_) <;> rw [reply_idle idle]
      exacts [trivial, h.put (h i hi)]
    · exact run (fit_low k.2.1) (only_ite (fun _ => trivial) fun _ => .map _ (by have := only_reply (T := T) (N := N) (loads := loads) k.1 x sealed tags; rwa [me] at this))
        (leaves_ite (fun _ => h) fun _ => leaves_map (leaves_imp (leaves_reply k.1 ..) fun _ a => h.put ⟨a.1.trans me, .inr ⟨a.2, k.2⟩⟩))
theorem begin_grow (i past keys) {y y'} (e : Sess F c rd s y y') :
    Grow c rd (fun rd' (r r' : Option Message × Floor J.late F × Ring J.late) => r.1 = r'.1 ∧ Sess F c rd' s r.2 r'.2)
      ((wire J.late T N C loads F).answer (.inr (.inr (.inr (i, .begin s past (fun _ => some i) keys)))) y)
      ((wire J.late T N C loads F).answer (.inr (.inr (.inr (i, .begin s past (mark c s i) keys)))) y') := by
  obtain ⟨⟨p, g, l⟩, w⟩ := y; obtain ⟨_, w'⟩ := y'
  obtain ⟨rfl, n, n', e, h⟩ := e
  refine Grow.map (P := fun rd' r r' => r.1 = r'.1 ∧ ∃ n n', Rings n n' r.2 r'.2 ∧ Seats c rd' s n n' r.1.2.1) ?_
    fun _ a b _ ⟨q, t⟩ => ⟨congrArg (·.1) q, congrArg (·.2) q, t⟩
  simp only [front]
  split_ifs with hi
  swap; · exact Low.grow (.pure ⟨rfl, n, n', e, h⟩)
  by_cases idle : (p i).round = 22
  swap; · rw [begin_idle idle, begin_idle idle]; exact Low.grow (.pure ⟨rfl, n, n', e, h.put (h i hi)⟩)
  have := begin_step (T := T) (loads := loads) (c := c) (rd := rd) (s := s) idle past keys e
  rw [(h i hi).1] at this
  rw [serve_map, serve_map]
  refine this.map fun rd' a b le ⟨q, e, me, k⟩ => ⟨by rw [q], _, _, e, fun j hj => ?_⟩
  by_cases ji : j = i
  · subst ji; simp only [update_self]; exact ⟨me, .inr k⟩
  · have := h.mono le j hj
    simp only [Linked, Links.Split.Names, update_of_ne ji] at this ⊢
    exact this
/-- Two sittings of the session s. -/
def Sits (c rd : Side J → Prop) (s : J.late.Name) (y y' : Sitting J.late) : Prop :=
  y.1 = y'.1 ∧ ∃ n n', Rings n n' y.2 y'.2 ∧ Seats c rd s n n' y.1.1
theorem Sits.sess {y y'} (e : Sits c rd s y y') (g : F.S) : Sess F c rd s ((y.1.1, y.1.2, g), y.2) ((y'.1.1, y'.1.2, g), y'.2) :=
  ⟨by rw [e.1], e.2⟩
theorem Sess.sits {y y' : Floor J.late F × Ring J.late} (e : Sess F c rd s y y') :
    Sits c rd s ((y.1.1, y.1.2.1), y.2) ((y'.1.1, y'.1.2.1), y'.2) ∧ y.1.2.2 = y'.1.2.2 := ⟨⟨by rw [e.1], e.2⟩, by rw [e.1]⟩

/-! ## All sessions -/
/-- The session whose stores count and the state of the later game, after a move in the session s. -/
def owner {Λ : Tools} {F : After Λ.Hist α} (s : Λ.Name) (u : Option Λ.Name × F.S) (r : Sitting Λ × F.S) : Option Λ.Name × F.S :=
  if (∀ o ∈ u.1, o = s) ∧ ∃ i, (r.1.1.1 i).round = 32 then (some s, r.2) else u
theorem many_within {Λ : Tools} {F : After Λ.Hist α} (s x) (u : (many Λ T N C loads F Q).S) :
    (many Λ T N C loads F Q).answer (.within s x) u = (find u.2 s).elim (pure (none, u)) fun y => if x.Fits s then
      (fun r => (some r.1, (u.1.1, owner s u.1.2 r.2), put u.2 s r.2.1)) <$> sit Λ T N C loads F x y u.1.2.2 else pure (none, u) := by
  dsimp only [many]
  split <;> rename_i e <;> rw [show find u.2 s = _ from e] <;> rfl
variable (J F) in
abbrev Runs := (J.late.Name × Option J.late.Name × F.S) × List (J.late.Name × Sitting J.late)
def Later (c rd : Side J → Prop) (k k' : Runs J F) : Prop :=
  k.1 = k'.1 ∧ List.Forall₂ (fun a b => a.1 = b.1 ∧ Sits c rd a.1 a.2 b.2) k.2 k'.2
variable {k k' : Runs J F}
theorem Later.cuts (h : Later c rd k k') {t} (ht : ¬ rd t) : Later (fun x => c x ∨ x = t) rd k k' :=
  ⟨h.1, h.2.imp fun _ _ ⟨a, b, n, n', e, s⟩ => ⟨a, b, n, n', e, s.cuts ht⟩⟩
theorem owner_eq {y y' : Sitting J.late} {g g' : F.S} (e : y.1 = y'.1) (e' : g = g') (u) : owner s u (y, g) = owner s u (y', g') := by
  simp only [owner, e, e']

theorem many_low {x : Among J.late F} (hx : ∀ s y, x = .within s y → ¬ IsBegin y) (h : Later c rd k k') :
    Low c rd (fun r r' => r.1 = r'.1 ∧ Later c rd r.2 r'.2) ((many J.late T N C loads F Q).answer x k) ((many J.late T N C loads F Q).answer x k') := by
  obtain ⟨a, l⟩ := k; obtain ⟨_, l'⟩ := k'; obtain ⟨rfl, h⟩ := h
  cases x with
  | pub z => exact Along.same (pub_step z) fun _ => ⟨rfl, rfl, h⟩
  | name s => exact .pure ⟨rfl, rfl, h⟩
  | later x => exact Along.same (.via (fun z => pub_step (.inl (.inl z))) _) fun _ => ⟨rfl, rfl, h⟩
  | within s y =>
    have := lookup_rel h s
    rw [many_within, many_within]
    dsimp only
    generalize find l s = o, find l' s = o' at this
    cases this with
    | none => exact .pure ⟨rfl, rfl, h⟩
    | some e =>
      exact .ite (fun _ => ((plain_low (hx s y rfl) (e.sess a.2.2)).map (P' := fun r r' => r.1 = r'.1 ∧ Sits c rd s r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2)
        fun _ _ q => ⟨q.1, q.2.sits⟩).map fun _ _ q => ⟨congrArg some q.1, congrArg (a.1, ·) (owner_eq q.2.1.1 q.2.2 _),
          put_rel h (fun _ _ _ => id) q.2.1⟩) fun _ => .pure ⟨rfl, rfl, h⟩
theorem many_grow (s i name past keys) (h : Later c rd k k') :
    Grow c rd (fun rd' (r r' : Option (Option Message) × Runs J F) => r.1 = r'.1 ∧ Later c rd' r.2 r'.2)
      ((many J.late T N C loads F Q).answer (.within s (.inr (.inr (.inr (i, .begin name past (fun _ => some i) keys))))) k)
      ((many J.late T N C loads F Q).answer (.within s (.inr (.inr (.inr (i, .begin name past (mark c name i) keys))))) k') := by
  obtain ⟨a, l⟩ := k; obtain ⟨_, l'⟩ := k'; obtain ⟨rfl, h⟩ := h
  have := lookup_rel h s
  rw [many_within, many_within]
  dsimp only
  generalize find l s = o, find l' s = o' at this
  cases this with
  | none => exact Low.grow (.pure ⟨rfl, rfl, h⟩)
  | some e =>
    by_cases q : name = s
    · subst q
      rw [Option.elim_some, Option.elim_some, if_pos (by exact rfl), if_pos (by exact rfl)]
      exact ((begin_grow i past keys (e.sess a.2.2)).map (P' := fun rd' r r' => r.1 = r'.1 ∧ Sits c rd' name r.2.1 r'.2.1 ∧ r.2.2 = r'.2.2)
        fun _ _ _ _ q => ⟨q.1, q.2.sits⟩).map fun rd' _ _ le q => ⟨congrArg some q.1, congrArg (a.1, ·) (owner_eq q.2.1.1 q.2.2 _),
          put_rel h (fun _ _ _ ⟨b, n, n', e, s⟩ => ⟨b, n, n', e, s.mono le⟩) q.2.1⟩
    · rw [Option.elim_some, Option.elim_some, if_neg (by exact q), if_neg (by exact q)]
      exact Low.grow (.pure ⟨rfl, rfl, h⟩)
theorem enter_low (x) (h : Later c rd k k') :
    Low c rd (Later c rd) ((many J.late T N C loads F Q).enter x k) ((many J.late T N C loads F Q).enter x k') := by
  obtain ⟨a, l⟩ := k; obtain ⟨_, l'⟩ := k'; obtain ⟨rfl, h⟩ := h
  have := lookup_rel h a.1
  have e : find l a.1 = none ↔ find l' a.1 = none := by
    generalize find l a.1 = o, find l' a.1 = o' at this; cases this <;> simp
  refine .pure ?_
  by_cases q : l.length < Q ∧ find l a.1 = none
  · rw [if_pos (by exact q), if_pos (by exact ⟨h.length_eq ▸ q.1, e.1 q.2⟩)]
    exact ⟨rfl, List.rel_append h (.cons ⟨rfl, rfl, _, _, ⟨rfl, rfl⟩, fun i _ => ⟨rfl, .inl rfl⟩⟩ .nil)⟩
  · rw [if_neg (by exact q), if_neg (by exact fun b => q ⟨h.length_eq ▸ b.1, e.2 b.2⟩)]
    exact ⟨rfl, h⟩
/-- The test on two sessions reads the names, and of each party its round and its history. -/
theorem twice_iff {Λ : Tools} {l l' : List (Λ.Name × Sitting Λ)} (h : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ ∀ i,
    ((y.2.1.1 i).round = 32 ↔ (y'.2.1.1 i).round = 32) ∧ (y.2.1.1 i).hist = (y'.2.1.1 i).hist) l l') : Twice N C l ↔ Twice N C l' := by
  have one {l l' : List (Λ.Name × Sitting Λ)} (h : List.Forall₂ (fun y y' => y.1 = y'.1 ∧ ∀ i,
      ((y.2.1.1 i).round = 32 ↔ (y'.2.1.1 i).round = 32) ∧ (y.2.1.1 i).hist = (y'.2.1.1 i).hist) l l') : Twice N C l → Twice N C l' := by
    have pick (y) (m : y ∈ l) : ∃ y' ∈ l', y.1 = y'.1 ∧ ∀ i,
        ((y.2.1.1 i).round = 32 ↔ (y'.2.1.1 i).round = 32) ∧ (y.2.1.1 i).hist = (y'.2.1.1 i).hist := by
      induction h with
      | nil => cases m
      | cons e _ ih => exact (List.mem_cons.1 m).elim (fun q => ⟨_, List.mem_cons_self, q ▸ e⟩) fun q =>
          let ⟨y', m', e'⟩ := ih q; ⟨y', List.mem_cons_of_mem _ m', e'⟩
    rintro ⟨y, hy, z, hz, ne, ⟨i, a⟩, ⟨j, b⟩, no⟩
    obtain ⟨y', hy', e, p⟩ := pick y hy; obtain ⟨z', hz', e', q⟩ := pick z hz
    exact ⟨y', hy', z', hz', e ▸ e' ▸ ne, ⟨i, (p i).1.1 a⟩, ⟨j, (q j).1.1 b⟩, fun k hk c => no k hk (by dsimp only at c ⊢; rw [(p k).2, (q k).2]; exact c)⟩
  exact ⟨one h, one (h.flip.imp fun _ _ e => ⟨e.1.symm, fun i => ⟨(e.2 i).1.symm, (e.2 i).2.symm⟩⟩)⟩
theorem last_low (f) (h : Later c rd k k') :
    Low c rd Eq ((many J.late T N C loads F Q).last f k) ((many J.late T N C loads F Q).last f k') := by
  obtain ⟨a, l⟩ := k; obtain ⟨_, l'⟩ := k'; obtain ⟨rfl, h⟩ := h
  have e : Twice N C l = Twice N C l' := propext (twice_iff (h.imp fun _ _ e => ⟨e.1, fun i => by rw [e.2.1]; exact ⟨Iff.rfl, rfl⟩⟩))
  exact Along.same (.via (fun z => pub_step (.inl (.inl z))) _) fun _ => congrArg (_ ∨ ·) e
end Graupel.Keygen.Links.Joins.Split
