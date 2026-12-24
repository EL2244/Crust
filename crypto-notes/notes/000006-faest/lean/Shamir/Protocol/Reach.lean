import Shamir.Protocol.Twin
import Shamir.Protocol.Basic
import Rep3.Protocol.Paths
/-! Twin runs show the same at the steps that are reached. -/
namespace Faest.Shamir.Tw
open Rep3 hiding Proc Trace Net View Seed Protocol Action World Acts Env Setting Simulator joined allJoined
open List (finRange range)
variable {n : Nat} {G : Committee n} {F E : Full G} {θ : Offsets n} {r : Nat} {C : Choice n} {P : Program} {D : Nat}

theorem mem_opsFrom (S : Settings n) (inputs) {op} (before rest) (h : op ∈ S.opsFrom inputs before rest) :
    ∃ a i b, rest = a ++ i :: b ∧ op ∈ S.ops inputs (before ++ a) i := by
  induction rest generalizing before with
  | nil => cases h
  | cons i rest ih =>
    rcases List.mem_append.1 h with h | h
    · exact ⟨[], i, rest, rfl, by simpa using h⟩
    · obtain ⟨a, j, b, e, m⟩ := ih _ h
      exact ⟨i :: a, j, b, by simp [e], by simpa using m⟩

/-- The operands that a step opens. -/
def opened (op : Op n) (l : Lin) : Prop := match op.core with
  | .opening x .. => l ∈ x
  | .give x _ => ∃ a, l ∈ x a
  | _ => False

theorem mem_reveal {b : Bool} {o op : Op n} (h : op ∈ reveal b o) : op = o ∨ op = .spread o := by
  cases b <;> simp [reveal] at h
  · exact .inl h
  · exact h.symm

theorem certify_closed (S : Settings n) {a m f e op l} (h : op ∈ S.certify a m f e) : ¬ opened op l := by
  simp only [Settings.certify, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> exact id

theorem opened_ops (S : Settings n) {inputs a i op l} (m : op ∈ S.ops inputs a i) (h : opened op l) : l ∈ i.opens ∨ ∃ j, l ∈ i.gives j := by
  have c (x : op ∈ if (freshWires inputs a).isEmpty then [] else S.certify a 0 (freshWires inputs a) []) : False := by
    split at x
    · cases x
    · exact certify_closed S x h
  cases i <;> simp only [Settings.ops, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at m
  · subst m; cases h
  · subst m; cases h
  · rcases m with rfl | rfl <;> cases h
  · rcases m with ⟨k, -, m⟩ | rfl | m
    · simp only [Settings.stage, List.mem_append, List.mem_cons] at m
      rcases m with m | rfl | m
      · split at m
        · exact (certify_closed S m h).elim
        · split at m
          · cases m
          · exact (certify_closed S m h).elim
      · cases h
      · split at m
        · rcases mem_reveal m with rfl | rfl <;> cases h
        · cases List.mem_singleton.1 m; cases h
    · cases h
    · rcases mem_reveal m with rfl | rfl <;> cases h
  · rcases m with m | m
    · exact (c m).elim
    · rcases mem_reveal m with rfl | rfl <;> exact .inl h
  · rcases m with m | rfl
    · exact (c m).elim
    · exact .inr h

theorem opened_affine (g : E.Good C P D) {l} (h : opened (E.op r) l) : l.Affine := by
  have m : E.op r ∈ E.path := by
    cases x : E.path[r]? with
    | none => simp [Full.op, opAt, x, opened, Op.core] at h
    | some op => simpa [Full.op, opAt, x] using List.mem_of_getElem? x
  generalize E.op r = op at h m
  rw [g.path] at m
  rcases List.mem_cons.1 m with rfl | m
  · cases h
  obtain ⟨a, i, b, e, m⟩ := mem_opsFrom _ _ _ _ m
  have al := (g.valid.listing.wellFormed _ (Three.Paths.follow_branch ..)).allowed a i b e
  rcases opened_ops _ m h with x | ⟨j, x⟩
  · cases i with
    | opening => exact (al.2 l x).1
    | _ => cases x
  · cases i with
    | give => exact (al.2 j l x).1
    | _ => cases x

theorem core_cases {op : Op n} (o : op.isOpening = true) : (∃ x b p, op.core = .opening x b p) ∨ ∃ x b, op.core = .give x b := by
  unfold Op.isOpening at o
  split at o
  · exact .inl ⟨_, _, _, ‹_›⟩
  · exact .inr ⟨_, _, ‹_›⟩
  · cases o

theorem secrets_core (m : Me G) (j) (op : Op n) : m.secrets j op = m.secrets j op.core := by cases op <;> rfl

theorem get_shift {i} (t : TwinAt F E θ r i) {l : Lin} (h : l.Affine) (p) :
    (F.me r i).get l p = (E.me r i).get l p + (G.scheme.one E.H).scale
      (l ⟨fun w => θ.hid E.path r (.wire w), (E.state r i).pub⟩ + l ⟨fun _ => 0, (E.state r i).pub⟩) i p := by
  simp only [Me.get, Full.me_toLocal, Full.me_toSource, Full.source, t.share, t.pub, h _ _ _, Table.scale]
  cases G.scheme.one E.H i p <;> simp only [times_true, times_false] <;> grind

theorem secret_shift (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) (o : (E.op r).isOpening = true)
    (c : E.Agreed r ∨ ∀ w, θ.hid E.path r (.wire w) = 0) (to k) :
    ∃ v, ∀ i, E.Honest i → ∀ p, F.secret r to k i p = E.secret r to k i p + (G.scheme.one E.H).scale v i p := by
  obtain ⟨i₀, h₀⟩ := g.exists_H
  have h₀ := Full.H_honest h₀
  have one (l) (h : opened (E.op r) l) : ∃ v, ∀ i, E.Honest i → ∀ p, Subfield.F2.proj ((F.me r i).get l p) =
      Subfield.F2.proj ((E.me r i).get l p) + (G.scheme.one E.H).scale v i p := by
    refine ⟨Subfield.F2.proj (l ⟨fun w => θ.hid E.path r (.wire w), (E.state r i₀).pub⟩ + l ⟨fun _ => 0, (E.state r i₀).pub⟩), fun i hi p => ?_⟩
    rw [get_shift (tw i hi) (opened_affine g h), Subfield.proj_add, Table.map_scale (additive_proj _)]
    rcases c with c | c
    · rw [c i i₀ hi h₀]
    · simp only [c, Rep3.K.add_self]
  simp only [Full.secret, op_eq sh, secrets_core _ _ (E.op r)]
  unfold opened at one
  rcases core_cases o with ⟨x, _, _, y⟩ | ⟨x, bf, y⟩ <;> rw [y] at one ⊢
  · simp only [Me.secrets, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases e : x[k]? with
    | none => exact ⟨0, by simp⟩
    | some l => exact one l (List.mem_of_getElem? e)
  · simp only [Me.secrets, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases e : (givenTo G.roles x bf to)[k]? with
    | none => exact ⟨0, by simp⟩
    | some l =>
      refine one l.2.2 ?_
      have m := List.mem_of_getElem? e
      simp only [givenTo, List.mem_flatMap, List.mem_filter, List.mem_mapIdx] at m
      obtain ⟨a, -, ⟨j, hj, rfl⟩, -⟩ := m
      exact ⟨a, List.getElem_mem hj⟩

theorem worth_eq (sh : Shifted F E θ) (x) : F.worth x = E.worth x := by simp only [Full.worth, H_eq sh]
theorem forces_eq (sh : Shifted F E θ) (r j) : F.forces r j = E.forces r j := by simp only [Full.forces, op_eq sh, sh.corrupt]
theorem honest (sh : Shifted F E θ) {i} (h : E.Honest i) : F.Honest i := by simpa [Full.Honest, sh.corrupt] using h

theorem forced_eq (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) (o : (E.op r).isOpening = true)
    (c : E.Agreed r ∨ ∀ w, θ.hid E.path r (.wire w) = 0) {j} (hj : E.Honest j) {to} (f : E.forces r to = true) :
    F.message r j to = E.message r j to := by
  have hj' : E.corrupt j = false := hj
  show F.messageOf (F.me r) r j to = E.messageOf (E.me r) r j to
  have np : (E.op r).parts = false := by
    revert f; unfold Full.forces; cases E.op r <;> simp [Op.parts]
  have sF : ∀ k i, ((F.me r i).secrets to (E.op r)).getD k (fun _ => 0) = F.secret r to k i := fun k i => by rw [Full.secret, op_eq sh]
  have sE : ∀ k i, ((E.me r i).secrets to (E.op r)).getD k (fun _ => 0) = E.secret r to k i := fun k i => rfl
  simp only [Full.messageOf, sF, sE, sh.corrupt, hj', forces_eq sh, f, op_eq sh, sh.out, ite_true, Bool.false_eq_true, ite_false, H_eq sh, worth_eq sh]
  have e : ((G.targets E.out to (E.op r)).mapIdx fun k v p =>
      F.secret r to k j p + (G.scheme.one E.H).scale (v + E.worth (F.secret r to k)) j p) =
      (G.targets E.out to (E.op r)).mapIdx fun k v p => E.secret r to k j p + (G.scheme.one E.H).scale (v + E.worth (E.secret r to k)) j p := by
    congr 1
    funext k v p
    obtain ⟨u, hu⟩ := secret_shift g sh tw o c to k
    rw [g.worth_shift hu, hu j hj]
    simp only [Table.scale_add]; grind
  rw [e]
  exact List.map_congr_left fun key _ => reveal_congr (a := F.me r j) (b := E.me r j) rfl (by simp [np]) ..

theorem accepts_give (m : Me G) (x b inbox) : m.accepts (.give x b) inbox =
    (range (G.groups m.i (.give x b))).all fun g => G.scheme.lowDegree (inbox.group g) := by simp [Me.accepts, Op.parts]

theorem passes_of_messages (sh : Shifted F E θ) {i} (h : ∀ j, (j = i ∨ G.link (E.op r) j i = true) → F.message r j i = E.message r j i) :
    F.passes r i = E.passes r i := by
  have : F.inbox r i = E.inbox r i := by
    funext j
    simp only [Full.inbox, op_eq sh]
    by_cases l : j = i ∨ G.link (E.op r) j i = true
    · rw [h j l]
    · have : G.keys (E.op r) j i = [] := by simp [Committee.link] at l; exact l.2 l.1
      funext key; rw [this, readKey_nil, readKey_nil]
  unfold Full.passes
  rw [op_eq sh, wellFormed_eq sh, accepts_congr (m := F.me r i) (m' := E.me r i) rfl (fun _ _ _ => by rw [this]) _]

theorem corrupt_message (sh : Shifted F E θ) {j} (hj : E.corrupt j = true) (i) : F.message r j i = E.message r j i := by
  simp only [Full.message, Full.messageOf, sh.corrupt, hj, got_eq sh, ite_true]

theorem passes_give (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) {x b} (e : E.op r = .give x b)
    (c : E.Agreed r ∨ ∀ w, θ.hid E.path r (.wire w) = 0) {i} (hi : E.Honest i) : F.passes r i = E.passes r i := by
  have f : E.forces r i = false := by simp [Full.forces, e, show E.corrupt i = false from hi]
  have rv : (E.op r).reveals = true := by rw [e]; rfl
  have np : (E.op r).parts = false := by rw [e]; rfl
  have ns : (E.op r).isSpread = false := by rw [e]; rfl
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (secret_shift g sh tw (by rw [e]; rfl) c i)
  have key (a) (ha : a < G.groups i (E.op r)) : G.scheme.lowDegree ((F.inbox r i).group a) = G.scheme.lowDegree ((E.inbox r i).group a) := by
    refine (g.group_shift (h := fun k => v (a * G.ν + k)) fun j q => ?_).1
    cases hj : E.corrupt j
    · rw [Full.group_honest rv np ns i hj ha, Full.group_honest (op_eq sh r ▸ rv) (op_eq sh r ▸ np) (op_eq sh r ▸ ns) i (honest sh hj) (op_eq sh r ▸ ha)]
      simp only [Full.shown_unforced f, Full.shown_unforced ((forces_eq sh r i).trans f)]
      rw [Scheme.packed_congr (y := fun k i' p => E.secret r i (a * G.ν + k) i' p + (G.scheme.one E.H).scale (v (a * G.ν + k)) i' p)
        fun k => funext (hv _ j hj), Scheme.packed_add]
    · rw [(g.laws.packed_one g.lawsH _).2.2 j (Full.H_of_corrupt hj)]
      simp only [Inbox.group, Full.inbox, op_eq sh, corrupt_message sh hj, Rep3.K.add_zero]
  simp only [Full.passes, op_eq sh, wellFormed_eq sh]
  rw [e] at key ⊢
  rw [accepts_give, accepts_give]
  congr 1
  refine Bool.eq_iff_iff.2 ?_
  simp only [List.all_eq_true, List.mem_range, Full.me_i]
  exact forall_congr' fun a => forall_congr' fun ha => by rw [key a ha]

/-- In the second round of a reveal, a member sends its entries. -/
theorem parts_message (sh : Shifted F E θ) (p : (E.op r).parts = true) {j} (hj : E.Honest j)
    (en : (F.state r j).entry = (E.state r j).entry) (to) : F.message r j to = E.message r j to := by
  have f : E.forces r to = false := by revert p; unfold Full.forces; cases E.op r <;> simp [Op.parts]
  have hj' : E.corrupt j = false := hj
  simp only [Full.message, Full.messageOf, sh.corrupt, hj', forces_eq sh, f, op_eq sh, Bool.false_eq_true, ite_false, Me.message]
  refine List.map_congr_left fun key hk => ?_
  revert p hk
  cases E.op r <;> intro p hk <;> (try cases p) <;>
    simp only [Committee.keys, List.mem_flatMap, List.mem_map] at hk <;>
    obtain ⟨_, -, _, -, rfl⟩ := hk <;> simp [Me.content, Me.reveal, Op.parts, Full.me, en]

/-- Outside plain steps and private outputs, a calm member sends the same to everybody. -/
theorem calm_message (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) (np : ¬ Plain (E.op r)) (ng : ∀ x b, E.op r ≠ .give x b)
    {j} (hj : E.Honest j) (c : Calm F E θ r j) (en : (E.op r).parts = true → (F.state r j).entry = (E.state r j).entry) (to) :
    F.message r j to = E.message r j to := by
  by_cases p : (E.op r).parts = true
  · exact parts_message sh p hj (en p) to
  replace c := c.resolve_left p
  have f := fun o c => forced_eq g sh tw o c hj (to := to)
  have sp := fun o => after_spread g (r := r) (o := o)
  unfold Full.forces at f
  revert np ng p c f sp
  cases E.op r with
  | certify => exact fun _ _ _ c _ _ => c to
  | verify => exact fun _ _ _ c _ _ => c to
  | opening => exact fun _ _ p c f _ => f rfl c (by simpa [Op.parts] using p)
  | give => exact fun _ ng => absurd rfl (ng _ _)
  | spread o =>
    intro np _ _ c f sp
    have := (sp o rfl).1
    cases o with
    | toss => exact (np trivial).elim
    | verify => exact c to
    | opening => exact f rfl c rfl
    | _ => cases this
  | _ => exact fun np => (np trivial).elim

theorem calm_give {x b j} (e : E.op r = .give x b) (c : Calm F E θ r j) : E.Agreed r ∨ ∀ w, θ.hid E.path r (.wire w) = 0 := by
  unfold Calm at c; rw [e] at c; exact c.resolve_left nofun

/-- The message of a calm member to a corrupt one. -/
theorem line_message (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) {j} (hj : E.Honest j)
    (c : Calm F E θ r j) (en : (E.op r).parts = true → (F.state r j).entry = (E.state r j).entry) {to} (hc : E.corrupt to = true) :
    F.message r j to = E.message r j to := by
  by_cases h : Plain (E.op r)
  · exact message_eq sh hj (tw j hj) q h hc
  by_cases e : ∃ x b, E.op r = .give x b
  · obtain ⟨_, _, e⟩ := e
    exact forced_eq g sh tw (by rw [e]; rfl) (calm_give e c) hj (by simp [Full.forces, e, hc])
  · exact calm_message g sh tw h (fun x b y => e ⟨x, b, y⟩) hj c en to

theorem inbox_of_messages (sh : Shifted F E θ) {i} (h : ∀ j, (j = i ∨ G.link (E.op r) j i = true) → F.message r j i = E.message r j i) :
    F.inbox r i = E.inbox r i := by
  funext j
  simp only [Full.inbox, op_eq sh]
  by_cases l : j = i ∨ G.link (E.op r) j i = true
  · rw [h j l]
  · have : G.keys (E.op r) j i = [] := by simp [Committee.link] at l; exact l.2 l.1
    funext key; rw [this, readKey_nil, readKey_nil]

/-- The test of a member that hears only calm members. -/
theorem line_passes (g : E.Good C P D) (sh : Shifted F E θ) (tw : Twin F E θ r) (q : Quiet F E θ r) {i} (hi : E.Honest i)
    (c : ∀ j, E.Honest j → (j = i ∨ G.link (E.op r) j i = true) →
      Calm F E θ r j ∧ ((E.op r).parts = true → (F.state r j).entry = (E.state r j).entry)) : F.passes r i = E.passes r i := by
  by_cases h : Plain (E.op r)
  · exact passes_eq sh tw q h i
  by_cases e : ∃ x b, E.op r = .give x b
  · obtain ⟨_, _, e⟩ := e
    exact passes_give g sh tw e (calm_give e (c i hi (.inl rfl)).1) hi
  refine passes_of_messages sh fun j l => ?_
  cases hj : E.corrupt j
  · exact calm_message g sh tw h (fun x b y => e ⟨x, b, y⟩) hj (c j hj l).1 (c j hj l).2 i
  · exact corrupt_message sh hj i

theorem reach_honest {a s i} (h : E.reach a s i) : E.Honest i := by
  induction s with
  | zero => exact h
  | succ s ih => exact ih h.1

/-- A member that reaches the second round of a reveal has the same entries in both runs. -/
theorem entry_reach (g : E.Good C P D) (sh : Shifted F E θ) {a s j} (tw : ∀ t, t ≤ s → Twin F E θ t)
    (c : ∀ t j, t < s → E.reach a t j → Calm F E θ t j) (h : E.reach a s j) (p : (E.op s).parts = true) :
    (F.state s j).entry = (E.state s j).entry := by
  by_cases pl : Plain (E.op s)
  · exact entry_plain (tw s (Nat.le_refl _) j (reach_honest h)) pl p
  obtain ⟨t, rfl, e⟩ := before_parts g p
  rw [entry_spread E e, entry_spread F ((op_eq sh t).trans e), inbox_of_messages sh fun k l => ?_]
  cases hk : E.corrupt k
  · refine calm_message g sh (tw t (by omega)) ?_ (by rw [e]; exact nofun) hk (c t k (by omega) ?_) (by rw [e]; exact nofun) j
    · rw [e]; revert pl p; cases E.op (t + 1) <;> simp [Plain, Op.parts]
    · rcases l with rfl | l
      · exact h.1
      · simpa [hk] using h.2.2.2 k l
  · exact corrupt_message sh hk j

end Faest.Shamir.Tw

namespace Faest.Shamir
open Tw

theorem reachStep : ReachStep := by
  intro n G F E θ C P D a g sh r q c
  have tw (s) (h : s ≤ r) : Twin F E θ s := twinStep n G F E θ C P D g sh s fun t l => q t (by omega)
  have en (s j) (l : s < r) (h : E.reach a s j) := entry_reach g sh (fun t x => tw t (by omega)) (fun t k x => c t k (by omega)) h
  have re : ∀ s i, s ≤ r → (F.reach a s i ↔ E.reach a s i) := by
    intro s
    induction s with
    | zero => intro i _; simp only [Full.reach, Full.Honest, sh.corrupt]
    | succ s ih =>
      intro i l
      have ih := fun j => ih j (by omega)
      simp only [Full.reach, ih, sh.path, sh.corrupt, op_eq sh]
      refine and_congr_right fun hi => and_congr_right fun _ => and_congr_left fun all => ?_
      rw [line_passes g sh (tw s (by omega)) (q s l) (reach_honest hi) fun j hj k => (fun x => ⟨c s j l x, en s j l x⟩) ?_]
      rcases k with rfl | k
      · exact hi
      · simpa [show E.corrupt j = false from hj] using all j k
  refine ⟨re, fun s i l => ?_⟩
  unfold Full.seen
  by_cases hi : E.reach a s i
  · rw [ite_eq_left hi, ite_eq_left ((re s i (by omega)).2 hi), sh.path, sh.corrupt, op_eq sh]
    congr 2
    funext j
    split
    · rename_i h; exact line_message g sh (tw s (by omega)) (q s l) (reach_honest hi) (c s i l hi) (en s i l hi) h.1
    · rfl
  · rw [ite_eq_right hi, ite_eq_right (mt (re s i (by omega)).1 hi)]

end Faest.Shamir
