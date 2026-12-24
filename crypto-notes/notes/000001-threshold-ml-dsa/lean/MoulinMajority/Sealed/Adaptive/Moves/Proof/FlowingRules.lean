import MoulinMajority.Sealed.Adaptive.Moves.Proof.FlowingKeeps
/-! # The steps of the host keep the rules -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
variable {m n : ℕ} {b : Book G} {l : Names G} {W : Gear G} {s : Mid G} {S : Shown G} {K : Keyring G}

def Fine (m : ℕ) (l : Names G) (b : Book G) (z : At G) : Prop := Lawful m (fun _ b' => b' = b) b (tr l z)
theorem Tidy.lawful {P} {p : Low G α} (h : Tidy (Fine m l b) P p) : Lawful m (fun a b' => P a ∧ b' = b) b (p.via (tr l)) := by
  induction p with
  | ret a => exact .ret ⟨h, rfl⟩
  | draw q k ih => exact .draw fun c _ => ih c (h c)
  | ask z k ih => exact h.1.bind fun y _ e => e ▸ ih y (h.2 y)
theorem tr_plain {z : At G} (h : Plain z) : tr l z = get (.cell z) := by
  unfold tr; split
  exacts [h.1.elim, h.1.elim, h.1.elim, h.1.elim, (h.2 trivial).elim, h.1.elim, (h.2 trivial).elim, rfl]
theorem fine_plain (z : At G) (h : Plain z) : Fine m l b z := by rw [Fine, tr_plain h]; exact .ask h fun _ => .ret rfl
theorem mem_bad {F : List (Party G)} {j : Party G} : j ∈ @Setup.corrupt (Bad.of F.toFinset) G ↔ j ∈ F := by
  simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, m, e⟩ => Fin.ext e ▸ List.mem_toFinset.1 m, fun m => ⟨j, List.mem_toFinset.2 m, rfl⟩⟩
theorem Good.seen {c : Part G} (g : Good c S K) {k} (d : Down c.fallen k) : (c.book S K).Out k ∨ (c.book S K).Free k :=
  (Classical.em (k ∈ c.used)).imp (g.out k · d) (⟨·, .inl d⟩)
/-- A key that a fall has shown is the key of a pair with a fallen end. -/
theorem Good.route (g : Good (part s) S K) {y z} (e : s.toChest.route y = some z) : Opened s.vault.fallen z.2 := by
  rcases Option.or_eq_some_iff.1 e with e' | ⟨-, e'⟩ <;> clear e <;> obtain ⟨p, e, rfl⟩ := Option.map_eq_some_iff.1 e'
  · obtain ⟨i, u, v⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some e)
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 v
    exact opened_pair.2 (.inl u)
  · exact g.opened p (List.mem_of_find?_eq_some e)
theorem Good.padded (g : Good (part s) S K) (o rid n') {x : Pr G} (d : Opened s.vault.fallen x) :
    Tidy (Fine m l ((part s).book S K)) (fun _ => True) (s.toChest.late peek o rid x n') := by
  rw [Chest.late]; cases e : s.lates.lookup (o, rid, x, n')
  swap; · trivial
  have d : Opened s.vault.fallen (pairOf x.1 x.2) := opened_pair.2 d
  refine one (.ask (fun R w => ⟨fun u => ?_, .inl d⟩) fun _ => .ret rfl)
  obtain ⟨q, c, v⟩ := List.mem_map.1 (g.out _ u d)
  have := g.late q c _ _ _ _ R v
  rw [w, show (part s).lates.lookup _ = _ from e] at this; cases this
theorem Good.allowed (g : Good (part s) S K) :
    Allowed s (Fine m s.names ((part s).book S K)) fun _ rid p => Opened s.vault.fallen p ∨ s.names.lookup (rid, p) ≠ none where
  plain := fine_plain
  own o rid p n c := by
    have free : ((part s).book S K).Out (.inl (o, rid, p, n)) ∨ ((part s).book S K).Free (.inl (o, rid, p, n)) :=
      c.elim (g.seen (k := .inl (o, rid, p, n))) fun u => .inr ⟨fun w => u (g.first _ _ _ _ w), c⟩
    rw [Chest.ownAt]; split
    · next e => exact one (by rw [Fine, tr, e.2.1]; exact .ask ⟨by rw [e.2.2] at free; exact free, iff_of_true rfl ⟨e.2.1, rfl⟩⟩ fun _ => .ret rfl)
    · next e => exact one (.ask ⟨free, iff_of_false Bool.false_ne_true fun w => e ⟨rfl, w.1, w.2.symm⟩⟩ fun _ => .ret rfl)
  route y z e rid := ⟨.inl (g.route e), fun n => g.padded _ _ _ (by unfold facing; split; exacts [(g.route e).symm, g.route e])⟩
theorem Good.asked (g : Good (part s) S K) : Asked s (Fine m l ((part s).book S K)) where
  seeds z u th := .ask (g.seen (k := .inr (z.i, z.s, th)) (g.draws z u)) fun _ => .ret rfl
  streams y a e := .ask (fun p u w => by have := g.known p u _ w.2; rw [w.1, Part.Known, show (part s).flows.lookup _ = _ from e] at this; cases this) fun _ => .ret rfl
  source y e := .ask (fun p u w => by have := g.known p u _ w.2; rw [w.1, Part.Known, show (part s).wides.lookup _ = _ from e] at this; cases this) fun _ => .ret rfl
  wide y e := .ask (fun p u w => by have := g.keys p u; rw [w, show (part s).wides.find? _ = _ from e] at this; cases this) fun _ => .ret rfl
/-- The book is that of the state, which keeps the facts and has at most n names in use. -/
def Keeps (n : ℕ) (y : β × Mid G) (b : Book G) : Prop := ∃ S K, b = (part y.2).book S K ∧ Good (part y.2) S K ∧ (part y.2).used.length ≤ n
theorem Tidy.keeps {c : Part G} (g : Good c S K) (room : c.used.length ≤ n) {p : Low G (α × Mid G)} (h : Tidy (Fine m l (c.book S K)) (fun y => part y.2 = c) p) :
    Lawful m (Keeps n) (c.book S K) (p.via (tr l)) := h.lawful.mono fun _ _ u => ⟨S, K, u.1 ▸ u.2, u.1 ▸ g, u.1 ▸ room⟩
theorem Lawful.shows {A B : Type} {one : A → Reads G B} {nm : A → Name G} {Q : Name G × Dig → B → Prop} {Q' : Seeded G × Dig → B → Prop} {l : List A}
    (h : ∀ a ∈ l, ∀ S K, Lawful m (fun y b' => ∃ n K', b' = { b with shown := S ++ [(nm a, n)], keys := K ++ K' } ∧ Q (nm a, n) y ∧ ∀ p ∈ K', Q' p y)
      { b with shown := S, keys := K } (one a)) (S K) :
    Lawful m (fun ys b' => ∃ S' K', b' = { b with shown := S ++ S', keys := K ++ K' } ∧ S'.map (·.1) = l.map nm ∧ (∀ p ∈ S', ∃ y ∈ ys, Q p y) ∧ ∀ p ∈ K', ∃ y ∈ ys, Q' p y)
      { b with shown := S, keys := K } (l.mapM one) := by
  induction l generalizing S K with
  | nil => exact .ret ⟨[], [], by rw [List.append_nil, List.append_nil], rfl, nofun, nofun⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a (.head _) S K).bind fun y _ ⟨n, K₁, e, q, q'⟩ => e ▸ (ih (fun a m => h a (.tail _ m)) _ _).bind fun ys _ ⟨S', K', e, u, w, w'⟩ =>
      .ret ⟨(nm a, n) :: S', K₁ ++ K', by rw [e, List.append_assoc, List.append_assoc]; rfl, congrArg (nm a :: ·) u,
        List.forall_mem_cons.2 ⟨⟨y, .head _, q⟩, fun p c => ?_⟩, fun p c => (List.mem_append.1 c).elim (fun c => ⟨y, .head _, q' p c⟩) fun c => ?_⟩
    · obtain ⟨y, c, q⟩ := w p c
      exact ⟨y, .tail _ c, q⟩
    · obtain ⟨y, c, q⟩ := w' p c
      exact ⟨y, .tail _ c, q⟩
theorem tidy_keys (j) : Tidy Plain (∀ z ∈ ·, Opened (s.vault.fallen ++ [j]) z.1.1) (keysOf s j) :=
  Tidy.all fun z m => (tidy_value z).map _ fun _ => mate_end (of_decide_eq_true (List.mem_filter.1 m).2).2
theorem tidy_draws (j) : Tidy Plain (∀ z ∈ ·, z.i = j) (drawsOf s j) := Tidy.all fun _ _ => ⟨⟨trivial, id⟩, fun _ => ⟨⟨trivial, id⟩, fun _ => rfl⟩⟩
theorem tidy_known : Tidy Plain (fun _ => True) (knownOf s) := Tidy.mapM tidy_value _
theorem lays {h : Option (Handle G)} {rid y : Dig} {R j k v w z} : Lays (runName h rid (pairOf j k) R, y) (z, [laid h rid R y j k v, laid h rid R y k j w]) := by
  have both {R' a b} (e : pairOf a b = pairOf j k) (u : rising h R' (pairOf j k) = rising h R (pairOf j k)) :
      ∃ z ∈ [laid h rid R y j k v, laid h rid R y k j w], z.1.1 = (y, nums h R' a b) ∧ z.2.1 = (h, rid, (a, b), marks h R' a b) := by
    obtain ⟨u₁, u₂⟩ := rising_fixes (a := a) (b := b) (e.symm ▸ u)
    rw [u₁, u₂]
    rcases pair_cases e with e | e <;> cases e
    exacts [⟨_, .head _, rfl, rfl⟩, ⟨_, .tail _ (.head _), rfl, rfl⟩]
  refine ⟨?_, fun h' rid' a b R' e => ?_⟩
  · rintro (n | _) w
    · obtain ⟨R', a, b, e, u, rfl⟩ := w
      obtain ⟨z, c, d, -⟩ := both e u
      exact ⟨_, rfl, z, c, d⟩
    · exact w.elim
  · obtain ⟨rfl, rfl, e₁, e₂⟩ : h = h' ∧ rid = rid' ∧ pairOf j k = pairOf a b ∧ rising h R (pairOf j k) = rising h' R' (pairOf a b) := by simpa only [Sum.inl.injEq, Prod.mk.injEq] using e
    obtain ⟨z, c, -, d⟩ := both (R' := R') e₁.symm (by rw [e₂, e₁])
    exact ⟨z, c, d⟩
theorem lawful_fall (g : Good (part s) S K) (room : (part s).used.length ≤ n) (le : n ≤ m) (j) : Lawful m (Keeps n) ((part s).book S K) (skeleton W (.fall j) s) := by
  rw [skeleton]; split
  · exact .ret ⟨S, K, rfl, g, room⟩
  let b := Part.book { part s with fallen := s.vault.fallen ++ [j] } S K
  refine .move (b' := b) (moves_of (fun _ => id) (fun _ => .inl) (fun k => Or.imp_left down_mono) (fun _ => .inl rfl) fun _ => .inl rfl) ?_
  refine (Lawful.shows (b := b) (nm := Entry.name s.toChest.role j) (Q := Lays) (Q' := fun _ _ => False) (fun x c S K => ?_) S K).bind
    fun f _ ⟨S₁, K₁, e, e₁, f₁, k₁⟩ => e ▸ (Lawful.shows (b := b) (nm := fun x => .inr (j, x.2)) (Q := fun q y => y.1 = q.2 ∧ ∃ k, q.1 = .inr k) (Q' := fun q y => y.2.1 = q.2)
      (fun x c S K => ?_) (S ++ S₁) (K ++ K₁)).bind fun w _ ⟨S₂, K₂, e, e₂, f₂, k₂⟩ => e ▸ ((tidy_keys j).mono fine_plain fun _ => id).lawful.bind fun k _ ⟨hk, e⟩ =>
        e ▸ ((tidy_draws j).mono fine_plain fun _ => id).lawful.bind fun l _ ⟨hl, e⟩ => e ▸ (tidy_known.mono fine_plain fun _ => id).lawful.bind fun _ _ ⟨_, e⟩ =>
          .ret ⟨_, _, e, (List.append_assoc K K₁ K₂).symm ▸ g.fell hk hl e₁ e₂ f₁ f₂ fun q c => (List.mem_append.1 c).elim (fun c => let ⟨_, _, u⟩ := k₁ q c; u.elim) (k₂ q), room⟩
  · obtain ⟨u, v⟩ := g.entry c
    have r := room.trans le
    have o := (g.pairs _ _ _ _ u).2
    refine .ask ⟨⟨u, r⟩, fun h rid p n e => ?_⟩ fun y => .ask ⟨⟨u, r⟩, v, o⟩ fun _ => .ask (by rw [Book.Allows, pair_swap x.2.1 j]; exact ⟨⟨u, r⟩, v, o⟩) fun _ =>
      .ret ⟨y, [], by rw [List.append_nil]; rfl, lays, nofun⟩
    exact fun w => nomatch (g.first h rid p n (e ▸ u)).symm.trans w
  · obtain ⟨c', e⟩ := List.mem_filter.1 c
    cases of_decide_eq_true e
    have u : .inr (x.1, x.2) ∈ (part s).used ∧ (part s).used.length ≤ m := ⟨used_inr.2 c', room.trans le⟩
    exact .ask ⟨u, nofun⟩ fun y => .ask u fun k => .ask u fun _ => .ret ⟨y, [(_, k)], rfl, ⟨rfl, _, rfl⟩, fun _ c => by cases List.mem_singleton.1 c; rfl⟩
/-- The calls that may bring a name into use. -/
def costly : Svc G → Bool | .wish _ (.flow ..) | .wish _ (.wide ..) => true | _ => false
theorem skeleton_calm {x : Svc G} (c : Calm x) : skeleton W x s = (mid W true true false x s).via (tr s.names) := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _ | _⟩
  all_goals first | rfl | exact False.elim c | skip
  cases x <;> first | rfl | exact c.elim
theorem lawful_flow (g : Good (part s) S K) (room : (part s).used.length + 1 ≤ n) (le : n ≤ m) (i j h rid out R) :
    Lawful m (Keeps n) ((part s).book S K) (skeleton W (.wish i (.flow j h rid out R)) s) := by
  obtain ⟨g₁, m₁⟩ := g.note (rid, true)
  obtain ⟨nm, e, hn⟩ := part_enter W (s.note rid true) i j h
  have e : part (s.entered W i j h rid R) = { part s with kinds := (rid, true) :: s.kinds, named := s.named ++ nm, roles := (rid, R) :: s.roles } :=
    congrArg (fun c : Part G => { c with roles := (rid, R) :: c.roles }) e
  have f₂ : (s.entered W i j h rid R).vault.fallen = s.vault.fallen := congrArg Part.fallen e
  have cast (c : ¬ s.Barred rid R) := (g₁.enter hn).cast (rid := rid) (R := R) fun y m e => by_contra fun u => c (.inr ⟨y, m, e, u⟩)
  rw [skeleton]; split
  · next c =>
    obtain ⟨⟨g₂, m₂⟩, l₂, r₂⟩ := cast c.2.1
    replace g₂ : Good (part (s.entered W i j h rid R)) S K := e ▸ g₂
    replace m₂ : Turns ((part (s.note rid true)).book S K) ((part (s.entered W i j h rid R)).book S K) := e ▸ m₂
    replace l₂ : (part (s.entered W i j h rid R)).used = (part s).used := e ▸ l₂
    replace r₂ : (part (s.entered W i j h rid R)).roles.lookup rid = some R := e ▸ r₂
    have r₃ : (part (s.entered W i j h rid R)).role rid = R := congrArg (·.getD ∅) r₂
    have k₂ : (part (s.entered W i j h rid R)).kinds = (rid, true) :: s.kinds := rfl
    have w : runName h rid (pairOf i j) ((part (s.entered W i j h rid R)).role rid) ∈ (part (s.entered W i j h rid R)).used ∨
        ¬ Opened (part (s.entered W i j h rid R)).fallen (pairOf i j) :=
      c.2.2.symm.imp (fun u => used_inl.2 ⟨u.1.imp_left lookup_mem, rfl⟩) fun u o => (opened_pair.1 (f₂ ▸ o)).elim c.1 u
    have u : (rid, true) ∈ (part (s.entered W i j h rid R)).kinds := k₂ ▸ .head _
    have v : (rid, false) ∉ (part (s.entered W i j h rid R)).kinds := k₂ ▸ fun w => (List.mem_cons.1 w).elim nofun fun w => c.2.1 (.inl w)
    generalize s.entered W i j h rid R = t at *
    refine .move m₁ (.move m₂ ?_)
    dsimp only [Chest.judge]
    by_cases a : t.truth.lookup (rid, pairOf i j) = some h ∨ t.truth.lookup (rid, pairOf i j) = none ∧ (rid, pairOf i j, h) ∉ t.offs ∧ t.toChest.Hint i j h rid
    · rw [if_pos a]
      obtain ⟨⟨g₃, m₃⟩, e₃⟩ := g₂.sure u v w ⟨pair_le i j, r₃.symm ▸ r₂⟩ (a.imp_right fun a => ⟨a.1, a.2.1⟩)
      have r : (Part.used { part t with truth := t.truth ++ [((rid, pairOf i j), h)] }).length ≤ n := by
        rw [← l₂] at room; simp only [Part.used, part, List.length_append, List.length_map, List.length_singleton] at room ⊢; omega
      exact .move m₃ (.ask (by
        rw [Book.Allows, pair_out]; exact ⟨⟨used_inl.2 ⟨.inl (lookup_mem e₃), congrArg (rising h · _) r₃.symm⟩, r.trans le⟩, iff_of_true rfl e₃, r₂⟩) fun _ => .ret ⟨S, K, rfl, g₃, r⟩)
    · rw [if_neg a]
      obtain ⟨g₃, m₃⟩ := g₂.off u v w ⟨pair_le i j, r₃.symm ▸ r₂⟩ fun e => a (.inl e)
      have r : (Part.used { part t with offs := (rid, pairOf i j, h) :: t.offs }).length ≤ n := by
        rw [← l₂] at room; simp only [Part.used, part, List.length_append, List.length_map, List.length_cons] at room ⊢; omega
      exact .move m₃ (.ask (by
        rw [Book.Allows, pair_out]; exact ⟨⟨used_inl.2 ⟨.inr (.head _), congrArg (rising h · _) r₃.symm⟩, r.trans le⟩, iff_of_false Bool.false_ne_true fun e => a (.inl e), r₂⟩)
        fun _ => .ret ⟨S, K, rfl, g₃, r⟩)
  next c =>
  simp only [mid, Mid.wish]
  split
  · exact .ret ⟨S, K, rfl, g, (Nat.le_succ _).trans room⟩
  next r =>
  split
  · obtain ⟨nm, e, hn⟩ := part_enter W s i j h
    exact .ret ⟨S, K, by rw [e]; rfl, e ▸ g.enter hn, by rw [e]; exact (Nat.le_succ _).trans room⟩
  next x =>
  have x : ¬ s.Barred rid R := fun u => x ⟨trivial, u⟩
  have d : j ∈ s.vault.fallen ∧ ¬ (s.entered W i j h rid R).toChest.Noted i j h rid := by
    have := fun w => c ⟨fun u => r (.inl u), x, w⟩
    tauto
  obtain ⟨⟨g₂, m₂⟩, l₂, -⟩ := cast x
  replace g₂ : Good (part (s.entered W i j h rid R)) S K := e ▸ g₂
  replace m₂ : Turns ((part (s.note rid true)).book S K) ((part (s.entered W i j h rid R)).book S K) := e ▸ m₂
  replace l₂ : (part (s.entered W i j h rid R)).used = (part s).used := e ▸ l₂
  rw [if_neg fun w => w.2.elim (· (mem_bad.2 d.1)) d.2]
  have a := g₂.allowed (m := m)
  have o : j ∈ (s.entered W i j h rid R).vault.fallen := f₂.symm ▸ d.1
  refine .move m₁ (.move m₂ (Tidy.keeps (l := s.names) g₂ (by rw [l₂]; omega) ?_))
  rw [show s.names = (s.entered W i j h rid R).names from (congrArg Part.names e).symm]
  refine (a.using i j h R _ fun _ _ w => ?_).bind fun y _ => ?_
  · cases w; exact .inl (opened_pair.2 (.inr o))
  · rw [answer_eq]
    exact (a.pub g₂.asked _).bind fun _ _ => (a.padded i j h R rid _ (g₂.padded _ _ _ (by cases out; exacts [.inl o, .inr o]))).bind fun _ _ => rfl
theorem lawful_step (g : Good (part s) S K) (x : Svc G) (room : (part s).used.length + (costly x).toNat ≤ n) (le : n ≤ m) :
    Lawful m (Keeps n) ((part s).book S K) (skeleton W x s) := by
  have room' : (part s).used.length ≤ n := (Nat.le_add_right ..).trans room
  by_cases c : Calm x
  · rw [skeleton_calm c]; exact Tidy.keeps g room' (g.allowed.calm c fun _ => g.asked)
  rcases x with _ | _ | _ | _ | _ | j | ⟨i, ⟨κ, x⟩ | _ | _ | _ | ⟨u, th⟩ | _⟩
  all_goals first | exact (c trivial).elim | skip
  · exact lawful_fall g room' le j
  · cases x with
    | seeds u th =>
      simp only [skeleton, mid, Mid.wish, Mid.want]
      split_ifs with r x
      · exact .ret ⟨S, K, rfl, g, room'⟩
      · exact .ret ⟨S, K, rfl, g, room'⟩
      obtain ⟨g₁, m₁⟩ := g.note (th, false)
      exact .move m₁ (.ask (a := .seeds (i, u, th)) (.inr ⟨fun w => x ⟨trivial, g.kinds _ w⟩, .inr (.head _)⟩) fun _ => .ret ⟨S, K, rfl, g₁, room'⟩)
    | runKey j rid =>
      simp only [skeleton, mid, Mid.wish, Mid.want, Mid.listed]
      by_cases r : Refused s.vault i (.old κ (.runKey j rid))
      · rw [if_pos r]; exact .ret ⟨S, K, rfl, g, room'⟩
      by_cases x : s.Crossed rid false ∨ κ.new ≠ ∅
      · rw [if_neg r, if_pos (show True ∧ _ from ⟨trivial, x⟩)]; exact .ret ⟨S, K, rfl, g, room'⟩
      rw [if_neg r, if_neg fun w : True ∧ _ => x w.2]
      obtain ⟨g₁, m₁⟩ := g.note (rid, false)
      refine .move m₁ ?_
      split
      · next d =>
        have g₁ : Good (part (s.note rid false)) S K := g₁
        exact Tidy.keeps g₁ room' ((g₁.allowed.using i j _ _ (.run rid _) fun _ _ w => by cases w; exact .inl (opened_pair.2 (.inr (mem_bad.1 d)))).map _ fun _ => rfl)
      · next d =>
        obtain ⟨g₂, m₂⟩ := g₁.name (rid := rid) (p := pairOf i j) (h := κ j) (.head _) (fun w => (List.mem_cons.1 w).elim nofun fun w => x (.inl w))
          fun o => (opened_pair.1 o).elim (fun u => r (.inl u)) fun u => d (mem_bad.2 u)
        have g₂ : Good (part { s.note rid false with names := s.names ++ [((rid, pairOf i j), κ j)] }) S K := g₂
        exact .move m₂ (Tidy.keeps g₂ room' ((g₂.allowed.using i j _ _ (.run rid _) fun _ _ w => by
          cases w; exact .inr (Option.isSome_iff_ne_none.1 (lookup_some (List.mem_append_right _ (.head _))))).map _ fun _ => rfl))
    | _ => exact (c trivial).elim
  · exact lawful_flow g room le ..
  · rw [skeleton]; split
    · exact .ret ⟨S, K, rfl, g, room'⟩
    next r =>
    obtain ⟨g₁, m₁⟩ := g.note (th, true)
    obtain ⟨g₂, m₂⟩ := g₁.ask (k := (i, u, th)) (.head _) (fun w => (List.mem_cons.1 w).elim nofun fun w => r (.inr w)) fun w => r (.inl (.inl w))
    have r : (Part.used { part s with kinds := (th, true) :: s.kinds, asked := (i, u, th) :: s.asked }).length ≤ n := by
      simp only [Part.used, part, List.length_append, List.length_map, List.length_cons, costly, Bool.toNat_true] at room ⊢; omega
    exact .move m₁ (.move m₂ (.ask ⟨used_inr.2 (.head _), r.trans le⟩ fun _ => .ret ⟨S, K, rfl, g₂, r⟩))
theorem lawful_run {fin : Bool → Mid G → Bool} (p : Served G Bool) : ∀ k s S K, Law.Calls costly p k → Good (part s) S K → (part s).used.length + k ≤ m →
    Lawful m (fun _ _ => True) ((part s).book S K) (p.serve (skeleton W) s >>= fun r => pure (fin r.1 r.2)) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ _ => .ret trivial
  | draw q k ih => exact fun n s S K c g r => .draw fun b u => ih b n s S K (c b u) g r
  | ask x k ih =>
    intro n s S K c g r
    have := c.1
    show Lawful _ _ _ ((skeleton W x s >>= _) >>= _)
    rw [LawfulMonad.bind_assoc]
    exact (lawful_step g x le_rfl (by omega)).bind fun y _ ⟨S', K', e, g', r'⟩ => e ▸ ih y.1 _ y.2 S' K' (c.2 y.1) g' (by omega)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Flow
