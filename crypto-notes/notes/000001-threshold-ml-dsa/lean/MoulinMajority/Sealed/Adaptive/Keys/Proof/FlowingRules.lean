import MoulinMajority.Sealed.Adaptive.Keys.Proof.FlowingKeeps
/-! # The steps of the host keep the rules -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Flow
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions (pairOf)
open MoulinMajority.Adaptive.Sealed.Many (runOut runOut_ask low lowLaw)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
variable {m n : ℕ} {b : Book G} {l : Names G} {W : Gear G} {s : Mid G} {S : Shown G}

def Fine (m : ℕ) (l : Names G) (b : Book G) (z : At G) : Prop := Lawful m (fun _ b' => b' = b) b (tr l z)
theorem Tidy.lawful {P} {p : Low G α} (h : Tidy (Fine m l b) P p) : Lawful m (fun a b' => P a ∧ b' = b) b (p.via (tr l)) := by
  induction p with
  | ret a => exact .ret ⟨h, rfl⟩
  | draw q k ih => exact .draw fun c _ => ih c (h c)
  | ask z k ih => exact h.1.bind fun y _ e => e ▸ ih y (h.2 y)
theorem tr_plain {z : At G} (h : Plain z) : tr l z = get (.cell z) := by
  rcases z with (c | c) | z
  · cases c with
    | base x => cases x <;> first | rfl | exact h.elim
    | _ => first | rfl | exact h.elim
  · cases c with
    | base x => cases x <;> first | rfl | exact h.elim
    | _ => first | rfl | exact h.elim
  · rfl
theorem fine_plain (z : At G) (h : Plain z) : Fine m l b z := by rw [Fine, tr_plain h]; exact .ask h fun _ => .ret rfl
theorem mem_bad {F : List (Party G)} {j : Party G} : j ∈ @Setup.corrupt (Bad.of F.toFinset) G ↔ j ∈ F := by
  simp only [Setup.corrupt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, m, e⟩ => Fin.ext e ▸ List.mem_toFinset.1 m, fun m => ⟨j, List.mem_toFinset.2 m, rfl⟩⟩
theorem Good.seen {c : Part G} (g : Good c S) {k} (d : Down c.fallen k) : (c.book S).Out k ∨ (c.book S).Free k :=
  (Classical.em (k ∈ c.used)).imp (g.out k · d) (⟨·, .inl d⟩)
theorem Good.allowed (g : Good (part s) S) : Allowed s (Fine m s.names ((part s).book S)) fun o rid p => (part s).closed (.inl (o, rid, p)) where
  plain := fine_plain
  own o rid p c := by
    have free : ((part s).book S).Out (.inl (o, rid, p)) ∨ ((part s).book S).Free (.inl (o, rid, p)) :=
      c.elim g.seen fun u => .inr ⟨fun w => u (g.first _ _ w), c⟩
    rw [Chest.own]; split
    · next e => exact one (by rw [Fine, tr, e.2]; exact .ask ⟨free, iff_of_true rfl e.2⟩ fun _ => .ret rfl)
    · next e => exact one (.ask ⟨free, iff_of_false Bool.false_ne_true fun w => e ⟨rfl, w⟩⟩ fun _ => .ret rfl)
  down _ _ _ := .inl
  opened z u _ := .inl (g.opened z u)
theorem Good.asked (g : Good (part s) S) : Asked s (Fine m l ((part s).book S)) where
  seeds z u th := .ask (g.seen (k := .inr (z.i, z.s, th)) (g.draws z u)) fun _ => .ret rfl
  streams y a b e := .ask (fun p u w => by have := g.known p u _ w.2; rw [w.1, Part.Known, show (part s).flows.lookup _ = _ from e] at this; cases this) fun _ => .ret rfl
  wide y e := .ask (fun p u w => by have := g.known p u _ w.2; rw [w.1, Part.Known, show (part s).wides.lookup _ = _ from e] at this; cases this) fun _ => .ret rfl
/-- The book is that of the state, which keeps the facts and has at most n names in use. -/
def Keeps (n : ℕ) (y : β × Mid G) (b : Book G) : Prop := ∃ S, b = (part y.2).book S ∧ Good (part y.2) S ∧ (part y.2).used.length ≤ n
theorem Tidy.keeps {c : Part G} (g : Good c S) (room : c.used.length ≤ n) {p : Low G (α × Mid G)} (h : Tidy (Fine m l (c.book S)) (fun y => part y.2 = c) p) :
    Lawful m (Keeps n) (c.book S) (p.via (tr l)) := h.lawful.mono fun _ _ u => ⟨S, u.1 ▸ u.2, u.1 ▸ g, u.1 ▸ room⟩
theorem Lawful.shows {A B : Type} {one : A → Reads G B} {nm : A → Name G} {Q : Name G × Dig → B → Prop} {l : List A}
    (h : ∀ a ∈ l, ∀ S, Lawful m (fun y b' => ∃ n, b' = { b with shown := S ++ [(nm a, n)] } ∧ Q (nm a, n) y) { b with shown := S } (one a)) (S) :
    Lawful m (fun ys b' => ∃ S', b' = { b with shown := S ++ S' } ∧ S'.map (·.1) = l.map nm ∧ ∀ p ∈ S', ∃ y ∈ ys, Q p y) { b with shown := S } (l.mapM one) := by
  induction l generalizing S with
  | nil => exact .ret ⟨[], by rw [List.append_nil], rfl, nofun⟩
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (h a (.head _) S).bind fun y _ ⟨n, e, q⟩ => e ▸ (ih (fun a m => h a (.tail _ m)) _).bind fun ys _ ⟨S', e, u, w⟩ =>
      .ret ⟨(nm a, n) :: S', by rw [e, List.append_assoc]; rfl, congrArg (nm a :: ·) u, List.forall_mem_cons.2 ⟨⟨y, .head _, q⟩, fun p c => ?_⟩⟩
    obtain ⟨y, c, q⟩ := w p c
    exact ⟨y, .tail _ c, q⟩
theorem tidy_keys (j) : Tidy Plain (∀ z ∈ ·, Opened (s.vault.fallen ++ [j]) z.1.1) (keysOf s j) :=
  Tidy.all fun z m => (tidy_value z).map _ fun _ => mate_end (of_decide_eq_true (List.mem_filter.1 m).2).2
theorem tidy_draws (j) : Tidy Plain (∀ z ∈ ·, z.i = j) (drawsOf s j) := Tidy.all fun _ _ => ⟨trivial, fun _ => ⟨trivial, fun _ => rfl⟩⟩
theorem lawful_fall (g : Good (part s) S) (room : (part s).used.length ≤ n) (le : n ≤ m) (j) : Lawful m (Keeps n) ((part s).book S) (skeleton W (.fall j) s) := by
  rw [skeleton]; split
  · exact .ret ⟨S, rfl, g, room⟩
  let b := Part.book { part s with fallen := s.vault.fallen ++ [j] } S
  refine .move (b' := b) (moves_of (fun _ => id) (fun _ => .inl) (fun k => Or.imp_left down_mono) (fun _ => .inl rfl) fun _ => .inl rfl) ?_
  refine (Lawful.shows (b := b) (nm := Entry.name j) (Q := fun q y => ∀ x, fits q.1 x → ∃ a v, x = .inl a ∧ ((q.2, a), v) ∈ y.2) (fun x c S => ?_) S).bind
    fun f _ ⟨S₁, e, e₁, f₁⟩ => e ▸ (Lawful.shows (b := b) (nm := fun x => .inr (j, x.2)) (Q := fun q y => y.1 = q.2 ∧ ∀ x, fits q.1 x → x = .inr ())
      (fun x c S => ?_) (S ++ S₁)).bind fun w _ ⟨S₂, e, e₂, f₂⟩ => e ▸ ((tidy_keys j).mono fine_plain fun _ => id).lawful.bind fun k _ ⟨hk, e⟩ =>
        e ▸ ((tidy_draws j).mono fine_plain fun _ => id).lawful.bind fun l _ ⟨hl, e⟩ => .ret ⟨_, e, g.fell hk hl e₁ e₂ f₁ f₂, room⟩
  · obtain ⟨u, v⟩ := g.entry c
    have r := room.trans le
    refine .ask ⟨⟨u, r⟩, fun h x e => ?_⟩ fun y => .ask ⟨⟨u, r⟩, v⟩ fun _ => .ask (by rw [Book.Allows, pair_swap x.2.1 j]; exact ⟨⟨u, r⟩, v⟩) fun _ => .ret ⟨y, rfl, ?_⟩
    · exact fun w => nomatch (g.first h x (e ▸ u)).symm.trans w
    · rintro (⟨a, c⟩ | _) w
      exacts [(pair_cases w).elim (fun e => by cases e; exact ⟨_, _, rfl, .head _⟩) fun e => by cases e; exact ⟨_, _, rfl, .tail _ (.head _)⟩, w.elim]
  · obtain ⟨c', e⟩ := List.mem_filter.1 c
    cases of_decide_eq_true e
    have u : .inr (x.1, x.2) ∈ (part s).used ∧ (part s).used.length ≤ m := ⟨used_inr.2 c', room.trans le⟩
    exact .ask ⟨u, nofun⟩ fun y => .ask u fun _ => .ret ⟨y, rfl, rfl, by rintro (_ | _) w; exacts [w.elim, rfl]⟩
/-- The calls that may bring a name into use. -/
def costly : Svc G → Bool | .wish _ (.flow ..) | .wish _ (.wide ..) => true | _ => false
theorem skeleton_calm {x : Svc G} (c : Calm x) : skeleton W x s = (mid W true true false x s).via (tr s.names) := by
  rcases x with _ | _ | _ | _ | _ | _ | ⟨i, ⟨κ, x⟩ | _ | _ | _ | _⟩
  all_goals first | rfl | exact False.elim c | skip
  cases x <;> first | rfl | exact c.elim
theorem lawful_flow (g : Good (part s) S) (room : (part s).used.length + 1 ≤ n) (le : n ≤ m) (i j h rid out) :
    Lawful m (Keeps n) ((part s).book S) (skeleton W (.wish i (.flow j h rid out)) s) := by
  obtain ⟨g₁, m₁⟩ := g.note (rid, true)
  obtain ⟨nm, e, hn⟩ := part_enter W (s.note rid true) i j h
  have e : part (s.entered W i j h rid) = _ := e
  have g₂ : Good (part (s.entered W i j h rid)) S := e ▸ g₁.enter hn
  have m₂ : Moves ((part s).book S) ((part (s.entered W i j h rid)).book S) := e ▸ m₁
  have l₂ : (part (s.entered W i j h rid)).used = (part s).used := by rw [e]; rfl
  have f₂ : (s.entered W i j h rid).vault.fallen = s.vault.fallen := congrArg Part.fallen e
  rw [skeleton]; split
  · next c =>
    have k₂ : (part (s.entered W i j h rid)).kinds = (rid, true) :: s.kinds := rfl
    have w : .inl (h, rid, pairOf i j) ∈ (part (s.entered W i j h rid)).used ∨ ¬ Opened (part (s.entered W i j h rid)).fallen (pairOf i j) :=
      c.2.2.symm.imp (fun u => used_inl.2 (u.1.imp_left lookup_mem)) fun u o => (opened_pair.1 (f₂ ▸ o)).elim c.1 u
    have u : (rid, true) ∈ (part (s.entered W i j h rid)).kinds := k₂ ▸ .head _
    have v : (rid, false) ∉ (part (s.entered W i j h rid)).kinds := k₂ ▸ fun w => (List.mem_cons.1 w).elim nofun c.2.1
    generalize s.entered W i j h rid = t at *
    refine .move m₂ ?_
    dsimp only [Chest.judge]
    by_cases a : t.truth.lookup (rid, pairOf i j) = some h ∨ t.truth.lookup (rid, pairOf i j) = none ∧ (rid, pairOf i j, h) ∉ t.offs ∧ t.toChest.Hint i j h rid
    · rw [if_pos a]
      obtain ⟨⟨g₃, m₃⟩, e₃⟩ := g₂.sure u v w (pair_le i j) (a.imp_right fun a => ⟨a.1, a.2.1⟩)
      have r : (Part.used { part t with truth := t.truth ++ [((rid, pairOf i j), h)] }).length ≤ n := by
        rw [← l₂] at room; simp only [Part.used, part, List.length_append, List.length_map, List.length_singleton] at room ⊢; omega
      exact .move m₃ (.ask (by rw [Book.Allows, pair_out]; exact ⟨⟨used_inl.2 (.inl (lookup_mem e₃)), r.trans le⟩, iff_of_true rfl e₃⟩) fun _ => .ret ⟨S, rfl, g₃, r⟩)
    · rw [if_neg a]
      obtain ⟨g₃, m₃⟩ := g₂.off u v w (pair_le i j) fun e => a (.inl e)
      have r : (Part.used { part t with offs := (rid, pairOf i j, h) :: t.offs }).length ≤ n := by
        rw [← l₂] at room; simp only [Part.used, part, List.length_append, List.length_map, List.length_cons] at room ⊢; omega
      exact .move m₃ (.ask (by rw [Book.Allows, pair_out]; exact ⟨⟨used_inl.2 (.inr (.head _)), r.trans le⟩, iff_of_false Bool.false_ne_true fun e => a (.inl e)⟩)
        fun _ => .ret ⟨S, rfl, g₃, r⟩)
  next c =>
  simp only [mid, Mid.wish]
  split
  · exact .ret ⟨S, rfl, g, (Nat.le_succ _).trans room⟩
  next r =>
  split
  · obtain ⟨nm, e, hn⟩ := part_enter W s i j h
    exact .ret ⟨S, by rw [e]; rfl, e ▸ g.enter hn, by rw [e]; exact (Nat.le_succ _).trans room⟩
  next x =>
  have d : j ∈ s.vault.fallen ∧ ¬ (s.entered W i j h rid).toChest.Noted i j h rid := by
    have := fun w => c ⟨fun u => r (.inl u), fun u => x ⟨trivial, u⟩, w⟩
    tauto
  rw [if_neg fun w => w.2.elim (· (mem_bad.2 d.1)) d.2]
  have a := g₂.allowed (m := m)
  refine .move m₂ (Tidy.keeps (l := s.names) g₂ (by rw [l₂]; omega) ?_)
  rw [show s.names = (s.entered W i j h rid).names from (congrArg Part.names e).symm]
  refine (a.using i j h _ fun _ _ w => ?_).bind fun y _ => ?_
  · cases w; exact .inl (opened_pair.2 (.inr (f₂.symm ▸ d.1 : j ∈ (s.entered W i j h rid).vault.fallen)))
  · rw [answer_eq]; exact (a.pub g₂.asked _).bind fun _ _ => rfl
theorem lawful_step (g : Good (part s) S) (x : Svc G) (room : (part s).used.length + (costly x).toNat ≤ n) (le : n ≤ m) :
    Lawful m (Keeps n) ((part s).book S) (skeleton W x s) := by
  have room' : (part s).used.length ≤ n := (Nat.le_add_right ..).trans room
  by_cases c : Calm x
  · rw [skeleton_calm c]; exact Tidy.keeps g room' (g.allowed.calm c fun _ => g.asked)
  rcases x with _ | _ | _ | _ | _ | j | ⟨i, ⟨κ, x⟩ | _ | _ | _ | ⟨u, th⟩⟩
  all_goals first | exact (c trivial).elim | skip
  · exact lawful_fall g room' le j
  · cases x with
    | seeds u th =>
      simp only [skeleton, mid, Mid.wish, Mid.want]
      split_ifs with r x
      · exact .ret ⟨S, rfl, g, room'⟩
      · exact .ret ⟨S, rfl, g, room'⟩
      obtain ⟨g₁, m₁⟩ := g.note (th, false)
      exact .move m₁ (.ask (a := .seeds (i, u, th)) (.inr ⟨fun w => x ⟨trivial, g.kinds _ w⟩, .inr (.head _)⟩) fun _ => .ret ⟨S, rfl, g₁, room'⟩)
    | runKey j rid =>
      simp only [skeleton, mid, Mid.wish, Mid.want, Mid.listed]
      by_cases r : Refused s.vault i (.old κ (.runKey j rid))
      · rw [if_pos r]; exact .ret ⟨S, rfl, g, room'⟩
      by_cases x : s.Crossed rid false
      · rw [if_neg r, if_pos (show True ∧ _ from ⟨trivial, x⟩)]; exact .ret ⟨S, rfl, g, room'⟩
      rw [if_neg r, if_neg fun w : True ∧ _ => x w.2]
      obtain ⟨g₁, m₁⟩ := g.note (rid, false)
      refine .move m₁ ?_
      split
      · next d =>
        have g₁ : Good (part (s.note rid false)) S := g₁
        exact Tidy.keeps g₁ room' ((g₁.allowed.using i j _ (.run rid _) fun _ _ w => by cases w; exact .inl (opened_pair.2 (.inr (mem_bad.1 d)))).map _ fun _ => rfl)
      · next d =>
        obtain ⟨g₂, m₂⟩ := g₁.name (rid := rid) (p := pairOf i j) (h := κ j) (.head _) (fun w => (List.mem_cons.1 w).elim nofun x)
          fun o => (opened_pair.1 o).elim (fun u => r (.inl u)) fun u => d (mem_bad.2 u)
        have g₂ : Good (part { s.note rid false with names := s.names ++ [((rid, pairOf i j), κ j)] }) S := g₂
        exact .move m₂ (Tidy.keeps g₂ room' ((g₂.allowed.using i j _ (.run rid _) fun _ _ w => by
          cases w; exact .inr (MoulinMajority.Sealed.Keys.Flow.lookup_some _ _ _)).map _ fun _ => rfl))
    | _ => exact (c trivial).elim
  · exact lawful_flow g room le ..
  · rw [skeleton]; split
    · exact .ret ⟨S, rfl, g, room'⟩
    next r =>
    obtain ⟨g₁, m₁⟩ := g.note (th, true)
    obtain ⟨g₂, m₂⟩ := g₁.ask (k := (i, u, th)) (.head _) (fun w => (List.mem_cons.1 w).elim nofun fun w => r (.inr w)) fun w => r (.inl (.inl w))
    have r : (Part.used { part s with kinds := (th, true) :: s.kinds, asked := (i, u, th) :: s.asked }).length ≤ n := by
      simp only [Part.used, part, List.length_append, List.length_map, List.length_cons, costly, Bool.toNat_true] at room ⊢; omega
    exact .move m₁ (.move m₂ (.ask ⟨used_inr.2 (.head _), r.trans le⟩ fun _ => .ret ⟨S, rfl, g₂, r⟩))
theorem lawful_run {fin : Bool → Mid G → Bool} (p : Served G Bool) : ∀ k s S, Law.Calls costly p k → Good (part s) S → (part s).used.length + k ≤ m →
    Lawful m (fun _ _ => True) ((part s).book S) (p.serve (skeleton W) s >>= fun r => pure (fin r.1 r.2)) := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ => .ret trivial
  | draw q k ih => exact fun n s S c g r => .draw fun b u => ih b n s S (c b u) g r
  | ask x k ih =>
    intro n s S c g r
    have := c.1
    show Lawful _ _ _ ((skeleton W x s >>= _) >>= _)
    rw [LawfulMonad.bind_assoc]
    exact (lawful_step g x le_rfl (by omega)).bind fun y _ ⟨S', e, g', r'⟩ => e ▸ ih y.1 _ y.2 S' (c.2 y.1) g' (by omega)
end MoulinMajority.Adaptive.Sealed.Keys.Flow
