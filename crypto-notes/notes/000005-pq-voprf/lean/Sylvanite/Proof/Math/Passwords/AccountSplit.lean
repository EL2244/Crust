import Sylvanite.Spec.Passwords.AccountClaims
import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.Ind
import Sylvanite.Proof.Math.Passwords.ToolsRun
/-! How far accounts can be driven apart. -/
namespace Sylvanite.Pw.Account
open Final Final.Model Ind Harden Web
variable {Leak K St SK : Type} {M : Model Bytes H} (shape : Bytes → Option Shape)

theorem all_sim_keep {Q Q' R R' α σ} {c : Comp Q R α} {P} (h : c.All P) (k : ∀ q, σ → Comp Q' R' (R q × σ)) (s) :
    (c.sim k s).All fun o => P o.1 := by
  induction h generalizing s with
  | pure a h => exact .pure _ h
  | query q _ _ ih => exact (Comp.All.triv (k q s)).bind fun o _ => ih _ _
  | sample p _ _ ih => exact .sample p _ fun b e => ih b e s

def Low' (s : ℕ) : Entry → Prop
  | .pass v .. | .store v => v ≤ s
  | _ => True

structure Below (N : ℕ) (n : Notes) : Prop where
  era : ∀ x ∈ n.era, x < N
  unknown : ∀ x ∈ n.unknown, x < N
  base : n.next ≠ none → n.base < N
  bases : ∀ x ∈ n.bases, x.1 < N
  record : ∀ x ∈ n.record, x.1 < N ∧ x.2 < N

theorem below {N} {l : List (ℕ × Entry)} (h : ∀ e ∈ l, e.1 < N ∧ Low' e.1 e.2) :
    Below N (l.foldr (fun e n => n.add e) {}) := by
  induction l with
  | nil => exact ⟨nofun, nofun, nofun, nofun, nofun⟩
  | cons e l ih =>
    have b := ih fun e g => h e (.tail _ g)
    obtain ⟨x, y⟩ := h e (.head _)
    rw [List.foldr_cons]
    generalize l.foldr _ _ = n at b
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := b
    rcases e with ⟨s, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp only [Notes.add, Low'] at x y ⊢
    case renewed =>
      split_ifs
      · exact ⟨b₁, b₂, b₃, b₄, b₅⟩
      refine ⟨b₁, b₂, nofun, List.forall_mem_cons.2 ⟨?_, b₄⟩, b₅⟩
      cases e : n.era
      exacts [x, b₁ _ e]
    case era => exact ⟨by rintro _ ⟨⟩; exact x, b₂, b₃, b₄, b₅⟩
    case unknown => exact ⟨b₁, by rintro _ ⟨⟩; exact x, b₃, b₄, b₅⟩
    case pass => exact ⟨nofun, b₂, fun _ => y.trans_lt x, b₄, b₅⟩
    case store => exact ⟨b₁, b₂, b₃, b₄, by rintro _ ⟨⟩; exact ⟨x, y.trans_lt x⟩⟩
    case lose => exact ⟨b₁, b₂, b₃, b₄, nofun⟩
    all_goals exact ⟨b₁, b₂, b₃, b₄, b₅⟩

structure Fine (t : List Bytes) (c : ℕ) (a : Acct St) : Prop where
  told : a.book.told = t
  log : ∀ e ∈ a.book.log, e.1 < c ∧ Low' e.1 e.2
  sorted : a.book.log.Pairwise (·.1 ≥ ·.1)
  jobs : ∀ g x, some x ∈ a.jobs g → g < c ∧ x.2.2.2 < c

theorem Fine.mono {t c c'} {a : Acct St} (f : Fine t c a) (h : c ≤ c') : Fine t c' a :=
  ⟨f.told, fun e g => ⟨(f.log e g).1.trans_le h, (f.log e g).2⟩, f.sorted,
    fun g x y => ⟨(f.jobs g x y).1.trans_le h, (f.jobs g x y).2.trans_le h⟩⟩

theorem Fine.note {t k} {a : Acct St} (f : Fine t (k + 1) a) {l : List Entry} (h : ∀ e ∈ l, Low' k e) :
    Fine t (k + 1) { a with book.log := l.map (k, ·) ++ a.book.log } := by
  refine ⟨f.told, fun e g => ?_, List.pairwise_append.2 ⟨?_, f.sorted, fun e g e' g' => ?_⟩, f.jobs⟩
  · rcases List.mem_append.1 g with g | g
    · obtain ⟨e, g', rfl⟩ := List.mem_map.1 g; exact ⟨k.lt_succ_self, h e g'⟩
    · exact f.log e g
  · exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl)
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 g; exact Nat.lt_succ_iff.1 (f.log e' g').1

theorem step_fine {t i} {a : Acct St} {s : Shared K} (f : Fine t s.count a) :
    (step (SK := SK) shape i a s).All fun o => s.count ≤ o.2.2.count ∧ Fine t o.2.2.count o.2.1 := by
  obtain ⟨c, d, k, e⟩ := i
  unfold step
  refine (Comp.All.triv _).bind fun decoy _ => ?_
  extract_lets s' note run idle
  split
  · exact .pure _ ⟨le_rfl, f⟩
  rename_i hk
  have hk : s.count ≤ k := Nat.le_of_not_lt hk
  have n : Below (k + 1) a.book.notes := below (f.mono (hk.trans k.le_succ)).log
  have f' : Fine t (k + 1) a := f.mono (hk.trans k.le_succ)
  let P (o : Out × Acct St × Shared K) := s.count ≤ o.2.2.count ∧ Fine t o.2.2.count o.2.1
  have up : s.count ≤ k + 1 := hk.trans k.le_succ
  have hi : idle.All P := .pure _ ⟨up, f'⟩
  have hn {x : Acct St} (h : Fine t (k + 1) x) {l} (g : ∀ e ∈ l, Low' k e) : Fine t (k + 1) (note x l) := h.note g
  have one {e} (h : Low' k e) : ∀ x ∈ [e], Low' k x := List.forall_mem_singleton.2 h
  have hr {x : Acct St} (h : Fine t (k + 1) x) {g v} (hg : g < k + 1) (hv : v < k + 1) (r door p) :
      (run x g r door v p).All P := by
    refine (Comp.All.triv _).bind fun w _ => ?_
    split
    swap; · exact .pure _ ⟨up, h⟩
    refine .map (.of_forall _ fun o => ⟨up, ?_⟩)
    show Fine t (k + 1) _
    split
    · refine ⟨h.told, h.log, h.sorted, fun g' y m => ?_⟩
      by_cases z : g' = g
      · subst z
        simp only [Function.update_self, List.mem_append, List.mem_singleton, Option.some.injEq] at m
        rcases m with m | rfl
        exacts [h.jobs _ _ m, ⟨hg, hv⟩]
      · exact h.jobs _ _ (by simpa [z] using m)
    · split
      · exact hn (by exact ⟨h.told, h.log, h.sorted, h.jobs⟩) (one (e := .pass _ _ _) (Nat.lt_succ_iff.1 hv))
      · exact h
    · split
      · exact hn (by exact ⟨h.told, h.log, h.sorted, h.jobs⟩) (one (e := .store _) (Nat.lt_succ_iff.1 hg))
      · exact h
  have gd (o : Option ℕ) (h : ∀ x ∈ o, x < k + 1) : o.getD k < k + 1 := by cases o; exacts [k.lt_succ_self, h _ rfl]
  have el {β : Type} (o : Option β) {y : β → Hon K St SK _} (h : ∀ b ∈ o, (y b).All P) : (o.elim idle y).All P := by
    cases o; exacts [hi, h _ rfl]
  dsimp -zeta only
  extract_lets sets tests
  have hs {x : Acct St} (h : Fine t (k + 1) x) {l} (g : ∀ e ∈ l, Low' k e) (r p) : (sets x l r p).All P :=
    hr (hn h (by
      refine List.forall_mem_append.2 ⟨g, ?_⟩
      split_ifs <;> simp [Low'])) (gd _ n.era) k.succ_pos _ _ _
  have ht (r door q) : (tests r door q).All P := by
    have h : Fine t (k + 1) (if door = .moves then note a [.offer r] else a) := by
      split_ifs; exacts [hn f' (one (e := .offer r) trivial), f']
    show Comp.All P (match a.book.notes.record with | none => _ | some (v, g) => _)
    split
    · exact hr (hn h (by split_ifs <;> simp [Low'])) (gd _ n.unknown) k.succ_pos _ _ _
    · rename_i v g z
      exact hr h (n.record _ z).2 (n.record _ z).1 _ _ _
  split
  · split
    · split
      · exact hi
      · exact .pure _ ⟨up, hn (by exact ⟨f'.told, f'.log, f'.sorted, f'.jobs⟩) (one (e := .named) trivial)⟩
    · exact hi
  · split
    · exact hi
    · exact el _ fun _ _ => hs f' (l := []) nofun _ _
    · exact el _ fun _ _ => ht ..
    · exact el _ fun _ _ => el _ fun _ _ => ht ..
    · exact el _ fun _ _ => el _ fun _ _ =>
        hs (x := { a with renewal := none }) ⟨f'.told, f'.log, f'.sorted, f'.jobs⟩ (one (e := .renewed) trivial) _ _
    · rename_i g j x
      refine el _ fun ⟨job, r, door, v⟩ m => ?_
      have m := f'.jobs g _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 m))
      refine hr ?_ m.1 m.2 _ _ _
      refine ⟨f'.told, f'.log, f'.sorted, fun g' y m' => ?_⟩
      dsimp only at m'
      by_cases z : g' = g
      · subst z
        rw [Function.update_self] at m'
        exact f'.jobs _ _ ((List.mem_or_eq_of_mem_set m').resolve_right nofun)
      · exact f'.jobs _ _ (by simpa [z] using m')
    · exact .pure _ ⟨up, hn (x := { a with record := none }) ⟨f'.told, f'.log, f'.sorted, f'.jobs⟩ (one (e := .lose) trivial)⟩

/-- The leakage of a ready account, from three bits. -/
private noncomputable def ready (t : List Bytes) (m : Mode) (r : Option Ref) (x : Bool × Option Bool) : Shown :=
  { Book.shows { told := t } m with
    notes := ⟨true, none, if x.1 then some 0 else none, r, false, if r = none ∨ x.2 = some true then 0 else 1, [],
      x.2.map fun _ => (0, 0)⟩
    same := fun p q => p ∈ m.tried ∧ m.offered [] r q ∧ Book.read { told := t } p = Book.read { told := t } q }

private theorem is_ready {t c m r} {a : Acct St} (f : Fine t c a) (h : let l := a.book.shows m
    l.recent = [] ∧ l.notes.named ∧ l.notes.era = none ∧ !l.notes.moves ∧ l.notes.next = r) : ∃ x, a.book.shows m = ready t m r x := by
  obtain ⟨h₁, h₂, h₃, h₅, h₄⟩ := h
  have b : Below m.since a.book.notes := below fun e g => ⟨by
    rcases z : a.book.log with _ | ⟨e₀, l⟩
    · simp [z] at g
    have s := f.sorted
    simp only [Book.shows, z, List.takeWhile_cons] at h₁
    have : e₀.1 < m.since := by by_contra y; simp [Nat.le_of_not_lt y] at h₁
    rw [z] at g s
    rcases List.mem_cons.1 g with rfl | g
    exacts [this, (List.rel_of_pairwise_cons s g).trans_lt this], (f.log e g).2⟩
  have tl := f.told
  refine ⟨(a.book.notes.unknown.isSome, a.book.notes.record.map fun x => x.1 = a.book.notes.base), Shown.ext h₁ ?_ ?_ ?_⟩
  · simp only [Book.shows, ready] at h₂ h₃ h₄ h₅ ⊢
    generalize a.book.notes = n at *
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := b
    obtain ⟨x₁, x₂, x₃, x₄, x₈, x₅, x₆, x₇⟩ := n
    simp only [Notes.blur, Notes.mk.injEq] at *
    subst h₄
    refine ⟨h₂, h₃, ?_, rfl, by simpa using h₅, ?_, ?_, ?_⟩
    · cases x₃; exacts [rfl, by simp [b₂ _ rfl]]
    · rcases x₄ with _ | y
      · simp
      · rcases x₇ with _ | ⟨u, v⟩ <;> simp [b₃ nofun]
    · rw [List.filter_eq_nil_iff.2 fun y g => by simpa using b₄ y g]; rfl
    · rcases x₇ with _ | ⟨u, v⟩; exacts [rfl, by simp [(b₅ _ rfl).1, (b₅ _ rfl).2]]
  · simp only [Book.shows, ready, Book.read, tl]
  · have h₁ : a.book.log.takeWhile (m.since ≤ ·.1) = [] := h₁
    have h₄ : a.book.notes.next = r := h₄
    simp only [Book.shows, ready, Book.read, tl, h₁, h₄]

theorem unsplit (r) : Unsplit (M := M) (Leak := Leak) shape r := fun low A => by
  classical
  let K := ((clients shape).machine low).real (Λ := leakage.shown Leak) fun m h s => (clients shape).leak m h.1 s
  have reads (m) (ns : List ℕ) (s) : wrap K (ns.mapM fun n => Model.call (RG := Obs.Ans (leakage.shown Leak)) (.leak n m)) s =
      pure (ns.map fun n => (s.1 n).book.shows m, s) := by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [List.mapM_cons, wrap_bind, wrap_call, K, Machine.real] at ih ⊢; simp [ih]; rfl
  let J (s : (ℕ → Given (face.shown Leak)) × (ℕ → Acct ℕ) × Shared ℕ × Cnt Leak) :=
    ∀ n, Fine ((s.1 n).filterMap Sum.getLeft?).reverse s.2.2.1.count (s.2.1 n)
  have inv : (wrap K (wrap noted A fun _ => []) (fun _ => {}, (({} : Shared ℕ), ⟨0, 0, 0, []⟩))).All fun o => J (o.1.2, o.2) := by
    rw [wrap_wrap, wrap_eq]
    refine .map (Comp.All.sim J ?_ A fun _ => ⟨rfl, nofun, .nil, nofun⟩)
    rintro (q | ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨g, s, h⟩ j
    · exact .map (.of_forall _ fun _ => j)
    · simp only [wrapH, noted]
      erw [wrap_map, wrap_call]
      simp only [K, Machine.real, Functor.map_map]
      have up (b : Acct ℕ) {c} (hc : h.1.count ≤ c) (x : Fine ((g n).filterMap Sum.getLeft?).reverse c b) (k) :
          Fine ((Function.update g n (.inr i :: g n) k).filterMap Sum.getLeft?).reverse c (Function.update s n b k) := by
        by_cases z : k = n
        · subst z; rw [Function.update_self, Function.update_self]; exact x
        · rw [Function.update_of_ne z, Function.update_of_ne z]; exact (j k).mono hc
      split_ifs
      · simp only [Functor.map_map, Low.step]
        exact .map ((all_sim_keep (step_fine shape (j n)) ..).mono fun o x => up _ x.1 x.2)
      · exact .pure _ fun k => by simpa using up (s n) le_rfl (j n) k
    · refine .pure _ fun k => ?_
      by_cases z : k = n
      · subst z
        dsimp only; erw [Function.update_self, Function.update_self]
        exact ⟨by simpa [clients] using (j k).told, (j k).log, (j k).sorted, (j k).jobs⟩
      · dsimp only; erw [Function.update_of_ne z, Function.update_of_ne z]; exact j k
    · simp only [wrapH, noted]
      erw [wrap_map, wrap_call]
      simp only [K, Machine.real, Functor.map_map, Low.step, clients, Comp.sim_map]
      exact .map (.of_forall _ fun _ => j)
    · exact .pure _ j
  simp only [Clients.play, Machine.play, split, wrap_bind, map_bind]
  refine inv.bind ?_
  rintro ⟨⟨⟨m, ns⟩, g⟩, s⟩ j
  erw [reads]
  simp only [pure_bind]
  refine .pure _ (@decide_eq_false _ (_) ?_)
  rintro ⟨p, h, c⟩
  refine absurd c (not_lt.2 ?_)
  rcases ns with _ | ⟨n₀, ns⟩
  · simp
  have e : ∀ n ∈ n₀ :: ns, (g n).filterMap Sum.getLeft? = (g n₀).filterMap Sum.getLeft? := fun n x => by
    rcases List.mem_cons.1 x with rfl | x
    exacts [rfl, (List.rel_of_pairwise_cons p (List.mem_map_of_mem x)).symm]
  refine Nat.cast_le (α := ℕ∞).2 ((Finset.card_le_card (t := Finset.univ.image
    (ready ((g n₀).filterMap Sum.getLeft?).reverse m r)) fun l x => ?_).trans Finset.card_image_le)
  obtain ⟨n, x', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 x)
  obtain ⟨y, z⟩ := is_ready (j n) (h _ (List.mem_map_of_mem x'))
  exact Finset.mem_image.2 ⟨y, Finset.mem_univ _, (e n x' ▸ z).symm⟩

end Sylvanite.Pw.Account
