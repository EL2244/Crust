import Sylvanite.Proof.Math.Passwords.AccountSplit
/-! What crosses into the windows still to come. -/
namespace Sylvanite.Pw.Account
open Final Final.Model Ind Harden Web
variable {Leak K St SK : Type} {M : Model Bytes H} (shape : Bytes → Option Shape)

theorem told : Told := fun m b u => by
  have e (r : Ref) (h : r ≠ .inl b.told.length) : Book.read (abstract.tell u b) r = b.read r := by
    rcases r with i | _
    · have : i ≠ b.told.length := fun e => h (e ▸ rfl)
      show (b.told ++ [u])[i]? = b.told[i]?
      rcases this.lt_or_gt with c | c
      · exact List.getElem?_append_left c
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none c.le]
    · rfl
  refine ⟨rfl, rfl, fun r h => ?_, fun x h y g => ?_⟩
  · simp only [Book.shows, e r h]
  · simp only [Book.shows, e x h, e y g]; rfl

private def asked : Event → Option Ref
  | .check r .moves | .change _ r => some r
  | _ => none

private structure Src (R : List Ref) (a : Acct St) : Prop where
  log : ∀ s v r b, (s, Entry.pass v r b) ∈ a.book.log → r ∈ R
  jobs : ∀ g x, some x ∈ a.jobs g → x.2.2.1 = .moves → x.2.1 ∈ R

private theorem Src.mono {R R'} {a : Acct St} (f : Src R a) (h : R ⊆ R') : Src R' a :=
  ⟨fun s v r b e => h (f.log s v r b e), fun g x e d => h (f.jobs g x e d)⟩

private theorem step_src {R i} {a : Acct St} {s : Shared K} (f₀ : Src R a) :
    (step (SK := SK) shape i a s).All fun o => Src ((asked i.2.2.2).toList ++ R) o.2.1 := by
  obtain ⟨c, d, k, e⟩ := i
  have f := f₀.mono (List.subset_append_right (asked e).toList R)
  have hin : ∀ r ∈ asked e, r ∈ (asked e).toList ++ R := fun r h => List.mem_append_left _ (by simpa using h)
  dsimp only
  generalize (asked e).toList ++ R = R at f hin ⊢
  unfold step
  refine (Comp.All.triv _).bind fun decoy _ => ?_
  extract_lets s' note run idle
  split
  · exact .pure _ f
  let P (o : Out × Acct St × Shared K) := Src R o.2.1
  have hi : idle.All P := .pure _ f
  have hn {x : Acct St} (h : Src R x) {l} (g : ∀ v r b, Entry.pass v r b ∈ l → r ∈ R) : Src R (note x l) :=
    ⟨fun s v r b m => (List.mem_append.1 m).elim (fun m => by
      obtain ⟨_, m, ⟨⟩⟩ := List.mem_map.1 m; exact g _ _ _ m) (h.log s v r b), h.jobs⟩
  have hr {x : Acct St} (h : Src R x) (g v p) {r door} (hd : door = .moves → r ∈ R) : (run x g r door v p).All P := by
    refine (Comp.All.triv _).bind fun w _ => ?_
    split
    swap; · exact .pure _ h
    refine .map (.of_forall _ fun o => ?_)
    show Src R _
    split
    · refine ⟨h.log, fun g' y m => ?_⟩
      by_cases z : g' = g
      · subst z
        simp only [Function.update_self, List.mem_append, List.mem_singleton, Option.some.injEq] at m
        rcases m with m | rfl
        exacts [h.jobs _ _ m, hd]
      · exact h.jobs _ _ (by simpa [z] using m)
    · split
      · rename_i z; exact hn (by exact ⟨h.log, h.jobs⟩) (by rintro _ _ _ (_ | ⟨_, ⟨⟩⟩); exact hd z)
      · exact h
    · split
      · exact hn (by exact ⟨h.log, h.jobs⟩) (by simp)
      · exact h
  have el {β : Type} (o : Option β) {y : β → Hon K St SK _} (h : ∀ b ∈ o, (y b).All P) : (o.elim idle y).All P := by
    cases o; exacts [hi, h _ rfl]
  dsimp -zeta only
  extract_lets sets tests
  have hs {x : Acct St} (h : Src R x) {l} (g : ∀ v r b, Entry.pass v r b ∉ l) (r p) : (sets x l r p).All P :=
    hr (hn h fun v r b m => by
      rcases List.mem_append.1 m with m | m
      · exact absurd m (g v r b)
      · split_ifs at m <;> simp at m) _ _ _ nofun
  have ht (r door q) (hd : door = .moves → r ∈ R) : (tests r door q).All P := by
    have h : Src R (if door = .moves then note a [.offer r] else a) := by
      split_ifs; exacts [hn f (by simp), f]
    show Comp.All P (match a.book.notes.record with | none => _ | some (v, g) => _)
    split
    · exact hr (hn h (by split_ifs <;> simp)) _ _ _ hd
    · exact hr h _ _ _ hd
  split
  · split
    · split
      · exact hi
      · exact .pure _ (hn (by exact ⟨f.log, f.jobs⟩) (by simp))
    · exact hi
  · split
    · exact hi
    · exact el _ fun _ _ => hs f (l := []) (by simp) _ _
    · exact el _ fun _ _ => ht _ _ _ (by rintro rfl; exact hin _ rfl)
    · exact el _ fun _ _ => el _ fun _ _ => ht _ _ _ fun _ => hin _ rfl
    · exact el _ fun _ _ => el _ fun _ _ => hs (x := { a with renewal := none }) ⟨f.log, f.jobs⟩ (by simp) _ _
    · rename_i g j x
      refine el _ fun ⟨job, r, door, v⟩ m => ?_
      refine hr ?_ _ _ _ (f.jobs g _ (List.mem_of_getElem? (Option.join_eq_some_iff.1 m)))
      refine ⟨f.log, fun g' y m' => ?_⟩
      dsimp only at m'
      by_cases z : g' = g
      · subst z
        rw [Function.update_self] at m'
        exact f.jobs _ _ ((List.mem_or_eq_of_mem_set m').resolve_right nofun)
      · exact f.jobs _ _ (by simpa [z] using m')
    · exact .pure _ (hn (x := { a with record := none }) ⟨f.log, f.jobs⟩ (by simp))

private theorem next_src {R : List Ref} {l : List (ℕ × Entry)} (h : ∀ s v r b, (s, Entry.pass v r b) ∈ l → r ∈ R) :
    ∀ r ∈ (l.foldr (fun e n => Notes.add n e) {}).next, r ∈ R := by
  induction l with
  | nil => nofun
  | cons e l ih =>
    have b := ih fun s v r b g => h s v r b (.tail _ g)
    rw [List.foldr_cons]
    generalize l.foldr _ _ = n at b
    rcases e with ⟨s, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp only [Notes.add]
    case pass => rintro _ ⟨⟩; exact h _ _ _ _ (.head _)
    case renewed => split_ifs; exacts [b, nofun]
    all_goals exact b

private abbrev Kind := Option Ref × Bool × Bool × Bool × Bool × Option Bool

private def kind (n : Notes) : Kind := (n.next, n.named, n.era.isSome, n.moves, n.unknown.isSome, n.record.map fun x => x.1 = n.base)

private noncomputable def view (t : List Bytes) (x : Kind) (m : Mode) : Shown :=
  { Book.shows { told := t } m with
    notes := ⟨x.2.1, if x.2.2.1 then some 0 else none, if x.2.2.2.2.1 then some 0 else none, x.1, x.2.2.2.1,
      if x.1 = none ∨ x.2.2.2.2.2 = some true then 0 else 1, [], x.2.2.2.2.2.map fun _ => (0, 0)⟩
    same := fun p q => p ∈ m.tried ∧ m.offered [] x.1 q ∧ Book.read { told := t } p = Book.read { told := t } q }

private theorem is_view {t c m} {a : Acct St} (f : Fine t c a) (h₁ : (a.book.shows m).recent = []) :
    a.book.shows m = view t (kind a.book.notes) m := by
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
  refine Shown.ext h₁ ?_ ?_ ?_
  · simp only [Book.shows, view, kind]
    generalize a.book.notes = n at *
    obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := b
    obtain ⟨x₁, x₂, x₃, x₄, x₈, x₅, x₆, x₇⟩ := n
    simp only [Notes.blur, Notes.mk.injEq] at *
    refine ⟨trivial, ?_, ?_, trivial, trivial, ?_, ?_, ?_⟩
    · cases x₂; exacts [rfl, by simp [b₁ _ rfl]]
    · cases x₃; exacts [rfl, by simp [b₂ _ rfl]]
    · rcases x₄ with _ | y
      · simp
      · rcases x₇ with _ | ⟨u, v⟩ <;> simp [b₃ nofun]
    · rw [List.filter_eq_nil_iff.2 fun y g => by simpa using b₄ y g]; rfl
    · rcases x₇ with _ | ⟨u, v⟩; exacts [rfl, by simp [(b₅ _ rfl).1, (b₅ _ rfl).2]]
  · simp only [Book.shows, view, Book.read, tl]
  · have h₁ : a.book.log.takeWhile (m.since ≤ ·.1) = [] := h₁
    simp only [Book.shows, view, kind, Book.read, tl, h₁]

private theorem joint {G RG} (low : Low M G RG Leak) (A) (ready k) (S : Finset Ref → Finset Kind)
    (hS : ∀ r (n : Notes) N, ready (n.blur N) → (∀ x ∈ n.next, x ∈ r) → kind n ∈ S r) (hk : ∀ r, 1 ≤ k r.card ∧ (S r).card ≤ k r.card) :
    ((clients shape).play low (jointly ready k A)).All (· = false) := by
  classical
  let K := ((clients shape).machine low).real (Λ := leakage.shown Leak) fun m h s => (clients shape).leak m h.1 s
  have one (n) (ms : List Mode) (s) : wrap K (ms.mapM fun m => Model.call (RG := Obs.Ans (leakage.shown Leak)) (.leak n m)) s =
      pure (ms.map fun m => (s.1 n).book.shows m, s) := by
    induction ms with
    | nil => rfl
    | cons n ns ih => simp only [List.mapM_cons, wrap_bind, wrap_call, K, Machine.real] at ih ⊢; simp [ih]; rfl
  have reads (ms : List Mode) (ns : List ℕ) (s) : wrap K (ns.mapM fun n => ms.mapM fun m =>
      Model.call (RG := Obs.Ans (leakage.shown Leak)) (.leak n m)) s =
      pure (ns.map fun n => ms.map fun m => (s.1 n).book.shows m, s) := by
    induction ns with
    | nil => rfl
    | cons n ns ih => simp only [List.mapM_cons, wrap_bind, one, pure_bind, ih]; rfl
  let J (s : (ℕ → Given (face.shown Leak)) × (ℕ → Acct ℕ) × Shared ℕ × Cnt Leak) :=
    ∀ n, Fine ((s.1 n).filterMap Sum.getLeft?).reverse s.2.2.1.count (s.2.1 n) ∧ Src (moved (s.1 n)) (s.2.1 n)
  have inv : (wrap K (wrap noted A fun _ => []) (fun _ => {}, (({} : Shared ℕ), ⟨0, 0, 0, []⟩))).All fun o => J (o.1.2, o.2) := by
    rw [wrap_wrap, wrap_eq]
    refine .map (Comp.All.sim J ?_ A fun _ => ⟨⟨rfl, nofun, .nil, nofun⟩, nofun, nofun⟩)
    rintro (q | ⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) ⟨g, s, h⟩ j
    · exact .map (.of_forall _ fun _ => j)
    · simp only [wrapH, noted]
      erw [wrap_map, wrap_call]
      simp only [K, Machine.real, Functor.map_map]
      have mv : moved (Leak := Leak) (.inr i :: g n) = (asked i.2.2.2).toList ++ moved (g n) := by
        rcases i with ⟨_, _, _, _ | _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _⟩ <;> rfl
      have up (b : Acct ℕ) {c} (hc : h.1.count ≤ c) (x : Fine ((g n).filterMap Sum.getLeft?).reverse c b)
          (y : Src ((asked i.2.2.2).toList ++ moved (g n)) b) (k) :
          Fine ((Function.update g n (.inr i :: g n) k).filterMap Sum.getLeft?).reverse c (Function.update s n b k) ∧
            Src (moved (Function.update g n (.inr i :: g n) k)) (Function.update s n b k) := by
        by_cases z : k = n
        · subst z; rw [Function.update_self, Function.update_self, mv]; exact ⟨x, y⟩
        · rw [Function.update_of_ne z, Function.update_of_ne z]; exact ⟨(j k).1.mono hc, (j k).2⟩
      split_ifs
      · simp only [Functor.map_map, Low.step]
        exact .map ((all_sim_keep ((step_fine shape (j n).1).and (step_src shape (j n).2)) ..).mono
          fun o x => up _ x.1.1 x.1.2 x.2)
      · exact .pure _ fun k => by simpa using up (s n) le_rfl (j n).1 ((j n).2.mono (List.subset_append_right ..)) k
    · refine .pure _ fun k => ?_
      by_cases z : k = n
      · subst z
        dsimp only; erw [Function.update_self, Function.update_self]
        exact ⟨⟨by simpa [clients] using (j k).1.told, (j k).1.log, (j k).1.sorted, (j k).1.jobs⟩, (j k).2.log, (j k).2.jobs⟩
      · dsimp only; erw [Function.update_of_ne z, Function.update_of_ne z]; exact j k
    · simp only [wrapH, noted]
      erw [wrap_map, wrap_call]
      simp only [K, Machine.real, Functor.map_map, Low.step, clients, Comp.sim_map]
      exact .map (.of_forall _ fun _ => j)
    · exact .pure _ j
  simp only [Clients.play, Machine.play, jointly, wrap_bind, map_bind]
  refine inv.bind ?_
  rintro ⟨⟨⟨ms, ns⟩, g⟩, s⟩ j
  erw [reads]
  simp only [pure_bind]
  refine .pure _ (@decide_eq_false _ (_) ?_)
  rintro ⟨h, t, r, p, c⟩
  refine absurd c (not_lt.2 ?_)
  have h (n) (x : n ∈ ns) (m) (y : m ∈ ms) :=
    h _ (List.mem_flatten.2 ⟨_, List.mem_map_of_mem x, List.mem_map_of_mem (f := fun m => (s.1 n).book.shows m) y⟩)
  rcases ms with _ | ⟨m₀, ms⟩
  · refine le_trans (Finset.card_le_one.2 fun _ x _ y => ?_) (hk r).1
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 x)
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 y)
    rfl
  refine (Finset.card_le_card (t := (S r).image fun x => (m₀ :: ms).map (view t.reverse x)) fun l x => ?_).trans
    (Finset.card_image_le.trans (hk r).2)
  obtain ⟨n, x', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 x)
  refine Finset.mem_image.2 ⟨kind (s.1 n).book.notes, hS r _ _ (h n x' m₀ (.head _)).2 fun y z => ?_,
    List.map_congr_left fun m y => ?_⟩
  · rw [← (p n x').2]; exact List.mem_toFinset.2 (next_src (j n).2.log y z)
  · rw [← (p n x').1]; exact (is_view (j n).1 (h n x' m y).1).symm

theorem unmarked : Unmarked (M := M) (Leak := Leak) shape := fun low A => by
  classical
  refine ⟨joint shape low A _ _ (fun r => r.insertNone ×ˢ Finset.univ) (fun r n _ _ h => ?_) fun r => ⟨by omega, ?_⟩,
    fun r => joint shape low A _ _ (fun _ => {r} ×ˢ {true} ×ˢ {false} ×ˢ {false} ×ˢ Finset.univ) ?_ fun _ => ⟨by omega, by simp⟩⟩
  · exact Finset.mem_product.2 ⟨Finset.mem_insertNone.2 h, Finset.mem_univ _⟩
  · simp [mul_comm]
  · rintro _ n N ⟨a, b, d, c⟩ -
    have b : n.era = none := Option.map_eq_none_iff.1 b
    simp only [kind, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true, b]
    exact ⟨c, a, rfl, by simpa [Notes.blur] using d⟩

end Sylvanite.Pw.Account
