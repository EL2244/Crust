import LedgerRules.Leak
import LedgerRules.StaticEquivalence
/-! From 'equal up to renaming and order in sets' (Obs.Iso) to a relation on documents that can be inverted. -/
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace LedgerRules.Priv.TallyMatch
open LedgerRules.AllowedLeakage LedgerRules.Priv
variable {α β γ : Type}
def elems : Doc α → List (Doc α) | .cons a b => a :: elems b | _ => []
@[simp] theorem elems_list : ∀ l : List (Doc α), elems (.list l) = l | [] => rfl | a :: l => by simp [Doc.list, elems, elems_list l]
/-- same shape and numbers, words related, sets up to order -/
inductive DM (R : α → β → Prop) : Doc α → Doc β → Prop
  | w {x y} : R x y → DM R (.w x) (.w y)
  | n (k) : DM R (.n k) (.n k)
  | nil : DM R .nil .nil
  | cons {a a' b b'} : DM R a a' → DM R b b' → DM R (.cons a b) (.cons a' b')
  | set {d d' l m} : (elems d).Perm l → DM R (.list l) (.list m) → m.Perm (elems d') → DM R (.set d) (.set d')
theorem DM.symm {R : α → β → Prop} {d d'} (h : DM R d d') : DM (flip R) d' d := by
  induction h with
  | w h => exact .w h | n k => exact .n k | nil => exact .nil
  | cons _ _ p q => exact .cons p q
  | set a _ c p => exact .set c.symm p a.symm
theorem words_elems : ∀ {d x : Doc α} {a}, x ∈ elems d → a ∈ x.words → a ∈ d.words
  | .cons p q, x, a, m, h => by
    simp only [elems, List.mem_cons] at m; simp only [Doc.words, List.mem_append]
    exact m.elim (fun e => .inl (e ▸ h)) fun m => .inr (words_elems m h)
theorem mem_words_list {a} : ∀ {l : List (Doc α)}, a ∈ (Doc.list l).words ↔ ∃ d ∈ l, a ∈ d.words
  | [] => by simp [Doc.list, Doc.words] | d :: l => by simp [Doc.list, Doc.words, mem_words_list (l := l)]
theorem DM.mono {R S : α → β → Prop} {d d'} (h : DM R d d') (k : ∀ a ∈ d.words, ∀ b ∈ d'.words, R a b → S a b) : DM S d d' := by
  induction h with
  | w h => exact .w (k _ (by simp [Doc.words]) _ (by simp [Doc.words]) h)
  | n j => exact .n j | nil => exact .nil
  | cons _ _ p q => exact .cons (p fun a m b n => k a (by simp [Doc.words, m]) b (by simp [Doc.words, n]))
                      (q fun a m b n => k a (by simp [Doc.words, m]) b (by simp [Doc.words, n]))
  | set a _ c p =>
    simp only [Doc.words] at k
    refine .set a (p fun u s v t => ?_) c
    obtain ⟨x, s1, s2⟩ := mem_words_list.1 s; obtain ⟨y, t1, t2⟩ := mem_words_list.1 t
    exact k u (words_elems (a.mem_iff.2 s1) s2) v (words_elems (c.mem_iff.1 t1) t2)
theorem DM.perm {R : α → β → Prop} {l l' : List (Doc α)} (p : l.Perm l') : ∀ {m}, DM R (.list l) (.list m) → ∃ m', m'.Perm m ∧ DM R (.list l') (.list m') := by
  induction p with
  | nil => exact fun h => ⟨_, .refl _, h⟩
  | cons x _ ih => intro m h; cases m <;> simp only [Doc.list] at h <;> cases h
                   obtain ⟨m', p, q⟩ := ih ‹_›; exact ⟨_ :: m', p.cons _, .cons ‹_› q⟩
  | swap x y l =>
    intro m h; rcases m with _ | ⟨a, _ | ⟨b, m⟩⟩ <;> simp only [Doc.list] at h
    · cases h
    · cases h with | cons _ h => cases h
    · cases h with | cons p h => cases h with | cons q h => exact ⟨b :: a :: m, .swap .., .cons q (.cons p h)⟩
  | trans _ _ i j => intro m h; obtain ⟨m1, p, q⟩ := i h; obtain ⟨m2, p', q'⟩ := j q; exact ⟨m2, p'.trans p, q'⟩
theorem DM.comp {R : α → β → Prop} {S : β → γ → Prop} {a b} (h : DM R a b) : ∀ {c}, DM S b c → DM (fun x z => ∃ y, R x y ∧ S y z) a c := by
  induction h with
  | w h => intro c k; cases k with | w k => exact .w ⟨_, h, k⟩
  | n k => intro c h; cases h; exact .n k
  | nil => intro c h; cases h; exact .nil
  | cons _ _ p q => intro c h; cases h with | cons u v => exact .cons (p u) (q v)
  | set a _ c p =>
    intro e h; cases h with
    | set a' b' c' => obtain ⟨m, u, v⟩ := DM.perm (c.trans a').symm b'; exact .set a (p v) (u.trans c')
theorem DM.elems {R : α → β → Prop} {d d'} (h : DM R d d') : DM R (.list (elems d)) (.list (elems d')) := by
  induction h with
  | cons p _ _ q => exact .cons p q
  | _ => exact .nil
theorem DM.toSet {R : α → β → Prop} {d d'} (h : DM R d d') : DM R (.set d) (.set d') := .set (.refl _) h.elems (.refl _)

def Ren (f : AllowedLeakage.Wd → Option Nm) (x : AllowedLeakage.Wd) (a : Nm) : Prop := f x = some a ∨ (f x = none ∧ ∃ k, a = .fresh k)
theorem dm_rename (f : AllowedLeakage.Wd → Option Nm) : ∀ (d : D) (k : Nat), DM (Ren f) d (rename f d k).1
  | .w x, k => by
    cases e : f x <;> simp only [rename, e]
    · exact .w (.inr ⟨e, k, rfl⟩)
    · exact .w (.inl e)
  | .n i, _ => .n i | .nil, _ => .nil
  | .cons a b, k => .cons (dm_rename f a k) (dm_rename f b _)
  | .set d, k => (dm_rename f d k).toSet
theorem dm_go (ws : List Nm) : ∀ d : Doc Nm, DM (fun a i => i = ws.idxOf a) d (number.go ws d)
  | .w _ => .w rfl | .n i => .n i | .nil => .nil
  | .cons a b => .cons (dm_go ws a) (dm_go ws b) | .set d => (dm_go ws d).toSet

theorem zig_inj {a b : Int} (h : zig a = zig b) : a = b := by unfold zig at h; split at h <;> split at h <;> omega
def nt1 : Obs α → Bool | .tup 1 _ => false | _ => true
theorem shufL_filter {xs ys : List (Obs α)} (h : Obs.ShufL xs ys) : Obs.ShufL (xs.filter nt1) (ys.filter nt1) := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons x xs ih =>
    cases h with
    | @cons _ y _ _ p q =>
      have : nt1 x = nt1 y := by cases p <;> (try rfl); rename_i t _ _ _; unfold nt1; by_cases e : t = 1 <;> simp [e]
      simp only [List.filter_cons, ← this]; split
      · exact .cons p (ih q)
      · exact ih q
theorem items_filter (f : α → γ) : ∀ d : Doc α, (d.items fun x => .word (f x)).filter nt1 = (elems d).map (·.toObs fun x => .word (f x))
  | .cons a b => by
    have : nt1 (a.toObs fun x => Obs.word (f x)) = true := by cases a <;> simp [Doc.toObs, nt1]
    simp [Doc.items, elems, List.filter_cons, this, items_filter f b]
  | .nil | .w _ | .n _ | .set _ => by simp [Doc.items, elems, nt1]
theorem elems_size : ∀ (d x : Doc α), x ∈ elems d → sizeOf x < sizeOf d
  | .cons a b, x, m => by
    simp only [elems, List.mem_cons] at m
    rcases m with rfl | m
    · simp; omega
    · have := elems_size b x m; simp; omega
theorem perm_unmap {f : α → β} {a b : List β} (p : a.Perm b) : ∀ l, a = List.map f l → ∃ l', l.Perm l' ∧ b = l'.map f := by
  induction p with
  | nil => exact fun l e => ⟨l, .refl _, e⟩
  | cons x _ ih => intro l e; cases l <;> simp at e; obtain ⟨l', p, q⟩ := ih _ e.2; exact ⟨_ :: l', p.cons _, by simp [e.1, q]⟩
  | swap x y t => intro l e; rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at e; exact ⟨b :: a :: l, .swap .., by simp [e]⟩
  | trans _ _ i j => intro l e; obtain ⟨l1, p, q⟩ := i l e; obtain ⟨l2, p', q'⟩ := j l1 q; exact ⟨l2, p.trans p', q'⟩
theorem no1 {f : α → γ} {x : Doc α} {l} : ¬Obs.Shuf (x.toObs fun x => .word (f x)) (.tup 1 l) ∧ ¬Obs.Shuf (.tup 1 l) (x.toObs fun x => .word (f x)) := by
  cases x <;> simp only [Doc.toObs] <;> exact ⟨nofun, nofun⟩
theorem dm_shuf (f : α → γ) (g : β → γ) : ∀ (n : Nat) (d : Doc α) (d' : Doc β), sizeOf d < n →
    (Obs.Shuf (d.toObs fun x => .word (f x)) (d'.toObs fun x => .word (g x)) → DM (fun a b => f a = g b) d d') ∧
    (Obs.ShufL (d.items fun x => .word (f x)) (d'.items fun x => .word (g x)) → DM (fun a b => f a = g b) d d') := by
  intro n
  induction n with
  | zero => intro d d' h; omega
  | succ n ih =>
    intro d d' l
    have A : Obs.Shuf (d.toObs fun x => .word (f x)) (d'.toObs fun x => .word (g x)) → DM (fun a b => f a = g b) d d' := by
      intro h
      cases d <;> cases d' <;> simp only [Doc.toObs] at h
      case w.w x y => generalize e : g y = z at h; cases h; exact .w e.symm
      case n.n a b => generalize e : zig b = z at h; cases h; rw [zig_inj e]; exact .n _
      case nil.nil => exact .nil
      case cons.cons a b a' b' =>
        simp at l
        cases h with | tup _ h => cases h with | cons p q => exact .cons ((ih a a' (by omega)).1 p) ((ih b b' (by omega)).2 q)
      case set.set a b =>
        simp at l
        cases h with
        | set p q =>
          have q := shufL_filter q
          obtain ⟨l', u, v⟩ := perm_unmap (p.filter nt1) _ (items_filter f a)
          rw [v, items_filter] at q
          refine .set u ?_ (.refl _)
          have sz : ∀ x ∈ l', sizeOf x < n := fun x m => by have := elems_size a x (u.mem_iff.2 m); omega
          clear u v p; generalize elems b = m at q
          induction l' generalizing m with
          | nil => cases m <;> cases q; exact .nil
          | cons x l' k => cases m <;> cases q; exact .cons ((ih x _ (sz x (by simp))).1 ‹_›) (k (fun y s => sz y (by simp [s])) _ ‹_›)
      all_goals first | (cases h; done) | (cases h with | tup _ h => cases h)
    refine ⟨A, fun h => ?_⟩
    cases d <;> cases d' <;> simp only [Doc.items] at h
    case nil.nil => exact .nil
    case cons.cons a b a' b' => exact A (by simp only [Doc.toObs]; exact .tup 0 h)
    all_goals first
      | (cases h; done)
      | (cases h with | cons p q => first | exact absurd p no1.1 | exact absurd p no1.2 | (cases p with | tup _ p => cases p with | cons p _ => exact A (by simp only [Doc.toObs]; exact p)))
theorem map_obs (F : β → γ) (f : α → β) : ∀ d : Doc α, (d.toObs fun x => .word (f x)).map F = (d.toObs fun x => .word (F (f x))) ∧
    Obs.bindL (fun a => .word (F a)) (d.items fun x => .word (f x)) = d.items fun x => .word (F (f x))
  | .w _ | .n _ | .nil => by simp [Obs.map, Obs.bind, Obs.bindL, Doc.toObs, Doc.items]
  | .cons a b => by have := map_obs F f a; have := map_obs F f b; simp_all [Obs.map, Obs.bind, Obs.bindL, Doc.toObs, Doc.items]
  | .set a => by have := map_obs F f a; simp_all [Obs.map, Obs.bind, Obs.bindL, Doc.toObs, Doc.items]
theorem words_obs : ∀ (d : Doc α) (acc), (d.toObs .word).wordsAcc acc = d.words ++ acc ∧ Obs.wordsAccL (d.items .word) acc = d.words ++ acc
  | .w _, _ | .n _, _ | .nil, _ => by simp [Obs.wordsAcc, Obs.wordsAccL, Doc.toObs, Doc.items, Doc.words]
  | .cons a b, acc => by simp [Obs.wordsAcc, Obs.wordsAccL, Doc.toObs, Doc.items, Doc.words, words_obs a, words_obs b]
  | .set a, acc => by simp [Obs.wordsAcc, Obs.wordsAccL, Doc.toObs, Doc.items, Doc.words, words_obs a]
/-- partial bijection -/
def Bij (R : α → β → Prop) : Prop := ∀ a b a' b', R a b → R a' b' → (a = a' ↔ b = b')
theorem dm_iso {d d' : Doc Nat} (h : Obs.Iso (d.toObs .word) (d'.toObs .word)) : ∃ R, Bij R ∧ DM R d d' := by
  obtain ⟨F, i, s⟩ := h
  rw [show (d.toObs .word).map F = _ from (map_obs F id d).1] at s
  refine ⟨fun a b => a ∈ d.words ∧ F a = b, fun a b a' b' p q => ⟨fun e => by rw [← p.2, ← q.2, e], fun e => ?_⟩,
    ((dm_shuf F id _ d d' (Nat.lt_succ_self _)).1 s).mono fun a m b _ e => ⟨m, e⟩⟩
  simp only [Obs.words, (words_obs d []).1, List.append_nil] at i
  exact i _ p.1 _ q.1 (by rw [p.2, q.2, e])
theorem idx_inj {l : List Nm} {a b : Nm} (m : a ∈ l) (e : l.idxOf a = l.idxOf b) : a = b := by
  have h := List.idxOf_lt_length_iff.2 m
  have p : l[l.idxOf a] = a := List.getElem_idxOf h
  have q : l[l.idxOf b]'(e ▸ h) = b := List.getElem_idxOf _
  rw [← p, ← q]; simp [e]
theorem dm_unnumber {d d' : Doc Nm} {R} (b : Bij R) (m : DM R (number d) (number d')) : ∃ R, Bij R ∧ DM R d d' := by
  refine ⟨fun x y => x ∈ d.words ∧ y ∈ d'.words ∧ R (d.words.eraseDups.idxOf x) (d'.words.eraseDups.idxOf y), fun x y x' y' p q => ?_,
    (((dm_go _ d).comp m).comp (dm_go _ d').symm).mono fun x s y t ⟨j, ⟨i, e, r⟩, e'⟩ => ⟨s, t, by rw [← e, ← e']; exact r⟩⟩
  have := b _ _ _ _ p.2.2 q.2.2
  exact ⟨fun e => idx_inj (by simpa using p.2.1) (this.1 (by rw [e])), fun e => idx_inj (by simpa using p.1) (this.2 (by rw [e]))⟩
theorem dm_number {d d' : Doc Nm} (h : Obs.Iso ((number d).toObs .word) ((number d').toObs .word)) : ∃ R, Bij R ∧ DM R d d' :=
  let ⟨_, b, m⟩ := dm_iso h; dm_unnumber b m
end LedgerRules.Priv.TallyMatch
