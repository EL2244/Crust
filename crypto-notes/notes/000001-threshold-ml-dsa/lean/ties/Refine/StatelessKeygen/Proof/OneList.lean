import Refine.StatelessKeygen.Statement.OneList
import Refine.StatelessKeygen.Proof.Once
import Refine.StatelessKeygen.Proof.Restart
/-! # One list for a purpose -/
noncomputable section
namespace Refine.StatelessKeygen
namespace Single
open Common Rust Classical Function Once
open nunatak_stateless (Abort)

variable {E : Setting}
theorem commit_step {p : Party} {s σ w p'} (e : E.step p s = (.ok (.commit σ w), p')) : ∃ c o ws, s = .commit c o ws := by
  replace e : (E.step p s).1 = .ok (.commit σ w) := by rw [e]
  have st {f : Found} {L j} (g : f.stop L j = some (.commit σ w)) : False := by
    rcases stop_cases g with ⟨_, -, ⟨⟩⟩ | ⟨_, ⟨⟩⟩
  have view {f : View → Out Reply} (g : (E.onView p f).1 = .ok (.commit σ w)) : ∃ v, (f v).1 = .ok (.commit σ w) := by
    unfold Setting.onView at g
    split at g
    · split_ifs at g; exact ⟨_, g⟩
    · cases g
  have en {q f r s} (g : (E.ending q f r s).1 = .ok (.commit σ w)) : False := by
    obtain ⟨-, -, _, _, ⟨⟩⟩ := (ending E ..).2 _ g
  cases s with
  | start => obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | marks => cases e
  | hellos hs => obtain ⟨_, _, ⟨⟩⟩ := hellos_reply p hs _ e
  | list =>
    simp only [Setting.step, Setting.onList] at e
    split_ifs at e
    · cases e
    · split at e
      · cases e; exact (st ‹_›).elim
      · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | forward =>
    simp only [Setting.step, Setting.onForward] at e
    split_ifs at e
    · cases e
    · split at e
      · cases e
      · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | commit => exact ⟨_, _, _, rfl⟩
  | prove o ws =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    by_cases c : o.length ≠ 5635 ∨ ¬ Cover ws ∨ v.o₁ = none
    · rw [if_pos c] at e; cases e
    · rw [if_neg c] at e; cases e
  | ends =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e
    · cases e
    · split at e <;> cases e
  | signProof =>
    obtain ⟨v, e⟩ := view e
    cases g : v.proof <;> rw [g] at e
    · cases e
    · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
  | cubes =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e <;> cases e
  | key =>
    obtain ⟨v, e⟩ := view e
    dsimp only at e
    split_ifs at e
    split at e <;> cases e
  | final =>
    obtain ⟨v, e⟩ := view e
    split_ifs at e
    split at e
    · cases e
    · exact (en e).elim
  | tags P W =>
    simp only [Setting.step, Setting.onTags] at e
    split at e
    · cases e
    · split_ifs at e
      cases g : E.gives p.disk _ P W true <;> rw [g] at e <;> cases e
  | repair =>
    simp only [Setting.step, Setting.onRepair] at e
    split_ifs at e
    · cases e
    · split at e
      · cases e; exact (st ‹_›).elim
      · cases e
      · exact (en e).elim
  | pairWith =>
    simp only [Setting.step, Setting.onPairWith] at e
    split at e
    · obtain ⟨_, -, ⟨⟩⟩ := map_ok e
    · cases e
/-- A signed commit is on the list of the view, and this list has the digest of the mark. -/
theorem signed {p : Party} {rq s o p'} (e : E.request p rq = (.ok (.commit (some s) o), p')) : ∃ v ∈ p'.view,
    E.sig p.sk p.disk.me "commit" (E.lambda v.list) = .ok s ∧ ∃ m ∈ p'.disk.mark, E.lambda m.1 = E.lambda v.list := by
  obtain ⟨t, -, q, st, g⟩ := last_step (I := Stays p) (refl p) (fun _ _ _ _ _ a g _ => trans a (stays_of g)) e
  obtain ⟨c, x, ws, rfl⟩ := commit_step g
  obtain ⟨a1, -, -, a4, -⟩ := st.head
  simp only [Setting.step, Setting.onCommit, Setting.onView] at g
  split at g
  swap; · cases g
  rename_i v hv
  by_cases c0 : E.Elsewhere q (E.lambda v.list)
  · rw [if_pos c0] at g; cases g
  rw [if_neg c0] at g
  by_cases c1 : q.Banned ∨ ∃ y ∈ c, ¬ E.Certifies q.disk.named (E.lambda v.list) y
  · rw [if_pos c1] at g; cases g
  rw [if_neg c1] at g
  by_cases c2 : x.length ≠ 5635 ∨ ¬ Fit 1 ws
  · rw [if_pos c2] at g; cases g
  rw [if_neg c2] at g
  have l : (if v.o₁ = some x then v else { v.forget with o₁ := some x }).list = v.list := by split_ifs <;> rfl
  obtain ⟨g1, rfl⟩ := Prod.mk.inj g
  obtain ⟨z, g2, g3⟩ := map_ok g1
  obtain ⟨rfl, -⟩ := Reply.commit.inj g3
  refine ⟨_, rfl, ?_⟩
  rw [l, ← a1, ← a4]
  split_ifs at g2 with k
  · obtain ⟨_, g4, ⟨⟩⟩ := map_ok g2
    exact ⟨g4, k⟩
  · cases g2
theorem committed_cases (j : ℕ) (y : Out Reply) : E.committed j y = [] ∨ ∃ s o, y.1 = .ok (.commit (some s) o) := by
  unfold Setting.committed
  split
  exacts [.inr ⟨_, _, rfl⟩, .inl rfl]

variable {c : ℕ} {log log' : List (ℕ × Bytes)} {Λ Λ' : Bytes}
theorem mono (h : log ⊆ log') : E.Quorum c log Λ → E.Quorum c log' Λ :=
  fun ⟨s, a, b⟩ => ⟨s, a, fun x m n g => h (b x m n g)⟩
/-- Two parties other than c have committed to Λ. -/
def Two (c : ℕ) (P : ℕ → Bytes → Prop) (Λ : Bytes) : Prop := ∃ i < 4, ∃ k < 4, i ≠ c ∧ k ≠ c ∧ i ≠ k ∧ P i Λ ∧ P k Λ
theorem two (hc : E.Quorum c log Λ) : Two c (fun i Λ => (i, Λ) ∈ log) Λ := by
  obtain ⟨s, ⟨⟨lt, nd⟩, n⟩, uf⟩ := hc
  let t := (s.filter fun y => E.Signed y.1 "commit" Λ y.2).map (·.1)
  have tn : t.Nodup := nd.sublist (List.filter_sublist.map _)
  have tl : 3 ≤ t.length := by rwa [List.length_map, ← List.countP_eq_length_filter]
  have tm (i) (h : i ∈ t.erase c) : i < 4 ∧ i ≠ c ∧ (i, Λ) ∈ log := by
    obtain ⟨ne, m⟩ := tn.mem_erase_iff.1 h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
    obtain ⟨k, g⟩ := List.mem_filter.1 hy
    exact ⟨lt y k, ne, uf y k ne (of_decide_eq_true g)⟩
  have el : 2 ≤ (t.erase c).length := by have := List.length_erase (a := c) (l := t); split_ifs at this <;> omega
  have en := tn.erase c
  generalize t.erase c = r at tm el en
  match r, el with
  | a :: b :: _, _ =>
    obtain ⟨a1, a2, a3⟩ := tm a (by simp)
    obtain ⟨b1, b2, b3⟩ := tm b (by simp)
    exact ⟨a, a1, b, b1, a2, b2, fun e => by simp [e] at en, a3, b3⟩

variable {C : Calls} {u : Purpose} {sk : ℕ → Bytes} {w : Lives}
theorem answer_eq {p : Party} {x rq} (e : Request.read x = some rq) : (E.answer p x).2 = (E.request p rq).2 := by
  simp only [Setting.answer, e]
theorem at_ {α : Type} {P : ℕ → α → Prop} {f : ℕ → α} {j p} (h : ∀ i < 4, i ≠ c → i ≠ j → P i (f i)) (g : P j p) :
    ∀ i < 4, i ≠ c → P i (update f j p i) := fun i a b => by
  by_cases e : i = j
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact h i a b e
theorem blank {j d p} (e : C.on j u (sk j) d = .ok p) : p.disk = d := by obtain ⟨-, rfl⟩ := Restart.on_ok e; rfl
/-- After a loss or a new draw the party has no commits, and its first life is over. -/
theorem lost {j x p} (e : C.afterLoss j u (sk j) x = .ok p ∨ ∃ d, C.redraw j u (sk j) d x = .ok p) :
    p.disk.commits = none ∧ p.disk.lost = true ∧ Reached C j u (sk j) (fun _ _ => True) p := by
  rcases e with e | ⟨d, e⟩
  · refine ⟨?_, ?_, .afterLoss e⟩ <;> obtain ⟨d, g, e⟩ := bind_ok e <;> rw [blank e]
    obtain ⟨-, -, -, k⟩ := Restart.head_sized g
    rw [k]; rfl
  · refine ⟨?_, ?_, .redraw e⟩ <;> unfold Calls.redraw at e <;> split_ifs at e with k <;> rw [blank e]
    · rfl
    · simp only [Disk.start]; exact decide_eq_true (by omega)
/-- The commits on the disk are a quorum. -/
def Backed (E : Setting) (c : ℕ) (log : List (ℕ × Bytes)) (p : Party) : Prop := ∀ m ∈ p.disk.commits, E.Quorum c log (E.lambda m.1)
theorem Backed.put {f : ℕ → Party} {j p} (h : ∀ i < 4, i ≠ c → Backed E c log (f i)) (s : log ⊆ log') (g : Backed E c log p) :
    ∀ i < 4, i ≠ c → Backed E c log' (update f j p i) :=
  at_ (P := fun _ p => Backed E c log' p) (fun i a b _ m hm => mono s (h i a b m hm)) fun m hm => mono s (g m hm)
theorem disks {wipes} (h : Runs C u sk c wipes w) : ∀ j < 4, j ≠ c → Backed (C.env u) c w.signed (w.party j) := by
  induction h with
  | start s => intro j a b m hm; obtain ⟨_, e⟩ := s j a b; rw [blank e] at hm; cases hm
  | @answer w j x rq y _ a b e hy uf ih =>
    refine Backed.put ih (List.subset_append_right ..) fun m hm => ?_
    have eq : y.2 = ((C.env u).answer (w.party j) x).2 := by rw [answer_eq e, hy]
    rcases (writesOnce_holds.backed (C.env u) (w.party j) x y.2 (eq ▸ List.mem_cons_self)).2 m hm with k | k
    · exact ih j a b m k
    · exact (uf m hm).elim (ih j a b m) fun g => ⟨_, k, g⟩
  | @other w j x p _ a b e ih =>
    refine Backed.put ih (List.Subset.refl _) fun m hm => ih j a b m ?_
    rcases e with rfl | rfl
    · rwa [finish_same] at hm
    · rwa [named_same] at hm
  | restore _ a b _ e ih => exact Backed.put ih (List.Subset.refl _) fun m hm => ih _ a b m (e ▸ hm)
  | loss _ a b e ih => exact Backed.put ih (List.Subset.refl _) fun m hm => by rw [(lost e).1] at hm; cases hm
  | wiped _ _ a b e ih => exact Backed.put ih (List.Subset.refl _) fun m hm => by rw [blank e] at hm; cases hm

/-- F holds the commits of first lives. -/
structure First (C : Calls) (u : Purpose) (c : ℕ) (w : Lives) (F : ℕ → Bytes → Prop) : Prop where
  once : ∀ i Λ Λ', F i Λ → F i Λ' → Λ = Λ'
  logged : ∀ i Λ, (i, Λ) ∈ w.signed → F i Λ ∨ Two c F Λ
  mark : ∀ i < 4, i ≠ c → ∀ Λ, F i Λ → (w.party i).disk.lost = false → ∃ m ∈ (w.party i).disk.mark, (C.env u).lambda m.1 = Λ
theorem First.two {F} (f : First C u c w F) (h : Two c (fun i Λ => (i, Λ) ∈ w.signed) Λ) : Two c F Λ := by
  obtain ⟨i, a, k, b, d, e, n, g, g'⟩ := h
  exact (f.logged i Λ g).elim (fun x => (f.logged k Λ g').elim (fun y => ⟨i, a, k, b, d, e, n, x, y⟩) id) id
theorem First.moved {F j p} (f : First C u c w F)
    (h : p.disk.lost = false → (w.party j).disk.lost = false ∧ ∀ m ∈ (w.party j).disk.mark, m ∈ p.disk.mark) (a : j < 4) (b : j ≠ c) :
    First C u c ⟨update w.party j p, w.signed⟩ F :=
  ⟨f.once, f.logged, at_ (P := fun i (p : Party) => ∀ Λ, F i Λ → p.disk.lost = false → ∃ m ∈ p.disk.mark, (C.env u).lambda m.1 = Λ) (fun i a b _ => f.mark i a b)
    fun Λ g l => let ⟨m, hm, e⟩ := f.mark j a b Λ g (h l).1; ⟨m, (h l).2 m hm, e⟩⟩
theorem stays {p q : Party} (s : Stays p q) (l : q.disk.lost = false) : p.disk.lost = false ∧ ∀ m ∈ p.disk.mark, m ∈ q.disk.mark :=
  ⟨s.head.2.2.2.2.2.1 ▸ l, s.mark⟩
theorem lives (S : ∀ j < 4, j ≠ c → C.Sound j u (sk j)) (h : Runs C u sk c False w) :
    (∀ j < 4, j ≠ c → Reached C j u (sk j) (fun _ _ => True) (w.party j)) ∧ ∃ F, First C u c w F := by
  induction h with
  | start s => exact ⟨fun j a b => let ⟨_, e⟩ := s j a b; .new e, fun _ _ => False, nofun, nofun, nofun⟩
  | @answer w j x rq y r a b e hy uf ih =>
    obtain ⟨re, F, f⟩ := ih
    have eq : y.2 = ((C.env u).answer (w.party j) x).2 := by rw [answer_eq e, hy]
    have st : Stays (w.party j) y.2 := eq ▸ (writesOnce_holds.stays _ _ x).1
    refine ⟨at_ (P := fun i p => Reached C i u (sk i) _ p) (fun i a b _ => re i a b) (.next (re j a b) ⟨x, .inl eq⟩ trivial), ?_⟩
    have f' := f.moved (stays st) a b
    rcases committed_cases (E := C.env u) j y with n | ⟨s, o, n⟩
    · exact ⟨F, by rw [n]; exact f'⟩
    have ey : (C.env u).request (w.party j) rq = (.ok (.commit (some s) o), y.2) := by rw [← hy, ← n]
    obtain ⟨v, hv, -, m, hm, em⟩ := signed ey
    have lg : (C.env u).committed j y = [(j, (C.env u).lambda v.list)] := by
      rw [show y = (.ok (.commit (some s) o), y.2) from Prod.ext n rfl]
      simp only [Setting.committed, Option.mem_def.1 hv]; rfl
    rw [lg]
    cases hc : (w.party j).disk.commits with
    | some k =>
      obtain ⟨v', hv', e'⟩ := (writesOnce_holds.bound _ _ _ _ _ ey k hc).1 trivial
      cases hv.symm.trans hv'
      have q := f.two (two (disks r j a b k hc))
      refine ⟨F, f'.once, fun i Λ g => ?_, f'.mark⟩
      rcases List.mem_cons.1 g with g | g
      · cases g; exact .inr (e' ▸ q)
      · exact f.logged i Λ g
    | none =>
      have iv := (Restart.reached (S j a b) (re j a b)).1
      have nl : (w.party j).disk.last = none := Option.eq_none_iff_forall_ne_some.2 fun l hl => by
        obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 (iv.both.2 (by simp [hl]))
        obtain ⟨k, hk, -⟩ := iv.ended l hl g hg
        rw [hc] at hk; cases hk
      have free : (w.party j).disk.lost = false := by
        have := (writesOnce_holds.needs _ _ _ _ _ ey).1
        exact Bool.eq_false_iff.2 fun l => this ⟨.inl l, nl⟩
      have old (Λ) (g : F j Λ) : Λ = (C.env u).lambda v.list := by
        obtain ⟨k, hk, ek⟩ := f.mark j a b Λ g free
        cases hm.symm.trans (st.mark k hk)
        rw [← ek, em]
      have up {Λ} : Two c F Λ → Two c (fun i Λ => F i Λ ∨ i = j ∧ Λ = (C.env u).lambda v.list) Λ :=
        fun ⟨i, a, k, b, d, e, n, g, g'⟩ => ⟨i, a, k, b, d, e, n, .inl g, .inl g'⟩
      refine ⟨fun i Λ => F i Λ ∨ i = j ∧ Λ = (C.env u).lambda v.list, ?_, fun i Λ g => ?_, fun i a' b' Λ g l => ?_⟩
      · rintro i Λ Λ' (g | ⟨rfl, rfl⟩) (g' | ⟨e', rfl⟩)
        exacts [f.once i _ _ g g', old _ (e' ▸ g), (old _ g').symm, rfl]
      · rcases List.mem_cons.1 g with g | g
        · cases g; exact .inl (.inr ⟨rfl, rfl⟩)
        · exact (f.logged i Λ g).imp .inl up
      · rcases g with g | ⟨rfl, rfl⟩
        · exact f'.mark i a' b' Λ g l
        · exact ⟨m, by simpa using hm, em⟩
  | @other w j x p _ a b e ih =>
    obtain ⟨re, F, f⟩ := ih
    have st : Stays (w.party j) p := by
      rcases e with rfl | rfl
      exacts [(writesOnce_holds.stays _ _ x).2.1, (writesOnce_holds.stays _ _ x).2.2]
    exact ⟨at_ (P := fun i p => Reached C i u (sk i) _ p) (fun i a b _ => re i a b) (.next (re j a b) ⟨x, .inr e⟩ trivial), F,
      f.moved (stays st) a b⟩
  | restore _ a b e d ih =>
    obtain ⟨re, F, f⟩ := ih
    exact ⟨at_ (P := fun i p => Reached C i u (sk i) _ p) (fun i a b _ => re i a b) (.restore e), F,
      f.moved (fun l => d ▸ ⟨l, fun _ => id⟩) a b⟩
  | loss _ a b e ih =>
    obtain ⟨re, F, f⟩ := ih
    exact ⟨at_ (P := fun i p => Reached C i u (sk i) _ p) (fun i a b _ => re i a b) (lost e).2.2, F,
      f.moved (fun l => by rw [(lost e).2.1] at l; cases l) a b⟩
  | wiped n => exact n.elim
end Single

open Single in
theorem oneList_holds : OneList where
  logged E j p rq s o p' e := by
    obtain ⟨v, hv, g, -⟩ := signed e
    exact ⟨_, by rw [e]; simp only [Setting.committed, Option.mem_def.1 hv]; rfl, g⟩
  one C u sk c w hc S h Λ Λ' q q' := by
    obtain ⟨-, F, f⟩ := lives S h
    obtain ⟨i, a, k, b, d, e, n, g, g'⟩ := f.two (two q)
    obtain ⟨i', a', k', b', d', e', n', h, h'⟩ := f.two (two q')
    rcases (by omega : i = i' ∨ i = k' ∨ k = i' ∨ k = k') with rfl | rfl | rfl | rfl
    exacts [f.once _ _ _ g h, f.once _ _ _ g h', f.once _ _ _ g' h, f.once _ _ _ g' h']
  disks _ _ _ _ _ _ h := disks h

end Refine.StatelessKeygen
