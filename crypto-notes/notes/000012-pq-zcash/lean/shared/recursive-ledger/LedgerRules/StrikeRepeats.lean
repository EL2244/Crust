import LedgerRules.LeakConverseLemmas
/-! Entries shown twice can be struck from two equal leaks. -/
set_option linter.deprecated false
namespace LedgerRules.Law.RepeatShowDrop
open LedgerRules.AllowedLeakage LedgerRules.Priv LedgerRules.Priv.TallyMatch LedgerRules.Exact LedgerRules.Exact.LeakUnfold List
def del {α} : Nat → Nat → Doc α → Doc α
  | n + 1, m, .cons a b => .cons a (del n m b) | 0, m + 1, .cons _ b => del 0 m b | _, _, d => d
theorem dm_del {α β} {R : α → β → Prop} {d d'} (h : DM R d d') : ∀ n m, DM R (del n m d) (del n m d') := by
  induction h with
  | cons a b _ i => intro n m; cases n; (cases m; exact .cons a b; exact i _ _); exact .cons a (i _ _)
  | w h => intro n m; cases n <;> cases m <;> exact .w h
  | n k => intro n m; cases n <;> cases m <;> exact .n k
  | nil => intro n m; cases n <;> cases m <;> exact .nil
  | set a b c => intro n m; cases n <;> cases m <;> exact .set a b c
def sh (k j : Nat) : Nm → Nm | .fresh i => .fresh (if k ≤ i then i + j else i) | x => x
def Sg (k j : Nat) (x y : Nm) : Prop := y = sh k j x
theorem sg_bij (k j) : Bij (Sg k j) := by
  rintro a _ b _ rfl rfl; refine ⟨congrArg _, fun e => ?_⟩
  cases a <;> cases b <;> first | exact e | (cases e; done) | skip
  simp only [sh, Nm.fresh.injEq] at e ⊢; split at e <;> split at e <;> omega
variable {f f' : Wd → Option Nm} {k0 j : Nat}
def NF (f : Wd → Option Nm) (d : D) : Prop := ∀ x ∈ d.words, ∀ j, f x ≠ some (.fresh j)
theorem NF.l {a b} (h : NF f (.cons a b)) : NF f a := fun x m => h x (mem_append_left _ m)
theorem NF.r {a b} (h : NF f (.cons a b)) : NF f b := fun x m => h x (mem_append_right _ m)
theorem cnt : ∀ (d : D) k j, (rename f d (k + j)).2 = (rename f d k).2 + j ∧ k ≤ (rename f d k).2
  | .w x, k, j => by cases e : f x <;> simp only [rename, e]; omega; exact ⟨trivial, Nat.le_refl _⟩
  | .n _, _, _ | .nil, _, _ => ⟨rfl, Nat.le_refl _⟩
  | .cons a b, k, j => by simp only [rename, (cnt a k j).1, (cnt b _ j).1]; exact ⟨trivial, Nat.le_trans (cnt a k j).2 (cnt b _ j).2⟩
  | .set d, k, j => cnt d k j
theorem kept {x y} (h : NF f (.w x)) (e : f x = some y) : Sg k0 j y y := by
  unfold Sg sh; split; exact absurd e (h x (.head _) _); rfl
theorem hi : ∀ (d : D) k, NF f d → k0 ≤ k → DM (Sg k0 j) (rename f d k).1 (rename f d (k + j)).1
  | .w x, k, h, l => by
    cases e : f x <;> simp only [rename, e]; exact .w (by simp [Sg, sh, l]); exact .w (kept h e)
  | .n _, _, _, _ => .n _ | .nil, _, _, _ => .nil
  | .cons a b, k, h, l => by simp only [rename, (cnt a k j).1]; exact .cons (hi a k h.l l) (hi b _ h.r (Nat.le_trans l (cnt a k 0).2))
  | .set d, k, h, l => (hi d k h l).toSet
theorem low : ∀ (d : D) k, NF f d → (rename f d k).2 ≤ k0 → DM (Sg k0 j) (rename f d k).1 (rename f d k).1
  | .w x, k, h, l => by
    cases e : f x <;> simp only [rename, e] at l ⊢; exact .w (by simp [Sg, sh]; omega); exact .w (kept h e)
  | .n _, _, _, _ => .n _ | .nil, _, _, _ => .nil
  | .cons a b, k, h, l => .cons (low a k h.l (Nat.le_trans (cnt b _ 0).2 l)) (low b _ h.r l)
  | .set d, k, h, l => (low d k h l).toSet
theorem skip (r : List D) : ∀ (m : List D) k, ∃ j, del 0 m.length (rename f (.list (m ++ r)) k).1 = (rename f (.list r) (k + j)).1 ∧ (rename f (.list (m ++ r)) k).2 = (rename f (.list r) (k + j)).2
  | [], k => ⟨0, by simp only [length_nil, nil_append, Nat.add_zero]; unfold del; rfl, rfl⟩
  | x :: m, k => by
    obtain ⟨j, a⟩ := skip r m (rename f x k).2; obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le (cnt (f := f) x k 0).2
    exact ⟨i + j, by rw [← Nat.add_assoc, ← e]; exact a⟩
theorem mid (m r : List D) : ∀ (a : List D) k, NF f (.list (a ++ r)) → ∃ k0 j, k ≤ k0 ∧ k0 ≤ (rename f (.list (a ++ r)) k).2 ∧
    (rename f (.list (a ++ (m ++ r))) k).2 = (rename f (.list (a ++ r)) k).2 + j ∧ DM (Sg k0 j) (rename f (.list (a ++ r)) k).1 (del a.length m.length (rename f (.list (a ++ (m ++ r))) k).1)
  | [], k, h => let ⟨j, x, y⟩ := skip (f := f) r m k; ⟨k, j, Nat.le_refl _, (cnt _ k 0).2, y.trans (cnt _ k j).1, by rw [nil_append, nil_append, length_nil, x]; exact hi _ k h (Nat.le_refl _)⟩
  | x :: a, k, h => let ⟨k0, j, p, q, u, v⟩ := mid m r a (rename f x k).2 (NF.r h); ⟨k0, j, Nat.le_trans (cnt x k 0).2 p, q, u, .cons (low x k (NF.l h) p) v⟩
theorem bij_comp {α β γ} {R : α → β → Prop} {S : β → γ → Prop} (a : Bij R) (b : Bij S) : Bij fun x z => ∃ y, R x y ∧ S y z :=
  fun _ _ _ _ ⟨_, p, q⟩ ⟨_, u, v⟩ => (a _ _ _ _ p u).trans (b _ _ _ _ q v)
theorem cut {a m r a' m' r' : List D} {k k'} (la : a'.length = a.length) (lm : m'.length = m.length) (n : NF f (.cons (.list (a ++ r)) k)) (n' : NF f' (.cons (.list (a' ++ r')) k'))
    {π} (B : Bij π) (h : DM π (rename f (.cons (.list (a ++ (m ++ r))) k) 0).1 (rename f' (.cons (.list (a' ++ (m' ++ r'))) k') 0).1) :
    ∃ ρ, Bij ρ ∧ (∀ x y, isF x = false → isF y = false → π x y → ρ x y) ∧ DM ρ (rename f (.cons (.list (a ++ r)) k) 0).1 (rename f' (.cons (.list (a' ++ r')) k') 0).1 := by
  have s : ∀ {k j x}, isF x = false → Sg k j x x := fun {_ _ x} h => by cases x <;> first | rfl | cases h
  obtain ⟨k0, j, _, q, u, v⟩ := mid m r a 0 n.l; obtain ⟨k1, i, _, q', u', v'⟩ := mid m' r' a' 0 n'.l
  refine ⟨_, bij_comp (bij_comp (sg_bij k0 j) B) (S := flip (Sg k1 i)) fun _ _ _ _ x y => (sg_bij k1 i _ _ _ _ x y).symm, fun x y u v p => ⟨y, ⟨x, s u, p⟩, s v⟩, ?_⟩
  simp only [rename, u, u'] at h ⊢
  have .cons h1 h2 := h
  exact .cons ((v.comp (dm_del h1 _ _)).comp (la ▸ lm ▸ v'.symm)) (((hi k _ n.r q).comp h2).comp (hi k' _ n'.r q').symm)
theorem dup_mid {α} [BEq α] [LawfulBEq α] {a m : List α} (r) (h : m ⊆ a) : (a ++ (m ++ r)).eraseDups = (a ++ r).eraseDups := by
  rw [eraseDups_append, eraseDups_append]; congr 2
  rw [removeAll, filter_append, filter_eq_nil_iff.2 fun x u => by simpa using h u]; rfl
theorem find_mid {α} {a m : List α} (r) (h : m ⊆ a) (p) : (a ++ (m ++ r)).find? p = (a ++ r).find? p := by
  simp only [find?_append]; cases e : a.find? p
  · rw [find?_eq_none.2 fun x u => find?_eq_none.1 e x (h u)]; rfl
  · rfl
variable {on : On} {C : List Role}
def pl : LEv → Bool | .oracle _ | .both (.oracle _) _ => false | _ => true
def e1 (on : On) (C : List Role) (x : LEv) : D := if !seen C x then .nil else AllowedLeakage.ev on C x
theorem step_pl {x} (h : pl x = true) (l) : stepE on C l x = l ++ [e1 on C x] := by
  unfold stepE e1; congr 3; split; cases h; cases h; rfl
theorem fold_pl : ∀ (M : List LEv) l, (∀ x ∈ M, pl x = true) → M.foldl (stepE on C) l = l ++ M.map (e1 on C)
  | [], _, _ => (append_nil _).symm
  | x :: M, l, h => by rw [foldl_cons, step_pl (h x (.head _)), fold_pl M _ fun y m => h y (.tail _ m)]; simp
theorem fold_mem : ∀ (A : List LEv) l, (A.foldl (stepE on C) l).length = l.length + A.length ∧ l ⊆ A.foldl (stepE on C) l ∧ ∀ x ∈ A, pl x = true → e1 on C x ∈ A.foldl (stepE on C) l
  | [], _ => ⟨rfl, Subset.refl _, nofun⟩
  | y :: A, l => let ⟨a, b, c⟩ := fold_mem A (stepE on C l y)
    ⟨by rw [foldl_cons, a]; simp [stepE]; omega, fun _ m => b (mem_append_left _ m), forall_mem_cons.2 ⟨fun p => b (by rw [step_pl p]; simp), c⟩⟩
/-- M repeats entries of A or is silent -/
structure Rep (A M r : List LEv) : Prop where
  pl : ∀ x ∈ M ++ r, pl x = true
  old : ∀ x ∈ M, x ∈ A ∨ x = .both .hid (.own 15) ∨ x = .hid ∨ ∃ t, x = .no t
theorem Rep.all {A M r} (h : Rep A M r) : ∃ k, all on C (A ++ r) = .cons (.list (es on C A ++ r.map (e1 on C))) k ∧
    all on C (A ++ (M ++ r)) = .cons (.list (es on C A ++ (M.map (e1 on C) ++ r.map (e1 on C)))) k ∧
    (all on C (A ++ (M ++ r))).words.contains = (all on C (A ++ r)).words.contains := by
  have a : es on C (A ++ r) = es on C A ++ r.map (e1 on C) := by rw [es, foldl_append, fold_pl _ _ fun x m => h.pl x (mem_append_right _ m)]; rfl
  have b : es on C (A ++ (M ++ r)) = es on C A ++ (M.map (e1 on C) ++ r.map (e1 on C)) := by rw [es, foldl_append, fold_pl _ _ h.pl, map_append]; rfl
  have wa : ∀ l : List D, (Doc.list l).words = l.flatMap Doc.words := fun l => by induction l <;> simp_all [Doc.list, Doc.words]
  have s : (M.map (e1 on C)).flatMap Doc.words ⊆ (es on C A).flatMap Doc.words := fun w m => by
    obtain ⟨_, u0, m⟩ := mem_flatMap.1 m; obtain ⟨x, u, rfl⟩ := mem_map.1 u0
    rcases h.old x u with o | rfl | rfl | ⟨t, rfl⟩; exact mem_flatMap.2 ⟨_, (fold_mem A []).2.2 x o (h.pl x (mem_append_left _ u)), m⟩; cases m; cases m
    have : ∀ r, (roleD r).words = [] := fun r => by cases r <;> rfl
    simp [e1, AllowedLeakage.ev, Doc.tup, Doc.list, Doc.words, apply_ite Doc.words, wa, flatMap_map, this] at m
  have t : ∀ {β} (g : LEv → List β) (q : LEv → Bool), g .hid = [] → g (.own 15) = [] → (∀ t, g (.no t) = []) → ((M.filter q).flatMap flat).flatMap g ⊆ ((A.filter q).flatMap flat).flatMap g := fun g q x y y' w m => by
    obtain ⟨z, u, m⟩ := mem_flatMap.1 m; obtain ⟨c, v, u⟩ := mem_flatMap.1 u
    rcases h.old c (mem_filter.1 v).1 with o | rfl | rfl | ⟨_, rfl⟩; exact mem_flatMap.2 ⟨z, mem_flatMap.2 ⟨c, mem_filter.2 ⟨o, (mem_filter.1 v).2⟩, u⟩, m⟩
    · simp only [flat, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at u; rcases u with rfl | rfl <;> simp_all
    · cases mem_singleton.1 u; simp_all
    · cases mem_singleton.1 u; simp_all
  have k : kno on C (A ++ (M ++ r)) = kno on C (A ++ r) := by
    have v : vis on C (A ++ (M ++ r)) = vis on C (A ++ r) := by
      simp only [vis, LeakUnfold.body, a, b, wa, flatMap_cons, flatMap_append, map_append, append_assoc]; exact dup_mid _ (map_subset _ s)
    have n : notes (A ++ (M ++ r)) = notes (A ++ r) := by
      simp only [notes, flatMap_append]; exact dup_mid _ (by simpa only [filter_eq_self.2 fun _ _ => rfl] using t notesOf (fun _ => true) rfl rfl fun _ => rfl)
    have p : paks C (A ++ (M ++ r)) = paks C (A ++ r) := by simp only [paks, filter_append, flatMap_append]; exact dup_mid _ (t _ _ rfl rfl fun _ => rfl)
    have g : ∀ p, (fees (A ++ (M ++ r))).find? p = (fees (A ++ r)).find? p := by
      simp only [fees, flatMap_append, map_append]; exact find_mid _ (map_subset _ (by simpa only [filter_eq_self.2 fun _ _ => rfl] using t plans (fun _ => true) rfl rfl fun _ => rfl))
    rw [kno, kno, v, n, p]; generalize fees _ = F at g; generalize fees _ = F' at g
    have o : ∀ v n a b, known.ok on v n F a b = known.ok on v n F' a b := fun v n a b => funext fun x => by
      induction x <;> simp_all [known.ok]
    simp only [known, o]
  refine ⟨_, by rw [LeakUnfold.all, LeakUnfold.body, a], by rw [LeakUnfold.all, LeakUnfold.body, b, k], funext fun w => ?_⟩
  simp only [LeakUnfold.all, LeakUnfold.body, a, b, k, Doc.words, wa, flatMap_cons, flatMap_append, contains_eq_mem, mem_append, decide_eq_decide]
  have := @s w; grind
theorem strike0 (S : Exact.Std on) {A M r A' M' r'} (h : Rep A M r) (h' : Rep A' M' r') (lm : M.length = A.length) (lm' : M'.length = A'.length) (lr : r'.length = r.length)
    {π} (B : Bij π) (e : DM π (leakN on C (A ++ (M ++ r))) (leakN on C (A' ++ (M' ++ r')))) : A'.length = A.length ∧ (∀ X, proper (leakN on C X) = true) ∧
    ∃ ρ, Bij ρ ∧ (∀ x y, isF x = false → isF y = false → π x y → ρ x y) ∧ DM ρ (leakN on C (A ++ r)) (leakN on C (A' ++ r')) := by
  have f : ∀ X, proper (all on C X) = true ∧ ∀ x ∈ (all on C X).words, okW x = true := fun X => by
    have := fine_all S C X; simpa only [fine, Bool.and_eq_true, List.all_eq_true] using this
  have n : ∀ X occ, NF (keep on occ) (all on C X) := by
    rintro X occ ⟨z, x⟩ m j e
    by_cases k : z = 3
    · subst k; obtain ⟨i, rfl⟩ : ∃ i, x = .cm i := by have := (f X).2 _ m; cases x <;> simp_all [okW]
      simp only [keep] at e; split at e <;> simp at e
    · rw [keep_std S _ k] at e; injection e with e; dsimp only at e; subst e; cases (f X).2 _ m
  obtain ⟨k, a, b, c⟩ := h.all (on := on) (C := C); obtain ⟨k', a', b', c'⟩ := h'.all (on := on) (C := C)
  simp only [leakN_eq C _ S] at e ⊢; rw [c, c', b, b'] at e
  generalize (all on C (A ++ r)).words.contains = o at e; generalize (all on C (A' ++ r')).words.contains = o' at e
  have l : ∀ A, (es on C A).length = A.length := fun A => (fold_mem A []).1.trans (Nat.zero_add _)
  have la : A'.length = A.length := by
    have .cons d _ := ((dm_rename _ _ 0).comp e).comp (dm_rename _ _ 0).symm
    have := all2_len (dm_list d); simp only [length_append, length_map, l] at this; omega
  have n1 := n (A ++ r) o; have n2 := n (A' ++ r') o'
  refine ⟨la, fun X => (rename_shape ..).2.trans (f X).1, ?_⟩
  rw [a] at n1 ⊢; rw [a'] at n2 ⊢
  exact cut (by rw [l, l, la]) (by simp only [length_map]; omega) n1 n2 B e
theorem strike (S : Exact.Std on) {A M r A' M' r'} (h : Rep A M r) (h' : Rep A' M' r') (lm : M.length = A.length) (lm' : M'.length = A'.length) (lr : r'.length = r.length)
    (e : SameLeak (number (leakN on C (A ++ (M ++ r)))) (number (leakN on C (A' ++ (M' ++ r'))))) : SameLeak (number (leakN on C (A ++ r))) (number (leakN on C (A' ++ r'))) :=
  let ⟨_, B, e⟩ := dm_number e; let ⟨_, p, _, b, _, d⟩ := strike0 S h h' lm lm' lr B e; same_of_bij b (dq_of_dm d (p _) (p _))
theorem mem_ren {y} (n : isF y = false) : ∀ (d : D) k, y ∈ (rename f d k).1.words ↔ ∃ x ∈ d.words, f x = some y
  | .w x, k => by
    cases e : f x <;> simp only [rename, e, Doc.words, mem_singleton, exists_eq_left]
    · exact ⟨fun q => (by rw [q] at n; cases n), nofun⟩
    · exact ⟨fun q => q ▸ rfl, fun q => (Option.some.inj q).symm⟩
  | .n _, _ | .nil, _ => by simp [rename, Doc.words]
  | .cons a b, k => by simp only [rename, Doc.words, mem_append, mem_ren n a, mem_ren n b, or_and_right, exists_or]
  | .set d, k => mem_ren n d k
theorem Rep.has (S : Exact.Std on) {A M r} (h : Rep A M r) {y} (n : isF y = false) : (leakN on C (A ++ (M ++ r))).words.contains y = (leakN on C (A ++ r)).words.contains y := by
  obtain ⟨_, _, _, c⟩ := h.all (on := on) (C := C)
  have k : ∀ x, x ∈ (LeakUnfold.all on C (A ++ (M ++ r))).words ↔ x ∈ (LeakUnfold.all on C (A ++ r)).words := fun x => by rw [← contains_iff_mem, ← contains_iff_mem]; exact congrFun c x ▸ .rfl
  rw [leakN_eq C _ S, leakN_eq C _ S, c, contains_eq_mem, contains_eq_mem, decide_eq_decide, mem_ren n, mem_ren n]; simp only [k]
end LedgerRules.Law.RepeatShowDrop
#print axioms LedgerRules.Law.RepeatShowDrop.strike
