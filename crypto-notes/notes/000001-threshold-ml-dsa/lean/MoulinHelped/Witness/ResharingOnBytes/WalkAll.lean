import MoulinHelped.Proof.LinkKeepOpen
import MoulinHelped.Witness.ResharingOnBytes.BReply
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Hand.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.Approvals (Path Does hashOf keyOf)
open MoulinHelped.Linking.Keep (openRest short_parts)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low σ o h} {w : Wires Tri} {s : σ} {pk : Sit → Bytes}

def st (n : Fin 6) : Sit := n
theorem sort0 : (Tri.members 0).sort (· ≤ ·) = [st 0, st 1, st 2] := by
  rw [show Tri.members 0 = [st 0, st 1, st 2].toFinset by decide]; exact (List.toFinset_sort _ (by decide)).2 (by decide)
theorem sort1 : (Tri.members 1).sort (· ≤ ·) = [st 3, st 4, st 5] := by
  rw [show Tri.members 1 = [st 3, st 4, st 5].toFinset by decide]; exact (List.toFinset_sort _ (by decide)).2 (by decide)
theorem sit (j : Sit) : j = st 0 ∨ j = st 1 ∨ j = st 2 ∨ j = st 3 ∨ j = st 4 ∨ j = st 5 := by revert j; decide
theorem notC (j : Sit) : j ∉ Tri.corrupt := Finset.notMem_empty j
theorem set_last {α : Type} (l : List α) (a b : α) : (l ++ [a]).set l.length b = l ++ [b] := by simp
theorem key_at (u : Keys pk) (j : Sit) : ((rosterOf pk (Tri.committee j)).drop (4 + 1568 * (Tri.point j - 1))).take 1568 = pk j := by
  have cut (ρ) (A B : Bytes) (e : rosterOf pk ρ = A ++ (pk j ++ B)) (n : A.length = 4 + 1568 * (Tri.point j - 1)) :
      ((rosterOf pk ρ).drop (4 + 1568 * (Tri.point j - 1))).take 1568 = pk j := by rw [e, List.drop_left' n, List.take_left' (u.2 j)]
  let e (ρ : ℕ) : Bytes := .replicate 32 (.ofNat 256 ρ) ++ zeros 64
  rcases sit j with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cut 0 [3, 3, 72, 1] (pk (st 1) ++ pk (st 2) ++ e 0) (by simp [rosterOf, sort0, e]) rfl
  · exact cut 0 ([3, 3, 72, 1] ++ pk (st 0)) (pk (st 2) ++ e 0) (by simp [rosterOf, sort0, e]) (by simp [u.2]; rfl)
  · exact cut 0 ([3, 3, 72, 1] ++ pk (st 0) ++ pk (st 1)) (e 0) (by simp [rosterOf, sort0, e]) (by simp [u.2]; rfl)
  · exact cut 1 [3, 3, 72, 1] (pk (st 4) ++ pk (st 5) ++ e 1) (by simp [rosterOf, sort1, e]) rfl
  · exact cut 1 ([3, 3, 72, 1] ++ pk (st 3)) (pk (st 5) ++ e 1) (by simp [rosterOf, sort1, e]) (by simp [u.2]; rfl)
  · exact cut 1 ([3, 3, 72, 1] ++ pk (st 3) ++ pk (st 4)) (e 1) (by simp [rosterOf, sort1, e]) (by simp [u.2]; rfl)
theorem rosters {ρ : ℕ} (hρ : ρ = 0 ∨ ρ = 1) (u : Keys w.pk) (r : ∀ x ∈ w.committees, x.1 ≠ ρ ∧ x.2.1 ≠ rosterOf w.pk ρ) (b : w.barred = []) :
    let d := rosterOf w.pk ρ
    ∃ s', L.Makes (.committee ρ d) (w, s) (some []) ({ w with committees := (ρ, d, hashOf h "cohort" [d]) :: w.committees }, s') ∧ L.core s' = L.core s ∧
      L.Keeps 0 s s' := by
  intro d
  suffices Can L (MoulinHelped.act kit (.committee ρ d)) w s fun y w' s' => y = [] ∧ w' = { w with committees := (ρ, d, hashOf h "cohort" [d]) :: w.committees } ∧
      L.core s' = L.core s ∧ L.Keeps 0 s s' from let ⟨_, _, s', p, a, b, c⟩ := this; ⟨s', a ▸ b ▸ p, c⟩
  refine can_get (can_calm0 (calm_hash _ _) fun y s₁ c k e => can_need ?_ (can_set (can_pure ⟨rfl, by rw [e], c, k⟩)))
  have n : #(Tri.members ρ) = 3 := by rcases hρ with rfl | rfl <;> decide
  rw [n]
  refine ⟨rfl, by rcases hρ with rfl | rfl <;> simp [d, rosterOf, sort0, sort1, u.2, zeros], ?_, by simp [b], r, fun j m => ?_⟩
  · have : (List.range 3).map (fun p => (d.drop (4 + 1568 * p)).take 1568) = ((Tri.members ρ).sort (· ≤ ·)).map w.pk := by
      rcases hρ with rfl | rfl <;> simp only [sort0, sort1, List.map_cons, List.map_nil, ← key_at u] <;> rfl
    rw [this]; exact (sort_nodup ..).map u.1
  · rw [if_neg (notC j)]; have := key_at u j; rwa [(mem_filter.1 m).2] at this
def targets (t : Task Tri) (j : Sit) : List Sit := ((at' t 0).filter (j ∈ ·.senders t)).flatMap (·.targets t j)
theorem sends_target {t : Task Tri} (S : Shape t) {i j : Sit} (u : Sends t j i) : i ∈ targets t j := by
  obtain ⟨f, m, u⟩ := u
  obtain ⟨-, a, a', rfl⟩ := S.caps f m _ _ u
  have u := List.mem_filter.1 (show j ∈ List.filter _ _ from u)
  exact List.mem_flatMap.2 ⟨_, List.mem_filter.2 ⟨m, decide_eq_true u.1⟩, of_decide_eq_true u.2⟩
def Both (h : Bytes → Dig) (w : Wires Tri) : Prop := Keys w.pk ∧ let y (ρ) := hashOf h "cohort" [rosterOf w.pk ρ]
  w.committees = [(1, rosterOf w.pk 1, y 1), (0, rosterOf w.pk 0, y 0)] ∧ y 0 ≠ y 1
def Fresh (t : Task Tri) (parts : List Bytes) (c : ℕ) (j : Sit) (l : Link Tri) : Prop := l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.runBelow = .inl c ∧
  l.first = c ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = {} ∧ l.isOpen ∧ l.nonce.length = 64 ∧ l.seeds = [] ∧
  (∀ i, Sends t j i → (l.sent i).1.length = 1568) ∧ l.fast = false
variable (L w s) in
def Begun (j : Sit) (parts : List Bytes) (t : Task Tri) (z : GameState Tri) (_ : Bytes) (w' : Wires Tri) (s' : σ) : Prop :=
  ∃ l, w' = { w with links := w.links ++ [l] } ∧ L.core s' = z ∧ L.Keeps (targets t j).length s s' ∧ Fresh t parts (L.core s).1.runs.length j l
theorem rest {j parts t keys z} (S : Shape t) (b : Both h w) (room : (targets t j).length ≤ L.room s) (d : Does o (.start j t) (L.core s) (.sent {}) z) :
    Can L (openRest kit w j parts t keys) w s (Begun L w s j parts t z) := by
  unfold openRest
  obtain ⟨ky, r, -⟩ := b
  obtain ⟨s₁, a₁, c₁, r₁, n₁⟩ := L.start _ _ _ _ _ d
  refine can_down (L.count s) (can_down a₁ ?_)
  refine can_calm0 (calm_sec' _ _) fun _ s₂ c₂ k₂ _ => ?_
  refine can_calm (calm_mapM (n := 1) (V := fun i (x : Sit × Bytes × ℕ) _ => x.1 = i ∧ x.2.1.length = 1568) (fun _ _ _ _ _ => id) (targets t j) fun i _ => ?_)
    (by have := k₂.1; omega) fun sent s₃ c₃ k₃ v => ?_
  · have : (w.committees.lookup (Tri.committee i)).elim [] (·.1) = rosterOf w.pk (Tri.committee i) := by
      rw [r]; rcases sit i with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [this]
    refine calm_need (by show List.length _ = 1568; erw [key_at ky i]; exact ky.2 i) ?_
    rw [if_neg (notC i)]
    refine calm_bind (n := 1) (m := 0) (calm_sec (.enc _) rfl) ?_
    rintro _ _ ⟨x, ⟨⟩, e⟩
    exact calm_pure fun _ _ => ⟨rfl, e⟩
  dsimp only
  rw [if_pos S.tries, cands_plain S.plain, S.tries, ite_self]
  refine can_calm0 (calm_sec' _ _) fun _ s₄ c₄ k₄ _ => can_calm0 (calm_sec .nonce rfl) fun ν s₅ c₅ k₅ l₅ => ?_
  rw [List.range_zero, List.mapM_nil, pure_bind]
  refine can_modify (can_put2 _ _ _ fun _ b' op s₇ c₇ k₇ e => ?_)
  obtain ⟨eb, go, -⟩ := e _ rfl
  refine ⟨_, congrArg (fun x => { w with links := x }) (set_last ..), c₇.trans (c₅.trans (c₄.trans (c₃.trans (c₂.trans c₁)))), ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eb, go.trans (goes ⟨rfl, fun _ _ _ _ _ m => ?_, rfl, S.tries, fun _ _ m => ?_⟩), (show ν.length = 64 from l₅), rfl, fun i ne => ?_, rfl⟩
  · have := (((((show L.Keeps 0 s s₁ from ⟨r₁.ge, n₁⟩).trans k₂).trans k₃).trans k₄).trans k₅).trans k₇
    simpa using this
  · obtain ⟨R, e, v⟩ := S.first
    have m : _ ∈ at' t 0 := m
    rw [e] at m; rcases List.mem_cons.1 m with m | m
    · cases m
    · exact (v _ m (by rfl)).elim
  · have m : _ ∈ at' t 0 := m
    exact (S.nosum _ _ m).elim
  · exact lookup_of (V := fun x : Bytes × ℕ => x.1.length = 1568) v i (sends_target S ne) _
def Names (o : Oracles) (h : Bytes → Dig) (w : Wires Tri) (j : Sit) (parts : List Bytes) (t : Task Tri) : Prop :=
  let y (ρ) := hashOf h "cohort" [rosterOf w.pk ρ]
  Both h w ∧ (parts = keyTask (y 0) ∧ t = tK ∨ ∃ name key, name.length = 64 ∧ key.committee = 0 ∧ (∀ x ∈ w.stored, x.2.1 = name ∧ x.2.2.1 = key) ∧
    (∃ x ∈ w.stored, j ∈ Tri.members 0 → x.1 = j) ∧ parts = handTask (y 0) name (y 1) (Approvals.keyOf o h key.rho key.t) ∧ t = tH key)
theorem starts {j parts t z} (nm : Names o h w j parts t) (room : (targets t j).length ≤ L.room s) (d : Does o (.start j t) (L.core s) (.sent {}) z) :
    ∃ y l s', L.Makes (.start j (encode parts)) (w, s) (some y) ({ w with links := w.links ++ [l] }, s') ∧ L.core s' = z ∧
      L.Keeps (targets t j).length s s' ∧ Fresh t parts (L.core s).1.runs.length j l := by
  obtain ⟨b, u⟩ := nm
  obtain ⟨ky, r, ne⟩ := id b
  suffices Can L (startRun kit j (encode parts)) w s (Begun L w s j parts t z) from let ⟨y, _, s', p, l, a, c⟩ := this; ⟨y, l, s', a ▸ p, c⟩
  have hl (x p) : (hashOf h x p).length = 64 := List.length_ofFn
  have dec (p : List Bytes) (n : p.length ≤ 9) (v : ∀ x ∈ p, x.length ≤ 512) : decodeParts (encode p) = some p :=
    decode_encode _ ((short_parts n v).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have ver : version.length = 10 := by decide
  have de : decodeParts (encode parts) = some parts := by
    rcases u with ⟨rfl, -⟩ | ⟨name, key, n, -, -, -, rfl, -⟩
    exacts [dec _ (by simp [keyTask]) (by simp [keyTask, hl, ver, counted, le]),
      dec _ (by simp [handTask]) (by simp [handTask, hl, ver, n, Approvals.keyOf])]
  have home (ρ) (e : ρ = 0 ∨ ρ = 1) : (w.committees.find? (·.2.2 = hashOf h "cohort" [rosterOf w.pk ρ])).map (·.1) = some ρ := by
    rcases e with rfl | rfl <;> simp [r, ne.symm]
  unfold startRun
  refine can_get ?_
  split
  swap
  · rename_i no
    rcases u with ⟨rfl, -⟩ | ⟨name, key, -, -, -, -, rfl, -⟩ <;> exact (no _ _ _ _ _ _ _ de).elim
  rename_i ve kind K ro se na more e
  obtain rfl : parts = _ := Option.some.inj (de.symm.trans e)
  obtain ⟨rfl, rfl, all⟩ : ve = version ∧ ro = hashOf h "cohort" [rosterOf w.pk 0] ∧
      ((Tri.members 0).filter fun i => se.tail.contains (.ofNat 256 (Tri.point i))) = Tri.members 0 := by
    rcases u with ⟨v, -⟩ | ⟨name, key, -, -, -, -, v, -⟩ <;> simp only [keyTask, handTask, List.cons.injEq] at v <;>
      exact ⟨v.1, v.2.2.2.1, by rw [v.2.2.2.2.1]; decide⟩
  dsimp only
  rw [home 0 (.inl rfl)]
  dsimp only
  rw [all, sort0]
  rcases u with ⟨v, rfl⟩ | ⟨name, key, n, hm, a, ⟨x, mx, f⟩, v, rfl⟩
  · simp only [keyTask, List.cons.injEq, and_true, true_and] at v
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := v
    exact can_need ⟨rfl, rfl, rfl, rfl⟩ (can_need rfl (rest (shape (.inl rfl)) b room d))
  · simp only [handTask, List.cons.injEq, and_true, true_and] at v
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := v
    obtain ⟨x', f'⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := w.stored)
      (p := fun y => decide (y.2.1 = na ∧ y.2.2.1.committee = 0 ∧ (j ∈ Tri.members 0 → y.1 = j)))).2 ⟨x, mx, decide_eq_true ⟨(a x mx).1, (a x mx).2 ▸ hm, f⟩⟩)
    obtain rfl := (a x' (List.mem_of_find?_eq_some f')).2
    erw [f']
    simp only [show ((3 : Fin 256) : ℕ) = 3 from rfl]
    erw [home 1 (.inr rfl)]
    refine can_calm0 (calm_keyHash _) fun y s₁ c₁ k₁ e => can_need ⟨trivial, rfl, e.symm⟩ (can_need (by trivial) ?_)
    refine (rest (s := s₁) (shape (.inr ⟨_, hm, rfl⟩)) b (by have := k₁.1; omega) (c₁ ▸ d)).mono ?_
    rintro _ _ s' ⟨l, v₁, v₂, v₃, v⟩
    exact ⟨l, v₁, v₂, by simpa using k₁.trans v₃, c₁ ▸ v⟩
end MoulinHelped.ByteMove.Hand.Walk
