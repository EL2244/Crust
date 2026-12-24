import MoulinHelped.Proof.LinkKeepOpen
import MoulinHelped.Witness.PackedOnBytes.ReachZWalkReply
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte
open MoulinHelped.Approvals (Path Does hashOf keyOf)
open MoulinHelped.Linking.Keep (openRest short_parts)
variable {σ : Type} {o : Oracles} {h : Bytes → Dig} {L : Low σ o h} {w : Wires Tri} {s : σ} {pk : Sit → Bytes}

def s0 : Sit := ⟨0, by decide⟩
def s1 : Sit := ⟨1, by decide⟩
def s2 : Sit := ⟨2, by decide⟩
def s3 : Sit := ⟨3, by decide⟩
def s4 : Sit := ⟨4, by decide⟩
theorem sorted : (univ : Finset Sit).sort (· ≤ ·) = [s0, s1, s2, s3, s4] := by rw [Fin.sort_univ]; rfl
theorem sit (j : Sit) : j = s0 ∨ j = s1 ∨ j = s2 ∨ j = s3 ∨ j = s4 := by
  simpa [sorted] using (Finset.mem_sort (· ≤ ·)).2 (mem_univ j)
theorem on_zero : Tri.members 0 = univ := walk_on_zero
theorem notC (j : Sit) : j ∉ Tri.corrupt := Finset.notMem_empty j
theorem set_last {α : Type} (l : List α) (a b : α) : (l ++ [a]).set l.length b = l ++ [b] := by simp
theorem key_at (u : Keys pk) (j : Sit) : ((rosterOf pk).drop (4 + 1568 * (Tri.point j - 1))).take 1568 = pk j := by
  have cut (A B : Bytes) (e : rosterOf pk = A ++ (pk j ++ B)) (n : A.length = 4 + 1568 * (Tri.point j - 1)) :
      ((rosterOf pk).drop (4 + 1568 * (Tri.point j - 1))).take 1568 = pk j := by rw [e, List.drop_left' n, List.take_left' (u.2 j)]
  rcases sit j with rfl | rfl | rfl | rfl | rfl
  · exact cut [3, 5, 72, 1] (pk s1 ++ pk s2 ++ pk s3 ++ pk s4 ++ zeros 96) (by simp [rosterOf, sorted]) rfl
  · exact cut ([3, 5, 72, 1] ++ pk s0) (pk s2 ++ pk s3 ++ pk s4 ++ zeros 96) (by simp [rosterOf, sorted]) (by simp [u.2]; rfl)
  · exact cut ([3, 5, 72, 1] ++ pk s0 ++ pk s1) (pk s3 ++ pk s4 ++ zeros 96) (by simp [rosterOf, sorted]) (by simp [u.2]; rfl)
  · exact cut ([3, 5, 72, 1] ++ pk s0 ++ pk s1 ++ pk s2) (pk s4 ++ zeros 96) (by simp [rosterOf, sorted]) (by simp [u.2]; rfl)
  · exact cut ([3, 5, 72, 1] ++ pk s0 ++ pk s1 ++ pk s2 ++ pk s3) (zeros 96) (by simp [rosterOf, sorted]) (by simp [u.2]; rfl)
theorem rosters : Rosters := by
  intro σ o h L w s u r b d
  suffices Can L (act kit (.committee 0 d)) w s fun y w' s' => y = [] ∧ w' = { w with committees := [(0, d, hashOf h "cohort" [d])] } ∧
      L.core s' = L.core s ∧ L.Keeps 0 s s' from let ⟨_, _, s', p, a, b, c⟩ := this; ⟨s', a ▸ b ▸ p, c⟩
  refine can_get (can_calm0 (calm_hash _ _) fun y s₁ c k e => can_need ?_ (can_set (can_pure ⟨rfl, by rw [r, e], c, k⟩)))
  have n : #(Tri.members 0) = 5 := by rw [on_zero]; rfl
  rw [n]
  refine ⟨rfl, by simp [d, rosterOf, sorted, u.2, zeros], ?_, by simp [b], by simp [r], fun j _ => ?_⟩
  · have : (List.range 5).map (fun p => (d.drop (4 + 1568 * p)).take 1568) = [s0, s1, s2, s3, s4].map w.pk := by
      simp only [List.map_cons, List.map_nil, ← key_at u]; rfl
    rw [this]; exact (show [s0, s1, s2, s3, s4].Nodup by decide).map u.1
  · rw [if_neg (notC j)]; exact key_at u j
theorem waves : Waves := by
  intro σ o h L w s c l e m b z hl ha ht hr hm d
  suffices Can L (act kit (.sign c (encode [l.sid, counted [0], m, [2]]))) w s fun _ w' s' => ∃ l', w' = { w with links := w.links ++ [l'] } ∧
      L.core s' = z from let ⟨y, _, s', p, l', a, c⟩ := this; ⟨y, l', s', a ▸ p, c⟩
  have dec : decodeParts (encode [l.sid, counted [0], m, [2]]) = some [l.sid, counted [0], m, [2]] := decode_encode _ <| by
    have big : 2 ^ 101 < 2 ^ 2037 := Nat.pow_lt_pow_right (by norm_num) (by norm_num)
    refine (encode_length_le _ fun p u => ?_).trans_lt ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at u
      rcases u with rfl | rfl | rfl | rfl <;> refine lt_trans ?_ big
      exacts [by omega, by decide, by omega, by decide]
    · have : (counted [0]).length = 2 := rfl
      have two : ([2] : Bytes).length = 1 := rfl
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, this, two]
      have h1 : 256 + 64 + (256 + 2 + (256 + m.length + (256 + 1 + 0))) < 2 ^ 101 := by clear big; omega
      exact h1.trans big
  refine can_get ?_
  rw [hl]; dsimp only
  rw [dec, ha]; dsimp only
  obtain ⟨y, a, -⟩ := L.look s
  refine can_need ⟨rfl, by decide, Or.inr rfl, ht, Finset.mem_Icc.2 ⟨by decide, by decide⟩⟩ (can_down a ?_)
  refine can_calm0 (calm_hash _ _) fun _ s₂ c₂ _ _ => ?_
  obtain ⟨s₁, a₁, c₁, -⟩ := L.wave _ _ _ _ _ _ (c₂.symm ▸ d)
  rw [if_neg (by decide)]
  exact can_down a₁ (can_set (can_put _ _ _ fun _ _ _ s₃ c₃ _ _ =>
    ⟨_, congrArg (fun x => { w with links := x }) (set_last ..), c₃.trans c₁⟩))
variable (L w s) in
def Begun (j : Sit) (parts : List Bytes) (t : Task Tri) (b : Message Tri) (z : GameState Tri) (_ : Bytes) (w' : Wires Tri) (s' : σ) : Prop :=
  ∃ l, let c := (L.core s).1.runs.length
    w' = { w with links := w.links ++ [l] } ∧ L.core s' = z ∧ L.Keeps (if t.attempts = 0 then 4 else 0) s s' ∧
    l.party = j ∧ l.task = t ∧ l.parts = parts ∧ l.runBelow = .inl c ∧ l.first = c ∧ l.n = 0 ∧ l.attempts = 0 ∧ l.start = 0 ∧ l.last = b ∧ l.isOpen ∧
    l.nonce.length = 64 ∧ (L.picks → w.links.length < 256 → ∀ l' ∈ w.links, l'.nonce ≠ l.nonce) ∧ (t.attempts = 0 → ∀ i ≠ j, (l.sent i).1.length = 1568) ∧
    l.seeds.length = (if j ∈ t.rounders then t.candidates else 0) ∧ (∀ x ∈ l.seeds, L.named s' x) ∧ l.fast = false
theorem rest {j parts t keys b z} (S : Shape t) (ky : Keys w.pk) (r : w.committees = [(0, rosterOf w.pk, hashOf h "cohort" [rosterOf w.pk])])
    (tg : ((at' t 0).filter (j ∈ ·.senders t)).flatMap (·.targets t j) = if t.attempts = 0 then t.partyList.erase j else [])
    (room : t.attempts = 0 → 4 ≤ L.room s) (d : Does o (.start j t) (L.core s) (.sent b) z) :
    Can L (openRest kit w j parts t keys) w s (Begun L w s j parts t b z) := by
  unfold openRest
  obtain ⟨s₁, a₁, c₁, r₁, n₁⟩ := L.start _ _ _ _ _ d
  refine can_down (L.count s) (can_down a₁ ?_)
  refine can_calm0 (calm_sec' _ _) fun _ s₂ c₂ k₂ _ => ?_
  have len : (if t.attempts = 0 then t.partyList.erase j else []).length * 1 = if t.attempts = 0 then 4 else 0 := by
    split_ifs
    · rw [S.olds, List.length_erase_of_mem (by simp), sorted]; rfl
    · rfl
  erw [tg]
  refine can_calm (calm_mapM (n := 1) (V := fun i (x : Sit × Bytes × ℕ) _ => x.1 = i ∧ x.2.1.length = 1568) (fun _ _ _ _ _ => id) _ fun i _ => ?_)
    (by rw [len]; split_ifs with e; exacts [by have := room e; have := k₂.1; omega, Nat.zero_le _]) fun sent s₃ c₃ k₃ v => ?_
  · have : Tri.committee i = 0 := rfl
    rw [this, r]
    refine calm_need (by show List.length _ = 1568; erw [key_at ky i]; exact ky.2 i) ?_
    rw [if_neg (notC i)]
    refine calm_bind (n := 1) (m := 0) (calm_sec (.enc _) rfl) ?_
    rintro _ _ ⟨x, ⟨⟩, e⟩
    exact calm_pure fun _ _ => ⟨rfl, e⟩
  rw [len] at k₃
  have tail (s₄) (c₄ : L.core s₄ = L.core s₃) (k₄ : L.Keeps 0 s₃ s₄) : Can L (down (.sec .nonce) >>= fun nonce =>
      (List.range (if j ∈ t.rounders then t.candidates else 0)).mapM (fun _ => down (.sec .seed)) >>= fun seeds =>
      let c := (L.core s).1.runs.length
      let l : Link Tri := { party := j, task := t, parts := parts, runBelow := .inl c, first := c, keys := keys }
      let l := { l with nonce := nonce, seeds := seeds, sent := fun i => (sent.lookup i).getD ([], 0) }
      modify (fun s : Wires Tri => { s with links := s.links ++ [l] }) >>= fun _ => l.put w.links.length (.sent b)) w s₄ (Begun L w s j parts t b z) := by
    obtain ⟨ν, s₅, a₅, c₅, k₅, l₅, f₅⟩ : ∃ ν s₅, L.act (.sec .nonce) s₄ ν s₅ ∧ L.core s₅ = L.core s₄ ∧ L.Keeps 0 s₄ s₅ ∧ ν.length = 64 ∧
        (L.picks ∧ w.links.length < 256 → ν ∉ w.links.map (·.nonce)) := by
      by_cases p : L.picks ∧ w.links.length < 256
      · obtain ⟨ν, s₅, a, b, c, d, e, f⟩ := L.fresh p.1 s₄ (w.links.map (·.nonce)) (by simpa using p.2)
        exact ⟨ν, s₅, a, b, ⟨c.ge, d⟩, e, fun _ => f⟩
      · obtain ⟨ν, s₅, a, b, c, d, e⟩ := L.sec .nonce rfl s₄ (by simp)
        exact ⟨ν, s₅, a, b, ⟨by simpa using c, d⟩, e, fun q => (p q).elim⟩
    refine can_down a₅ (can_calm0 (calm_mapM0 (V := fun _ x N => N x) (fun _ _ _ _ a v => a _ v) _ fun _ _ => calm_sec .seed rfl)
      fun seeds s₆ c₆ k₆ v₆ => can_modify (can_put _ _ _ fun _ b' op s₇ c₇ k₇ e => ?_))
    obtain ⟨eb, go⟩ := e b rfl
    refine ⟨_, congrArg (fun x => { w with links := x }) (set_last ..), c₇.trans (c₆.trans (c₅.trans (c₄.trans (c₃.trans (c₂.trans c₁))))), ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, eb, go ⟨rfl, fun _ _ _ _ _ m => ?_, rfl, S.new, fun e => absurd e (show (0 : ℕ) ≠ 19 by decide)⟩, l₅,
      fun p p' l' m q => f₅ ⟨p, p'⟩ (List.mem_map.2 ⟨l', m, q⟩), fun z i ne => ?_,
      by simpa [cands_plain S.plain] using v₆.length_eq.symm, fun x m => ?_, rfl⟩
    · have := (((((show L.Keeps 0 s s₁ from ⟨r₁.ge, n₁⟩).trans k₂).trans k₃).trans k₄).trans k₅).trans (k₆.trans k₇)
      simpa using this
    · rw [S.echo 0 _ _ _ _ _ m, S.olds]; simp
    · rw [if_pos z] at v
      exact lookup_of (V := fun x : Bytes × ℕ => x.1.length = 1568) v i ((List.mem_erase_of_ne ne).2 (by simp [S.olds])) _
    · obtain ⟨n, u, rfl⟩ := List.getElem_of_mem m
      exact k₇.2 _ (v₆.get (v₆.length_eq ▸ u) u)
  dsimp only
  by_cases e : t.attempts = 0
  · rw [if_pos e]; exact can_calm0 (calm_sec' _ _) fun _ s₄ c₄ k₄ _ => tail s₄ c₄ k₄
  · rw [if_neg e]; exact tail s₃ rfl keeps_refl
theorem starts : Starts := by
  intro σ o h L w s j parts t b z ⟨ky, r, u⟩ room d
  suffices Can L (startRun kit j (encode parts)) w s (Begun L w s j parts t b z) from let ⟨y, _, s', p, l, a, c⟩ := this; ⟨y, l, s', a ▸ p, c⟩
  have hl (x p) : (hashOf h x p).length = 64 := List.length_ofFn
  have dec (p : List Bytes) (n : p.length ≤ 9) (v : ∀ x ∈ p, x.length ≤ 512) : decodeParts (encode p) = some p :=
    decode_encode _ ((short_parts n v).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num)))
  have ver : version.length = 10 := by decide
  have all : ((Tri.members 0).filter fun i => (counted [1, 2, 3, 4, 5]).tail.contains (.ofNat 256 (Tri.point i))) = univ := by
    rw [on_zero]; exact Finset.filter_true_of_mem fun i _ => by rcases sit i with rfl | rfl | rfl | rfl | rfl <;> rfl
  have nums : counted [1, 2, 3, 4, 5] = counted (((univ : Finset Sit).sort (· ≤ ·)).map Tri.point) := by rw [sorted]; rfl
  have de : decodeParts (encode parts) = some parts := by
    rcases u with ⟨rfl, -⟩ | ⟨name, key, keys, n, -, -, -, rfl, -⟩
    exacts [dec _ (by simp [keyTask]) (by simp [keyTask, hl, ver, counted, le]),
      dec _ (by simp [batchTask]) (by simp [batchTask, hl, ver, counted, le, n, Approvals.keyOf])]
  unfold startRun
  refine can_get ?_
  split
  swap
  · rename_i no
    rcases u with ⟨rfl, -⟩ | ⟨name, key, keys, -, -, -, -, rfl, -⟩ <;> exact (no _ _ _ _ _ _ _ de).elim
  rename_i ve kind K ro se na more e
  obtain rfl : parts = _ := Option.some.inj (de.symm.trans e)
  obtain ⟨rfl, rfl, rfl⟩ : ve = version ∧ ro = hashOf h "cohort" [rosterOf w.pk] ∧ se = counted [1, 2, 3, 4, 5] := by
    rcases u with ⟨v, -⟩ | ⟨name, key, keys, -, -, -, -, v, -⟩ <;> simp only [keyTask, batchTask, List.cons.injEq] at v <;>
      exact ⟨v.1, v.2.2.2.1, v.2.2.2.2.1⟩
  dsimp only
  split
  swap
  · rename_i no; exact (no 0 (by simp [r])).elim
  rename_i ρ hρ
  obtain rfl : ρ = 0 := by simpa [r] using hρ.symm
  rw [all]
  rcases u with ⟨v, rfl⟩ | ⟨name, key, keys, n, hm, f, a, v, rfl⟩
  · simp only [keyTask, List.cons.injEq, and_true, true_and] at v
    obtain ⟨rfl, rfl, rfl, rfl⟩ := v
    refine can_need ⟨rfl, rfl, on_zero.symm, nums⟩ (can_need rfl (rest (shape (.inl rfl)) ky r ?_ room d))
    simp [at', Task.rounds, Field.senders, Field.targets, Task.attempts, Task.partyList, Task.parties, on_zero]
  · simp only [batchTask, List.cons.injEq, and_true, true_and] at v
    obtain ⟨rfl, rfl, rfl, rfl⟩ := v
    have f' : w.stored.find? (fun y => y.2.1 = na ∧ y.2.2.1.committee = 0 ∧ (j ∈ (univ : Finset Sit) → y.1 = j)) = some (j, na, key, keys) := by
      rw [← f]; exact List.find?_congr fun x m => by simp [a x m, hm]
    rw [f']
    have kl : (counted [1, 2, 3]).tail.map (·.val) = [1, 2, 3] := by decide
    have ks : ([1, 2, 3] : List ℕ).toFinset.sort (· ≤ ·) = [1, 2, 3] := (List.toFinset_sort (· ≤ ·) (by decide)).2 (by decide)
    have kp : ((counted [1, 2, 3]).tail.map (·.val)).toFinset = ({1, 2, 3} : Finset ℕ) := by decide
    refine can_calm0 (calm_keyHash _) fun y s₁ c₁ k₁ e => can_need ⟨nums, by rw [kl, ks], e.symm⟩ (can_need rfl ?_)
    rw [kp]
    refine (rest (s := s₁) (shape (.inr ⟨key, hm, rfl⟩)) ky r ?_ (fun e => by simp [Task.attempts] at e) (c₁ ▸ d)).mono ?_
    · simp [at', Task.rounds, Field.targets, Task.attempts]
    · rintro _ _ s' ⟨l, v₁, v₂, v₃, v⟩
      exact ⟨l, v₁, v₂, by simpa using k₁.trans v₃, c₁ ▸ v⟩
end MoulinHelped.ByteMove.PkWit.R5.Walk
namespace MoulinHelped.ByteMove.PkWit.R5
theorem walks : Walks := ⟨Walk.rosters, Walk.starts, Walk.replies, Walk.waves⟩
end MoulinHelped.ByteMove.PkWit.R5
