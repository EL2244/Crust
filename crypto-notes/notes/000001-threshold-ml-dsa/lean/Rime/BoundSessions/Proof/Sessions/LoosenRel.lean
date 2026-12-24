import Rime.BoundSessions.Proof.Sessions.LoosenBase
open Common.Hop Rime.BoundSessions.Masked
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Function Shared.Games Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

abbrev Answers (ρ : Row) (W : World ρ.n) := (x : Ask (Gs ρ W) (Masked.Point ρ W)) → Ask.Reply Masked.Point.Ans x
def asks (g : (y : Y ρ W) → YAns ρ W y) (i : Fin ρ.n) (k : Fin ρ.n → Key) : Answers ρ W :=
  fun x => Hop.eval (fun z => g (.inr z)) (Dealt.serves (T := Lower ρ W) i k x)
def asksUp (g : (y : Y ρ W) → YAns ρ W y) (i : Fin ρ.n) (k : Fin ρ.n → Key) : Answers ρ W :=
  fun x => Hop.eval (pull g) (Dealt.serves (T := Upper ρ W) i k x)
def Noted.empty : Noted ρ W := ⟨fun _ => false, fun _ => none, fun _ => none⟩
def Ref (N : Noted ρ W) (n : ℕ) (u : Dig) : Bool → Prop
  | false => ∃ S hds, N.committed u = some (n, S, hds)
  | true => ∃ S ct, N.revealed u = some (n, S, ct)
structure Kept (τ : Answers ρ W) (γ : Group (Gs ρ W)) (a : Share (Gs ρ W)) (st : Masked.Link ρ W) (N : Noted ρ W)
    (lk : ℕ → Share.Masked.Link ρ W) : Prop where
  offered : N.offered = st.offered
  uncommitted : ∀ u, st.committed u = none ↔ N.committed u = none
  committed : ∀ u v S hds, st.committed u = some (v, S, hds) → ∃ n salt r, N.committed u = some (n, S, hds) ∧
    (lk n).other = some ((u, ⟨salt, S, (hds ·)⟩, r), none) ∧ v = Hop.eval τ (Masked.values γ a u (⟨salt, S, (hds ·)⟩, r))
  unrevealed : ∀ u, st.revealed u = none ↔ N.revealed u = none
  revealed : ∀ u v c, st.revealed u = some (v, c) → ∃ n z, N.revealed u = some (n, c.S, c.ssid) ∧
    (lk n).other = some ((u, z), some c) ∧ v = Hop.eval τ (Masked.values γ a u z)
def relink (s : Dealt.State (Upper ρ W)) (k : Fin ρ.n × ℕ × ℕ → Share.Masked.Link ρ W) : Lo ρ W :=
  ⟨s.rho, s.A, s.ks, s.star, s.img, s.shares, s.lost, s.group, k, s.log⟩
structure Tied (g : (y : Y ρ W) → YAns ρ W y) (s : Dealt.State (Upper ρ W)) (t : State ρ W)
    (lk : Fin ρ.n × ℕ × ℕ → Share.Masked.Link ρ W) : Prop where
  keys : ∀ i E k, s.shares i = some (E, k) → t.keys i = k
  linked : ∀ i l, (∃ γ E k, s.group = some γ ∧ s.shares i = some (E, k) ∧
    Kept (asksUp g i k) γ ⟨i, s.ks i, E⟩ (s.links (i, l)) (t.noted (i, l)) fun n => lk (i, n, 0)) ∨
    (s.links (i, l) = .empty ∧ t.noted (i, l) = .empty)
  below : ∀ i l n u c, Ref (t.noted (i, l)) n u c → n < t.next
  apart : ∀ i l n u c l' u' c', Ref (t.noted (i, l)) n u c → Ref (t.noted (i, l')) n u' c' → l = l' ∧ u = u' ∧ c = c'
def Agree (g : (y : Y ρ W) → YAns ρ W y) (s : Dealt.State (Upper ρ W)) (x : State ρ W × Lo ρ W) : Prop :=
  ∃ lk, x.2 = relink s lk ∧ Tied g s x.1 lk
abbrev upper (s : Dealt.State (Upper ρ W)) (i : Fin ρ.n) (l : ℕ × ℕ) (st : Masked.Link ρ W) (ns : List (Note (Gs ρ W))) :
    Dealt.State (Upper ρ W) := { s with links := update s.links (i, l) st, log := ns.map (i, ·) ++ s.log }
abbrev noting (t : State ρ W) (i : Fin ρ.n) (l : ℕ × ℕ) (N : Noted ρ W) (n : ℕ) : State ρ W :=
  { t with next := n, noted := update t.noted (i, l) N }

section
variable {τ : Answers ρ W} {γ : Group (Gs ρ W)} {a : Share (Gs ρ W)} {st st' : Masked.Link ρ W} {N N' : Noted ρ W}
  {lk lk' : ℕ → Share.Masked.Link ρ W}
theorem kept_empty : Kept τ γ a .empty .empty lk := ⟨rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, nofun,
  fun _ => ⟨fun _ => rfl, fun _ => rfl⟩, nofun⟩
theorem Kept.frame (h : Kept τ γ a st N lk) (off : N'.offered = st'.offered)
    (e : st'.committed = st.committed ∧ N'.committed = N.committed ∧ st'.revealed = st.revealed ∧ N'.revealed = N.revealed)
    (lks : ∀ n u c, Ref N n u c → (lk' n).other = (lk n).other) : Kept τ γ a st' N' lk' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨off, by rw [e1, e2]; exact h.uncommitted, fun u v S hds m => ?_, by rw [e3, e4]; exact h.unrevealed, fun u v c m => ?_⟩
  · obtain ⟨n, salt, r, x, y, z⟩ := h.committed u v S hds (e1 ▸ m)
    exact ⟨n, salt, r, e2 ▸ x, (lks n u false ⟨_, _, x⟩).trans y, z⟩
  · obtain ⟨n, w, x, y, z⟩ := h.revealed u v c (e3 ▸ m)
    exact ⟨n, w, e4 ▸ x, (lks n u true ⟨_, _, x⟩).trans y, z⟩
theorem Kept.commit (h : Kept τ γ a st N lk) {u o o'} (off : N'.offered = st'.offered)
    (e : st'.committed = update st.committed u o ∧ N'.committed = update N.committed u o' ∧ st'.revealed = st.revealed ∧
      N'.revealed = N.revealed)
    (lks : ∀ n u' c, Ref N n u' c → ¬ (u' = u ∧ c = false) → (lk' n).other = (lk n).other) (none_iff : o = none ↔ o' = none)
    (new : ∀ v S hds, o = some (v, S, hds) → ∃ n salt r, o' = some (n, S, hds) ∧
      (lk' n).other = some ((u, ⟨salt, S, (hds ·)⟩, r), none) ∧ v = Hop.eval τ (Masked.values γ a u (⟨salt, S, (hds ·)⟩, r))) :
    Kept τ γ a st' N' lk' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨off, fun u' => ?_, fun u' v S hds m => ?_, by rw [e3, e4]; exact h.unrevealed, fun u' v c m => ?_⟩
  · rw [e1, e2]
    by_cases q : u' = u
    · subst q; rwa [update_self, update_self]
    · rw [update_of_ne q, update_of_ne q]; exact h.uncommitted u'
  · rw [e1] at m; rw [e2]
    by_cases q : u' = u
    · subst q; rw [update_self] at m ⊢; exact new v S hds m
    · rw [update_of_ne q] at m ⊢
      obtain ⟨n, salt, r, x, y, z⟩ := h.committed u' v S hds m
      exact ⟨n, salt, r, x, (lks n u' false ⟨_, _, x⟩ fun w => q w.1).trans y, z⟩
  · obtain ⟨n, w, x, y, z⟩ := h.revealed u' v c (e3 ▸ m)
    exact ⟨n, w, e4 ▸ x, (lks n u' true ⟨_, _, x⟩ fun w => nomatch w.2).trans y, z⟩
theorem Kept.reveal (h : Kept τ γ a st N lk) {u o o'} (off : N'.offered = st'.offered)
    (e : st'.committed = st.committed ∧ N'.committed = N.committed ∧ st'.revealed = update st.revealed u o ∧
      N'.revealed = update N.revealed u o')
    (lks : ∀ n u' c, Ref N n u' c → ¬ (u' = u ∧ c = true) → (lk' n).other = (lk n).other) (none_iff : o = none ↔ o' = none)
    (new : ∀ v c, o = some (v, c) → ∃ n z, o' = some (n, c.S, c.ssid) ∧
      (lk' n).other = some ((u, z), some c) ∧ v = Hop.eval τ (Masked.values γ a u z)) :
    Kept τ γ a st' N' lk' := by
  obtain ⟨e1, e2, e3, e4⟩ := e
  refine ⟨off, by rw [e1, e2]; exact h.uncommitted, fun u' v S hds m => ?_, fun u' => ?_, fun u' v c m => ?_⟩
  · obtain ⟨n, salt, r, x, y, z⟩ := h.committed u' v S hds (e1 ▸ m)
    exact ⟨n, salt, r, e2 ▸ x, (lks n u' false ⟨_, _, x⟩ fun w => nomatch w.2).trans y, z⟩
  · rw [e3, e4]
    by_cases q : u' = u
    · subst q; rwa [update_self, update_self]
    · rw [update_of_ne q, update_of_ne q]; exact h.unrevealed u'
  · rw [e3] at m; rw [e4]
    by_cases q : u' = u
    · subst q; rw [update_self] at m ⊢; exact new v c m
    · rw [update_of_ne q] at m ⊢
      obtain ⟨n, w, x, y, z⟩ := h.revealed u' v c m
      exact ⟨n, w, x, (lks n u' true ⟨_, _, x⟩ fun w => q w.1).trans y, z⟩
end
section
variable {g : (y : Y ρ W) → YAns ρ W y} {s s' : Dealt.State (Upper ρ W)} {t : State ρ W}
  {lk lk' : Fin ρ.n × ℕ × ℕ → Share.Masked.Link ρ W} {γ : Group (Gs ρ W)} {i : Fin ρ.n} {E k}
theorem Tied.kept (h : Tied g s t lk) (hγ : s.group = some γ) (hs : s.shares i = some (E, k)) (l) :
    Kept (asksUp g i k) γ ⟨i, s.ks i, E⟩ (s.links (i, l)) (t.noted (i, l)) fun n => lk (i, n, 0) := by
  rcases h.linked i l with ⟨_, _, _, a, b, c⟩ | ⟨a, b⟩
  · cases hγ.symm.trans a; cases hs.symm.trans b; exact c
  · rw [a, b]; exact kept_empty
theorem Tied.idle (h : Tied g s t lk) (no : s.group = none ∨ s.shares i = none) (l) : t.noted (i, l) = .empty := by
  rcases h.linked i l with ⟨_, _, _, a, b, -⟩ | ⟨-, b⟩
  · rcases no with e | e
    · cases a.symm.trans e
    · cases b.symm.trans e
  · exact b
theorem Tied.keep (h : Tied g s t lk) {keys} (a : s'.links = s.links) (a' : s'.ks = s.ks) (b : ∀ γ, s.group = some γ → s'.group = some γ)
    (c : ∀ i y, s.shares i = some y → s'.shares i = some y) (d : ∀ i E k, s'.shares i = some (E, k) → keys i = k) :
    Tied g s' { t with keys := keys } lk :=
  ⟨d, fun i l => (h.linked i l).imp (fun ⟨γ, E, k, u, v, r⟩ => ⟨γ, E, k, b _ u, c _ _ v, by rw [a, a']; exact r⟩)
    fun r => by rw [a]; exact r, h.below, h.apart⟩
theorem Tied.touch (h : Tied g s t lk) (hγ : s.group = some γ) (hs : s.shares i = some (E, k)) {l st N ns n n' u c}
    (own : Kept (asksUp g i k) γ ⟨i, s.ks i, E⟩ st N fun m => lk' (i, m, 0)) (lks : ∀ y, y ≠ (i, n, 0) → lk' y = lk y)
    (alone : ∀ l' u' c', l' ≠ l → ¬ Ref (t.noted (i, l')) n u' c') (le : t.next ≤ n')
    (refs : ∀ m u' c', Ref N m u' c' → Ref (t.noted (i, l)) m u' c' ∧ m ≠ n ∨ m = n ∧ n < n' ∧ u' = u ∧ c' = c) :
    Tied g (upper s i l st ns) (noting t i l N n') lk' := by
  have at' (i' l') : (i', l') = (i, l) ∧ (noting t i l N n').noted (i', l') = N ∨
      (i', l') ≠ (i, l) ∧ (noting t i l N n').noted (i', l') = t.noted (i', l') := by
    by_cases q : (i', l') = (i, l)
    · exact .inl ⟨q, by rw [q]; exact update_self ..⟩
    · exact .inr ⟨q, update_of_ne q ..⟩
  refine ⟨h.keys, fun i' l' => ?_, fun i' l' m u' c' r => ?_, fun i' l₁ m u₁ c₁ l₂ u₂ c₂ r₁ r₂ => ?_⟩
  · rcases at' i' l' with ⟨q, e⟩ | ⟨q, e⟩ <;> rw [e]
    · cases q; exact .inl ⟨γ, E, k, hγ, hs, by simpa only [update_self] using own⟩
    · simp only [update_of_ne q]
      refine (h.linked i' l').imp_left fun ⟨γ', E', k', a, b, x⟩ => ⟨γ', E', k', a, b, x.frame x.offered ⟨rfl, rfl, rfl, rfl⟩
        fun m u' c' r => congrArg _ (lks _ ?_)⟩
      rintro ⟨⟩; exact alone l' u' c' (fun z => q (z ▸ rfl)) r
  · rcases at' i' l' with ⟨q, e⟩ | ⟨q, e⟩ <;> rw [e] at r
    · rcases refs _ _ _ r with o | ⟨rfl, o, -⟩
      exacts [(h.below _ _ _ _ _ o.1).trans_le le, o]
    · exact (h.below _ _ _ _ _ r).trans_le le
  · rcases at' i' l₁ with ⟨q₁, e₁⟩ | ⟨q₁, e₁⟩ <;> rcases at' i' l₂ with ⟨q₂, e₂⟩ | ⟨q₂, e₂⟩ <;> rw [e₁] at r₁ <;> rw [e₂] at r₂
    · cases q₁; cases q₂
      rcases refs _ _ _ r₁ with o₁ | ⟨x₁, -, y₁⟩ <;> rcases refs _ _ _ r₂ with o₂ | ⟨x₂, -, y₂⟩
      exacts [h.apart _ _ _ _ _ _ _ _ o₁.1 o₂.1, (o₁.2 x₂).elim, (o₂.2 x₁).elim, ⟨rfl, y₁.1.trans y₂.1.symm, y₁.2.trans y₂.2.symm⟩]
    · cases q₁
      rcases refs _ _ _ r₁ with o | ⟨rfl, -⟩
      exacts [h.apart _ _ _ _ _ _ _ _ o.1 r₂, (alone _ _ _ (fun z => q₂ (z ▸ rfl)) r₂).elim]
    · cases q₂
      rcases refs _ _ _ r₂ with o | ⟨rfl, -⟩
      exacts [h.apart _ _ _ _ _ _ _ _ r₁ o.1, (alone _ _ _ (fun z => q₁ (z ▸ rfl)) r₁).elim]
    · exact h.apart _ _ _ _ _ _ _ _ r₁ r₂
end

def pairsAt (g : (y : Y ρ W) → YAns ρ W y) (i : Fin ρ.n) (k : Fin ρ.n → Key) (j : Fin ρ.n) (u : Use) : u.Ans :=
  if j ≠ i ∧ j ∉ W.C then g (.inl (min i j, max i j, u)) else W.prf.use (k j) u
theorem asks_tag (g : (y : Y ρ W) → YAns ρ W y) (i k j u) (h : tagUse u) : asksUp g i k (.pair j u) = pairsAt g i k j u := by
  simp only [asksUp, pairsAt, Dealt.serves]
  split_ifs with h1 h2 h2
  · exact (eval_call _ _).trans (pull_tag g _ _ u h)
  · exact absurd ⟨h1.2.1, h1.2.2⟩ h2
  · exact absurd ⟨trivial, h2.1, h2.2⟩ h1
  · rfl
theorem asks_same (g : (y : Y ρ W) → YAns ρ W y) (i k) (x : Ask (Gs ρ W) (Masked.Point ρ W))
    (h : ∀ j u, x = .pair j u → tagUse u = false) : asksUp g i k x = asks g i k x := by
  rcases x with x | y | u | ⟨j, u⟩
  · rfl
  · rfl
  · rfl
  · simp only [asksUp, asks, Dealt.serves]
    split
    · exact pull_other g _ _ u (h j u rfl)
    · rfl
end Rime.BoundSessions.Loosen
