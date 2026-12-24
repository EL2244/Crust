import Rime.Proof.OpenSessions.BoxRel
open Common.Hop
noncomputable section
namespace Rime.Sess.Box
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n} {α β γ : Type} (g : Table ℓ W) (C' : PieceSet (setting ℓ W))
theorem Le.maps {P : α → β → Prop} {D : α → Prop} {r : PMF γ} {f : γ → α} {f' : γ → β} (h : ∀ c ∈ r.support, D (f c) ∨ P (f c) (f' c)) :
    Le (r.map f) (r.map f') P D := Le.bind fun c hc => Le.pure (h c hc)
def Goal (x : Dealt.Call (Sig ℓ W)) (s s' : State ℓ W) (t : Held ℓ) : Prop :=
  Le (fixed g (answer (left ℓ W) C' x s)) (lawWith (host g) (answer caller C' x s') t)
    (fun a r => a.1 = r.1.1 ∧ Sync g C' a.2 (r.1.2, r.2)) fun a => Doom a.2
variable {g C'} {y : ℕ → Ghost ℓ W} {s : State ℓ W} {L : Links ℓ W} {lo won : Bool} {b : Tries.State ℓ}
theorem Core.sync (h : Core g C' y s L b) (lo won : Bool) : Sync g C' s (mirror C' s L lo b.bound.length, b, won) := ⟨y, L, lo, rfl, h⟩
theorem goal_s (h : Core g C' y s L b) (x) : Goal g C' (.s x) s (mirror C' s L lo b.bound.length) (b, won) := by
  show Le (fixed g (_ <$> (left ℓ W).h x s.kept)) (lawWith _ (_ <$> caller.h x (s.kept.at _)) _) _ _
  rw [with_map, same_h, fixed_map, PMF.map_comp]
  exact Le.maps fun _ _ => .inr ⟨rfl, h.sync ..⟩
theorem goal_f (h : Core g C' y s L b) (x) : Goal g C' (.f x) s (mirror C' s L lo b.bound.length) (b, won) := by
  show Le (fixed g (_ <$> fips x)) (lawWith _ (_ <$> above (Tries.Call.f x)) _) _ _
  rw [with_map, same_f, fixed_map, PMF.map_comp]
  exact Le.maps fun _ _ => .inr ⟨rfl, h.sync ..⟩
theorem goal_stay (h : Core g C' y s L b) {x r} (e : answer (left ℓ W) C' x s = pure (r, s))
    (e' : answer caller C' x (mirror C' s L lo b.bound.length) = pure (r, mirror C' s L lo b.bound.length)) :
    Goal g C' x s (mirror C' s L lo b.bound.length) (b, won) := by
  unfold Goal; rw [e, e']; exact Le.pure (.inr ⟨rfl, h.sync ..⟩)
theorem Body.of {G B} {s' : State ℓ W} (h : Body g C' G y s L B) (a : s'.rho = s.rho) (b : s'.A = s.A) (c : s'.img = s.img)
    (d : s'.shares = s.shares) (e : s'.log = s.log) (f : s'.kept = s.kept) (k : s'.links = s.links) : Body g C' G y s' L B :=
  ⟨a ▸ h.rho, b ▸ h.A, c ▸ h.img, d ▸ h.shares, e ▸ f ▸ h.binds, e ▸ h.few, e ▸ f ▸ h.entries, h.inj, k ▸ h.offers,
    d ▸ f ▸ k ▸ h.links, h.slots⟩
theorem goal_tries (h : Core g C' y s L b) : Goal g C' .tries s (mirror C' s L lo b.bound.length) (b, won) := by
  by_cases e : s.star = none
  · have e' : (mirror C' s L lo b.bound.length).star = none := by simp [mirror, e]
    show Le (fixed g (ite _ _ _)) (lawWith _ (ite _ _ _) _) _ _
    rw [if_pos e, if_pos e', with_map, fixed_map]
    show Le (PMF.map _ (fixed g (sample _))) (PMF.map _ (lawWith _ (_ <$> above Tries.Call.tries) _)) _ _
    rw [with_map, with_above]
    show Le _ (PMF.map _ (PMF.map _ (fixed _ (_ <$> Prog.via call (ite _ _ _))))) _ _
    rw [if_pos (h.star.trans e), via_self, fixed_map, fixed_map, fixed_draw, fixed_draw, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine Le.maps fun r _ => .inr ⟨by cases r <;> rfl, y, L, lo, by cases r <;> rfl, ?_⟩
    exact ⟨h.rho, h.A, rfl, h.key, h.lost, h.rows, h.rowed, h.all, h.good, h.idle, fun G x => (h.body G x).of rfl rfl rfl rfl rfl rfl rfl⟩
  · exact goal_stay h (if_neg e) (if_neg (by simpa [mirror] using e))
theorem mirror_star {x n} (e : s.star = some (some x)) : (mirror C' s L lo n).star = some (some (x.1, 0)) := by simp [mirror, e]
theorem star_mirror {x n} (e : (mirror C' s L lo n).star = some (some x)) : ∃ x, s.star = some (some x) := by
  rcases hs : s.star with _ | _ | x <;> simp_all [mirror]
theorem goal_deal (h : Core g C' y s L b) (img) : Goal g C' (.deal img) s (mirror C' s L lo b.bound.length) (b, won) := by
  by_cases e : ∃ x, s.star = some (some x) ∧ s.img = none
  · obtain ⟨x, e, e'⟩ := e
    have k : b.key = none := by rw [h.key, e']; rfl
    unfold Goal
    rw [answer_deal _ _ _ e e', answer_deal _ _ _ (mirror_star e) e', with_map]
    show Le (PMF.pure _) (PMF.map _ (lawWith _ (_ <$> above (Tries.Call.deal _)) _)) _ _
    rw [with_map, with_above]
    obtain ⟨_, _, _, _, _, _, _⟩ := b
    obtain rfl := h.star.trans e; obtain rfl := k; obtain rfl := h.A
    show Le _ (PMF.map _ (PMF.map _ (PMF.pure _))) _ _
    rw [PMF.pure_map, PMF.pure_map]
    refine Le.pure (.inr ⟨rfl, y, L, lo, rfl, h.rho, rfl, h.star, ?_, h.lost, h.rows, h.rowed, h.all, h.good, h.idle, fun G x => ?_⟩)
    · refine congrArg some ?_
      beta_reduce
      rw [← Finset.add_sum_erase _ _ (mem_univ C'), update_self]
      exact congrArg _ (sum_congr rfl fun C hC => (update_of_ne (ne_of_mem_erase hC) _ _).symm)
    · exact absurd ((h.body G x).img.symm.trans e') nofun
  · refine goal_stay h (answer_deal_none _ _ _ fun x a c => e ⟨x, a, c⟩) (answer_deal_none _ _ _ fun x a c => ?_)
    obtain ⟨x, a⟩ := star_mirror a; exact e ⟨x, a, c⟩
theorem goal_name (h : Core g C' y s L b) (gid vs) : Goal g C' (.name gid vs) s (mirror C' s L lo b.bound.length) (b, won) := by
  unfold Goal; rw [answer_name, answer_name]
  refine Le.pure (.inr ⟨rfl, ?_⟩)
  show Sync g C' (s.img.elim s _) (s.img.elim _ _, _)
  rcases e : s.img with _ | img
  · exact h.sync ..
  have c : (mirror C' s L lo b.bound.length).group = none ∧ (∀ i, Honest (G := setting ℓ W) i →
      ((mirror C' s L lo b.bound.length).shares i).isSome) ↔ s.group = none ∧ ∀ i, Honest (G := setting ℓ W) i → (s.shares i).isSome := by
    simp [mirror]
  show Sync g C' (named ..) (named .., _)
  unfold named
  by_cases c' : s.group = none ∧ ∀ i, Honest (G := setting ℓ W) i → (s.shares i).isSome
  · rw [if_pos c', if_pos (c.2 c')]
    obtain ⟨a1, a2, a3⟩ := h.idle c'.1
    refine ⟨y, L, lo, rfl, h.rho, h.A, h.star, h.key, h.lost, h.rows, h.rowed, h.all, h.good, nofun, fun G x => ?_⟩
    cases x
    refine ⟨rfl, rfl, e, c'.2, fun j S ct msg m => ?_, ?_, fun n z m => ?_, fun n m => ?_, fun l => ?_, fun l => ?_, fun l l' n m => ?_⟩
    · exact absurd (a1 ▸ m) List.not_mem_nil
    · exact (congrArg (fun l => #(sessionIds (G := setting ℓ W) l)) a1).le.trans (Nat.zero_le _)
    · simp [a2] at m
    · simp [a2] at m
    · rw [(a3 l).2]; exact (congrArg Link.offer (a3 l).1).symm
    · exact .inl ⟨by rw [(a3 l).2]; exact (congrArg Link.other (a3 l).1).symm, fun k c m => by simp [(a3 l).1] at m⟩
    · obtain ⟨k, c, m, -⟩ := m; simp [(a3 l).2] at m
  · rw [if_neg c', if_neg fun x => c' (c.1 x)]; exact h.sync ..

theorem scaled_add (a b : Pair) : scaled (a + b) = scaled a + scaled b := Prod.ext rfl (funext fun _ => mul_add ..)
theorem scaled_smul (n : ℕ) (a : Pair) : scaled (n • a) = n • scaled a :=
  Prod.ext rfl (funext fun i => by simp [scaled, mul_left_comm])
theorem scaled_sum {ι : Type} (t : Finset ι) (f : ι → Pair) : scaled (∑ i ∈ t, f i) = ∑ i ∈ t, scaled (f i) := by
  induction t using Finset.induction_on with
  | empty => exact Prod.ext rfl (funext fun _ => mul_zero _)
  | insert a t h ih => rw [sum_insert h, sum_insert h, scaled_add, ih]
theorem share_split (E : PieceSet (setting ℓ W) → Pair) (i : Parties ℓ) (S : Set ℓ W) :
    shareOf E i S = (setting ℓ W).weight i S.1 C'.1 • scaled (E C') + scaled (restOf C' E i S) := by
  rw [shareOf, ← Finset.add_sum_erase _ _ (mem_univ C'), restOf, scaled_sum]; simp only [scaled_smul]
theorem rest_congr {E E' : PieceSet (setting ℓ W) → Pair} (h : ∀ C ≠ C', E C = E' C) (i S) : restOf C' E i S = restOf C' E' i S :=
  sum_congr rfl fun C hC => by rw [h C (ne_of_mem_erase hC)]
theorem share_plain {E E' : PieceSet (setting ℓ W) → Pair} (h : ∀ C ≠ C', E C = E' C) {i S} (p : ¬ Hidden C' i S) :
    shareOf E i S = shareOf E' i S := by
  have w : (setting ℓ W).weight i S.1 C'.1 = 0 := if_neg p
  rw [share_split (C' := C'), share_split (C' := C'), w, zero_smul, zero_smul, rest_congr h]
theorem _root_.Rime.Sess.Hidden.mem {i : Parties ℓ} {S : Set ℓ W} (h : Hidden C' i S) : i ∈ S.1 ∧ i ∉ C'.1 := mem_sdiff.1 (mem_of_min h)
theorem share_hidden (E : PieceSet (setting ℓ W) → Pair) {i S} (x) (p : Hidden C' i S) :
    shareOf (withStar C' i E x) i S = scaled (x + restOf C' (withStar C' i E x) i S) := by
  have w : (setting ℓ W).weight i S.1 C'.1 = 1 := if_pos p
  rw [share_split (C' := C'), w, one_smul, scaled_add, withStar, if_neg (Hidden.mem p).2, update_self]
theorem blind_ne (i : Parties ℓ) (E) (C) (h : C ≠ C') : E C = blind C' i E C := by
  unfold blind; split
  · rfl
  · exact (update_of_ne h _ _).symm
theorem blind_star (i : Parties ℓ) (E x) : blind C' i (withStar C' i E x) = withStar C' i E 0 := by
  unfold blind withStar; split
  · rfl
  · exact update_idem ..
theorem checks_left (x : Pair) (j : Set ℓ W → ℕ) (e : Set ℓ W → Pair) (l : List (Set ℓ W)) :
    l.mapM (fun S => (S, ·) <$> (left ℓ W).check (j S) x (e S)) = pure (l.map fun S => (S, checkAt ℓ (ℓ.place (j S)) (scaled (x + e S)))) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ih]; rfl
theorem checks_right {x t} (z : Pair) (j : Set ℓ W → ℕ) (e : Set ℓ W → Pair) (l : List (Set ℓ W)) (hs : b.star = some (some x))
    (hk : b.key = some t) : let ok := fun S => checkAt ℓ (ℓ.place (j S)) (scaled (x.2 + e S))
    lawWith (host g) (l.mapM fun S => (S, ·) <$> (caller (W := W)).check (j S) z (e S)) (b, won) = .pure (l.map fun S => (S, ok S),
      { b with rows := b.rows ++ (l.filter ok).map fun S => (ℓ.place (j S), scaled (x.2 + e S)), lost := b.lost || !l.all ok }, won) := by
  intro ok
  induction l generalizing b with
  | nil => simp [with_pure]
  | cons a l ih =>
    have one : lawWith (host g) ((caller (W := W)).check (j a) z (e a)) (b, won) = .pure (ok a,
        if ok a then { b with rows := b.rows ++ [(ℓ.place (j a), scaled (x.2 + e a))] } else { b with lost := true }, won) := by
      obtain ⟨_, _, _, _, _, _, _⟩ := b; cases hs; cases hk
      refine (with_above ..).trans (congrArg PMF.pure ?_)
      show ((ite (ok a = true) _ _ : Bool × Tries.State ℓ).1, (ite (ok a = true) _ _ : Bool × Tries.State ℓ).2, won) = _
      cases ok a <;> rfl
    rw [List.mapM_cons, with_bind, with_map, one, PMF.pure_map, PMF.pure_bind, with_bind]
    rcases o : ok a with _ | _
    · rw [if_neg nofun, ih (by exact hs) (by exact hk), PMF.pure_bind, with_pure]; simp [o]
    · rw [if_pos rfl, ih (by exact hs) (by exact hk), PMF.pure_bind, with_pure]; simp [o]
theorem filter_snd (l : List α) (f : α → Bool) (h : ∀ a ∈ l, f a = true) :
    (l.map fun a => (a, f a)).filter Prod.snd = l.map fun a => (a, f a) :=
  List.filter_eq_self.2 fun a ha => by obtain ⟨S, hS, rfl⟩ := List.mem_map.1 ha; exact h S hS
theorem goal_load (h : Core g C' y s L b) (i E k) : Goal g C' (.load i E k) s (mirror C' s L lo b.bound.length) (b, won) := by
  by_cases e : ∃ x img, s.star = some (some x) ∧ s.img = some img
  swap
  · refine goal_stay h (answer_load_none _ _ _ _ _ fun x a => Option.eq_none_iff_forall_ne_some.2 fun img c => e ⟨x, img, a, c⟩)
      (answer_load_none _ _ _ _ _ fun x a => Option.eq_none_iff_forall_ne_some.2 fun img c => ?_)
    obtain ⟨x, a⟩ := star_mirror a; exact e ⟨x, img, a, c⟩
  obtain ⟨x, img, e, e'⟩ := e
  have sh : (mirror C' s L lo b.bound.length).shares i = none ↔ s.shares i = none := Option.map_eq_none_iff
  by_cases c : Honest (G := setting ℓ W) i ∧ s.shares i = none
  swap
  · exact goal_stay h ((answer_load _ _ _ _ _ e e').trans (if_neg c))
      ((answer_load _ _ _ _ _ (mirror_star e) e').trans (if_neg (by rwa [sh])))
  have ne : ∀ C ≠ C', withStar C' i E x.2 C = withStar C' i E 0 C := fun C hC => blind_star (C' := C') i E x.2 ▸ blind_ne i _ C hC
  unfold Goal
  rw [answer_load _ _ _ _ _ e e', answer_load _ _ _ _ _ (mirror_star e) e', if_pos c,
    if_pos (show Honest (G := setting ℓ W) i ∧ (mirror C' s L lo b.bound.length).shares i = none from ⟨c.1, sh.2 c.2⟩)]
  by_cases o : Open C' s img i (withStar C' i E x.2)
  swap
  · rw [if_neg o]; exact Le.dead _ fun a ha => by obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha; exact .inl rfl
  have o' : Open C' (mirror C' s L lo b.bound.length) img i (withStar C' i E 0) :=
    ⟨fun C a c => ne C c ▸ o.1 C a c, fun S a c => share_plain ne c ▸ o.2 S a c⟩
  rw [if_pos o, if_pos o', checks_left, with_map, checks_right _ _ _ _ (h.star.trans e) (by rw [h.key, e']; rfl), PMF.pure_map]
  refine Le.pure ?_
  simp only [← rest_congr ne, loaded]
  split
  swap
  · exact .inl (.inl rfl)
  rename_i ok
  have gr : s.group = none := Option.eq_none_iff_forall_ne_some.2 fun G x => by simpa [c.2] using (h.body G x).shares i c.1
  have old : ∀ p ∈ s.kept.rows, p.1 ≠ i := fun p hp z => by simpa [z, c.2] using h.rowed p hp
  simp only [List.all_map, List.all_eq_true, comp] at ok
  have fl := List.filter_eq_self.2 ok
  have fl' := filter_snd _ _ ok
  refine .inr ⟨rfl, y, L, lo, ?_, h.rho, h.A, h.star, h.key, ?_, ?_, ?_, ?_, h.good, h.idle, fun G x => absurd (gr.symm.trans x) nofun⟩
  · simp only [mirror]; congr 1; funext j
    by_cases z : j = i
    · subst z; simp [blind_star]
    · simp [update_of_ne z]
  · simpa [h.lost] using ok
  · simp only [fl, fl', List.map_append, List.map_map, h.rows]
    congr 1
    · exact List.map_congr_left fun p hp => by rw [update_of_ne (old p hp)]
    · refine List.map_congr_left fun S hS => ?_
      simp only [comp, update_self, Option.getD_some]
      rw [share_hidden E x.2 (mem_filter.1 (mem_toList.1 hS)).2]; rfl
  · intro p hp
    simp only [fl', List.map_map, List.mem_append, List.mem_map, comp] at hp
    rcases hp with hp | ⟨S, -, rfl⟩
    · simpa [update_of_ne (old p hp)] using h.rowed p hp
    · simp
  · intro j S z w
    simp only [fl', List.map_map, List.mem_append, List.mem_map, comp]
    by_cases c : j = i
    · subst c; exact .inr ⟨S, mem_toList.2 (mem_filter.2 ⟨mem_univ _, w⟩), rfl⟩
    · exact .inl (h.all j S (by simpa [update_of_ne c] using z) w)
end Rime.Sess.Box
