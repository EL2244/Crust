import Graupel.Moves.Proof.RareKeyLow
/-! # One call of a machine in two runs that differ by one hidden value -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Common Common.Hop
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {z : Aim L kem} {δ : Key} {g g' : Table L kem} {c : Cells L kem}
  {v v' : Vault L kem} {s : Seat L} {u : Under kem.CT} {x : PrfIn kem.CT} {h : Label L kem.CT} {l : List (Mark L kem.CT)}
  {κ : Pairs L kem} {Q : ℕ} {ρ : Room L} {ek : Seat L → kem.EK}

/-- Inputs whose values are no keys of the stores. -/
def Spent : PrfIn kem.CT → Prop | .pair .. | .stored .. | .coinKey .. => False | _ => True
theorem place_ne (n : ∃ h, Names z h) (o : Spent x) {I} : .inr (place I h x).1 ≠ z := by
  rintro rfl
  obtain ⟨h', n⟩ := n
  rcases place_cases I h x with e | ⟨_, y, _, e⟩ | ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, e⟩ | ⟨_, _, _, _, rfl, e⟩
  · rw [e] at n; cases h <;> cases x <;> first | exact n | exact o
  · rw [e] at n; cases y <;> exact n
  · rw [e] at n; exact n
  · rw [e] at n; exact n
  · exact o
theorem shift_append {p q : List (Aim L kem)} (o : ¬ (z ∈ p ∧ z ∈ q)) : shift z δ (p ++ q) = xor (shift z δ p) (shift z δ q) := by
  by_cases a : z ∈ p <;> by_cases b : z ∈ q <;> simp only [shift, List.mem_append, a, b, or_self, or_true, true_or, if_true, if_false, xor_zero]
  · exact absurd ⟨a, b⟩ o
  · rw [xor_comm, xor_zero]
theorem xor_swap (a b p q : Key) : xor (n := 32) (xor a p) (xor b q) = xor (xor a b) (xor p q) := by
  rw [xor_assoc, xor_assoc, ← xor_assoc p, xor_comm p, xor_assoc]
theorem mem_part {h'} (m : z ∈ part v s u x h') : ∃ h, v.label s u = some h ∧ z = .inr (place v.Inner h x).1 := by
  obtain ⟨h, i, e⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 (List.mem_filter.1 m).1)
  exact ⟨h, (Option.filter_eq_some_iff.1 i).1, e.symm⟩
theorem peek_coin (o : s ∉ v.fallen) (k a b) : peek g v s .hk k (.coinKey a b) = g (.own (.inr s)) := by
  rw [peek, aim_shut (h := .hk s) rfl ⟨o, o⟩]; rfl
/-- All that the comparison of one call needs. -/
structure Scene (z : Aim L kem) (δ : Key) (c : Cells L kem) (v v' : Vault L kem) (g g' : Table L kem) (l : List (Mark L kem.CT))
    (s : Seat L) (y : KeyCall L kem.CT) : Prop
    extends Level z δ c v v', Agree z δ g g' where
  names : ∃ h, Names z h
  honest : s ∉ v.fallen
  even : .odd ∉ l
  plain : ¬ Odd l v s y
  fits : ¬ Contra l z
namespace Scene
variable {y : KeyCall L kem.CT} (r : Scene z δ c v v' g g' l s y) (a : Sane κ Q ρ (v, l))
include r
theorem look (n : ∀ j, u = .held j → ¬ v.Stray s j) (o : Spent x) : look g' v' s u x = look g v s u x := by
  refine r.peek r.names r.toAgree ?_ fun _ _ _ => place_ne r.names o
  by_cases i : ∃ h ∈ v.label s u, v.Hidden h; · exact .inr i
  exact .inl (by rw [r.key, r.known n fun h j j' => i ⟨h, j, j'⟩, xor_zero])
theorem coin {me : Number} (o : ¬ (me.val < 128 ∧ v.Stray s s.2)) (j) (e : coinAt s me = (.held j : Under kem.CT)) : ¬ v.Stray s j := by
  unfold coinAt at e; split at e <;> cases e; exact fun p => o ⟨‹_›, p⟩
omit r in
theorem capsule {n me fresh k tid d} (r : Scene z δ c v v' g g' l s (.send n me fresh k tid d)) :
    capsule g' .own v' s ek me fresh k tid d = capsule g .own v s ek me fresh k tid d := by
  simp only [Rare.capsule, Caps.own, r.fallen, r.keys, r.look (x := .capsule me fresh k tid) (r.coin fun p => r.plain (.inl p)) trivial]
theorem ref {ref} (o : ∀ j, ref = .held j → ¬ v.Stray s j) (j) (e : refAt ref = (.held j : Under kem.CT)) : ¬ v.Stray s j := by
  cases ref <;> cases e; exact o _ rfl
theorem said : said g' .own v' s ek y = said g .own v s ek y := by
  cases y
  case link | keep => rfl
  case send => exact congrArg Prod.fst r.capsule
  case sign => exact r.look (fun _ e => by cases e; exact r.plain) trivial
  case draw => exact r.look (r.coin r.plain) trivial
  case point => exact r.look nofun trivial
  case tag => exact r.look (r.ref fun _ e => by subst e; exact r.plain) trivial
  case test t => exact congrArg (fun c : Key => decide (c = t)) (r.look (x := .tag _) (r.ref fun _ e => by subst e; exact r.plain) trivial)
include a
theorem pairs {n rid j} (o : j ≠ s.2) : pairs g' v' s n rid j = xor (pairs g v s n rid j) (shift z δ (part v s (.made n (newNo j))
    (.stored rid (min s.2 j) (max s.2 j)) (some (.pair s.1 (some rid) (min s.2 j) (max s.2 j))))) := by
  simp only [Rare.pairs, o, if_false, Rare.look]
  by_cases i : ∃ h ∈ v.label s (.made n (newNo j)), v.Hidden h
  · obtain ⟨h, i, i'⟩ := i
    obtain ⟨tid, lo, hi, b, e⟩ := a.link _ _ _ _ i
    refine r.moved r.toAgree i i' (x := .stored ..) id _ (by rcases e with rfl | rfl <;> exact fun _ => rfl) fun p => ⟨_, rfl, ?_⟩
    obtain ⟨h', q⟩ := r.names
    subst p
    rcases e with rfl | rfl <;> obtain ⟨rfl, q⟩ := q
    · exact ⟨rfl, q⟩
    · have : s.1 = b.1 := by rcases q with q | q <;> simp only [Label.ends, Prod.mk.injEq] at q; exacts [q.2 ▸ rfl, q.1 ▸ rfl]
      exact ⟨this ▸ rfl, this ▸ q⟩
  · have p : ∀ h ∈ v.label s (.made n (newNo j)), ¬ v.Hidden h := fun h j j' => i ⟨h, j, j'⟩
    rw [r.key, r.known (fun _ e => by cases e) p, xor_zero]
    exact r.unmoved r.names r.toAgree p (x := .stored ..) id _
omit r in
theorem halves {n me k tid got} (r : Scene z δ c v v' g g' l s (.link n me k tid got)) {y} (e : (v.ring s).sent n k = some y) :
    let h' := (turn F g .own (.key s ek (.link n me k tid got)) v).2.link s n k
    xor (peek g' v' s (.sent n k y.1) y.2 (half me k tid y.1 got me k)) (peek g' v' s (.got got) (opened .own v' s n me k tid got y) (half me k tid y.1 got k me)) =
    xor (xor (peek g v s (.sent n k y.1) y.2 (half me k tid y.1 got me k)) (peek g v s (.got got) (opened .own v s n me k tid got y) (half me k tid y.1 got k me)))
      (shift z δ (part v s (.sent n k y.1) (half me k tid y.1 got me k) h' ++ part v s (.got got) (half me k tid y.1 got k me) h')) := by
  intro h'
  have p := r.plain
  simp only [Odd, e, Option.isSome_some, true_and, not_forall, not_not] at p
  obtain ⟨d, p⟩ := p
  obtain ⟨me', tid', d', p', q⟩ := a.sent _ _ _ _ e
  obtain ⟨ne, -, same⟩ := a.seated (List.suffix_refl _) r.even p p'
  obtain rfl : d' = d := by rcases same with o | o; exacts [by cases o; rfl, absurd rfl o.1]
  have lab (o : v.dest s n k = some d') : h' = some (if me < k then .link tid y.1 got s d' else .link tid got y.1 d' s) := by
    simp [h', turn, Vault.after, e, o, put]
  have A : peek g' v' s (.sent n k y.1) y.2 (half me k tid y.1 got me k) = xor (peek g v s (.sent n k y.1) y.2 (half me k tid y.1 got me k))
      (shift z δ (part v s (.sent n k y.1) (half me k tid y.1 got me k) h')) := by
    by_cases i : ∃ h ∈ v.label s (.sent n k y.1), v.Hidden h
    · obtain ⟨h, i, i'⟩ := i
      obtain ⟨b, j, rfl⟩ := Option.map_eq_some_iff.1 i
      obtain rfl : b = d' := by rcases q with q | q <;> rw [q.1] at j <;> cases j; rfl
      refine r.moved r.toAgree i i' (x := .pair ..) id _ (fun _ => rfl) fun o => ⟨_, lab j, o ▸ ?_⟩
      by_cases o : me < k <;> simp [place, Names, o]
    · exact r.unmoved r.names r.toAgree (fun h j j' => i ⟨h, j, j'⟩) (x := .pair ..) id _
  have B : peek g' v' s (.got got) (opened .own v' s n me k tid got y) (half me k tid y.1 got k me) =
      xor (peek g v s (.got got) (opened .own v s n me k tid got y) (half me k tid y.1 got k me))
      (shift z δ (part v s (.got got) (half me k tid y.1 got k me) h')) := by
    rw [show opened .own v' s n me k tid got y = opened .own v s n me k tid got y from congrArg (kem.decaps · got) (r.dk s)]
    by_cases i : ∃ h ∈ v.label s (.got got), v.Hidden h
    · obtain ⟨h, i, i'⟩ := i
      obtain ⟨_, b, rfl, -⟩ := got_spec i
      refine r.moved r.toAgree i i' (x := .pair ..) id _ (fun _ => rfl) fun o => ?_
      obtain rfl : d' = b := not_not.1 fun w => r.fits ⟨_, _, _, _, _, _, _, _, o.symm, _, _, _, _, _, p, (k, d'), by simp, (k, b), by simp, rfl, w⟩
      refine ⟨_, lab (q.resolve_right fun w => i'.1 w.2).1, o ▸ ?_⟩
      rcases lt_or_gt_of_ne ne with w | w <;> simp [place, Names, w, w.not_gt]
    · exact r.unmoved r.names r.toAgree (fun h j j' => i ⟨h, j, j'⟩) (x := .pair ..) id _
  rw [A, B, shift_append ?_]
  · exact xor_swap ..
  rintro ⟨i, j⟩
  obtain ⟨_, i, e⟩ := mem_part i; obtain ⟨_, j, e'⟩ := mem_part j
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 i; obtain ⟨_, _, rfl, -⟩ := got_spec j
  cases e.symm.trans e'; exact ne rfl
end Scene
end Graupel.Reshare.Moves.Rare
