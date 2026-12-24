import RobustTables.Proof.Luck.TestingOrders

/-! # The tests of (A2): claims that end with no event pass the weights -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
namespace Tests
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats}
  {a : Name} {m : Named X.R} {n : p.Party → X.Keys} {x : Nonce p.seeds} {u u' : Both' Z} {ε : ℝ}

theorem goes_when {β : Type} {P : Prop} [Decidable P] {A : X.Work Unit} {k : Unit → X.Work β} {b : β}
    (h : Goes C C' Q key g Z (if ¬ P then A >>= k else k ()).run u (.ok b) u') :
    ∃ v, (P ∧ v = u ∨ Goes C C' Q key g Z A.run u (.ok ()) v) ∧ Goes C C' Q key g Z (k ()).run v (.ok b) u' := by
  rcases path_run_ite.1 h with ⟨-, h'⟩ | ⟨c, h'⟩
  · obtain ⟨_, v, h1, h2⟩ := path_ok_bind h'
    exact ⟨v, .inr h1, h2⟩
  · exact ⟨u, .inl ⟨not_not.1 c, rfl⟩, h'⟩
/-- The points of single keys give the true keys. -/
theorem keys_true (hk : Sound.Keeps) (fine : X.Fine C C' ε) {S : Finset p.Party} {z : p.Party → X.Keys} {v : Both' Z} (hS : p.f < #(S \ C))
    (h : Goes C C' Q key g Z (round S (.single a)).run u (.ok z) u') (i : Stands C key a m n x u.2)
    (h' : (∀ o ∈ owners a, Fits X.R.ptsK S (z · o)) ∧ v = u' ∨ Goes C C' Q key g Z (accounts S fun j => .inl (.keys a (z j))).run u' (.ok ()) v) :
    ∀ o ∈ owners a, valueAt X.R.ptsK 0 S (z · o) = g.keys a o := fun o ho => by
  have sh := shares_key fine.ok fine.card n a (g.keys a) o
  rw [if_pos ho] at sh
  refine value_true (hS.trans_le (card_le_card sdiff_subset)) sh ?_
  rcases h' with ⟨f, -⟩ | h'
  · obtain ⟨y, hy, e⟩ := goes_round h
    have := ord_round (I := Stands C key a m n x) (P := fun j (y : Option X.Keys) => ∀ k ∈ y, k = keyPoints C' n a (g.keys a) j)
      (fun j s y t i h => ⟨i.plays hk fine h, i.points ▸ plays_single h⟩) hy i
    exact fits_true sdiff_subset hS sh (f o ho) fun j hj => by rw [this j hj (z j) (e j (mem_sdiff.1 hj).1)]
  · intro j hj
    obtain ⟨t, it, _, hz, e⟩ := goes_accounts hk fine h' (i.goes hk fine h) j hj
    obtain ⟨k, hk', rfl⟩ := mem_fixed_map.1 hz
    rw [mem_keys.1 hk', it.points] at e
    rw [e]
theorem goes_examine (hk : Sound.Keeps) (fine : X.Fine C C' ε) {S : Finset p.Party} {K r c y} (hS : p.f < #(S \ C)) (mem : members a ⊆ S)
    (hy : ∀ j ∈ S \ C, y j = sums C' m n a x.x x.mask (g.keys a) (g.early (.blend a K r)) j)
    (h : Goes C C' Q key g Z (examine S K r a m.slot c y).run u (.ok ()) u') (i : Stands C key a m n x u.2) :
    Passes a c (claimed C' m a x.x x.mask (g.keys a)) (g.keys a) (g.early (.blend a K r)) := by
  obtain ⟨w, v, h1, h2⟩ := path_ok_bind h
  obtain ⟨rfl, rfl⟩ := ord_early (goes_orders h1)
  obtain ⟨v₁, h3, h4⟩ := goes_when h2
  have i₁ : Stands C key a m n x v₁.2 := h3.elim (fun e => e.2 ▸ i) fun h => i.goes hk fine h
  have all : ∀ j ∈ S, y j = sums C' m n a x.x x.mask (g.keys a) (g.early (.blend a K r)) j := by
    rcases h3 with ⟨f, -⟩ | h3
    · exact sums_true fine.ok fine.card m n a _ _ _ _ sdiff_subset hS hy f
    · intro j hj
      obtain ⟨t, it, _, hz, e⟩ := goes_accounts hk fine h3 i j hj
      obtain ⟨k, hk', rfl⟩ := mem_fixed_map.1 hz
      rw [mem_trueSums.1 hk', it.at', it.points, it.nonce] at e
      exact e
  obtain ⟨_, v₂, h5, h6⟩ := path_ok_bind h4
  obtain ⟨nm, -, rfl⟩ := path_raise h5
  refine ⟨fun j hj => meets_true (C' := C') fine.ok m n a _ _ _ _ ?_, ?_⟩
  · rw [← all j (mem hj)]
    exact by_contra fun c => notMem_empty j (nm ▸ mem_filter.2 ⟨hj, c⟩)
  rcases path_run_ite.1 h6 with ⟨-, h7⟩ | ⟨d, -⟩
  · obtain ⟨z, v₃, h8, h9⟩ := path_ok_bind h7
    obtain ⟨v₄, h10, h11⟩ := goes_when h9
    have kt := keys_true hk fine hS h8 i₁ h10
    obtain ⟨nm', -, -⟩ := path_raise h11
    refine .inl fun j hj => ?_
    have : ¬ ((c j).η ≠ valueAt X.R.ptsK 0 S (z · (.inl j)) ∨ ∃ l ∈ (members a).erase j, (c j).keys l ≠ valueAt X.R.ptsK 0 S (z · (.inr s(j, l)))) :=
      fun c => notMem_empty j (nm' ▸ mem_filter.2 ⟨hj, c⟩)
    push Not at this
    exact ⟨this.1.trans (kt _ (owns_left a hj)), fun l hl => (this.2 l hl).trans (kt _ (owns_right a hj hl))⟩
  · push Not at d
    refine .inr ⟨d.1, Eq.trans ?_ d.2⟩
    exact (value_true (hS.trans_le (card_le_card sdiff_subset)) (shares_four fine.ok fine.card m n a x.x x.mask (g.keys a) _)
      fun j hj => by rw [all j hj]).symm
/-- A loop that ends with no event has run each of its steps so, from a state that keeps the facts. -/
theorem goes_forM (hk : Sound.Keeps) (fine : X.Fine C C' ε) {f : Name → X.Work Unit} {l : List Name} {b : Name} (hb : b ∈ l)
    (h : Goes C C' Q key g Z (l.forM f).run u (.ok ()) u') (i : Stands C key a m n x u.2) :
    ∃ v v', Stands C key a m n x v.2 ∧ Goes C C' Q key g Z (f b).run v (.ok ()) v' := by
  induction l generalizing u with
  | nil => exact nomatch hb
  | cons c l ih =>
    obtain ⟨_, v, h1, h2⟩ := path_ok_bind (c := f c) (f := fun _ => l.forM f) h
    rcases List.mem_cons.1 hb with rfl | hb
    exacts [⟨u, v, i, h1⟩, ih hb h2 (i.goes hk fine h1)]
theorem goes_testing (hk : Sound.Keeps) (fine : X.Fine C C' ε) {b K slot o r} (hK : a ∈ K) (ha : a ∈ X.attempts b) (sl : slot a = m.slot)
    (ch : ∀ K' ∈ u.2.1.chosen b, K' = K) (h : Goes C C' Q key g Z (testing b K slot o r).run u (.ok ()) u') (i : Stands C key a m n x u.2) :
    Passes a (fun j => ((o j).2 a).2) (claimed C' m a x.x x.mask (g.keys a)) (g.keys a) (g.early (.blend a K r)) := by
  have bt : X.batch (.attempt a) = b := by
    obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 ha
    cases y <;> simp only [reduceCtorEq, Option.some.injEq] at e
    exact ((fine.ok.items b).2 _).1 (e ▸ hy)
  have hS : p.f < #(X.crew b \ C) := by
    have h1 := fine.ok.crews b; have h2 := fine.ok.holders.2.1; have h3 := card_le_card fine.sub; have h4 := fine.card
    have h5 := le_card_sdiff C (X.crew b); omega
  obtain ⟨y, v, h1, h2⟩ := path_ok_bind h
  obtain ⟨z, hz, e⟩ := goes_round h1
  have hy := ord_round (I := fun s => Stands C key a m n x s ∧ ∀ K' ∈ s.1.chosen (X.batch (.attempt a)), K' = K)
    (P := fun j (y : Option (Name → X.Sums)) => ∀ z ∈ y, z a = sums C' m n a x.x x.mask (g.keys a) (g.early (.blend a K r)) j)
    (fun j s y t i h => honest_sums hk fine hK h i) hz ⟨i, bt ▸ ch⟩
  obtain ⟨w, w', iw, hw⟩ := goes_forM hk fine (mem_toList.2 hK) h2 (i.goes hk fine h1)
  rw [sl] at hw
  exact goes_examine hk fine hS (bt ▸ (fine.ok.panels a).2.2) (fun j hj => hy j hj _ (e j (mem_sdiff.1 hj).1)) hw iw
end Tests
open Tests

/-- **If the tests of (A2) end with no event, the claims pass the weights.** -/
theorem testing_of (hk : Sound.Keeps) : Testing := by
  intro p X C C' Q ε key Z g H ν fine b K slot roots o s ⟨N, u, T⟩ a w lk ch hK ha hw r hr e
  obtain ⟨m, nm, sl⟩ := lk.named a ha
  have h1 := (mem_onMove C C' Q key _).1 ((mem_onOrder C C' Q key _).1 hr)
  have h2 : Goes C C' Q key (laid Firmly g r.2.2.2) Z (testing b K slot o s).run (N, u) r.1 (r.2.1, r.2.2.1) :=
    path_serve.1 (mem_fixed_serve.1 (mem_fixed_laid h1 (Grown.refl _)))
  have := goes_testing hk fine hK ha sl ch (e ▸ h2) ⟨lk.sane, nm, rfl, rfl⟩
  have e1 : Fixed.keys (laid Firmly g r.2.2.2) a = g.keys a := if_pos trivial
  have e2 : Fixed.early (laid Firmly g r.2.2.2) (.blend a K s) = w := by
    have t : r.2.2.2 (fore (.blend a K s)) = some w := grown_mixed h1 _ _ hw
    refine (if_neg (c := Firmly (fore (.blend a K s))) id).trans ?_
    rw [t]; rfl
  rw [e1, e2] at this
  have e3 : u.1.at' (some (.attempt a)) = m := by simp only [Front.at']; rw [show u.1.names _ = some m from nm]; rfl
  unfold Fixed.truth
  rwa [e3]

end RobustTables.Luck
