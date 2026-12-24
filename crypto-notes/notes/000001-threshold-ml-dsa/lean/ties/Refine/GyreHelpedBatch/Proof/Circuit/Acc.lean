import Refine.GyreHelpedBatch.Proof.Circuit.Consts
/-! # A build, show by show -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

open Aeneas.Std.WP
variable {κ : ℕ} {t : Fq} {A : Mat} {kid : Bytes} {τ : ℕ → Fq} {an : Ans κ} {r ph ph' : ℕ} {x₀ x : circuit.Attempts}
  {v : alloc.vec.Vec shows.Show} {l : List Nm} {s : shows.Show}
/-- States with one core differ in the lists that keep points and in the places of the round alone. -/
theorem core_eq (h : core x = core x₀) : x = { x₀ with dests := x.dests, trit_square := x.trit_square, test_square := x.test_square, test_a := x.test_a, sums := x.sums, times := x.times, xi := x.xi, r := x.r, short := x.short, form := x.form, e := x.e } := by
  cases x; cases x₀
  simp only [core, circuit.Attempts.mk.injEq, true_and] at h ⊢
  exact h
theorem Fix.core (h : Fix κ t A kid x₀) (hc : core x = core x₀) (hs : ∀ F, (fld x F).length = (fld x₀ F).length) :
    Fix κ t A kid x := by
  have e := core_eq hc
  exact ⟨h.range, e ▸ h.view, e ▸ h.lanes, e ▸ h.mat, e ▸ h.kid, e ▸ h.handed, fun F => (hs F).trans (h.sizes F), e ▸ h.lens⟩
/-- The invariant moves to a state with the same core. -/
theorem Inv.core (h : Inv t A kid τ an r ph x₀) (hc : core x = core x₀) (hs : ∀ F, (fld x F).length = (fld x₀ F).length)
    (hd : 0 < r ∨ 0 < ph' → Drawn τ x₀) (hk : ∀ k, Valid κ r ph' k → Is (cell x (slot k)) (held t τ an k))
    (hr : 0 < ph' → nOpen r ≠ 0 → x₀.opened.val.length = nOpen r * κ)
    (ho : ph' = 2 → ∀ o, rndO o = r → ∀ s : Fin κ, Is x₀.opened.val[oi o * κ + s]! (ans an (.inr o) s)) :
    Inv t A kid τ an r ph' x := by
  have e := core_eq hc
  refine ⟨h.fix.core hc hs, e ▸ h.round, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_, e ▸ h.d, e ▸ h.void, hk, e ▸ hr, e ▸ ho⟩
  · exact e ▸ ⟨(hd c).bit, (hd c).trit, (hd c).coin⟩
  · exact e ▸ ⟨(h.rooted c).delta, (h.rooted c).point, (h.rooted c).root⟩
  · exact e ▸ ⟨(h.cubed c).one, (h.cubed c).two⟩
  · exact e ▸ ⟨(h.picked c).xi, (h.picked c).r, (h.picked c).sameX, (h.picked c).sameR⟩
theorem acc_nil (h : x.dests.val = []) : Acc t A τ an x x [] [] :=
  ⟨rfl, fun _ => rfl, ⟨.nil, by simp [h, shownOf]⟩, fun _ _ h => absurd h (by simp), fun _ _ => rfl⟩
/-- A point of an earlier round that is still in use lies in no place of this round. -/
theorem slot_apart {k k' : Kept} (h : rndK k < r) (hf : (slot k).1 = .form → r ≤ rndK k + 1) (h' : rndK k' = r) : slot k' ≠ slot k := by
  intro e
  rcases slot_inj e with rfl | f
  · omega
  · have := hf (e ▸ f)
    cases k <;> cases k' <;> simp only [slot, reduceCtorEq, rndK, Prod.mk.injEq, false_and] at e f h h' this
    omega
theorem Acc.old (h₀ : Inv t A kid τ an r 0 x₀) (h : Acc t A τ an x₀ x v.val l) (hl : l <+: names r) (k : Kept)
    (hk : rndK k < r) (hf : (slot k).1 = .form → r ≤ rndK k + 1) : Is (cell x (slot k)) (held t τ an k) := by
  rw [h.frame _ fun ⟨k', _, m, _, e⟩ => slot_apart hk hf (rnd_of_mem (hl.subset m)) e]
  exact h₀.kept k ⟨.inl hk, hf⟩
/-- The state of a build reads as the state before it. -/
theorem Acc.inv (h₀ : Inv t A kid τ an r 0 x₀) (h : Acc t A τ an x₀ x v.val l) (hl : l <+: names r) : Inv t A kid τ an r 0 x :=
  h₀.core h.same h.sizes h₀.drawn (fun k hk => h.old h₀ hl k (hk.1.resolve_right (by omega)) hk.2) (by omega) (by omega)
theorem prefix_lt (hl : l <+: names r) : (shownOf κ l).length < 2 ^ 17 :=
  lt_of_le_of_lt ((List.length_filter_le ..).trans hl.length_le) (length_names r)
theorem push_shown [Wide] (h : Acc t A τ an x₀ x v.val l) (n : Nm) (hl : l ++ [n] <+: names r) (hn : ¬ (κ = 1 ∧ isSum n = true))
    (hs : IsShow s (ush t A τ an n)) (hp : Small (ush t A τ an n).pairs) (hk : s.kind = .Keep ↔ n.isLeft = true)
    (d : circuit.Dest) (hd : code d = place' n) : x.push v s d ⦃ x' v' => Acc t A τ an x₀ x' v'.val (l ++ [n]) ⦄ := by
  have := Wide.max
  have b := prefix_lt (κ := κ) ((List.prefix_append l [n]).trans hl)
  have l1 := h.built.shows.length_eq
  have l2 := congrArg List.length h.built.dests
  simp only [List.length_map] at l2
  have e : shownOf κ (l ++ [n]) = shownOf κ l ++ [n] := by
    rw [shownOf_append]; congr 1; exact List.filter_eq_self.2 fun m hm => by
      rw [List.mem_singleton.1 hm]; simpa [imp_iff_not_or] using hn
  unfold circuit.Attempts.push
  step as ⟨v', hv⟩
  step as ⟨ds, hds⟩
  refine ⟨h.same, h.sizes, ⟨?_, ?_⟩, fun h1 k m q => ?_, fun c hc => ?_⟩
  · rw [e, hv]; exact List.rel_append h.built.shows (.cons ⟨hs, hp, hk⟩ .nil)
  · simp [e, hds, h.built.dests, hd]
  · rcases List.mem_append.1 m with m | m
    · exact h.stored h1 k m q
    · exact absurd ⟨h1, List.mem_singleton.1 m ▸ q⟩ hn
  · exact h.frame c fun ⟨k, a, m, q⟩ => hc ⟨k, a, List.mem_append_left _ m, q⟩
theorem push_acc [Wide] (h : Acc t A τ an x₀ x v.val l) (n : Nm) (hl : l ++ [n] <+: names r) (hn : isSum n = false)
    (hs : IsShow s (ush t A τ an n)) (hp : Small (ush t A τ an n).pairs) (hk : s.kind = .Keep ↔ n.isLeft = true)
    (d : circuit.Dest) (hd : code d = place' n) : x.push v s d ⦃ x' v' => Acc t A τ an x₀ x' v'.val (l ++ [n]) ⦄ :=
  push_shown h n hl (by simp [hn]) hs hp hk d hd
/-- A store writes one cell. -/
theorem store_spec (d : circuit.Dest) {c : Fld × ℕ} (hd : code d = .inl c) (hc : c.2 < (fld x c.1).length) (p : U32) :
    x.store d p ⦃ x' => core x' = core x ∧ x'.dests = x.dests ∧ (∀ F, (fld x' F).length = (fld x F).length) ∧
      ∀ c', cell x' c' = if c' = c then p else cell x c' ⦄ := by
  unfold circuit.Attempts.store
  cases d <;> simp only [code, reduceCtorEq, Sum.inl.injEq] at hd <;> subst hd
  all_goals
    refine spec_bind (put_spec _ _ hc) ?_
    rintro ⟨y, back⟩ ⟨-, hb⟩
    refine (spec_ok _).2 ⟨rfl, rfl, fun F => by cases F <;> simp [fld, hb], ?_⟩
    rintro ⟨F, j⟩
    cases F <;> simp only [cell, fld, hb, Prod.mk.injEq, reduceCtorEq, false_and, if_false, true_and]
    exact get_set hc p j
theorem ush_sum {k : Kept} (h : isSum (.inl k) = true) : ush t A τ an (.inl k) = (lin t τ an k).toShow (At κ t) := by
  cases k <;> first | rfl | simp [isSum] at h
theorem keep_sum_acc [Wide] (h₀ : Fix κ t A kid x₀) (h : Acc t A τ an x₀ x v.val l) (k : Kept) (hl : l ++ [.inl k] <+: names r)
    (hn : isSum (.inl k) = true) (hs : IsLin t s (lin t τ an k) (2 ^ 20)) (hk : s.kind = .Keep)
    (d : circuit.Dest) (hd : code d = .inl (slot k)) : x.keep_sum v s d ⦃ x' v' => Acc t A τ an x₀ x' v'.val (l ++ [.inl k]) ⦄ := by
  have hx := h₀.core h.same h.sizes
  unfold circuit.Attempts.keep_sum
  split
  · have h1 : κ = 1 := by have := hx.lanes; scalar_tac
    refine spec_bind (show_value hs.1) fun p hp => ?_
    refine spec_bind (store_spec d hd (by rw [hx.sizes]; exact slot_lt k) p) fun x' ⟨c1, c2, c3, c4⟩ => (spec_ok _).2 ?_
    have e : shownOf κ (l ++ [.inl k]) = shownOf κ l := by
      rw [shownOf_append, show shownOf κ [.inl k] = [] by simp [shownOf, h1, hn], List.append_nil]
    have nd := (nodup_place r).sublist (hl.sublist.map place')
    rw [List.map_append, List.nodup_append] at nd
    refine ⟨c1.trans h.same, fun F => (c3 F).trans (h.sizes F), by rw [e, c2]; exact h.built, fun _ k' m q => ?_, fun c hc => ?_⟩
    · rcases List.mem_append.1 m with m | m
      · rw [c4, if_neg fun e => nd.2.2 _ (List.mem_map_of_mem m) (place' (.inl k)) (by simp) (congrArg Sum.inl e)]
        exact h.stored h1 k' m q
      · obtain rfl : k' = k := Sum.inl.inj (List.mem_singleton.1 m)
        rw [c4, if_pos rfl, ush_sum hn]; exact hp
    · rw [c4, if_neg fun e => hc ⟨k, h1, by simp, hn, e.symm⟩]
      exact h.frame c fun ⟨k, a, m, q⟩ => hc ⟨k, a, List.mem_append_left _ m, q⟩
  · have h1 : κ ≠ 1 := by have := hx.lanes; scalar_tac
    refine push_shown h _ hl (fun a => h1 a.1) (ush_sum hn ▸ hs.1) ?_ (by simp [hk]) d hd
    rw [ush_sum hn]; have := hs.2; simp only [GyreHelped.Small, Lin.toShow, List.length_map]; omega
/-- The end of a build. -/
theorem Acc.done (h₀ : Inv t A kid τ an r 0 x₀) (hd : Drawn τ x₀) (ho : nOpen r ≠ 0 → x₀.opened.val.length = nOpen r * κ)
    (h : Acc t A τ an x₀ x v.val (names r)) : Inv t A kid τ an r 1 x ∧ Built t A τ an v.val x.dests.val (shown κ r) := by
  refine ⟨h₀.core h.same h.sizes (fun _ => hd) (fun k hk => ?_) (fun _ => ho) (by omega), h.built⟩
  rcases hk.1 with c | ⟨c, q⟩
  · exact h.old h₀ List.prefix_rfl k c hk.2
  · obtain ⟨-, h1, q⟩ := q.resolve_left (by omega)
    rw [held_one (A := A) h1 q]
    exact h.stored h1 k (c ▸ mem_names (.inl k)) q
/-- A new list for the opened lanes changes nothing before the build. -/
theorem Inv.reopen (h : Inv t A kid τ an r 0 x) (o) (d) : Inv t A kid τ an r 0 { x with opened := o, dests := d } :=
  ⟨⟨h.fix.range, h.fix.view, h.fix.lanes, h.fix.mat, h.fix.kid, h.fix.handed, h.fix.sizes, h.fix.lens⟩, h.round,
    fun c => ⟨(h.drawn c).bit, (h.drawn c).trit, (h.drawn c).coin⟩, fun c => ⟨(h.rooted c).delta, (h.rooted c).point, (h.rooted c).root⟩,
    fun c => ⟨(h.cubed c).one, (h.cubed c).two⟩, fun c => ⟨(h.picked c).xi, (h.picked c).r, (h.picked c).sameX, (h.picked c).sameR⟩,
    h.d, h.void, h.kept, by omega, by omega⟩
end Refine.GyreHelpedBatch.Attempt
