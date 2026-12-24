import RobustTables.Proof.Sound.Stays
import RobustTables.Proof.After.Values
import MoulinTables.Proof.Wire.Sums

/-! # Progress: values at a position whose bodies open -/
noncomputable section
namespace RobustTables.Sound.Release
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}

theorem val_ofNat {h : ℕ} (lt : h < 16) : (Fin.ofNat 16 h).val = h := Nat.mod_eq_of_lt lt
theorem lt_sixteen {v : View p} (w : Within v) {h : ℕ} (lt : h < done v) : h < 16 := by
  have := Sums.done_le v; have := w.1; have := w.2; omega
theorem steps_ne {v : View p} {h : ℕ} (lt : h < done v) : v.steps ≠ [] := fun e => by simp [done, e] at lt
/-- The chain after `h` refusals is the chain at position `h`. -/
theorem chainAt_eq (W : Desk X.R) (v : View p) {h : ℕ} (lt : h < 16) (j : p.Party) :
    chainAt C' g W v h j = (W.setting []).chain C' v (g.secrets v.list) (.ofNat 16 h) j := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [chainAt, Setting.chain, val_ofNat lt]
  refine List.map_congr_left fun n hn => ?_
  have : n < 16 := (List.mem_range.1 hn).trans lt
  simp only [seedOf, val_ofNat this, Bool.false_eq_true, if_false]
theorem chainAt_succ (W : Desk X.R) (v : View p) (h : ℕ) (j : p.Party) : chainAt C' g W v (h + 1) j =
    ((chainAt C' g W v h j).1, (chainAt C' g W v h j).2.1, (chainAt C' g W v h j).2.2 ++ [seedOf C' g W v (.ofNat 16 h) j false]) := by
  simp only [chainAt, List.range_succ, List.map_append, List.map_singleton]
theorem right_seed (W : Desk X.R) (v : View p) (i : Fin 16) (j : p.Party) (c : Bool) (k : X.R.K) :
    (Keyed.seed c k).right C' (W.setting []) (g.secrets v.list) v i j = .seed c (seedOf C' g W v i j c) := rfl
/-- At a position that the last request releases, the padded terms in bodies are those of this request. -/
theorem padded_body (ps : PaddedStep) (W : Desk X.R) (V : Vault p) {v : View p} {chals : List Chal} (len : chals.length = (v.steps.map (·.2)).sum)
    {i : Fin 16} (rel : Released v i) (j : p.Party) : (padded C C' key g W V v chals j).2.2.2.2 i =
      (paddedAt C C' key g W V (g.secrets v.list) chals j (.step v) : Terms X.R).2.2.2 i := by
  obtain ⟨l, toss, steps⟩ := v
  obtain e | ⟨st, x, rfl⟩ := List.eq_nil_or_concat steps
  · exact (steps_ne rel.2 e).elim
  rw [List.concat_eq_append] at *
  have d : (st.map (·.2)).sum ≤ chals.length := by rw [len]; simp
  obtain ⟨h1, h2, -⟩ := (ps p X C C' key W V g j).2 ⟨l, toss, st⟩ toss x (chals.take (st.map (·.2)).sum) (chals.drop (st.map (·.2)).sum)
    (fun _ => rfl) (by simp only [List.length_take]; omega)
  rw [List.take_append_drop] at h1
  have z := h2 i (by have := rel.1; simpa [sent, done] using this)
  rw [h1, Prod.snd_add, Prod.snd_add, Prod.snd_add, Prod.snd_add, Pi.add_apply, z, zero_add]
  rfl
theorem below_succ (x : X.Opens) {h : ℕ} (lt : h < 16) :
    below (h + 1) x = below h x + (0, 0, 0, 0, Pi.single (Fin.ofNat 16 h) (x.2.2.2.2 (.ofNat 16 h))) := by
  simp only [below, Prod.mk_add_mk, add_zero, Prod.mk.injEq, true_and]
  funext i
  by_cases e : i = .ofNat 16 h
  · subst e; simp only [val_ofNat lt, Pi.add_apply, Pi.single_eq_same, lt_irrefl, if_false, zero_add, Nat.lt_succ_self, if_true]
  · have : i.val ≠ h := fun e' => e (Fin.ext (by rw [val_ofNat lt, e']))
    simp only [Pi.add_apply, Pi.single_eq_of_ne e, add_zero]
    exact if_congr (by omega) rfl rfl
theorem body_zero {x : X.Opens} {h : ℕ} (e : below h x = x) {i : Fin 16} (le : h ≤ i) : x.2.2.2.2 i = 0 := by
  rw [← e]; exact if_neg (by omega)
theorem below_add_single {x : X.Opens} {h : ℕ} (lt : h < 16) (e : below h x = x) (y : p.Party → X.R.K) :
    below (h + 1) (x + (0, 0, 0, 0, Pi.single (Fin.ofNat 16 h) y)) = x + (0, 0, 0, 0, Pi.single (Fin.ofNat 16 h) y) := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))))
  show (if _ then _ else _) = _
  split
  · rfl
  · have ne : i ≠ .ofNat 16 h := fun e' => by have := val_ofNat lt; subst e'; omega
    simp only [Prod.snd_add, Pi.add_apply, Pi.single_eq_of_ne ne, add_zero, body_zero e (i := i) (by omega)]
theorem position_eq {v : View p} {k : ℕ} {x : Position} (h : v.list.positions[k]? = some x) : position v k = x := by
  simp [position, h]
/-- Under the true coin and a true number, a pick is the true one and the bit is the true verdict. -/
theorem picked_of {V : Vault p} {v : View p} {chals : List Chal} {k : ℕ} (pk : PickAt key g V v.list v.toss k (chals.getD k 0))
    (toss : v.toss = V.coins v.list.coin) (tr : TrueAt key V v chals k) : ∃ x y r, Picked g.hash key V v.list k x y r ∧
      V.shifts (v.toss, v.list, k) = some y ∧ chals.getD k 0 = chalAt g.hash key v.list x y r ∧ (V.Passes key x (chalAt g.hash key v.list x y r) ↔ PassesAt V v k) := by
  obtain ⟨x, y, r, hx, hy, hr, hc⟩ := pk
  refine ⟨x, y, r, ⟨hx, by rw [Vault.shift, ← toss, hy], hr⟩, hy, hc, ?_⟩
  rw [TrueAt, position_eq hx, hc] at tr
  rw [PassesAt, position_eq hx, tr]; rfl
theorem decode_congr {S : Finset p.Party} {y y' : p.Party → Vec 5 Fq} (h : ∀ j ∈ S, y j = y' j) :
    Clerk.decode (R := X.R) ∅ S y = Clerk.decode (R := X.R) ∅ S y' := by
  funext i
  exact sum_congr rfl fun s _ => sum_congr rfl fun j hj => by rw [h j (mem_sdiff.1 hj).1]
/-- What a seed that meets its tag gives. -/
theorem met_seed {v : View p} {chals : List Chal} {i : Fin 16} {j : p.Party} {c : Bool} {k : X.R.K} (s : Firm.Set C key g Z u) (fine : X.Fine C C' ε)
    (laid : Laid u.2.2.1.desk v.list) (within : Within v) (hold : Holding C v chals u.2.2.1) (rel : Released v i) (le : done v ≤ chals.length)
    (hj : j ∈ v.list.signers \ C) (good : Good C C' key g Z (.inl (.inr (.late (.tag v i j (.seed c k))))) u (g.tag v i j (.seed c k)))
    (e : g.tag v i j (.seed c k) = g.tag v i j (.seed c (seedOf C' g u.2.2.1.desk v i j c))) : k = seedOf C' g u.2.2.1.desk v i j c ∧
      (j ∉ C' → v.toss = u.2.2.2.coins v.list.coin ∧ (∀ n < done v, TrueAt key u.2.2.2 v chals n) ∧ (PassesAt u.2.2.2 v i ↔ c = true)) := by
  obtain ⟨N, F, W, V⟩ := u
  obtain ⟨h1, h2⟩ := good laid within rel
  have e1 := h1 e
  refine ⟨by injection e1, fun out => ?_⟩
  have seen := (hold j hj).1
  obtain ⟨B, -, t, tr, -, ps⟩ := h2 e1 out (s.sane.seen j _ _ seen).2.1 (steps_ne rel.2) _ seen le
  exact ⟨t, tr, ps⟩
/-- The set that the coordinator names at a position that misses. -/
theorem named_on (fine : X.Fine C C' ε) {S yes no : Finset p.Party} (card : #S = p.T) (ys : yes ⊆ S) (ns : no ⊆ S) (y : yes ≠ S) (n : no ≠ S) {P : Prop}
    (hy : P → S \ C ⊆ yes) (hn : ¬ P → S \ C ⊆ no) (out : ∀ j ∈ yes, j ∉ C' → P) :
    ({ named := if p.f < #yes then S \ yes else if p.f < #no then S \ no else ∅ } : Event p).On C S := by
  have big := (fine.outside card.ge).2
  have one {T : Finset p.Party} (ts : T ⊆ S) (t : T ≠ S) (h : S \ C ⊆ T) : ({ named := S \ T } : Event p).On C S := by
    simp only [Event.On, Event.all, union_empty]
    refine ⟨sdiff_nonempty.2 fun e => t (ts.antisymm e), fun j hj => mem_inter.2 ⟨(mem_sdiff.1 hj).1, by_contra fun c => ?_⟩⟩
    exact (mem_sdiff.1 hj).2 (h (mem_sdiff.2 ⟨(mem_sdiff.1 hj).1, c⟩))
  by_cases hP : P
  · rw [if_pos (big.trans_le (card_le_card (hy hP)))]; exact one ys y (hy hP)
  · have small : ¬ p.f < #yes := fun lt => by
      obtain ⟨j, hj, hj'⟩ := exists_mem_notMem_of_card_lt_card (fine.card ▸ lt : #C' < #yes)
      exact hP (out j hj hj')
    rw [if_neg small, if_pos (big.trans_le (card_le_card (hn hP)))]; exact one ns n (hn hP)
theorem bind_does {α β : Type} {x : X.Office α} {f : α → X.Work' β} {r} : Runs' C C' Q key g Z (works (does x) >>= f).run u r u' ↔
    ∃ a w, Runs C C' Q key g Z x u a w ∧ Runs' C C' Q key g Z (f a).run w r u' := by
  refine path_run_bind.trans ⟨?_, fun ⟨a, w, h1, h2⟩ => .inr ⟨a, w, runs_works.2 (runs_does.2 ⟨a, h1, rfl⟩), h2⟩⟩
  rintro (⟨e, h, -⟩ | ⟨a, w, h1, h2⟩)
  · obtain ⟨_, -, e⟩ := runs_does.1 (runs_works.1 h); cases e
  · obtain ⟨_, h, e⟩ := runs_does.1 (runs_works.1 h1); cases e; exact ⟨_, _, h, h2⟩
theorem bind_works {α β : Type} {x : X.Work α} {f : α → X.Work' β} {r} : Runs' C C' Q key g Z (works x >>= f).run u r u' ↔
    (∃ e, Runs C C' Q key g Z x.run u (.error e) u' ∧ r = .error e) ∨ ∃ a w, Runs C C' Q key g Z x.run u (.ok a) w ∧ Runs' C C' Q key g Z (f a).run w r u' := by
  refine path_run_bind.trans (or_congr (exists_congr fun e => and_congr_left' runs_works) (exists₂_congr fun a w => and_congr_left' runs_works))
theorem runs_streams {β : Type} {f : p.Party → X.Office β} {y : p.Party → β}
    (e : ∀ j a t, Runs C C' Q key g Z (f j) u a t → t = u ∧ a = y j) {b} (h : Runs C C' Q key g Z (each p.N f) u b u') : u' = u ∧ b = y :=
  (path_each_still (P := fun j a => a = y j) e h).imp id funext

end RobustTables.Sound.Release
