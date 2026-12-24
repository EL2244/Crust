import KeyMoves.Proof.RunsTrueFirst

/-! # With no lucky coin each run that passes is true -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

/-- A role outside `C` has passed the tests on the lists of the run that passed. -/
theorem Trace.tested_role (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (e : r.Rows old new) (h8 : 8 ≤ r.step) {R th c c' row}
    (g : r.Tested D R old new th c c' row) {l} (b : Dealt tr r.rid l r') : if l.new then row l.index = r'.row.map ((D.ring old).Comb r.coin) else
      poly c ((D.ring old).pt l.index) = r'.share ∧ poly c' ((D.ring old).pt l.index) = (D.ring old).Comb r.coin r'.mask := by
  obtain ⟨hl, gl⟩ := h.dealt_role hH a (by omega) b
  obtain ⟨-, pr, who, hw, -⟩ := h.passed hH a e h8
  obtain ⟨w, me, s₇, ri, same⟩ := hw l hl gl
  generalize who l = y at w me s₇ ri same
  obtain ⟨q, m, x⟩ := y
  dsimp only at w me s₇ ri same
  obtain ⟨e₁, e₂, e₃⟩ := h.dealt_same hH b ⟨q, m, w, by omega, ri, me⟩
  have ro : x.Rows old new := (h.twin hH w (by omega) a e h8 ri).1
  obtain ⟨th', d, d', row', g'⟩ := h.tested w ro s₇.ge
  have ring : D.at q = D.ring old := by
    rw [(h.fine w).ring]; cases x.me.new
    · rw [ro.side.1]
    · rw [ro.side.2, Design.ring, ← pr]; rfl
  have sets := h.same_sets hH w a (by omega) (by omega) ri
  obtain ⟨u₁, rfl, u₂⟩ := Word.combs.inj (hH (g'.th.symm.trans (same.trans g.th)))
  obtain ⟨-, rfl⟩ := Word.coins.inj (hH u₁)
  have own := g'.own; have share := g'.share
  rw [ring, me, g'.coin, ← g.coin, e₁, e₃] at own; rw [ring, me, e₂] at share
  rw [sets] at u₂
  obtain ⟨_ | _, i⟩ := l
  · exact ⟨share rfl, own⟩
  · exact (listed_inj u₂ (mem_roles.1 hl)).symm.trans own

theorem runs_true (hD : D.Ok e₁ e₂ e₃) {xs : List (Act T)} (no : ∀ later x ys, xs = later ++ x :: ys → x.opensCoin = true →
    ∀ st tr, states D C k t ys = st :: tr → ¬ LuckyCall D (some x) st tr) : RunsTrue D (states D C k t xs) := by
  intro q m r₀ old new a e h8
  have hH := hD.names
  have hR : (D.ring old).Ok e₁ e₂ e₃ := hD.rings _
  have h := (states_on D C k t xs).trace
  obtain ⟨later, p, n, hash, ys, st, tr, r, split, htr, suf, un, ri, seals, sent⟩ := first_share hH a e h8
  replace no : ¬ (standOf st tr r old new hash).Lucky D (coinOf D (st :: tr) r old) := fun c =>
    no later _ ys split rfl st tr htr ⟨p, n, hash, r, old, new, rfl, un, c⟩
  have h' := h.suffix suf (by simp)
  have w : Was (states D C k t xs) p n r := (Was.head un.run).within suf.subset
  have sets := h.same_sets hH w a (by rw [un.step]; omega) (by omega) ri
  have inv := (h.same_rid hH w a (by rw [un.step]; omega) (by omega) ri).1
  obtain ⟨me, pr, -⟩ := h.passed hH a e h8
  have f := h.fine a
  have ao : old.Admissible D := e.side.1 ▸ f.sides false
  have an : new.Admissible D := e.side.2 ▸ f.sides true
  obtain ⟨-, -, size, size'⟩ := f.rows_task (by omega) e
  have line {l} (hl : l ∈ r₀.cast) : l.index ∈ (r₀.invite.side l.new).all :=
    let ⟨_, b⟩ := Option.isSome_iff_exists.1 (f.lines l (f.cast_invited (by omega) hl)); Com.mem_all_of_line b
  have sub : r₀.sets.1 ⊆ old.all := fun i hi => e.side.1 ▸ line (l := ⟨false, i⟩) (mem_roles.2 hi)
  have sub' : r₀.sets.2 ⊆ new.all := fun i hi => e.side.2 ▸ line (l := ⟨true, i⟩) (mem_roles.2 hi)
  have many {K : Com T} (ad : K.Admissible D) {S} (hS : K.threshold ≤ #S) : K.f + 1 ≤ #(S \ K.bad D) := by
    have := ad.1.le_threshold; have := ad.2; have := le_card_sdiff (K.bad D) S; omega
  obtain ⟨th, c, c', row, g⟩ := h.tested a e (by omega)
  rw [f.ring, me, e.side.1] at g
  -- What stood before the coin is what the roles hold later.
  have stood {l} (hl : l ∈ r₀.cast) (gl : r₀.Good D l) : ∃ x, Dealt (states D C k t xs) r₀.rid l x ∧
      dealtPart (st :: tr) r.rid l (·.mask) 0 = x.mask ∧ dealtPart (st :: tr) r.rid l (·.share) 0 = x.share ∧ dealtPart (st :: tr) r.rid l (·.row) [] = x.row := by
    obtain ⟨x, b⟩ := un.all l (by rwa [Run.cast, sets]) (by rwa [Run.Good, inv])
    obtain ⟨u₁, u₂, u₃⟩ := h'.dealtPart_eq hH b
    exact ⟨x, ri ▸ b.within suf.subset, u₁ _, u₂ _, u₃ _⟩
  have olds {i} : i ∈ r.sets.1 \ old.bad D ↔ ⟨false, i⟩ ∈ r₀.cast ∧ r₀.Good D ⟨false, i⟩ := by simp [Run.cast, Run.Good, mem_roles, sets, e.side.1]
  have news {i} : i ∈ r.sets.2 \ new.bad D ↔ ⟨true, i⟩ ∈ r₀.cast ∧ r₀.Good D ⟨true, i⟩ := by simp [Run.cast, Run.Good, mem_roles, sets, e.side.2]
  have pass : (standOf st tr r old new hash).Passes D r₀.coin c' row := by
    refine ⟨?_, ?_, ?_, ?_, g.len', ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩ <;> dsimp only [standOf] <;> try rw [sets]
    exacts [(ao.1.lines sub).points, by rw [Design.ring, pr]; exact (an.1.lines sub').points, many ao size, many an size', g.lens, g.sym, g.zero,
      by obtain ⟨x, b, u, -⟩ := stood (olds.1 hi).1 (olds.1 hi).2; rw [u]; exact (h.tested_role hH a e h8 g b).2,
      by obtain ⟨x, b, -, -, u⟩ := stood (news.1 hi).1 (news.1 hi).2; rw [u]; exact h.tested_role hH a e h8 g b]
  have coin : coinOf D (st :: tr) r old = r₀.coin := by
    have s := least_subset (old.f + 1) (r.sets.1 \ old.bad D)
    rw [g.coin, ← poly_at_zero (T := T), ← hR.through_deg (pass.points.mono (s.trans sdiff_subset)) (d := old.f) (card_least pass.many).ge
      (Deg.poly g.len.le) 0]
    refine Rings.through_congr _ (fun i hi => ?_) _
    obtain ⟨x, b, -, u, -⟩ := stood (olds.1 (s hi)).1 (olds.1 (s hi)).2
    rw [u]; exact (h.tested_role hH a e h8 g b).1.symm
  rw [coin] at no
  obtain ⟨sym, deg, low, zero, masks, rows, gaps⟩ := pass.good hD no
  refine ⟨_, _, sym, deg, low, zero, fun i x b => ?_, fun j x b y => ?_, fun sh hs a b => ?_, fun sh hs s m j u salt x mt cb => ?_⟩
  · obtain ⟨hl, gl⟩ := h.dealt_role hH a (by omega) b
    obtain ⟨x', b', u, -⟩ := stood hl gl
    exact (h.dealt_same hH b' b).1.trans (u.symm.trans (masks i (olds.2 ⟨hl, gl⟩)))
  · obtain ⟨hl, gl⟩ := h.dealt_role hH a (by omega) b
    obtain ⟨x', b', -, -, u⟩ := stood hl gl
    rw [(h.dealt_same hH b' b).2.2, ← u]; exact rows j (news.2 ⟨hl, gl⟩) y
  · refine Eq.trans ?_ (pass.comb_grid hD _ _).symm
    rw [Sheet.hat, hs, g.rows, listed_fst, rising_toFinset, ← sets]
    exact Rings.through_congr _ (fun l hl => by rw [lookup_listed, if_pos hl]; rfl) _
  · simp only [Sheet.meets, hs, seals, lookup_listed, decide_eq_true_eq, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at mt
    obtain ⟨_, ⟨_, ⟨hj, rfl⟩, hu⟩, mt⟩ := mt
    rw [lookup_listed, Option.ite_none_right_eq_some, Option.some.injEq] at hu
    obtain ⟨hu, rfl⟩ := hu
    have under : st.under (hash j u) = x := by
      rcases mt with ⟨c₁, c₂⟩ | c₁ <;> rw [c₁]
      swap; · rfl
      obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.1 (sent (j, _) (seals ▸ mem_listed.2 ⟨hj, rfl⟩) (u, _) (mem_listed.2 ⟨hu, rfl⟩) salt c₁)
      obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨_, hy, beq_self_eq_true _⟩)
      obtain ⟨pre, hp⟩ := states_head D C k t xs
      rw [hp] at h m suf
      rw [State.under, hy']
      exact h.bound_one hH ((h.before (suf.subset List.mem_cons_self)).bound.subset (mem_of_lookup hy')) ((h.before m).bound.subset c₂)
    subst under
    exact sub_eq_zero.1 (gaps j (sub' (sets ▸ hj)) u (mem_of_mem_erase hu) ((map_sub ((D.ring old).combL r₀.coin) _ _).trans (sub_eq_zero.2 cb)))

end KeyMoves
