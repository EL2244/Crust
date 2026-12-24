import KeyMoves.Proof.RowsOfOffset

/-! # True runs give true points -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

theorem RunsTrue.within {tr'} (g : RunsTrue D tr) (h : tr' ⊆ tr) : RunsTrue D tr' := fun p n r old new a e h8 =>
  let ⟨m, M, z⟩ := g p n r old new (a.within h) e h8
  ⟨m, M, { z with
    mask := fun i r d => z.mask i r (d.within h), row := fun j r d => z.row j r (d.within h), cells := fun sh e s hs => z.cells sh e s (h hs) }⟩
variable {sh : Sheet T} {low : T.A → Cell T} {M : T.A → T.A → Cell T}
/-- If all earlier points are true, the offset is the key less `M(0, 0)`. -/
theorem TrueSheet.offset_true (hD : D.Ok e₁ e₂ e₃) (z : TrueSheet D (st :: tr) K sh q n r low M) (h : Trace D C k (st :: tr)) (ih : RowsTrue D C k tr) :
    sh.offset + (M 0 0).1 = k sh.key := by
  obtain ⟨S, R, S', ticket, iv⟩ := z.rows
  obtain ⟨P, ta⟩ := z.task
  obtain ⟨F, deg, zero, hF⟩ := ih sh.old R sh.key
  have ten := z.step
  rw [← z.offset, h.offset_true hD (d := fun x => F x - (low x).1) (deg.sub (z.good.low.map (LinearMap.fst ..))) (fun p n' r' w h7 ri me => ?_)
    z.was z.rows rfl ten.ge, z.good.zero, zero, sub_add_cancel]
  obtain ⟨iv', -, ta', -⟩ := h.same_rid hD.names w z.was (by omega) (by omega) ri
  obtain ⟨s, hs, seat, held⟩ := h.point_held w (iv'.trans iv) me (ta'.trans ta)
  rw [(hF s hs p _ seat).1 _ held, ring_eq h (.tail _ hs) seat, z.good.mask r'.me.index r' ⟨p, n', w, by omega, ri, by rw [← me]⟩]
theorem lookup_of_mem {X Y : Type} [DecidableEq X] {l : List (X × Y)} {a b} (h : (a, b) ∈ l) : ∃ c, l.lookup a = some c := by
  rcases e : l.lookup a with _ | c
  · simpa using List.lookup_eq_none_iff.1 e _ h
  · exact ⟨c, rfl⟩
/-- The simulator names the values of `M`. -/
theorem TrueSheet.named_true (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (z : TrueSheet D tr K sh q n r low M) (h : Trace D C k tr) (hs : s ∈ tr) {name v row G}
    (e : (name, ⟨v, some (row, sh)⟩) ∈ (s.place p).rows) (hK : (s.place p).seat = some (K, j)) (hu : u ∈ C.plus K) :
    namedPoints D C s K G ⟨v, some (row, sh)⟩ u = sh.offset + (M ((D.ring K).pt u) 0).1 := by
  have ad := (h.seat_ok hs hK).2.2.2
  obtain ⟨bad, all, size⟩ := hC.plus K ad
  have f := h.fine z.was
  have ten := z.step
  obtain ⟨-, -, -, th⟩ := f.rows_task (by omega) z.rows
  have sub := (f.sets_all (by omega) z.rows).2
  rw [z.set] at th sub
  have many : K.f + 1 ≤ #(sh.set \ C.plus K) := by
    have := le_card_sdiff (C.plus K) sh.set; have := ad.1.le_threshold; omega
  obtain ⟨pre, -, h'⟩ := h.upTo hs
  simp only [namedPoints, hu, not_true, if_false]
  rw [Rings.through_congr _ (y' := fun l => M ((D.ring K).pt u) ((D.ring K).pt l)) fun l hl => ?_]
  · exact congrArg (sh.offset + ·.1) ((hD.rings _).through_deg (ad.1.lines ((least_subset _ _).trans (sdiff_subset.trans sub))).points
      (by rw [card_least many]; omega) (z.good.deg _) 0)
  obtain ⟨a, b⟩ := mem_sdiff.1 (least_subset _ _ hl)
  obtain ⟨q', line, bound, -⟩ := z.bound_true hD.names h hs e hK (mem_sdiff.2 ⟨a, fun c => b (bad c)⟩) (mem_erase.2 ⟨fun c => b (c ▸ hu), all hu⟩)
  obtain ⟨c, hc⟩ := lookup_of_mem bound
  rw [line, Option.getD_some, hc, Option.getD_some, h'.bound_one hD.names (mem_of_lookup hc) bound, z.good.sym]
theorem rows_step (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (g : RunsTrue D (st :: tr)) (ih : RowsTrue D C k tr) :
    RowsTrue D C k (st :: tr) := by
  intro K name key
  have hH := hD.names
  by_cases ex : ∃ sh q n r low M, name = D.H (.sheet sh) ∧ sh.key = key ∧ TrueSheet D (st :: tr) K sh q n r low M
  · obtain ⟨sh, q, n, r, low, M, rfl, rfl, z⟩ := ex
    have form {s p x} (hs : s ∈ st :: tr) (e : x ∈ (s.place p).rows.lookup (D.H (.sheet sh))) : ∃ row, x = ⟨sh.offset + (row 0).1, some (row, sh)⟩ := by
      obtain ⟨_, _, G, -, -, -, ⟨-, -, b, -, e', -⟩ | ⟨row, sh', e', -⟩⟩ := h.rows_stored hH hs (mem_of_lookup e)
      · cases hH e'
      · obtain ⟨a, rfl⟩ := Prod.mk.inj e'
        cases hH a; exact ⟨_, rfl⟩
    refine ⟨fun x => sh.offset + (M x 0).1, (Deg.const _ _).add (((z.good.deg 0).congr fun x => z.good.sym 0 x).map (LinearMap.fst ..)),
      z.offset_true hD h ih, fun s hs p j hK => ⟨?_, fun G _ _ x hx u hu => ?_⟩⟩
    · rintro v (⟨G, -, -, x, hx, rfl⟩ | e)
      · obtain ⟨row, rfl⟩ := form hs hx
        rw [z.row_true hD h hs (mem_of_lookup hx) hK 0, ring_eq h hs hK, show (D.ring K).pt 0 = 0 from (hD.rings _).zero]
      · obtain ⟨_, _, -, b, -, e', -⟩ := h.first_point hH hs e
        cases hH e'
    · obtain ⟨row, rfl⟩ := form hs hx
      rw [z.named_true hD hC h hs (mem_of_lookup hx) hK hu, ring_eq h hs hK]
  obtain ⟨F, deg, zero, hF⟩ : ∃ F : T.A → T.V, Deg K.f F ∧ F 0 = k key ∧ ∀ b, K.Admissible D → st.births key = some b → b.zero.length = K.f + 1 →
      b.zero.head? = some 0 → ∀ j, F ((D.ring K).pt j) = poly b.zero ((D.ring K).pt j) + (D.ring K).off (C.plus K) j • k key := by
    by_cases c : ∃ b, K.Admissible D ∧ st.births key = some b ∧ b.zero.length = K.f + 1 ∧ b.zero.head? = some 0
    · obtain ⟨b, ad, hb, len, hd⟩ := c
      obtain ⟨-, all, size⟩ := hC.plus K ad
      refine ⟨fun x => poly b.zero x + (D.ring K).offAt (C.plus K) x • k key, (Deg.poly len.le).add ?_, ?_, fun b' _ hb' _ _ j => ?_⟩
      · exact size ▸ ((D.ring K).deg_offAt _).smul (Deg.const 0 _)
      · dsimp only
        rw [poly_at_zero, List.headD_eq_head?_getD, hd, show (D.ring K).offAt _ 0 = 1 from (hD.rings _).offAt_zero (ad.1.lines all)]; simp
      · cases hb.symm.trans hb'; rfl
    · exact ⟨fun _ => k key, .const _ _, rfl, fun b a₁ a₂ a₃ a₄ => (c ⟨b, a₁, a₂, a₃, a₄⟩).elim⟩
  refine ⟨F, deg, zero, fun s hs p j hK => ?_⟩
  have ad := (h.seat_ok hs hK).2.2.2
  have ring := ring_eq h hs hK
  have first {G x} (hG : (s.place p).gen = some G) (e : G.key = key) (hx : x ∈ (s.place p).rows.lookup name) : x.row = none ∧ ∃ b ∈ s.births key,
      b.zero.length = K.f + 1 ∧ b.zero.head? = some 0 ∧ x.point = poly b.zero ((D.at p).pt j) + (D.at p).off (C.plus K) j • k key := by
    obtain ⟨K', j', G', a, b, -, c⟩ := h.rows_stored hH hs (mem_of_lookup hx)
    cases hK.symm.trans a; cases hG.symm.trans b; subst e
    obtain ⟨c, -, b, hb, -, -, d⟩ | ⟨row, sh, e', ky⟩ := c
    · exact ⟨c, b, hb, d⟩
    · obtain ⟨a, rfl⟩ := Prod.mk.inj e'
      obtain ⟨q, n, r, low, M, z⟩ := h.true_sheet hH g hs (mem_of_lookup hx) hK
      exact (ex ⟨sh, q, n, r, low, M, a, ky, z⟩).elim
  refine ⟨?_, fun G hG e x hx u hu => ?_⟩
  · rintro v (⟨G, hG, e, x, hx, rfl⟩ | e)
    · obtain ⟨-, b, hb, len, hd, pt⟩ := first hG e hx
      rw [pt, ring, hF b ad ((h.before hs).births _ _ hb) len hd]
    · obtain ⟨K', j', a, b, hb, -, -, len, hd, -, pt⟩ := h.first_point hH hs e
      cases hK.symm.trans a
      rw [pt, ring, hF b ad ((h.before hs).births _ _ hb) len hd]
  · obtain ⟨no, b, hb, len, hd, -⟩ := first hG e hx
    rw [ring, hF b ad ((h.before hs).births _ _ hb) len hd, Rings.off_mem _ hu, zero_smul, add_zero]
    simp only [namedPoints, hu, not_true, if_false, no, e, show s.births key = some b from hb, Option.map_some, Option.getD_some]; rfl
theorem rows_of_runs (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k tr) (g : RunsTrue D tr) : RowsTrue D C k tr := by
  suffices ∀ tr', tr' <:+ tr → RowsTrue D C k tr' from this _ List.suffix_rfl
  intro tr' sub
  induction tr' with
  | nil => exact fun K name key => ⟨fun _ => k key, .const _ _, rfl, nofun⟩
  | cons st tr' ih => exact rows_step hD hC (h.suffix sub (by simp)) (g.within sub.subset) (ih ((List.suffix_cons _ _).trans sub))

end KeyMoves
