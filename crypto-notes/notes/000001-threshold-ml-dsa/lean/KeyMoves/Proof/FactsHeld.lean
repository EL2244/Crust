import KeyMoves.Proof.FactsRuns
import KeyMoves.Proof.FramesLogs
import KeyMoves.Proof.Voters

/-! # First points and stored sharings -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T}

theorem Did.seatKeeps {x y} (d : Did D C k s x s') (e : (s.place p).seat = some y) : (s'.place p).seat = some y := by
  refine Or.elim (a := (s'.place p).seat = (s.place p).seat) ?_ (fun h => h ▸ e) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.seat) rfl) | skip
  case enter free _ _ _ => exact put_or (·.seat) fun h => by subst h; simp [free] at e
theorem Did.genKeeps {x y} (d : Did D C k s x s') (e : (s.place p).gen = some y) : (s'.place p).gen = some y := by
  refine Or.elim (a := (s'.place p).gen = (s.place p).gen) ?_ (fun h => h ▸ e) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.gen) rfl) | skip
  case genesisFirst gen _ _ _ => exact put_or (·.gen) fun h => by subst h; simp [gen] at e
  case genesisLater gen _ _ _ _ => exact put_or (·.gen) fun h => by subst h; simp [gen] at e
theorem Did.birthKeeps {x g b} (d : Did D C k s x s') (e : s.births g = some b) : s'.births g = some b := by
  cases d <;> first | exact e | skip
  case bear free _ _ => simp only [update_apply]; split <;> simp_all
theorem Did.storedKeeps {x} (d : Did D C k s x s') : s.past.stored ⊆ s'.past.stored := by
  rcases d.keeps with ⟨_, _, _, _, _, e, -⟩ | ⟨e, -⟩
  · rw [e.1]; exact List.subset_cons_self _ _
  · exact e ▸ List.Subset.refl _
theorem Run.Next.alike {x} (e : r.Next D s p n x r') : r'.invite = r.invite ∧ r'.me = r.me ∧ r.step ≤ r'.step := by
  cases e <;> refine ⟨rfl, rfl, ?_⟩ <;> dsimp only <;> omega
theorem Was.tail (a : Was tr p n r) : Was (s :: tr) p n r := let ⟨s, h, e⟩ := a; ⟨s, List.mem_cons_of_mem _ h, e⟩
theorem Was.stay (a : Was (s :: s :: tr) p n r) : Was (s :: tr) p n r := let ⟨s, h, e⟩ := a; ⟨s, by simpa using h, e⟩
theorem Was.within {tr'} (a : Was tr p n r) (h : tr ⊆ tr') : Was tr' p n r := let ⟨s, h', e⟩ := a; ⟨s, h h', e⟩
theorem Trace.alike (h : Trace D C k tr) (a : Was tr p n r) (b : Was tr p n r') (h2 : 2 ≤ r.step) (h2' : 2 ≤ r'.step) :
    r'.invite = r.invite ∧ r'.me = r.me ∧ r'.out = r.out ∧ r'.got = r.got ∧ r'.task = r.task ∧ r'.rid = r.rid ∧ r'.list = r.list := by
  rcases le_total r.step r'.step with e | e
  · have g := h.grows a b e
    exact ⟨g.invite, g.me, g.out, (g.one (by omega)).2.1, (g.two h2).1, (g.two h2).2, (g.one (by omega)).1⟩
  · have g := h.grows b a e
    exact ⟨g.invite.symm, g.me.symm, g.out.symm, (g.one (by omega)).2.1.symm, (g.two h2').1.symm, (g.two h2').2.symm, (g.one (by omega)).1.symm⟩
/-- Induction on the forms of one run. -/
theorem Trace.onRun {P : Run T → Prop} (h : Trace D C k tr) (a : Was tr p n r) (h0 : ∀ r, r.step = 0 → P r)
    (hs : ∀ s pre x r r', Trace D C k (s :: pre) → s :: pre <:+ tr → s.Live D p n r → r.Next D s p n x r' → P r → P r') : P r := by
  suffices ∀ l, Trace D C k l → l <:+ tr → ∀ r, Was l p n r → P r from this _ h (List.suffix_refl _) r a
  intro l h
  induction h with
  | start => rintro - r ⟨s, hs, e⟩; cases List.mem_singleton.1 hs; cases e
  | stay h ih => exact fun e r a => ih ((List.suffix_cons _ _).trans e) r a.stay
  | step h c ih =>
    rintro e r ⟨s, hs', a⟩
    replace e := (List.suffix_cons _ _).trans e
    rcases List.mem_cons.1 hs' with rfl | hs'
    · rcases c.did.runCases a with a | ⟨a, -⟩ | ⟨r₀, live, next⟩
      · exact ih e r (.head a)
      · exact h0 r a
      · exact hs _ _ _ _ _ h e live next (ih e r₀ (.head live.run))
    · exact ih e r ⟨s, hs', a⟩
theorem Com.exists_good {K : Com T} (h : K.Admissible D) {Q : Finset ℕ} (e : K.f + 1 ≤ #Q) : ∃ j ∈ Q, j ∉ K.bad D :=
  exists_mem_notMem_of_card_lt_card (by have := h.2; omega)
theorem Com.Ok.le_threshold {K : Com T} (h : K.Ok D) : 2 * K.f + 1 ≤ K.threshold := K.two_f (by have := h.1; omega)
theorem Run.Fine.rows_task (f : r.Fine D p n) (h2 : 2 ≤ r.step) {old new} (e : r.Rows old new) :
    ∃ g, r.task = some (.rows r.sets.1 r.sets.2 g (D.home p).1.profile) ∧ old.threshold ≤ #r.sets.1 ∧ new.threshold ≤ #r.sets.2 := by
  obtain ⟨t, ht, -, -, -, h⟩ := f.task h2
  obtain ⟨_, _, _, _, e⟩ := e
  rw [e] at h; cases t
  · cases h
  · obtain ⟨rfl, a, b⟩ := h; simp only [Run.sets, ht]; exact ⟨_, rfl, a, b⟩

/-- A place sits at the line of its role in each run. -/
theorem Trace.seatOfRun (h : Trace D C k tr) (hs : s ∈ tr) : ∀ {r}, (s.place p).runs n = some r → (s.place p).seat = some (r.invite.side r.me.new, r.me.index) := by
  refine h.onState (P := fun s => ∀ {r}, (s.place p).runs n = some r → (s.place p).seat = some (r.invite.side r.me.new, r.me.index)) nofun ?_ hs
  intro s tr x o s' _ ih c r e
  refine c.did.seatKeeps ?_
  rcases c.did.runCases e with e | ⟨-, -, e⟩ | ⟨r₀, live, next⟩
  · exact ih e
  · exact e.seat
  · rw [next.alike.1, next.alike.2.1]; exact ih live.run
theorem Trace.birth_ok (h : Trace D C k tr) (hs : s ∈ tr) {g b} : s.births g = some b → b.zero.length = b.degree D + 1 ∧ b.zero.head? = some 0 :=
  h.onState (P := fun s => s.births g = some b → b.zero.length = b.degree D + 1 ∧ b.zero.head? = some 0) nofun
    (fun _ _ _ _ _ _ ih c e => (c.did.birthsBy e).elim ih id) hs
theorem Trace.first_point (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {name g v} (e : (s.place p).firsts name = some (g, v)) :
    ∃ K j, (s.place p).seat = some (K, j) ∧ ∃ b ∈ s.births g, name = b.kid D g ∧ b.K = K ∧ b.zero.length = K.f + 1 ∧ b.zero.head? = some 0 ∧
      (if b.dealer then C.plus K else C.star D K b.kind b.L) = C.plus K ∧ v = poly b.zero ((D.at p).pt j) + (D.at p).off (C.plus K) j • k g := by
  revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  by_cases keep : (s.place p).firsts name = some (g, v)
  · obtain ⟨K, j, a, b, hb, rest⟩ := ih keep; exact ⟨K, j, c.did.seatKeeps a, b, c.did.birthKeeps hb, rest⟩
  rcases c.did.firsts_eq p with e' | ⟨g', b, j, sits, birth, kind, e'⟩ | ⟨R, e', -⟩ | ⟨e', -⟩ <;> rw [e'] at e
  · exact (keep e).elim
  · rw [update_apply] at e; split at e
    · cases e
      obtain ⟨len, zero⟩ := h.birth_ok List.mem_cons_self birth
      have home : D.rings b.K.setting.profile = D.at p := by rw [Design.at, ← (h.seat_ok List.mem_cons_self sits.seat).2.2.1]
      have star : (if b.dealer then C.plus b.K else C.star D b.K b.kind b.L) = C.plus b.K := by
        rw [kind]; split
        · rfl
        · split <;> simp [Picks.star, *]
      refine ⟨b.K, j, c.did.seatKeeps sits.seat, b, c.did.birthKeeps birth, ‹_›, rfl, ?_, zero, star, by rw [Birth.point, star, home]⟩
      rw [len, Birth.degree, kind, if_neg]; split <;> simp
    · exact (keep e).elim
  · rw [update_apply] at e; split at e
    · cases e
    · exact (keep e).elim
  · cases e
theorem Trace.rows_nodup (h : Trace D C k tr) (hs : s ∈ tr) : ((s.place p).rows.map (·.1)).Nodup := by
  refine h.onState (P := fun s => ((s.place p).rows.map (·.1)).Nodup) .nil ?_ hs
  intro s tr x o s' h ih c
  rcases c.did.keeps with ⟨q, K, j, G, y, ⟨-, -, e⟩, other⟩ | ⟨-, e⟩
  · by_cases hq : p = q
    · subst hq
      rcases e with ⟨-, -, -, -, -, e⟩ | ⟨-, free, e, -⟩ <;> rw [e]
      · simp
      · rw [List.map_append, List.nodup_append]
        refine ⟨ih, by simp, fun a ha b hb e => ?_⟩
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
        have := List.lookup_eq_none_iff.1 free z hz
        simp_all
    · rwa [other p hq]
  · rcases e p with e | ⟨e, -⟩
    · rwa [e]
    · exact ih.sublist (e.map _)
theorem Keeps.seat {K j G y} (e : Keeps D s s' p K j G y) (h : Trace D C k (s :: tr)) : (s.place p).seat = some (K, j) := by
  rcases e.2.2 with ⟨-, e, -⟩ | ⟨-, -, -, row, sh, -, -, ⟨n, r, Q, live, -, ⟨_, _, _, _, rows⟩, me, -⟩ | ⟨e, -⟩⟩
  · exact e
  · rw [h.seatOfRun List.mem_cons_self live.run, rows, me]; rfl
  · exact e.seat
/-- Each stored sharing is on record, and it is the first one or has a sheet. -/
theorem Trace.rows_stored (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {y} (e : y ∈ (s.place p).rows) :
    ∃ K j G, (s.place p).seat = some (K, j) ∧ (s.place p).gen = some G ∧ (p, K, j, y.1, G.key) ∈ s.past.stored ∧
      ((y.2.row = none ∧ y.1 = G.kid ∧ ∃ b ∈ s.births G.key, y.1 = b.kid D G.key ∧ b.K = K ∧ b.zero.length = K.f + 1 ∧ b.zero.head? = some 0 ∧
        y.2.point = poly b.zero ((D.at p).pt j) + (D.at p).off (C.plus K) j • k G.key) ∨
      ∃ row sh, y = (D.H (.sheet sh), ⟨sh.offset + (row 0).1, some (row, sh)⟩) ∧ sh.key = G.key) := by
  revert e
  refine h.onState nofun ?_ hs
  intro s tr x o s' h ih c e
  by_cases keep : y ∈ (s.place p).rows
  · obtain ⟨K, j, G, a, b, d, rest⟩ := ih keep
    exact ⟨K, j, G, c.did.seatKeeps a, c.did.genKeeps b, c.did.storedKeeps d, rest.imp_left fun ⟨u, v, b, hb, w⟩ => ⟨u, v, b, c.did.birthKeeps hb, w⟩⟩
  rcases c.did.keeps with ⟨q, K, j, G, z, kp, other⟩ | ⟨-, e'⟩
  · by_cases hq : p = q
    · subst hq
      have seat := kp.seat h
      obtain ⟨e1, e2, ⟨-, -, first, name, row, e'⟩ | ⟨-, -, e', row, sh, e3, key, -⟩⟩ := kp <;> rw [e'] at e
      · cases List.mem_singleton.1 e
        obtain ⟨K', j', seat', b, hb, u1, u2, u3, u4, -, u5⟩ := h.first_point hH List.mem_cons_self first
        cases seat.symm.trans seat'
        exact ⟨K, j, G, c.did.seatKeeps seat, e2, by simp [e1], .inl ⟨row, name, b, c.did.birthKeeps hb, name.trans u1, u2, u3, u4, u5⟩⟩
      · rcases List.mem_append.1 e with e | e
        · exact (keep e).elim
        · cases List.mem_singleton.1 e
          exact ⟨K, j, G, c.did.seatKeeps seat, e2, by simp [e1], .inr ⟨row, sh, e3, key⟩⟩
    · exact (keep (other p hq ▸ e)).elim
  · exact (keep ((e' p).elim (· ▸ e) fun e' => e'.1.subset e)).elim
/-- A stored sharing with no row is the first one. -/
theorem Trace.stored_first (hH : Injective D.H) (h : Trace D C k tr) (hs : s ∈ tr) {name v K j G} (e : (name, ⟨v, none⟩) ∈ (s.place p).rows)
    (hK : (s.place p).seat = some (K, j)) (hG : (s.place p).gen = some G) : name = G.kid ∧ ∃ b ∈ s.births G.key, name = b.kid D G.key ∧ b.K = K ∧
      b.zero.length = K.f + 1 ∧ b.zero.head? = some 0 ∧ v = poly b.zero ((D.at p).pt j) + (D.at p).off (C.plus K) j • k G.key := by
  obtain ⟨K', j', G', a, b, -, ⟨-, e⟩ | ⟨_, _, e, -⟩⟩ := h.rows_stored hH hs e
  · cases hK.symm.trans a; cases hG.symm.trans b; exact e
  · cases e

end KeyMoves
