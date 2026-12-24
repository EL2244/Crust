import KeyMoves.Proof.ProgressChance
import KeyMoves.Proof.LoadsPoly
import KeyMoves.Proof.LeadDecode

/-! # One bare load gives a working key -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s s' : State T} {tr : List (State T)} {α β : Type}
  {K : Com T} {G : Finset ℕ} {R su : T.Name} {ok : Pos T → Val T → Prop} {p j g : ℕ}

theorem leads_mapM {l : List α} {c : α → Tab T β} {f : α → β} (h : ∀ a ∈ l, ∀ b, Leads ok (c a) b → b = f a) {r} (e : Leads ok (l.mapM c) r) : r = l.map f := by
  induction l generalizing r with
  | nil => exact Eq.symm e
  | cons a l ih =>
    simp only [List.mapM_cons, leads_bind, leads_pure] at e
    obtain ⟨b, e, r', e', rfl⟩ := e
    rw [h a (by simp) b e, ih (fun a ha => h a (by simp [ha])) e', List.map_cons]
/-- Each turn of a loop keeps `I`, gives its own `Q` and keeps the others. -/
theorem leads_fold {σ : Type} {l : List α} {f : σ → α → Tab T σ} {I : σ → Prop} {Q : α → σ → Prop}
    (turn : ∀ s a s', a ∈ l → I s → Leads ok (f s a) s' → I s' ∧ Q a s' ∧ ∀ b, Q b s → Q b s') {s s'} (h : I s) (e : Leads ok (l.foldlM f s) s') :
    I s' ∧ (∀ a ∈ l, Q a s') ∧ ∀ b, Q b s → Q b s' := by
  induction l generalizing s with
  | nil => cases e; exact ⟨h, nofun, fun _ h => h⟩
  | cons a l ih =>
    rw [List.foldlM_cons, leads_bind] at e
    obtain ⟨s₁, e, e'⟩ := e
    obtain ⟨a₁, a₂, a₃⟩ := turn _ _ _ (by simp) h e
    obtain ⟨b₁, b₂, b₃⟩ := ih (fun s b s' hb => turn s b s' (by simp [hb])) a₁ e'
    exact ⟨b₁, fun b hb => (List.mem_cons.1 hb).elim (fun e => e ▸ b₃ _ a₂) (b₂ b), fun b hb => b₃ b (a₃ b hb)⟩
theorem State.Admits.code {x} (h : st.Admits D p su x j) : st.admitted D p su = pure (x, j, D.forest x.K x.kind x.L) := by
  obtain ⟨K, a⟩ := h.sits
  simp only [State.admitted, a.code, h.setup]
  show (guard (x.admitted = true) >>= fun _ => pure (x, j, D.forest x.K x.kind x.L) : Code T _) = _
  rw [guard, if_pos h.admitted]; rfl

/-- The good places share genesis and the set-up, and their points lie on one polynomial. -/
theorem load_ready (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (rows : RowsTrue D C k (st :: tr)) (serve : Serving st K G g)
    (held : ∀ j ∈ G, Stores st K R j ∧ ∃ x ∈ (st.place (K.owner j)).setups su, x.admitted = true ∧ x.kind = .whole) :
    K.Admissible D ∧ G ⊆ K.all ∧ ∃ Γ O, Deg K.f O ∧ O 0 = k g - st.sumAt D t su (.shift R) (·.1.1) 0 ∧ ∀ j ∈ G, st.Member D (K.owner j) K j Γ ∧ K.line j = some (K.owner j, K.owner j) ∧
      D.at (K.owner j) = D.ring K ∧ (∃ x, st.Admits D (K.owner j) su x j ∧ G ⊆ x.L) ∧ val t (st.barePoint D (K.owner j) R su) = some (O ((D.ring K).pt j)) := by
  have hH := hD.names
  obtain ⟨⟨i, hi⟩, seated, -, gens⟩ := serve
  have ok {j} (hj : j ∈ G) := h.seat_ok (.head _) (seated j hj).1
  have sits {j} (hj : j ∈ G) : st.Sits D (K.owner j) K j := ⟨(ok hj).1, (seated j hj).2, (seated j hj).1⟩
  obtain ⟨Γ, hΓ, key⟩ := gens i hi
  obtain ⟨-, x₁, e₁, a₁, k₁⟩ := held i hi
  obtain ⟨x₀, pair, A⟩ := h.agreed hH (h.admitted (.head _) e₁ a₁)
  obtain ⟨F, deg, zero, hF⟩ := rows K R g
  have H := h.held hH (.head _) e₁ a₁ (seated i hi).1
  have d := H.deg (t := t) (use := .shift R) (part := (·.1.1)) hC (by simp [k₁])
  rw [(H.fits.2.1 k₁).2.1] at d
  refine ⟨(ok hi).2.2.2, fun j hj => Com.mem_all_of_line (ok hj).2.1, Γ, _, deg.sub d, by rw [zero], fun j hj => ?_⟩
  obtain ⟨Γ', hΓ', -⟩ := gens j hj
  have same : Γ' = Γ := by
    have a := (h.gen_ok (.head _) hΓ).1; have b := (h.gen_ok (.head _) hΓ').1
    rw [← (ok hi).2.2.1] at a; rw [← (ok hj).2.2.1] at b
    exact Option.some.inj (b.symm.trans a)
  subst same
  obtain ⟨stored, x, e, a, kind⟩ := held j hj
  obtain ⟨row, src⟩ := Option.isSome_iff_exists.1 stored
  have ad : st.Admits D (K.owner j) su x j := ⟨⟨K, sits hj⟩, e, a⟩
  have ring := ring_eq h (.head _) (seated j hj).1
  have H := h.held hH (.head _) e a (seated j hj).1
  refine ⟨⟨sits hj, hΓ'⟩, (ok hj).2.1, ring, ⟨x, ad, fun l hl => ?_⟩, ?_⟩
  · obtain ⟨-, y, e', -⟩ := held l hl
    rw [(A.holds _ (.head _) _ _ _ _ e (seated j hj).1).2.2.2.1]
    exact (mem_sdiff.1 (A.holds _ (.head _) _ _ _ _ e' (seated l hl).1).2.2.2.2.1).1
  · simp only [State.barePoint, ad.code, pure_bind, src, val_bind, val_some?, val_guard, val_map, val_drawn, kind, if_true, Option.bind_some, Option.map_some]
    rw [(hF st (.head _) _ j (seated j hj).1).1 _ (.inl ⟨Γ', hΓ', key, row, src, rfl⟩), ring, H.com, ← kind, H.drawn_eq]

/-- A step that spares a place keeps its working key of a bare load. -/
theorem Did.spares_work (hH : Injective D.H) {x} (d : Did D C k s x s') (a : x.stops ≠ some p) {gen K shift rest}
    (e : (s.place p).works (D.H (.bare gen K R su shift rest)) = some ⟨su, .shift R, shift⟩) :
    (s'.place p).works (D.H (.bare gen K R su shift rest)) = some ⟨su, .shift R, shift⟩ := by
  refine Or.elim (a := (s'.place p).works = (s.place p).works) ?_ (fun h => h ▸ e) id
  cases d <;> first | exact .inl rfl | exact .inl (put_keep (·.works) rfl) | exact put_or (·.works) fun e => (a (e ▸ rfl)).elim | skip
  all_goals
    refine put_or (·.works) fun e' => ?_
    subst e'; subst_vars
    simp only [State.put_self, update_apply, hH.eq_iff, reduceCtorEq, if_false, Word.bare.injEq, e]
  split
  · simp_all
  · rfl

theorem load_ends (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : TraceOn D C k t (st :: tr)) (rows : RowsTrue D C k (st :: tr)) (serve : Serving st K G g)
    (held : ∀ j ∈ G, Stores st K R j ∧ ∃ x ∈ (st.place (K.owner j)).setups su, x.admitted = true ∧ x.kind = .whole) {lie}
    (e : Leads (On t) (loadBare D K G R su lie st) s) : (∃ tr', st :: tr <:+ s :: tr' ∧ TraceOn D C k t (s :: tr')) ∧
      (∀ p, ∃ w, s.place p = { st.place p with works := w }) ∧
      ∃ gen shift rest, (∀ j ∈ G, (s.place (K.owner j)).works (D.H (.bare gen K R su shift rest)) = some ⟨su, .shift R, shift⟩) ∧
        ∀ k', Trace D C k' (st :: tr) → RowsTrue D C k' (st :: tr) → shift = k' g - st.sumAt D t su (.shift R) (·.1.1) 0 := by
  obtain ⟨adm, all, Γ, O, deg, -, good⟩ := load_ready (t := t) hD hC h.trace rows serve held
  have size : K.N - K.f ≤ #G := serve.2.2.1
  have big := adm.1.2.2.1
  rw [loadBare, leads_bind] at e
  obtain ⟨sent, e₀, e⟩ := e
  obtain rfl : sent = listed G fun j => some (O ((D.ring K).pt j)) := leads_mapM (fun j hj b e => by
    rw [leads_map] at e
    obtain ⟨r, e, rfl⟩ := e
    rw [← (plain_step D C k st (.bare (K.owner j) R su)).leads_on.1 e]
    simp only [step, bare, val_bind, (good j (mem_rising.1 hj)).2.2.2.2, Option.bind_some, val_pure]; rfl) e₀
  have point {j} (hj : j ∈ G) : (if j ∈ G then ((listed G fun j => some (O ((D.ring K).pt j))).lookup j).join else lie j) = some (O ((D.ring K).pt j)) := by
    rw [if_pos hj, lookup_listed, if_pos hj]; rfl
  have room := (adm.1.lines all).points
  dsimp only at e
  split at e
  · rename_i no
    exact (decode_none (hD.rings _) no deg (Q := G) (fun j hj => mem_filter.2 ⟨all hj, by rw [point hj]; rfl⟩) room (by omega) (by omega)
      fun j hj => by rw [point hj]; rfl).elim
  rename_i c yes
  obtain ⟨len, Q, sub, many, meets⟩ := decode_some yes
  replace sub := sub.trans (filter_subset _ _)
  replace meets (j) (a : j ∈ Q) (b : j ∈ G) : poly c ((D.ring K).pt j) = O ((D.ring K).pt j) := by have := meets j a; rw [point b] at this; exact this.symm
  have fits (x) : poly c x = O x := by
    refine (hD.rings K.setting.profile).deg_unique (Q := Q ∩ G) (adm.1.lines (inter_subset_left.trans sub)).points ?_ (Deg.poly len.le) deg
      (fun j hj => meets j (mem_inter.1 hj).1 (mem_inter.1 hj).2) x
    have := card_le_card (union_subset sub all); have := card_union_add_card_inter Q G; have := K.card_all; omega
  rw [leads_bind] at e
  obtain ⟨s₁, e₁, e₂⟩ := e
  obtain ⟨kid, name⟩ : ∃ kid, kid = D.H (.bare (D.H (.genesis Γ)) K R su (c.headD 0) (D.H (.rest c.tail))) := ⟨_, rfl⟩
  obtain ⟨⟨same, tr₁, f₁, h₁⟩, signed, -⟩ := leads_fold (I := fun s => s.place = st.place ∧ ∃ tr', st :: tr <:+ s :: tr' ∧ TraceOn D C k t (s :: tr'))
    (Q := fun j s => (K.owner j, D.H (.claim K j .loaded kid)) ∈ s.logs.sigs) (fun s j s' hj ⟨same, tr, f, h⟩ e => by
      obtain ⟨m, -, ring, -, v⟩ := good j (mem_rising.1 hj)
      obtain ⟨h', e⟩ := h.attempt (.vouch (K.owner j) R su c) e
      have a : s.member D (K.owner j) = pure (K, j, Γ) := by rw [← m.code]; simp only [State.member, State.seat, same]
      have b : s.barePoint D (K.owner j) R su = st.barePoint D (K.owner j) R su := by simp only [State.barePoint, State.admitted, State.seat, same]
      simp only [step, vouch, a, b, pure_bind, val_bind, v, Option.bind_some, val_guard, len, ring, fits, and_self, if_true, val_pure, reduceCtorEq, false_and,
        false_or, Option.some.injEq, Prod.mk.injEq, ← name] at e
      obtain ⟨-, -, rfl⟩ := e
      exact ⟨⟨same, _, f.trans (List.suffix_cons _ _), h'⟩, by simp, fun _ h => List.mem_append_left _ h⟩) ⟨rfl, tr, List.suffix_rfl, h⟩ e₁
  obtain ⟨⟨-, form, h₂⟩, works, -⟩ := leads_fold (I := fun s => s.logs = s₁.logs ∧ (∀ p, ∃ w, s.place p = { st.place p with works := w }) ∧
      ∃ tr', st :: tr <:+ s :: tr' ∧ TraceOn D C k t (s :: tr'))
    (Q := fun j s => (s.place (K.owner j)).works kid = some ⟨su, .shift R, c.headD 0⟩) (fun s j s' hj ⟨logs, form, tr, f, h⟩ e => by
      obtain ⟨m, -, -, ⟨x, ad, sub⟩, -⟩ := good j (mem_rising.1 hj)
      obtain ⟨h', e⟩ := h.attempt (.holdBare (K.owner j) R su (c.headD 0) (D.H (.rest c.tail)) G) e
      obtain ⟨w, hw⟩ := form (K.owner j)
      have a : s.member D (K.owner j) = pure (K, j, Γ) := by rw [← m.code]; simp only [State.member, State.seat, hw]
      have b : s.admitted D (K.owner j) su = _ := Eq.trans (by simp only [State.admitted, State.seat, hw]) ad.code
      have sg : ∀ l ∈ G, s.Signed D K l (.claim K l .loaded kid) := fun l hl => ⟨_, (good l hl).2.1, .inr (logs ▸ signed l (mem_rising.2 hl))⟩
      simp only [step, holdBare, State.hold, a, b, pure_bind, val_bind, val_guard, ← name, if_pos (And.intro sub (show 2 * K.f + 1 ≤ #G by omega)), if_pos sg,
        Option.bind_some, val_pure, reduceCtorEq, false_and, false_or, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, -, rfl⟩ := e
      refine ⟨⟨logs, fun q => ?_, _, f.trans (List.suffix_cons _ _), h'⟩, by simp, fun i h => ?_⟩ <;> rw [State.put_place] <;> split
      · subst q; exact ⟨_, by rw [hw]⟩
      · exact form q
      · simp
      · exact h) ⟨rfl, fun p => ⟨_, by rw [same]⟩, tr₁, f₁, h₁⟩ e₂
  refine ⟨h₂, form, _, _, _, fun j hj => name ▸ works j (mem_rising.2 hj), fun k' h' rows' => ?_⟩
  obtain ⟨-, -, _, O', deg', zero, good'⟩ := load_ready (t := t) hD hC h' rows' serve held
  rw [← zero, ← poly_at_zero (T := T), fits]
  exact (hD.rings _).deg_unique room (by omega) deg deg' (fun j hj => Option.some.inj ((good j hj).2.2.2.2.symm.trans (good' j hj).2.2.2.2)) 0
/-- The pieces of an admitted whole set-up, on one table. -/
theorem leads_allPieces (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (s :: tr)) {x} (ad : s.Admits D p su x j) (kind : x.kind = .whole) {o}
    (e : Leads (On t) (allPieces D s p R su).run o) : o = some (s.sumAt D t su (.shift R) (·.1.1) 0) := by
  obtain ⟨K, sits⟩ := ad.sits
  have plain : Plain (allPieces D s p R su) := (plain_admitted ..).bind fun _ => .sumOver _ fun _ => .map _ (.read _ _ _)
  rw [← plain.leads_on.1 e, (h.held hD.names (.head _) ad.setup ad.admitted sits.seat).zero hD hC (by simp [kind]), allPieces, ad.code, pure_bind]
  exact val_sumOver t _ _ _ fun _ _ => by simp

theorem loadEnds : LoadEnds := fun T D C e₁ e₂ e₃ q q' X A pick lie B hD hC hA _ => by
  have hH := hD.names
  refine thenRounds_le hD hC hA pick B _ _ _ fun t x st k tr z b h runs e last => ?_
  generalize pick x = y at e last
  obtain ⟨K, G, R, su, g⟩ := y
  obtain ⟨sums, read, rfl⟩ := (leads_bind ..).1 last
  rintro ⟨serve, held, no⟩
  simp only [List.foldlM_cons, List.foldlM_nil, leads_bind, leads_pure] at e
  obtain ⟨z, ⟨s, e, e'⟩, rfl⟩ := e
  obtain ⟨⟨tr', f, h'⟩, form, gen, shift, rest, works, true_⟩ := load_ends hD hC h (rows_of_runs hD hC h.trace runs) serve held e
  obtain ⟨⟨tr₂, f₂, h₂⟩, kept⟩ := calm_serve hH h' e'
  have old := h₂.trace.suffix (f.trans f₂) (by simp)
  obtain rfl : sums = listed G fun _ => some (z.2.1.sumAt D t su (.shift R) (·.1.1) 0) := leads_mapM (fun j hj b e => by
    obtain ⟨o, e₁, rfl⟩ := (leads_map ..).1 e
    replace hj := mem_rising.1 hj
    obtain ⟨-, y, a, ad, kind⟩ := held j hj
    obtain ⟨w, hw⟩ := form (K.owner j)
    obtain ⟨b, a'⟩ := (kept j hj).setups su y (by rw [hw]; exact a)
    have sits : s.Sits D (K.owner j) K j :=
      ⟨(h.trace.seat_ok (.head _) (serve.2.1 j hj).1).1, by rw [hw]; exact (serve.2.1 j hj).2, by rw [hw]; exact (serve.2.1 j hj).1⟩
    exact congrArg (j, ·) (leads_allPieces hD hC h₂.trace ⟨⟨K, (kept j hj).sits sits⟩, a', by rw [ad]; rfl⟩ kind e₁)) read
  refine no ⟨_, fun j hj => ⟨_, (calm_keeps (P := fun s => ∀ j ∈ G, (s.place (K.owner j)).works _ = _)
    (fun _ _ _ _ _ _ d a b j hj => d.spares_work hH (a j hj).1 (b j hj)) h' works e').2 j hj, rfl, rfl, ?_⟩⟩
  obtain ⟨-, y, a, ad, -⟩ := held j hj
  rw [lookup_listed, if_pos hj, true_ _ old (rows_of_runs hD hC old runs), sub_sub_cancel,
    h₂.trace.sumAt_eq hH ((f.trans f₂).subset (.head _)) (h.trace.admitted (.head _) a ad)]
  rfl

end KeyMoves
