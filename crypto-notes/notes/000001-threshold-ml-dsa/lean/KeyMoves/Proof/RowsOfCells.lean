import KeyMoves.Proof.RowsDefs

/-! # True runs give true rows and cells -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

/-- A new row comes from the end of a resharing, or from cells that passed their tests. -/
theorem Did.row_from {x s'} (d : Did D C k s x s') {name v row sh} (e : (name, ⟨v, some (row, sh)⟩) ∈ (s'.place p).rows) :
    (name, ⟨v, some (row, sh)⟩) ∈ (s.place p).rows ∨
    (∃ n r, (s.place p).runs n = some r ∧ r.step = 7 ∧ r.me.new = true ∧ r.rid = sh.rid ∧ row = fun u => poly r.row ((D.at p).pt u)) ∨
    ∃ K u Q, ∃ c : ℕ → Cell T, (s.place p).seat = some (K, u) ∧ #Q = K.f + 1 ∧ row = (fun y => (D.at p).through Q c ((D.at p).pt y)) ∧
      ∀ j ∈ Q, ((∃ salt, sh.meets s j u salt (c j)) ∨ ∃ salt, sh.meets s u j salt (c j)) ∧ (D.at p).Comb sh.coin (c j) = sh.hat (D.at p) j u := by
  cases d <;> first | exact .inl e | exact .inl (put_keep (·.rows) rfl ▸ e) | skip
  case store p' n offset Q r old new G sh' live step rows gen me sub size heard sheet free =>
    rcases put_cases (P := fun z => (name, ⟨v, some (row, sh)⟩) ∈ z.rows) e with ⟨rfl, e⟩ | ⟨-, e⟩
    swap; · exact .inl e
    refine (List.mem_append.1 e).imp_right fun e => .inl ?_
    cases List.mem_singleton.1 e
    exact ⟨n, r, live.run, step, me, by rw [sheet], rfl⟩
  case mend p' sh' X Q K u G member key many claims size cells free =>
    rcases put_cases (P := fun z => (name, ⟨v, some (row, sh)⟩) ∈ z.rows) e with ⟨rfl, e⟩ | ⟨-, e⟩
    swap; · exact .inl e
    refine (List.mem_append.1 e).imp_right fun e => .inr ?_
    cases List.mem_singleton.1 e
    refine ⟨K, u, Q, _, member.seat, size, rfl, fun j hj => ?_⟩
    obtain ⟨c, hc, a, b⟩ := cells j hj
    rw [show _ = some c from hc]
    exact ⟨a.imp (fun ⟨y, _, h⟩ => ⟨y, h⟩) fun h => ⟨_, h⟩, b⟩
  all_goals rcases put_cases (P := fun z => (name, ⟨v, some (row, sh)⟩) ∈ z.rows) e with ⟨rfl, e⟩ | ⟨-, e⟩ <;>
    first | exact .inl e | exact .inl (List.mem_filter.1 e).1 | simp at e
theorem Run.Fine.sets_all (f : r.Fine D p n) (h2 : 2 ≤ r.step) (e : r.Rows old new) : r.sets.1 ⊆ old.all ∧ r.sets.2 ⊆ new.all := by
  have key (l : Role) (hl : l ∈ r.cast) : l.index ∈ (r.invite.side l.new).all := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (f.lines _ (f.cast_invited h2 hl)); exact Com.mem_all_of_line hz
  exact ⟨fun i hi => e.side.1 ▸ key ⟨false, i⟩ (mem_roles.2 hi), fun i hi => e.side.2 ▸ key ⟨true, i⟩ (mem_roles.2 hi)⟩
theorem Run.Fine.admissible (f : r.Fine D p n) (e : r.Rows old new) : old.Admissible D ∧ new.Admissible D :=
  ⟨e.side.1 ▸ f.sides false, e.side.2 ▸ f.sides true⟩

/-- The sheet is that of the run `r`, which is true with `m` and `M`. -/
structure TrueSheet (D : Design T) (tr : List (State T)) (K : Com T) (sh : Sheet T) (q n : ℕ) (r : Run T) (m : T.A → Cell T) (M : T.A → T.A → Cell T) : Prop where
  (was : Was tr q n r) (rows : r.Rows sh.old K) (step : r.step = 10) (rid : r.rid = sh.rid) (task : ∃ P, r.task = some (.rows r.sets.1 sh.set sh.key P))
  (seals : r.seals = sh.seals) (coin : r.coin = sh.coin) (listed : r.rows = sh.rows) (offset : r.offset = sh.offset)
  (ring : D.ring sh.old = D.ring K) (good : TrueRun D tr r sh.old K m M)
theorem Trace.true_sheet (hH : Injective D.H) (h : Trace D C k tr) (g : RunsTrue D tr) (hs : s ∈ tr) {name v row sh}
    (e : (name, ⟨v, some (row, sh)⟩) ∈ (s.place p).rows) (hK : (s.place p).seat = some (K, j)) : ∃ q n r m M, TrueSheet D tr K sh q n r m M := by
  obtain ⟨_, _, G, -, hG, -⟩ := h.rows_stored hH hs e
  obtain ⟨-, -, -, -, q, n, r, P, a, b, c, d, t, e₁, e₂, e₃, e₄⟩ := h.stored_row hH hs e hK hG
  obtain ⟨m, M, good⟩ := g q n r _ _ a b (by omega)
  exact ⟨q, n, r, m, M, a, b, c, d, ⟨P, t⟩, e₁, e₂, e₃, e₄, by rw [Design.ring, (h.passed hH a b (by omega)).2.1]; rfl, good⟩
variable {sh : Sheet T} {low : T.A → Cell T} {M : T.A → T.A → Cell T}
theorem TrueSheet.set (z : TrueSheet D tr K sh q n r low M) : r.sets.2 = sh.set := by obtain ⟨P, e⟩ := z.task; rw [Run.sets, e]; rfl
/-- Hashes are listed for lines of the committee only. -/
theorem TrueSheet.meets_all (z : TrueSheet D tr K sh q n r low M) (h : Trace D C k tr) {salt c} (e : sh.meets s j u salt c = true) : j ∈ K.all ∧ u ∈ K.all := by
  obtain ⟨hash, hh⟩ := h.seals_listed z.was z.rows (by have := z.step; omega)
  simp only [Sheet.meets, ← z.seals, hh, lookup_listed, decide_eq_true_eq, Option.mem_def, Option.bind_eq_some_iff] at e
  obtain ⟨x, ⟨y, a, b⟩, -⟩ := e
  split_ifs at a with hj
  cases a
  rw [lookup_listed] at b
  split_ifs at b with hu
  exact ⟨((h.fine z.was).sets_all (by have := z.step; omega) z.rows).2 hj, mem_of_mem_erase hu⟩
/-- Each row that is stored with this sheet is a row of `M`. -/
theorem TrueSheet.row_true (hD : D.Ok e₁ e₂ e₃) (z : TrueSheet D tr K sh q n r low M) (h : Trace D C k tr) (hs : s ∈ tr) {name v row}
    (e : (name, ⟨v, some (row, sh)⟩) ∈ (s.place p).rows) (hK : (s.place p).seat = some (K, j)) (u : ℕ) : row u = M ((D.ring K).pt j) ((D.ring K).pt u) := by
  have hR : (D.ring K).Ok e₁ e₂ e₃ := hD.rings _
  have good := z.good
  obtain ⟨x, s₀, s₁, pre, i, a, b, c⟩ := h.first (P := fun s => (name, (⟨v, some (row, sh)⟩ : Stored T)) ∈ (s.place p).rows) nofun hs e
  have seat {y} (e : (s₀.place p).seat = some y) : y = (K, j) := Option.some.inj ((c.seat _ _ (i.did.before.seat _ _ e)).symm.trans hK)
  rcases (i.did.row_from b).resolve_left a with ⟨n', r', run, step, me, rid, rfl⟩ | ⟨K', u', Q, cell, se, size, rfl, cells⟩
  · have := seat (i.trace.tail.seat_of_run (.head run))
    have me' : r'.me = ⟨true, j⟩ := by rw [← me, ← (Prod.mk.inj this).2]
    rw [ring_eq h hs hK, ← z.ring]
    exact good.row j r' ⟨p, n', ⟨s₀, i.old, run⟩, by omega, rid.trans z.rid.symm, me'⟩ _
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (seat se)
    rw [ring_eq h hs hK] at cells ⊢
    have hat := good.hat sh z.listed.symm
    have one := good.cells sh z.seals.symm s₀ i.old
    rw [z.ring, z.coin] at hat one
    have all : ∀ j ∈ Q, j ∈ K'.all ∧ cell j = M ((D.ring K').pt u') ((D.ring K').pt j) := fun j hj => by
      obtain ⟨⟨_, a⟩ | ⟨_, a⟩, b⟩ := cells j hj
      · exact ⟨(z.meets_all h a).1, (one _ _ _ _ a (b.trans (hat _ _))).trans (good.sym _ _)⟩
      · exact ⟨(z.meets_all h a).2, one _ _ _ _ a (b.trans ((hat _ _).trans (by rw [good.sym])))⟩
    exact (Rings.through_congr _ (fun j hj => (all j hj).2) _).trans
      (hR.through_deg ((h.seat_ok hs hK).2.2.2.1.lines fun j hj => (all j hj).1).points (by omega) (good.deg _) _)
/-- Where a row is stored, each line of the task outside `C` has bound and listed its true cells. -/
theorem TrueSheet.bound_true (hH : Injective D.H) (z : TrueSheet D tr K sh q n r low M) (h : Trace D C k tr) (hs : s ∈ tr) {name v row}
    (e : (name, ⟨v, some (row, sh)⟩) ∈ (s.place p).rows) (hK : (s.place p).seat = some (K, j)) {l} (hl : l ∈ sh.set \ K.bad D) (hu : u ∈ K.all.erase l) :
    ∃ q, K.line l = some (q, q) ∧ (saltOf D q sh.rid K u, M ((D.ring K).pt l) ((D.ring K).pt u)) ∈ s.bound ∧
      (sh.seals.lookup l).bind (·.lookup u) = some (.honest (saltOf D q sh.rid K u)) := by
  obtain ⟨pre, sub, h'⟩ := h.upTo hs
  obtain ⟨_, _, G, -, hG, -⟩ := h.rows_stored hH hs e
  obtain ⟨-, -, -, -, q', n', r', P, a, b, c, d, ta, se, -⟩ := h'.stored_row hH (.head _) e hK hG
  obtain ⟨-, -, who, hw, -⟩ := h'.passed hH a b (by omega)
  have set : r'.sets.2 = sh.set := by rw [Run.sets, ta]; rfl
  obtain ⟨w, me, s7, ri, th⟩ := hw ⟨true, l⟩ (mem_roles.2 (by simpa only [set, if_true] using (mem_sdiff.1 hl).1))
    (by simpa only [Run.Good, b.side.2] using (mem_sdiff.1 hl).2)
  generalize who ⟨true, l⟩ = y at w me s7 ri th
  obtain ⟨q₁, n₁, y⟩ := y
  dsimp only at w me s7 ri th
  have ro : y.Rows sh.old K := by simpa only [Run.Rows, (h'.same_rid hH w a (by omega) (by omega) ri).1] using b
  have own := (h'.own_seals w ro (by omega) (by rw [me])).1
  obtain ⟨hash, hh⟩ := h'.seals_listed w ro (by omega)
  have seals := ((h'.same_th hH w a (by omega) (by omega) th).2 (by omega)).2.1
  obtain ⟨s₀, x, s₁, pre', r₀, r₁, i, -, next, run, lo, hi⟩ := h'.crossed w (i := 3) (by omega)
  have s4 : r₁.step = 4 := by cases next <;> dsimp only at hi ⊢ <;> omega
  have w₁ : Was (s :: pre) q₁ n₁ r₁ := ⟨s₁, i.new, run⟩
  obtain ⟨iv, me₁, -, -, -, ri₁, -⟩ := h'.alike w w₁ (by omega) (by omega)
  have f := h'.fine w
  refine ⟨q₁, by simpa only [me, ro.side.2] using f.line, (h'.bound_iff hH).2 ⟨q₁, n₁, r₁, sh.old, K, u, w₁, by simpa only [Run.Rows, iv] using ro, s4,
    by rw [me₁, me], by rwa [me₁, me], ?_⟩, ?_⟩
  · rw [ri₁, ri, d, f.ring, me, ro.side.2, z.good.row l r₁ ⟨q₁, n₁, w₁.within sub.subset, s4.ge, by rw [ri₁, ri, d, z.rid], me₁.trans me⟩, z.ring]
  · rw [hh, me] at own
    obtain ⟨o₁, o₂⟩ := mem_listed.1 own
    rw [← se, ← seals, hh, lookup_listed, if_pos o₁, Option.bind_some, ← o₂, lookup_map_pair, if_pos (mem_rising.2 hu), ri, d]
theorem cells_of_runs (hD : D.Ok e₁ e₂ e₃) (h : Trace D C k tr) (g : RunsTrue D tr) : CellsTrue D tr := by
  intro K sh
  have hH := hD.names
  have form {s p x} (hs : s ∈ tr) (e : x ∈ (s.place p).rows.lookup (D.H (.sheet sh))) : ∃ v row, x = ⟨v, some (row, sh)⟩ := by
    obtain ⟨_, _, G, -, -, -, ⟨-, -, b, -, e', -⟩ | ⟨row, sh', e', -⟩⟩ := h.rows_stored hH hs (mem_of_lookup e)
    · cases hH e'
    · obtain ⟨a, rfl⟩ := Prod.mk.inj e'
      cases hH a; exact ⟨_, _, rfl⟩
  by_cases ex : ∃ q n r low M, TrueSheet D tr K sh q n r low M
  · obtain ⟨q, n, r, low, M, z⟩ := ex
    refine ⟨M, z.good.sym, z.good.deg, fun s hs p j hK x hx => ?_⟩
    obtain ⟨v, row, rfl⟩ := form hs hx
    rw [ring_eq h hs hK]
    refine ⟨fun y hy u => ?_, fun a b => ?_, fun l hl u hu => ?_⟩
    · cases hy; exact z.row_true hD h hs (mem_of_lookup hx) hK u
    · rw [← z.ring, ← z.coin]; exact z.good.hat sh z.listed.symm a b
    · obtain ⟨q, a, b, c⟩ := z.bound_true hH h hs (mem_of_lookup hx) hK hl hu
      exact ⟨q, a, decide_eq_true ⟨_, c, .inl ⟨rfl, b⟩⟩⟩
  · refine ⟨fun _ _ => 0, fun _ _ => rfl, fun _ => .const _ _, fun s hs p j hK x hx => (ex ?_).elim⟩
    obtain ⟨v, row, rfl⟩ := form hs hx
    exact h.true_sheet hH g hs (mem_of_lookup hx) hK

end KeyMoves
