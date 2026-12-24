import KeyMoves.Proof.KeyLoadsHeld
import KeyMoves.Proof.LoadsTime

/-! # Sums of pieces as polynomials, true wires and the bare load -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr : List (State T)}
  {p j : ℕ} {K : Com T} {su name : T.Name} {x : Setup T} {M : Type} [AddCommGroup M] [Module T.A M] {use : Use T} {part : Val T → M} {l : Load T}

/-- The request under a name, and the number of the key under a digest of genesis. -/
def Design.orderOf (D : Design T) (name : T.Name) : Order T := match D.word name with | .order o => o | _ => ⟨name, D.noCom, name, name, [], []⟩
def Design.keyOf (D : Design T) (gen : T.Name) : ℕ := match D.word gen with | .genesis G => G.key | _ => 0
theorem Design.orderOf_H (hH : Injective D.H) (o : Order T) : D.orderOf (D.H (.order o)) = o := by simp only [orderOf, word_H hH]
theorem Design.keyOf_H (hH : Injective D.H) (G : Genesis T) : D.keyOf (D.H (.genesis G)) = G.key := by simp only [keyOf, word_H hH]
/-- The sum of all pieces under a label, as a polynomial. -/
def State.sumAt (st : State T) (D : Design T) (t : Pos T → Val T) (su : T.Name) (use : Use T) (part : Val T → M) (a : T.A) : M := let s := D.frame su
  ((D.forest s.K s.kind s.L).members.map fun U => (D.ring s.K).offAt U a • part (t (some (namedSeeds D st su s U), D.H (.seed su U use)))).sum
theorem State.sumAt_congr {t'} (h : ∀ key U, t (some key, D.H (.seed su U use)) = t' (some key, D.H (.seed su U use))) :
    st.sumAt D t su use part = st.sumAt D t' su use part := by funext a; simp only [State.sumAt, h]
theorem Held.drawn_eq (H : Held D st j K su x) :
    x.drawnV D t (D.ring K) su (D.forest K x.kind x.L) j use part = st.sumAt D t su use part ((D.ring K).pt j) := by
  simp only [Setup.drawnV, State.sumAt, H.frame]
  refine list_filter _ _ _ _ fun U hU => ?_
  by_cases hj : j ∈ U
  · simp [hj, ← Rings.off_eq, Rings.off_mem _ hj]
  · rw [if_pos (by simpa using hj), H.named U (mem_members hU) hj]; rfl
theorem Held.deg (hC : C.Ok D) (H : Held D st j K su x) (hk : x.kind ≠ .pairs) : Deg (D.forest K x.kind x.L).degree (st.sumAt D t su use part) := by
  unfold State.sumAt
  simp only [H.frame]
  exact Deg.listSum _ fun U hU => (((D.ring _).deg_offAt U).smul (Deg.const 0 _)).mono ((H.family hC hk).2.2.2 U (mem_members hU)).2.le
theorem Held.zero (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (H : Held D st j K su x) (hk : x.kind ≠ .pairs) : st.sumAt D t su use part 0 =
    ((D.forest x.K x.kind x.L).members.map fun U => part (t (some (namedSeeds D st su x U), D.H (.seed su U use)))).sum := by
  simp only [State.sumAt, H.frame, H.com, namedSeeds]
  refine congrArg _ (List.map_congr_left fun U hU => ?_)
  rw [Design.ring, (hD.rings _).offAt_zero (H.adm.1.lines ((H.family hC hk).2.2.2 U (mem_members hU)).1), one_smul]
theorem Trace.sumAt_eq (hH : Injective D.H) (h : Trace D C k (st :: tr)) (hs : s ∈ st :: tr) (ad : su ∈ s.past.admitted) :
    s.sumAt D t su use part = st.sumAt D t su use part := by
  obtain ⟨x₀, pair, A⟩ := h.agreed hH ((h.before hs).admitted ad)
  obtain ⟨heard, list, nm⟩ := A.name
  have fr : (D.frame su).K = x₀.K ∧ (D.frame su).kind = x₀.kind ∧ (D.frame su).L = x₀.L := by
    simp [nm, suOf, Design.frame, Design.taskOf, Design.word_H hH]
  funext a
  refine congrArg _ (List.map_congr_left fun U hU => ?_)
  have hU := mem_members hU
  rw [fr.1, fr.2.1, fr.2.2] at hU
  rw [A.named s hs ad _ fr.1 fr.2.2 U hU, A.named st (.head _) ((h.before hs).admitted ad) _ fr.1 fr.2.2 U hU]

/-- All points under the source of the request lie on `F`, which has the key at 0. -/
def Lies (D : Design T) (k : ℕ → T.V) (tr : List (State T)) (o : Order T) (F : T.A → T.V) : Prop := Deg o.K.f F ∧ F 0 = k (D.keyOf o.gen) ∧
  ∀ s ∈ tr, ∀ p j G, s.Member D p o.K j G → G.key = D.keyOf o.gen → ∀ row ∈ (s.place p).rows.lookup o.source, row.point = F ((D.ring o.K).pt j)
theorem RowsTrue.lies (h : Trace D C k tr) (h₁ : RowsTrue D C k tr) (o : Order T) : ∃ F, Lies D k tr o F := by
  obtain ⟨F, a, b, c⟩ := h₁ o.K o.source (D.keyOf o.gen)
  exact ⟨F, a, b, fun s hs p j G m g row e => ring_eq h hs m.seat ▸ (c s hs p j m.seat).1 _ (.inl ⟨G, m.gen, g, row, e, rfl⟩)⟩
theorem TraceOn.wire_true (hH : Injective D.H) (h : TraceOn D C k t (st :: tr)) (hs : s ∈ st :: tr) (e : (s.place p).loads name = some l)
    (hK : (s.place p).seat = some (K, j)) {F} (hF : Lies D k (st :: tr) l.order F) :
    l.wire = F ((D.ring K).pt j) - st.sumAt D t l.order.su (.mask name) (·.1.1) ((D.ring K).pt j) := by
  obtain ⟨s₀, h₀, j', G, x, nc, row, m, a, -, src, gen, -, w⟩ := h.load_from hs e
  cases ((h.trace.before hs).seat _ _ hK).symm.trans ((h.trace.before h₀).seat _ _ m.seat)
  have H := h.trace.held hH h₀ a.setup a.admitted m.seat
  rw [w, hF.2.2 s₀ h₀ p j G m (by rw [gen, D.keyOf_H hH]) row src, ring_eq h.trace h₀ m.seat, H.com, H.drawn_eq]

/-- The shift under a bare name that `2f + 1` lines have signed is true. -/
theorem bare_true (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : TraceOn D C k t (st :: tr)) (h₁ : RowsTrue D C k (st :: tr)) {G R shift rest} {Q : Finset ℕ}
    (adm : K.Admissible D) (signed : ∀ l ∈ Q, st.Signed D K l (.claim K l .loaded (D.H (.bare (D.H (.genesis G)) K R su shift rest)))) (size : 2 * K.f + 1 ≤ #Q) :
    (D.frame su).kind = .whole ∧ shift = k G.key - st.sumAt D t su (.shift R) (·.1.1) 0 := by
  have hH := hD.names
  obtain ⟨F, deg, zero, F'⟩ := h₁ K R G.key
  have one (l) (hl : l ∈ Q \ K.bad D) : (D.frame su).kind = .whole ∧ Deg K.f (st.sumAt D t su (.shift R) (·.1.1)) ∧ l ∈ K.all ∧ ∃ c, rest = D.H (.rest c) ∧
      c.length = K.f ∧ poly (shift :: c) ((D.ring K).pt l) = F ((D.ring K).pt l) - st.sumAt D t su (.shift R) (·.1.1) ((D.ring K).pt l) := by
    obtain ⟨q, line, -, sg⟩ := h.trace.claim_good hH (mem_sdiff.1 hl).2 (signed l (mem_sdiff.1 hl).1)
    obtain ⟨a, o, s₀, s₁, pre, post, e, -, n, sg, v⟩ := h.began (P := fun s => (q, _) ∈ s.logs.sigs) (by simp) (.head _) sg
    have h₀ : s₀ ∈ st :: tr := by simp [e]
    obtain ⟨w, nm, sg⟩ := ((Did.of_val v).sigs sg).resolve_left n
    replace nm := hH nm
    dsimp only at sg
    cases sg <;> simp only [hH.eq_iff, reduceCtorEq, Word.claim.injEq, Word.bare.injEq, Word.genesis.injEq, false_and, and_false, true_and] at nm
    rename_i R' su' c K' j G' x row m ad src kind len
    obtain ⟨rfl, rfl, rfl, -, rfl, rfl, rfl, rfl⟩ := nm
    have H := h.trace.held hH h₀ ad.setup ad.admitted m.seat
    have hk : x.kind ≠ .pairs := by simp [kind]
    simp only [step, vouch, State.barePoint, val_bind, val_some?, val_guard, val_map, val_drawn, Option.bind_eq_some_iff, src, Option.some.injEq,
      exists_eq_left', Option.map_some] at v
    obtain ⟨⟨K', j', G'⟩, m', _, ⟨⟨x', j'', y⟩, ad', -, -, rfl⟩, _, g, -⟩ := v
    obtain ⟨a, b⟩ := member_of m'
    obtain ⟨⟨_, a'⟩, b', -, rfl⟩ := admitted_of ad'
    cases a.symm.trans m.seat; cases a'.symm.trans m.seat; cases b'.symm.trans ad.setup
    obtain ⟨-, g⟩ := by simpa only [ite_eq_iff, reduceCtorEq, and_false, or_false, and_true] using g
    have d := H.deg (t := t) (use := .shift R) (part := (·.1.1)) hC hk
    rw [(H.fits.2.1 kind).2.1] at d
    obtain ⟨c₀, c, rfl⟩ := List.exists_cons_of_length_eq_add_one len
    refine ⟨H.frame.2.1.trans kind, d, Com.mem_all_of_line line, c, rfl, by simpa using len, ?_⟩
    rw [(F' s₀ h₀ q l m.seat).1 _ (.inl ⟨G, m.gen, rfl, row, src, rfl⟩), ring_eq h.trace h₀ m.seat, H.com, H.drawn_eq] at g
    exact g
  have card : K.f < #(Q \ K.bad D) := by have := le_card_sdiff (K.bad D) Q; have := adm.2; omega
  obtain ⟨l, hl⟩ := card_pos.1 (Nat.zero_lt_of_lt card)
  obtain ⟨kind, d, -, c, rfl, len, -⟩ := one l hl
  refine ⟨kind, ?_⟩
  rw [← zero]
  refine Eq.trans (by simp [poly_at_zero]) ((hD.rings _).deg_unique (adm.1.lines fun i hi => (one i hi).2.2.1).points card
    (Deg.poly (c := shift :: c) (by simp [len])) (deg.sub d) (fun i hi => ?_) 0)
  obtain ⟨-, -, -, c', e, -, v⟩ := one i hi
  cases Word.rest.inj (hH e); exact v

end KeyMoves
