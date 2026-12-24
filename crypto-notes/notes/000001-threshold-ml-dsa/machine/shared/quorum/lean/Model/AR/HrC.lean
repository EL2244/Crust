import Model.AR.HrB
namespace E2E.AR
open Lean.Grind MM Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x y : SB K} {σ : Sh K} {z : RW K} {p : Party} {D : RDisk}

theorem nat_id {a b : Nat} (ha : a < 256) (hb : b < 256) (h : (nat a : FP) = nat b) : a = b :=
  nat_inj (p := Fields.P) (Nat.lt_trans ha (by decide)) (Nat.lt_trans hb (by decide)) h
theorem Noted.rests {k i j th} {who : Id} (h : Noted c s x k i j th ⟨[nat who.val], []⟩) : Rests c s x th who := by
  rcases h with ⟨w, a, r⟩ | ⟨l, p, h, ys, u, a, _⟩
  · simp only [noteCall, KCall.echo.injEq, Vec.mk.injEq, List.cons.injEq] at a
    exact Fin.ext (nat_id who.isLt w.isLt a.2.2.2.2.1.1) ▸ r
  · simp only [ticketCall, KCall.echo.injEq, Vec.mk.injEq, List.cons.injEq] at a
    exact nomatch a.2.2.2.2.1.2
theorem Rests.grow {cx : Y} {who : Id} (h : Rests c s x cx who) (g : Grow x y) : Rests c s y cx who :=
  (Noted.mono (k := .val []) (i := who) (j := who) (.inl ⟨who, rfl, h⟩) (fun _ _ m => m) g).rests
theorem RInv.noted (R : RInv c s x σ z) {k i j th v} (h : (look x.1.priv (k, .echo .acc i j th v)).isSome) :
    Hot x k ∨ Noted c s x k i j th v := by
  obtain ⟨u, e⟩ := Option.isSome_iff_exists.1 h
  rcases R.inv.echo _ _ _ _ _ _ _ e with a | ⟨P, m, hs, ρ, a, _, _, t, _⟩ | a
  · exact .inl a
  · rcases a with a | a
    · obtain ⟨_, C, _⟩ := a.sent.core; exact absurd t (C.no_acc j)
    · cases a.1
  · exact .inr a
theorem hs_one (so : Sound x) {q q' : PCall} {a : Y} (h : Hs x q a) (h' : Hs x q' a) : q = q' := by
  obtain ⟨u, a1, a2⟩ := h; obtain ⟨u', b1, b2⟩ := h'
  cases so.inj _ _ u u' rfl rfl a1 b1 (a2.trans b2.symm); rfl
theorem fellow {m : Cmt} {i : Fin 128} {l : Id} (h : l ∈ fellows m (oldId i)) : ∃ w : Fin 128, l = oldId w ∧ w.val < m.N ∧ w ≠ i := by
  obtain ⟨a, b⟩ := List.mem_filter.1 h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 a
  exact ⟨w, rfl, of_decide_eq_true (List.mem_filter.1 hw).2, fun e => of_decide_eq_true b (by rw [e])⟩
theorem old_one {a b : Fin 128} (h : oldId a = oldId b) : a = b := Fin.ext (show (oldId a).val = (oldId b).val from congrArg Fin.val h)
theorem zip_nodup {γ : Type} : ∀ {G : List Id} (bs : List γ), G.Nodup → ((G.zip bs).map (·.1)).Nodup
  | [], _, _ => .nil
  | _ :: _, [], _ => .nil
  | a :: G, b :: bs, h => by
    rw [List.nodup_cons] at h
    refine List.nodup_cons.2 ⟨fun q => ?_, zip_nodup bs h.2⟩
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 q
    exact h.1 (List.of_mem_zip he).1
/-- More than f slots hold one of an honest party. -/
theorem vouched_hon (U : Setup) {d : Nat} {me w : Fin 128} {bs : List Bool} (hw : (U.com d).bad w = false)
    (h : Vouched (U.com d).f (oldId w) ((fellows (U.com d) (oldId me)).zip bs)) :
    ∃ l, (oldId l, true) ∈ (fellows (U.com d) (oldId me)).zip bs ∧ (U.com d).bad l = false := by
  rcases h with h | h
  · exact ⟨w, h, hw⟩
  · refine Classical.byContradiction fun no => ?_
    have n0 : (fellows (U.com d) (oldId me)).Nodup :=
      List.Pairwise.filter _ (List.Pairwise.map _ (fun _ _ k e => k (old_one e)) ((List.nodup_finRange 128).filter _))
    have nd := (zip_nodup bs n0).sublist (List.Sublist.map _ (List.filter_sublist (p := fun x : Id × Bool => decide (x.1 ≠ oldId w ∧ x.2 = true))))
    have := nd.length_le_of_subset (l₂ := (((U.com d).parties.filter (U.com d).cor).map oldId)) fun l hl => by
      obtain ⟨⟨a, b⟩, he, rfl⟩ := List.mem_map.1 hl
      obtain ⟨m, t⟩ := List.mem_filter.1 he
      obtain ⟨u, rfl, lt, _⟩ := fellow (List.of_mem_zip m).1
      obtain rfl : b = true := (_root_.of_decide_eq_true t).2
      refine List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true lt⟩, ?_⟩)
      cases e : (U.com d).cor u with
      | true => rfl
      | false => exact absurd ⟨u, m, by simp [Cmt.bad, e]⟩ no
    have b := (U.fit d).2.2.2
    rw [List.length_map, List.length_map] at this
    omega

theorem go_notes (R : RInv c s x σ z) (pk : Id → Nat) {cx : Y} (me : Id) {who : Id} (G : List Id) (h : Rests c s x cx who) :
    Go c s σ (notes pk cx me who G) (notes pk cx me who G) x z fun _ _ => True :=
  (Go.each (I := fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) G R fun l _ y v R' g => Go.map (P := fun _ _ => True)
    ((Tri.acc rfl R'.inv.same R'.inv.sound).mono (fun _ _ _ _ q => ⟨q.1, R'.allow q.2.1 (q.2.2.2.2.2.mono fun k e => by
      rw [e.1]; exact Allowed.aside (nm := .acc) (.inl ⟨who, rfl, (h.grow g).grow q.2.1.grow⟩)), q.2.1.grow, trivial⟩) fun _ _ d => d)
    fun _ _ _ => trivial).mono fun _ _ _ _ _ _ => trivial
theorem go_note (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (hD : D ∈ s.disk p) {l : Id}
    (hl : l ∈ fellows (c.U.com p.1) (oldId p.2)) (cx : Y) (who : Id) (t : Bytes) :
    Go c s σ (getBit (.check (D.pk l) (noteCall cx l (oldId p.2) who) 32 t)) (getBit (.check (D.pk l) (noteCall cx l (oldId p.2) who) 32 t)) x z
      fun a y => a = true → ∀ w, l = oldId w → (c.U.com p.1).bad w = false → Rests c s y cx who :=
  (Go.check R _ rfl t).mono fun a y _ _ g q e w ew hw => by
    obtain ⟨u, rfl, lt, ne⟩ := fellow hl
    cases old_one ew
    have cd := R.inv.toInv0.base.cold p nf D hD _ lt ne hw
    exact ((R.noted (q.2 e cd.sec.1)).resolve_left (·.not_cold cd)).rests.grow g
theorem go_vouched (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (hD : D ∈ s.disk p) (cx : Y) (i : Id) (sl : Id → Bytes) :
    Go c s σ (vouched D.pk (c.U.com p.1).f cx (oldId p.2) i (fellows (c.U.com p.1) (oldId p.2)) sl)
      (vouched D.pk (c.U.com p.1).f cx (oldId p.2) i (fellows (c.U.com p.1) (oldId p.2)) sl) x z
      fun a y => a = true → ∀ w, i = oldId w → (c.U.com p.1).bad w = false → Rests c s y cx i :=
  (Go.each (I := fun l a y => a = true → ∀ w, l = oldId w → (c.U.com p.1).bad w = false → Rests c s y cx i)
    (fun _ _ _ _ h g a w b d => (h a w b d).grow g) _ R fun l hl _ _ R' _ => go_note R' nf hD hl cx i (sl l)).map fun bs y q e w ew hw => by
      subst ew
      obtain ⟨l, m, hl⟩ := vouched_hon c.U hw (of_decide_eq_true e)
      exact q _ m rfl l rfl hl
theorem go_ticketed (R : RInv c s x σ z) (k : Nat) {st : Claim} (fm : st.Form) (tk : Bytes) :
    Go c s σ (ticketed k st tk) (ticketed k st tk) x z fun a _ => a = true → ∀ rid p h v, st.ty = .term rid p h v →
      Hot x (x.1.name k) ∨ Differs x (x.1.name k) st := by
  obtain ⟨name, i, j, fp, ty, tau⟩ := st
  cases ty with
  | term rid p h v =>
    refine (Go.check R k rfl tk).mono fun a y _ _ _ q e _ _ _ _ _ => Classical.or_iff_not_imp_left.2 fun nh hv => ?_
    rcases (R.noted (q.2 e hv)).resolve_left nh with ⟨w, a, _⟩ | ⟨l, p', h', ys, u, a, b1, b2, b3, b4⟩
    · simp only [noteCall, KCall.echo.injEq, Vec.mk.injEq, List.cons.injEq] at a
      exact nomatch a.2.2.2.2.1.2
    · simp only [ticketCall, KCall.echo.injEq, Vec.mk.injEq, List.cons.injEq] at a
      obtain ⟨a1, a2, a3, rfl⟩ := a.2.2.2.2.1
      have f : p < 24 ∧ h < 3 ∧ _ := fm
      obtain rfl : j = l := Fin.ext (nat_id j.isLt l.isLt a1)
      obtain rfl := nat_id (by omega) (by omega) a2
      obtain rfl := nat_id (by omega) (by omega) a3
      exact ⟨u, b4, b3⟩
  | _ => exact .ret R fun _ _ _ _ _ e => nomatch e
theorem go_printed (R : RInv c s x σ z) (k : Nat) (st : Claim) : Go c s σ (printed k st) (printed k st) x z fun _ _ => True :=
  .plain R ((tame_runHash ..).map _) (.triv _)
/-- A note on the honest party w for the claim st shows that w has found st true under the key of the pair. -/
theorem Rests.differs (R : RInv c s x σ z) (nf : ¬ Corrupted c.U p) (hD : D ∈ s.disk p) {st : Claim} {dg cx : Y} {w : Fin 128} (h : Rests c s x cx (oldId w))
    (h1 : Hs x (.claim st) dg) (h2 : Hs x (.ctx p.1 D.name dg) cx) (ej : st.j = oldId p.2) (ne : w ≠ p.2) (lt : w.val < (c.U.com p.1).N)
    (hw : (c.U.com p.1).bad w = false) : Differs x (x.1.name (D.pk (oldId w))) st := by
  obtain ⟨d, name, dg', a, b⟩ := h
  cases hs_one R.inv.sound a h2
  rcases b w rfl hw with ⟨D', m, st', e, r1, _, r2⟩ | ⟨_, _, _, r⟩
  · cases hs_one R.inv.sound r1 h1
    rw [R.inv.toInv0.base.pair p (p.1, w) nf (fun q => by simp [Cmt.bad, lt, show (c.U.com p.1).cor w = true from q] at hw) D hD D' m e.symm rfl (Ne.symm ne), ← ej]; exact r2
  · cases hs_one R.inv.sound r h1

end E2E.AR
