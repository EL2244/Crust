import ExactSeeds.Robust.Proof.ReduceLinkLook
/-! # The link at Low, Band and Release -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Reduce
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn Sim simValues)
open ExactSeeds.Proof.Reduce
variable {X : Ctx} {ad : Bytes → Prop} {C : Finset (Fin (prof X ad).N)} {cap : ℕ}
variable {st : State (prof X ad) (Ledger X)} (F : Facts C cap (hints X ad) topOf st) (h : Link C st) (W : st.values.Wf)
  {r : Request (prof X ad)} {v : List Reply} {a k : ℕ} {x y : Name}

include F h W
/-- True rows of Top and of the low part, in the words of the ledger. -/
theorem Link.lowRows (l : LowRows C topOf st r v a) (e : r.attempts[a]? = some x) :
    st.values.settled x = some (r.msg, topsIn v a) ∧ st.values.Clean x false ∧ st.values.mark x true ≠ none ∧
      chalOf X.H X.pk r v.head? a = X.chal r.msg (topsIn v a) := by
  obtain ⟨w, s, φ, s', φ', rest, x', rfl, o, e', se, z, t, er, s1, s2, y, s4⟩ := l
  obtain rfl := Option.some.inj (e.symm.trans e')
  have st1 : st.values.settled x = some (r.msg, w a) := t ▸ h.settled_on F o se e
  refine ⟨st1, ⟨r.msg, w a, s a, st1, ?_, ?_⟩, ?_, chalOf_eq (List.getElem?_eq_some_iff.1 e).1 w⟩
  · obtain ⟨x', c, δ, e', q⟩ := h.seenShift _ _ _ _ s1
    obtain rfl := Option.some.inj (e.symm.trans e')
    have q : st.values.shift x false = some (c, δ, s a) := q
    obtain rfl : δ = 0 := by simpa [h.errors, q] using er
    rw [q, h.same_chal F o se e q]
  · obtain ⟨x', w', c, y, e', q⟩ := h.seenMark _ _ _ _ s2
    obtain rfl := Option.some.inj (e.symm.trans e')
    have q : st.values.mark x false = some (w', c, y, φ a) := q
    obtain ⟨rfl, rfl, rfl⟩ := h.same_mark (side := false) F W o
      (sent_prefix (u := [.tops w, .shifts s]) se (by simp)) e ⟨w, s, rfl, rfl⟩ q
    rw [q, z]; rfl
  · obtain ⟨x', w', c, y, e', q⟩ := h.seenMark _ _ _ _ s4
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact fun n => nomatch n.symm.trans q
/-- True rows of the nonce. -/
theorem Link.nonceRows (l : LowRows C topOf st r v a) (n : NonceRows st r v a) (e : r.attempts[a]? = some x) :
    st.values.Clean x true := by
  have st1 := (h.lowRows F W l e).1
  obtain ⟨w, s, φ, s', φ', rest, x', rfl, o, -, se, -⟩ := l
  obtain ⟨_, _, _, _, _, _, x', q, e', z, er, s3, s4⟩ := n
  obtain rfl := Option.some.inj (e.symm.trans e')
  simp only [List.cons.injEq, Reply.tops.injEq, Reply.shifts.injEq, Reply.marks.injEq] at q
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := q
  refine ⟨r.msg, w a, s' a, st1, ?_, ?_⟩
  · obtain ⟨x', c, δ, e', q⟩ := h.seenShift _ _ _ _ s3
    obtain rfl := Option.some.inj (e.symm.trans e')
    have q : st.values.shift x true = some (c, δ, s' a) := q
    obtain rfl : δ = 0 := by simpa [h.errors, q] using er
    rw [q, h.same_chal F o se e q]
  · obtain ⟨x', w', c, y, e', q⟩ := h.seenMark _ _ _ _ s4
    obtain rfl := Option.some.inj (e.symm.trans e')
    have q : st.values.mark x true = some (w', c, y, φ' a) := q
    obtain ⟨rfl, rfl, rfl⟩ := h.same_mark (side := true) F W o se e ⟨w, s, φ, s', rfl, rfl⟩ q
    rw [q, z]; rfl
omit W in
theorem Link.same_gate (o : Holds C st r v) (s : stepAt (hints X ad) r v = .low a k) (e : r.attempts[a]? = some x)
    (q : st.values.low x = some y) : r.gates[k]? = some y := by
  obtain ⟨r', v', a', k', o', s', e', q⟩ := h.low x y q
  obtain ⟨rfl, rfl, rfl⟩ := F.oneGate r r' v v' a a' k k' o o' s s' (e.trans e'.symm)
  exact q
theorem Link.allowed_low (o : Holds C st r v) (s : stepAt (hints X ad) r v = .low a k) (e : r.attempts[a]? = some x)
    (q : r.gates[k]? = some y) (P : Finset Place) : st.values.Allowed (.low x y (topsIn v a) (X.chal r.msg (topsIn v a)).2 P) := by
  obtain ⟨l, y', q', p, m⟩ := F.low r v a k o s
  obtain rfl := Option.some.inj (q.symm.trans q')
  obtain ⟨l1, l2, l3, -⟩ := h.lowRows F W l e
  refine ⟨⟨_, l1, rfl⟩, l2, l3, h.made F.passed p m, h.live F.passed p,
    fun g' e' => Option.some.inj ((h.same_gate F o s e e').symm.trans q), fun p _ x' ne lo => (ne ?_).elim⟩
  obtain ⟨r', v', a', k', o', s', e', q'⟩ := h.low x' y lo
  have := F.oneReader r r' v v' a a' k k' o o' s s' (q.trans q'.symm)
  exact Option.some.inj (e'.symm.trans (this.symm.trans e))
theorem Link.low_new (o : Holds C st r v) (s : stepAt (hints X ad) r v = .low a k) (e : r.attempts[a]? = some x)
    (q : r.gates[k]? = some y) {P : Finset Place} (hP : P = univ) (w c z) (al : st.values.Allowed (.low x y w c P)) :
    Link C { st with
      seen := (r, v, a, .residues (st.values.merged x P z.1)) :: st.seen, values := st.values.record (.low x y w c P) z } :=
  { h with
    used := fun b u => u.elim (h.used b) fun u => by
      obtain ⟨-, y', q', p, -⟩ := F.low r v a k o s
      exact u ▸ Option.some.inj (q'.symm.trans q) ▸ p
    seenShift := fun r' v' a' y' m => h.seenShift r' v' a' y' (by simpa using m)
    seenMark := fun r' v' a' y' m => h.seenMark r' v' a' y' (by simpa using m)
    seenLow := fun r' v' a' V x' m e' => by
      rcases List.mem_cons.1 m with m | m
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : r' = r ∧ v' = v ∧ a' = a ∧ V = st.values.merged x P z.1 := by
          simpa only [Prod.mk.injEq, Val.residues.injEq] using m
        obtain rfl := Option.some.inj (e.symm.trans e')
        refine ⟨fun _ _ => ?_, fun _ _ s' => nomatch s.symm.trans s'⟩
        rcases u : st.values.whole x with _ | ⟨V, m⟩
        · exact ⟨z.2, (update_self ..).trans (by rw [u, if_pos hP]; rfl)⟩
        · refine ⟨m, ((al.le z).whole u).trans ?_⟩
          refine congrArg (fun V => some (V, m)) (funext fun p => ?_)
          rw [Ledger.merged, Ledger.merge, W.whole x V m u p]; rfl
      · obtain ⟨l1, l2⟩ := h.seenLow r' v' a' V x' m e'
        exact ⟨fun g s => (l1 g s).imp fun _ => (al.le z).whole, fun g D s => (l2 g D s).imp fun _ => (al.le z).whole⟩
    low := fun x' y' l => by
      by_cases n : x' = x
      · subst n
        obtain rfl : y = y' := Option.some.inj ((update_self x' _ st.values.low).symm.trans l)
        exact ⟨r, v, a, k, o, s, e, q⟩
      · exact h.low x' y' ((update_of_ne n ..).symm.trans l) }
omit F W in
theorem Link.band_new {D V m} (s : stepAt (hints X ad) r v = .band a k D) (e : r.attempts[a]? = some x)
    (u : st.values.whole x = some (V, m)) : Link C { st with seen := (r, v, a, .residues m) :: st.seen } :=
  { h with
    seenShift := fun r' v' a' y' q => h.seenShift r' v' a' y' (by simpa using q)
    seenMark := fun r' v' a' y' q => h.seenMark r' v' a' y' (by simpa using q)
    seenLow := fun r' v' a' V' x' q e' => by
      rcases List.mem_cons.1 q with q | q
      · obtain ⟨rfl, rfl, rfl, rfl⟩ : r' = r ∧ v' = v ∧ a' = a ∧ V' = m := by simpa using q
        obtain rfl := Option.some.inj (e.symm.trans e')
        exact ⟨fun _ s' => (nomatch s.symm.trans s'), fun _ _ _ => ⟨V, u⟩⟩
      · exact h.seenLow r' v' a' V' x' q e' }
theorem Link.allowed_release (o : Holds C st r v) (s : stepAt (hints X ad) r v = .release a) (e : r.attempts[a]? = some x)
    (n : st.values.response x = none) : st.values.Allowed (.release x (X.chal r.msg (topsIn v a)).2) := by
  obtain ⟨l, n', g, u, V, -, su, se, sh, d⟩ := F.release r v a o s
  obtain ⟨l1, l2, -, l4⟩ := h.lowRows F W l e
  obtain ⟨m, q⟩ := (h.seenLow r u a V x se e).1 g su
  rw [show (hints X ad) r v.head? a = X.hint (X.chal r.msg (topsIn v a)).2 by rw [← l4]; rfl] at sh d
  refine ⟨l2, h.nonceRows F W l n' e, n, _, _, V, m, l1, rfl, q, sh, d.imp id ?_⟩
  rintro ⟨u', m', D, -, su', se', p⟩
  obtain ⟨V', q'⟩ := (h.seenLow r u' a m' x se' e).2 g D su'
  rwa [(Prod.mk.inj (Option.some.inj (q.symm.trans q'))).2]
omit F W in
theorem Link.release_new {m w} (e : st.values.settled x = some (m, w)) (z c) :
    Link C { st with
      given := (m, assemble X.a.2 X.pk.2 w (X.chal m w).1 (X.chal m w).2 z) :: st.given
      values := st.values.record (.release x c) z } :=
  { h with
    given := fun x' z' q => by
      by_cases k : x' = x
      · subst k
        obtain rfl : z = z' := by simpa [Ledger.record] using q
        exact ⟨m, w, e, List.mem_cons_self⟩
      · obtain ⟨m', w', e', l⟩ := h.given x' z' ((update_of_ne k ..).symm.trans q)
        exact ⟨m', w', e', List.mem_cons_of_mem _ l⟩ }
omit F W in
theorem Link.give (p) : Link C { st with given := p :: st.given } :=
  { h with given := fun x' z' q => (h.given x' z' q).imp fun _ => Exists.imp fun _ l => ⟨l.1, List.mem_cons_of_mem _ l.2⟩ }

/-! ## The three reads, in the form that the host gives them -/

variable {Q τ κ : Type} {R : Q → Type} {val : Values Q R X.Γ.N X.ρ τ} {g : (y : Q) → κ → PMF (R y × κ)}
  {Ag : Ledger X → τ × κ → Prop} (S : Stable val g Ag) {t : τ × κ} (A : Ag st.values t)
include S A
theorem tracks_low (o : Holds C st r v) (s : stepAt (hints X ad) r v = .low a k) (e : r.attempts[a]? = some x)
    (q : r.gates[k]? = some y) {P : Finset Place} (hP : P = univ) :
    Tracks C val g ((freeValues P).low x y (topsIn v a) (X.chal r.msg (topsIn v a)).2 st.values >>= fun z => pure
        (Answer.value (ρ := X.ρ) (.residues z.1), { st with seen := (r, v, a, .residues z.1) :: st.seen, values := z.2 }))
      (val.low x y (topsIn v a) (X.chal r.msg (topsIn v a)).2 t.1 >>= fun z => pure
        (Answer.value (.residues z.1), withValues { st with seen := (r, v, a, .residues z.1) :: st.seen } z.2)) st.values t := by
  have al := h.allowed_low F W o s e q P
  have all p : p ∈ P := hP ▸ mem_univ p
  simp only [freeValues, bind_map_left]
  refine tracks_call _ al _ _ rfl fun z hz => ?_
  dsimp only
  generalize (if P = univ ∧ st.values.whole x = none then _ else 0 : Vec 6 Fq) = m
  generalize hy : (fun p => if p ∈ P ∧ st.values.shown x p = none then z.1.1 p else 0 : Vec 6 Fq) = y'
  have ey : (fun p => ((st.values.record (.low x y (topsIn v a) (X.chal r.msg (topsIn v a)).2 P) (y', m)).shown x p).getD 0) =
      st.values.merged x P y' := by
    simp only [Ledger.record, update_self]; rfl
  have e1 : z.1.1 = st.values.merged x P y' := funext fun p => by
    rw [Ledger.merged, Ledger.merge, if_pos (all p), ← hy]
    rcases u : st.values.shown x p with _ | V
    · exact (if_pos ⟨all p, u⟩).symm
    · exact S.low _ t _ _ _ _ _ W A al z hz p V u
  rw [e1, ey]
  exact tracks_pure rfl (h.low_new F W o s e q hP _ _ (y', m) al)
theorem band_eq {D} (o : Holds C st r v) (s : stepAt (hints X ad) r v = .band a k D) (e : r.attempts[a]? = some x) :
    ∃ V m, st.values.whole x = some (V, m) ∧ val.band x (r.gates.getD k default) D t.1 = m := by
  obtain ⟨l, n, u, V, rfl, su, se, rfl, b⟩ := F.band r v a k D o s
  obtain ⟨l1, -, -, l4⟩ := h.lowRows F W l e
  obtain ⟨m, q⟩ := (h.seenLow r u a V x se e).1 k su
  obtain ⟨y, lo⟩ := Option.ne_none_iff_exists'.1 (W.whole_low (by simp [q] : st.values.whole x ≠ none))
  rw [show (hints X ad) r _ a = X.hint (X.chal r.msg (topsIn _ a)).2 by rw [← l4]; rfl] at b ⊢
  refine ⟨V, m, q, ?_⟩
  rw [getD_of (h.same_gate F (holds_prefix o (List.prefix_append _ _)) su e lo), ← S.band _ t x y _ _ V m W A l1 lo q,
    Ledger.doubtOf, if_pos ⟨h.nonceRows F W l n e, b⟩]
  rfl
theorem tracks_release (o : Holds C st r v) (s : stepAt (hints X ad) r v = .release a) (e : r.attempts[a]? = some x) :
    let w := topsIn v a
    let c := X.chal r.msg w
    Tracks C val g ((freeValues univ).release x c.2 st.values >>= fun z => pure (Answer.response (ρ := X.ρ) z.1,
        { st with given := (r.msg, assemble X.a.2 X.pk.2 w c.1 c.2 z.1) :: st.given, values := z.2 }))
      (val.release x c.2 t.1 >>= fun z => pure (Answer.response z.1,
        withValues { st with given := (r.msg, assemble X.a.2 X.pk.2 w c.1 c.2 z.1) :: st.given } z.2)) st.values t := by
  intro w c
  have l1 := (h.lowRows F W (F.release r v a o s).1 e).1
  simp only [freeValues, bind_map_left]
  rcases q : st.values.response x with _ | z
  · refine tracks_call _ (h.allowed_release F W o s e q) _ id (id_map _).symm fun z _ => ?_
    have ey : ((st.values.record (.release x c.2) z.1.1).response x).getD 0 = z.1.1 := by simp [Ledger.record]
    simp only [id_eq, c, w, ey]
    exact tracks_pure rfl (h.release_new l1 _ _)
  · refine tracks_skip _ (fun a => by simp [a.2.2.1] at q) _ (z, t.1) (S.release _ t _ _ _ _ W A l1 q) ?_
    simp only [q, Option.getD_some]
    exact tracks_pure rfl (h.give _)
end ExactSeeds.Robust.Proof.Reduce
