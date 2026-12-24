import Nunatak.Engine.Keygen.Proof.Coupling.Runs
import Nunatak.Engine.Keygen.Proof.Coupling.Pieces
/-! # The pieces of the key in both games

The pieces that the corrupt party holds are the same at their honest holders in both games, so the simulator names them as
the simulator's game holds them. Once the corrupt party's statement holds, they sum with the missing piece to the ideal
key. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type} {F : Str32 → Name → Yb × KRec G} {c : Party} {expandA : Rho → Mat}
  {x : ℕ → Ctx G} {N : Party → ModPair} {T T' U U' : Table G κ Yb} {i : Party}

section Twin
variable {E : Env G} {st st' : PState G κ} {val val' : Party → Plain G} (hi : i ≠ c)
  (t : Twin F c expandA x E N T i st val st' val')
include hi t
theorem Twin.letter (p : Party) : st.letter p = ((x E.k).roles.symm p).rev ∧ st'.letter p = ((x E.k).roles.symm p).rev ∧
    (x E.k).lacker ((x E.k).roles.symm p).rev = p := by
  simp [PState.letter, t.loc.roles, t.loc'.roles, Ctx.lacker]
theorem Twin.piece_known (m : (x E.k).Match F c E.v E.v' E.a) {p : Party} (hp : p ≠ i) (hc : p ≠ c) :
    A.piece st val p = A.piece st' val' p := by
  obtain ⟨l1, l2, l3⟩ := t.letter hi p
  unfold A.piece; rw [l1, l2]
  split_ifs with h
  swap
  · rw [t.known (by rw [l3]; exact hp) (by rw [l3]; exact hc)]
  rw [h] at l3
  obtain rfl : (x E.k).roles 0 = p := l3
  have e2 := t.known (K := 2) hp hc
  unfold A.pieceCAt A.dTwoAtE₁ A.dOneAtE₂ A.dealtTwoAtE₂ A.dOneAtE₁
  rw [t.role, t.role', t.loc.roles, t.loc'.roles, e2]
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h1
  · subst h1
    have hc2 : c = (x E.k).roles 2 := ((cases₁ hi).resolve_left fun h => hc h.1.symm).1
    rw [t.got_c hc2.symm, t.at₁ (K := 0) (by simp), t.at₂ (K := 0) (by simp), t.at₁ (K := 2) (by simp)]
    have := Sum.inr.inj (m.second 1 hi hc2.symm).1
    unfold Ctx.d₁ at this
    rw [this, rcd_known _ (K := 2) hc E.v' E.v]
  · obtain rfl : ri = 2 := by rcases role_cases ri with e | e | e <;> simp_all
    obtain ⟨hc1, hh⟩ := (cases₂ hi).resolve_left fun h => hc h.1.symm
    rw [t.got_c hc1.symm, t.at₁ (K := 1) (by simp), t.at₂ (K := 1) (by simp), t.at₁ (K := 2) (by simp)]
    rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e, e']
    · simp only [Option.map_none]
    obtain ⟨rfl, rfl⟩ := slot₀₂.1 hb
    have := Sum.inr.inj (m.second 2 hi hc1.symm).1
    unfold Ctx.d₂ at this
    simp only [Option.map_some, this, rcd_known _ (K := 2) hc E.v' E.v]
theorem Twin.piece_hidden (h₁ : i = (x E.k).roles 1 → (A.dTwoAtE₁ st).isSome)
    (h₂ : i = (x E.k).roles 2 → (A.dOneAtE₂ st).isSome ∧ ∃ o, A.dealtTwoAtE₂ st = some o ∧
      (c = (x E.k).roles 0 → (x E.k).dealt = some o)) :
    A.piece st val c = some ((x E.k).hidden F c E.v) ∧ A.piece st' val' c = some ((x E.k).hidden F c E.v') := by
  obtain ⟨l1, l2, l3⟩ := t.letter hi c
  unfold A.piece Ctx.hidden; rw [l1, l2]
  by_cases hD : c = (x E.k).roles 0
  swap
  · have : ((x E.k).roles.symm c).rev ≠ 2 := fun e => hD (by rw [e] at l3; exact l3.symm)
    rw [if_neg this, if_neg this, if_neg hD, if_neg hD, t.at₁ (by rw [l3]; exact hi.symm), t.at₂ (by rw [l3]; exact hi.symm),
      Ctx.rcd_self l3, Ctx.rcd_self l3]
    exact ⟨rfl, rfl⟩
  have : ((x E.k).roles.symm c).rev = 2 := by rw [hD]; simp
  rw [if_pos this, if_pos this, if_pos hD, if_pos hD]
  unfold A.pieceCAt A.dOneAtE₁
  rw [t.role, t.role']
  obtain ⟨ri, rfl⟩ := (x E.k).roles.surjective i
  rw [Equiv.symm_apply_apply]
  split_ifs with h1
  · subst h1
    have hh := ((cases₁ hi).resolve_right fun h => by simp [hD] at h).2
    have h3 := h₁ rfl
    unfold A.dTwoAtE₁ at h3 ⊢
    rw [t.loc.roles] at h3 ⊢
    rw [t.loc'.roles, t.at₁ (K := 0) (by simp), t.at₂ (K := 0) (by simp), t.at₁ (K := 2) (by simp), t.at₂ (K := 2) (by simp)]
    rcases t.got_h hh 3 with ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e] at h3 ⊢ <;> rw [e']
    · cases h3
    obtain ⟨f, rfl, rfl⟩ := slot₂₁.1 hb
    exact ⟨rfl, rfl⟩
  · obtain rfl : ri = 2 := by rcases role_cases ri with e | e | e <;> simp_all
    have hh := ((cases₂ hi).resolve_right fun h => by simp [hD] at h).2
    obtain ⟨h3, o, ho, hd⟩ := h₂ rfl
    have ho' : A.dealtTwoAtE₂ st' = some o := by
      rw [← ho]; unfold A.dealtTwoAtE₂; rw [t.loc.roles, t.loc'.roles, t.got_c hD.symm]
    have e₂ : ∀ w, (x E.k).o₂ F c w = o := fun w => by rw [Ctx.o₂, if_pos hD, hd hD]; rfl
    unfold A.dOneAtE₂ at h3 ⊢
    rw [t.loc.roles] at h3 ⊢
    rw [ho, ho', t.loc'.roles, t.at₁ (K := 1) (by simp), t.at₂ (K := 1) (by simp), t.at₁ (K := 2) (by simp),
      t.at₂ (K := 2) (by simp), Ctx.d₂, Ctx.d₂, e₂, e₂]
    rcases t.got_h hh 2 with ⟨e, e'⟩ | ⟨b, b', e, e', -, hb⟩ <;> rw [e] at h3 ⊢ <;> rw [e']
    · cases h3
    obtain ⟨rfl, rfl⟩ := slot₁₂.1 hb
    exact ⟨rfl, rfl⟩
end Twin

variable {k : ℕ} {r r' : Run G κ Yb} {v v' : Plain G} {a : Rho × Pair}

variable (F c) in
/-- The honest holders of the corrupt party's pieces hold the named ones, in both games. -/
def Named (r r' : Run G κ Yb) (v v' : Plain G) (N : Party → ModPair) : Prop := ∀ p, p ≠ c →
  A.piece (r.party (third p c)) (valsAt F c (r.party (third p c)) v) p = some (N p) ∧
    A.piece (r'.party (third p c)) (valsAt F c (r'.party (third p c)) v') p = some (N p)

theorem both_of_succ {P : Party → Prop} (h1 : P (c + 1)) (h2 : P (c + 2)) {i : Party} (hi : i ≠ c) : P i := by
  rcases honest_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩; exacts [h1, h2]

/-- At the fix, the simulator names the pieces as they are held, unless a corrupt second signer has not yet sent its value. -/
theorem Core.named (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r) (hi : i ≠ c) (h5 : 5 ≤ (r.party i).stage)
    (d : Drawn T T' k (r.party (c + 1)).sid v v' a) (m : (x k).Match F c v v' a) :
    Named F c r r' v v' (namedOf F c r' v') ∨ (c = r.roles 2 ∧ (r.party (r.roles 1)).stage ≤ 4) := by
  obtain ⟨e1, -, l1, l2, -⟩ := C.good.linked hi h5
  by_cases hx : c = r.roles 2 ∧ (r.party (r.roles 1)).stage ≤ 4
  · exact Or.inr hx
  refine Or.inl fun p hp => ?_
  have hj := (third_ne hp).2.1
  have h3 : 3 ≤ (r.party (third p c)).stage := both_of_succ (P := fun j => 3 ≤ (r.party j).stage) l1 l2 hj
  have hs : (r.party (third p c)).sid = (r.party (c + 1)).sid :=
    both_of_succ (P := fun j => (r.party j).sid = (r.party (c + 1)).sid) rfl e1.symm hj
  have t := C.twin f hj h3 (hs ▸ d)
  have e := t.piece_known hj m (third_ne hp).1.symm hp
  have hN : namedOf F c r' v' p = (A.piece (r'.party (third p c)) (valsAt F c (r'.party (third p c)) v') p).getD 0 := by
    unfold namedOf
    rcases honest_cases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h]
    · rw [if_pos rfl]
    · rw [if_neg (succ_ne c).2.2.1.symm, if_pos rfl]
  suffices h : (A.piece (r.party (third p c)) (valsAt F c (r.party (third p c)) v) p).isSome by
    obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 h
    rw [hN, ← e, hP]; exact ⟨rfl, rfl⟩
  unfold A.piece; split_ifs with h
  swap
  · rfl
  have hD : p = r.roles 0 := by
    rw [PState.letter, C.good.roles] at h
    rw [← r.roles.apply_symm_apply p, ← Fin.rev_rev (r.roles.symm p), h]; rfl
  subst hD
  unfold A.pieceCAt; rw [C.good.role]
  rcases cases₀ hp with ⟨hc, hh⟩ | ⟨hc, hh⟩ <;> rw [hh]
  · have l4 : 4 ≤ (r.party (r.roles 2)).stage := by
      rcases eq_or_ne i (r.roles 0) with rfl | hne
      · have := C.good.got_some (r.roles 0) 3 (by omega) (r.roles 2) (by simp [sendersAt, C.good.role, C.good.roles])
        have := (C.good.linked_of_got hp (hh ▸ this)).2.1
        rw [hh] at this; omega
      · rw [← hh, ← eq_third hp hne hi]; omega
    obtain ⟨s1, s2⟩ := C.good.second _ (by simp) l4
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 s1
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 s2
    rw [if_neg (by simp), ho, hd]; rfl
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (C.good.first (r.roles 1) (by simp) (by have := not_and.1 hx hc; omega))
    rw [if_pos (by simp), hd]; rfl

theorem sum_others {M : Type} [AddCommMonoid M] (N : Party → M) {p q : Party} (hp : p ≠ c) (hq : q ≠ c) (h : p ≠ q) :
    N (c + 1) + N (c + 2) = N p + N q := by
  rcases honest_cases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases honest_cases hq with ⟨rfl, -⟩ | ⟨rfl, -⟩
  exacts [absurd rfl h, rfl, add_comm _ _, absurd rfl h]

/-- **The pieces sum to the ideal key**, once the corrupt party's statement holds. -/
theorem pieces_sum {y : Ctx G} (g : Good c T k r) (f : Fits c y r) (hN : Named F c r r' v v' N) (m : y.Match F c v v' a)
    (h3 : ∀ j, j ≠ c → 3 ≤ (r.party j).stage ∧ T (.vals k (r.party j).sid) = some v)
    (h4 : c = r.roles 0 → 4 ≤ (r.party (r.roles 2)).stage)
    (h₂ : c = r.roles 1 → ∀ o, A.dealtTwoAtE₂ (r.party (r.roles 2)) = some o → o = y.o₂ F c v) (hh : HoldsIn F c T k r) :
    y.hidden F c v + N (c + 1) + N (c + 2) = (modq a.2.1, modq a.2.2) := by
  have hr := f.roles
  have hv : ∀ (ra : Role) (K : Piece), y.roles ra ≠ c → y.lacker K ≠ y.roles ra →
      valuesIn F c T k r (y.roles ra) (y.roles (lacking K)) = y.rcd F c v K ∧
      A.at' (r.party (y.roles ra)) (valsAt F c (r.party (y.roles ra)) v) K = y.rcd F c v K := fun ra K h h' => by
    have := vals_of_formed (F := F) h (f.formed _ h (h3 _ h).1) v h'
    exact ⟨by rw [valuesIn, (h3 _ h).2]; exact this, by rw [A.at', PState.lacker, g.roles, hr]; exact this⟩
  have seed : ∀ (ra : Role) (K : Piece), K ≠ 2 → y.roles ra ≠ c → y.lacker K ≠ c → y.lacker K ≠ y.roles ra →
      N (y.lacker K) = (y.rcd F c v K).piece := fun ra K h2 h hc h' => by
    have := (hN _ hc).1
    rw [← eq_third hc (Ne.symm h') h, A.piece, PState.letter, g.roles, hr, Ctx.lacker, Equiv.symm_apply_apply, Fin.rev_rev,
      if_neg h2, (hv ra K h h').2] at this
    exact (Option.some.inj this).symm
  rw [m.key, add_assoc]
  unfold HoldsIn at hh; rw [hr] at hh; dsimp only at hh
  obtain ⟨rc, rfl⟩ := y.roles.surjective c
  rcases role_cases rc with rfl | rfl | rfl
  · rw [if_pos rfl, (hv 1 0 (by simp) (by simp)).1, (hv 2 1 (by simp) (by simp)).1] at hh
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (g.second _ (by simp) (h4 (by rw [hr]))).1
    have hd := f.dealt (by rw [hr]) o ho
    unfold A.dealtTwoAtE₂ at ho; rw [g.roles, hr] at ho
    split at ho <;> cases ho
    rename_i e; rw [e] at hh
    rw [sum_others N (p := y.lacker 0) (q := y.lacker 1) (by simp) (by simp) (by simp), seed 1 0 (by decide) (by simp) (by simp)
      (by simp), seed 2 1 (by decide) (by simp) (by simp) (by simp), Ctx.hidden, if_pos rfl, add_comm]
    refine piecesSum.2.2 _ _ _ _ (y.o₂ F _ v) _ _ _ _ ?_ (Ctx.holds (q := 1) (by simp)) (Ctx.holds (q := 2) (by simp))
    rw [Ctx.o₂, if_pos rfl, hd]; exact hh
  · rw [if_neg (by simp), if_pos rfl, (hv 0 0 (by simp) (by simp)).1, (hv 2 2 (by simp) (by simp)).1] at hh
    have hC := (hN (y.roles 0) (by simp)).1
    rw [← eq_third (j := y.roles 2) (by simp) (by simp) (by simp), A.piece, PState.letter, g.roles, hr,
      Equiv.symm_apply_apply, if_pos (by decide), A.pieceCAt, g.role, hr, Equiv.symm_apply_apply, if_neg (by decide),
      (hv 2 1 (by simp) (by simp)).2, (hv 2 2 (by simp) (by simp)).2] at hC
    obtain ⟨d, hd, hC⟩ := Option.bind_eq_some_iff.1 hC
    obtain ⟨o, ho, hC⟩ := Option.map_eq_some_iff.1 hC
    obtain rfl := h₂ (by rw [hr]) o (by rw [hr]; exact ho)
    unfold A.dOneAtE₂ at hd; rw [g.roles, hr] at hd
    split at hd <;> cases hd
    rename_i e; rw [e] at hh
    rw [sum_others N (p := y.lacker 0) (q := y.roles 0) (by simp) (by simp) (by simp), seed 0 0 (by decide) (by simp) (by simp)
      (by simp), ← hC, Ctx.hidden, if_neg (by simp), ← add_assoc, add_comm v.piece]
    have := piecesSum.2.2 _ _ _ _ (y.o₂ F _ v) _ _ _ _ (Ctx.holds (q := 0) (by simp)) hh (Ctx.holds (q := 2) (by simp))
    rw [← this, show v.piece = (y.rcd F (y.roles 1) v 1).piece by rw [Ctx.rcd_self (Ctx.lacker_one y)]]; rfl
  · rw [if_neg (by simp), if_neg (by simp), (hv 0 0 (by simp) (by simp)).1, (hv 0 1 (by simp) (by simp)).1,
      (hv 1 2 (by simp) (by simp)).1, ← o₂_honest y (by simp)] at hh
    have hC := (hN (y.roles 0) (by simp)).1
    rw [← eq_third (j := y.roles 1) (by simp) (by simp) (by simp), A.piece, PState.letter, g.roles, hr,
      Equiv.symm_apply_apply, if_pos (by decide), A.pieceCAt, g.role, hr, Equiv.symm_apply_apply, if_pos rfl, A.dOneAtE₁,
      (hv 1 0 (by simp) (by simp)).2, (hv 1 2 (by simp) (by simp)).2] at hC
    obtain ⟨d, hd, hC⟩ := Option.map_eq_some_iff.1 hC
    unfold A.dTwoAtE₁ at hd; rw [g.roles, hr] at hd
    split at hd <;> cases hd
    rename_i e; rw [e] at hh
    rw [sum_others N (p := y.lacker 1) (q := y.roles 0) (by simp) (by simp) (by simp), seed 0 1 (by decide) (by simp) (by simp)
      (by simp), ← hC, Ctx.hidden, if_neg (by simp), ← add_assoc]
    have := piecesSum.2.2 _ _ _ _ (y.o₂ F _ v) _ _ _ _ (Ctx.holds (q := 0) (by simp)) (Ctx.holds (q := 1) (by simp)) hh
    rw [← this, show v.piece = (y.rcd F (y.roles 2) v 0).piece by rw [Ctx.rcd_self (Ctx.lacker_zero y)]]; rfl

/-! ## The simulator's fix -/

variable (c expandA) in
/-- The simulator has fixed the run: the ideal key is `a`, the named pieces are `N`, and the parts of the missing piece are
those of the key. -/
structure Set (k : ℕ) (T T' : Table G κ Yb) (r : Run G κ Yb) (ext : Over) (ir : IRun Yb) (v v' : Plain G) (a : Rho × Pair)
    (N : Party → ModPair) : Prop where
  drawn : Drawn T T' k (r.party (c + 1)).sid v v' a
  formed : ∀ j, j ≠ c → 3 ≤ (r.party j).stage ∧ (r.party j).sid = (r.party (c + 1)).sid
  key : ir.key = some ((a.1, expandA a.1), a.2)
  named : ∃ keys, ir.named = some (N, keys) ∧ ∀ j, j ≠ c → keys j = (r.party j).keys (third j c)
  ext : ext = update (fun _ => none) c (some (v.rho,
    image (expandA a.1) a.2 - tOf (expandA a.1) (N (c + 1)) - tOf (expandA a.1) (N (c + 2))))

theorem Set.fixed {ext : Over} {ir : IRun Yb} (s : Set c expandA k T T' r ext ir v v' a N) (st : PState G κ) :
    Fixed c (envAt F k st v v' a) ext := ⟨by rw [s.ext, update_self]; rfl, fun p hp => by rw [s.ext, update_of_ne hp]⟩

/-- At a step that opens `t` or keeps a share, both honest parties hold the pieces, which sum to the key. -/
theorem Core.late {ext : Over} {ir : IRun Yb} (C : Core F c expandA (x k) k N T T' r r') (f : Fits c (x k) r)
    (s : Set c expandA k T T' r ext ir v v' a N) (hN : Named F c r r' v v' N) (m : (x k).Match F c v v' a) (hi : i ≠ c)
    (h6 : 6 ≤ (r.party i).stage) (hh : r.Passed c → HoldsIn F c T k r) :
    Late F c expandA x (envAt F k (r.party i) v v' a) N i ext (r.party i) (valsAt F c (r.party i) v) (r'.party i)
      (valsAt F c (r'.party i) v') := by
  have d : ∀ j, j ≠ c → Drawn T T' k (r.party j).sid v v' a := fun j hj => (s.formed j hj).2 ▸ s.drawn
  have t := C.twin f hi (by omega) (d i hi)
  have hid := t.piece_hidden hi (fun e => C.good.first i (by rw [e, f.roles]; exact Equiv.symm_apply_apply _ _) (by omega))
    fun e => by
      have e' : i = r.roles 2 := by rw [f.roles]; exact e
      obtain ⟨s1, s2⟩ := C.good.second i (by simp [e']) (by omega)
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 s1
      exact ⟨s2, o, ho, fun hc => f.dealt (by rw [f.roles]; exact hc) o (e' ▸ ho)⟩
  have hp : r.Passed c := by
    unfold Run.Passed; dsimp only
    split_ifs with h
    · rcases role_cases (r.roles.symm i) with e | e | e <;> rw [Equiv.symm_apply_eq] at e
      exacts [Or.inl ⟨e ▸ hi, by rw [← e]; omega⟩, Or.inr ⟨e ▸ hi, by rw [← e]; omega⟩, absurd (e.trans h.symm) hi]
    · rcases honest_cases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
      exacts [Or.inl ⟨hi, by omega⟩, Or.inr ⟨hi, by omega⟩]
  have hsum := pieces_sum C.good f hN m (fun j hj => ⟨(s.formed j hj).1, (d j hj).left⟩) (fun hc => ?_) (fun hc o ho => ?_)
    (hh hp)
  · refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, hsum⟩
    · by_cases hc : p = c
      · rw [hc, update_self]; exact hid.1
      · have := (hN p hc).1; rw [← eq_third hc (Ne.symm hp) hi] at this; rw [update_of_ne hc]; exact this
    · by_cases hc : p = c
      · rw [hc, update_self]; exact hid.2
      · have := (hN p hc).2; rw [← eq_third hc (Ne.symm hp) hi] at this; rw [update_of_ne hc]; exact this
    · rw [s.ext, update_self]
      show some (tOf (expandA a.1) (modq a.2.1, modq a.2.2) - _ - _) = some (tOf (expandA a.1) ((x k).hidden F c v))
      rw [← hsum, tOf_add, tOf_add, add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  · rcases eq_or_ne i (r.roles 2) with rfl | hne
    · omega
    have e : i = r.roles 1 := by
      rcases role_cases (r.roles.symm i) with e | e | e <;> rw [Equiv.symm_apply_eq] at e
      exacts [absurd (e.trans hc.symm) hi, e, absurd e hne]
    subst e
    have h3 : third (r.roles 1) c = r.roles 2 := ((cases₁ hi).resolve_right fun h => by simp [hc] at h).2
    have := C.good.got_some (r.roles 1) 3 (by omega) (r.roles 2) (by simp [sendersAt, C.good.role, C.good.roles])
    have := (C.good.linked_of_got hi (h3 ▸ this)).2.1
    rw [h3] at this; omega
  · have h2 : r.roles 2 ≠ c := by simp [hc]
    have t₂ := C.twin f h2 (s.formed _ h2).1 (d _ h2)
    unfold A.dealtTwoAtE₂ at ho; rw [C.good.roles] at ho
    have hh : third (r.roles 2) c = r.roles 0 := ((cases₂ h2).resolve_left fun h => by simp [hc] at h).2
    rcases t₂.got_h hh 2 with ⟨e, -⟩ | ⟨b, b', e, -, -, hb⟩ <;> rw [e] at ho
    · cases ho
    rw [f.roles] at hb
    obtain ⟨rfl, -⟩ := slot₀₂.1 hb
    cases ho; rfl

end Nunatak.Engine.Keygen.Couple
