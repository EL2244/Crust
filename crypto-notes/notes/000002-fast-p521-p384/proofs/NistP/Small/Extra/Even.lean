import NistP.Small.Extra.ClaimReal
import NistP.Small.Extra.LiftApi
import NistP.Small.Check.ExtraEven
/-! # What verify_even gives -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree SigHom Sig)

omit rt in
theorem verifyEven_map {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (K : Consts) (H : SigHom S T φ g) (gen n) : (verifyEven S K gen n).map g = verifyEven T K gen n := by
  have rj : (rejecting S K).map g = rejecting T K := by
    unfold rejecting; split; exacts [located_map K H (status_map H 1) fun _ => rfl, point_map K H (status_map H 1) fun _ => rfl]
  refine scalars_map K H n (status_map H 1) fun N r u2 u1 => ?_
  rw [after_map, lifting_map H K _ _ (verify_map K H n) (go' := fun b => halfSize T K gen (load T K 3, load T K 4) (f T "load" (b.take K.size), f T "load" (b.drop K.size)) (g u1) (g u2) (rejecting T K) (status T 0) (verify T K n) (verify T K n))]
  · simp only [apply_ite g, H.num, H.call, H.inp, f_map H, List.map_cons, List.map_nil]
  · intro b; simp only [halfSize_map K H, rj, both, load_map H, f_map H, status_map H, verify_map K H, List.map_take, List.map_drop]

variable {C : Curve} {K : Consts} {ι : ℕ → List ℕ} {R : C.S}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

theorem load_shown (b : Bytes) : f (S) "load" (shown b) = [beNat b] := by
  show [(shown b).flatten.foldl (256 * · + ·) 0] = _
  rw [show (shown b).flatten = values b by induction b <;> simp_all [shown, values]]
  simp [values, beNat, List.foldl_map, mul_comm]

/-- STATUS: whatever shorten leaves, verify_even returns 0 exactly for valid signatures. -/
theorem verifyEven_real (k : K.Of C R) (lt : (K.shape 0).columns < K.across) (room : Half.Room C K.across) (root : Rooted C) (w : Writable (K.shape 2) true) (G : HasPublic C K ι 300 C.G)
    {gen : ℕ × ℕ} (eg : At C gen.1 gen.2 C.G) {n} {h x y a b : Bytes} (e2 : ι 2 = values h) (l : h.length = n)
    (ex : ι 3 = values x) (ey : ι 4 = values y) (e5 : ι 5 = values a) (e6 : ι 6 = values b) (lx : x.length = C.bytes) (ly : y.length = C.bytes) (la : a.length = C.bytes) (lb : b.length = C.bytes) :
    (verifyEven (S) K gen n).Holds (D) [[if ∃ P, Names C x y P ∧ Valid C P h a b then 0 else 1]] := by
  have V := verify_real (R := R) k w G e2 l ex ey e5 e6 lx ly la lb
  refine scalars'_real k e2 l e5 e6 la lb (fun c => ⟨fun ⟨_, _, z⟩ => c ⟨z.1, z.2.1⟩, status_holds 1⟩) fun N k₁ k₂ ra rb hN hk => after_holds hN ?_
  have sp (j) (hj : j < (2 :: a : Bytes).length) : (if j = 0 then (S).num 2 else (S).call "items" (j - 1) [(S).inp 5]) = [(2 :: a : Bytes)[j].toNat] := by
    cases j
    · rfl
    · show ((ι 5).map ([·])).getD _ [] = _
      simp [e5, values, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_succ_lt_succ hj)]
  refine lifting_real k root (b := 2 :: a) (by simp [la]) sp (fun j hj => ?_) (fun _ => V) fun P hP => ?_
  · split
    · exact sp j hj
    · refine Eq.trans ?_ (sp j hj)
      show ((List.flatten [[2], ι 5]).map ([·])).getD _ [] = _
      cases j
      · rfl
      · show _ = ((ι 5).map ([·])).getD _ []
        simp
  obtain ⟨z, e⟩ := Curve.decodeC_eq_some_iff.1 hP
  obtain ⟨p, q, i⟩ := exists_isAff z
  rw [Curve.encodeC_of_isAff i, List.cons.injEq] at e
  have len : (shown a).length = K.size := by rw [shown, List.length_map, la, k.size]
  rw [Curve.encodeXY_of_isAff i, ← e.2, shown, List.map_append, ← shown, ← shown, List.take_left' len, List.drop_left' len, load_shown, load_shown,
    load_real ex (lx.trans k.size.symm), load_real ey (ly.trans k.size.symm)]
  refine halfSize_real k lt room G eg (a := (_, _)) (r := (_, _)) hk.1 hk.2.1 (fun A B pa pb s => ?_) (fun _ => V) (fun c => ?_) fun _ _ _ _ => V
  swap
  · have no : ¬ ∃ A, Names C x y A := fun ⟨A, z⟩ => c ⟨A, P, z, by
      have pa : beNat a = p.val := by rw [e.2]; exact beNat_beBytes ((ZMod.val_lt p).trans C.p_lt_bytes)
      show At C (beNat a) (beNat _) P
      rw [pa, beNat_beBytes ((ZMod.val_lt q).trans C.p_lt_bytes)]
      exact ⟨ZMod.val_lt _, ZMod.val_lt _, by simpa using i⟩⟩
    rw [if_neg fun ⟨A, z, _⟩ => no ⟨A, z⟩]
    have ex' {t : RTree (List ℕ)} (q : ∃ r, t.Holds (D) r ∧ r = [[1]]) : t.Holds (D) [[1]] := let ⟨_, t, e⟩ := q; e ▸ t
    unfold rejecting
    split
    exacts [ex' (located_real k ex ey lx ly (fun _ => ⟨_, status_holds 1, rfl⟩) fun A z => absurd ⟨A, z⟩ no), ex' (point_real k (seed := false) (sd := []) nofun w ex ey lx ly (fun _ => ⟨_, status_holds 1, rfl⟩) fun A _ z => absurd ⟨A, z⟩ no)]
  rw [if_pos ⟨A, pa, ra, rb, Half.valid_of_lift ra.1 ra.2 rb.1 rb.2 hk pb.2.2 s⟩]; exact status_holds 0

end NistP.Small
