import NistP.Small.Extra.Apart
import NistP.Small.Extra.Bases
import NistP.Small.Check.ExtraClaim
/-! # What half_size and check_claim give -/
namespace NistP.Small
variable [rt : Routines]
open Classical NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree SigHom Sig)
set_option exponentiation.threshold 600

section maps
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (K : Consts) (H : SigHom S T φ g) (gen : ℕ × ℕ)
include H
omit rt
theorem halfSize_map (a r k1 k2 w x y z) : (halfSize S K gen a r k1 k2 w x y z).map g = halfSize T K gen (both g a) (both g r) (g k1) (g k2) (w.map g) (x.map g) (y.map g) (z.map g) := by
  refine basesOf_map K H [a, r] fun t => shortened_map K H _ _ _ fun n p q i => ?_
  simp only [equalTo_map K H, halfSum_map K H, List.map_append, apply_ite Prod.fst, apply_ite Prod.snd, apply_ite g, H.num, both]

theorem generator_map {x y go go'} (hg : ∀ l, (go l).map g = go' (pairs g l)) : (generator S K x y go).map g = generator T K (g x) (g y) go' := by
  have a := run_map K H 9 [(10, x), (11, y), (13, S.num K.b)] H.inp
  have b (v : List δ) := run_map K H 10 ((12, seeded S false) :: (List.range 4).map fun j => (40 + j, unseen S v (4 + j))) H.inp
  have c (v j) : g (unseen S v j) = unseen T (v.map g) j := by simp only [unseen, apply_ite g, kept_map H, f_map H, List.map_cons, List.map_nil, nth_map H]
  simp only [program, pairs, List.map_cons, List.map_nil, H.num, seeded_map H, List.map_map, Function.comp_def, c] at a b
  simp only [generator, a, vals_map, kept_map H, b, needs_map, nth_map H, RTree.map, after_map, hg, isZero, pairs, f_map H, List.map_cons, List.map_nil, List.map_map, Function.comp_def, H.num]

theorem checkClaim_map : (checkClaim S K gen).map g = checkClaim T K gen := by
  have last (a b p q t) : (RTree.fork [] (isZero S a) (status S 1) <| apartTo S K t a b fun n v j => equalTo S n p q v j (status S 0) (status S 1) (status S 1)).map g =
      .fork [] (isZero T (g a)) (status T 1) (apartTo T K (pairs g t) (g a) (g b) fun n v j => equalTo T n (g p) (g q) v j (status T 0) (status T 1) (status T 1)) := by
    simp only [RTree.map, status_map H, isZero, f_map H, List.map_cons, List.map_nil]
    rw [apartTo_map K H]; intro n v j; simp only [equalTo_map K H, status_map H]
  have one (x y a b p q) := generator_map K H (x := x) (y := y) (go' := fun t => .fork [] (isZero T (g a)) (status T 1) (apartTo T K t (g a) (g b) fun n v j => equalTo T n (g p) (g q) v j (status T 0) (status T 1) (status T 1))) (last a b p q)
  have two (x y a b p q) := pointAt_map K H (x := x) (y := y) (on := false) (bad := .more) (go' := fun t => .fork [] (isZero T (g a)) (status T 1) (apartTo T K t (g a) (g b) fun n v j => equalTo T n (g p) (g q) v j (status T 0) (status T 1) (status T 1))) rfl (last a b p q)
  simp only [checkClaim, RTree.map, after_map, halfSize_map K H, one, two]
  simp only [onNeeds, status_map H, below, isZero, halve, opposite, turning, Expect.sub, reduce_map H, f_map H, wmul_map H, load_map H, H.num, both, List.map_cons, List.map_nil]
end maps

variable {C : Curve} {K : Consts} {ι : ℕ → List ℕ} {R : C.S}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R
variable (k : K.Of C R) (lt : (K.shape 0).columns < K.across) (room : Half.Room C K.across) (G : HasPublic C K ι 300 C.G) {gen : ℕ × ℕ} (eg : At C gen.1 gen.2 C.G)
include k lt room G eg

/-- STATUS: whatever shorten leaves, half_size goes on as same only if [2 k₁] G + [2 k₂] A = R, as different only if that fails or a point is not on the curve, and else with both on the curve. -/
theorem halfSize_real {a r : ℕ × ℕ} {k₁ k₂ : ℕ} (h₁ : k₁ < C.n) (h₂ : k₂ < C.n) {off same different unknown out}
    (hs : ∀ A B, At C a.1 a.2 A → At C r.1 r.2 B → (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • A = B → RTree.Holds (D) same out)
    (hd : (¬ ∃ A B, At C a.1 a.2 A ∧ At C r.1 r.2 B ∧ (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • A = B) → RTree.Holds (D) different out)
    (ho : (¬ ∃ A B, At C a.1 a.2 A ∧ At C r.1 r.2 B) → RTree.Holds (D) off out)
    (hu : ∀ A B, At C a.1 a.2 A → At C r.1 r.2 B → RTree.Holds (D) unknown out) :
    (halfSize (S) K gen ([a.1], [a.2]) ([r.1], [r.2]) [k₁] [k₂] off same different unknown).Holds (D) out := by
  suffices ∃ x, (halfSize (S) K gen ([a.1], [a.2]) ([r.1], [r.2]) [k₁] [k₂] off same different unknown).Holds (D) x ∧ x = out by obtain ⟨_, a, rfl⟩ := this; exact a
  refine basesOf_real k (pts := [a, r]) (by simp) (fun c => ⟨_, ho fun ⟨A, B, x, y⟩ => c (by simp only [List.forall_mem_cons]; exact ⟨⟨A, x⟩, ⟨B, y⟩, nofun⟩), rfl⟩) fun B tables on hc low => ⟨_, ?_, rfl⟩
  have a0 : At C a.1 a.2 (B 0) := on 0 (by simp)
  have a1 : At C r.1 r.2 (B 1) := on 1 (by simp)
  refine shortened_real k room h₁ h₂ (hu _ _ a0 a1) fun u v N hv hN sh => ?_
  have bl := Half.both_lt room hv sh
  obtain ⟨E, w, vs, ns, s⟩ := halfSum_real (R := R) k lt G hc low (Half.ofG_lt k₁ u v) bl
  have eq := Half.half_size room B (k₁ := k₁) hv sh
  have q : ∃ x y, (if Half.grown u v = 2 then ((S).num gen.1, (S).num gen.2) else if Half.grown u v = 0 then ([a.1], [a.2]) else ([r.1], [r.2])) = ([x], [y]) ∧ At C x y (Half.target C B (Half.grown u v)) := by
    unfold Half.target Half.grown
    split_ifs <;> first | contradiction | exact ⟨_, _, rfl, eg⟩ | exact ⟨_, _, rfl, a0⟩ | exact ⟨_, _, rfl, a1⟩
  obtain ⟨x, y, e, q⟩ := q
  simp only [e, vs]
  exact equalTo_real (List.forall_mem_append.2 ⟨hN, ns⟩) q (fun i hi => by interval_cases i <;> rfl) s (fun z => hs _ _ a0 a1 (eq.1 z))
    (fun z => hd fun ⟨A, B', x, y, t⟩ => z (eq.2 (x.2.2.point_eq a0.2.2 ▸ y.2.2.point_eq a1.2.2 ▸ t))) fun _ => hu _ _ a0 a1

omit k lt room G eg in
theorem generator_real (x y go) : generator (S) K x y go = pointAt (S) K x y false .more go := by
  have h (v j) : unseen (S) v j = kept (S) v j := by unfold unseen; split; exacts [List.append_nil _, rfl]
  simp only [generator, pointAt, h]
  congr 3

/-- STATUS: whatever shorten leaves, check_claim returns 0 exactly if the claim holds. -/
theorem checkClaim_real (w : Writable (K.shape 2) true) {ax ay rx ry s h : Bytes} (e3 : ι 3 = values ax) (e4 : ι 4 = values ay) (e62 : ι 62 = values rx) (e63 : ι 63 = values ry) (e5 : ι 5 = values s) (e6 : ι 6 = values h)
    (l : ∀ b ∈ [ax, ay, rx, ry, s, h], b.length = C.bytes) : (checkClaim (S) K gen).Holds (D) [[if Claim C ax ay rx ry s h then 0 else 1]] := by
  have ld {i b} (e : ι i = values b) (m : b ∈ [ax, ay, rx, ry, s, h]) := load_real (R := R) (K := K) e ((l b m).trans k.size.symm)
  have no (c : ¬ Claim C ax ay rx ry s h) : (status (S) 1).Holds (D) [[if Claim C ax ay rx ry s h then 0 else 1]] := by rw [if_neg c]; exact status_holds 1
  have yes (c : Claim C ax ay rx ry s h) : (status (S) 0).Holds (D) [[if Claim C ax ay rx ry s h then 0 else 1]] := by rw [if_pos c]; exact status_holds 0
  simp only [checkClaim, generator_real, ld e3 (by simp), ld e4 (by simp), ld e62 (by simp), ld e63 (by simp), ld e5 (by simp), ld e6 (by simp), halve_real k, num_real, k.n, zero_real,
    show ∀ a m, below (S) [a] m = [if a < m then 1 else 0] from fun _ _ => rfl, opposite_real k (room.2.2.2.trans (by norm_num)) (ZMod.val_lt _)]
  refine fork_if (by simp) (fun hs => fork_if (by simp [pre_mul, hs, k.half.1]) (fun hh => after_holds (List.forall_mem_cons.2 ⟨by simp [pre_mul, hh, k.half.1], List.forall_mem_singleton.2 (turning_real k (room.2.2.2.trans (by norm_num)) (ZMod.val_lt _))⟩) ?_) fun c => no fun ⟨_, _, _, _, _, z, _⟩ => c z) fun c => no fun ⟨_, _, _, _, z, _⟩ => c z
  obtain ⟨h₂, e₂⟩ := Half.minus_zero (room.2.2.2.trans (by norm_num)) (ZMod.val_lt ((beNat h : C.S) / 2))
  have h₁ := ZMod.val_lt ((beNat s : C.S) / 2)
  have e₁ : 2 * ((((beNat s : C.S) / 2).val : ℕ) : C.S) = beNat s := by rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ two_S]
  replace e₂ : 2 * ((Half.minus C.n 0 ((beNat h : C.S) / 2).val : ℕ) : C.S) = -beNat h := by rw [e₂, ZMod.natCast_zmod_val, mul_neg, mul_div_cancel₀ _ two_S]
  generalize Half.minus _ _ _ = k₂ at h₂ e₂
  generalize ((beNat s : C.S) / 2).val = k₁ at h₁ e₁
  have iff {A B} (a : At C (beNat ax) (beNat ay) A) (b : At C (beNat rx) (beNat ry) B) := Half.claim_iff a b hs hh e₁ e₂
  refine halfSize_real k lt room G eg (a := (beNat ax, beNat ay)) (r := (beNat rx, beNat ry)) h₁ h₂ (fun A B a b z => yes ((iff a b).2 z))
    (fun c => no fun z => let ⟨A, B, a, b, _⟩ := z; c ⟨A, B, a, b, (iff a b).1 z⟩) (fun c => no fun ⟨A, B, a, b, _⟩ => c ⟨A, B, a, b⟩) fun A B a b => ?_
  have last {x y P} (p : At C x y P) {u₂ u₁} (l₂ : u₂ < C.n) (l₁ : u₁ < C.n) (zero : u₂ = 0 → u₁ = 0) (e : (2 * u₂ : C.S) • P + (2 * u₁ : C.S) • C.G = (2 * k₁ : C.S) • C.G + (2 * k₂ : C.S) • A) :
      (pointAt (S) K [x] [y] false .more fun tables => .fork [] [if u₂ = 0 then 1 else 0] (status (S) 1) <|
        apartTo (S) K tables [u₂] [u₁] fun n v j => equalTo (S) n [beNat rx] [beNat ry] v j (status (S) 0) (status (S) 1) (status (S) 1)).Holds (D) [[if Claim C ax ay rx ry s h then 0 else 1]] := by
    have none (z : (2 * u₂ : C.S) • P + (2 * u₁ : C.S) • C.G = 0) : ¬ Claim C ax ay rx ry s h := fun c => b.2.2.ne_zero (by rw [← (iff a b).1 c, ← e, z])
    have ex {t : RTree (List ℕ)} {y} (q : ∃ x, t.Holds (D) x ∧ x = y) : t.Holds (D) y := let ⟨_, t, e⟩ := q; e ▸ t
    refine ex (pointAt_real k (seed := false) (sd := []) nofun w (fun c => absurd ⟨P, p⟩ c) fun P' tables p' hc _ => ⟨_, ?_, rfl⟩)
    obtain rfl := p'.2.2.point_eq p.2.2
    exact fork_if (by simp) (fun z => no (none (by simp [z, zero z]))) fun z => apartTo_real k G p.2.2.ne_zero hc l₁ l₂ z (fun z => by rw [if_neg (none z)]) fun n v j E t N E0 pl o =>
        equalTo_real N b pl (fun _ => o) (fun z => yes ((iff a b).2 (e ▸ z))) (fun z => no fun c => z (e ▸ (iff a b).1 c)) fun z => absurd z E0
  exact fork_if (by simp) (fun z => last eg h₁ h₂ (fun _ => z) (by simp [z])) fun z => last a h₂ h₁ (fun c => absurd c z) (add_comm ..)

end NistP.Small
