import Refine.Nilas.Statement.Stock
import Fips204.Main
import Fips204.Proof.Derived.Reads
import Common.Tools.Prog
/-! # Calls that are FIPS 204 meet the laws of the game -/
noncomputable section
namespace Refine.Nilas.Code
open Common Fips204 Rust

/-! ## G is read at the seed of the key alone -/
section Seeds
variable {p : Fips204.Params} {H G G' : Stream} {b : Bound}
theorem expandA_apart {ρ : Rho} (h : ∀ x, (∀ s r : Fin 256, s.val < 5 → r.val < 6 → x ≠ List.ofFn ρ ++ [s, r]) → G' x = G x) (H' : Stream) {rho : Bytes} (l : rho.length = 32)
    (ne : fix 32 rho ≠ ρ) : expandA p ⟨H, G'⟩ b rho = expandA p ⟨H', G⟩ b rho := by
  have e (y : Bytes) : G' (rho ++ y) = G (rho ++ y) := h _ fun s r _ _ c => ne <| by
    rw [(List.append_inj c (by simp [l])).1]
    exact fix_ofFn ρ
  simp only [expandA, rejNTTPoly, List.append_assoc, e]
theorem keyGen_seed {xi : Bytes} (e : expandA p ⟨H, G'⟩ b (part (Xof.h ⟨H, G⟩ (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128) 0 32) =
      expandA p ⟨H, G⟩ b (part (Xof.h ⟨H, G⟩ (xi ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128) 0 32)) :
    keyGenInternal p ⟨H, G'⟩ b xi = keyGenInternal p ⟨H, G⟩ b xi := by
  rw [keyGenInternal_eq, keyGenInternal_eq]
  have : keyPart p ⟨H, G'⟩ b xi = keyPart p ⟨H, G⟩ b xi := by
    unfold keyPart
    rw [h_congr (X := ⟨H, G'⟩) (X' := ⟨H, G⟩) rfl]
    dsimp only
    rw [e, expandS_congr (X := ⟨H, G'⟩) (X' := ⟨H, G⟩) fun _ _ => rfl]
  rw [this]; rfl
theorem sign_seed {sk M rnd : Bytes} (e : expandA p ⟨H, G'⟩ b (skDecode p sk).rho = expandA p ⟨H, G⟩ b (skDecode p sk).rho) :
    signInternal p ⟨H, G'⟩ b sk M rnd = signInternal p ⟨H, G⟩ b sk M rnd := by
  have a (A s1 s2 t0 mu r) : attempt p ⟨H, G'⟩ b A s1 s2 t0 mu r = attempt p ⟨H, G⟩ b A s1 s2 t0 mu r :=
    funext fun k => attempt_congr (fun _ _ => rfl) rfl rfl
  have hh (y n) : Xof.h ⟨H, G'⟩ y n = Xof.h ⟨H, G⟩ y n := rfl
  simp only [signInternal, signMu, a, e, hh]
theorem verify_seed {pk M sig : Bytes} (e : expandA p ⟨H, G'⟩ b (pkDecode p pk).1 = expandA p ⟨H, G⟩ b (pkDecode p pk).1) :
    verifyInternal p ⟨H, G'⟩ b pk M sig = verifyInternal p ⟨H, G⟩ b pk M sig := by
  have hh (y n) : Xof.h ⟨H, G'⟩ y n = Xof.h ⟨H, G⟩ y n := rfl
  rw [verifyInternal, verifyInternal, verifyMu_eq, verifyMu_eq, e, sampleInBall_congr (X := ⟨H, G'⟩) (X' := ⟨H, G⟩) rfl]
  simp only [hh]
end Seeds

/-- What an accepted signature shows. -/
theorem of_verify {X : Xof} {b : Bound} {pk M sig : Bytes} (h : verifyInternal ml65 X b pk M sig = some true) :
    pk.length = 1952 ∧ (expandA ml65 X b (pkDecode ml65 pk).1).isSome ∧ (sampleInBall ml65 X b (sigDecode ml65 sig).1).isSome := by
  rw [verifyInternal, verifyMu_eq] at h
  split at h
  · cases h
  rename_i l
  refine ⟨by_contra fun e => l (.inl e), ?_⟩
  rcases e1 : (sigDecode ml65 sig).2.2 with _ | x <;> rw [e1] at h
  · cases h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨by rw [hA]; rfl, by rw [hc]; rfl⟩
theorem stock_par (s : mldsa.params.Set) : Fips204.Stock (Mldsa.par s) := by
  cases s; exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
theorem lens_par (s : mldsa.params.Set) : 32 ≤ (Mldsa.par s).pkLen ∧ 32 ≤ (Mldsa.par s).skLen := by cases s <;> decide
theorem len_of_verify {p : Fips204.Params} {X : Xof} {b : Bound} {pk M sig : Bytes}
    (h : verifyInternal p X b pk M sig = some true) : pk.length = p.pkLen := by
  rw [verifyInternal, verifyMu_eq] at h
  split at h
  · cases h
  · next l => exact by_contra fun e => l (.inl e)
theorem seed_part {x : Bytes} (l : 32 ≤ x.length) : (part x 0 32).length = 32 ∧ fix 32 (part x 0 32) = fix 32 x :=
  ⟨by rw [Fips204.part, List.drop_zero, List.length_take]; omega, funext fun i => by
    simp [fix, Fips204.part, List.getD_eq_getElem?_getD, i.isLt]⟩
theorem seed_pk {pk : Bytes} (l : pk.length = 1952) : (pkDecode ml65 pk).1.length = 32 ∧ fix 32 (pkDecode ml65 pk).1 = fix 32 pk ∧
    List.ofFn (fix 32 pk) = (pkDecode ml65 pk).1 := by
  have e := rho_toPK l (Vector.replicate 6 (Vector.replicate 5 (Vector.replicate 256 0)))
  exact ⟨by rw [← e, List.length_ofFn], by rw [← e]; exact fix_ofFn _, e⟩

variable {Y : Setting} {G : Stream} {Λ : Layout}
theorem fixed_onH {α : Type} (g : Y.Table) (p : Common.P α) :
    Common.fixed g (Nilas.onH Y.P Y.I p) = Common.fixed (fun x => g (.h x)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask x k ih => exact ih _
/-- The first block of an input that the protocol hashes lies at that input. -/
theorem out_long (h : Bytes → Out) (G : Stream) {x : Bytes} (hx : Hashed x) : (xofOf (Λ.long h) G).out x = h x := by
  funext i
  have hi := i.isLt
  show (if c : i.val < 1024 then Λ.long h x ⟨i.val, c⟩ else 0) = _
  rw [dif_pos (by omega), Layout.long, show Fin.divNat (m := 4) (n := 256) ⟨i.val, by omega⟩ = 0 from Fin.ext (by simp),
    Λ.own x hx]
  exact congrArg _ (Fin.ext (by simp))
theorem take_len (o : Out) : (take 64 o).length = 64 := by rw [take, List.length_take, List.length_ofFn]; rfl
theorem hashed_formatted (o : Out) (ctx M : Bytes) : Hashed (take 64 o ++ Nilas.formatted ctx M) := .inr <| by
  rw [List.getElem?_append_right (take_len o).le, take_len]; rfl
/-- The games' verifier reads inputs that the protocol hashes. -/
theorem accepts_hashed (g : Y.Table) (X : Xof) (e : ∀ x, Hashed x → X.out x = g (.h x)) (k : PK) (ctx M : Bytes) (s : Sig)
    (l : s.ct.length ≤ 1952) : Common.fixed g (accepts Nilas.hashH 55 k (Nilas.formatted ctx M) s) =
      Common.fixed X.out (accepts (call : Bytes → Common.P Out) 55 k (Nilas.formatted ctx M) s) := by
  rw [fixed_accepts, e k.encode (.inl (by rw [PK.encode_form, List.length_append, Common.bitPack, List.length_ofFn, List.length_ofFn])),
    e _ (hashed_formatted ..), e s.ct (.inl l),
    e _ (.inl (by rw [List.length_append, take_len, Common.w1Encode_form, Common.bitPack, List.length_ofFn]; decide))]
  rfl

/-- **The laws of the game hold** for outside calls that are FIPS 204. -/
def Stock.calls (S : Stock Y G Λ) (hK : Y.K.Standard G Λ (Mldsa.par Y.ids)) : Calls Y where
  toOutside := S.toOutside
  mat a := matrixOf (S.G' a) Mldsa.used
  own a := by
    obtain ⟨A, hA, e⟩ := (S.setAt a).1
    rw [matrixOf, Option.mem_def.1 hA]; exact e
  keys g seed := by
    let T := Λ.long fun x => g (.h x)
    let p := Mldsa.par Y.ids
    let ρ := part ((xofOf T G).h (List.ofFn seed ++ integerToBytes p.k 1 ++ integerToBytes p.l 1) 128) 0 32
    have l : ρ.length = 32 := part_h _ (by omega)
    refine ⟨fix 32 ρ, _, (fixed_onH g _).trans ((hK _).1 seed), fun a ne => ?_⟩
    have st := S.standard g a
    have eA := expandA_apart (p := p) (b := Mldsa.used) (H := (xofOf T G).H) (S.setAt a).2 (xofOf T G).H l ne
    refine ⟨by rw [Setting.set, st.keygen]; exact congrArg _ (keyGen_seed eA), fun x hx => ?_⟩
    have hx : keyGenInternal p (xofOf T G) Mldsa.used (List.ofFn seed) = some (x.1, x.2) := (Option.filter_eq_some_iff.1 hx).1
    obtain ⟨l1, l2, A, -, -, -, -, epk, -⟩ := (Fips204.correct p (stock_par _) _ _ x.1 x.2).1 _ hx
    have e1 : ∃ y, x.1 = ρ ++ y := by
      rw [keyGenInternal_eq] at hx
      obtain ⟨k, hk, hx⟩ := Option.bind_eq_some_iff.1 hx
      obtain ⟨A, -, hk⟩ := Option.bind_eq_some_iff.1 hk
      obtain ⟨s, -, hk⟩ := Option.bind_eq_some_iff.1 hk
      exact ⟨_, (congrArg Prod.fst (Option.some.inj hx)).symm.trans 
        ((congrArg Prod.fst (Option.some.inj hk)).symm.trans (pkEncode_form ..))⟩
    obtain ⟨y, e1⟩ := e1
    have lr : (skDecode p x.2).rho.length = 32 := by
      rw [skDecode_form]; exact (seed_part (l2 ▸ (lens_par Y.ids).2)).1
    have er : (skDecode p x.2).rho = ρ := (List.append_inj ((pkEncode_form ..).symm.trans (epk.symm.trans e1)) (lr.trans l.symm)).1
    refine ⟨funext fun i => by rw [e1, fix, fix, List.getD_append _ _ _ _ (by rw [l]; exact i.isLt)], fun m rnd => ?_⟩
    rw [fixed_onH, (hK _).2.1, Setting.set, st.sign]
    refine Eq.trans ?_ (congrArg _ (if_pos l2).symm)
    exact congrArg _ (sign_seed (er ▸ eA)).symm
  vouch g a pk m σ ne v := by
    rw [Setting.set, (S.standard g a).verify] at v
    replace v := v.2
    obtain ⟨l, e⟩ := seed_part (x := pk) (len_of_verify v ▸ (lens_par Y.ids).1)
    rw [show Fips204.part pk 0 32 = (pkDecode (Mldsa.par Y.ids) pk).1 by rw [pkDecode_form]] at l e
    rw [fixed_onH, (hK _).2.2]
    exact congrArg _ (eq_true ((verify_seed (expandA_apart (S.setAt a).2 _ l (e ▸ ne))).symm.trans v))
  stock g a pk ctx M σ l v := by
    have v := ((S.standard g a).stock ..).1 v
    obtain ⟨-, hA, hc⟩ := of_verify v
    obtain ⟨A, hA⟩ := Option.isSome_iff_exists.1 hA
    obtain ⟨ls, ct, z, h, d, acc⟩ := (Fips204.agrees _ _ pk _ σ A (by decide) l hA hc).1 v
    have key : keyOf (matrixOf (S.G' a) Mldsa.used) pk = toPK pk A := by
      rw [keyOf, matrixOf, (seed_pk l).2.2, expandA_congr (X := ⟨fun _ _ => 0, S.G' a⟩) (X' := xofOf (Λ.long fun x => g (.h x)) (S.G' a)) rfl, hA]; rfl
    have sig : sigOf σ = toSig ct z h := by rw [sigOf, d]; rfl
    refine ⟨ls, by rw [d]; rfl, ?_⟩
    rw [key, sig, accepts_hashed g _ (fun x hx => out_long _ _ hx) _ _ _ _ ?_, acc]
    show ct.length ≤ _
    rw [show ct = (sigDecode ml65 σ).1 by rw [d], sigDecode_form]
    exact (List.length_take_le _ _).trans (by decide)
  wider g a _ _ _ v := ((S.standard g a).stock ..).2 (((S.standard g a).verify .MlDsa65 ..).1 v).2
end Refine.Nilas.Code
