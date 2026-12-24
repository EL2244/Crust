import Fips204.Proof.Derived.Steps
import Fips204.Proof.Derived.Lazy
/-! # Key generation of Game 1 beside the ideal one -/
noncomputable section
namespace Fips204.Derived
open Common Classical
open scoped ENNReal
set_option maxRecDepth 10000
variable {α β : Type} {full strong : Bool} {G : Bytes → ℕ → Fin 256} {b : Bound} {T : Table}

def matrixRate (G : Bytes → ℕ → Fin 256) (b : Bound) : ℝ≥0∞ :=
  mean (unif Rho) fun rho => ind (expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn rho) = none)
def keyRate (b : Bound) : ℝ≥0∞ := mean (each 11 fun _ => unif Long) fun os => ind (shortOf b os = none)
def rhoOf (o : Long) : Rho := fun i => o (Fin.castAdd 992 i)
theorem rho_law : (unif Long).map rhoOf = unif Rho := ext_mean fun g => by
  rw [mean_map, ← mean_unif_congr (Fin.appendEquiv 32 992), mean_unif_prod]
  refine mean_congr _ fun o _ => (mean_congr _ fun t _ => ?_).trans (mean_const _ _)
  exact congrArg g (funext fun i => Fin.append_left o t i)
theorem ofFn_rhoOf (o : Long) : List.ofFn (rhoOf o) = part (first o 128) 0 32 := by
  refine List.ext_getElem (by rw [List.length_ofFn, part, List.length_take, List.length_drop, first_length]; rfl) fun i h _ => ?_
  rw [List.length_ofFn] at h
  simp only [part, first, List.drop_zero, List.getElem_take, List.getElem_ofFn, stream, rhoOf]
  rw [dif_pos (by omega)]; rfl
theorem keyPart_read {X : Xof} {xi : Bytes} {o : Long} {os : Fin 11 → Long} (hG : X.G = G)
    (h0 : X.H (xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1) = stream o)
    (hS : ∀ r : Fin 11, X.H (part (first o 128) 32 64 ++ integerToBytes r 2) = stream (os r)) {A s1 s2}
    (hA : expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn (rhoOf o)) = some A) (hs : shortOf b os = some (s1, s2)) :
    keyGenInternal ml65 X b xi = some ((⟨rhoOf o, A, s1, s2⟩ : Key).pk, skEncode ml65 ((⟨rhoOf o, A, s1, s2⟩ : Key).secret
      (part (first o 128) 96 32) (X.h (⟨rhoOf o, A, s1, s2⟩ : Key).pk 64))) := by
  rw [keyGenInternal_eq, keyPart, h_read h0, expand_G, hG, ← ofFn_rhoOf, hA, expandS_read hS, hs]; rfl
theorem keyGenP_eq (xi : Bytes) : keyGenP G b call fresh xi = fresh [] >>= fun o =>
    readAll fresh (List.ofFn fun r : Fin 11 => part (first o 128) 32 64 ++ integerToBytes (0 + r) 2) >>= fun L =>
      (keyGenInternal ml65 (patch G ((xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1, o) :: L)) b xi).elim (pure none)
        fun k => call k.1 >>= fun t => (pure (keyGenInternal ml65 (patch G ((k.1, t) ::
          (xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1, o) :: L)) b xi) : LongProg _) := by
  unfold keyGenP
  dsimp only
  refine congrArg _ (funext fun o => ?_)
  rw [expandSPoints, range_ofFn]
  simp only [zero_add]
  refine congrArg _ (funext fun L => ?_)
  cases keyGenInternal ml65 (patch G ((xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1, o) :: L)) b xi <;> rfl
theorem keygen_eq : (scheme1 full G b).keygen = sample (unif (Fin 32 → Fin 256)) >>= fun xi =>
    keyGenP G b call fresh (List.ofFn xi) >>= fun o => (pure (((o.getD ([], [])).1, if full then
      (skDecode ml65 (o.getD ([], [])).2).t0 else Vector.replicate 6 (Vector.replicate 256 0)), (o.getD ([], [])).2) :
      LongProg ((Bytes × Vector R 6) × Bytes)) := rfl
/-- The ideal key generation, followed by a read of H at the public key. -/
def idealKey (G : Bytes → ℕ → Fin 256) (b : Bound) : LongProg ((Rho × Mat) × Common.Pair) :=
  sample (matrixLaw G b) >>= fun a => sample Stock.key >>= fun s => short (PK.of a (image a.2 s)).encode >>= fun _ => pure (a, s)
def Keyed (full : Bool) (G : Bytes → ℕ → Fin 256) (b : Bound) (r : ((Bytes × Vector R 6) × Bytes) × Table)
    (r' : ((Rho × Mat) × Common.Pair) × Table) : Prop := ∃ (k : Key) (K : Bytes) (t : Long), k.Fits G b ∧ K.length = 32 ∧
  Good b r.2 ∧ r.2 k.pk = some t ∧ r = ((k.shownKey full, skEncode ml65 (k.secret K (first t 64))), r.2) ∧ r' = ((k.a, k.s), r.2)
theorem key_step (hb : b.bounded ≤ 1024) (hT : Good b T) : Both (Keyed full G b) (matrixRate G b + keyRate b)
    (run (scheme1 full G b).keygen T) (run (idealKey G b) T) := by
  obtain ⟨c, hc⟩ := bounded_reader hb
  have c1 : Both (fun o rho => rhoOf o = rho ∧ expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn rho) ≠ none) (matrixRate G b)
      (unif Long) (unif Rho) := by
    have := (Both.off (unif Long) (Bad := fun o => expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn (rhoOf o)) = none)
      (ε := matrixRate G b) (by rw [matrixRate, ← rho_law, mean_map])).mono
      (Rel' := fun o o' => rhoOf (id o) = rhoOf o' ∧ expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn (rhoOf o')) ≠ none)
      (fun _ _ ⟨e, f⟩ => e ▸ ⟨rfl, f⟩) le_rfl
    have := this.map (Rel := fun o rho => rhoOf o = rho ∧ expandA ml65 ⟨fun _ _ => 0, G⟩ b (List.ofFn rho) ≠ none)
    rwa [PMF.map_id, rho_law] at this
  have c2 : Both (fun os s => (shortOf b os).map (fun v => (toVec v.1, toVec v.2)) = some s) (keyRate b)
      (each 11 fun _ => unif Long) Stock.key := by
    have := both_of_ratio (key_law hc)
    rw [← mean_ind_eq, mean_map, ← PMF.map_id Stock.key] at this
    simp only [Option.map_eq_none_iff] at this
    exact ⟨this.1.of_map, this.2.of_map⟩
  rw [keygen_eq, idealKey]
  simp only [keyGenP_eq, bind_assoc, run]
  rw [lawWith_sample_seq, ← zero_add (matrixRate G b + keyRate b)]
  refine Both.left (Bad := fun _ => False) _ (by simp [ind]) fun xi _ => ?_
  rw [lawWith_sample_seq, lawWith_sample_seq, matrixLaw, PMF.monad_map_eq_map, PMF.bind_map]
  refine c1.bind ?_
  rintro o _ ⟨rfl, hA⟩
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.1 hA
  rw [Function.comp, lawWith_sample_seq, ← add_zero (keyRate b),
    show lawWith (ro longs) (readAll fresh _ >>= _) T = _ from run_readAll _ _ T]
  refine c2.bind fun os s e => ?_
  obtain ⟨⟨s1, s2⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 e
  have l64 : (part (first o 128) 32 64).length = 64 := by rw [part, List.length_take, List.length_drop, first_length]; rfl
  have l32 : (part (first o 128) 96 32).length = 32 := by rw [part, List.length_take, List.length_drop, first_length]; rfl
  have rd := patch_ofFn (G := G) (counter_inj (part (first o 128) 32 64) 0 (show 11 ≤ 256 by norm_num)) os []
  rw [List.append_nil] at rd
  generalize List.ofFn (fun i : Fin 11 => (part (first o 128) 32 64 ++ integerToBytes (0 + i) 2, os i)) = L at rd ⊢
  simp only [zero_add] at rd
  have l34 : (List.ofFn xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1).length = 34 := by
    rw [List.length_append, List.length_append, List.length_ofFn]; rfl
  have l66 (r : Fin 11) : (part (first o 128) 32 64 ++ integerToBytes r 2).length = 66 := by rw [List.length_append, l64]; rfl
  have fits : (⟨rhoOf o, A, s1, s2⟩ : Key).Fits G b := by
    obtain ⟨u, e1, hs⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨v, e2, hs⟩ := Option.bind_eq_some_iff.1 hs
    cases hs
    exact ⟨hA, (norm_le _ _).2 fun i j => rejBoundedPoly_small ((every_eq_some _ _).1 e1 i) j,
      (norm_le _ _).2 fun i j => rejBoundedPoly_small ((every_eq_some _ _).1 e2 i) j⟩
  have first' := keyPart_read (X := patch G ((List.ofFn xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1, o) :: L))
    rfl (patch_self ..) (fun r => (patch_ne (fun e => by have := l66 r; rw [← e] at this; omega) _ _).trans (rd r)) hA hs
  have ma : matrixOf G b (rhoOf o) = toMat A := by rw [matrixOf, hA]; rfl
  have second (t : Long) := keyPart_read (X := patch G (((⟨rhoOf o, A, s1, s2⟩ : Key).pk, t) ::
      (List.ofFn xi ++ integerToBytes ml65.k 1 ++ integerToBytes ml65.l 1, o) :: L)) rfl
    ((patch_ne (fun e => by have := (⟨rhoOf o, A, s1, s2⟩ : Key).pk_trip.1; rw [e] at this; omega) _ _).trans (patch_self ..))
    (fun r => (patch_ne (fun e => by have := (⟨rhoOf o, A, s1, s2⟩ : Key).pk_trip.1; rw [e, l66] at this; omega) _ _).trans
      ((patch_ne (fun e => by have := l66 r; rw [← e] at this; omega) _ _).trans (rd r))) hA hs
  have ea : (rhoOf o, toMat A) = (⟨rhoOf o, A, s1, s2⟩ : Key).a := rfl
  have es : (toVec s1, toVec s2) = (⟨rhoOf o, A, s1, s2⟩ : Key).s := rfl
  rw [first', ma, ea, es]
  generalize (⟨rhoOf o, A, s1, s2⟩ : Key) = k at fits second ⊢
  rw [k.image_eq, k.encode_eq, Option.elim_some, bind_assoc]
  refine (read_bind hT k.pk (ε := 0) fun t T₁ g _ v => ?_).mono (fun _ _ r => r) (by rw [if_neg (by have := k.pk_trip.1; omega), add_zero])
  rw [pure_bind, second, h_read (patch_self ..), Option.getD_some]
  refine Both.pure ⟨k, _, t, fits, l32, g, v, ?_, rfl⟩
  dsimp only
  rw [k.decode_secret fits l32 (first_length _ _)]; rfl
end Fips204.Derived
