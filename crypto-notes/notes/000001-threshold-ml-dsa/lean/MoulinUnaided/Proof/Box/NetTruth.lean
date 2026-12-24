import MoulinUnaided.Proof.Box.BaseRows
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
variable {G : Setup} {α : Type} {m n : ℕ}

theorem div_pair (i : Fin m) (a : Fin n) : (finProdFinEquiv (i, a)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, a))
theorem mod_pair (i : Fin m) (a : Fin n) : (finProdFinEquiv (i, a)).modNat = a :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, a))
theorem split_eq (f : Fin m → Fin n → α) (g : Fin (m * n) → α) :
    (fun c => f c.divNat c.modNat) = g ↔ ∀ i a, f i a = g (finProdFinEquiv (i, a)) := by
  refine ⟨fun e i a => by simp only [← e, div_pair, mod_pair], fun h => funext fun c => ?_⟩
  rw [h]; exact congrArg g (finProdFinEquiv.apply_symm_apply c)
theorem vals_eq {y : F} {x : Fin 3 → Fp} : (∀ a, coords y a = x a) ↔ elem x - y = 0 := by
  rw [sub_eq_zero, ← funext_iff, eq_comm]; exact (coords.symm_apply_eq).symm
theorem poly_ntts (v : Vec n Fp) (b : Fin n) : poly (ntts v) b = ntt (poly v b) := funext fun e => by
  simp only [poly, ntts, div_pair, mod_pair]
theorem poly_intts (v : Vec n Fp) (b : Fin n) : poly (intts v) b = intt (poly v b) := funext fun e => by
  simp only [poly, intts, div_pair, mod_pair]
theorem intts_eq (inv : Inverts) {w v : Vec n Fp} : intts w = v ↔ w = ntts v := by
  have e (x : Vec n Fp) (c : Fin (n * 256)) : poly x c.divNat c.modNat = x c :=
    congrArg x (finProdFinEquiv.apply_symm_apply c)
  constructor
  · rintro rfl; funext c; rw [ntts, poly_intts, (inv Fp _).2, e]
  · rintro rfl; funext c; rw [intts, poly_ntts, (inv Fp _).1, e]

variable (t : Told) (db : Fin 21 → Fp) (y : Ln → F)
theorem omegaOf_eq : omegaOf y = t.ω ↔ ∀ i, t.value db (.inl i) - y (.inl i) = 0 :=
  (split_eq (m := 4) (n := 3) (fun i => coords (y (.inl i))) t.ω).trans (forall_congr' fun _ => vals_eq)
theorem tieOf_eq : tieOf y = t.yq - db ↔ ∀ i, t.value db (.inr (.inl i)) - y (.inr (.inl i)) = 0 :=
  (split_eq (m := 7) (n := 3) (fun i => coords (y (.inr (.inl i)))) (t.yq - db)).trans (forall_congr' fun _ => vals_eq)
theorem teeOf_eq (inv : Inverts) :
    teeOf y = t.Tz ↔ ∀ x, t.value db (.inr (.inr (.inr x))) - y (.inr (.inr (.inr x))) = 0 := by
  rw [teeOf, intts_eq inv]
  refine (split_eq (m := 6) (n := 256) (fun j k => coords (y (.inr (.inr (.inr (k, Fin.divNat (m := 2) (n := 3) j)))))
    (Fin.modNat (m := 2) j)) _).trans ?_
  have e (j : Fin 6) (k) : ntts t.Tz (finProdFinEquiv (j, k)) = ntt (poly t.Tz j) k := congrFun (poly_ntts t.Tz j) k
  constructor
  · intro h x
    refine vals_eq.1 fun a => ?_
    have := (h (finProdFinEquiv (x.2, a)) x.1).trans (e _ _)
    rwa [div_pair, mod_pair] at this
  · intro h j k
    rw [e, vals_eq.2 (h (k, _))]
    exact congrArg (fun j => ntt (poly t.Tz j) k) ((finProdFinEquiv (m := 2) (n := 3)).apply_symm_apply j)
theorem err_eq {ls : Lines} {p : Ln → Prop} (h : ∀ x, (ls x).isSome ↔ p x) :
    t.err db ls y = 0 ↔ ∀ x, p x → t.value db x - y x = 0 := by
  simp only [funext_iff, Told.err, h, Pi.zero_apply, ite_eq_right_iff]
theorem Known.holds_opened (inv : Inverts) (K : Known) {k : Then G} {g u L ls} (yq) (hk : k.Fits K.t g u L)
    (h : ∀ x, (ls x).isSome ↔ k.Opens x) :
    K.Holds u (.opened y yq :: L) ↔ ¬ K.Shifted k ∧ K.t.err L.db ls y = 0 := by
  rw [err_eq _ _ _ h]
  unfold Then.Fits at hk
  split at hk
  · next a =>
    refine (omegaOf_eq K.t a.2 y).trans ?_
    simp [Known.Shifted, Then.Opens, Seen.db]
  · next a =>
    refine (and_congr (tieOf_eq K.t a.2 y) (and_congr (sub_eq_zero.trans eq_comm).symm (teeOf_eq K.t a.2 y inv))).trans ?_
    simp only [Known.Shifted, Then.Opens, Sum.forall, Unique.forall_iff, false_imp_iff, implies_true, true_and, not_false_iff]
    rfl
  · next a =>
    refine (and_congr_left' (omegaOf_eq K.t a.2 y)).trans ?_
    simp [Known.Shifted, Then.Opens, Seen.db, hk.1, and_comm]
  · simp [Known.Holds, Told.Holds, Known.Shifted, Then.Opens, Seen.db, tieOf_eq]
  · exact hk.elim

variable {O : Table} {D : Duo G} {r : ℕ} {u : Run G}
theorem Duo.Facts.passed (f : D.Facts O) (hu : D.1.s.runs[r]? = some u) {l c : Listing G} {L : Seen G}
    (h4 : D.1.s.Tagged u.parties r (.coms c :: L) (l ·)) (h5 : ∀ i ∈ u.parties ∩ G.C, l i = c i) (h6 : ∑ i ∈ u.parties, l i = 0)
    (x : Noises G) : (D.known O x r u).Holds u L := by
  obtain ⟨sig, hs⟩ := f.sound
  obtain ⟨h, hl⟩ := Option.isSome_iff_exists.1 (f.runs r u hu).lead
  refine ((hs.lead h r c L (l h) (h4 h (lead_mem hl)) u hu hl).2.resolve_right fun e => e ?_)
  rw [← h6, ← sum_sdiff (inter_subset_left (s₁ := u.parties) (s₂ := G.C)), sdiff_inter_self_left, ← add_sum_erase _ _ (lead_mem hl),
    sum_congr rfl h5]
  congr 2
  refine sum_congr rfl fun i hi => (hs.opened i r c L (l i) (h4 i (mem_of_mem_erase hi)) fun e => ?_).symm
  exact ne_of_mem_erase hi (e.unique ⟨u, hu, hl⟩)
end MoulinUnaided.Box
