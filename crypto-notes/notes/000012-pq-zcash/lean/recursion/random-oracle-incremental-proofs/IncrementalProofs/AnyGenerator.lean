import IncrementalProofs.EverySizeSoundness
/-! Completeness and soundness hold for EVERY generator whose queries are well formed and answer the messages. -/
open Classical MeasureTheory
namespace IncrementalProofs
def Lvl.Gen {Qy A Cf : Type} {G : QSyn Qy A} {ε L F J R} (Λ : Lvl G (Cf := Cf) ε L F J R) :=
  {qt : ℕ → Qy → QT A Qy // ∀ j c Q, Λ.wf (j+1) Q → Fits (Λ.wf (j+1)) (Λ.ans (j+1) c)
    (Λ.fr j c Q (F^[L ^ (j+1)] c) (Λ.ans (j+1) c Q)) (qt j Q)}
def Lvl.withQt {Qy A Cf : Type} {G : QSyn Qy A} {ε L F J R} (Λ : Lvl G (Cf := Cf) ε L F J R)
    (g : Λ.Gen) : Lvl G ε L F J R := { Λ with qt := g.1, fits := g.2 }
theorem Par.ivc_any_generator (P : Par) {n s : ℕ} [NeZero s] (g : ∀ (C : Ckt n s) J, (P.lvl C J).Gen)
    {D : Type} {Ω : D → Type}
    [∀ y, Fintype (Ω y)] [∀ y, Nonempty (Ω y)] [∀ y, MeasurableSpace (Ω y)]
    [∀ y, DiscreteMeasurableSpace (Ω y)] (enc inj dec unif) (l q : ℕ) :
    let S := stkG (Ω := Ω) (fun (C : Ckt n s) J => (P.lvl C J).withQt (g C J)) P.eps1
      (Nat.pow_le_pow_right (n := 2) two_pos P.hlam) (fun C => C.1.fB) (fun C c i => c (C.1.out i))
      Par.ini (fun _ _ => rfl) (fun C _ => funext fun i => C.2.extend_apply _ _ i) enc inj dec unif
    (∀ O C z0 z t π, (S.sch O C).V z0 z t π → (S.sch O C).V z0 (C.1.fB z) (t+1) ((S.sch O C).U z0 t π)) ∧
    ∀ Adv : Alg D Ω _, Adv.Depth q → (rom D Ω).real {O | S.Win l O (Adv.run O)} ≤
      (q + Stk.vB l (2 ^ P.lam) (parR P.k P.lam l l) (2 * parR P.k P.lam l l) : ℕ) * (1/2) ^ P.k := by
  intro S
  have h3 : ∀ J j, j < J → J < l → S.R J j ≤ parR P.k P.lam l l :=
    fun _ j _ h' => parR_mono P.k P.lam (j := j+1) h'.le (by omega)
  refine ⟨fun O C z0 => (S.ivc_complete O C z0).2, fun Adv hA => le_trans (measureReal_mono fun O hO => ?_)
    (S.ivc_unique (by positivity) P.eps1 (fun X a b => Par.Prot_mono _ (protG_le _ X)
      (Nat.mul_le_mul_left 2 (h3 _ _ a b))) h3 q Adv hA)⟩
  exact ⟨_, _, _, _, _, rfl, hO⟩
#print axioms Par.ivc_any_generator
end IncrementalProofs
