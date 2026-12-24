import Sylvanite.Proof.Math.Uc.InstApart
import Sylvanite.Proof.Math.Final.LazyCosts
/-! The lazy reading of typed queries: which strings it asks and how many. -/
namespace Sylvanite.Final.Uc
open Bridge Hash Consts Nizk Seeding Suite
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem follows_lazy (h : C.Fits) (β : Bridge Bytes Block (ZQ C c k) (C.seeding (proofs C.hashes c k)).R) :
    Follows β (lazyRead β) where
  str b _ e := (Cost.ask (R := RB Bytes Block) b).mono e.le
  hash q _ e := read_used β (a := 0) _ fun i _ => (e i).le
  typed q v e hk := by
    rcases lazyRead_cases β q with ⟨_, sys, _, _, _, hs, e'⟩ | e'
    · refine e' _ _ (askNonce_cost (a := 0) fun _ _ => (hk _ ?_).le)
      refine le_of_le_of_eq (b := sys + 6) (by omega) (kindOf_eq (i := 0) h.id (by omega) (by decide)
        ((wordAt_zero ..).trans (C.tag_dom sys 6 0))).symm
    · exact e' ▸ read_used β (a := 0) q fun i _ => (e i).le

variable (h : C.Fits) (f : ProofFits c k)

theorem asks_extract (W L pk) : Asks (lazyRead (bridge h (proofBytes h f)))
    (extract W (bridge h (proofBytes h f)) L pk) (2 + 2 * k.B) := by
  refine asks_liftR ?_
  unfold Entries.extract; split
  · exact .pure ..
  refine asks_lift (asks_pk (.bind (n := 1) (m := 1 + 2 * k.B) (.ask ?_) (fun _ =>
    .bind (n := 1) (m := 2 * k.B) (.ask ?_) (fun _ => .bind (m := 0) (.ask ?_)
      (fun _ => .pure ..) le_rfl) le_rfl) (by omega)))
  · exact lazy_count h f (.inl (.inr (.inr (.inl _)))) rfl rfl card_unit
  · exact lazy_count h f (.inl (.inr (.inr (.inl _)))) rfl rfl card_unit
  · exact lazy_count h f (.inl (.inr (.inr (.inr (.chal _ _))))) rfl
      (I := Fin 2 × Fin k.B) rfl (by simp)

section
variable {N : Proofs P C.hashes} {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)}
  {aA aT aK aB cp cv cpk cvk : ℕ}
  (p : Prices (Z := C.seeding N) (fun q => ι (.inr q)) aA aT aK aB cp cv cpk cvk)
  (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
include p

theorem asks_symbol (κ r t x) : Asks ι (liftR (symbol W κ r t x)) (aT + 1) := by
  refine asks_liftR ?_
  unfold symbol; split
  swap; · exact .pure ..
  refine asks_lift (.bind (m := 1) (p.hHt ..) (fun r => ?_) le_rfl)
  split
  exacts [.bind (m := 0) (p.hH1 ..) (fun _ => .pure ..) le_rfl, .pure ..]

theorem asks_permit (r t n) : Asks ι ((lastT W Good).permit r t n) aT := by
  dsimp only [lastT]; split
  swap; · exact .pure ..
  split_ifs
  exacts [.pure .., (asks_liftR (asks_lift (p.hHt ..))).map _]

theorem asks_again (pk t r a) :
    Asks ι ((echo W Good).again pk t r a) (aA + cvk + 3 + (aT + cv)) := by
  refine (asks_liftR ?_).map _
  unfold again; split
  swap; · exact .pure ..
  refine .bind (p.wValidate W _) (fun o => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine asks_lift (.bind (p.hHt ..) (fun r => ?_) le_rfl)
  split
  exacts [(asks_cl (p.verifyCl ..)).map _, .pure ..]
end

/-- Strings per load, BlindEvaluate, symbol and extraction. -/
theorem moreCosts_lazy (z : LazySizes C c k) (W Good) :
    MoreCosts (aux (X := clientSim W Good) W id (lastT W Good) (finder W (bridge h (proofBytes h f)))
      (echo W Good) (lazyRead (bridge h (proofBytes h f)))) (2 ^ 30) (2 ^ 23) 67 (2 ^ 29) := by
  obtain ⟨kB, cB, B, n, -, -, -, ⟨-, c2, c3⟩, -, k2⟩ := z
  have e := h.e
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul n B
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) := Nat.mul_le_mul (by omega) (by omega)
  have p := lazy_prices h f
  exact ⟨fun _ _ _ _ => (asks_symbol p ..).mono (by omega), fun _ _ _ => (asks_permit p ..).mono (by omega),
    fun _ _ _ _ _ => .pure .., fun _ _ _ _ => (asks_again p ..).mono (by simp only [verifyPrice]; omega),
    fun _ _ _ => (asks_extract h f ..).mono (by omega)⟩

end Sylvanite.Final.Uc
