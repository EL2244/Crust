import Sylvanite.Proof.Math.Uc.InstSuites
import Sylvanite.Proof.Math.Leak.Results
/-! The queries of the parties with the leakage of the code: how many strings, and none for H2. -/
namespace Sylvanite.Final.Uc
open Bridge Consts Nizk Seeding Suite Weigh
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P}

theorem asks_of_mapped {Q B α β : Type} {R : Q → Type} {RB : B → Type} {ι : ∀ q, Comp B RB (R q)}
    {c : Comp Q R α} {f : α → β} {n} (h : Asks ι (f <$> c) n) : Asks ι c n :=
  Cost.of_mapped (f := f) (by rwa [Asks, subst_map] at h)

theorem asks_firstL {Q B T α : Type} {R : Q → Type} {RB : B → Type} {ι : ∀ q, Comp B RB (R q)}
    {c : T → Comp Q R (Words × Option α)} {n} (h : ∀ t, Asks ι (c t) n) (ts : List T) :
    Asks ι (Leak.firstL c ts) (ts.length * n) :=
  asks_of_mapped (Leak.snd_firstL c ts ▸ (Asks.firstSome (fun t => (h t).map _) ts).1)

section
variable {N : Proofs P C.hashes} {L : N.Shows} (hL : L.Ok)
include hL

variable {ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q)} {aA aT aK aB cp cv cpk cvk : ℕ}
  (p : Prices (Z := C.seeding N) (fun q => ι (.inr q)) aA aT aK aB cp cv cpk cvk)
  (W : (C.suite N).Codec) (Good : P.PkWit → Prop)
include p

theorem asks_keyGenL (s) : Asks (fun q => ι (.inr q)) (Leak.keyGen L s)
    (P.keyTries * (1 + aK + aA + cpk + 3)) := asks_of_mapped (Leak.snd_keyGen hL s ▸ p.keyGen s)

theorem asks_dummyL (ck t) : Asks (onS fun q => ι (.inr q)) (Leak.dummyBlind L ck t)
    (aT + P.blindTries * cp) := by
  refine .bind (p.hHt ..) (fun r => ?_) le_rfl
  split
  swap; · exact .pure ..
  refine .bind (m := P.blindTries * cp) (.coin _) (fun ts => .bind (m := 0)
    (asks_cl ((asks_firstL (n := cp) (fun t => .map ?_ _) _).mono (by simp))) (fun _ => .pure ..) le_rfl)
    (by omega)
  unfold Leak.attempt
  split
  swap; · exact .pure ..
  dsimp only; split
  swap; · exact .pure ..
  refine .bind (m := 0) (asks_of_mapped (f := Prod.snd) (by erw [hL.cl]; exact p.proveCl ..)) (fun o => ?_) le_rfl
  split <;> exact .pure ..

theorem costsLeak_of_prices (hs : ∀ b, (ι (.inl b)).QBound 1) :
    ((typed W (Leak.parties L W) Good).lower ι).Costs ((Leak.clientSim L W Good).lower ι)
      (P.keyTries * (1 + aK + aA + cpk + 3) + aA + 1) (aA + cvk + 3)
      (1 + aT + P.nMain + P.blindTries * (1 + aB + cp)) (aT + cv + 1) (1 + P.nMain) (aT + (aT + 2)) := by
  have c := costs_of_prices p hs W Good
  have ld : ∀ k, Asks (fun q => ι (.inr q)) ((C.seeding N).lift (Leak.loadSk k)) aA := fun k =>
    asks_lift ((p.hExpA _).map _)
  refine ⟨c.derive, fun s => ?_, fun k => ?_,
    fun _ _ => (asks_liftR ((p.wValidate W _).map _)).map _, c.shorten,
    fun sh r => ?_, fun _ _ _ => (Asks.coin _).bind (fun _ => (asks_liftR
      (asks_of_mapped (Leak.count_blind hL W .. ▸ p.wBlind W ..))).map _) (zero_add _).le,
    fun ck t l => ?_, fun _ _ _ => asks_liftR ((p.wEvaluate W ..).map _), fun st r => ?_,
    fun st r => Asks.map (c := (clientSim W Good).finish st r) (c.finish st r) _,
    fun k t x => ?_, fun k t x y => ?_, fun _ _ _ _ => (c.xfn ..).mono (by omega),
    fun pk r t x => (c.fn pk r t x).mono (by omega)⟩
  · show Asks ι (match Function.partialInv encD s with | none => _ | some s => _) _
    split
    · exact .pure ..
    refine asks_liftR (.bind (m := 1) (.bind (m := aA) (asks_keyGenL hL p _) (fun g => ?_) le_rfl) ?_ le_rfl)
    · split
      exacts [(ld _).map _, .pure ..]
    rintro ⟨l, _ | ⟨a, k⟩⟩
    exacts [.pure .., .bind (asks_extra (p.kid2 _)) (fun _ => .pure _ 0) le_rfl]
  · refine (asks_liftR (p := Leak.upkeep L k.1 k.2) ?_).map _
    refine .bind (m := P.keyTries * (1 + aK + aA + cpk + 3)) (ld _) (fun l => ?_) (by omega)
    split
    exacts [.bind (m := 0) (asks_keyGenL hL p _) (fun _ => .pure ..) le_rfl, .pure ..]
  · refine (asks_liftR (Asks.map (c := loadShort C N sh) ?_ _)).map _
    unfold loadShort; split
    · exact .pure ..
    refine .bind (m := 2) (asks_lift (p.hExpA _)) (fun r => ?_) (by omega)
    split
    exacts [.bind (p.kidFrom ..) (fun _ => .pure _ 0) le_rfl, .pure ..]
  · show Asks ι ((Leak.clientSim L W Good).start ck t l) _
    dsimp only [Leak.clientSim]
    split
    · split_ifs
      · exact .pure ..
      · refine ((asks_liftR (asks_lift (asks_dummyL hL p ..))).map _).mono ?_
        have : P.blindTries * cp ≤ P.blindTries * (1 + aB + cp) := Nat.mul_le_mul_left _ (by omega)
        omega
    · exact .pure ..
  · cases st
    exacts [.pure .., (asks_liftR ((p.wFinalize W ..).map _)).map _]
  · refine (asks_liftR (p := Leak.evaluate W k.1 t x) ?_).map _
    unfold Leak.evaluate; split
    swap; · exact .pure ..
    refine asks_lift (.bind (m := 2) (p.hHt ..) (fun r => ?_) (by omega))
    dsimp only; split
    swap; · exact .pure ..
    split
    swap; · exact .pure ..
    refine .bind (m := 1) (p.hH1 ..) (fun r => ?_) le_rfl
    split_ifs
    exacts [.pure .., .pure .., (p.hH2 ..).map _]
  · refine asks_liftR (p := Leak.verify W k.1 t x y) ?_
    unfold Leak.verify; split
    swap; · exact .pure ..
    refine .bind (asks_lift (p.hHt ..)) (fun r => ?_) le_rfl
    split
    exacts [.bind (m := 0) (p.wPrf W ..) (fun _ => .pure ..) le_rfl, .pure ..]
end

variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K} {k : KeyCfg P}
  {T : Final.Setting C (proofs C.hashes c k)} {L : (proofs C.hashes c k).Shows}

/-- Strings per KeyGen, key load, Blind, BlindEvaluate, Finalize and evaluation. -/
theorem Std.costsLeak (s : Std T) (hL : L.Ok) :
    ((typed T.W (Leak.parties L T.W) T.Good).lower (lazyRead T.β)).Costs
      ((Leak.clientSim L T.W T.Good).lower (lazyRead T.β))
      (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 132 := by
  obtain ⟨kB, cB, B, n, G, main, ⟨bt, kt⟩, ⟨c1, c2, c3⟩, k1, k2⟩ := s.sizes
  have e := T.fits.e
  have a1 : P.n * P.n * C.B ≤ 81 * 2 ^ 20 := Nat.mul_le_mul n B
  have a2 : (8 + P.e) * C.B ≤ 9 * 2 ^ 20 := Nat.mul_le_mul (by omega) B
  have a3 : (4 + (4 + P.e) * P.G) * C.B ≤ (4 + 5 * 4) * 2 ^ 20 :=
    Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (by omega) G) _) B
  have a4 : (c.μ + 3) * (2 * c.B + 1) ≤ 12 * (2 * 2 ^ 18 + 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [s.β]
  refine (costsLeak_of_prices hL (lazy_prices T.fits s.fits) T.W T.Good fun _ => Cost.ask _).weaken
    ((Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul kt (?_ : _ ≤ 2 ^ 33 - 2 ^ 27)) a1) 1).trans
      (by norm_num)) ?_
    ((Nat.add_le_add (?_ : _ ≤ 100) (Nat.mul_le_mul bt (?_ : _ ≤ 2 ^ 33 - 100))).trans (by norm_num))
    ?_ ?_ ?_ <;> (try simp only [provePrice, verifyPrice]) <;> omega

end Sylvanite.Final.Uc
