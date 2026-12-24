import Ml87.Nilas.Witness.Refuted
-- A copy of `Nilas.Witness.Tests` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Two tests of key generation, taken out of the game's host

Without the test of the party's own digest at Open, or without the test of the openings at Finish, a forger leaves the honest
pad out of the sum, so the key vector is 0. It wins the changed game for sure, under each identity scheme whose signatures
always come and verify (`Witness/Steady` has one on the keys of ML-DSA). The real tests refuse its requests unless two digests agree, which these claims do not bound. -/
noncomputable section
namespace Nilas.Witness
open Common ShortLived ShortLived.Witness Classical Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-- The host in which Open takes the digest at the party's place for its own. -/
def hostAnyDigest : Host P I := fun a x g => match x with
  | .open ℓ S ds salt sum terms => onRun P I ℓ g fun r => «open» P S ds salt sum terms { r with cm := ds.getD (r.place S) r.cm }
  | x => host P I a x g
/-- The host in which Finish takes the digests of the openings that it gets for the bound ones. -/
def hostAnyOpening : Host P I := fun a x g => match x with
  | .finish ℓ ops => do
    let y ← onRun P I ℓ g fun r => match r.opened with
      | some o => do
        let got ← (o.S.zip ops).mapM fun x => G (.share r.h x.1 x.2)
        pure (.ok (), { r with opened := some { o with ds := got.map (·.1) } })
      | none => pure (.ok (), r)
    host P I a (.finish ℓ ops) y.2
  | x => host P I a x g
variable {P I}
/-- It uses openings of its own at both places. It lists the party's digest if `own` holds, and else that of its own opening. -/
def vouchByOwn (own : Bool) (L : Committee I.PK) : Prog (Move P I) Move.Reply (Option I.Sig) :=
  move (.offer 0 L 1) >>= onOk fun y : Dig × Vec 8 Fq => do
    let h : Dig ← move (.point (.list L))
    let x₁ : Dig × Vec 8 Fq ← move (.point (.share h 1 0))
    let x₂ : Dig × Vec 8 Fq ← move (.point (.share h 2 0))
    let kid : Dig ← move (.point (.key h [1, 2] [cond own y.1 x₁.1, x₂.1] 0 noTerms))
    let g : Fin 128 → ZMod 512 ← move (.point (.turn kid))
    move (.open 0 [1, 2] [cond own y.1 x₁.1, x₂.1] 0 (turned g [x₁.2, x₂.2]) noTerms) >>= onOk fun _ : Seed =>
      move (.finish 0 [0, 0]) >>= onOk fun σ : I.Sig => pure (some σ)
/-- **Both tests are needed.** The forger makes eight calls of the oracles and three other moves. -/
def TestsAreNeeded : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (k' : I.PK), P.T = 2 → Sure I →
  (∀ own, Counted P I (forging P I k' fun L _ => vouchByOwn own L) 8 3 1 1) ∧
  chanceWith P I (hostAnyDigest P I) 1 (forging P I k' fun L _ => vouchByOwn false L) = 1 ∧
  chanceWith P I (hostAnyOpening P I) 1 (forging P I k' fun L _ => vouchByOwn true L) = 1

theorem testsAreNeeded : TestsAreNeeded := by
  intro P I k' hT hI
  refine ⟨fun own i => ⟨?_, ?_, ?_, afterAny fun r => ?_⟩,
    won hT (hostAnyDigest P I) (fun _ _ _ => by simp only [hostAnyDigest]) k' _ fun g a k hk r hr => ?_,
    won hT (hostAnyOpening P I) (fun _ _ _ => by simp only [hostAnyOpening]) k' _ fun g a k hk r hr => ?_⟩
  iterate 3
    have ok : ∀ {m n : ℕ}, Nat.ble m n = true → m ≤ n := Nat.le_of_ble_eq_true
    refine ⟨ok rfl, fun r => ?_⟩
    rcases r with _ | y
    · trivial
    refine ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun r => ?_⟩⟩⟩⟩⟩⟩
    rcases r with _ | y
    · trivial
    refine ⟨ok rfl, fun r => ?_⟩
    rcases r with _ | y
    · trivial
    exact ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => ⟨ok rfl, fun _ => trivial⟩⟩⟩
  · cases r
    · exact Nat.zero_le _
    · exact fun _ _ _ => le_rfl
  all_goals
    have ok : (0 : ℕ) ∉ ([] : List ℕ) ∧ (pairOf k.1 k').Ok ∧ (pairOf k.1 k').t = P.T ∧ (pairOf k.1 k').key 1 = some k.1 :=
      ⟨nofun, by simp [pairOf, Committee.Ok], hT.symm, rfl⟩
    have set : SignerSet P.T (pairOf k.1 k') [1, 2] 1 := by simp [SignerSet, hT, pairOf]
    simp only [vouchByOwn, move, serve_seq, serve_call, hostAnyDigest, hostAnyOpening, host, List.getElem?_cons_zero, if_pos ok,
      via_bind, via_map, via_sample, via_pure, lift_via, offer, G, fixed_bind, fixed_map, fixed_call, fixed_sample, fixed_pure,
      PMF.pure_bind, PMF.bind_bind, PMF.mem_support_bind_iff, onOk] at hr
    obtain ⟨s, -, op, -, hr⟩ := hr
    have len : ∀ {α : Type} (x y : α), ([x, y].length = P.T) = True := fun _ _ => eq_true hT.symm
    have tm : (noTerms.notBefore ≤ noTerms.notAfter ∧ noTerms.notAfter ≤ (pairOf k.1 k').last ∧ noTerms.free.length ≤ 255) = True :=
      eq_true ⟨le_rfl, le_rfl, Nat.zero_le _⟩
    have pl : List.idxOf 1 [1, 2] = 0 := rfl
    simp only [onRun, update_self, update_idem, List.not_mem_nil, if_false, «open», finish, Option.isSome_none, Bool.false_eq_true,
      set, len, tm, Run.place, pl, List.getElem?_cons_zero, List.getD_cons_zero, cond_true, cond_false, ne_eq, not_true, and_self,
      serve_seq, serve_call, serve_pure, hostAnyDigest, hostAnyOpening, host, via_bind, via_map, via_pure, lift_via, G, fixed_bind,
      fixed_map, fixed_call, fixed_pure, PMF.pure_bind, PMF.bind_bind, PMF.mem_support_pure_iff, exists_eq_left, onOk,
      List.zip_cons_cons, List.zip_nil_right, List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, sub_self,
      Option.elim_some, PMF.mem_support_bind_iff] at hr
    obtain ⟨x, hx, hr⟩ := hr
    obtain ⟨σ, rfl, e⟩ := signed g hI k hk _ x hx
    exact ⟨σ, _, _, (PMF.mem_support_pure_iff ..).1 hr, e⟩
end Nilas.Witness
