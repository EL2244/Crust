import Seed.Statement.LazyPhaseKem
import Seed.Proof.LazyPhase
import Seed.Proof.LazyCapsules
/-! # The phase's reduction to IND-CCA security is local -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.Ph
open Classical Common Function Finset Seed.Phase Seed.Phase.Real
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn]
  {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f} (kem : Kem Sd Cn EK DK Ct K) (c : Link F f) (ek : EK)
  (y : Ct × K)

abbrev All (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Sd Cn : Type) :=
  Secrets F Bs Sd Cn EK f × Oracles w.toCore
theorem c_seed (n i) : Knows (kemCells Sd Cn w) 1 fun d => d.1.1 n i := (((knows_one Bs).row i).row n).fst.fst
theorem c_key (a) : Knows (kemCells Sd Cn w) 1 fun d => d.1.2.1 a := ((knows_one Sd).row a).fst.snd.fst
theorem c_coins (a) : Knows (kemCells Sd Cn w) 1 fun d => d.1.2.2 a := ((knows_one Cn).row a).snd.snd.fst
theorem c_values (r i s) : Knows (kemCells Sd Cn w) 1 fun d => d.2.1.1 r i s :=
  ((((knows_one (I → F)).row s).row i).row r).fst.fst.snd
theorem c_blind (r i s) : Knows (kemCells Sd Cn w) 1 fun d => d.2.1.2 r i s :=
  ((((knows_one (Fin k → F)).row s).row i).row r).snd.fst.snd
theorem c_stream (r b i j u) : Knows (kemCells Sd Cn w) 1 fun d => d.2.2.1 r b i j u :=
  ((((((knows_one (Point F w.τ)).row u).row j).row i).row b).row r).fst.snd.snd
theorem c_weigh (r b i u) : Knows (kemCells Sd Cn w) 1 fun d => d.2.2.2 r b i u :=
  (((((knows_one G).row u).row i).row b).row r).snd.snd.snd

variable (dec : Ct → K)
def tabs (d : All w Sd Cn) : Tables F w.τ :=
  ⟨fun n i s => (n, i, s), fun r i s j => (r, i, s, j), d.2.1.1, d.2.1.2, d.2.2.1, d.2.2.2⟩
theorem fedK : Fed (τ := w.τ) (kemCells Sd Cn w) (fun d => planted kem d.1 c ek y dec) tabs where
  pair n i s := ((c_seed n c.2.2).pair (c_key (n, i, s))).map fun u =>
    (if n.1 = c.1 ∧ (i, s) = (c.2.2, u.1) then ek else (kem.keygen u.2).1, (n, i, s))
  encaps e r i s j := ((c_seed r.1 c.2.1).pair (c_coins (r, i, s, j))).map fun u =>
    if r.1.1 = c.1 ∧ (i, s, j) = (c.2.1, u.1, c.2.2) ∧ e = ek then y else kem.encaps e u.2
  decaps a t := ((c_seed a.1 c.2.2).pair (c_key a)).map fun u =>
    if a.1.1 = c.1 ∧ a.2 = (c.2.2, u.1) then (if t = y.1 then y.2 else dec t) else kem.decaps (kem.keygen u.2).2 t
  values r i s := (c_values r i s).mono one_le_two
  blind r i s := (c_blind r i s).mono one_le_two
  stream r b i j u := (c_stream r b i j u).mono one_le_two
  weigh r b i u := (c_weigh r b i u).mono one_le_two

/-- The host on the draws d, and one on fixed draws for all that reads no cell. -/
abbrev hostOn (d : All w Sd Cn) : Host F w.τ := host w d.1.1 (planted kem d.1 c ek y dec) d.2
variable (σ : Scene F w.τ) (j : F) (x : Inbox F w.τ)
theorem catchUp_k {τ : Types} (q : Plan F τ) (κ m x) : catchUp (withK q κ) m x = catchUp q m x := rfl
theorem view_k {τ : Types} (q : Plan F τ) (κ m x) : view (withK q κ) m x = view q m x := rfl
theorem seedsIn_k {τ : Types} (q : Plan F τ) (κ m x) : seedsIn (withK q κ) m x = seedsIn q m x := rfl
theorem jammed_iff (d d₀ : All w Sd Cn) : (hostOn kem c ek y dec d).Jammed σ j x ↔
    let g := hostOn kem c ek y dec d₀; let m := σ.mem j; let n := catchUp g.plan m (g.filtered σ x)
    let sd := seedsIn g.plan m (g.heard σ j x)
    m.last = some .reveal ∧ ∃ i i', ∃ s ∈ sd i, ∃ s' ∈ sd i',
      let p := (planted kem d.1 c ek y dec).keygen (nameOf g.plan m, i', s')
      let e := (planted kem d.1 c ek y dec).encaps p.1 (runOf g.plan n, i, s, i')
      (frameOf g.plan n).joins i = some ((planted kem d.1 c ek y dec).keygen (nameOf g.plan m, i, s)).1 ∧
        (frameOf g.plan n).joins i' = some p.1 ∧ i ≠ i' ∧ (planted kem d.1 c ek y dec).decaps p.2 e.1 ≠ e.2 := by
  have e1 : (hostOn kem c ek y dec d).plan = withK (hostOn kem c ek y dec d₀).plan (planted kem d.1 c ek y dec) := rfl
  have e2 : (hostOn kem c ek y dec d).filtered σ x = (hostOn kem c ek y dec d₀).filtered σ x := rfl
  unfold Host.Jammed Host.heard
  dsimp only
  rw [e2]
  conv_lhs => rw [e1, catchUp_k, view_k, seedsIn_k]
  generalize catchUp (hostOn kem c ek y dec d₀).plan (σ.mem j) _ = n
  generalize seedsIn (hostOn kem c ek y dec d₀).plan (σ.mem j) _ = sd
  rfl
theorem k_hostOut : Knows (kemCells Sd Cn w) (1 + 102 * (wide F * wide F))
    fun d => (hostOn kem c ek y dec d).out σ j x := by
  let g := hostOn (w := w) kem c ek y dec (Classical.arbitrary _)
  have e : ∀ d, (hostOn kem c ek y dec d).out σ j x = if j ∈ w.base.committee \ w.first ∧ j ∉ σ.corrupt ∧
      (j ∉ σ.wiped ∨ (σ.mem j).last = some .gatherKeys) then Phase.round (withK g.plan (planted kem d.1 c ek y dec))
        (tabs d) { g.env j with seed := fun _ => d.1.1 (nameOf g.plan (σ.mem j)) j } (σ.mem j) (g.filtered σ x)
      else none := fun d => ite_congr rfl (fun _ => round_seed ..) fun _ => rfl
  simp only [e]
  refine knows_ite _ ?_ (knows_const _)
  exact (c_seed (nameOf g.plan (σ.mem j)) j).bind (f := fun s d => Phase.round
    (withK g.plan (planted kem d.1 c ek y dec)) (tabs d) { g.env j with seed := fun _ => s } (σ.mem j) (g.filtered σ x))
      fun s => k_round (fedK kem c ek y dec) g.plan _ _ _
theorem k_jammed : Knows (kemCells Sd Cn w) (8 * (wide F * wide F))
    fun d => (hostOn kem c ek y dec d).Jammed σ j x := by
  let g := hostOn (w := w) kem c ek y dec (Classical.arbitrary _)
  let m := σ.mem j
  let n := catchUp g.plan m (g.filtered σ x)
  let sd := seedsIn g.plan m (g.heard σ j x)
  have fed := fedK (w := w) kem c ek y dec
  simp only [jammed_iff (d₀ := Classical.arbitrary _)]
  refine (allFF (c := 8) (g := fun (d : All w Sd Cn) i i' => ∃ s ∈ sd i, ∃ s' ∈ sd i',
    let p := (planted kem d.1 c ek y dec).keygen (nameOf g.plan m, i', s')
    let e := (planted kem d.1 c ek y dec).encaps p.1 (runOf g.plan n, i, s, i')
    (frameOf g.plan n).joins i = some ((planted kem d.1 c ek y dec).keygen (nameOf g.plan m, i, s)).1 ∧
      (frameOf g.plan n).joins i' = some p.1 ∧ i ≠ i' ∧ (planted kem d.1 c ek y dec).decaps p.2 e.1 ≠ e.2)
      fun i => allF fun i' => ?_).map fun E => m.last = some .reveal ∧ ∃ i i', E i i'
  rcases sd i with _ | s
  · exact (knows_const ()).of_fixes fun _ _ _ => by simp
  rcases sd i' with _ | s'
  · exact (knows_const ()).of_fixes fun _ _ _ => by simp
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
  exact ((fed.pair (nameOf g.plan m) i s).pair <| (fed.pair (nameOf g.plan m) i' s').bind (b := 4) (f := fun p d =>
      let e := (planted kem d.1 c ek y dec).encaps p.1 (runOf g.plan n, i, s, i')
      (frameOf g.plan n).joins i' = some p.1 ∧ i ≠ i' ∧ (planted kem d.1 c ek y dec).decaps p.2 e.1 ≠ e.2) fun p =>
    (fed.encaps p.1 (runOf g.plan n) i s i').bind (f := fun e d =>
      (frameOf g.plan n).joins i' = some p.1 ∧ i ≠ i' ∧ (planted kem d.1 c ek y dec).decaps p.2 e.1 ≠ e.2) fun e =>
        (fed.decaps p.2 e.1).map fun u => (frameOf g.plan n).joins i' = some p.1 ∧ i ≠ i' ∧ u ≠ e.2).map
    fun u => (frameOf g.plan n).joins i = some u.1.1 ∧ u.2
def isRound (u : KCall w.toCore) : Bool := u matches .act (.round ..)
theorem k_serveK (u : KCall w.toCore) : Knows (kemCells Sd Cn w) (cost isRound (111 * (wide F * wide F)) 2 u)
    fun d => serveK d.1 (planted kem d.1 c ek y dec) d.2 u σ := by
  have := one_le (F := F)
  have : wide F ≤ wide F * wide F := Nat.le_mul_self _
  rcases u with a | a | ⟨r, b, i, j, u⟩ | ⟨r, b, i, u⟩
  · cases a with
    | round j x =>
      refine (((k_hostOut kem c ek y dec σ j x).pair (k_jammed kem c ek y dec σ j x)).of_fixes fun d d' e => ?_).mono
        (show _ ≤ 111 * (wide F * wide F) by omega)
      rw [Prod.mk.injEq] at e
      unfold serveK Host.reply Host.step
      dsimp only
      rw [e.1, e.2]
      rfl
    | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
  · cases a with
    | dealt r i s => exact ((c_values r i s).pair (c_blind r i s)).map (·, σ)
    | keySeed a => exact ((c_key a).map (·, σ)).mono one_le_two
    | coins a => exact ((c_coins a).map (·, σ)).mono one_le_two
    | seed n i =>
      refine ((c_seed (w := w) n i).of_fixes fun d d' e => ?_).mono one_le_two
      simp only [serveK, Peek.answer, Host.Read, host, envOf, e]
    | secret => exact (knows_const ()).of_fixes fun _ _ _ => rfl
  · exact ((c_stream r b i j u).map (·, σ)).mono one_le_two
  · exact ((c_weigh r b i u).map (·, σ)).mono one_le_two

theorem asks (u : KCall w.toCore) (A : Ct → Bool) : Brief (#w.base.committee * (isRound u).toNat)
    ((u.ciphertexts.filter A).mapM fun t => (fun κ => (t, κ)) <$> (call t : Prog Ct (fun _ => K) K)) := by
  have l : (u.ciphertexts.filter A).length ≤ #w.base.committee * (isRound u).toNat := by
    refine (List.length_filter_le _ _).trans ?_
    rcases u with a | _ | _ | _
    · cases a with
      | round j x => exact (List.length_filterMap_le _ _).trans (by simp [isRound])
      | _ => exact Nat.zero_le _
    all_goals exact Nat.zero_le _
  refine Brief.mono ?_ l
  induction u.ciphertexts.filter A with
  | nil => exact brief_pure _
  | cons i l ih =>
    simp only [List.mapM_cons]
    exact Brief.mono (brief_bind (brief_ask (a := 1) i _) fun b => brief_bind (b := 0) ih fun bs => brief_pure (b :: bs))
      (by simp [Nat.add_comm])
theorem phaseKem : PhaseLazy w kem := fun α c ek y => by
  refine ⟨local_of ⟨Scene F w.τ × Bool, fun _ => pure (.start w.first, false), _, fun _ o => pure o.2.2, fun _ => True,
    fun 𝒜 => rfl, ⟨(.start w.first, false), trivial⟩, fun _ => trivial, fun _ _ _ _ => leaves_true _, reads_pure _,
    fun u st _ => ?_, fun _ => reads_pure _⟩, fun 𝒜 n hn => Prog.Calls.sample_bind fun d => Prog.Calls.bind_le
      (Prog.Calls.serve (k := #w.base.committee) (fun u st => ?_) hn _) (fun _ => Prog.Calls.pure _ 0) le_rfl⟩
  · refine Reads.mono (Reads.mapKnows (reads_const (asks u _)) fun ks => (k_serveK kem c ek y _ st.1 u).map fun r =>
      (r.1, r.2, st.2 || Decidable.decide (¬ c.Open st.1 ∧ u.key = some y.2))) ?_
    have : #w.base.committee ≤ wide F * wide F :=
      ((card_le_univ _).trans (Nat.le_succ _)).trans (Nat.le_mul_self (wide F))
    have e : (Fintype.card F + 1) ^ 2 = wide F * wide F := sq _
    rw [e]
    rcases u with a | _ | _ | _
    · cases a <;> simp [cost, isRound]
      omega
    all_goals simp [cost, isRound]
  · refine Prog.Calls.map ((asks u _).2.mono (le_of_eq ?_))
    rcases u with a | _ | _ | _
    · cases a <;> rfl
    all_goals rfl
end Seed.Lz.Ph
