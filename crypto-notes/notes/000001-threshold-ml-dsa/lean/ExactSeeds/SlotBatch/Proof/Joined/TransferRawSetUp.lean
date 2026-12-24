import ExactSeeds.SlotBatch.Proof.Joined.TransferRawTables
/-! # The set-up: salts first, and then what the holders store and read -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
open Finset Classical Function
open Common hiding shown
open SeedEngine.Setup SeedEngine.Setup.Setting SeedEngine.Setup.Proof SeedEngine.Setup.Proof.Feed SeedEngine.Setup.Proof.Stored
  SeedEngine.Setup.Proof.Net SeedEngine.Setup.Witness.Serving SeedEngine.Setup.Witness.Gating SeedEngine.Setup.Witness.Passing
open SeedEngine.Setting (Has asks give engine Real.first)
open GyreHelped.Links (Key)
open GyreHelped.Links.Kem (Seeds seeds)
open SeedEngine.Keyed.Proof
open scoped ENNReal BigOperators

variable {P : Setting} (W : P.Wiring) (τ : P.Terms) (run : P.H → P.Id) (c₀ : W.κ.CT)
/-- The first round. -/
def starts : Prog (Wire W) Wire.Ans (P.H → Option P.Dg) := atHolders τ fun j => .ask (.start (run j) j τ) .ret
/-- The other rounds, on the salts `y`. -/
def rest (y : P.H → P.Dg) : Prog (Wire W) Wire.Ans Unit := do
  let cts ← atHolders τ fun j => .ask (.name (run j) y) .ret
  let sent ← atHolders τ fun j => .ask (.deal (run j) fun l => ((cts l).bind (·.2 j)).getD c₀) .ret
  let macs ← atHolders τ fun j => .ask (.echo (run j) fun U => (sent (P.maker τ U)).getD 0 j U) .ret
  let _ ← atHolders τ fun j => some <$> .ask (.finish (run j) fun l => (macs l).getD 0 j) .ret
  pure ()
def salted (v : P.H → Option P.Dg) : P.H → P.Dg := fun l => (v l).getD (Classical.arbitrary _)
theorem sending_eq : sending τ run c₀ = starts W τ run >>= fun v => rest W τ run c₀ (salted v) := rfl
variable (z : Seeds W.κ P.H P.Slot) (hash : P.Pairing Key → P.K)
/-- The honest parties of the set-up on fixed keys, links and answers of the hash. -/
abbrev net := Common.under (ev z hash) (layer (onBytes fun k => (z.keys k).1))
/-- The law of the salts and the state after the first round. -/
def firstRound : PMF ((P.H → Option P.Dg) × P.Kept Key × P.State P.K) :=
  lawWith (net W z hash) ((starts W τ run).via fun c => .ask (.inl c) .ret) (fun _ => none, blank P P.K)
theorem firstRound_eq (F' : P.K → P.Known) : firstRound { W with F := F' } τ run z hash = firstRound W τ run z hash := by
  let p : Prog (P.Id × P.H × P.Terms) (fun _ => Option P.Dg) (P.H → Option P.Dg) := atHolders τ fun j => .ask (run j, j, τ) .ret
  have e (W : P.Wiring) : ((starts W τ run).via fun c => .ask (.inl c) .ret : Network W _) =
      p.via fun x : P.Id × P.H × P.Terms => .ask (.inl (.start x.1 x.2.1 x.2.2)) .ret := by
    simp only [starts, p, atHolders, Stored.via_eachOf, via_ite, Marking.via_ask, via_pure]
  have one (W : P.Wiring) (z : Seeds W.κ P.H P.Slot) (m i τ u) : net W z hash (.inl (.start m i τ)) u =
      (fixed (fun _ => Classical.arbitrary _) (steps (.start m i τ) u.2)).map fun r => (r.1, u.1, r.2) := by
    have : ev z hash (.inl (.inl (.start m i τ))) u.2 = fixed (fun _ => Classical.arbitrary _) (steps (.start m i τ) u.2) := by
      rw [ev, underBytes, Net.fixed_via (g' := bytes W) fun _ => rfl]
      simp only [honest, steps]
      split
      · split <;> rfl
      · rfl
    show PMF.map _ (lawWith _ ((·, u.1) <$> Prog.ask _ .ret) _) = _
    rw [lawWith_map, lawWith_one, this, PMF.map_comp]; rfl
  rw [firstRound, firstRound, e, e, lawWith_via, lawWith_via]
  simp only [lawWith_one, one]

variable {W τ run z} (ok : P.Ok) (hon : ∀ j ∈ P.holders τ, j ∉ P.corrupt) (inj : Set.InjOn run (P.holders τ))
  (good : ∀ x : P.Slot, W.κ.decaps (z.keys x.host).2 (z.links x).1 = (z.links x).2)
include hon inj in
theorem firstRound_salted {r} (hr : r ∈ (firstRound W τ run z hash).support) : ∀ j ∈ P.holders τ, r.2.2 (run j) = .salted j τ (salted r.1 j) := by
  have pass {c : P.Call P.K} (u : P.Kept Key × P.State P.K) : Sure (ev z hash) ((·, u.1) <$> (onBytes fun k => (z.keys k).1).below c) u.2
      fun r s' => ∃ V, Move (bytes W) u.2 c r.1 s' V := Sure.map (ev_below c u.2)
  refine start_sure (g := bytes W) (h := net W z hash) (start := fun j => .ask (.inl (.start (run j) j τ)) .ret) Prod.snd hon inj
    (fun _ u => .under (pass u)) (s := (fun _ => none, blank P P.K)) rfl r ?_
  simpa only [firstRound, starts, atHolders, Stored.via_eachOf, via_ite, Marking.via_ask, via_pure] using hr
include ok hon inj good in
theorem rest_kept (y : P.H → P.Dg) {s₁ : P.Kept Key × P.State P.K} (k₁ : ∀ j ∈ P.holders τ, s₁.2 (run j) = .salted j τ (y j)) :
    Sure (net W z hash) ((rest W τ run c₀ y).via fun c => .ask (.inl c) .ret) s₁ fun _ u => ∀ j ∈ P.holders τ, u.2 (run j) =
      .stored (takenAt (bytes W) (naming τ y) (keyOf z hash τ run (P.hashName (naming τ y))) j) := fun r hr => by
  let ek := fun k => (z.keys k).1
  have still : Still (net W z hash) r.2 (atHolders τ fun j => .ask (.inr (.result (run j))) .ret)
      fun j => if j ∈ P.holders τ then shown W r.2.2 (.result (run j)) else none :=
    Still.eachOf fun j => by split_ifs; exacts [Still.ask (look_still z hash _ r.2 _) id, Still.pure _]
  suffices k : Sure (net W z hash) (do
      ((rest W τ run c₀ y).via fun c => .ask (.inl c) .ret : Network W Unit)
      atHolders τ fun j => .ask (.inr (.result (run j))) .ret) s₁ fun _ u => ∀ j ∈ P.holders τ, u.2 (run j) =
        .stored (takenAt (bytes W) (naming τ y) (keyOf z hash τ run (P.hashName (naming τ y))) j) from
    k (_, r.2) (mem_lawWith_seq.2 ⟨r, hr, by rw [still]; exact (PMF.mem_support_pure_iff _ _).2 rfl⟩)
  have shape : (do
      ((rest W τ run c₀ y).via fun c => .ask (.inl c) .ret : Network W Unit)
      atHolders τ fun j => .ask (.inr (.result (run j))) .ret : Network W _) = (do
      let cts ← atHolders τ fun j => .ask (.inl (.name (run j) y)) .ret
      let sent ← atHolders τ fun j => .ask (.inl (.deal (run j) fun l => ((cts l).bind (·.2 j)).getD c₀)) .ret
      relayEnd τ run sent (fun m x => .ask (.inl (.echo m x)) .ret) (fun m x => .ask (.inl (.finish m x)) .ret)
        fun m => .ask (.inr (.result m)) .ret) := by
    simp only [relayEnd, rest, atHolders, via_bind, via_pure, via_map, Stored.via_eachOf, via_ite, Marking.via_ask,
      LawfulMonad.bind_assoc, pure_bind]
  rw [shape]
  have pass {c : P.Call P.K} (u : P.Kept Key × P.State P.K) : Sure (ev z hash) ((·, u.1) <$> (onBytes ek).below c) u.2
      fun r s' => ∃ V, Move (bytes W) u.2 c r.1 s' V := Sure.map (ev_below c u.2)
  let n := P.hashName (naming τ y)
  refine (Sure.holders (view := fun j u => (u.1 (run j), u.2 (run j))) (Pre := fun j v => v.2 = .salted j τ (y j))
    (Post := fun j a v => a = some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.fst) ∧
      v = (some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.snd), .named j (naming τ y)))
    (fun j hj u e => .under (Sure.bind (ev_below _ _) fun a s' ⟨_, mv⟩ => ?name)) k₁).bind fun cts s₂ k₂ => ?_
  case name =>
    obtain ⟨rfl, rfl⟩ := move_of_name mv e
    refine (Sure.still (v := outOf z τ run j) (fun l s => ?_) _).bind fun out s' k => .pure ?_
    · unfold outOf
      by_cases a : l ∈ (P.holders τ).erase j
      · have b := hon l (mem_erase.1 a).2
        rw [if_pos a, dif_neg b, dif_pos ⟨a, b⟩]
        exact Sure.map ((ev_outer _ s).mono fun _ _ k => ⟨congrArg some k.1, k.2⟩)
      · rw [if_neg a, dif_neg fun c => a c.1]; exact .pure ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := k
      refine ⟨⟨rfl, by simp only [update_self]; rfl⟩, fun l hl ne => ?_⟩
      have : run l ≠ run j := fun c => ne (inj hl hj c)
      simp only [update_of_ne this]
  let links := keyOf z hash τ run n
  refine (Sure.holders (view := fun j u => (u.1 (run j), u.2 (run j)))
    (Pre := fun j v => v = (some (⟨j, τ, n⟩, fun l => (outOf z τ run j l).map Prod.snd), .named j (naming τ y)))
    (Post := fun j a v => a = some (padded (bytes W) (dealtAt (bytes W) (naming τ y) links j)) ∧
      v.2 = .dealt (dealtAt (bytes W) (naming τ y) links j))
    (fun j hj u e => .under ?deal) fun j hj => (k₂ j hj).2).bind fun sent s₃ k₃ => ?_
  case deal =>
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    simp only [layer, e₁]
    refine (Sure.still (v := links j) (fun l s => ?_) _).bind fun lk s' k => ?_
    · by_cases a : l ∈ (P.holders τ).erase j
      · obtain ⟨ne, hl⟩ := mem_erase.1 a
        have a' : j ∈ (P.holders τ).erase l := mem_erase.2 ⟨ne.symm, hj⟩
        have o : outOf z τ run j l = some (z.links (run j, ⟨l, hon l hl⟩)) := dif_pos ⟨a, hon l hl⟩
        have o' : outOf z τ run l j = some (z.links (run l, ⟨j, hon j hj⟩)) := dif_pos ⟨a', hon j hj⟩
        simp only [o, Option.map_some, (k₂ l hl).1, Option.bind_some, o', Option.getD_some]
        refine (ev_outer _ s).bind fun e' s' k => (ev_outer _ s').mono fun _ _ k' => ⟨k'.1.trans ?_, k'.2.trans k.2⟩
        have d : e' = (z.links (run l, ⟨j, hon j hj⟩)).2 := k.1.trans (good (run l, ⟨j, hon j hj⟩))
        simp only [links, keyOf, if_pos a, secret, o, o', Option.map_some, Option.getD_some, d]
      · have o : outOf z τ run j l = none := dif_neg fun c => a c.1
        simp only [o, Option.map_none]
        exact .pure ⟨(if_neg a).symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := k
      refine Sure.map ((ev_below _ _).mono fun a s' ⟨_, mv⟩ => ?_)
      obtain ⟨rfl, rfl⟩ := move_of_deal mv e₂
      refine ⟨⟨rfl, update_self ..⟩, fun l hl ne => ?_⟩
      have : run l ≠ run j := fun c => ne (inj hl hj c)
      simp only [update_of_ne this]
  exact (relayEnd_kept (x := naming τ y) Prod.snd ok (keyOf_twin z τ run n _) inj (fun _ _ u => .under (pass u))
    (fun _ _ u => .under (pass u)) (fun _ u => .under (pass u)) k₃).mono fun _ _ k => k.2

/-- The chance in the real world, over keys, links and answers of the hash. -/
theorem wired_eq (A : Network W Prop) : wired A = (mean (seeds W.κ (Slot.host (G := P))) fun z =>
    mean (tables fun _ : P.Pairing Key => P.K) fun hash => mean (lawWith (net W z hash) A (fun _ => none, blank P P.K))
      fun r => ind r.1).toReal := by
  rw [ahead, GyreHelped.Links.Kem.chance, Env.Pr, GyreHelped.Links.Kem.law_sample]
  refine congrArg _ (mean_congr _ fun z _ => ?_)
  rw [← mean_ind_true, Env.closed, Env.law_fixed, Net.fixed_via (g' := kemAns z) fun q => by cases q <;> rfl, client, aside,
    Net.fixed_map, mean_map, fixed_keeps]
  refine (ro_tables _ fun r : Prop => ind r).trans (mean_congr _ fun hash _ => ?_)
  rw [Net.fixed_via (g' := (Sum.rec (kemAns z) hash : (c : Outer W) → Outer.Ans c)) fun | .inl _ => rfl | .inr _ => rfl,
    Net.fixed_map, mean_map, Net.fixed_serve]
  exact mean_lawWith_serve (ev z _) _ _ _ _ fun r => ind r.1.1

variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} (T : Serves E K P) (F : P.Dg → K.Fn)
variable (τ run z) in
/-- The key of a pair. -/
def pairKey (n : P.Dg) (a : Sym2 E.H) : P.K :=
  if h : ∃ j j', j ≠ j' ∧ a = s(j, j') then keyOf z hash τ run n (T.same h.choose) (T.same h.choose_spec.choose) else 0
variable (W τ run z) in
/-- The key of a set, as its holders store it. -/
def setKey (y : P.H → P.Dg) (a : E.KeyName) : K.Key :=
  let at' (U : E.Sets ⊕ E.family) : K.Key := if h : ∃ j, Has j (setName U) then T.key (((takenAt (bytes W) (naming τ y)
    (keyOf z hash τ run (P.hashName (naming τ y))) (T.same h.choose)).result.keys (T.set U)).getD 0) else T.key 0
  match a with
  | .inl U => at' (.inl U)
  | .inr (.inr B) => if h : B ∈ E.family then at' (.inr ⟨B, h⟩) else T.key 0
  | .inr (.inl _) => T.key 0
include ok in
theorem value_eq (fit : T.fits τ) {y} {s : P.State P.K} (st : ∀ j ∈ P.holders τ, s (run j) =
      .stored (takenAt (bytes W) (naming τ y) (keyOf z hash τ run (P.hashName (naming τ y))) j)) (j₀ : E.H) (l : K.Label) (j : E.H)
    (a : Has j (K.keyOf l)) : value T F (shown W s) j (run (T.same j)) l = streamsOf T j₀ (P.hashName (naming τ y))
      (pairKey τ run z hash T (P.hashName (naming τ y))) (setKey W τ run z hash T y) F W.F l := by
  have mem (j) : T.same j ∈ P.holders τ := T.all τ fit ▸ mem_map_of_mem _ (mem_univ j)
  have c : ∃ j, Has j (K.keyOf l) := ⟨j, a⟩
  unfold streamsOf merge Paired
  by_cases p : ∃ b, K.keyOf l = .inr (.inl b)
  · rw [if_pos p]
    obtain ⟨b, hb⟩ := p
    rw [hb] at a
    obtain ⟨j', rfl⟩ : ∃ j', b = s(j, j') := Sym2.mem_iff_exists.1 a.1
    have ne : j ≠ j' := fun e => a.2 (Sym2.mk_isDiag_iff.2 e)
    have ex : ∃ i i', i ≠ i' ∧ s(j, j') = s(i, i') := ⟨j, j', ne, rfl⟩
    have key : pairKey τ run z hash T (P.hashName (naming τ y)) s(j, j') =
        keyOf z hash τ run (P.hashName (naming τ y)) (T.same j) (T.same j') := by
      rw [pairKey, dif_pos ex]
      obtain ⟨e, e'⟩ | ⟨e, e'⟩ := Sym2.eq_iff.1 ex.choose_spec.choose_spec.2
      · rw [← e', ← e]
      · rw [← e, ← e']
        exact keyOf_symm (hash := hash) z τ run _ (mem j') (mem j) (T.same.injective.ne ne.symm)
    have v (a : Sym2 E.H) (e : a = s(j, j')) : T.answer l (W.F (pairKey τ run z hash T (P.hashName (naming τ y)) a)
        (P.hashName (naming τ y), a.map T.same, .inr (T.label l))) = T.answer l (W.F (keyOf z hash τ run (P.hashName (naming τ y))
          (T.same j) (T.same j')) (P.hashName (naming τ y), s(T.same j, T.same j'), .inr (T.label l))) := by
      subst e; rw [key]; rfl
    refine Eq.trans ?_ (v (pairOf j₀ l) (by simp only [pairOf, hb])).symm
    unfold value
    rw [hb]
    dsimp only
    rw [peer_mk]
    simp only [shown, st _ (mem _)]
    rw [if_pos (show T.same j' ∈ Live.peers _ from mem_erase.2 ⟨(T.same.injective.ne ne).symm, mem j'⟩)]
    rfl
  · rw [if_neg p, stored_agree hash T F ok fit st l j c.choose a c.choose_spec]
    beta_reduce
    unfold value setKey
    generalize K.keyOf l = b at a c p ⊢
    rcases b with U | b | U
    · simp only [shown, st _ (mem _), Option.elim]
      rw [dif_pos (show ∃ j, Has j (setName (.inl U)) from c)]
      rfl
    · exact absurd ⟨b, rfl⟩ p
    · have u : U ∈ E.family := a.2
      simp only [dif_pos u, shown, st _ (mem _), Option.elim]
      rw [dif_pos (show ∃ j, Has j (setName (.inr ⟨U, u⟩)) from c)]
      rfl
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Raw
