import Potluck.Checks.Correct
import Potluck.Checks.Fail
/-! Signatures verify with probability close to 1, and the games can be won. -/
namespace Faest.Checks
open Prog hiding pure bind
open Ctx Group
variable {C : Ctx} {G : Group} {ε : Rat}

theorem dice_keyGen : Dice (fun kp => C.validKey kp.2 kp.1 = true) (C.keyGen (S := C.O)) :=
  Dice.of_all (fun _ _ _ => trivial) keyGen_valid

theorem same_valid {msg} {p : C.Key → PK C.P → Prog C.O (Option (Signature C.P))}
    (h : ∀ k pk, C.validKey pk k = true → Signs pk msg (p k pk)) :
    Same (do let (k, pk) ← C.keyGen; validIfSome C pk msg (← p k pk)) (pure true) := same_of_wp fun c => by
  simp only [bind_eq, pure_eq, wp_bind]
  refine dice_keyGen.wp_eq fun kp hk => ?_
  rw [wp_congr_on (g := fun _ => ind (true = true)) (h _ _ hk c), wp_const]; · rfl
  rintro ⟨_ | σ, c⟩ hr
  · rfl
  · exact wp_of_evalIn (hr σ rfl) _

/-- `p` gives an accepted signature except with probability `ε`. -/
def Works (ε : Rat) (pk : PK C.P) (msg : Bits) (p : Prog C.O (Option (Signature C.P))) : Prop :=
  Signs pk msg p ∧ wp p [] (fun r => ind (r.1 = none)) ≤ ε

theorem Works.le {pk : PK C.P} {msg p} (h : Works ε pk msg p) {F} (h0 : ∀ r, 0 ≤ F r)
    (h1 : ∀ σ c, evalIn c (C.verifyBits' pk msg σ.toBits) = some true → F (some σ, c) = 1) : 1 - ε ≤ wp p [] F := by
  have := wp_mono_on (h.1 []) (f := fun _ => 1) (g := fun r => ind (r.1 = none) + F r) (by
    rintro ⟨_ | σ, c⟩ hr
    · have := h0 (none, c); rw [ind_true rfl]; clear hr h1 h0; grind
    · rw [ind_false (by simp), h1 σ c (hr σ rfl), Rat.zero_add]; exact Rat.le_refl)
  rw [wp_const, wp_add] at this
  have := h.2
  clear h0 h1; grind

theorem Works.verify {pk : PK C.P} {msg p} (h : Works ε pk msg p) : 1 - ε ≤ wp p [] fun r =>
    wp (C.verifyBits' pk msg ((r.1.map Signature.toBits).getD [])) r.2 fun r' => ind (r'.1 = true) :=
  h.le (fun _ => wp_nonneg _ _ fun _ => ind_nonneg _) fun _ _ e => (wp_of_evalIn e _).trans (ind_true rfl)

theorem findKey_valid {pk : PK C.P} {k} (hk : C.validKey pk k = true) : C.validKey pk (C.findKey pk) = true := by
  have hex : ∃ k, C.validKey pk k = true := ⟨_, hk⟩
  unfold findKey; rw [dite_eq_left hex]; exact Classical.choose_spec hex

theorem isFresh_nil (strong msg σ) : C.isFresh strong [] msg σ = true := rfl

theorem protocol_works (hI : Interp G) {msg} (h : ∀ k pk, G.C.validKey pk k = true → Works ε pk msg (lateSign G.C k pk msg))
    (p : Plan G) (hp : p.Valid) : 1 - ε ≤ probROM (do
      let (k, pk) ← G.C.keyGen
      let σ ← thresholdSign G {} p k pk msg
      G.C.verifyBits' pk msg ((σ.map Signature.toBits).getD [])) := by
  have hu : p.Fresh {} := ⟨List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ _ => List.not_mem_nil⟩
  simp only [probROM_eq, bind_eq, wp_bind, wp_thresholdSign hI hp hu]
  exact dice_keyGen.le_wp fun kp hk => (h _ _ hk).verify

theorem pre_winnable {N} {p : PK C.P → Prog C.O (Option (Signature C.P))}
    (h : ∀ k pk, C.validKey pk k = true → Works ε pk [] (p pk))
    (hN : ∀ pk t, AtMost (S := C.O) (hasTag t) (p pk) N) (strong) :
    ∃ A, C.PreBounded A (fun _ => N) 0 0 ∧ 1 - ε ≤ probROM (C.preGame strong A) := by
  refine ⟨fun pk => ((p pk).lift fun q => ask (S := C.PreSig) (.ro q)).bind fun o =>
    .pure ([], (o.map Signature.toBits).getD []), fun pk => ⟨fun t => ?_, ?_, ?_⟩, ?_⟩
  · exact ((hN pk t).lift (S' := C.PreSig) (p' := PreQ.isRO t) fun q =>
      atMost_ask (S := C.PreSig) (p := PreQ.isRO t) (.ro q)).map _
  · exact (atMost_lift_zero (S' := C.PreSig) (fun q => atMost_ask (S := C.PreSig) (p := PreQ.isSign) (.ro q)) _).map _
  · exact (atMost_lift_zero (S' := C.PreSig) (fun q => atMost_ask (S := C.PreSig) (p := PreQ.isPre) (.ro q)) _).map _
  · have e (k pk) := simulate_lift_fwd (g := fun q => ask (S := C.PreSig) (.ro q)) (h := C.preOracles k pk)
      (s := {}) (fun _ => rfl) (p pk)
    simp only [preGame, probROM_eq, bind_eq, pure_eq, wp_bind, simulate_bind, e, simulate_pure, wp_pure,
      isFresh_nil, Bool.and_true]
    exact dice_keyGen.le_wp fun kp hk => (h _ _ hk).verify

/-- Before any session, one valid signature wins. -/
theorem verdict (cs : List G.Party) (strong b : Bool) (σ : Bits) :
    G.wins (G.singleUse { corrupt := cs }) strong { corrupt := cs } [] [σ] [b] = b := by
  simp [wins, timesSigned, singleUse, complete]

theorem group_winnable {N} {p : PK G.C.P → Prog G.C.O (Option (Signature G.C.P))}
    (h : ∀ k pk, G.C.validKey pk k = true → Works ε pk [] (p pk))
    (hN : ∀ pk t, AtMost (S := G.C.O) (hasTag t) (p pk) N) (strong) :
    ∃ A, G.Bounded A ⟨fun _ => N, 0, 0, 0, 0, 0⟩ ∧ 1 - ε ≤ probROM (G.game strong A) := by
  have z (pk) {P : G.Call → Bool} (hP : ∀ q, P (.ro q) = false) : AtMost (S := G.Api) P (locally G (p pk)) 0 :=
    atMost_lift_zero (S' := G.Api) (fun q => (atMost_ask (S := G.Api) (p := P) (.ro q)).mono (by simp [hP])) _
  refine ⟨fun pk => (locally G (p pk)).bind fun o => .pure ([], [(o.map Signature.toBits).getD []]),
    fun pk => ⟨fun t => ?_, (z pk fun _ => rfl).map _, (z pk fun _ => rfl).map _, (z pk fun _ => rfl).map _,
      (z pk fun _ => rfl).map _, (z pk fun _ => rfl).map _⟩, ?_⟩
  · exact ((hN pk t).lift (S' := G.Api) (p' := Call.isRO t) fun q =>
      atMost_ask (S := G.Api) (p := Call.isRO t) (.ro q)).map _
  · simp only [game, play, probROM_eq, bind_eq, pure_eq, wp_bind, simulate_bind, simulate_locally, simulate_pure,
      wp_pure, mapList, verdict]
    exact dice_keyGen.le_wp fun kp hk => (dice_deal _).le_wp fun _ _ => (noQ_keys _ _ _).le_wp fun _ _ => (h _ _ hk).verify

theorem corrupt_all (k pk share keys) (l cs : List G.Party) (hn : (l ++ cs).Nodup) (hl : l.length + cs.length ≤ G.f) :
    (mapList (β := Option G.Secrets) (fun i => ask (S := G.Api) (.corrupt i)) l).simulate
      (G.oracles k pk share keys) { corrupt := cs } =
      .pure (l.map fun i => some ⟨share i, Vector.ofFn (G.pairKey keys i), []⟩, { corrupt := l.reverse ++ cs }) := by
  induction l generalizing cs with
  | nil => rfl
  | cons i l ih =>
    have hi : ¬(i ∈ cs ∨ G.f ≤ cs.length) :=
      not_or.2 ⟨fun h => (List.nodup_cons.1 hn).1 (List.mem_append_right _ h), by simp at hl; omega⟩
    have := ih (i :: cs) (List.perm_middle.nodup_iff.2 hn) (by simp at hl ⊢; omega)
    simp only [mapList, simulate_bind, simulate_pure]
    rw [simulate_ask (S := G.Api)]
    simp only [oracles, ite_eq_right hi, pure_eq, pure_bind', this, List.filter_nil, List.map_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem thief_wins (hI : Interp G) (h : ∀ k pk, G.C.validKey pk k = true → Works ε pk [] (G.C.sign' k pk [] 0))
    (hf : G.t ≤ G.f) (strong) (v : Vector G.Party G.t) (hn : v.toList.Nodup) :
    1 - ε ≤ probROM (G.game strong (thief G v)) := by
  have e (k pk share keys) := corrupt_all (G := G) k pk share keys v.toList [] (by simpa using hn) (by simpa using hf)
  have e2 (g : G.Party → G.Secrets) (p : G.Slot) :
      (((v.toList.map fun i => some (g i)).getD p none).map (·.share)).getD default = (g v[p]).share := by simp
  simp only [game, play, thief, probROM_eq, bind_eq, pure_eq, wp_bind, simulate_bind, simulate_locally, simulate_pure,
    wp_pure, e, e2, mapList, verdict]
  refine dice_keyGen.le_wp fun kp hk => (dice_deal _).le_wp fun share ⟨ξ, r, hξ⟩ => (noQ_keys _ _ _).le_wp fun _ _ => ?_
  have : (G.interpolate v fun p => share v[p])[0].val = kp.1 := by rw [hξ, interpolate_eq hI _ _ hn]; rfl
  dsimp only
  rw [this]
  exact (h _ _ hk).verify

end Faest.Checks
