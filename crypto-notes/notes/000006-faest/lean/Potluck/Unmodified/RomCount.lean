import Potluck.Spec.UnmodifiedROM
import Potluck.Unmodified.Main
import Potluck.Compose
import Faest.Proof.SanityWin
import Faest.Proof.Padm
/-! Query counts, the step to the random oracle, and the numbers for direct signing. -/
namespace Faest.Unmodified
open Prog hiding pure bind
open Ctx
variable {C : Ctx} {G : Group} {α β : Type}

/-! ## Counts -/

theorem atMost_lift₂ {S S' : Sig} {p' : S'.Q → Bool} {g : (q : S.Q) → Prog S' (S.R q)} {p₁ p₂ : S.Q → Bool} {c n₁ n₂ : Nat}
    (hg : ∀ q, AtMost p' (g q) ((if p₁ q then 1 else 0) + (if p₂ q then c else 0)))
    {a : Prog S α} (h₁ : AtMost p₁ a n₁) (h₂ : AtMost p₂ a n₂) : AtMost p' (a.lift g) (n₁ + c * n₂) := by
  induction a generalizing n₁ n₂ with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i)
  | query q k ih =>
    rw [lift_query]
    rw [atMost_query] at h₁ h₂
    refine ((hg q).bind fun r => ih r (h₁.2 r) (h₂.2 r)).mono ?_
    have a := h₁.1; have b := h₂.1
    cases n₂ <;> by_cases e₁ : p₁ q <;> by_cases e₂ : p₂ q <;> simp [e₁, e₂, Nat.mul_succ] at a b ⊢ <;> omega

theorem atMost_of_imp {S : Sig} {p p' : S.Q → Bool} (h : ∀ q, p' q → p q) {a : Prog S α} {n} (ha : a.AtMost p n) :
    a.AtMost p' n := by
  rw [← lift_id a]
  refine AtMost.lift (fun q => (atMost_ask q).mono ?_) ha
  have := h q
  cases e : p' q <;> simp_all

theorem atMost_random {S : Sig} {p : S.Q → Bool} {m n} : AtMost p (GF.random (m := m) (S := S)) n := (atMost_bits _ _).map _

theorem atMost_deal {S : Sig} {p : S.Q → Bool} (x) : AtMost p (G.deal (S := S) x) 0 := by
  unfold Group.deal
  simp only [bind_eq, pure_eq]
  exact AtMost.bind0 atMost_random fun _ =>
    ((atMost_vec (n := 0) ((atMost_vec (n := 0) atMost_random _).mono (by omega)) _).mono (by omega)).map _

theorem atMost_agreed (corrupt : List G.Party) (t pk Q msgs) :
    AtMost (S := G.C.O) (hasTag t) (agreed pk Q (said corrupt Q msgs)) ((G.t + 1) * tg .H20 t) := by
  have l : (said corrupt Q msgs).length ≤ G.t := by
    rw [said, List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  unfold agreed Ctx.digest
  simp only [bind_eq, pure_eq]
  refine ((atMost_hash ..).bind fun _ => (atMost_mapList fun _ _ => atMost_hash ..).map _).mono ?_
  rw [Nat.succ_mul, Nat.add_comm]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ l) _

theorem atMost_replay (t pk mu o) : AtMost (S := C.O) (hasTag t) (replay C pk mu o)
    (tg .H4 t + (tg .H0 t + (C.costRec t + (tg .H21 t + tg .H22 t)))) := by
  cases o
  · trivial
  simp only [replay, recompute, bind_eq, pure_eq, bind_assoc', pure_bind']
  exact (atMost_hash ..).bind fun _ => (atMost_uhash _).bind fun _ => (atMost_reconstruct ..).bind fun _ =>
    (atMost_hash ..).bind fun _ => (atMost_hash ..).map _

def simRO (t : Tag) : SimQ → Bool | .ro q => q.tag = t | .sign .. => false

theorem inSim_count {t} {p : Prog C.O α} {n} (h : AtMost (S := C.O) (hasTag t) p n) : (inSim C p).AtMost (simRO t) n :=
  AtMost.lift (S := C.O) (fun q => atMost_ask (S := SimSig C) (p := simRO t) (.ro q)) h

variable (corrupt : List G.Party) {A : Forger G} {Q qs : Nat}

theorem simulated_ro (h1 : G.C.P.tau + 1 ≤ 704) (h2 : G.C.P.nmult ≤ 704) (hA : Bounded A Q qs) (t pk) :
    (simulated corrupt A pk).AtMost (simRO t) (Q + (G.t + 704) * qs) := by
  simp only [simulated, bind_eq]
  refine AtMost.bind0 (inSim_count (atMost_deal _)) fun a =>
    atMost_lift₂ (p₁ := Call.isRO t) (p₂ := Call.isRunOrSign) (fun q => ?_) ((hA _ _).1 t) (hA _ _).2
  cases q with
  | ro q => exact atMost_ask (S := SimSig G.C) (p := simRO t) (.ro q)
  | sign m => exact (atMost_ask (S := SimSig G.C) (p := simRO t) (.sign false m)).mono (Nat.zero_le _)
  | run Q m x =>
    simp only [simulator, bind_eq, pure_eq]
    refine ((inSim_count (atMost_agreed corrupt t pk Q m)).bind
      (m := tg .H4 t + (tg .H0 t + (G.C.costRec t + (tg .H21 t + tg .H22 t)))) fun mu => ?_).mono ?_
    · split
      · trivial
      split
      · exact AtMost.bind0 (atMost_ask (S := SimSig G.C) (p := simRO t) (.sign true _)) fun _ => inSim_count (atMost_replay ..)
      · exact inSim_count (AtMost.bind0 atMost_random fun _ => (atMost_bits _ _).map _)
    · cases t <;> simp [tg, costRec, Call.isRO, Call.isRunOrSign] <;> omega

theorem relabel_count {p : AdvQ C → Bool} {p' : SimQ → Bool} (h1 : ∀ q, p (.ro q) = p' (.ro q))
    (h2 : ∀ b m r, p (.sign m r) = p' (.sign b m)) (pk) {P : Prog (SimSig C) α} {n} (h : P.AtMost p' n) (s) :
    (P.simulate (relabel C pk) s).AtMost p n := by
  refine (atMost_simulate₂ (c₁ := 1) (c₂ := 0) (fun q l => ?_) h (atMost_false P 0) s).mono (by omega)
  cases q with
  | ro q => rw [← h1]; exact (atMost_ask (S := C.AdvSig) (p := p) (.ro q)).map _
  | sign b m =>
    have last (r) := h2 b m r ▸ atMost_ask (S := C.AdvSig) (p := p) (.sign m r)
    cases b
    · exact fun i => (last _).map _
    · exact (last _).map _

theorem conclude_count {p : AdvQ C → Bool} {n} (pk)
    (h : ∀ k msg, ((C.sign k pk msg 0).lift (S := C.O) fun q => ask (S := C.AdvSig) (.ro q)).AtMost p n) (out s) :
    (conclude C pk out s).AtMost p n := by
  unfold conclude
  split
  · trivial
  · exact (h _ _).map _

theorem rom_bounded (h1 : G.C.P.tau + 1 ≤ 704) (h2 : G.C.P.nmult ≤ 704) (hA : Bounded A Q qs) :
    G.C.Bounded (romReduction corrupt A) (fun _ => romQueries G.t Q qs) qs := fun pk => by
  simp only [romReduction, bind_eq, romQueries]
  refine ⟨fun t => (relabel_count (p' := simRO t) (fun _ => rfl) (fun _ _ _ => rfl) pk (simulated_ro corrupt h1 h2 hA t pk) _).bind
      fun _ => conclude_count pk (fun k msg => ?_) _ _,
    AtMost.bind (m := 0) (relabel_count (p' := counted true) (fun _ => rfl) (fun b _ _ => by cases b <;> rfl) pk
      (simulated_count corrupt true (fun _ => rfl) (fun _ _ _ => rfl) (fun pk x => (hA pk x).2) pk) _)
      fun _ => conclude_count pk (fun k msg => ?_) _ _⟩
  · refine ((atMost_sign t k pk msg 0).lift (S' := G.C.AdvSig) (p' := G.C.isRO t) fun q =>
      atMost_ask (S := G.C.AdvSig) (p := G.C.isRO t) (.ro q)).mono ?_
    cases t <;> simp only [signCost] <;> omega
  · exact atMost_lift_zero (fun q => atMost_ask (S := G.C.AdvSig) (p := G.C.isSign) (.ro q)) _

theorem grind_quiet (ch2 : C.Ch2) (a fuel ctr) : AtMost (S := C.O) (hasTag .H20) (C.grind ch2 a fuel ctr) 0 := by
  induction fuel generalizing ctr with
  | zero => trivial
  | succ fuel ih =>
    rw [grind]
    refine AtMost.bind0 (atMost_hash ..) fun _ => ?_
    split
    · trivial
    · exact ih _

theorem signWith_quiet (k pk mu t) : AtMost (S := C.O) (hasTag .H20) (signWith C k pk mu t) 0 := by
  unfold signWith
  generalize 2 ^ 32 = fuel
  simp only [bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_hash ..) fun _ => AtMost.bind0 (atMost_uhash _) fun _ => AtMost.bind0 (atMost_hashComs _) fun _ =>
    AtMost.bind0 ?_ fun _ => AtMost.bind0 (atMost_hash ..) fun _ => AtMost.bind0 (atMost_hash ..) fun _ => (grind_quiet ..).map _
  exact atMost_mapList (n := 0) fun _ _ => AtMost.bind0 (atMost_hash ..) fun _ => (atMost_hash ..).map _

theorem play_count (hA : Bounded A Q qs) : AtMost (S := G.C.O) (hasTag .H20) (play corrupt A) (Q + (G.t + 1) * qs) := by
  simp only [play, bind_eq, pure_eq]
  refine AtMost.bind0 (atMost_keyGen _ _) fun kp => AtMost.bind0 (atMost_deal _) fun a => AtMost.map ?_ _
  refine (atMost_simulate₂ (c₁ := 1) (c₂ := G.t + 1) (fun q s => ?_) ((hA _ _).1 .H20) (hA _ _).2 _).mono (by omega)
  cases q with
  | ro q => exact (atMost_ask (S := G.C.O) (p := hasTag .H20) q).map _
  | sign m =>
    simp only [oracles, signBits, pickRho, bind_eq, pure_eq, Bool.false_eq_true, ite_false]
    exact ((AtMost.bind0 (atMost_bits _ _) fun _ => (atMost_sign .H20 ..).map _).map _).mono
      (by simp [signCost, Call.isRO, Call.isRunOrSign])
  | run Q m x =>
    simp only [oracles, bind_eq, pure_eq]
    refine ((atMost_agreed corrupt .H20 kp.2 Q m).bind (m := 0) fun mu => ?_).mono (by simp [tg, Call.isRO, Call.isRunOrSign])
    split
    · trivial
    refine AtMost.map ?_ _
    simp only [box, bind_eq, pure_eq]
    refine AtMost.bind0 atMost_random fun _ => ?_
    split
    · exact (atMost_bits _ _).map _
    · exact AtMost.bind0 (atMost_bits _ _) fun _ => (signWith_quiet _ _ _ _).map _

theorem collision_rom (hA : Bounded A Q qs) : probROM (G.C.collisionGame (collisionFinder corrupt A)) ≤
    (Q + (G.t + 1) * qs + 2 : Nat) ^ 2 / 2 ^ (2 * G.C.P.lam) := by
  rw [Rat.pow_succ, Rat.pow_one]
  exact Compose.collision_le G.C ((play_count corrupt hA).map _)

/-! ## From a fixed hash to the random oracle -/

open Transfer in
theorem probROM_le₃ {m : Nat} {p p₁ p₂ p₃ : Prog (RO m) Bool} {ε : Rat}
    (h : ∀ H, probWith H p ≤ probWith H p₁ + probWith H p₂ + probWith H p₃ + ε) :
    probROM p ≤ probROM p₁ + probROM p₂ + probROM p₃ + ε := by
  let f : Bool → Rat := fun b => ind (b = true)
  suffices ∀ (l : List Query) (c : Cache m),
      (∀ q ∈ queries p ++ queries p₁ ++ queries p₂ ++ queries p₃, q ∈ l ∨ (c.lookup q).isSome) →
      wp p c (fun r => f r.1) ≤ wp p₁ c (fun r => f r.1) + wp p₂ c (fun r => f r.1) + wp p₃ c (fun r => f r.1) + ε by
    simp only [probROM_eq]; exact this _ [] fun q hq => .inl hq
  intro l
  induction l with
  | nil =>
    intro c hc
    rw [wp_full p f (by grind), wp_full p₁ f (by grind), wp_full p₂ f (by grind), wp_full p₃ f (by grind)]
    simpa only [probWith, prob_eq] using h fun q => (c.lookup q).getD 0
  | cons x l ih =>
    intro c hc
    cases hx : c.lookup x with
    | some a => exact ih c (by grind)
    | none =>
      rw [wp_early p f hx, wp_early p₁ f hx, wp_early p₂ f hx, wp_early p₃ f hx, ← avg_add, ← avg_add,
        ← avg_const (α := BitVec m) ε, ← avg_add]
      refine avg_mono fun b => ih _ fun q hq => ?_
      by_cases e : q = x
      · subst e; simp
      · rw [lookup_cons_ne e]; grind

theorem direct_rom (hC : G.C.OK) (hc : corrupt.length < G.t) (hn : G.n < 2 ^ G.C.P.lam) (strong) (hA : Bounded A Q qs) :
    probROM (game corrupt strong A) ≤ probROM ((experiment corrupt strong A).lift (world G.C false))
      + probROM (G.C.collisionGame (collisionFinder corrupt A)) + probROM (getsStuck corrupt A)
      + 3 * (qs : Rat) / 2 ^ G.C.P.lam :=
  probROM_le₃ fun H => direct H corrupt hC hc hn strong A qs fun pk x =>
    atMost_of_imp (fun q h => by cases q <;> first | rfl | cases h) (hA pk x).2

/-! ## The closed bound -/

theorem directNumbers : DirectNumbers := fun s T b t ht => by
  have mono (Q : Nat) : eps (faest s T b) (romQueries t Q (2 ^ 64)) (2 ^ 64) + epsDirect (faest s T b) t Q (2 ^ 64) ≤
      eps (faest s T b) (romQueries (2 ^ 10) Q (2 ^ 64)) (2 ^ 64) + epsDirect (faest s T b) (2 ^ 10) Q (2 ^ 64) := by
    have two (e : Nat) : (0 : Rat) ≤ 2 ^ e := Rat.pow_nonneg (by decide)
    unfold eps epsDirect romQueries
    refine Closed.add (div_le_div_right' (two _) (Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.2 (by omega)) ?_))
      (Closed.add (Closed.add (div_le_div_right' (two _) (pow_le_pow_of_le Closed.nn (Rat.natCast_le_natCast.2 (by omega)) 2))
        Rat.le_refl) Rat.le_refl)
    split <;> decide
  refine ⟨Rat.le_trans (mono _) ?_, Rat.le_trans (mono _) ?_, Rat.le_trans (mono _) ?_⟩ <;>
    simp only [eps, epsDirect, show (faest s T b).P = s.params from rfl] <;> clear mono T <;> cases s <;> decide +kernel

theorem add_up {g e c s k a b x y z : Rat} (h : g ≤ e + c + s + k) (he : e ≤ a + x) (ha : a ≤ b) (hc : c ≤ y)
    (hs : s ≤ 1 / z) (hx : x ≤ 1 / z) : g ≤ b + (y + k + 2 / z) := by
  simp only [Rat.div_def] at *
  grind

theorem directClosed_of
    (stuck : ForAllDirect fun G corrupt _ => ∀ A : Forger G, probROM (getsStuck corrupt A) ≤ 1 / 2 ^ 3000)
    (couple : ∀ (G : Group) (corrupt : List G.Party), G.C.OK → ∀ (strong : Bool) (A : Forger G) (qs : Nat),
      (∀ pk x, (A pk x).AtMost Call.isRunOrSign qs) → qs ≤ 2 ^ G.C.P.lam →
      probROM ((experiment corrupt strong A).lift (world G.C false)) ≤
        (if strong then G.C.advSUF (romReduction corrupt A) else G.C.advEUF (romReduction corrupt A))
          + 2 ^ (10 * G.C.P.lam + 64) * (1 - G.C.padm) ^ 2 ^ 32)
    (small : ∀ s T b, 2 ^ (10 * (faest s T b).P.lam + 64) * (1 - (faest s T b).padm) ^ 2 ^ 32 ≤ 1 / 2 ^ 3000) :
    DirectClosed := by
  intro s T b n t hn G hT corrupt hc H A Q qs η hA hq hη
  have hC := faest_OK s T b hT
  have hB := rom_bounded (G := G) corrupt (show s.params.tau + 1 ≤ 704 by cases s <;> decide)
    (show s.params.nmult ≤ 704 by cases s <;> decide) hA
  have v3 := sameBoundChosenRho s T b hT _ _ qs hB η hη _ hq fun _ => Nat.le_refl _
  have hl : qs ≤ 2 ^ G.C.P.lam := Nat.le_trans hq (Nat.pow_le_pow_right (by decide) (Nat.le_trans (by decide) hC.params.lam_ge))
  have step (strong) := direct_rom (G := G) corrupt hC hc hn strong hA
  have cp (strong) := couple G corrupt hC strong A qs (fun pk x => (hA pk x).2) hl
  have st := stuck s T b n t hn hT corrupt hc H A
  exact ⟨hB, add_up (step false) (cp false) v3.1 (collision_rom corrupt hA) st (small s T b),
    add_up (step true) (cp true) v3.2 (collision_rom corrupt hA) st (small s T b)⟩

end Faest.Unmodified
