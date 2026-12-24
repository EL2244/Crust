import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemCoreStep
import MoulinMajority.Adaptive.OnBytes.Counted.Proof.KemSend
/-! # The certificate of the real steps -/
open Common Cost Moulin Moulin.Proof MoulinMajority.IdealSigner
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinMajority.Adaptive.Code.Bare
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Adaptive.Code.Game MoulinMajority.Adaptive.Code.Safe MoulinMajority.Safe
open OnBytes.Code (bareCall bareReply heldAt secCall secReply secFee secPort beneathPort pointBits Beneath.isOra)
open OnBytes.Code.Solver (corePrices sec_size)
variable {G : Setup} {E : Library} {β π b o : ℕ} {δ : ENNReal} {φ : Fees} (k : Kit G)

/-- What a fall pays for each run and share of its party. -/
def unit (π : ℕ) : ℕ := 2 ^ 41 + 2 * π
theorem fall_made : Made (2 ^ 19) fun c => ∀ E β π [Lends E G k β π] n (z : Stand G) (j : Party G) t, n < 2 ^ 299 → z.w.tables = [] → G.Bears z.fallen →
    bared β n z t → Ev E (pair (code j) t) (if z.May j then (OnBytes.held z j, z.without j) else ({}, z))
      (Cost.both (heldAt (2 ^ 38 * (n + 1)) false j) (bared β n)) c ((if z.May j then (owners z).countP (· = j) else 0) * unit π + 2 ^ 15 + 8 * π) :=
  ⟨.ite (may_made k).code (.pair (held_made k).code (without_made k).code) (.pair (five (.num 0) (.num 0) (.num 0) (.pair (.num 0) (.num 0)) (.num 0)) .snd),
    fun E β π _ n z j t hn e bears h => by
    by_cases may : z.May j <;> simp only [may, if_true, if_false]
    · refine (((may_made k).spec E β π n z j t bears h).branch (m'' := 0) (fun _ => test_zero) (fun _ => ev_pair ((held_made k).spec E β π n z j t hn h)
        ((without_made k).spec E β π n z j t hn e may h)) fun q => absurd may q).le ?_
      simp only [unit, Nat.mul_add]; omega
    · refine (((may_made k).spec E β π n z j t bears h).branch (m' := 0) (fun _ => test_zero) (fun q => absurd q may)
        fun _ => ⟨_, _, rfl, ⟨⟨⟨rfl, show 3 ≤ _ by omega⟩, nofun⟩, h⟩, le_rfl⟩).le ?_
      simp only [Nat.size_zero]; omega, Sized.out.trans (by decide +kernel)⟩
/-- The state after j moves, with the credit c. -/
def banked (β π j c : ℕ) : Rep (Stand G) := fun z w => ∃ n ≤ 4 * j, bared β n z w ∧ z.w.tables = [] ∧ G.Bears z.fallen ∧
  (3 * n - (owners z).countP (· ∈ z.fallen)) * unit π ≤ c
theorem fallen_count {z : Stand G} {j} (may : z.May j) : (owners (z.without j)).countP (· ∈ (z.without j).fallen) =
    (owners z).countP (· ∈ z.fallen) + (owners z).countP (· = j) := by
  have e : owners (z.without j) = owners z := by
    simp only [owners, Stand.without, List.map_map, comp_def, apply_ite Run.party, ite_self]
  rw [e, Stand.fallen_without]
  induction owners z with
  | nil => rfl
  | cons a l ih => have := may.1; grind
theorem tag_of {x : OnBytes.StepCall G} {y} (h : bareCall β false x y) (e : ¬ Beneath.isOra (.inl x)) :
    ∃ i < 2 ^ 4, y.fst = num i ∧ (i = 10 → ∃ j, x = .fall j) ∧ (i ≠ 10 → Plain x) := by
  match x, h, e with
  | .fall j, h, _ => exact ⟨10, by decide, h ▸ rfl, fun _ => ⟨_, rfl⟩, fun e => absurd rfl e⟩
  | .move .look, ⟨h, _⟩, _ | .move (.online .look), ⟨h, _⟩, _ => obtain rfl : y = _ := h; exact ⟨_, by simp, rfl, nofun, fun _ => trivial⟩
  | .move (.abort _), ⟨h, _⟩, _ => exact ⟨3, by decide, h.1, nofun, fun _ => trivial⟩
  | .move (.start ..), ⟨⟨_, h, _⟩, _⟩, _ | .move (.online (.next ..)), ⟨⟨_, _, _, h, _⟩, _⟩, _ | .move (.online (.sign ..)), ⟨⟨_, _, _, h, _⟩, _⟩, _
  | .next .., ⟨_, _, _, h, _⟩, _ | .reply .., ⟨_, _, _, _, _, h, _⟩, _ => subst h; exact ⟨_, by simp, rfl, nofun, fun _ => trivial⟩

abbrev under (β : ℕ) (φ : Fees) (b o : ℕ) : Port (OnBytes.SecretCall G ⊕ Ora) (Two OnBytes.SecretCall.Reply Ora.Ans) := asking (secPort β φ b) (oraPort β o)
abbrev ownAsk : Code := .comp .ask (.pair (.num 1) .snd)
abbrev secAsk : Code := .comp .ask (.pair (.num 0) (.comp .snd (.comp .snd .fst)))
variable {k}
theorem own_vias (l : 2 ^ 20 ≤ β ∧ β ≤ π) (t : Val) : Vias E δ (oraPort β (o + 2 ^ 29 + 2 ^ 3 * π)) (under (G := G) β φ b o) t
    (fun y => .ask (.inr y) .ret) ownAsk := Vias.of (fun _ _ g => by cases g.1) fun y w g =>
  ⟨_, Safe.asked (J := under β φ b o) (x := .inr y) (s := big β + 3) (f := o) (n := 4) (c := .pair (.num 1) .snd) (r := same (pair (num 1) w)) (y := ())
    ⟨_, _, rfl, rfl, le_rfl⟩ fun _ q => (show _ = _ from q) ▸ ⟨⟨w, rfl, g⟩, by have := g.2; rw [Sum.inl.inj g.1]; simp only [Val.size, sizes]; omega, le_rfl⟩,
    by change _ ≤ o + 2 ^ 29 + 2 ^ 3 * π; rw [big]; omega⟩
theorem sec_asked [Fair G] {x : OnBytes.SecretCall G} {v t j b'} (l : β ≤ π) (e' : b' ≤ b) (h : secCall β x v) (e : v.fst = num 0 ↔ OnBytes.Linking.Sec.isOra x) :
    ∃ n, Cost.Ex E δ (under β φ b' o) (pair (pair j (pair (num 1) v)) t) (call (.inl x)) (secReply b x) secAsk n ∧ n + 20 ≤ secFee (corePrices.at π φ) x := by
  refine ⟨_, (Safe.asked (v := pair (pair j (pair (num 1) v)) t) (J := under β φ b' o) (x := .inl x) (n := 7) (c := .pair (.num 0) (.comp .snd (.comp .snd .fst))) (f := secFee φ x)
    (s := v.size + 2) (r := same (pair (num 0) v)) (y := ()) ⟨_, _, rfl, rfl, le_rfl⟩ fun _ q =>
    (show _ = _ from q) ▸ ⟨⟨v, rfl, v, rfl, h, e⟩, by simp only [Val.size, Nat.size_zero]; omega, le_rfl⟩).mono (fun _ _ q => ?_) le_rfl, ?_⟩
  · cases x <;> first | exact q | exact ⟨q.1, q.2.trans e'⟩
  · have := sec_size h
    cases x <;> simp only [secFee, corePrices, Prices4.at, Price.at, Nat.mul_add, Nat.one_mul] at this ⊢ <;> omega
theorem ex_side {Q α : Type} {R : Q → Type} {J : Port Q R} {j y t} {i : Bool} {p : Prog Q R α} {r c c' n}
    (h : Cost.Ex E δ J (pair (pair j (pair (code i) y)) t) p r (if i then c else c') n) :
    Cost.Ex E δ J (pair (pair j (pair (code i) y)) t) p r (.ite (.comp .fst (.comp .snd .fst)) c c') (n + 6) :=
  ⟨Sim.test (P := i = true) (b := 2) (n := 5) ⟨_, _, rfl, ⟨code_bool i, Small.out (α := Bool) i⟩, le_rfl⟩
    (fun m e g => (if_pos g ▸ h).out.mono fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩)
    fun m e g => (if_neg g ▸ h).out.mono fun _ _ _ q => ⟨q.1, by have := q.2; simp only; omega⟩⟩

/-- The real steps are programs at the stated prices. -/
theorem _root_.MoulinMajority.Adaptive.OnBytes.Code.Solver.coreCert (k : OnBytes.Kit G) : OnBytes.Code.Solver.CoreCert k := by
  obtain ⟨M, m, hM⟩ := step_made (G := G) ⟨⟩
  obtain ⟨F, f, hF⟩ := fall_made (G := G) ⟨⟩
  let bare : Code := .ite (ap .eq (.comp .fst .fst) (.num 10)) (.comp F (.pair (.comp .snd .fst) .snd)) (viaCode M .id ownAsk)
  refine ⟨⟨.pair .id (.num 0), .ite (.comp .fst (.comp .snd .fst)) secAsk (.comp ownAsk (.comp .snd (.comp .snd .fst))),
    .ite (.comp .fst (.comp .snd .fst)) (.pair secAsk .snd) (.comp bare (.pair (.comp .snd (.comp .snd .fst)) .snd)), .num 0⟩, ?_,
    fun E β π L δ _ φ N u hN b b' hb hb' => ⟨banked β π, ?_, ?_, ?_, ?_⟩⟩
  · simp only [bare, Reduction.size, Code.size, sizes, show Nat.size 10 = 4 by decide +kernel]; omega
  · have z := init_held (G := G) β
    exact fun i w hw => .ret ⟨hw, 0, ⟨0, le_rfl, ⟨⟨⟨[], rfl, z.1.2.1⟩, z.1.2.2.2.2.1, le_rfl, le_rfl⟩, z.2.1, z.2.2.1⟩, rfl, Stand.tidy_init.bears, by simp⟩,
      by simp only [Nat.size_zero]; omega⟩
  · have l := L.large
    rintro j - x v s t κ ho ⟨_, ⟨⟩, hc, e⟩ -
    rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := hc
    · rcases x with (_ | _ | _ | _ | z | _ | _ | _) | _ | _ | _ <;> try cases ho
      have g : run E (.comp .snd (.comp .snd .fst)) (pair (pair y.fst (pair (num 0) y)) t) = pure (pair (num 0) (code z), 5) := by
        cases y with
        | num => exact absurd hy.1.2.1 (by cases z <;> exact Val.noConfusion)
        | pair a b => obtain rfl : a = _ := hy.1.1; obtain rfl : b = _ := hy.1.2.1; rfl
      have := ex_side (i := false) (c := secAsk) ((⟨((own_vias (G := G) (φ := φ) (b := b') (o := φ.move) (δ := 0) ⟨l.1, l.2.1⟩ (num 0)).call z (code z)
        ⟨rfl, hy.1.2.1 ▸ hy.1.2.2⟩).mono fun _ _ _ q => ⟨q.1, (Nat.le_add_right _ 7).trans q.2⟩⟩ : Cost.Ex E 0 _ (pair (num 0) (code z)) _ _ ownAsk _).after g)
      exact this.out.left (·, s) fun _ _ _ q => ⟨q.1, rfl, q.2.trans (by
        change φ.move + _ + _ + _ + _ + _ ≤ (corePrices.at π φ).ora; simp only [corePrices, Prices4.at, Price.at]; omega)⟩
    · obtain ⟨n, g, e⟩ := sec_asked (E := E) (δ := 0) (φ := φ) (o := φ.move) (t := t) (j := y.fst) l.2.1 hb' hy e
      exact (ex_side (i := true) g).out.left (·, s) fun _ _ _ q => ⟨q.1, rfl, q.2.trans (le_trans (by omega) e)⟩
  · have l := L.large
    rintro j hj x v s t κ ho ⟨_, ⟨⟩, hc, e⟩ ⟨n, hn, hs, e₀, e₁, hκ⟩
    rcases x with x | x <;> obtain ⟨y, hy, rfl⟩ := hc
    · obtain ⟨i, h₀, h₁, h₂, h₃⟩ := tag_of hy ho
      have : Ev E (pair y t) i (sized 5) (.comp .fst .fst) 3 := ⟨_, _, rfl, ⟨h₁, h₁ ▸ size_le_of_lt h₀⟩, le_rfl⟩
      have T := (inferInstance : Ev E (pair y t) (i = 10) _ _ _).le (n := 32) (by rw [wd_eq]; decide +kernel)
      have g : run E (.pair (.comp .snd (.comp .snd .fst)) .snd) (pair (pair y.fst (pair (num 0) y)) t) = pure (pair y t, 7) := rfl
      by_cases q : i = 10
      · obtain ⟨j', rfl⟩ := h₂ q
        obtain rfl : y = code (10, j') := hy
        have H := f E β π n s j' t (by omega) e₀ e₁ hs
        have fits : 2 ^ 38 * (n + 1) ≤ b := le_trans (Nat.mul_le_mul_left _ (by omega)) hb
        refine (ex_side (i := false) (c := .pair secAsk .snd) ((exAs _ (ite_self _).symm (exIte (d := inferInstance) (m' := 0) T (fun _ => (exPure
          (H.as (r' := fun a w => _ ∧ a = _) fun _ q => ⟨q, rfl⟩)).after (c' := .pair (.comp .snd .fst) .snd) rfl) fun u => absurd q u)).after g)).out.mono ?_
        rintro _ z c ⟨⟨⟨p₀, p₁⟩, rfl⟩, p₂⟩
        refine ⟨⟨⟨p₀.1.1, p₀.1.2.trans fits⟩, nofun⟩, ?_⟩
        change ∃ κ', _ ∧ _ ≤ (corePrices.at π φ).move + κ
        split_ifs at p₁ p₂ ⊢ with may
        · have := fallen_count may
          have := (List.countP_le_length (p := (· ∈ (s.without j').fallen))).trans (show (owners (s.without j')).length ≤ 3 * n by
            have := hs.1.2.2.1; have := hs.2.1.1; simp only [owners, Stand.without, List.length_append, List.length_map]; omega)
          have := Nat.mul_le_mul_right (unit π) (show 3 * n - (owners (s.without j')).countP (· ∈ (s.without j').fallen) + (owners s).countP (· = j') ≤
            3 * n - (owners s).countP (· ∈ s.fallen) by omega)
          refine ⟨_, ⟨n, by omega, p₁, e₀, Stand.fallen_without s ▸ may.2, le_rfl⟩, ?_⟩
          simp only [corePrices, Prices4.at, Price.at, Nat.add_mul] at *; omega
        · exact ⟨κ, ⟨n, by omega, p₁, e₀, e₁, hκ⟩, by simp only [corePrices, Prices4.at, Price.at] at *; omega⟩
      · have H := ex_leaves (m E β π δ (φ.move + 2 ^ 29 + 2 ^ 3 * π) b n s x y t (by omega) e₀ hs hy ho (h₃ q)) (kept_answer s x (h₃ q))
        refine (ex_side (i := false) (c := .pair secAsk .snd) ((exAs _ (ite_self _).symm (exIte (d := inferInstance) (m := 0) T (fun u => absurd u q) fun _ =>
          Ex.via (ct := .id) (H := ⟨_, 1, rfl, le_rfl, own_vias ⟨l.1, l.2.1⟩ (pair y t)⟩) (h := H))).after g)).out.mono ?_
        rintro a z c ⟨⟨⟨p₀, p₁⟩, k₀, k₁, k₂⟩, p₂⟩
        have fell : a.2.fallen = s.fallen := congrArg List.toFinset k₀
        refine ⟨p₀, _, ⟨_, by split_ifs <;> omega, p₁, k₁.trans e₀, fell ▸ e₁, le_rfl⟩, ?_⟩
        have := Nat.mul_le_mul_right (unit π) (show 3 * (n + if looks x then 0 else 4) - (owners a.2).countP (· ∈ a.2.fallen) ≤
          3 * n - (owners s).countP (· ∈ s.fallen) + (if looks x then 0 else 12) by
            have := k₂.countP_le (p := (· ∈ s.fallen)); rw [fell]; split_ifs <;> omega)
        have fee : (beneathPort β (corePrices.at π φ) b false).fee (.inl x) = if looks x then (corePrices.at π φ).ora else (corePrices.at π φ).move := by
          rcases x with (_ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ <;> first | rfl | exact absurd rfl ho
        rw [fee]
        split_ifs at * <;> simp only [corePrices, Prices4.at, Price.at, stepFee, counts, big, unit, Nat.add_mul, Nat.mul_add] at * <;> omega
    · obtain ⟨n', g, e⟩ := sec_asked (E := E) (δ := δ) (φ := φ) (o := φ.move) (t := t) (j := y.fst) l.2.1 hb' hy e
      have g' : Cost.Ex E δ (under β φ b' φ.move) (pair (pair y.fst (pair (num 1) y)) t) ((·, s) <$> call (.inl x))
          (fun a w => secReply b x a.1 w.fst ∧ a.2 = s ∧ w.snd = t) (.pair secAsk .snd) _ :=
        ⟨g.out.map _ _ fun _ _ _ q => ⟨⟨q.1, rfl, rfl⟩, Nat.add_le_add_right q.2 2 |>.trans' (by simp only; omega)⟩⟩
      refine (ex_side (i := true) g').out.mono fun a z c q => ⟨q.1.1, κ, ⟨n, by omega, q.1.2.1 ▸ q.1.2.2 ▸ hs, q.1.2.1 ▸ e₀, q.1.2.1 ▸ e₁, q.1.2.1 ▸ hκ⟩, ?_⟩
      have := q.2
      change _ ≤ secFee _ x + κ; omega
  · exact fun _ _ _ _ _ _ _ _ _ => .ret ⟨⟨rfl, by decide⟩, by simp only [Nat.size_zero]; omega⟩
end MoulinMajority.Adaptive.Code.Bare
