import Cost.Proof.StepPick
import Moulin.Counted.Math
import MoulinMajority.Counted.Proof.Programs.BoxCoreHost
open Cost Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type} {E : Library} {δ : ℝ≥0∞} {J : Port Q R} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}
variable {π s : ℕ} {C : Caps} {A : Mat} {ω : Omega} {o : Option KeyState} {φ : Fees}

theorem use_made : Made (2 ^ 5) fun c => ∀ (E : Library) δ b φ C y x u t, useCall b y u.snd → kept x t →
    Cost.Ex E δ (corePort b φ) (pair u t) ((keyFree C).host (.under 0 (.use y)) x) (ended (.use y)) c (2 ^ 23 + b + φ.move) := by
  apply Exists.intro
  refine ⟨fun E δ b φ C y x u t p p' => ?_, ?_⟩
  · have z := useCall_size p
    have M : Ev E (pair u t) () (fun _ z => (corePort b φ).call (.inl (.use y)) (.inl z) ∧ z.size ≤ b + 2 ^ 22 + 2 ^ 11)
        (.pair (.num 0) (.pair (.num 2) (.comp .snd .fst))) 9 :=
      ⟨_, _, rfl, ⟨⟨_, rfl, _, rfl, ⟨rfl, p⟩, by simp [Val.fst, Ask.isOra]⟩, by
        simp only [Val.size, Val.fst, sz]; omega⟩, by decide +kernel⟩
    have h := Chain.Ex.next (δ := δ) (k := fun r => pure (r, x)) (r' := ended (.use y)) (exAsk (f := φ.move) M le_rfl)
      fun r z g => Chain.Ex.done (ev_pair (ev_snd g) (ev_snd p').inRound)
    refine exAs' (by obtain ⟨_, _, _ | _⟩ := x <;> rfl) (h.mono (n' := 2 ^ 23 + b + φ.move) (fun _ _ => id) ?_)
    norm_num only; omega
  · exact Sized.out.trans (by decide +kernel)
abbrev wrapped {s P} (h : Made s P) (e : s ≤ 2 ^ 12 := by decide) := wrap_made h.code (h.choose_spec.2.trans e)
theorem under_made : Made (2 ^ 15 + 2 ^ 10) fun c => ∀ (E : Library) [Dice E] δ π [Gauss E δ π] b φ C x y u t, stepCall b x u → kept y t →
    Cost.Ex E δ (corePort b φ) (pair u t) ((keyFree C).host (.under 0 x) y) (ended x) c (2 ^ 25 + 1280 * π + b + φ.move) := by
  refine ⟨Cost.pick (.comp .fst .fst) [(wrapped move1_made).code, (wrapped omega1_made).code, (wrapped move2_made).code,
    (wrapped opens_made).code, use_made.code] 0, fun E _ δ π _ b φ C x y u t p p' => ?_, Sized.out.trans (by decide +kernel)⟩
  obtain ⟨A, ω, o⟩ := y
  have z : Nat.size 3 = 2 ∧ Nat.size 4 = 3 := by decide +kernel
  cases x with
  | mask j rid =>
    obtain ⟨rfl, rfl⟩ := p
    refine (Ex.pick (k := 0) rfl rfl (exAs' (host_move _ trivial).symm ((wrapped move1_made).spec E δ _ _ _ _ _ _ _ A ω o _ t p'
      fun k w g => move1_made.spec E δ π _ _ _ C _ rid k _ _ w ⟨rfl, Small.out _⟩ g))).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega
  | seed j =>
    obtain ⟨rfl, rfl⟩ := p
    refine (Ex.pick (k := 1) rfl rfl (exAs' (host_move _ trivial).symm ((wrapped omega1_made).spec E δ _ _ _ _ _ _ _ A ω o _ t p'
      fun k w g => omega1_made.spec E δ _ _ _ C ω k _ _ w p'.2.1 g))).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega
  | sums j =>
    obtain ⟨rfl, rfl⟩ := p
    refine (Ex.pick (k := 2) rfl rfl (exAs' (host_move _ trivial).symm ((wrapped move2_made).spec E δ _ _ _ _ _ _ _ A ω o _ t p'
      fun k w g => move2_made.spec E δ π _ _ _ C _ k _ _ w g))).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega
  | publish =>
    obtain rfl := p
    refine (Ex.pick (k := 3) rfl rfl (exAs' host_opens.symm ((wrapped opens_made).spec E δ _ _ _ _ _ _ _ A ω o _ t p'
      fun k w g => opens_made.spec E δ b φ A ω k _ _ w p'.2.1 g))).mono (fun _ _ => id) ?_
    simp only [z]; norm_num only; omega
  | use y =>
    refine (Ex.pick (k := 4) (m := 3) (by rw [← p.1]; rfl) rfl (use_made.spec E δ b φ C y _ u t p.2 p')).mono
      (fun _ _ => id) ?_
    simp only [z]; norm_num only; omega
theorem key_made : Made (2 ^ 7) fun c => ∀ (E : Library) δ b φ C cls y t, kept y t →
    Cost.Ex E δ (corePort b φ) (pair (code (1, cls)) t) ((keyFree C).host (.key cls) y) (Cost.both (maybe cnt) kept) c (2 ^ 9) := by
  apply Exists.intro
  refine ⟨fun E δ b φ C cls y t p => ?_, ?_⟩
  · obtain ⟨A, ω, o⟩ := y
    have K : Ev E (pair (code (1, cls)) t) (A, ω, o) kept .snd 1 := ev_snd p
    have N : Ev E (pair (code (1, cls)) t) (⟨cls, 0, [], none, none, ⟨[], []⟩⟩ : KeyState) hold (.pair (.comp .snd .fst) (.num 0)) 5 :=
      ⟨_, _, rfl, ⟨⟨rfl, by change (code cls).size ≤ 2; cases cls <;> decide⟩, ⟨none, rfl, rfl⟩, rfl⟩, le_rfl⟩
    have h := Chain.Ex.some (δ := δ) (J := corePort b φ) (p := (keyFree C).host (.key cls) (A, ω, o)) (r' := Cost.both (maybe cnt) kept)
      (ev_holder K) (fun e => exAs' (by subst e; rfl)
        (Chain.Ex.done (ev_pair (ev_some (ev_num 0 301)) (ev_kept K (ev_some N)))))
      fun k w e g => exAs' (by subst e; rfl) (Chain.Ex.done (ev_pair evNone K.inRound))
    exact h.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem host_made : Made (2 ^ 16) fun c => ∀ (E : Library) [Dice E] δ π [Gauss E δ π] b φ φ' C x y u t, ¬ x.isOra →
    (boxPort b φ').call x (.inl u) → kept y t → Cost.Ex E δ (corePort b φ) (pair u t) ((keyFree C).host x y)
      (Cost.both ((boxPort b φ').reply x) kept) c (2 ^ 26 + 1280 * π + b + φ.move) := by
  refine ⟨Cost.pick (.comp .fst .fst) [.num 0, key_made.code, .ite (ap .eq (.comp .fst (.comp .snd .fst)) (.num 0))
    (.comp under_made.code (.pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd)) (.pair (.num 0) .snd)] 0, ?_,
    Sized.out.trans (by decide +kernel)⟩
  rintro E _ δ π _ b φ φ' C x y _ t hx ⟨u, ⟨⟩, p, -⟩ p'
  cases x with
  | ora z => exact absurd rfl hx
  | key cls =>
    obtain rfl := p
    refine (Ex.pick (k := 1) rfl rfl (key_made.spec E δ b φ C cls y t p')).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega
  | under κ x =>
    obtain ⟨a, w, rfl, p₁, p₂⟩ := p
    have K : Ev E (pair (tuple [num 2, a, w]) t) κ (sized (2 ^ 16)) (.comp .fst (.comp .snd .fst)) 5 := ⟨_, _, rfl, p₁, le_rfl⟩
    have h := Chain.Ex.if (δ := δ) (J := corePort b φ) (d := inferInstance) (p := (keyFree C).host (.under κ x) y)
      (p' := (keyFree C).host (.under κ x) y) (r' := ended x) (inferInstance : Ev E (pair (tuple [num 2, a, w]) t) (κ = 0) (sized 2) _ _)
      (fun e => by
        subst e; exact (under_made.spec E δ π b φ C x y w t p₂ p').after (c' := .pair (.comp .fst (.comp .snd (.comp .snd .fst))) .snd) rfl)
      fun e => by
        obtain _ | κ := κ
        · exact absurd rfl e
        exact unmoved p'
    refine (Ex.pick (k := 2) rfl rfl (exAs' (ite_self _) h)).mono (fun _ _ => id) ?_
    simp only [sz]; norm_num only; omega

theorem size_mat (A : Mat) : (code A).size ≤ 2 ^ 18 := (Small.out A).trans (by decide +kernel)
abbrev passOn (tag : ℕ) : Code := .comp .ask (.pair (.num tag) (.comp .snd .fst))
abbrev ansCode : Code := Cost.pick (.comp .fst (.comp .snd .fst)) [passOn 0,
  .ite (ap .eq (.comp .snd (.comp .snd .fst)) (.comp .fst (.comp .fst .snd))) (.comp .snd (.comp .fst .snd)) (passOn 1), passOn 1] 0
theorem ans_ex {z : Ora} {y : Kept} {u t} (p : oraCall b z u) (p' : kept y t) : ∃ g, (keyFree C).host (.ora z) y = (·, y) <$> g ∧
    Cost.Ex E δ (corePort b φ) (pair u t) g (oraReply z) ansCode (2 ^ 29 + 8 * b + φ.ora) := by
  obtain ⟨-, e, e'⟩ := p
  have own : ∀ s, (code z).size + 3 ≤ s → Cost.Ex E δ (corePort b φ) (pair u t) (call (.inr z)) (oraReply z) (passOn 1) (6 + s + φ.ora + 1) :=
    fun s g => exAsk (J := corePort b φ) (x := Sum.inr z) ⟨pair (num 1) u.snd, _, rfl, ⟨⟨_, rfl, by rw [e], e ▸ e'⟩, by
      rw [e]; simp only [Val.size, sz]; omega⟩, by decide +kernel⟩ le_rfl
  have tag : run E (.comp .fst (.comp .snd .fst)) (pair u t) = pure ((code z).fst, 5) := by rw [← e]; rfl
  unfold big at e'
  cases z with
  | h x =>
    have l : (code x).size ≤ big b := by rw [e] at e'; exact (le_pair e').2
    refine ⟨call (R := Two Ask.Reply Ora.Ans) (Sum.inl (.hashCall x)), rfl, (Ex.pick (k := 0) tag rfl (exAsk (J := corePort b φ) (x := Sum.inl (.hashCall x)) (s := 2 ^ 28 + 8 * b + 2) (f := φ.ora) (m := 5)
      ⟨pair (num 0) u.snd, _, rfl, ⟨⟨_, rfl, _, rfl, by rw [e]; exact ⟨rfl, rfl, l⟩, by
        rw [e]; simp [code, Val.fst, Ask.isOra]⟩, by simp only [Val.size, sz]; omega⟩, by decide +kernel⟩ le_rfl)).mono
      (fun _ _ => sized_le (by norm_num)) ?_⟩
    simp only [sz]; norm_num only; omega
  | a rho =>
    have h₁ : Ev E (pair u t) rho bytes32 (.comp .snd (.comp .snd .fst)) 5 :=
      ⟨_, _, rfl, ⟨by change u.snd.snd = _; rw [e]; rfl, by change u.snd.snd.size ≤ _; rw [e]; exact Small.out rho⟩, le_rfl⟩
    have h₂ : Ev E (pair u t) (rhoOf y.2.1) bytes32 (.comp .fst (.comp .fst .snd)) 5 :=
      ⟨_, _, rfl, ⟨by change t.fst.fst = _; rw [p'.1.1]; rfl, by change t.fst.fst.size ≤ _; rw [p'.1.1]; exact Small.out (rhoOf y.2.1)⟩, le_rfl⟩
    have h₃ : Ev E (pair u t) y.1 (sized (2 ^ 18)) (.comp .snd (.comp .fst .snd)) 5 :=
      ⟨_, _, rfl, ⟨by change t.fst.snd = _; rw [p'.1.1]; rfl, by change t.fst.snd.size ≤ _; rw [p'.1.1]; exact size_mat _⟩, le_rfl⟩
    have h := Chain.Ex.if (d := inferInstance) (r' := oraReply (.a rho)) (inferInstance : Ev E (pair u t) (rho = rhoOf y.2.1) (sized 2) _ _)
      (fun _ => Chain.Ex.done h₃) fun _ => own (2 ^ 28 + 8 * b + 3) (by rw [← e]; omega)
    refine ⟨_, ?_, (Ex.pick (k := 1) tag rfl h).mono (fun _ _ => id) ?_⟩
    · change ite _ _ _ = _
      split_ifs with g
      exacts [if_pos g, if_neg g]
    · simp only [sz]; norm_num only; omega
  | tie rid ω =>
    refine ⟨_, rfl, (Ex.pick (k := 2) tag rfl (own (2 ^ 28 + 8 * b + 3) (by rw [← e]; omega))).mono (fun _ _ => id) ?_⟩
    simp only [sz]; norm_num only; omega
theorem ev_start {w} (g : table fp ω w) : Ev E (pair (code A) w) (A, ω, none) kept
    (.pair (.pair (.comp rhoOf_made.code .snd) .fst) (.pair .snd (.num 0))) (2 ^ 20 + 8) := by
  refine ((((ev_snd g).comp (rhoOf_made.spec E ω)).two (ev_fst' (r := sized (2 ^ 18)) (x := A) ⟨rfl, size_mat A⟩)).two
    (ev_pair (ev_snd g) (evNone (r := hold)))).as ?_ |>.le (by norm_num)
  rintro _ ⟨_, _, rfl, ⟨_, _, rfl, g₁, g₂⟩, g₃⟩
  have := g₁.2; have := g₂.2
  exact ⟨⟨by rw [g₁.1, g₂.1]; rfl, by simp only [Val.size, Val.fst]; omega⟩, g₃⟩
theorem start_made : Made (2 ^ 12) fun c => ∀ (E : Library) [Dice E] δ b φ C A,
    Cost.Ex E δ (corePort b φ) (code A) ((keyFree C).first A) (Cost.both any kept) c (2 ^ 21) := by
  apply Exists.intro
  refine ⟨fun E _ δ b φ C A => ?_, ?_⟩
  · have h := Chain.Ex.next (E := E) (δ := δ) (J := corePort b φ) (v := code A) (k := fun ω => pure ((), A, ω, none)) (r' := Cost.both any kept)
      (omega_made.spec E δ _ _ _ _)
      fun ω w g => Chain.Ex.done (ev_pair (x := ()) (r := any) (c := .id) (m := 1) ⟨_, _, rfl, trivial, le_rfl⟩ (ev_start g))
    exact h.mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem claim_made : Made (2 ^ 10) fun c => ∀ E b (x : Box.Output) w, output b x w → Ev E w
    ((x.forgery.bind fun f => if f.1 = 0 then some f.2 else none, (x.guesses.filter (·.1 = 0)).map (·.2)) : Chain.Claim)
    (claimed b) c (2 ^ 19) :=
  ⟨_, fun E b x w p => by
    have : Has (Cost.both _ _) (x.forgery, x.guesses) w := ⟨p⟩
    generalize e : (x.forgery, x.guesses) = y at this
    have h : Ev E w ((y.1.bind fun f => if f.1 = 0 then some f.2 else none, (y.2.filter (·.1 = 0)).map (·.2)) : Chain.Claim)
      (Cost.both (maybe (Cost.both (sized b) (sized b))) (many (pairs b) 1)) _ _ := inferInstance
    subst e
    exact h.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩

abbrev innerPrices : Prices4 := ⟨⟨2 ^ 26, 1281, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨2 ^ 29, 8, 0, 0, 0, 1⟩⟩
abbrev innerLast : Price := ⟨2 ^ 21, 0, 0, 0, 0, 0⟩
theorem coreOfCert {G : Setup} (k : Kit G) : CoreOfCert k (2 ^ 17) innerPrices innerLast := by
  refine ⟨⟨start_made.code, ansCode, host_made.code, .comp claim_made.code .fst⟩, ?_, fun E β π L δ hG φ N u _ =>
    ⟨fun _ _ => kept, ⟨fun A w e => ?_, ?_, ?_, ?_⟩, fun _ _ x t h => h.1.1⟩⟩
  · have a : Sized start_made.code _ := inferInstance; have b : Sized ansCode _ := inferInstance
    have c : Sized host_made.code _ := inferInstance; have d : Sized (.comp claim_made.code .fst) _ := inferInstance
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a.out b.out) c.out) d.out).trans (by decide +kernel)
  · subst e
    exact (start_made.spec E δ β φ _ A).out.mono fun _ _ _ g => ⟨trivial, 0, g.1.2, by have := g.2; simp only [Price.at]; omega⟩
  · rintro _ _ (z | _ | _) _ y t _ ho ⟨u, ⟨⟩, p, -⟩ p' <;> try cases ho
    obtain ⟨g, e, h⟩ := ans_ex (E := E) (δ := 0) (C := G.caps) (φ := φ) p p'
    have := L.large
    rw [e]
    exact h.out.left _ fun _ _ _ g => ⟨g.1, rfl, g.2.trans (by change _ ≤ Price.at _ π φ; simp only [Price.at]; omega)⟩
  · intro _ _ x v y t k ho p p'
    have := hG rfl; have := L.large
    refine (host_made.spec E δ π β φ _ G.caps x y v t ho p p').out.mono fun _ _ _ g => ⟨g.1.1, 0, g.1.2, ?_⟩
    have := g.2
    simp only [boxPort, port, if_neg ho, Prices4.at, Price.at]; omega
  · intro _ _ x w y t k p _
    exact (Chain.Ex.done (J := corePort β φ) (δ := δ) (claim_made.spec E β x w p).inRound).out.mono fun _ _ _ g =>
      ⟨g.1, by have := g.2; simp only [Price.at]; omega⟩
end MoulinMajority.Counted.Programs.Box
