import MoulinHelped.Sealed.OnBytes.Keys.Proof.Names
import MoulinHelped.Sealed.OnBytes.Keys.RealKem.Proof.Data
/-! # Run keys of honest pairs and seeds of batches are hidden until their release, for other laws of ciphertexts -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Keys.Naming.Wider
open Classical Finset Function Common Common.Hop
open MoulinHelped.Sealed.OnBytes.Naming hiding hooks Tiny tinyMode low carries host_low embed embed_low moved unrolled verdict unroll unroll_run nested unroll_chance
  Inside only_embed only_moved only_verdict unroll_plain unroll_own unroll_profile settle_via enter_via fast_via peek_via online_via toNames Handle
open MoulinMajority
open MoulinHelped.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Moulin.Engine (nth)
variable {G : Setup} {Q Q' Z Z' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
variable {ω : Type} {ver : ω → State G → X Bool}
set_option linter.unusedSectionVars false
variable [RealKem.Data]

def unroll (G : Setup) (ver : ω → State G → X Bool) : Common.Layer Unit (Call.Ans (G := G)) ω Unit (Ser.Ans (G := G)) Bool where
  σ := GameState G × Used G
  Z := Extra G
  V := Extra.Ans
  ν := RealKem.Extra.law
  first _ := pure ((), GameState.init, [])
  host := unrolled
  last := verdict ver
theorem unroll_chance (late : Bool) (B : Unit → Calls G ω) : (RealKem.lazilyBy G ver late).chance B = (serGame G late).chance ((unroll G ver).run B) := by
  rw [serGame, comp_on]
  refine Eq.trans ?_ (on_via (ν := laws RealKem.Extra.law (OnBytes.belowLaw G)) (ν' := RealKem.belowLaw G) ren (fun p => tools.tables.1 _ _ _ _ _ _ _ place back p
    (by rintro (_ | _ | _) (_ | _ | _) e <;> cases e <;> rfl) (by rintro (_ | _ | _) <;> exact PMF.map_id _)) _ _ _ B)
  rw [RealKem.lazilyBy, chance_on, chance_on]
  refine congrArg (fun p => (lazy (RealKem.belowLaw G) p (fun _ => none) true).toReal) ?_
  show Prog.serve (lazyHost late) (B ()) (turn ((GameState.init, []), {})) >>= _ =
    Prog.serve (fun x s => (Law.nest unrolled (Hop.under Extra.Ans (ser late)) x s).via ren) (B ()) ((GameState.init, []), ({} : Shelf G)) >>= _
  rw [serve_turn (h := fun x s => (Law.nest unrolled (Hop.under Extra.Ans (ser late)) x s).via ren) turn (fun x s => ?_), bind_map_left]
  · refine congrArg _ (funext fun r => ?_)
    have e := serve_at (h := fun x s => Prog.serve (ser' late) (toSer (Ser.side x)) s) (g := fun y => (.ask (.inr y) .ret : Low G _)) (s := r.2.2)
      (fun _ => rfl) (ver r.1 r.2.1.1.2)
    show down _ = (Prog.serve (Hop.under Extra.Ans (ser late)) (verdict ver r.1 r.2.1) r.2.2 >>= fun y => second (pure y.1)).via ren
    rw [Common.via_bind, Common.via_serve, verdict, Common.serve_via]
    exact ((congrArg (· >>= _) e).trans ((bind_map_left ..).trans (bind_pure _))).symm
  · rw [nested, Law.nest, Common.via_map, Common.via_serve, Functor.map_map]; rfl
theorem unroll_run (B : Unit → Calls G ω) : (unroll G ver).run B () =
    ((B ()).serve unrolled (GameState.init, []) >>= fun r => verdict ver r.1 r.2).serve (Common.keeps RealKem.Extra.law) (fun _ => none) >>= fun r => pure r.1 := rfl
theorem few_run {f : Call G → Option β} {f' : Ser G → Option β} {B : Unit → Calls G ω} {n : ℕ} (h : Few f (B ()) ∅ n)
    (u : ∀ x y, From x (.inl y) → ∀ b ∈ f' y, b ∈ f x) (u' : ∀ c, f' (.side c) = none) : Few f' ((unroll G ver).run B ()) ∅ n := by
  rw [unroll_run]
  refine Few.serve (f := Sum.elim f' fun _ => none) (l := fun a _ => pure a) (fun x T => (only_keeps _ x T).mono ?_) (fun _ _ => trivial) _ _ _
    (Few.serve (fun x s => (only_unrolled x s).mono ?_) (fun a s => (only_verdict a s).mono ?_) _ _ _ h)
  · rintro y rfl b m; exact m
  · rintro (y | c) v b m
    exacts [u x y v b m, by cases m]
  · rintro _ ⟨c, rfl⟩; exact u' c
theorem unroll_plain {B : Unit → Calls G ω} {M : ℕ} (cells : Law.Calls (fun | .inr (.inl (.cell c)) => decide (Barred c) | _ => false) (B ()) 0)
    (rids : Few (fun | .inl (_, some (x, _, false)) => some x.rid | .inr (.inl (.bindKey rid _)) | .inr (.inl (.showKey rid _)) => some rid | _ => none) (B ()) ∅ M)
    (sown : Few (fun | .inr (.inl (.bindSeed x _)) => some x | _ => none) (B ()) ∅ M) : Plain ((unroll G ver).run B) M := by
  refine ⟨?_, few_run rids (fun x y v b m => ?_) fun _ => rfl, few_run sown (fun x y v b m => ?_) fun _ => rfl⟩
  · rw [unroll_run]
    refine only_iff.2 ((Only.serve (P := fun y => ∀ x, y = .inl x → Ser.barred x = false) (fun x T u => (only_keeps _ x T).mono fun y e => u y e) _ _
      ((Only.serve (fun x s u => (only_unrolled x s).mono ?_) _ _ (only_iff.1 cells)).bind fun r => (only_verdict ..).mono ?_)).bind fun _ => trivial)
    swap; · rintro _ ⟨_, rfl⟩ _ e; cases e; rfl
    rintro _ v y rfl
    rcases x with ⟨x, o⟩ | x | c
    · rcases v with v | ⟨-, _, e⟩
      · rcases y with y | _ | _ | _ | _ | _
        · cases y <;> first | rfl | exact v.elim
        all_goals rfl
      · cases e; rfl
    · cases v; cases x <;> first | exact u | rfl
    · cases v
  · rcases x with ⟨x, o⟩ | x | c
    · rcases v with v | ⟨-, _, e⟩
      · rcases y with y | _ | _ | _ | _ | _
        · cases y <;> first | exact v.elim | cases m
        · obtain ⟨y, w, rfl, rfl⟩ := v; exact m
        all_goals cases m
      · cases e; cases m
    · cases v; cases x <;> first | exact m | cases m
    · cases v
  · rcases x with ⟨x, o⟩ | x | c
    · rcases v with v | ⟨-, _, e⟩
      · rcases y with y | _ | _ | _ | _ | _
        · cases y <;> first | exact v.elim | cases m
        all_goals cases m
      · cases e; cases m
    · cases v; cases x <;> first | exact m | cases m
    · cases v
theorem unroll_own (B : Unit → Calls G ω) : (unroll G ver).Own Call.marked (onBelow Ser.marked) B 0 := by
  have grow (p : Calls G ω) : ∀ s n n', (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s n → n ≤ n' →
      (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s n' := fun _ _ _ h l => Pass.mine_mono h l
  have mine (p : Calls G ω) : ∀ s, (unroll G ver).Mine Call.marked (onBelow Ser.marked) p s 0 := by
    induction p with
    | ret a => exact fun s => only_iff.2 ((only_verdict a s).mono (by rintro _ ⟨_, rfl⟩; rfl))
    | draw q k ih => exact fun s b _ => ih b s
    | ask x k ih =>
      intro s
      unfold Common.Layer.Mine
      split
      · exact fun r => ih r s
      rename_i u
      refine Law.spends_of_calls (only_iff.2 ((only_unrolled x s).mono fun y v => ?_)) le_rfl fun r m v => grow _ _ _ _ (ih r.1 r.2) v
      rcases x with ⟨x, o⟩ | x | c
      · rcases v with v | ⟨v, -⟩
        · rcases y with (y | _ | _ | _ | _ | _) | _
          · cases y <;> first | rfl | exact v.elim
          all_goals first | rfl | exact v.elim
        · exact (u v).elim
      · cases v; cases x <;> first | rfl | exact (u rfl).elim
      · exact (u rfl).elim
  exact fun _ => mine _ _
theorem unroll_profile : (unroll G ver).Profile Call.marked Ser.marked (max · 1) := fun x s u => by
  rcases x with ⟨x, o⟩ | x | c
  · rcases x with _ | _ | _ | _ | (z | _ | _ | _ | _ | _ | _) <;> try cases u
    exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
  · refine ⟨.ask (.inl (.aid x)) .ret, rfl, fun k => And.intro ?_ ⟨le_max_left .., fun _ => trivial⟩⟩
    cases x <;> first | rfl | cases u
  · exact ⟨.ask (.inr c) .ret, rfl, fun k => And.intro (le_max_right ..) fun _ => trivial⟩
set_option exponentiation.threshold 600 in
theorem names_by (G : Setup) (ver : Win → State G → X Bool) (B : Unit → Calls G Win) (v : Gains) (M : ℕ) (mono : Mono v) (hv : v.Bounds Call.marked B) (blind : Blind B M) :
    Near ((RealKem.lazilyBy G ver false).chance B) ((RealKem.lazilyBy G ver true).chance B) (2 * v.hideX 1 0 (secrets G M / 2 ^ 512))
      (2 * v.hideE 1 0 (secrets G M / 2 ^ 512) + 2 * secrets G M ^ 2 / 2 ^ 513) := by
  have P : Plain ((unroll G ver).run B) M := unroll_plain (only_iff.2 ((only_iff.1 blind.cells).mono fun x u => by
    rcases x with _ | x | _
    · rfl
    · cases x with
      | cell c =>
        cases c with
        | base x => cases x <;> first | exact u | exact decide_eq_false id | cases u
        | _ => first | exact decide_eq_false id | cases u
      | _ => rfl
    · rfl)) blind.rids blind.sown
  have near := near_names _ _ ((tools.passes _ _ _ _ _ _ _ _ (unroll G _) _ _ _ unroll_profile).1 ⟨(GameState.init, [])⟩ B v 0 (unroll_own B) hv) P
  have card : (Fintype.card Dig : ℝ) = 2 ^ 512 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  rw [card, ← unroll_chance, ← unroll_chance] at near
  simp only [Gains.under, max_self, mul_zero, add_zero] at near
  rw [show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' 2 512]
  have pos : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = N at *
  have big : (M : ℝ) ≤ secrets G M := by exact_mod_cast (by unfold secrets; nlinarith [Nat.zero_le (G.n ^ 2), Nat.zero_le G.n] : M ≤ secrets G M)
  obtain ⟨x₁, e₁, -, -⟩ := mono.hide 0 0 (M / N) (secrets G M / N) le_rfl (div_nonneg (Nat.cast_nonneg _) pos.le) (div_le_div_of_nonneg_right big pos.le)
  obtain ⟨-, -, x₂, e₂⟩ := mono.hide 0 0 (secrets G M / N) _ le_rfl (div_nonneg (Nat.cast_nonneg _) pos.le) le_rfl
  have few : (Fintype.card (OnBytes.Naming.Handle G M) : ℝ) ≤ secrets G M := by
    have : Fintype.card (OnBytes.Naming.Handle G M) ≤ secrets G M := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, secrets]; nlinarith [Nat.zero_le (G.n ^ 2), Nat.zero_le G.n, Nat.zero_le (M * G.n)]
    exact_mod_cast this
  have c : (Fintype.card (OnBytes.Naming.Handle G M) : ℝ) ^ 2 / (2 * N) ≤ 2 * secrets G M ^ 2 / (2 * N) := by
    have : (Fintype.card (OnBytes.Naming.Handle G M) : ℝ) ^ 2 ≤ secrets G M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) few 2
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (secrets G M : ℝ)]) (by linarith)
  exact near.trans (add_le_add (Real.sqrt_le_sqrt (by show (RealKem.lazilyBy G ver true).chance B + _ ≤ _; linarith)) (by linarith))
theorem toNames : RealKem.ToNames := names_by
end MoulinHelped.Sealed.OnBytes.Keys.Naming.Wider
