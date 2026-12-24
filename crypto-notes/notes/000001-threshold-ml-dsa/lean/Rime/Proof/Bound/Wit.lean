import Rime.Proof.Bound.Statement.Wit
import Rime.Witness.Live.KeyWin
open Quantum
noncomputable section
namespace Rime.Bound
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Live Quantum
set_option maxRecDepth 100000
attribute [local irreducible] keyCheck
theorem zero₃ : ∃ X, gaussianSample (14270, 256) (557, 256) X = some 0 := ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem zero₄ : ∃ X, gaussianSample (14052, 256) (557, 256) X = some 0 := ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem zero₅ : ∃ X, gaussianSample (14306, 256) (581, 256) X = some 0 := ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₀⟩
theorem rate_pos {G : Setting} (h : (G.t < G.n ∨ ∀ x, G.redraw x) ∨ (∃ X, G.dist.draw X = some 0) ∧ G.redraw 0) : 0 < Core.passRate G := by
  unfold Core.passRate
  split_ifs with l
  · exact one_pos
  · obtain ⟨⟨X, e⟩, r⟩ := h.resolve_left l
    refine ENNReal.toReal_pos (fun z => ?_) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    · have m : some 0 ∈ (tryLaw G).support := (PMF.mem_support_map_iff _ _ _).2 ⟨X, by simp, e⟩
      have s : scaled 0 = 0 := by ext <;> simp [scaled]
      exact Set.disjoint_left.1 ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).1 z) m ⟨0, rfl, by rw [s]; exact r⟩
    · exact (PMF.toOuterMeasure_mono _ (s := {x | ∃ E ∈ x, G.redraw (scaled E)}) (t := Set.univ) (by simp)).trans
        (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)))
def squares : List PieceDist := [.gauss 14689 557, .gauss 14270 557, .gauss 14052 557, .gauss 14306 581]
theorem zero_of {d : PieceDist} (h : d ∈ squares) : ∃ X, d.draw X = some 0 := by
  simp only [squares, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  exacts [zero₂, zero₃, zero₄, zero₅]
theorem passes : Passes := by
  refine ⟨fun ℓ hl W => rate_pos ?_, fun ρ hl W => rate_pos ?_⟩
  · have : ℓ.t < ℓ.n ∨ ℓ.dist ∈ squares ∧ ℓ.off + ℓ.tilt + 1176 ≤ 0 := by
      clear W; revert ℓ; simp [lines, squares]
    exact this.imp .inl fun h => ⟨zero_of h.1, keyCheck_zero _ _ _ _ h.2⟩
  · have : (ρ.t < ρ.n ∨ ρ.dist = .uniform) ∨ ρ.dist ∈ squares ∧ ρ.off + ρ.tilt + 1176 ≤ 0 := by
      clear W; revert ρ; exact anyK (by simp [rows, squares]) fun _ _ h => h
    exact this.imp (.imp_right fun h x => by simp [Row.keeps, h]) fun h =>
      ⟨zero_of h.1, by simp only [Row.keeps, keyCheck_zero _ _ _ _ h.2, Bool.or_true]⟩

section
variable {Q α β : Type} {R : Q → Type} {S : Regs}
theorem after_shadow (p : Prog Q R α) (ψ : S.Basis → ℂ) : (after p .ret : Quantum.Tree S Q R α).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem map_map (f : α → β) {γ : Type} (g : β → γ) (p : Prog Q R α) : g <$> f <$> p = (fun a => g (f a)) <$> p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem script_calls (o : Q → Bool) (a : α) (l : Play R) : Law.Calls o ((fun _ => a) <$> script l) l.length := by
  induction l with
  | nil => trivial
  | cons c l ih =>
    refine ⟨(Bool.toNat_le _).trans (Nat.le_add_left _ _), fun r => ?_⟩
    show Law.Calls o ((fun _ => a) <$> (⟨c.1, r⟩ :: ·) <$> script l) _
    rw [map_map]; exact Law.calls_mono ih (by have := Bool.toNat_le (o c.1); simp only [List.length_cons]; omega)
theorem after_caps (o : Q → Bool) (ok) {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : (after p .ret : Quantum.Tree S Q R α).Caps o ok 0 0 n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end
theorem wins_by {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (hg : ∀ z, g z ∈ (Γ.ν z).support) {y s l} (a : α)
    (h₀ : y ∈ (fixed (onGame g) (Γ.first ())).support) (h : Goes (onGame g) Γ.host y.2 l s)
    (h₁ : true ∈ (fixed (onGame g) (Γ.last a s)).support) : 0 < Γ.chance fun _ => (fun _ => a) <$> script l := by
  have key : ∀ (p : Prog Q R (Play R)) s, ((fun _ => a) <$> p).serve Γ.host s = (fun r => (a, r.2)) <$> p.serve Γ.host s := by
    intro p s
    induction p generalizing s with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext fun b => ih b s)
    | ask x k ih =>
      show (Γ.host x s >>= fun r => ((fun _ => a) <$> k r.1).serve Γ.host r.2) = _ <$> (Γ.host x s >>= fun r => (k r.1).serve Γ.host r.2)
      simp only [ih]
      generalize Γ.host x s = q
      induction q with
      | ret a => rfl
      | draw q k ih => exact congrArg _ (funext ih)
      | ask x k ih => exact congrArg _ (funext ih)
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  refine mem_aside Γ.ν g hg _ _ (mem_bind h₀ (mem_bind (a := (a, s)) ?_ h₁))
  rw [key]; exact _root_.Rime.Live.mem_map (fun r : Play R × Γ.σ => (a, r.2)) h.mem
abbrev one : Regs := { X := Unit, V := Unit, W := Unit, K := 1 }
theorem mass_one : mass (S := one) (fun _ => 1) = 1 := by
  simp only [mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
def layered {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) : Quantum.Attacker I Q R α :=
  ⟨one, fun _ => 1, fun _ => .layer {0} (fun _ => .ask x fun _ => .ret ()) (after p .ret)⟩
theorem layered_shadow {I Q α : Type} {R : Q → Type} (x : Q) (p : Prog Q R α) (i : I) : (layered x p).shadow i = .ask x fun _ => p :=
  congrArg (Prog.ask x) (funext fun _ => after_shadow p _)
theorem metBy {y : Toy} (hy : y.Fit) (T : Signer y.G) (hT : ∀ msg x, ¬ T.Released [] msg x) (C' : PieceSet y.G) (h : y.h ∉ y.C) (sub : y.C ⊆ C'.1) :
    MetBy T := by
  obtain ⟨ld, e⟩ := lead_some (G := y.G) hy.one hy.le C'
  refine ⟨by show 1 ≤ 99; decide, by show 1 ≤ 99; decide, C', ld, ⟨h, sub, e, by show 99 ≤ _; norm_num, fun x c m rnd s e => ?_⟩, fun c => ?_⟩
  · cases e; exact decide_eq_true rfl
  let sess := fun x => (T.law x).support_nonempty.some
  have h₀ := first_mem (T := T) (sess := sess) (fips := fun _ => 0) c
  have h₂ := last_mem T c _ ⟨rec0 y, [], [], forged 0, forged 0⟩ (keyState T) (p0 y) rfl (ev_last (sess := sess) T hT c)
  have h₃ := toyTable_support T sess (fun _ => 0) fun x => (T.law x).support_nonempty.some_mem
  let f : Forgery y.G := ⟨rec0 y, [], [], forged 0, forged 0⟩
  let p : Prog (Call T) Call.Reply (Forgery y.G) := (fun _ => f) <$> script (keyPlay T)
  have e (i) : (layered (.ora (.f [])) p : Foe T).shadow i = (fun _ => f) <$> script (⟨.ora (.f []), (0 : Out)⟩ :: keyPlay T) :=
    (layered_shadow _ p i).trans (congrArg _ (funext fun r => (map_map _ (fun _ => f) _).symm))
  refine ⟨layered (.ora (.f [])) p, (keyPlay T).length, (keyPlay T).length + 1,
    ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (script_calls _ f _)⟩⟩,
    fun i => e i ▸ script_calls _ f _, fun i => e i ▸ script_calls _ f _, ?_⟩
  rw [show (layered (.ora (.f [])) p : Foe T).shadow = _ from funext e]
  exact wins_by (game T c) _ h₃ f h₀ (Goes.game c (.cons (x := .ora (.f [])) (r := (0 : Out)) (s' := st0 T) (mem_pure (toyTable T sess fun _ => 0) _)
    (goes_key (T := T) (sess := sess) (fips := fun _ => 0) hy))) h₂
theorem met : Met := by
  refine ⟨⟨⟨2, 2, 1⟩, le_rfl, le_rfl, by norm_num, le_rfl⟩, fun z hz => ?_⟩
  have part (n t : ℕ) (C : Finset (Fin n)) (a : #C ≤ t - 1) (b : t - 1 ≤ n) : ∃ D : Finset (Fin n), C ⊆ D ∧ #D = t - 1 :=
    (exists_subsuperset_card_eq (subset_univ C) a (by simpa using b)).imp fun _ h => ⟨h.1, h.2.2⟩
  have L (ℓ) (hl : ℓ ∈ lines.take 2) (C : Finset (Fin ℓ.n)) (h) (hh : h ∉ C) (a : #C ≤ ℓ.t - 1) (b : ℓ.t - 1 ≤ ℓ.n) :
      ∃ W : World ℓ.n, #W.C = #C ∧ MetBy (Open.signer ℓ W) := by
    obtain ⟨D, s, d⟩ := part ℓ.n ℓ.t C a b
    let F := toyF ((ℓ.vp1, 256), ℓ.vp2, 256) (fun _ => dvWidth) fun _ => 0
    exact ⟨toyWorld ℓ.n C h F, rfl, metBy (y := lineToy ℓ C h F) (lineToy_fit ℓ hl C h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..)
      (Open.signer ℓ _) (open_given ℓ _) ⟨D, d⟩ hh s⟩
  have M (ρ) (hl : ρ ∈ rows.take 2) (C : Finset (Fin ρ.n)) (h) (hh : h ∉ C) (a : #C ≤ ρ.t - 1) (b : ρ.t - 1 ≤ ρ.n) :
      ∃ W : World ρ.n, #W.C = #C ∧ MetBy (Masked.signer ρ W) := by
    obtain ⟨D, s, d⟩ := part ρ.n ρ.t C a b
    let F := toyF ((ρ.vp1, 256), ρ.vp2, 256) (fun _ => dvWidth) fun _ => 0
    exact ⟨toyWorld ρ.n C h F, rfl, metBy (y := rowToy ρ C h F) (rowToy_fit ρ hl C h F (fun _ _ => use_piece ..) fun _ _ _ => use_id ..)
      (Masked.signer ρ _) (masked_given ρ _) ⟨D, d⟩ hh s⟩
  simp only [sizes, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨⟨lines[1], by simp, rfl, rfl, L lines[1] (by simp [lines]) ({1} : Finset (Fin 3)) (0 : Fin 3) (notMem_singleton.2 (by decide : (0 : Fin 3) ≠ 1)) (by decide) (by decide)⟩,
      rows[1], by simp, rfl, rfl, M rows[1] (by simp [rows]) ({1} : Finset (Fin 3)) (0 : Fin 3) (notMem_singleton.2 (by decide : (0 : Fin 3) ≠ 1)) (by decide) (by decide)⟩
  · exact ⟨⟨lines[0], by simp, rfl, rfl, L lines[0] (by simp [lines]) ({1} : Finset (Fin 2)) (0 : Fin 2) (notMem_singleton.2 (by decide : (0 : Fin 2) ≠ 1)) (by decide) (by decide)⟩,
      rows[0], by simp, rfl, rfl, M rows[0] (by simp [rows]) ({1} : Finset (Fin 2)) (0 : Fin 2) (notMem_singleton.2 (by decide : (0 : Fin 2) ≠ 1)) (by decide) (by decide)⟩
  · exact ⟨⟨lines[0], by simp, rfl, rfl, L lines[0] (by simp [lines]) (∅ : Finset (Fin 2)) (0 : Fin 2) (notMem_empty _) (by decide) (by decide)⟩,
      rows[0], by simp, rfl, rfl, M rows[0] (by simp [rows]) (∅ : Finset (Fin 2)) (0 : Fin 2) (notMem_empty _) (by decide) (by decide)⟩
end Rime.Bound
