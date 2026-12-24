import LargeTables.Witness.Controls.SignerSteps

/-! # Controls on the marks: the overlap of signer sets, and items that are freed again -/
noncomputable section
namespace LargeTables.Witness.Controls
open Common Common.KeyOnly Finset Function Classical
open MoulinTables (Name Item Position KeyTest Row)
open MoulinTables.Witness (Steady top_coin)
open MoulinCores (Chal)

/-- All n + 1 holders stand on each panel, one of them signs, and a list holds one attempt. No party is corrupt. -/
abbrev few (n : ℕ) : Profile where
  N := n + 1
  f := 0
  T := 1
  T₁ := n + 1
  T₂ := n + 1
  chain := false
  wide _ _ := univ
  narrow _ _ := univ
  dev := (10 ^ 6, 10 ^ 6)
  rank _ _ j := j.castLE (by norm_num)
  Toss := Fin 32 → Fin 256
/-- All bounds on a profile hold but the one on two signer sets, which alone reads T. -/
def OkButOverlap (p : Profile) : Prop := ∃ T, Profile.Ok { p with T }
theorem few_ok {n : ℕ} (hn : n ≤ 255) : Profile.Ok { few n with T := n + 1 } := by
  have s₁ : Row.three.smooth₁ ≤ 10 ^ 11 := by norm_num [Row.smooth₁, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
  have s₂ : Row.three.smooth₂ ≤ 10 ^ 11 := by norm_num [Row.smooth₂, Row.step₂, Row.k₂, Row.n, q]
  have one : (1 : ℝ) ≤ (n + 1 - 0 : ℕ) := by simp
  exact ⟨by simp, ⟨by simp; omega, by simp, by simp⟩, fun _ => ⟨fun _ => by simp, fun _ => by simp⟩,
    ⟨by norm_num, by norm_num, by dsimp only; nlinarith, by dsimp only; nlinarith⟩, fun _ _ => Fin.castLE_injective (by norm_num)⟩
theorem one_ok : (few 0).Ok := few_ok (by norm_num)
/-- Party 0 holds the whole nonce of attempt a. -/
def points (n a : ℕ) : Split (few n) := ⟨fun X j i => if j = 0 then Row.three.k₁ * (X a).1 i else 0,
  fun X j i => if j = 0 then 2 * Row.three.k₂ * (X a).2 i else 0, 0, 0, 0, 0⟩
theorem points_sums (n a : ℕ) : (points n a).Sums ∅ a := fun _ => ⟨fun _ => by simp [points], fun _ => by simp [points]⟩
/-- A kit whose E_hi has its last value passes at each index. -/
theorem top_passes {κ : Kit} (h : κ.coin.2 = 123) (j : ℤ) : κ.Passes j := by simp only [Kit.Passes, h]; push_cast; omega
theorem sure_kit {p : Profile} (key : Key) (κ : Name) (V : Vault p) : ∃ r ∈ (Vault.answer key (.kit κ) V).support,
    ∃ K, r.2.kits = update V.kits κ K ∧ K.coin.2 = 123 := by
  obtain ⟨E, hE, e⟩ := top_coin
  simp only [Vault.answer, Kit.law, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff]
  exact ⟨_, ⟨_, ⟨0, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, E, hE, rfl⟩, rfl⟩, _, rfl, e⟩
variable {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal}
theorem shown_sure {p : Profile} {V : Vault p} {a κ : Name} (h : (V.kits κ).coin.2 = 123) (c : Chal) :
    shown key V c a κ = some (V.masks a + modq (scale c key.2.1)) := if_pos (top_passes h _)
/-- Two releases on one attempt show the difference of the shifts. -/
theorem two_shown {p : Profile} {V : Vault p} {a κ κ' : Name} {z z'} (h : shown key V c a κ = some z) (h' : shown key V c' a κ' = some z') :
    z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1) := by
  unfold shown at h h'
  split_ifs at h h'
  rw [← Option.some.inj h, ← Option.some.inj h', add_sub_add_left_eq_sub]

attribute [local irreducible] after
attribute [local simp] made soften Book.setMarks Book.note soft fresh alone Listing.all MoulinTables.Listing.items points_sums

/-- One attempt and two kits. -/
def stock₁ {p : Profile} : List (Memory p → Call p) := [fun _ => .key, fun _ => .nonce 0, fun _ => .kit 0, fun _ => .kit 1]
/-- What the runs on this stock show, if the rest of the script has the attempt tested on both kits. -/
theorem twice {p : Profile} {T} {rest : List (Memory p → Call p)} (hk : KeyTest key.2)
    (h : ∀ V, Ends H key (fun o V' => Alike V V' ∧ o.1.outs = [shown key V' c 0 0, shown key V' c' 0 1]) (after T 1 rest {}
      (soften T (made (.kit 1) (soften T (made (.kit 0) (soften T (made (.attempt 0) { key := some key.pub, keyed := True }))))))) V) :
    let run := fixed H ((aroundBy T 1 (script (stock₁ ++ rest) {})).serve (keeper key) {})
    (∀ r ∈ run.support, ∀ z z', r.1.1.outs = [some z, some z'] → z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ z z', r.1.1.outs = [some z, some z'] := by
  have e : aroundBy T 1 (script (stock₁ ++ rest) {}) = after T 1 (stock₁ ++ rest) {} {} := by unfold after; rfl
  rw [fixed_serve, e]
  simp only [stock₁, List.cons_append, List.nil_append]
  constructor
  · change Ends H key (fun (o : Memory p × Book p) _ => ∀ z z', o.1.outs = [some z, some z'] →
      z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_kit (by simp) fun _ => on_kit (by simp) fun V => (h V).mono ?_)
    rintro o V' ⟨-, h⟩ z z' e
    rw [h, List.cons.injEq, List.cons.injEq] at e
    exact two_shown e.1 e.2.1
  · change Reaches H key (fun (o : Memory p × Book p) _ => ∃ z z', o.1.outs = [some z, some z']) _ _
    obtain ⟨r₀, h₀⟩ := (Vault.answer key (.nonce 0) ({} : Vault p)).support_nonempty
    obtain ⟨r₁, h₁, K₁, e₁, t₁⟩ := sure_kit key 0 r₀.2
    obtain ⟨r₂, h₂, K₂, e₂, t₂⟩ := sure_kit key 1 r₁.2
    refine at_key hk (at_nonce (by simp) h₀ (at_kit (by simp) h₁ (at_kit (by simp) h₂ ((h r₂.2).mono ?_).reaches)))
    rintro o V' ⟨a, h⟩
    exact ⟨_, _, by rw [h, shown_sure (by simp [a.2.2, e₂, e₁, t₁]), shown_sure (by simp [a.2.2, e₂, t₂])]⟩

/-! ## Two signer sets with no common party -/
/-- Both parties take the attempt. Each signs it alone, on a kit and a coin of its own. -/
def apartLists (m m' : Bytes) : List (Memory (few 1) → Call (few 1)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .commit 0 (points 1 0), fun _ => .hold 0 (.attempt 0), fun _ => .hold 1 (.attempt 0),
    fun _ => .take 0 0 0, fun _ => .take 1 0 0, fun _ => .hold 0 (.kit 0), fun _ => .hold 1 (.kit 1), fun _ => .hold 0 (.coin 0),
    fun _ => .hold 1 (.coin 1)] ++ (serve 0 m 0 0 0 ++ (fun _ => .ask 0) :: (serve 1 m' 1 0 1 ++ [fun _ => .ask 1]))
/-- **Control.** Two holders, none corrupt, and each signs alone, so 2T - M = f. All other bounds on a profile hold. Fix the hash and a key that passes its test,
and let two messages have the challenges c and c'. Beside the true holders and the true vault, a script has one attempt tested under both. Where both tests
pass, the two releases show (c - c') s₁, and some end of the run has both pass. -/
theorem apart_shows (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : OkButOverlap (few 1) ∧
    let run := fixed H ((around ∅ 1 (script (stock₁ ++ apartLists m m') {})).serve (keeper key) {})
    (∀ r ∈ run.support, ∀ z z', r.1.1.outs = [some z, some z'] → z - z' = modq (scale c key.2.1) - modq (scale c' key.2.1)) ∧
    ∃ r ∈ run.support, ∃ z z', r.1.1.outs = [some z, some z'] := by
  refine ⟨⟨_, few_ok (by norm_num)⟩, ?_⟩
  rw [← aroundBy_false]
  refine twice hk fun V => ?_
  simp only [apartLists, List.cons_append, List.nil_append, soften_false]
  refine on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => on_commit (by simp) ?_
  refine on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) ?_)))
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))
  simp only [soften_false]
  refine on_serve hc (by simp) fun V₃ B₃ m₃ s₃ h₃ o₃ _ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
  refine on_ask (a := 0) (κ := 0) r c (by simp [h₃.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
  refine on_serve hc' (by simp [h₃.key, h₃.took, h₃.others 1 _ (by decide)]) fun V₄ B₄ m₄ s₄ h₄ o₄ _ => ?_
  obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
  refine on_ask (a := 0) (κ := 1) r' c' (by simp [h₄.key, h₃.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
  rw [after_nil]
  exact ends_pure ⟨((a₁.trans a₂).trans s₃).trans s₄, by simp [o₄, o₃, s₄.shown]⟩

end LargeTables.Witness.Controls
