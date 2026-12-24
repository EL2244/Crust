import MoulinTables.Witness.Small
import MoulinTables.Proof.Shifts

/-! # Control: a kit that masks again -/
noncomputable section
namespace MoulinTables.Witness
open Common Common.KeyOnly Common.Negacyclic Finset Function Classical
open MoulinCores (Chal)
variable {H : Bytes → Out} {key : Key} {m m' m'' : Bytes} {c c' c'' : Chal}

/-- A script only adds to the replies of its asks. -/
theorem outs_grow {p : Profile} {forget C' Q} (l : List (Memory → Call p)) (a : Memory) (B : Book p) (V : Vault p) :
    Ends H key (fun o _ => a.outs <+: o.1.outs) (after forget C' Q l a B) V := by
  induction l generalizing a B V with
  | nil => exact ends_pure List.prefix_rfl
  | cons x l ih =>
    rw [after_cons]
    refine ends_bind fun r _ => (ih _ _ _).mono fun o _ h => List.IsPrefix.trans ?_ h
    unfold Memory.note
    split
    exacts [List.prefix_rfl, List.prefix_rfl, List.prefix_append _ _, List.prefix_rfl]

/-- Three attempts and three kits. -/
def remaskStock : List (Memory → Call (few 0)) :=
  [fun _ => .key, fun _ => .nonce 0 0, fun _ => .nonce 1 0, fun _ => .nonce 2 0, fun _ => .kit 0 0, fun _ => .kit 1 0, fun _ => .kit 2 0]
/-- Three lists that end with attempt 2 and kit 2. In the first two, the first position is asked for and reclaimed on. -/
def remaskLists (m m' m'' : Bytes) : List (Memory → Call (few 0)) :=
  [fun _ => .coin 0, fun _ => .coin 1, fun _ => .coin 2, fun _ => .commit 0 (points 0), fun _ => .commit 1 (points 0), fun _ => .commit 2 (points 0),
    fun _ => .hold 0 (.attempt 0), fun _ => .hold 0 (.attempt 1), fun _ => .hold 0 (.attempt 2), fun _ => .take 0 0 0, fun _ => .take 0 1 0,
    fun _ => .take 0 2 0, fun _ => .hold 0 (.kit 0), fun _ => .hold 0 (.kit 1), fun _ => .hold 0 (.kit 2), fun _ => .hold 0 (.coin 0),
    fun _ => .hold 0 (.coin 1), fun _ => .hold 0 (.coin 2)] ++ (serve 0 m 0 [(0, 0), (2, 2)] ++ (fun _ => .ask 0) :: (fun _ => .reclaim 0 0 0) ::
    (serve 0 m' 1 [(1, 1), (2, 2)] ++ (fun _ => .ask 1) :: (fun _ => .reclaim 0 1 0) :: (serve 0 m'' 2 [(2, 2)] ++ [])))

attribute [local irreducible] after
attribute [local simp] made soften Book.setMarks Book.note Book.leave Book.In soft fresh alone Listing.items points_sums

/-- A book in which the one party holds all nine items as free. -/
structure Stocked (key : Key) (B : Book (few 0)) : Prop where
  key : B.key = some key.pub
  took : ∀ a, B.took 0 a = 0
  free : ∀ a < 3, B.mark 0 (.attempt a) = some .free ∧ B.mark 0 (.kit a) = some .free ∧ B.mark 0 (.coin a) = some .free

theorem remask_serves (hc : Steady H key m c) (hc' : Steady H key m' c') (hc'' : Steady H key m'' c'') {V : Vault (few 0)} {B : Book (few 0)}
    (h : Stocked key B) : Ends H key (fun o V' => Same V V' ∧ ((∃ z z', o.1.outs = [some z, some z']) ↔
      shown key V c ⟨0, 0, 0⟩ ≠ none ∧ shown key V c' ⟨1, 0, 1⟩ ≠ none) ∧ ((∃ z z', o.1.outs = [some z, some z']) →
        ∃ D D', o.1.all = [D, number key V c ⟨2, 0, 2⟩, D', number key V c' ⟨2, 0, 2⟩, number key V c'' ⟨2, 0, 2⟩]) ∨
      ¬ (∃ z z', o.1.outs = [some z, some z']) ∧ (shown key V c ⟨0, 0, 0⟩ = none ∨ shown key V c' ⟨1, 0, 1⟩ = none))
      (after true ∅ 3 (serve 0 m 0 [(0, 0), (2, 2)] ++ (fun _ => .ask 0) :: (fun _ => .reclaim 0 0 0) ::
        (serve 0 m' 1 [(1, 1), (2, 2)] ++ (fun _ => .ask 1) :: (fun _ => .reclaim 0 1 0) :: (serve 0 m'' 2 [(2, 2)] ++ []))) {} B) V := by
  obtain ⟨a₀, b₀, c₀⟩ := h.free 0 (by norm_num)
  obtain ⟨a₁, b₁, c₁⟩ := h.free 1 (by norm_num)
  obtain ⟨a₂, b₂, c₂⟩ := h.free 2 (by norm_num)
  refine on_serve hc (by simp [h.key, h.took, a₀, b₀, c₀, a₂, b₂]) fun V₃ B₃ m₃ s₃ h₃ o₃ t₃ => ?_
  obtain ⟨r, e, r₁, r₂, r₃, r₄, r₅⟩ := h₃.record
  obtain ⟨o, l₁, l₂, l₃⟩ := h₃.list
  have x₁ := h₃.attempts ⟨2, 0, 2⟩ (by simp)
  have x₂ := h₃.kits ⟨2, 0, 2⟩ (by simp)
  have x₃ := h₃.rest (.attempt 1) (by simp) (by simp)
  have x₄ := h₃.rest (.kit 1) (by simp) (by simp)
  have x₅ := h₃.rest (.coin 1) (by simp) (by simp)
  have x₆ := h₃.rest (.coin 2) (by simp) (by simp)
  simp only [alone] at l₁ x₁ x₂
  refine on_ask r ⟨0, 0, 0⟩ c (by simp [h₃.key, h.key, e, r₁, r₂, r₃, r₄, r₅, s₃.number]) ?_
  rw [s₃.shown]
  cases z : shown key V c ⟨0, 0, 0⟩ with
  | none => exact (outs_grow _ _ _ _).mono fun o _ g => .inr ⟨fun ⟨_, _, e⟩ => by simp [e, o₃] at g, .inl rfl⟩
  | some z' =>
    refine on_reclaim o (by simp [h₃.key, h.key, l₁, l₂, l₃, r₁, r₄]) ?_
    refine on_serve hc' (by simp [h₃.key, h.key, h₃.took, h.took, x₁, x₂, x₃, x₄, x₅, l₂, a₁, b₁, c₁]) fun V₄ B₄ m₄ s₄ h₄ o₄ t₄ => ?_
    obtain ⟨r', e', r₁', r₂', r₃', r₄', r₅'⟩ := h₄.record
    obtain ⟨o', l₁', l₂', l₃'⟩ := h₄.list
    have y₁ := h₄.attempts ⟨2, 0, 2⟩ (by simp)
    have y₂ := h₄.kits ⟨2, 0, 2⟩ (by simp)
    have y₃ := h₄.rest (.coin 2) (by simp) (by simp)
    simp only [alone] at l₁' y₁ y₂
    refine on_ask r' ⟨1, 0, 1⟩ c' (by simp [h₄.key, h₃.key, h.key, e', r₁', r₂', r₃', r₄', r₅', s₄.number]) ?_
    rw [s₄.shown, s₃.shown]
    cases w : shown key V c' ⟨1, 0, 1⟩ with
    | none => exact (outs_grow _ _ _ _).mono fun o _ g => .inr ⟨fun ⟨_, _, e⟩ => by simp [e, o₄, o₃] at g, .inr rfl⟩
    | some w' =>
      refine on_reclaim o' (by simp [h₄.key, h₃.key, h.key, l₁', l₂', l₃', r₁', r₄']) ?_
      refine on_serve hc'' (by simp [h₄.key, h₃.key, h.key, h₄.took, h₃.took, h.took, y₁, y₂, y₃, x₆, c₂, l₂']) fun V₅ B₅ m₅ s₅ _ o₅ t₅ => ?_
      rw [after_nil]
      exact ends_pure (.inl ⟨(s₃.trans s₄).trans s₅, by simp [o₅, o₄, o₃], fun _ => ⟨_, _, by simp [t₅, t₄, t₃, s₄.number, s₃.number]; exact ⟨rfl, rfl⟩⟩⟩)

set_option maxHeartbeats 400000 in
theorem remask_lists (hc : Steady H key m c) (hc' : Steady H key m' c') (hc'' : Steady H key m'' c'') (V : Vault (few 0)) :
    Ends H key (fun o V' => (shown key V c ⟨0, 0, 0⟩ ≠ none → shown key V c' ⟨1, 0, 1⟩ ≠ none → ∃ z z', o.1.outs = [some z, some z']) ∧
      ((∃ z z', o.1.outs = [some z, some z']) → V'.nonces = V.nonces ∧
        ∃ D D', o.1.all = [D, number key V c ⟨2, 0, 2⟩, D', number key V c' ⟨2, 0, 2⟩, number key V c'' ⟨2, 0, 2⟩])) (after true ∅ 3 (remaskLists m m' m'') {}
      (soften true (made (.kit 2) (soften true (made (.kit 1) (soften true (made (.kit 0) (soften true (made (.attempt 2) (soften true
        (made (.attempt 1) (soften true (made (.attempt 0) { key := some key.pub, keyed := True }))))))))))))) V := by
  simp only [remaskLists, List.cons_append, List.nil_append]
  refine on_coin (by simp) fun V₀ a₀ => on_coin (by simp) fun V₁ a₁ => on_coin (by simp) fun V₂ a₂ => ?_
  refine on_commit (by simp) (on_commit (by simp) (on_commit (by simp) ?_))
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_take (by simp) (on_take (by simp) (on_take (by simp) ?_)))))
  refine on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) (on_hold (by simp) ?_)))))
  have n : V₂.nonces = V.nonces := by rw [a₂.1, a₁.1, a₀.1]
  have k : V₂.kits = V.kits := by rw [a₂.2, a₁.2, a₀.2]
  have sh (c x) : shown key V₂ c x = shown key V c x := by
    have : V₂.Passes key x c = V.Passes key x c := by simp only [Vault.Passes, n, k]
    rw [shown, shown, this, n]
  have nu (c x) : number key V₂ c x = number key V c x := by simp only [number, n, k]
  refine (remask_serves hc hc' hc'' ⟨by simp, fun a => by simp, fun a ha => ?_⟩).mono ?_
  · interval_cases a <;> simp
  · rintro o V' (⟨s, i, h⟩ | ⟨no, h⟩) <;> simp only [sh, nu] at *
    · exact ⟨fun x y => i.2 ⟨x, y⟩, fun g => ⟨s.1.trans n, h g⟩⟩
    · exact ⟨fun x y => (h.elim x y).elim, fun g => absurd g no⟩

/-- `T(c) + T(-c) - 2 T(0) = 2 g₀ (‖c s₁‖² + 12 ‖c s₂‖²)`. -/
theorem three_statistics {n : ℕ} (s : Pair) (x : Nonce n) (c : Chal) : statistic s x c + statistic s x (-c) - 2 * statistic s x 0 =
    2 * Row.three.gain * (∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 : ℤ) := by
  have a := square_gram c s
  have b := square_gram (-c) s
  have z := square_gram 0 s
  have e (c : Chal) : shift (-c) s = -shift c s := Prod.ext (by simp [shift, neg_scale]) (by simp [shift, neg_scale])
  have e₀ : shift 0 s = 0 := Prod.ext (by simp [shift, zero_scale]) (by simp [shift, zero_scale])
  simp only [e, e₀, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_sq, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] at b z
  simp only [statistic, ← a, ← b, ← z, Pi.neg_apply, Pi.zero_apply, Int.cast_neg, neg_mul, sum_neg_distrib]
  simp; ring
/-- Modulo `P`, the value `2 g₀ x` fixes an integer `x` in `[0, 3140²]`. -/
theorem length_is_fixed {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ 3140 ^ 2) (hy : 0 ≤ y ∧ y ≤ 3140 ^ 2)
    (h : (2 * Row.three.gain * x : Fp) = 2 * Row.three.gain * y) : x = y := by
  have g : Row.three.gain = 58520 := by decide +kernel
  have : ((117040 * x : ℤ) : Fp) = ((117040 * y : ℤ) : Fp) := by rw [g] at h; push_cast at h ⊢; linear_combination h
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this
  have p : ((prime : ℕ) : ℤ) = 506115506930881 := by norm_num [prime, q]
  rw [p] at this; omega

/-- Control: on a profile in bounds with one holder, let the signer forget the mark *masked*, so that a reclaim after a pass frees a kit that has masked.
Fix the hash and a key that passes its test, and let three messages have the challenges `c`, `c'` and `c''`. Beside the true vault, a script has one kit mask
one nonce under all three. Where the two first positions pass, it sees `T(c) - T(c')`, and for `c' = -c` and `c'' = 0` the value
`2 g₀ (‖c s₁‖² + 12 ‖c s₂‖²)` of the key. Some end of the run has both pass. -/
theorem remask_shows (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') (hc'' : Steady H key m'' c'') : (few 0).Ok ∧
    let run := fixed H ((aroundBy true ∅ 3 (script (remaskStock ++ remaskLists m m' m'') {})).serve (keeper key) {})
    (∀ r ∈ run.support, (∃ z z', r.1.1.outs = [some z, some z']) → ∃ E E' D D' D'', r.1.1.all = [E, D, E', D', D''] ∧
      D - D' = statistic key.2 (r.2.nonces 2) c - statistic key.2 (r.2.nonces 2) c' ∧ (c' = -c → c'' = 0 → D + D' - 2 * D'' =
        2 * Row.three.gain * (∑ i, (shift c key.2).1 i ^ 2 + 12 * ∑ i, (shift c key.2).2 i ^ 2 : ℤ))) ∧
    ∃ r ∈ run.support, ∃ z z', r.1.1.outs = [some z, some z'] := by
  refine ⟨one_ok, ?_⟩
  have e : aroundBy true ∅ 3 (script (remaskStock ++ remaskLists m m' m'') {}) = after true ∅ 3 (remaskStock ++ remaskLists m m' m'') {} {} := by
    unfold after; rfl
  rw [fixed_serve, e]
  simp only [remaskStock, List.cons_append, List.nil_append]
  constructor
  · change Ends H key (fun (o : Memory × Book (few 0)) V => (∃ z z', o.1.outs = [some z, some z']) → ∃ E E' D D' D'', o.1.all = [E, D, E', D', D''] ∧
      D - D' = statistic key.2 (V.nonces 2) c - statistic key.2 (V.nonces 2) c' ∧ (c' = -c → c'' = 0 → D + D' - 2 * D'' =
        2 * Row.three.gain * (∑ i, (shift c key.2).1 i ^ 2 + 12 * ∑ i, (shift c key.2).2 i ^ 2 : ℤ))) _ _
    refine on_key hk (on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_nonce (by simp) fun _ => on_kit (by simp) fun _ =>
      on_kit (by simp) fun _ => on_kit (by simp) fun V => (remask_lists hc hc' hc'' V).mono ?_)
    rintro o V' ⟨-, h⟩ g
    obtain ⟨n, E, E', h⟩ := h g
    refine ⟨E, E', _, _, _, h, by simp only [number, n]; ring, ?_⟩
    rintro rfl rfl
    rw [← three_statistics key.2 (V.nonces 2)]; simp only [number]; ring
  · change Reaches H key (fun (o : Memory × Book (few 0)) _ => ∃ z z', o.1.outs = [some z, some z']) _ _
    obtain ⟨r₀, h₀⟩ := (Vault.answer key (.nonce 0 0) ({} : Vault (few 0))).support_nonempty
    obtain ⟨r₁, h₁⟩ := (Vault.answer key (.nonce 1 0) r₀.2).support_nonempty
    obtain ⟨r₂, h₂⟩ := (Vault.answer key (.nonce 2 0) r₁.2).support_nonempty
    obtain ⟨r₃, h₃, -, K₃, e₃, t₃⟩ := sure_kit key 0 0 r₂.2
    obtain ⟨r₄, h₄, -, K₄, e₄, t₄⟩ := sure_kit key 1 0 r₃.2
    obtain ⟨r₅, h₅, -, K₅, e₅, -⟩ := sure_kit key 2 0 r₄.2
    refine at_key hk (at_nonce (by simp) h₀ (at_nonce (by simp) h₁ (at_nonce (by simp) h₂ (at_kit (by simp) h₃ (at_kit (by simp) h₄
      (at_kit (by simp) h₅ ((remask_lists hc hc' hc'' r₅.2).mono ?_).reaches))))))
    rintro o V' ⟨h, -⟩
    exact h (by rw [shown_sure (by simp [e₅, e₄, e₃, t₃])]; simp) (by rw [shown_sure (by simp [e₅, e₄, t₄])]; simp)

end MoulinTables.Witness
