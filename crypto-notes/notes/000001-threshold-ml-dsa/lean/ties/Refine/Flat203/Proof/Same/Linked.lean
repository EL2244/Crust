-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Boolean
import Refine.Flat203.Proof.Same.HeldAbs
import Refine.Flat203.Proof.Same.MuValue
import Refine.Flat203.Proof.Own.Mu
/-! # The zerocheck of the whole forms -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Iop.Fields (K)
open Aggregate.Flat (cat Digested)
variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop}

/-- The sample of the code stands for a point on slots and words, with a value. -/
def SampleOf (n : ℕ) : Option claims.Sample → Option ((ℕ → L) × L) → Prop
  | none, none => True
  | some x, some y => SampleIs x n 13 y.1 (drop n y.1) y.2
  | _, _ => False

omit X in
theorem whole_carry {S : Digested} {l : link.BitClaim} {l₀ : Inner.Link L} (hl : PlanesIs l S.n l₀) {u : claims.Sample}
    {cs cw : ℕ → L} (hu : SampleIs u S.n 4 cs cw (onMu S cs cw).val) {sample : Option claims.Sample}
    {y : Option ((ℕ → L) × L)} (hy : SampleOf S.n sample y) : CarryIs (constants S twist) S.n (wholeCarry S l₀ (onMu S cs cw) y
      (linksWords S.n (l₀.val, l₀.pl) (some ((onMu S cs cw).val, (onMu S cs cw).pl))) twist) l (some u) sample none := by
  obtain ⟨wp, bp, ⟨h1, h2, h3, h4⟩, hw⟩ := hl
  refine ⟨rfl, ?_, ⟨h1, h4⟩, fun _ e => ?_, fun x e => ?_, fun al p lw column a5 h5 h6 h7 => ?_, fun q row _ => value_none row,
    rfl, rfl⟩
  · cases sample <;> cases y <;> first | rfl | exact hy.elim
  · cases e; exact ⟨hu.1, hu.2.2⟩
  · cases e
    cases y with
    | none => exact hy.elim
    | some y => exact ⟨hy.1, hy.2.2⟩
  · refine WP.spec_mono (known_spec (fixed_constants S) (cw := cw) (sw := drop S.n (y.elim 0 (·.1))) l _ sample lw column a5 h2 h3
      (fun _ e => by cases e; exact ⟨hu.2.1, Nat.one_lt_two⟩) (fun x e => ?_) h5 Nat.two_pos h7) fun r hr => ?_
    · cases e
      cases y with
      | none => exact hy.elim
      | some y => exact hy.2.1
    · have h6' : toL a5 = al 5 := h6
      rw [hr, wholeCarry]
      simp only [Forms.linkWeight_planes l₀ hw, Forms.linkWeight_mu (onMu S cs cw) rfl, h6', Bool8.sampleWeight, constants, drop]
      cases sample <;> cases y <;> first | exact hy.elim | (simp; ring)

theorem linked_verify_spec {st : statement.held.Statement} {dig : Bool} {S : Digested} (hX : Files X) (hst : StIs st dig S)
    {l : link.BitClaim} {l₀ : Inner.Link L} (hl : PlanesIs l S.n l₀) {sample : Option claims.Sample}
    {y : Option ((ℕ → L) × L)} (hy : SampleOf S.n sample y) (h : Rep c (a + room S.n) k tr s m)
    (hk : wE * (S.n + 4) ≤ afterSub k) : boolean.linked.verify tr st l sample ⦃ r tr' =>
      Agrees (Rep c a (cap - wE)) m (fun x o => ClaimIs x S.n o) r tr' (wholeBoolean (tape c) S twist l₀ y
        (fun l₁ => linksWords S.n (l₀.val, l₀.pl) (some (l₁.val, l₁.pl))) gm gz gk s) ⦄ := by
  show boolean.linked.verify tr st l sample ⦃ o => Agrees (Rep c a (cap - wE)) m (fun x o => ClaimIs x S.n o) o.1 o.2 _ ⦄
  unfold boolean.linked.verify wholeBoolean
  have hn := hst.pin.n
  have h10 : S.n ≤ 10 := by
    have := hst.pin.sizes
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    omega
  have hs : S.s ≤ 2 ^ S.n := (Nat.le_add_right _ _).trans hst.pin.slots.2
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ _ _ => True) (grind_m h) ?_
    (by rintro ⟨_, _⟩ _ rfl; simp [branch_err, residual_err])
  rintro ⟨_, tr1⟩ _ _ s m rfl - h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.seq (es_draw (k := wE * 4) _ hn (h.mono le_rfl (le_trans (by rw [Nat.mul_add, Nat.add_comm]) hk))) ?_
  rintro ⟨slot, tr2⟩ cs s m hcs h
  simp only [uncurry_apply_pair]
  refine Returns.seq (es_draw (k := 0) (n := 4) _ (by simp [global_simps]) (h.mono le_rfl (by rw [Nat.zero_add]))) ?_
  rintro ⟨word, tr3⟩ cw s m hcw h
  simp only [uncurry_apply_pair]
  refine WP.spec_bind (mu_value_spec st.mu _ _ (by omega) (hst.mu.1 ▸ hs) hst.mu.2 (deref_val slot ▸ hcs) (deref_val word ▸ hcw))
    fun v hv => ?_
  rw [hst.mu.1] at hv
  simp only [statement.held.Statement.count, bind_tc_ok]
  have := half_spec (tr := tr3) hX (fixed_constants S) st.pin.n st.indices.len (by omega) (show _ = S.s by simpa using hst.count) (hn ▸ hs)
    (hn ▸ whole_carry hl (u := ⟨slot, word, v⟩) ⟨hcs, hcw, hv⟩ hy) (hn ▸ h)
  rw [hn] at this
  exact WP.spec_mono this fun ⟨_, _⟩ h => h

end Refine.Flat203.Code
