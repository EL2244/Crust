import Aggregate.Circuit.Proof.Fidelity.Bool
import Aggregate.Unregistered.Proof.Fidelity.BoolClose
open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot

namespace Aggregate.Iop.Fidelity.BoolHalf.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner Aggregate.Iop.Fidelity.Tree
open Aggregate.Iop.Inner.Any (linkBase linkLen)

section
variable {K R E : Type} [Field K] [Field R] [Field E] [Algebra K R] [Algebra K E]
  {X : Model K R} {φ : R →ₐ[K] E} {σ : ℕ → K} {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K E} {y : R}

theorem has_append {a b : List (Lc R)} {n m : ℕ} {f g : ℕ → E} (ha : Has φ σ a n f) (hb : Has φ σ b m g) :
    Has φ σ (a ++ b) (n + m) fun k => if k < n then f k else g (k - n) := by
  refine ⟨by rw [List.length_append, ha.1, hb.1], fun k hk => ?_⟩
  beta_reduce
  split_ifs with h
  · rw [vals_left (ha.1 ▸ h), ha.2 k h]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
    rw [Nat.add_sub_cancel_left, ← hb.2 j (by omega), ← ha.1, vals_right]

theorem has_self (l : List (Lc R)) {n : ℕ} (h : l.length = n) : Has φ σ l n (vals φ σ l) := ⟨h, fun _ _ => rfl⟩

theorem has_take {l : List (Lc R)} {n : ℕ} {f : ℕ → E} (h : Has φ σ l n f) (k : ℕ) (hk : k ≤ n) :
    Has φ σ (l.take k) k f :=
  ⟨by rw [List.length_take, h.1]; omega, fun i hi => (congrArg φ (evs_take hi)).trans (h.2 i (by omega))⟩

theorem has_drop {l : List (Lc R)} {n : ℕ} {f : ℕ → E} (h : Has φ σ l n f) (a b : ℕ) (hab : a + b = n) :
    Has φ σ (l.drop a) b (drop a f) :=
  ⟨by rw [List.length_drop, h.1]; omega, fun i hi => (congrArg φ (evs_drop _ _ i)).trans (h.2 _ (by omega))⟩

variable [Fintype E]

theorem t_finish (L : Laws X lb) (F : FitsR X C (B.pull y)) (hy : φ y = B.Y) (n lr0 : ℕ)
    (eval : ℕ → List (Lc R) → List (Lc R) → M R (Lc R))
    (h0 : ∀ q ps pj, Spec X σ (eval q ps pj) fun _ => True) (a : Fin 4 → Link R) (tau p1w : List (Lc R))
    (value count : Lc R) :
    SpecT X σ (finish X.O lb C n eval (a 0) (a 1) (a 2) (a 3) tau p1w value count) fun m c m' =>
      c.zo.length = n ∧ c.pt.length = 23 ∧ c.zc.length = 20 ∧
      ∀ (l : Fin 4 → Inner.Link E) (p₁ : ℕ → E), (∀ q, Has φ σ (a q).tau n (l q).pl) → Has φ σ tau n p₁ →
        (∀ q, (l q).val = Walk.val φ σ (a q).value) → (∀ q, (a q).base = linkBase q ∧ (a q).logLen = linkLen q) →
        (∀ q : Fin 4, Extends X φ σ (linkLen q) (eval q) (l q)) → Has φ σ p1w 17 (drop n p₁) →
        Holds X σ count B.s → ∃ zo, Has φ σ c.zo n zo ∧
        Runs X (Inner.Any.boolean B n lr0 l p₁ (Walk.val φ σ value)) (steps X φ n) m (ending φ σ n lr0 zo c) m' := by
  refine monoT (bindT (t_links L Transcript.steps _) fun _ =>
    bindT (t_zerocheck Transcript.steps L F hy n lr0 a tau value) fun Z =>
      t_closing Transcript.steps L F hy n lr0 eval h0 a p1w count Z) ?_
  rintro - m c m' ⟨_, m1, hs, Z, m2, ⟨lz, hz⟩, e, lp, lc, hc⟩
  refine ⟨e ▸ lz, lp, lc, fun l p₁ a0 a2 v0 b0 e0 hq hn => ?_⟩
  obtain ⟨z, rt, zo, zt, zy, hZ, hk⟩ := hz l p₁ a0 a2 v0
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, (a0 _).1] at hs
  rw [show 6 + 4 * n + (6 + 4 * n + (6 + 4 * n + (6 + 4 * n + 0))) = 4 * (6 + 4 * n) by ring] at hs
  exact ⟨zo, e ▸ hZ.zo, hs.runs (hk _ _ (hc l _ z rt zo zt zy hZ b0 e0 hq hn))⟩

end

theorem half_steps : HalfStepsStmt := by
  intro K R E _ _ _ _ _ _ _ X φ N B n lr0 l p₁ v₁
  have six : LawU (4 * 6) fun ws : List K => headed (elems X φ ws) :=
    (N.lawU_vec 6).map (Fin.consEquiv fun _ : Fin 6 => E).symm
  refine .skip _ (.drawE (N.lawU_vec _) fun _ => .msg _ _ fun _ => .drawE six fun _ =>
    .bind (follows_of N _ _ (by simp)) fun _ => .msgE fun _ => follows_chk <|
    .bind (follows_of N _ _ (by simp)) fun _ => .bind (follows_of N _ _ (by simp)) fun _ =>
    .msgE fun _ => follows_chk ?_)
  exact .drawE (N.lawU_vec _) fun _ => .bind (follows_of N _ _ (by simp)) fun _ => .msgE fun _ =>
    follows_chk <| .bind (follows_of N _ _ (by simp)) fun _ => .msgE fun _ => follows_chk <|
    .drawE N.lawU_first fun _ => .ret _

open Aggregate.Iop.Fields in
theorem fits_words {R : Type} [Field R] [Algebra K R] (X : Model K R)
    (hw : ∀ n < 2 ^ 64, X.wd n = Fields.word n) (S : Any.Digested) :
    FitsR X (words X.O) (S.bool8.pull (X.O.y 1)) := by
  refine ⟨ck_any hw (by norm_num), ?_, ?_, ?_, fun k hk => ?_, rfl, fun k hk => ?_, fun z hz => ?_⟩
  · show _ = algebraMap K R (cb 8)
    rw [points.2.2.1]; exact ck_any hw (by norm_num)
  · show _ = algebraMap K R (cb 16)
    rw [cb_16]; exact ck_any hw (by norm_num)
  · show _ = algebraMap K R (cb 32 / (1 + cb 32))
    rw [← r0_K]; exact ck_any hw (by norm_num)
  · refine (ck_any hw ((by decide : ∀ k < 5, dW k < 2 ^ 64) k hk)).trans ?_
    rw [d_K k hk, map_div₀, map_mul, map_pow, map_pow, map_pow]; rfl
  · rw [whatC_any hw _ _ hk, step_K k hk, map_one]
  · rw [hw _ (Nat.pow_lt_pow_right (by norm_num) hz)]; exact word_two_pow hz

theorem half_sound : HalfStmt := by
  intro R P G _ _ X lb φ σ Y Z T hr hk hm hY
  have F := fits_words X T.word Z
  have hy : φ (X.O.y 1) = Z.bool8.Y := by rw [T.limb 1 (by norm_num), pow_one]; rfl
  have other : ∀ (links : List (Top.Link R)) s cnt w Φ, (∀ a b c d, links ≠ [a, b, c, d]) →
      SpecT X σ (boolean X.O lb (words X.O) Z.pins.n Z.pins.lr0 s links cnt w) Φ := by
    intro links s cnt w Φ h
    unfold boolean
    split
    · exact absurd rfl (h _ _ _ _)
    · exact monoT (bindT (liftT (spec_need false)) fun _ => pureT _) fun _ _ _ _ ⟨_, _, ⟨h, _⟩, _⟩ =>
        absurd h (by simp)
  have four := fun (s : Top.Session R) a b c d cnt (w : ℕ → _ → _ → M R (Lc R))
      (hw : ∀ q ps pj, Spec X σ (w q ps pj) fun _ => True) =>
    bindT (liftT (spec_need (X := X) (σ := σ) (a.tau.length == Z.pins.n && b.tau.length == Z.pins.n &&
      c.tau.length == Z.pins.n && d.tau.length == Z.pins.n &&
      s.bind.tau.length == Z.pins.n && s.bind.pJ.length == 17))) fun _ =>
    bindT (t_finish T.laws F hy Z.pins.n Z.pins.lr0 w hw ![ofTop a, ofTop b, ofTop c, ofTop d]
      s.bind.tau s.bind.pJ s.bind.value cnt) fun x =>
    pureT (⟨⟨.eq ((x.pt.take 17).drop Z.pins.lr0), .eq (x.pt.drop 17), x.zo ++ x.pt.take Z.pins.lr0, x.v⟩,
      ⟨x.zc, ownPoint (x.pt.take 17) 8 ++ [[]] ++ x.pt.drop 17, x.lam, x.sig⟩,
      ⟨x.zc, ownPoint (x.pt.take 17) 7 ++ [[], one X.O] ++ x.pt.drop 17, x.lam, x.block⟩⟩ : Top.Any.Closed R)
  refine ⟨?_, ?_⟩
  swap
  · rw [Top.Any.LeavesTwo, hY]
    intro s links cnt w hw
    by_cases h : ∃ a b c d, links = [a, b, c, d]
    swap
    · exact other links s cnt w _ fun a b c d e => h ⟨a, b, c, d, e⟩
    obtain ⟨a, b, c, d, rfl⟩ := h
    refine monoT (four s a b c d cnt w hw) ?_
    rintro - m _ _ ⟨_, _, -, x, _, ⟨-, lp, lc, -⟩, rfl, rfl⟩
    exact ⟨lc, rfl, rfl, x.pt.take 17, x.pt.drop 17, by simp [lp], by simp [lp], rfl, rfl⟩
  rw [Top.Any.BooleanOk, hY]
  intro s links cnt w hw
  by_cases h : ∃ a b c d, links = [a, b, c, d]
  swap
  · exact other links s cnt w _ fun a b c d e => h ⟨a, b, c, d, e⟩
  obtain ⟨a, b, c, d, rfl⟩ := h
  refine monoT (four s a b c d cnt w hw) ?_
  rintro h1 m _ _ ⟨_, _, ⟨-, rfl⟩, x, _, ⟨lz, lp, lc, hc⟩, rfl, rfl⟩ a' l p₁ e i0 lt hp hs
  have e' : ∀ q, ![ofTop a, ofTop b, ofTop c, ofTop d] q = ofTop (a' q) := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    intro q
    fin_cases q <;> rfl
  rw [has_iff] at hp
  have lj : s.bind.pJ.length = 17 := by have := hp.1; rw [List.length_append, lt] at this; omega
  obtain ⟨zo, hzo, run⟩ := hc l p₁ (fun q => by rw [e']; exact has_iff.1 (i0 q).1)
    ⟨lt, fun k hk => (vals_left (by omega)).symm.trans (hp.2 k (by omega))⟩ (fun q => by rw [e']; exact (i0 q).2.2.2.1)
    (fun q => by rw [e']; exact ⟨(i0 q).2.1, (i0 q).2.2.1⟩)
    (fun q ps pj hl => ((i0 q).2.2.2.2 ps pj hl).mono fun _ _ e s j hs hj => e s j (has_iff.2 hs) (has_iff.2 hj))
    ⟨lj, fun k hk => (vals_right s.bind.tau _ k).symm.trans (by rw [lt]; exact hp.2 _ (by omega))⟩ hs
  have all := has_self (φ := φ) (σ := σ) x.pt lp
  have low := has_take all 17 (by norm_num)
  have high := has_drop all 17 6 rfl
  have lanes := has_drop low 12 5 rfl
  have zero : Has φ σ [[]] 1 fun _ => 0 := ⟨rfl, fun k hk => by interval_cases k; exact val_nil⟩
  have both : Has φ σ [[], one X.O] 2 fun k => if k = 0 then 0 else 1 :=
    ⟨rfl, fun k hk => by interval_cases k; exacts [val_nil, val_one h1]⟩
  have lam : Has φ σ [x.lam] 1 fun _ => Walk.val φ σ x.lam := ⟨rfl, fun k hk => by interval_cases k; rfl⟩
  have s14 := has_append (has_append (has_take low 8 (by norm_num)) lanes) zero
  have b14 := has_append (has_append (has_take low 7 (by norm_num)) lanes) both
  refine ⟨_, run, ⟨⟨_, rfl, has_iff.2 (hk ▸ has_drop low _ _ (by omega))⟩, ⟨_, rfl, has_iff.2 high⟩,
    has_iff.2 (hm ▸ has_append hzo (has_take all _ (by omega))), rfl⟩,
    ⟨rfl, has_iff.2 (has_self _ lc), (has_append s14 high).1, has_iff.2 ?_, rfl⟩,
    ⟨rfl, has_iff.2 (has_self _ lc), (has_append b14 high).1, has_iff.2 ?_, rfl⟩⟩
  · have := has_append (has_append high s14) lam
    simp only [ownPoint]
    rw [List.drop_left' s14.1, List.take_left' s14.1]
    refine ⟨this.1, fun k hk => (this.2 k hk).trans ?_⟩
    interval_cases k <;> rfl
  · have := has_append (has_append high b14) lam
    simp only [ownPoint]
    rw [List.drop_left' b14.1, List.take_left' b14.1]
    refine ⟨this.1, fun k hk => (this.2 k hk).trans ?_⟩
    interval_cases k <;> rfl

end Aggregate.Iop.Fidelity.BoolHalf.Any
