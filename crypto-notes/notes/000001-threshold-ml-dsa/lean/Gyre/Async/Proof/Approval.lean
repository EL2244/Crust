import Gyre.Async.Proof.Ordinary.All
import Gyre.Async.Statement.Game.Approval
open Gyre.Async.Arith Gyre.Async.Circuit Gyre.Async.Game Common Common.Coin
noncomputable section
namespace Gyre.Async.Approval
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join Gyre.Async.Digests Classical Gyre.Async.Basic
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L} {u : Public} {c : Ctx Fq (V L) ℕ} {σ : State ℕ (V L)}

theorem backed_of_held (hσ : c.Reachable Faults.none σ) {k : Key} {msg : Bytes} {x : Proc ℕ (V L)} (hx : x ∈ σ.procs)
    {s : Sd L} {i m : ℕ} (hh : .held (.msg s i m) ∈ x.mem) (hn : Names p u k msg s m) : Backed p u c σ k msg := by
  have hL := loc_reach c σ hσ
  obtain ⟨hex, s1, k1, hd1, hs, hnd, ht, hq⟩ := (hL x hx).1 _ hh
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd1
  obtain ⟨rfl, -⟩ := hd1
  obtain ⟨s0, k0, hd0, ⟨j0, sh0, hj0⟩, hok, _⟩ := (hL x hx).1 _ hex
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd0
  obtain ⟨rfl, -⟩ := hd0
  have hro := (joined_committeeOk c hσ hx hj0).1
  refine ⟨_, i, m, hs, hn, hok, ?_, ht, ?_, fun j hj hj2 => ?_⟩
  · simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hnd, fun h hh => (hq h hh).1⟩
  · have h1 := honest_count hro hnd fun h hh => (hq h hh).1
    simp only [Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at hro
    have h2 := hro.1.1.2.2.1
    simp only [Sid.t, Sid.f] at h1 ht ⊢
    omega
  obtain ⟨w, hw, hpw, hew⟩ := echo_source c hσ hx hex (hq j hj).2 hj2
  obtain ⟨s2, k2, hd2, _, _, happ⟩ := (hL w hw).1 _ hew
  simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd2
  obtain ⟨rfl, -⟩ := hd2
  exact ⟨w, hw, hpw, hew, happ _ _ m rfl⟩

theorem backed_of_given (hσ : c.Reachable Faults.none σ) {y : Key × List Bytes} (hy : y ∈ p.keysIn u c σ) {msg : Bytes}
    (hm : msg ∈ y.2) : Backed p u c σ y.1 msg := by
  obtain ⟨⟨s, st, pub⟩, -, e⟩ := List.mem_filterMap.1 hy
  cases st <;> simp only [reduceCtorEq, Option.some.injEq] at e
  subst e
  obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 hm
  split at e
  · split at e
    · rename_i h; exact backed_of_held hσ hx hz ⟨h.1, h.2, Option.some.inj e⟩
    · cases e
  · cases e

theorem approved_of_backed {k : Key} {msg : Bytes} (h : Backed p u c σ k msg) : Approved p u c σ k msg := by
  obtain ⟨s, i, m, js, hn, hkind, hmem, -, hf, hall⟩ := h
  obtain ⟨j, hj⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hf)
  have hj1 := (List.mem_filter.1 hj).1
  have hj2 := (List.mem_filter.1 hj).2
  obtain ⟨x, hx, hp, he, key, hk, hok⟩ := hall j hj1 hj2
  have hm : j ∈ s.members := by
    simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hmem
    exact hmem.2 j hj1
  exact ⟨s, i, m, j, hn, hkind, hm, hj2, x, hx, hp, he, key, hk, hok⟩

theorem reach_reply {H τ υ ς} (x : Call₂ (V L)) (hσ : c.Reachable Faults.none σ) :
    c.Reachable Faults.none (reply p H τ υ ς (c.step .none) x σ).2 := by
  match x with
  | .old (.act a) =>
    simp only [reply]
    rcases h : (named p (p.hide σ).procs a).bind (p.move τ ς (c.step .none) · σ) with _ | σ'
    · exact hσ
    · obtain ⟨a', -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a'', -, h⟩ := Option.bind_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1
      exact hσ.tail ⟨a'', h⟩
  | .old (.hash y) => simp only [reply]; generalize onPlace _ y = z; cases z <;> exact hσ
  | .old (.guess ..) => exact hσ
  | .old (.fips _) => exact hσ
  | .mul _ => exact hσ
  | .salt .. => exact hσ

theorem verify_pure (H : Bytes → Common.Out) (rho A t) (f : Forgery) :
    ∃ b, Arith.verify (fun x => pure (H x)) rho A t f = pure b := ⟨_, rfl⟩
theorem forged_pure (H : Bytes → Common.Out) (ks : List (Key × List Bytes)) (f : Forgery) :
    ∃ b, forged (fun x => pure (H x)) ks f = pure b ∧ ∀ y ∈ ks, Arith.verify (fun x => pure (H x)) y.1.rho y.1.A y.1.t f = pure true →
      Circuit.hints f.h ≤ 55 → f.msg ∉ y.2 → b = true := by
  induction ks with
  | nil => exact ⟨false, rfl, by simp⟩
  | cons y ks ih =>
    obtain ⟨b, hb, ih⟩ := ih
    obtain ⟨v, hv⟩ := verify_pure H y.1.rho y.1.A y.1.t f
    refine ⟨v && decide (Circuit.hints f.h ≤ 55) && decide (f.msg ∉ y.2) || b, ?_, fun z hz h1 h2 h3 => ?_⟩
    · unfold forged at hb ⊢
      rw [List.foldr_cons, hv, hb]; rfl
    · rcases List.mem_cons.1 hz with rfl | hz
      · obtain rfl : v = true := by rw [hv] at h1; exact Coin.Prog.ret.inj h1
        simp [h2, h3]
      · simp [ih z hz h1 h2 h3]

theorem bind_le {α : Type} {q : Coin.P α} {f g : α → Coin.P Bool} (h : ∀ a, Arith.Leaf q a → ∀ T, prob (f a) T ≤ prob (g a) T) (T) :
    prob (q >>= f) T ≤ prob (q >>= g) T := by
  induction q generalizing T with
  | ret a => exact h a (.ret a) T
  | coin n k ih =>
    exact ENNReal.tsum_le_tsum fun i => mul_le_mul_right (ih i (fun a l => h a (.coin i l)) T) _
  | ask x k ih =>
    show Coin.law (.ask x fun o => k o >>= f) T true ≤ Coin.law (.ask x fun o => k o >>= g) T true
    rw [Coin.law, Coin.law]
    cases T x with
    | some o => exact ih o (fun a l => h a (.ask o l)) T
    | none => exact ENNReal.tsum_le_tsum fun o => mul_le_mul_right (ih o (fun a l => h a (.ask o l)) _) _
theorem no_calls {Q α : Type} {R : Q → Type} (q : Coin.Prog Q R α) : q.Calls (fun _ => false) 0 := by
  induction q with
  | ret a => trivial
  | coin n k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
theorem pure_le {a b : Bool} (h : a = true → b = true) (T) : prob (pure a) T ≤ prob (pure b) T := by
  cases a
  · exact le_of_eq_of_le (by simp [prob, Coin.law, pure]) zero_le
  · rw [h rfl]
theorem serve_keeps {Q Q' α τ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → Bool}
    {h : (x : Q) → τ → Coin.Prog Q' R' (R x × τ)} {I : τ → Prop}
    (hh : ∀ x s, c x = false → I s → ∀ r, Arith.Leaf (h x s) r → I r.2) (p : Coin.Prog Q R α) :
    ∀ s, p.Calls c 0 → I s → ∀ r, Arith.Leaf (p.serve h s) r → I r.2 := by
  induction p with
  | ret a => intro s _ hs r hr; rw [leaf_pure.1 hr]; exact hs
  | coin n k ih => intro s hp hs r hr; obtain ⟨i, hr⟩ := Base.leaf_coin.1 hr; exact ih i s (hp i) hs r hr
  | ask x k ih =>
    intro s hp hs r hr
    obtain ⟨a, ha, hr⟩ := leaf_bind.1 hr
    have hx : c x = false := by simpa using hp.1
    exact ih a.1 a.2 (by simpa using hp.2 a.1) (hh x s hx hs a ha) r hr
theorem Pr_le {q q' : Coin.P Bool} (h : ∀ T, prob q T ≤ prob q' T) : Coin.Pr q ≤ Coin.Pr q' :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (prob_le_one _ _)) (h _)

variable [Fintype L] (p) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
theorem fails_le : Coin.Pr (fails p H Ex S 𝒜 (Backed p)) ≤ Coin.Pr (real p H Ex S 𝒜 forged) := by
  unfold fails real
  refine Pr_le (bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ =>
    bind_le fun _ _ => bind_le fun r l T => ?_)
  have hσ := serve_keeps (c := fun _ => false) (fun x σ _ hσ r l => by rw [leaf_pure.1 l]; exact reach_reply x hσ)
    _ _ (no_calls _) Relation.ReflTransGen.refl r l
  obtain ⟨b, hb, hall⟩ := forged_pure H (p.keysIn _ _ r.2) r.1
  dsimp only
  rw [hb]
  refine pure_le (fun h => ?_) T
  obtain ⟨y, hy, h1, h2, h3⟩ := of_decide_eq_true h
  exact hall y hy h1 h2 fun hm => h3 (backed_of_given hσ hy hm)
theorem approved_le : Coin.Pr (fails p H Ex S 𝒜 (Approved p)) ≤ Coin.Pr (fails p H Ex S 𝒜 (Backed p)) := by
  unfold fails
  refine Pr_le (bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ => bind_le fun _ _ =>
    bind_le fun _ _ => bind_le fun r l T => pure_le (fun h => ?_) T)
  obtain ⟨y, hy, h1, h2, h3⟩ := of_decide_eq_true h
  exact decide_eq_true ⟨y, hy, h1, h2, fun hb => h3 (approved_of_backed hb)⟩

theorem premise : Premise L := fun p H Ex 𝒜 q a passes hp hB hb hL =>
  ⟨(Ordinary.unforgeable.2 p H Ex 𝒜 q a passes hp hB hb hL).1.mono fun S h => (fails_le p H Ex S 𝒜).trans h,
    fun S => approved_le p H Ex S 𝒜⟩

end Gyre.Async.Approval
