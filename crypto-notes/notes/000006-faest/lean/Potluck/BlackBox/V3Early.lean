import Potluck.BlackBox.V3Route
/-! Without presignatures, a stem is rarely hashed early or repeated. -/
namespace Faest.BlackBox.V3
open Prog hiding pure bind
open Single (SignerQ SignerSig Book serve viaRO play)
open Single.Defer
variable {C : Ctx} {α β τ : Type} {N : Nat}

/-- Each presignature is finished at once, on a digest that was fixed before. -/
inductive Prompt : Prog (SignerSig C τ) α → Prop where
  | pure (a) : Prompt (.pure a)
  | unif (n k) : (∀ i, Prompt (k i)) → Prompt (.unif n k)
  | ro (q) (k : C.Ans → _) : (∀ r, Prompt (k r)) → Prompt (.query (.ro q) k)
  | sign (mu) (k : Vector C.K 7 × Option (Signature C.P) → _) : (∀ r, Prompt (k r)) →
    Prompt (.query .pre fun p => .query (.fin p.2 mu) k)

theorem Prompt.bind {p : Prog (SignerSig C τ) α} {f : α → Prog (SignerSig C τ) β} (h : Prompt p) (hf : ∀ a, Prompt (f a)) :
    Prompt (p.bind f) := by
  induction h with
  | pure a => exact hf a
  | unif n k _ ih => exact .unif _ _ ih
  | ro q k _ ih => exact .ro _ _ ih
  | sign mu k _ ih => exact .sign mu _ ih

theorem prompt_via (p : Prog C.O α) : Prompt (τ := τ) (viaRO C p) := by
  induction p with
  | pure a => exact .pure a
  | unif n k ih => exact .unif _ _ ih
  | query q k ih => exact .ro q _ ih

theorem prompt_serve (pk) {X : Prog C.PreSig α} (h : X.AtMost Ctx.PreQ.isPre 0) (b : Book C τ) (hb : b.presigs = []) :
    Prompt (X.simulate (serve C pk) b) := by
  induction X generalizing b with
  | pure a => exact .pure _
  | unif n k ih => exact .unif _ _ fun i => ih i (h i) b hb
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 h
    cases q with
    | pre => exact absurd (h1 rfl) (by decide)
    | ro q => exact .ro q _ fun r => ih r (h2 r) _ hb
    | fin j msg => rw [simulate_query, serve_fin, finAll, hb]; exact ih _ (h2 _) b hb
    | sign msg rho =>
      rw [simulate_query, serve_sign]
      refine (congrArg Prompt (bind_assoc' ..)).mpr ((prompt_via _).bind fun mu => ?_)
      cases b.memo.lookup (mu, rho) with
      | some σ => exact ih _ (h2 _) _ hb
      | none => exact .sign mu _ fun r => ih r.2 (h2 _) { b with memo := ((mu, rho), r.2) :: b.memo, signed := (msg, r.2) :: b.signed } hb

theorem prompt_play {A : C.PreForger} {q n} (hA : C.PreBounded A q n 0) (strong pk) : Prompt (play C τ strong A pk) := by
  simp only [play, bind_eq, pure_eq]
  exact (prompt_serve pk (hA pk).2.2 _ rfl).bind fun _ => (prompt_via _).bind fun _ => .pure _

theorem add_le {a b c d : Rat} (h : a ≤ b) (h' : c ≤ d) : a + c ≤ b + d := by grind
theorem cast_le {a b : Nat} {g : Rat} (h : a ≤ b) (hg : 0 ≤ g) : a * g ≤ b * g :=
  Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 h) hg

variable {Pf : Seeds C → C.Presig} {g : Rat} (hg : ∀ st, avg (fun x => ind (stem C (Pf x) = st)) ≤ g)
include hg

theorem g_nonneg : 0 ≤ g := Rat.le_trans (avg_nonneg fun _ => ind_nonneg _) (hg [])

theorem tried_le (l : Log C N) : avg (fun x => ind (tried C (stem C (Pf x)) l ≠ [])) ≤ asks .H23 l * g := by
  have len : ((asked l).filter (·.tag = .H23)).length = asks .H23 l := by
    induction l with
    | nil => rfl
    | cons e l ih => cases e; (simp only [asked, asks, List.filter_cons, ← ih, decide_eq_true_eq]; split <;> rfl); exact ih
  rw [← len]
  refine Rat.le_trans (avg_mono fun x => ind_mono fun h => ?_) (avg_ind_exists_le_mul _ _ fun q _ => hg (stemOf C q))
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨a, b⟩ := mem_tried.1 hq
  have a := of_decide_eq_true a
  exact ⟨q, List.mem_filter.2 ⟨b, decide_eq_true a.1⟩, a.2.symm⟩

theorem apart_le : avg (fun v : Fin N → Seeds C => ind (¬ Apart fun j => Pf (v j))) ≤ (N * (N - 1) : Nat) * g := by
  have h (i : Fin N) := avg_ind_exists_le_mul ((List.finRange N).erase i)
    (fun j (v : Fin N → Seeds C) => stem C (Pf (v i)) = stem C (Pf (v j))) (ε := g) fun j hj => by
      rw [avg_upd i]
      simp only [upd_same, upd_ne _ _ ((List.nodup_finRange N).mem_erase_iff.1 hj).1]
      exact avg_le fun _ => hg _
  simp only [List.length_erase_of_mem (List.mem_finRange _), List.length_finRange] at h
  have := avg_ind_exists_le_mul (List.finRange N) _ fun i _ => h i
  rw [List.length_finRange, ← Rat.mul_assoc, ← Rat.natCast_mul] at this
  refine Rat.le_trans (avg_mono fun v => ind_mono fun n => Classical.byContradiction fun no => n fun i j e => ?_) this
  exact Classical.byContradiction fun ne => no ⟨i, List.mem_finRange i, j, (List.mem_erase_of_ne (Ne.symm ne)).2 (List.mem_finRange j), e⟩

theorem soon_le [NeZero N] (H : Hash C.P.M) (F : Seeds C → C.Mu → Vector C.K 7 × Option (Signature C.P)) (Q : Nat)
    {X : Prog (SignerSig C (Fin N)) α} (hX : Prompt X) :
    ∀ n b m l (φ : (Fin N → Seeds C) → Fin N → Seeds C), X.AtMost SignerQ.isPre b → X.AtMost (SignerQ.isRO .H23) m →
      n + b ≤ N → asks .H23 l + m ≤ Q → (∀ v (i : Fin N), n ≤ i.val → φ v i = v i) →
      (avg fun v => (X.simulate (purePool (fun j => (Pf (φ v j)).pub) (fun _ => H) fun j => F (φ v j)) (n, l)).expect
        fun r => ind (Soon (fun j => Pf (φ v j)) r.2.2)) ≤ (avg fun v => ind (Soon (fun j => Pf (φ v j)) l)) + (b * Q : Nat) * g := by
  induction hX with
  | pure a =>
    intro n b m l φ _ _ _ _ _
    exact Single.Detach.le_of_eq_le (Rat.add_zero _).symm (add_le Rat.le_refl (Rat.mul_nonneg Rat.natCast_nonneg (g_nonneg hg)))
  | unif j k _ ih =>
    intro n b m l φ h1 h2 hn hm hφ
    simp only [simulate_unif, expect_unif]
    rw [avg_comm]; exact avg_le fun i => ih i n b m l φ (h1 i) (h2 i) hn hm hφ
  | ro q k _ ih =>
    intro n b m l φ h1 h2 hn hm hφ
    have ⟨a1, a2⟩ := (atMost_query (S := SignerSig C (Fin N))).1 h2
    refine ih (H q) n b _ (.ro q (H q) :: l) φ (h1 (H q)) (a2 (H q)) hn ?_ hφ
    by_cases t : q.tag = .H23 <;> simp [asks, SignerQ.isRO, t] at a1 ⊢ <;> omega
  | sign mu k _ ih =>
    intro n b m l φ h1 h2 hn hm hφ
    have b1 : 1 ≤ b := h1.1
    obtain ⟨b, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have e : (Fin.ofNat N n).val = n := (ofNat_eq (by omega) _).1 rfl
    have e' v x := (hφ (upd v (Fin.ofNat N n) x) (Fin.ofNat N n) (by omega)).trans (upd_same ..)
    have key (x : Seeds C) := ih (F x mu) (n + 1) b m (.fin (Fin.ofNat N n) mu :: l) (fun v => φ (upd v (Fin.ofNat N n) x))
      (h1.2 ((Pf x).pub, 0) _) (h2 ((Pf x).pub, 0) _) (by omega) hm
      fun v i hi => (hφ _ i (by omega)).trans (upd_ne _ _ (by rintro rfl; omega))
    rw [avg_upd (Fin.ofNat N n), avg_comm]
    refine Rat.le_trans (avg_mono fun x => Single.Detach.le_of_eq_le (avg_congr fun v => ?_) (key x)) ?_
    · have := e' v x
      generalize φ _ = w at this
      subst this; rfl
    rw [avg_add, avg_const, Nat.succ_mul, Nat.add_comm, Rat.natCast_add, Rat.add_mul, ← Rat.add_assoc, Rat.add_comm _ (Q * g)]
    refine add_le ?_ Rat.le_refl
    simp only [Soon, e']
    refine Rat.le_trans (avg_mono fun x => avg_ind_or_le _ _) ?_
    rw [avg_add]
    refine add_le ?_ (by rw [avg_comm, ← avg_upd (Fin.ofNat N n) fun v => ind (Soon (fun j => Pf (φ v j)) l)]; exact Rat.le_refl)
    simp only [avg_const]
    exact Rat.le_trans (tried_le hg l) (cast_le (by omega) (g_nonneg hg))

end Faest.BlackBox.V3
