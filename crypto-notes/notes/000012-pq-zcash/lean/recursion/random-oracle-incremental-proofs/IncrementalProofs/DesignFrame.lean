import IncrementalProofs.ListFrame
/-! The design frame, S = 2^(d+1) K^2 N M, b = v/K + δ, plugged into the acceptance and attack bounds. -/
open Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option synthInstance.maxSize 16384
namespace IncrementalProofs
open Law Real Rev
section
variable {ι A B : Type} [DecidableEq ι] [Fintype ι] [Fintype A] [Fintype B]
theorem pr_pi (μ : ι → Law A) (p : ι → A → Prop) :
    (Law.pi μ).pr (fun x => ∀ i, p i (x i)) = ∏ i, (μ i).pr (p i) := by
  simp only [pr]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [Law.pi, Fintype.prod_ite_zero]
theorem pr_eq (ν : Law B) (b) : ν.pr (· = b) = ν.w b := by simp [pr]
theorem Push.of_w {μ : Law A} {ν : Law B} {φ : A → B} (h : ∀ b, μ.pr (φ · = b) = ν.w b) : Push μ ν φ :=
  fun p => by simpa [pr, ← h] using μ.sum_push φ fun b => if p b then 1 else 0
theorem Push.pi {μ : ι → Law A} {ν : ι → Law B} {φ : ι → A → B} (h : ∀ i, Push (μ i) (ν i) (φ i)) :
    Push (Law.pi μ) (Law.pi ν) fun x i => φ i (x i) := Push.of_w fun b => by
  simp only [funext_iff]
  rw [pr_pi μ fun i a => φ i a = b i]
  exact Finset.prod_congr rfl fun i _ => (h i (· = b i)).trans (pr_eq _ _)
/-- a uniform (or iid) seed gives every slot the same law -/
theorem push_rd {n} (σ : Law A) (e : Fin n ↪ ι) :
    Push (Law.pi fun _ : ι => σ) (Law.pi fun _ : Fin n => σ) (· ∘ e) := Push.of_w fun b => by
  rw [pr_congr _ (p := fun Y : ι → A => Y ∘ e = b) (q := fun Y => ∀ s, ∀ i, e i = s → Y s = b i) (fun Y => ⟨fun h _ i q => q ▸ congrFun h i,
      fun h => funext fun i => h _ i rfl⟩),
    pr_pi _ fun s a => ∀ i, e i = s → a = b i, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)),
    Finset.prod_map]
  · exact Finset.prod_congr rfl fun i _ => by simp [pr_eq]
  · intro s _ hs
    have : ∀ i, e i ≠ s := by simpa using hs
    simpa [this, pr] using σ.one
end
theorem trace_len {D α} {Ω : D → Type} (O) : ∀ (A : Alg D Ω α) v, A.Depth v → (A.trace O).length ≤ v
  | .ret _, _, _ => Nat.zero_le _
  | .ask _ _, 0, h => h.elim
  | .ask _ _, v+1, h => Nat.succ_le_succ (trace_len O _ v (h _))
theorem Loc.Tree.card {D Ω α} {L : Loc D Ω α} {v} (O) : L.Tree v → (L.pts O).card ≤ v
  | ⟨A, d, h⟩ => (Finset.card_le_card fun p hp => List.mem_toFinset.2 (h O p hp)).trans
      ((List.toFinset_card_le _).trans (trace_len O A v d))

/-- a design with codes for the strings on I_j ∩ I_k -/
structure Dsg (S : Type) (K n d : ℕ) where
  pos : Fin K → Fin n ↪ S
  cd : Fin K → Fin K → (Fin n → Bool) → Fin d → Bool
  dc : Fin K → Fin K → (Fin d → Bool) → S → Bool
  ok : ∀ j k, k ≠ j → ∀ x i i', pos j i = pos k i' → dc j k (cd j k x) (pos j i) = x i
theorem dsg_exists {S : Type} {K n d : ℕ} (pos : Fin K → Fin n ↪ S) (h : ∀ j k, k ≠ j →
    (Finset.univ.map (pos j) ∩ Finset.univ.map (pos k)).card ≤ d) : ∃ T : Dsg S K n d, T.pos = pos := by
  have : ∀ j k, ∃ (cd : (Fin n → Bool) → Fin d → Bool) (dc : (Fin d → Bool) → S → Bool),
      k ≠ j → ∀ x i i', pos j i = pos k i' → dc (cd x) (pos j i) = x i := by
    intro j k
    by_cases e : k = j
    · exact ⟨default, default, (absurd e ·)⟩
    obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥(Finset.univ.map (pos j) ∩ Finset.univ.map (pos k))) (β := Fin d) (by simpa using h j k e)
    refine ⟨fun x => Function.extend u (fun s => Function.extend (pos j) x default s) default,
      fun ξ s => if hs : s ∈ _ then ξ (u ⟨s, hs⟩) else false, fun _ x i i' q => ?_⟩
    dsimp only
    rw [dif_pos (Finset.mem_inter.2 ⟨by simp, by simp [q]⟩), u.injective.extend_apply,
      (pos j).injective.extend_apply]
  choose cd dc hh using this
  exact ⟨⟨pos, cd, dc, hh⟩, rfl⟩

namespace Mrg
variable {S Fq Co Pi Gc Vc Z D Ω : Type} {K m t v n d : ℕ} [Fintype S] [Fintype Fq] [Fintype Co] [Fintype Pi]
  [Nonempty Pi] [Fintype Gc] [Fintype Vc] [Fintype D] [Fintype Ω] [Nonempty Ω] [NeZero K]
  (G : Mrg ((Fin n → Bool) × Fq) Co Pi Gc Vc Z D Ω K m t v) (T : Dsg S K n d) (f : (Fin n → Bool) → Fq)
  (ξ : Law ((Fin n → Bool) × Fq)) (κ : Law Co) (γ : Law Gc) (β : Law Vc) (Fl : Finset ((Fin n → Bool) × Fq))
  (ne : Fl.Nonempty) (M N : ℕ) [NeZero M]
def I (k : Fin K) : Finset S := Finset.univ.map (T.pos k)
/-- the true statement of slot k for the seed Y -/
def tx (Y : S → Bool) (k : Fin K) := (Y ∘ T.pos k, f (Y ∘ T.pos k))
noncomputable def sd (j k ξ) (Y : S → Bool) := ovr (I T j) (T.dc j k ξ) Y
noncomputable def lS (S : Type) [Fintype S] := Law.pi fun _ : S => unif Bool
noncomputable def frmD : Frm (Fin K × (Fin M → (S → Bool) × Gc) ×
      (Fin K → (Fin d → Bool) → Fin N → (S → Bool) × (Fin M → (S → Bool) × Gc × Vc)))
    ((Fin M → Fin K → (Fin d → Bool) → Co) × (Fin K → (Fin d → Bool) → Fin N → Co × (Fin M → Fin K → Co)))
    ((Fin M → Fin K → (Fin d → Bool) → Pi) × (Fin K → (Fin d → Bool) → Fin N → Pi × (Fin M → Fin K → Pi)))
    ((Fin n → Bool) × Fq) Co Pi Vc Z D Ω M t where
  ζ := (unif _).prod ((Law.pi fun _ => (lS S).prod γ).prod (Law.pi fun _ => Law.pi fun _ => Law.pi fun _ =>
    (lS S).prod (Law.pi fun _ => (lS S).prod (γ.prod β))))
  κ0 := (Law.pi fun _ => Law.pi fun _ => Law.pi fun _ => κ).prod
    (Law.pi fun _ => Law.pi fun _ => Law.pi fun _ => κ.prod (Law.pi fun _ => Law.pi fun _ => κ))
  y w := (fun a k s => G.mak k (tx T f (sd T w.1.1 k s (w.1.2.1 a).1) k) (w.2.1.1 a k s) w.2.2,
    fun k s r => (G.mak k (tx T f (sd T w.1.1 k s (w.1.2.2 k s r).1) k) (w.2.1.2 k s r).1 w.2.2,
      fun a i => G.mak i (tx T f (ovr (I T k) (sd T w.1.1 k s (w.1.2.2 k s r).1) ((w.1.2.2 k s r).2 a).1) i)
        ((w.2.1.2 k s r).2 a i) w.2.2))
  T ρ := Loc.all fun q : {k // k ≠ ρ.1.1.1} × (Fin d → Bool) × Fin N × Fin M =>
    let se := ρ.1.1.2.2 q.1 q.2.1 q.2.2.1
    let Y := sd T ρ.1.1.1 q.1 q.2.1 se.1
    G.run (fun i => if i = q.1 then (tx T f Y q.1, (ρ.2.2 q.1 q.2.1 q.2.2.1).1) else
      (tx T f (ovr (I T q.1) Y (se.2 q.2.2.2).1) i, (ρ.2.2 q.1 q.2.1 q.2.2.1).2 q.2.2.2 i))
      (se.2 q.2.2.2).2.1 (se.2 q.2.2.2).2.2
  ξ := ξ
  κ := κ
  β := β
  mak z := G.mak z.1
  glue w a x pf := G.glue (fun k => if k = w.1.1 then (x, pf) else
    (tx T f (sd T w.1.1 k (T.cd w.1.1 k x.1) (w.1.2.1 a).1) k, w.2.1 a k (T.cd w.1.1 k x.1))) (w.1.2.1 a).2
  V z a x := G.V fun k => if k = z.1 then x else tx T f (sd T z.1 k (T.cd z.1 k x.1) (z.2.1 a).1) k
  tree _ _ _ _ _ := G.hr _ _ _ _
  Fl := Fl
  ne := ne
theorem cnt {K M N c : ℕ} (hK : 2 ≤ K) (hM : 1 ≤ M) (hN : 1 ≤ N) :
    M * (K * c) + K * (c * (N * (1 + M * K))) ≤ 2 * c * K ^ 2 * N * M := by
  have : M + N ≤ K * (N * M) := by nlinarith [Nat.mul_le_mul_right (N * M) hK]
  nlinarith [Nat.mul_le_mul_left (K * c) this]
theorem costD (hK : 2 ≤ K) (hN : 1 ≤ N) :
    (G.frmD T f ξ κ γ β Fl ne M N).Cost (2 * 2 ^ d * K ^ 2 * N * M) m where
  y z c := ((Comp.pi fun a => Comp.pi fun k => Comp.pi fun s =>
      G.hm k (tx T f (sd T z.1 k s (z.2.1 a).1) k) (c.1 a k s)).bind fun b =>
    (Comp.pi fun k => Comp.pi fun s => Comp.pi fun r =>
      (G.hm k (tx T f (sd T z.1 k s (z.2.2 k s r).1) k) (c.2 k s r).1).bind fun p =>
      (Comp.pi fun a => Comp.pi fun i => G.hm i (tx T f (ovr (I T k) (sd T z.1 k s (z.2.2 k s r).1)
        ((z.2.2 k s r).2 a).1) i) ((c.2 k s r).2 a i)).map (p, ·)).map (b, ·)).of (by
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right m (cnt hK NeZero.one_le hN))
      simp; ring) fun _ => rfl
  T ρ := (Loc.Tree.all fun _ => G.hr _ _ _ _).mono (Nat.mul_le_mul_right _ (by
      rw [Fintype.card_prod]
      refine (Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)).trans
        (le_trans ?_ (cnt hK NeZero.one_le hN))
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
      refine le_add_left ?_
      gcongr; nlinarith)) fun _ _ => id
  mak z := G.hm z.1
  glue _ _ _ _ := G.hg _ _
  V _ _ _ _ _ := G.hV _ _ _
theorem tx_loc {Y Y' k} (h : ∀ s ∈ I T k, Y s = Y' s) : tx T f Y k = tx T f Y' k := by
  have : Y ∘ T.pos k = Y' ∘ T.pos k := funext fun i => h _ (by simp [I])
  rw [tx, this, tx]
theorem sd_eq {j k} (h : k ≠ j) (Y Y') : ∀ s ∈ I T k, sd T j k (T.cd j k (Y ∘ T.pos j)) Y' s = ovr (I T j) Y Y' s := by
  intro s hs
  unfold sd ovr; split
  · rename_i hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    obtain ⟨i', -, e⟩ := Finset.mem_map.1 hs
    exact T.ok j k h _ i i' e.symm
  · rfl
noncomputable def des (O : D → Ω) : Des S Bool Co (((Fin n → Bool) × Fq) × Pi) (Gc × Vc) D K where
  I := I T
  mk' k Y c := (tx T f Y k, G.mak k (tx T f Y k) c O)
  loc _ _ _ _ h := by rw [tx_loc T f h]
  pts μ g := (G.run μ g.1 g.2).pts O
  vp μ g := (G.V (fun i => (μ i).1) ((G.glue μ g.1).run O) g.2).pts O

variable {F : Type} {n' : ℕ} [Field F] [Fintype F] (e : F ≃ (Fin (M * t) → Ω)) (ι : Fin (2 ^ n') ↪ F)
theorem goodD {g δ : ℝ} (hδ : 0 < δ) (hN : K * (M * t : ℕ) / δ ≤ N) (hN0 : 0 < N)
    (hξ : Push (Law.pi fun _ => unif Bool) ξ fun x => (x, f x))
    (hγ : ∀ Y, ((RO D Ω).prod ((Law.pi fun _ => κ).prod (γ.prod β))).pr
      (fun z => ¬ (G.run (G.msg z.1 fun i => (tx T f Y i, z.2.1 i)) z.2.2.1 z.2.2.2).run z.1) ≤ g) (as : Fin M) :
    let P := (G.frmD T f ξ κ γ β Fl ne M N).cfg e ι
    1 - (g + (v / K + δ)) ≤ ((P.lc.prod P.ξ).prod (P.κ.prod P.μ0)).pr (P.good as) := by
  intro P
  let lk := Law.pi fun _ : Fin K => κ
  let lr := ((lS S).prod lk).prod (γ.prod β)
  let lc := Law.pi fun _ : Fin M => lr
  let ls := Law.pi fun _ : Fin N => ((lS S).prod κ).prod lc
  let lc' := Law.pi fun _ : Fin M => ((lS S).prod (Law.pi fun _ : Fin K =>
    Law.pi fun _ : Fin d → Bool => κ)).prod (γ.prod β)
  let ls' := Law.pi fun _ : Fin K => Law.pi fun _ : Fin d → Bool => ls
  have p2 : Push ((RO D Ω).prod ((unif (Fin K)).prod (ξ.prod (κ.prod (lc'.prod ls')))))
      ((P.lc.prod ξ).prod (κ.prod P.μ0)) fun y =>
      ((fun a => (y.2.2.2.2.1 a).2.2, y.2.2.1), y.2.2.2.1,
        (y.2.1, fun a => ((y.2.2.2.2.1 a).1.1, (y.2.2.2.2.1 a).2.1), fun k s r => ((y.2.2.2.2.2 k s r).1.1,
          fun a => (((y.2.2.2.2.2 k s r).2 a).1.1, ((y.2.2.2.2.2 k s r).2 a).2))),
        (fun a => (y.2.2.2.2.1 a).1.2, fun k s r => ((y.2.2.2.2.2 k s r).1.2,
          fun a => ((y.2.2.2.2.2 k s r).2 a).1.2)), y.1) :=
    Push.equiv ⟨_, fun z => (z.2.2.2.2, z.2.2.1.1, z.1.2, z.2.1,
      fun a => (((z.2.2.1.2.1 a).1, z.2.2.2.1.1 a), (z.2.2.1.2.1 a).2, z.1.1 a),
      fun k s r => (((z.2.2.1.2.2 k s r).1, (z.2.2.2.1.2 k s r).1), fun a =>
        ((((z.2.2.1.2.2 k s r).2 a).1, (z.2.2.2.1.2 k s r).2 a), ((z.2.2.1.2.2 k s r).2 a).2))),
      fun _ => rfl, fun _ => rfl⟩ fun z => by
        simp only [P, Frm.cfg, Frm.cfg0, Cfg.lc, frmD, lk, lr, lc, ls, lc', ls', Law.prod, Law.pi,
          Equiv.coe_fn_mk, Finset.prod_mul_distrib]
        ring
  have p1 := (Push.right (RO D Ω) fun _ => Push.right (unif (Fin K)) fun j =>
    Push.left (κ.prod (lc'.prod ls')) ((push_rd (unif Bool) (T.pos j)).trans hξ)).trans p2
  have p4 : Push ((lS S).prod (κ.prod (lc.prod (Law.pi fun _ : Fin K => ls))))
      ((((lS S).prod κ).prod lc).prod (Law.pi fun _ : Fin K => ls)) fun z => (((z.1, z.2.1), z.2.2.1), z.2.2.2) :=
    Push.equiv ⟨_, fun y => (y.1.1.1, y.1.1.2, y.1.2, y.2), fun _ => rfl, fun _ => rfl⟩ fun z => by
      simp only [Law.prod, Equiv.coe_fn_mk]; ring
  have p3 := Push.right (RO D Ω) fun _ => Push.right (unif (Fin K)) fun j =>
    (Push.right (lS S) fun Y => Push.right κ fun _ => Push.both
      (Push.pi fun _ : Fin M => Push.left (γ.prod β) (Push.right (lS S) fun _ => Push.pi fun k =>
        push_eval (fun _ => κ) (T.cd j k (Y ∘ T.pos j))))
      (Push.pi fun k => push_eval (fun _ => ls) (T.cd j k (Y ∘ T.pos j)))).trans p4
  have miss := (p3 _).trans_le (pr_prod_le2 _ _ _ fun O => (G.des T f O).decoy_miss' (fun _ => unif Bool) κ
    (γ.prod β) hδ (fun _ _ => G.hv _ _ _ _) (fun _ _ => (G.hr _ _ _ _).card O) hN hN0 as)
  have p5 : Push ((RO D Ω).prod ((unif (Fin K)).prod (((lS S).prod κ).prod lr)))
      (((unif (Fin K)).prod ((lS S).prod (lS S))).prod ((RO D Ω).prod ((lk.prod κ).prod (γ.prod β))))
      fun z => ((z.2.1, z.2.2.1.1, z.2.2.2.1.1), z.1, (z.2.2.2.1.2, z.2.2.1.2), z.2.2.2.2) :=
    Push.equiv ⟨_, fun y => (y.2.1, y.1.1, (y.1.2.1, y.2.2.1.2), (y.1.2.2, y.2.2.1.1), y.2.2.2),
      fun _ => rfl, fun _ => rfl⟩ fun z => by simp only [lr, Law.prod, Equiv.coe_fn_mk]; ring
  have rej := ((((p3.trans (Push.right _ fun _ => Push.right _ fun _ => (Push.fst _ _).trans
    (Push.right _ fun _ => push_eval (fun _ => lr) as))).trans p5).trans (Push.right _ fun y =>
      Push.right _ fun _ => Push.left _ (push_update (fun _ => κ) y.1))) _).trans_le
    (pr_prod_le2 _ _ _ fun y => hγ (ovr (I T y.1) y.2.1 y.2.2))
  have := (p1 fun z => ¬ P.good as z).symm.trans_le
    (le_trans (pr_mono _ ?_) ((pr_or _ _ _).trans (add_le_add rej miss)))
  · rw [pr_not] at this
    exact sub_le_comm.1 this
  clear p1 p2 p3 p4 p5 miss rej hγ
  rintro ⟨O, j, Y, co, col, ses⟩ h
  dsimp only
  have e1 : ∀ a, (G.des T f O).msgs j (Y, co)
      (((col a).1.1, fun k => (col a).1.2 k (T.cd j k (Y ∘ T.pos j))), (col a).2) =
      fun k => if k = j then (tx T f Y j, G.mak j (tx T f Y j) co O) else
        (tx T f (sd T j k (T.cd j k (Y ∘ T.pos j)) (col a).1.1) k, G.mak k (tx T f
          (sd T j k (T.cd j k (Y ∘ T.pos j)) (col a).1.1) k) ((col a).1.2 k (T.cd j k (Y ∘ T.pos j))) O) := by
    intro a; funext k
    unfold Des.msgs; split
    · rfl
    · rw [tx_loc T f (sd_eq T ‹_› _ _)]; rfl
  have e2 : (G.msg O fun i => (tx T f (ovr (I T j) Y (col as).1.1) i,
      Function.update (fun k => (col as).1.2 k (T.cd j k (Y ∘ T.pos j))) j co i)) = (G.des T f O).msgs j (Y, co)
      (((col as).1.1, fun k => (col as).1.2 k (T.cd j k (Y ∘ T.pos j))), (col as).2) := by
    funext k
    unfold Des.msgs; split
    · subst k; simp only [msg, Function.update_self, tx_loc T f fun _ => ovr_in]; rfl
    · simp only [msg, Function.update_of_ne ‹_›]; rfl
  by_contra hc
  rw [not_or, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  rw [e2] at h1
  simp only [e1] at h1 h2
  simp only [des, run, apply_ite Prod.fst] at h1 h2
  refine h ⟨h1, fun y hy hp => by_contra fun ht => h2 ⟨y, hy, ?_, fun k hk r hq => ht ?_⟩⟩
  · obtain ⟨a, ha, hp⟩ := (mem_pre _ _ _ _).1 hp
    exact ⟨a, ha, hp⟩
  · obtain ⟨a, -, hq⟩ := Finset.mem_biUnion.1 hq
    refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    refine Option.isSome_iff_exists.2 ⟨_, if_pos (Finset.mem_biUnion.2
      ⟨(⟨k, hk⟩, T.cd j k (Y ∘ T.pos j), r, a), Finset.mem_univ _, ?_⟩)⟩
    have e3 : ∀ Y' R, ovr (I T k) (ovr (I T j) Y Y') R = ovr (I T k) (sd T j k (T.cd j k (Y ∘ T.pos j)) Y') R := by
      intro Y' R; funext s; unfold ovr; split
      · exact (sd_eq T hk _ _ s ‹_›).symm
      · rfl
    unfold Des.msgs at hq
    simp only [e3, ← tx_loc T f (sd_eq T hk Y _)] at hq
    exact hq

/-- the design-frame bound up to the circuit and the line step -/
theorem design_frame_bound [AddCommGroup Fq] {p : ℕ} {δ g ε : ℝ} (hδ : 0 < δ) (h5 : δ < 1/5) (hM : (p + 1) / δ ^ 2 ≤ M)
    (ht : 3 ≤ t) (hK : 2 ≤ K) (hN : K * (M * t : ℕ) / δ ≤ N) (hN0 : 0 < N)
    (hp : Fintype.card Pi ≤ 2 ^ (p+1)) (hn : (2 * (p + 1) / δ + 1) / δ + logb 2 (1 / δ) ≤ n')
    (hξ : Push (Law.pi fun _ => unif Bool) ξ fun x => (x, f x)) (hF : ∀ x ∈ Fl, x.2 ≠ f x.1)
    (hγ : ∀ Y, ((RO D Ω).prod ((Law.pi fun _ => κ).prod (γ.prod β))).pr
      (fun z => ¬ (G.run (G.msg z.1 fun i => (tx T f Y i, z.2.1 i)) z.2.2.1 z.2.2.2).run z.1) ≤ g)
    (h0 : 0 ≤ ε) {S0 : ℕ} (hS0 : S0 = 2 * 2 ^ d * K ^ 2 * N * M)
    (hε : ∀ (Y : S → Bool) (ys : Fin K → Fq), ∑ i, ys i ≠ ∑ i, f (Y ∘ T.pos i) →
      ∀ A : Alg D (fun _ => Ω) Z, A.Depth (4 * S0 * m + S0 * t + 5 * S0 * M * t) →
      (β.prod (RO D Ω)).pr (fun y => (G.V (fun i => (Y ∘ T.pos i, ys i)) (A.run y.2) y.1).run y.2) ≤ ε) :
    let P := (G.frmD T f ξ κ γ β Fl ne M N).cfg e ι
    1 - (g + (v / K + δ)) - 5 * δ ≤ ∑ x, ξ.w x * P.val S0 x ∧ ∀ x ∈ Fl, P.val S0 x ≤ ε + 2 * δ := by
  subst hS0
  have m1 := NeZero.one_le (n := M)
  have hS : M ≤ 2 * 2 ^ d * K ^ 2 * N * M := Nat.le_mul_of_pos_left _ (by positivity)
  have hB : Fintype.card ((Fin M → Fin K → (Fin d → Bool) → Pi) × (Fin K → (Fin d → Bool) → Fin N →
      Pi × (Fin M → Fin K → Pi))) ≤ (2 ^ (p+1)) ^ (2 * 2 ^ d * K ^ 2 * N * M) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    simp only [← pow_succ' (Fintype.card Pi), ← pow_mul (Fintype.card Pi), ← pow_add]
    refine (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by positivity)
      (le_trans (le_of_eq ?_) (cnt hK m1 hN0)))
    ring
  refine ⟨((G.frmD T f ξ κ γ β Fl ne M N).cut_cheat_bound e ι hδ h5 hM ht hS hp hB hn).1 ?_, fun x hx =>
    Frm.cut_soundness_bound e ι (G.costD T f ξ κ γ β Fl ne M N hK hN0) hδ h5 hM ht hS hp hB hn hx h0 fun z a => ?_⟩
  · have M0 : (0:ℝ) < M := by exact_mod_cast m1
    rw [le_div_iff₀ M0]
    refine le_trans (le_of_eq ?_) (Finset.card_nsmul_le_sum _ _ _ fun a _ =>
      G.goodD T f ξ κ γ β Fl ne M N e ι hδ hN hN0 hξ hγ a)
    simp [mul_comm]
  · let Y0 := Function.extend (T.pos z.1) x.1 default
    have e0 : Y0 ∘ T.pos z.1 = x.1 := Function.extend_comp (T.pos _).injective _ _
    let Y := ovr (I T z.1) Y0 (z.2.1 a).1
    have e1 : Y ∘ T.pos z.1 = x.1 := e0 ▸ funext fun i => ovr_in (by simp [I])
    have := hε Y (Function.update (fun i => f (Y ∘ T.pos i)) z.1 x.2) (by
      rw [Finset.sum_update_of_mem (Finset.mem_univ _),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ z.1), Finset.erase_eq, e1]
      exact fun h => hF x hx (add_right_cancel h))
    have e2 : (fun i => (Y ∘ T.pos i, Function.update (fun i => f (Y ∘ T.pos i)) z.1 x.2 i)) =
        fun k => if k = z.1 then x else tx T f (sd T z.1 k (T.cd z.1 k x.1) (z.2.1 a).1) k := by
      funext k; split
      · subst k; rw [e1, Function.update_self]
      · rw [Function.update_of_ne ‹_›, ← e0, tx_loc T f (sd_eq T ‹_› _ _)]; rfl
    rw [e2] at this
    exact this
end Mrg
/-- the line step: if half of all points are certified, some line through x has (|F|-1)/2 of them -/
theorem line_step {F : Type} [Field F] [Fintype F] {r : ℕ} (A : Finset (Fin r → F))
    (hA : Fintype.card (Fin r → F) ≤ 2 * A.card) (x : Fin r → F) :
    ∃ y : Fin r → F, Fintype.card F - 1 ≤ 2 * ((Finset.univ.erase 0).filter fun u : F => x + u • y ∈ A).card := by
  by_contra h
  push Not at h
  have h1 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => h y
  simp only [Finset.card_filter, ← Finset.mul_sum] at h1
  rw [Finset.sum_comm, Finset.sum_congr rfl (g := fun _ => A.card) fun u hu => ?_] at h1
  · simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ _)] at h1
    nlinarith [Nat.mul_le_mul_left (Fintype.card F - 1) hA]
  · have := Equiv.sum_comp ((MulAction.toPerm (Units.mk0 u (Finset.ne_of_mem_erase hu))).trans
      (Equiv.addLeft x)) fun z => if z ∈ A then 1 else 0
    exact this.trans (by simp)
#print axioms line_step
#print axioms dsg_exists
#print axioms Mrg.design_frame_bound
end IncrementalProofs
