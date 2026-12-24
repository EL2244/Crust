import Freshet.Dealing.Witness.Coordinator.Prepare
/-! # The two votes and the finalization under fixed values of the oracles -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function
open ShortLived.Witness (muAt)

variable {G : Setting} (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) (π₀ : Plan G) (entries : Entries G) (v : Fin G.V)
  (M : Bytes)
def digAt : Dig := g (.g (.digest (List.ofFn (tabAt g a κ π₀ entries) ++ M)))
def alphaAt : Fin 2 → G.F := g (.g (.mult (digAt g a κ π₀ entries M)))
/-- Party `l`'s column of polynomial `k` at `y`. -/
def colAt (l : Party G) (k : Fin 4) (y : G.F) : G.F := (P2 g a κ π₀ l).column (planAt g a κ π₀).deal v k y
def chkAt (l : Party G) : Fin 32 → Fin 256 :=
  g (.g (.check (digAt g a κ π₀ entries M) l (mix (alphaAt g a κ π₀ entries M) fun k => colAt g a κ π₀ v l k 0)))
def vote1At (l : Party G) : Views.Vote1 G.views :=
  ⟨fun y => mix (alphaAt g a κ π₀ entries M) fun k => Locks.evalRow ((coinsAt g κ l).rows v k) y,
    fun j => g (.g (.tag (digAt g a κ π₀ entries M) false l j
      (mix (alphaAt g a κ π₀ entries M) fun k => colAt g a κ π₀ v l k (G.x j)))), chkAt g a κ π₀ entries v M l⟩
def votes1 (l : Party G) : Option (Views.Vote1 G.views) := if l ∈ G.C then none else some (vote1At g a κ π₀ entries v M l)
def phiAt : Row G := opened fun b y => ((votes1 g a κ π₀ entries v M b).map fun x => x.row y).getD 0
def chksAt (j : Party G) : Fin 32 → Fin 256 := ((votes1 g a κ π₀ entries v M j).map fun x => x.chk).getD 0
def P6 (l : Party G) : Process G := { P5 g a κ π₀ entries l with
  v1 := update (fun _ => none) v (some (M, digAt g a κ π₀ entries M, chkAt g a κ π₀ entries v M l)) }
def P7 (l : Party G) : Process G := { P6 g a κ π₀ entries v M l with v3 := update (fun _ => none) v (some M) }
def saltAt : Core.Salt := g (.g (.salt (digAt g a κ π₀ entries M) (phiAt g a κ π₀ entries v M)))
def pkAt : PK := PK.of a (keyAt g a κ π₀ (keyOf v))
variable (n : Fin G.V) (w1 : Vec 6 (ZMod 16))
def ctAt : Bytes :=
  take 48 (g (.h (muAt (fun x => g (.h x)) (pkAt g a κ π₀ v) (Core.formatted (saltAt g a κ π₀ entries v M) M) ++ w1Encode w1)))
def cAt : Fin 256 → ℤ := sampleInBall (g (.h (ctAt g a κ π₀ entries v M w1)))
def shareAt (l : Party G) : Share G :=
  ∑ i, rot (π₀.rot n i) ((P2 g a κ π₀ l).packed (π₀.place (.inr n) i).1 (π₀.place (.inr n) i).2) +
    scale (cAt g a κ π₀ entries v M w1)
      (∑ i, (P2 g a κ π₀ l).packed (π₀.place (.inl (keyOf v)) i).1 (π₀.place (.inl (keyOf v)) i).2)
def padAt' (l : Party G) : Share G := g (.g (.pad (digAt g a κ π₀ entries M) l (colAt g a κ π₀ v l 3 0)))
def vote3At (l : Party G) : Views.Vote3 G.views :=
  ⟨fun y => Locks.evalRow ((coinsAt g κ l).rows v 3) y,
    fun j => g (.g (.tag (digAt g a κ π₀ entries M) true l j (colAt g a κ π₀ v l 3 (G.x j)))),
    g (.g (.key (digAt g a κ π₀ entries M) l (colAt g a κ π₀ v l 3 0))),
    shareAt g a κ π₀ entries v M n w1 l + padAt' g a κ π₀ entries v M l⟩
def votes3 (l : Party G) : Option (Views.Vote3 G.views) :=
  if l ∈ G.C then none else some (vote3At g a κ π₀ entries v M n w1 l)
def psiAt : Row G := opened fun b y => ((votes3 g a κ π₀ entries v M n w1 b).map fun x => x.row y).getD 0
def maskOf (j : Party G) : Share G :=
  g (.g (.pad (digAt g a κ π₀ entries M) j (Locks.evalRow (psiAt g a κ π₀ entries v M n w1) (G.x j))))
def zAt : Vec 5 Fq := atSlots fun j => ((votes3 g a κ π₀ entries v M n w1 j).map fun x => x.ct).getD 0 -
  maskOf g a κ π₀ entries v M n w1 j
def sigAt : Sig := ⟨ctAt g a κ π₀ entries v M w1, zAt g a κ π₀ entries v M n w1,
  hints (pkAt g a κ π₀ v) (zAt g a κ π₀ entries v M n w1) (cAt g a κ π₀ entries v M w1) w1⟩

variable {π₀ entries v M n w1} {b₀ : State G}
theorem base_at (hG : G.Valid) (ho : Outline π₀) : (planAt g a κ π₀).deal.base = G.Cᶜ := base_eq hG ho.2.2
theorem col_eq (hG : G.Valid) (ho : Outline π₀) (l : Party G) (k : Fin 4) (y : G.F) : colAt g a κ π₀ v l k y =
    ∑ b ∈ G.Cᶜ, Locks.lag G.x G.Cᶜ b y * Locks.evalRow ((coinsAt g κ b).rows v k) (G.x l) := by
  unfold colAt Process.column
  rw [base_at g a κ hG ho]
  refine sum_congr rfl fun b hb => congrArg _ ?_
  simp [Process.pt, P2, gotAt, mem_compl.1 hb, holdAt]
theorem mix_row (α : Fin 2 → G.F) (c : Fin 4 → Row G) (y : G.F) :
    mix α (fun k => Locks.evalRow (c k) y) = Locks.evalRow (fun τ => mix α fun k => c k τ) y := by
  simp only [mix, Locks.evalRow, add_mul, sum_add_distrib, mul_sum, mul_assoc]
theorem phi_at (hG : G.Valid) (ho : Outline π₀) (j : Party G) : Locks.evalRow (phiAt g a κ π₀ entries v M) (G.x j) =
    mix (alphaAt g a κ π₀ entries M) fun k => colAt g a κ π₀ v j k 0 := by
  rw [phiAt, opened_spec (fun b τ => mix (alphaAt g a κ π₀ entries M) fun k => (coinsAt g κ b).rows v k τ) _ fun b hb y => by
    rw [← mix_row, votes1, if_neg hb]; rfl]
  simp only [← mix_row, col_eq g a κ hG ho]
  simp only [mix, mul_add, sum_add_distrib, mul_sum, mul_left_comm]
theorem psi_at (hG : G.Valid) (ho : Outline π₀) (j : Party G) :
    Locks.evalRow (psiAt g a κ π₀ entries v M n w1) (G.x j) = colAt g a κ π₀ v j 3 0 := by
  rw [psiAt, opened_spec (fun b => (coinsAt g κ b).rows v 3) _ fun b hb y => by rw [votes3, if_neg hb]; rfl,
    col_eq g a κ hG ho]
theorem ownRow_at' (hG : G.Valid) (ho : Outline π₀) (s : State G) {l : Party G} (hl : l ∉ G.C) (k : Fin 4) :
    fixed g (ownRow s κ l (planAt g a κ π₀).deal v k) = .pure (some ((coinsAt g κ l).rows v k)) := by
  simp only [ownRow, base_at g a κ hG ho, if_pos (mem_compl.2 hl)]; rfl

theorem notarize_phase (hG : G.Valid) (ho : Outline π₀) (hv : (entries v).isSome) (hM : G.view M = G.global κ v)
    {s : State G} (hs : At κ (· ∉ G.C) (P5 g a κ π₀ entries) s b₀) :
    ∃ s', Leads g a (askAll κ (.notarize v M)) s (votes1 g a κ π₀ entries v M) s' ∧
      At κ (· ∉ G.C) (P6 g a κ π₀ entries v M) s' b₀ :=
  sweep (x := .notarize v M) (P' := P6 g a κ π₀ entries v M) (fun l => some (vote1At g a κ π₀ entries v M l))
    (fun l hl Q s hs hQ e => by
      have hd : (s.proc κ l).deal = some (planAt g a κ π₀).deal := by rw [e]; rfl
      have ht : (s.proc κ l).table = some (tabAt g a κ π₀ entries, entries) := by rw [e]; rfl
      simp only [act, hd, ht]
      rw [if_pos ⟨hs.holdsDeal (fun j _ => by rcases hQ j with h | h <;> rw [h] <;> rfl) hl, hv, hM, by rw [e]; rfl⟩,
        fixed_then (fixed_each fun k => ownRow_at' g a κ hG ho s hl k), each_some, e]
      refine (fixed_then (x := digAt g a κ π₀ entries M) (by rfl) _).trans ?_
      refine (fixed_then (x := alphaAt g a κ π₀ entries M) (by rfl) _).trans ?_
      refine (fixed_then (fixed_each (v := (vote1At g a κ π₀ entries v M l).tags) fun j => by rfl) _).trans ?_
      rfl) hs
theorem finalize_phase (hG : G.Valid) (ho : Outline π₀) (hv : entries v = some (n, w1)) (hM : G.view M = G.global κ v)
    {s : State G} (hs : At κ (· ∉ G.C) (P6 g a κ π₀ entries v M) s b₀) :
    ∃ s', Leads g a (askAll κ (.finalize v M (phiAt g a κ π₀ entries v M) G.Cᶜ (chksAt g a κ π₀ entries v M))) s
      (votes3 g a κ π₀ entries v M n w1) s' ∧ At κ (· ∉ G.C) (P7 g a κ π₀ entries v M) s' b₀ :=
  sweep (x := .finalize v M (phiAt g a κ π₀ entries v M) G.Cᶜ (chksAt g a κ π₀ entries v M)) (P' := P7 g a κ π₀ entries v M)
    (fun l => some (vote3At g a κ π₀ entries v M n w1 l)) (fun l hl Q s hs hQ e => by
      have hd : (s.proc κ l).deal = some (planAt g a κ π₀).deal := by rw [e]; rfl
      have ht : (s.proc κ l).table = some (tabAt g a κ π₀ entries, entries) := by rw [e]; rfl
      have hp : (s.proc κ l).plan = some (planAt g a κ π₀) := by rw [e]; rfl
      have hk : (s.proc κ l).keys (keyOf v) = some (keyAt g a κ π₀ (keyOf v)) := by rw [e]; rfl
      have hc : ∀ j ∉ G.C, chksAt g a κ π₀ entries v M j = chkAt g a κ π₀ entries v M j := fun j hj => by
        rw [chksAt, votes1, if_neg hj]; rfl
      simp only [act, hd, ht, hp, hk, hv]
      rw [if_pos ⟨hs.holdsDeal (fun j _ => by rcases hQ j with h | h <;> rw [h] <;> rfl) hl, hM, by rw [e]; rfl⟩]
      refine (fixed_then (x := digAt g a κ π₀ entries M) (by rfl) _).trans ?_
      refine (fixed_then (fixed_each (v := fun j => decide (chksAt g a κ π₀ entries v M j = g (.g (.check
        (digAt g a κ π₀ entries M) j (Locks.evalRow (phiAt g a κ π₀ entries v M) (G.x j)))))) fun j => by rfl) _).trans ?_
      rw [if_pos ⟨card_honest hG, fun j hj => decide_eq_true ((hc j (mem_compl.1 hj)).trans
          (congrArg (fun y : G.F => g (.g (.check (digAt g a κ π₀ entries M) j y))) (phi_at g a κ hG ho j).symm)),
        fun j _ hj => by
          rw [hs.proc j hj, hc j hj]
          rcases hQ j with h | h <;> rw [h] <;> exact update_self (f := fun _ => none) ..⟩,
        fixed_then (ownRow_at' g a κ hG ho s hl 3), e]
      refine (fixed_then (x := saltAt g a κ π₀ entries v M) (by rfl) _).trans ?_
      refine (fixed_then (x := muAt (fun x => g (.h x)) (pkAt g a κ π₀ v)
        (Core.formatted (saltAt g a κ π₀ entries v M) M)) (by rfl) _).trans ?_
      refine (fixed_then (x := (ctAt g a κ π₀ entries v M w1, cAt g a κ π₀ entries v M w1)) (by rfl) _).trans ?_
      refine (fixed_then (fixed_each (v := (vote3At g a κ π₀ entries v M n w1 l).tags) fun j => by rfl) _).trans ?_
      refine (fixed_then (x := (vote3At g a κ π₀ entries v M n w1 l).check) (by rfl) _).trans ?_
      refine (fixed_then (x := padAt' g a κ π₀ entries v M l) (by rfl) _).trans ?_
      refine congrArg PMF.pure (Prod.ext (congrArg some ?_) rfl)
      refine congrArg (Views.Vote3.mk _ _ _) (congrArg (· + padAt' g a κ π₀ entries v M l) ?_)
      have hpk : (P6 g a κ π₀ entries v M l).packed = (P2 g a κ π₀ l).packed := by
        funext i b; unfold Process.packed; rfl
      have hpl : (planAt g a κ π₀).place = π₀.place := by funext w i; cases w <;> rfl
      have hro : (planAt g a κ π₀).rot = π₀.rot := rfl
      simp only [shareAt, hpk, hpl, hro]) hs
/-- **The two votes.** -/
theorem votes_leads (hG : G.Valid) (ho : Outline π₀) (hv : entries v = some (n, w1)) (hM : G.view M = G.global κ v)
    {s : State G} (hs : At κ (· ∉ G.C) (P5 g a κ π₀ entries) s b₀) :
    ∃ s', Leads g a (votes κ v M) s (phiAt g a κ π₀ entries v M, votes3 g a κ π₀ entries v M n w1) s' ∧
      At κ (· ∉ G.C) (P7 g a κ π₀ entries v M) s' b₀ := by
  obtain ⟨s1, r1, h1⟩ := notarize_phase g a κ hG ho (by rw [hv]; rfl) hM hs
  obtain ⟨s2, r2, h2⟩ := finalize_phase g a κ hG ho hv hM h1
  exact ⟨s2, r1.bind (r2.bind (Leads.pure _)), h2⟩
/-- **The finalization.** -/
theorem assemble_leads (s : State G) : Leads g a (assemble (pkAt g a κ π₀ v) (tabAt g a κ π₀ entries) M w1
    (phiAt g a κ π₀ entries v M) (votes3 g a κ π₀ entries v M n w1)) s
    (saltAt g a κ π₀ entries v M, sigAt g a κ π₀ entries v M n w1) s := by
  unfold assemble
  refine (Leads.oracle _ rfl).bind ((Leads.oracle _ rfl).bind ((Leads.digest _ _).bind
    (Leads.bind (x := (ctAt g a κ π₀ entries v M w1, cAt g a κ π₀ entries v M w1))
      ((Leads.hash _).bind ((Leads.hash _).bind (Leads.pure _))) ?_)))
  refine (Leads.each_same (v := maskOf g a κ π₀ entries v M n w1) fun j => Leads.oracle (z := .g (.pad
    (digAt g a κ π₀ entries M) j (Locks.evalRow (psiAt g a κ π₀ entries v M n w1) (G.x j)))) _ rfl).bind
    ((Leads.pure _).congr ?_)
  dsimp only [sigAt, zAt, saltAt, digAt]

/-! ## The values -/
theorem key_eq (ho : Outline π₀) (k : Fin G.K) :
    keyAt g a κ π₀ k = image a.2 (∑ i, lotAt g κ (π₀.place (.inl k) i)) := by
  have e : (planAt g a κ π₀).sum k = ∑ i, (image a.2 (lotAt g κ (π₀.place (.inl k) i)) +
      (commitAt g κ (π₀.place (.inl k) i).1 (π₀.place (.inl k) i).2).2.1) := by
    simp only [planAt, fill]
    refine sum_congr rfl fun i _ => ?_
    have hb : (π₀.place (.inl k) i).2.val < G.ks := (ho.2.1.2 _).1 k
    rw [outs, if_neg (ho.honest _ i)]
    show (RangeKeys.content (G := G.toSetting) a.2 _ _).1 + _ = _
    rw [RangeKeys.content, if_pos hb]; rfl
  rw [keyAt, e, sum_add_distrib, add_sub_cancel_right, image_sum]
theorem z_eq (hG : G.Valid) (hV : G.views.Valid) (ho : Outline π₀) : zAt g a κ π₀ entries v M n w1 =
    modq (∑ i, rot (π₀.rot n i) (lotAt g κ (π₀.place (.inr n) i)).1 +
      scale (cAt g a κ π₀ entries v M w1) (∑ i, lotAt g κ (π₀.place (.inl (keyOf v)) i)).1) := by
  rw [Prod.fst_sum]
  refine atSlots_shares hG hV _ _ _ (fun i => (coinsAt g κ (π₀.place (.inr n) i).1).extra (π₀.place (.inr n) i).2)
    (fun i => (coinsAt g κ (π₀.place (.inl (keyOf v)) i).1).extra (π₀.place (.inl (keyOf v)) i).2) _ _ fun l hl => ?_
  have hp : ∀ w i, (P2 g a κ π₀ l).packed (π₀.place w i).1 (π₀.place w i).2 =
      Packed.share (modq (lotAt g κ (π₀.place w i)).1) ((coinsAt g κ (π₀.place w i).1).extra (π₀.place w i).2) l := fun w i => by
    rw [Process.packed, if_neg (ho.honest w i)]
    show ((gotAt g a κ l _).map _).getD 0 = _
    rw [gotAt, if_neg (ho.honest w i)]; rfl
  have hm : maskOf g a κ π₀ entries v M n w1 l = padAt' g a κ π₀ entries v M l :=
    congrArg (fun y : G.F => (g (.g (.pad (digAt g a κ π₀ entries M) l y)) : Share G)) (psi_at g a κ hG ho l)
  rw [hm, votes3, if_neg hl]
  refine (add_sub_cancel_right (shareAt g a κ π₀ entries v M n w1 l) (padAt' g a κ π₀ entries v M l)).trans ?_
  simp only [shareAt, hp]
end Freshet.Dealing.Witness.Coordinator
