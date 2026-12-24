import Glaze.Finer.Game.Proof.Generated.PlantWritesDefs
-- A copy of `Glaze.Game.Proof.Generated.PlantWritesCommit` for cells of 11 bits and more signers.
/-! # Writing a deal: the call that commits -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Writing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ} {σ : Type} {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ}
namespace Commit
theorem read_hit {m : Mach Γ R} {z a} (h : m.table z = some a) : m.read z = pure (a, m) := by rw [Mach.read, h]; rfl
theorem low_stop (k i v y) (m : Mach Γ R) (h : m.stop) : Leaves (fun r => r.2.stop) (low C k i v y m) := by
  have map {β γ : Type} (p : OnHash Γ β) (f : β → γ × Mach Γ R) (e : ∀ b, (f b).2.stop) : Leaves (fun r => r.2.stop) (f <$> p) :=
    leaves_map (leaves_all (P := fun _ => True) _ fun _ => trivial) fun b _ => e b
  have read {β : Type} (o : Option β) (p : OnHash Γ β) (f : β → Tab Ora₅.Ans) :
      Leaves (fun r => r.2.stop) (o.elim ((fun v => (v, { m with table := f v })) <$> p) fun v => pure (v, m)) := by
    cases o; exacts [map _ _ fun _ => h, h]
  rcases y with (z | z) | x
  · exact map _ _ fun _ => h
  · cases z <;> simp only [low, Mach.read] <;>
      first | exact read .. | (split <;> first | exact read .. | exact h | (refine map _ _ fun _ => ?_; exact h))
  · exact map _ _ fun _ => h
/-- The masks of party `i`, from the board alone. -/
def pads (C : Finset (Party Γ.ρ)) (i : Party Γ.ρ) (v : Entries Γ.ρ) (b : Board Γ) : OnHash Γ ((Party Γ.ρ → Part) × Board Γ) :=
  (forMembers (M := Prog (Ask₅ Γ) Ask₅.Ans) (univ.erase i) 0 fun l => call (R := Ask₅.Ans) (.mask v l)).serve (board (· ∈ C) (some i)) b
theorem serve_masks (k i v v') (m : Mach Γ R) :
    (forMembers (M := Calls₅ Γ) (univ.erase i) 0 fun l => ask₅ (.mask v l)).serve (low C k i v') m =
      (fun r => (r.1, { m with board := r.2 })) <$> pads C i v m.board := by
  have e : (forMembers (M := Calls₅ Γ) (univ.erase i) 0 fun l => ask₅ (.mask v l)) =
      (forMembers (M := Prog (Ask₅ Γ) Ask₅.Ans) (univ.erase i) 0 fun l => call (R := Ask₅.Ans) (.mask v l)).via ask₅ := by
    simp only [forMembers, via_each, via_ite, via_call, via_pure]
  rw [e, serve_via]
  simp only [ask₅, serve_call]
  exact (serve_abs (fun b : Board Γ => ({ m with board := b } : Mach Γ R)) (h' := fun x m => m.ask C (some i) x) (fun _ _ => rfl) _ _).symm

variable {m : Mach Γ R} {v : Entries Γ.ρ} {salt : Dig} {d : Deal Γ.ρ} {K : PairKeys Γ.ρ} {i : Party Γ.ρ} {s : SeedList Γ.ρ}
theorem hit_pieces (h : Hits C (cells m) v salt d K i s) (hs : ∀ U, s U = none ↔ i ∈ U.1) :
    (across fun U => (s U).elim (pure 0) fun x => ora₅ (.piece x salt U)).serve (low C 3 i v) m = pure ((d.heldBy i).piece, m) := by
  refine across_hit fun U => ?_
  rcases e : s U with _ | x
  · simp only [Deal.heldBy, if_pos ((hs U).1 e)]; rfl
  · have o : i ∉ U.1 := fun c => by simp [(hs U).2 c] at e
    simp only [Deal.heldBy, if_neg o, Option.elim_some, ora₅, serve_call, low]
    split
    · next c => rw [cell, show m.pieces (v, U) = _ from h.piece U o c.2]; rfl
    · next c => exact read_hit (h.piece' U x e fun b => c ⟨le_rfl, b⟩)
theorem hit_noises (h : Hits C (cells m) v salt d K i s) :
    (across fun G => if i ∉ G ∨ Γ.ρ.noise G = none then pure 0 else do
      (∑ U ∈ univ.filter fun U : PieceSet Γ.ρ => Disjoint U.1 G, (d.heldBy i).piece U + ·) <$> ora₅ (.noise (← ora₅ (.noiseKey G (among s G))) salt G)).serve (low C 3 i v) m =
      pure (update (d.heldBy i).estimate ∅ 0, m) := by
  refine across_hit fun G => ?_
  split
  · next c =>
    refine congrArg (fun a => Prog.ret (a, m)) ?_
    by_cases z : G = ∅
    · rw [z, update_self]
    · rw [update_of_ne z, Deal.heldBy]
      rcases c with c | c
      · exact (if_neg (not_or.2 ⟨c, z⟩)).symm
      · simp only [h.zero G c, ite_self]
  · next c =>
    obtain ⟨a, b⟩ := not_or.1 c
    replace a := not_not.1 a
    have val : ∑ U with Disjoint U.1 G, (d.heldBy i).piece U + (d.estimate G - ∑ U with Disjoint U.1 G, d.piece U) =
        update (d.heldBy i).estimate ∅ 0 G := by
      rw [update_of_ne (ne_empty_of_mem a), show ∑ U with Disjoint U.1 G, (d.heldBy i).piece U = ∑ U with Disjoint U.1 G, d.piece U from
        sum_congr rfl fun U o => if_neg fun c => disjoint_left.1 (mem_filter.1 o).2 c a, add_sub_cancel]
      exact (if_pos (.inl a)).symm
    rw [← val]
    simp only [ora₅, serve_seq, serve_map, serve_call, low, le_refl, true_and]
    by_cases j : Disjoint C G
    · simp only [if_pos j, pure_bind]
      rw [cell, show m.noises (v, G) = _ from h.noise G a b j]; rfl
    · obtain ⟨key, x, y⟩ := h.noise' G a b j
      simp only [if_neg j, read_hit (show m.table _ = _ from x), pure_bind, read_hit (show m.table _ = _ from y)]; rfl
theorem hit_pairs (h : Hits C (cells m) v salt d K i s) (hi : i ∉ C) :
    (each _ fun l => ora₅ (.pairKey (min i l) (max i l) (among s {i, l}) salt)).serve (low C 3 i v) m =
      pure (fun l => K (min i l) (max i l), m) := by
  refine each_hit fun l => ?_
  simp only [ora₅, serve_call, low, le_refl, true_and]
  by_cases c : l ∈ C
  · rw [if_neg fun e => by rcases le_total i l with o | o <;> simp_all]
    exact read_hit (h.pair' l c)
  · rw [if_pos (by rcases le_total i l with o | o <;> simp_all), cell, show m.pairs (v, _, _) = _ from h.pair l c]; rfl
/-- What party `i` holds of a deal, short of the estimate of the empty group. -/
def own (d : Deal Γ.ρ) (i : Party Γ.ρ) : Deal Γ.ρ := ⟨(d.heldBy i).piece, update (d.heldBy i).estimate ∅ 0⟩
theorem unique {d' K'} (h : Hits C (cells m) v salt d K i s) (h' : Hits C (cells m) v salt d' K' i s) (hs : ∀ U, s U = none ↔ i ∈ U.1) (hi : i ∉ C) :
    own d i = own d' i ∧ (fun l => K (min i l) (max i l)) = fun l => K' (min i l) (max i l) := by
  have a := (Prod.mk.inj (Prog.ret.inj ((hit_pieces h hs).symm.trans (hit_pieces h' hs)))).1
  have b := hit_noises h'
  rw [← a] at b
  replace b := (Prod.mk.inj (Prog.ret.inj ((hit_noises h).symm.trans b))).1
  exact ⟨by rw [own, own, a, b], (Prod.mk.inj (Prog.ret.inj ((hit_pairs h hi).symm.trans (hit_pairs h' hi)))).1⟩
/-- The secrets after the call. -/
def secret (x : Secrets Γ.ρ) (i : Party Γ.ρ) (A : Mat) (key : Deal Γ.ρ) (pair : Party Γ.ρ → B32) (a : Pair) (r : Party Γ.ρ → Part) (fresh : B32) :
    Secrets Γ.ρ := let σ := ∑ U with Deals i U, key.piece U
  { x with key, pair, fresh, part := trim Γ.ρ ((modPair (σ + a), image A σ) + signed univ i r) }
/-- The state after the call. -/
def done (m : Mach Γ R) (i : Party Γ.ρ) (run : ℕ) (t : Trail Γ.ρ) (y : Dig × Rho × Mat) (key : Deal Γ.ρ) (pair : Party Γ.ρ → B32) (a : Pair)
    (r : (Party Γ.ρ → Part) × Board Γ) (fresh : B32) (e : Dig) : Mach Γ R :=
  { m with
    seed := update m.seed (t.step 1) y, board := r.2, made := update m.made (t.step 1, i) (some (t, e))
    secrets := update m.secrets (i, run) (secret (m.secrets (i, run)) i y.2.2 key pair a r.1 fresh) }
theorem strip_done (run t y key pair a r fresh e) : strip (done m i run t y key pair a r fresh e) = done (strip m) i run t y key pair a r 0 e := by
  have : (fun p => { update m.secrets (i, run) (secret (m.secrets (i, run)) i y.2.2 key pair a r.1 fresh) p with fresh := 0 }) =
      update (strip m).secrets (i, run) (secret ((strip m).secrets (i, run)) i y.2.2 key pair a r.1 0) := funext fun p => by
    by_cases c : p = (i, run)
    · subst c; simp only [update_self]; rfl
    · simp only [update_of_ne c]; rfl
  simp only [strip, done, this]
variable {t : Trail Γ.ρ} {rho : Rho} {A : Mat} {run : ℕ}
theorem answer_commit {k X salt' A'} (h₁ : m.table (.salt (t.step 1) (m.coins (t.step 1))) = some (salt, rho)) (h₂ : m.table (.matrix rho) = some A) :
    ∃ m', m' = Mach.halt { m with seed := update m.seed (t.step 1) (salt, rho, A) } (salt' ≠ salt ∨ A' ≠ A) ∧
    answer test C k X (.act i run (.commit t salt' A')) m = match if 4 ≤ k then m'.number (t.step 1) else none with
    | none => byCode test C k i run (t.step 1) (.commit t salt' A') m'
    | some r => (do
      let x := X r; let d := x.1.2.1.heldBy i; let σ := ∑ U with Deals i U, d.piece U
      let (masks, m) ← if 5 ≤ k then pure (0, m') else
        (forMembers (M := Calls₅ Γ) (univ.erase i) 0 fun l => ask₅ (.mask (t.step 1) l)).serve (low C k i (t.step 1)) m'
      let s := { m.secrets (i, run) with
        key := ⟨d.piece, update d.estimate ∅ 0⟩, pair := fun l => x.1.2.2 (min i l) (max i l)
        part := trim Γ.ρ ((modPair (σ + x.2 i), image A' σ) + signed univ i masks) }
      (·, { m with secrets := update m.secrets (i, run) s }) <$> sample (Common.unif Dig)) := by
  refine ⟨_, rfl, ?_⟩
  simp only [answer, read_hit h₁, pure_bind, read_hit h₂]
  rfl
theorem serve_commit {x : Secrets Γ.ρ} {L} (h : Hits C (cells m) v salt d K i x.seeds) (hs : ∀ U, x.seeds U = none ↔ i ∈ U.1) (hi : i ∉ C) :
    (operate₅ test i run (.commit t salt A) (x, L)).serve (low C 3 i v) m =
      sample (ownNoise Γ.ρ) >>= fun a => pads C i (t.step 1) m.board >>= fun r => sample (Common.unif B32) >>= fun fresh =>
      (fun e => ((e, secret x i A (own d i) (fun l => K (min i l) (max i l)) a r.1 fresh, L), { m with board := r.2 })) <$>
        sample (Common.unif Dig) := by
  simp only [operate₅, serve_seq, hit_pieces h hs, LawfulMonad.pure_bind, hit_noises h, hit_pairs h hi, serve_sample, serve_masks, serve_map,
    _root_.bind_map_left]
  simp only [ora₅, serve_call, low, if_pos (show 2 ≤ 3 by norm_num), Functor.map_map]
  rfl
theorem three {X} (h₁ : m.table (.salt (t.step 1) (m.coins (t.step 1))) = some (salt, rho)) (h₂ : m.table (.matrix rho) = some A)
    (h : Hits C (cells m) (t.step 1) salt d K i (m.secrets (i, run)).seeds) (hs : ∀ U, (m.secrets (i, run)).seeds U = none ↔ i ∈ U.1) (hi : i ∉ C) :
    (fun r => (r.1, r.2.after (.act i run (.commit t salt A)) r.1)) <$> answer test C 3 X (.act i run (.commit t salt A)) m =
      sample (ownNoise Γ.ρ) >>= fun a => pads C i (t.step 1) m.board >>= fun r => sample (Common.unif B32) >>= fun fresh =>
      (fun e => (e, done m i run t (salt, rho, A) (own d i) (fun l => K (min i l) (max i l)) a r fresh e)) <$> sample (Common.unif Dig) := by
  obtain ⟨m', e, w⟩ := answer_commit (test := test) (C := C) (i := i) (run := run) (k := 3) (X := X) (salt' := salt) (A' := A) h₁ h₂
  rw [halt_of _ (by simp)] at e
  have h' : Hits C (cells m') (t.step 1) salt d K i (m.secrets (i, run)).seeds := e ▸ h
  have es : m'.secrets = m.secrets := e ▸ rfl
  rw [w, if_neg (by norm_num)]
  simp only [byCode, es, serve_commit h' hs hi, _root_.map_bind, Functor.map_map, update_eq_self]
  subst e; rfl
theorem four {X r} (h₁ : m.table (.salt (t.step 1) (m.coins (t.step 1))) = some (salt, rho)) (h₂ : m.table (.matrix rho) = some A)
    (hr : m.number (t.step 1) = some r) :
    (fun r => (r.1, r.2.after (.act i run (.commit t salt A)) r.1)) <$> answer test C 4 X (.act i run (.commit t salt A)) (strip m) =
      pads C i (t.step 1) m.board >>= fun b => (fun e => (e, done (strip m) i run t (salt, rho, A) (own (X r).1.2.1 i)
        (fun l => (X r).1.2.2 (min i l) (max i l)) ((X r).2 i) b 0 e)) <$> sample (Common.unif Dig) := by
  obtain ⟨m', e, w⟩ := answer_commit (m := strip m) (test := test) (C := C) (i := i) (run := run) (k := 4) (X := X) (salt' := salt) (A' := A) h₁ h₂
  rw [halt_of _ (by simp)] at e
  rw [w, if_pos le_rfl, show m'.number (t.step 1) = some r from e ▸ hr]
  simp only [if_neg (show ¬ 5 ≤ 4 by norm_num), serve_masks, _root_.map_bind, _root_.bind_map_left, Functor.map_map]
  subst e; rfl
theorem halted {X salt' A'} (h₁ : m.table (.salt (t.step 1) (m.coins (t.step 1))) = some (salt, rho)) (h₂ : m.table (.matrix rho) = some A)
    (ne : salt' ≠ salt ∨ A' ≠ A) : Leaves (fun r => r.2.stop)
    ((fun r => (r.1, r.2.after (.act i run (.commit t salt' A')) r.1)) <$> answer test C 3 X (.act i run (.commit t salt' A')) m) := by
  obtain ⟨m', e, w⟩ := answer_commit (test := test) (C := C) (i := i) (run := run) (k := 3) (X := X) (salt' := salt') (A' := A') h₁ h₂
  rw [w, if_neg (by norm_num)]
  exact leaves_map (leaves_map (leaves_serve (P := fun _ => True) (I := fun m : Mach Γ R => m.stop) (low_stop 3 i _)
    (leaves_all _ fun _ => trivial) (e ▸ .inr ne)) (P' := fun r => r.2.stop) fun _ h => h.2) fun _ h => h
/-- The distribution with the value `a` at `j`. -/
def fixed {ι β : Type} (ν : PMF (ι → β)) (j : ι) (a : β) : PMF (ι → β) := ν.map (update · j a)
theorem inv_done {Q q μ ν r y key pair a b fresh e} (h : Inv C R₀ Q (q + cost (.act i run (.commit t salt A))) μ ν m)
    (hr : m.number (t.step 1) = some r) (hm : m.made (t.step 1, i) = none) :
    Inv C R₀ Q q μ (Commit.fixed ν (r, i) a) (done m i run t y key pair a b fresh e) := by
  have g := h.good
  refine ⟨⟨g.run, g.tosses, g.owner, fun v l s o => ?_, g.opened, g.number, g.count, g.apart⟩,
    le_trans (add_le_add le_rfl (Nat.cast_le.2 (Nat.le_add_right ..))) h.size, h.fits, h.deals, fun r' l o => ?_⟩
  · obtain ⟨⟨u, w, e⟩, z⟩ := g.got v l s o
    refine ⟨⟨u, w, ?_⟩, z⟩
    show (update m.secrets (i, run) (secret (m.secrets (i, run)) i y.2.2 key pair a b.1 fresh) (l, u)).seeds = s
    by_cases c : (l, u) = (i, run)
    · rw [c] at e; rw [c, update_self, ← e]; rfl
    · rwa [update_of_ne c]
  · refine (h.noises r' l fun v w => ?_).map (fun c => ?_) a
    · by_cases c : (v, l) = (t.step 1, i)
      · rwa [c]
      · exact (update_of_ne c ..).symm.trans (o v w)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
      simpa [done] using o _ hr
theorem mean_both {β : Type} (p : PMF β) (μ : Deals' Γ R) (ν) (G : β → (Fin R → Full Γ) → ℝ≥0∞) :
    mean p (fun b => both C μ ν (G b)) = both C μ ν fun X => mean p (G · X) :=
  (mean_comm ..).trans (congrArg _ (funext fun _ => mean_comm ..))
theorem own_build (x : Fin R → Drawn Γ.ρ) (ψ r) : own (build C x ψ r).1.2.1 i = own (x r).2.1 i := by
  refine congrArg (Deal.mk _) (funext fun G => ?_)
  by_cases c : G = ∅
  · rw [c, update_self, update_self]
  · simp only [update_of_ne c, Deal.heldBy, build]
end Commit
open Commit in
theorem step_commit (i run t salt A) : Step (Γ := Γ) test C n Qr R₀ (.act i run (.commit t salt A)) := by
  intro R σ H X₀ Q q F F' m h μ ν next inv ok
  rw [machine_of test ok]
  simp only [machine_of test ((allows_strip m _).2 ok)]
  obtain ⟨hi, ow, nb, hm, -⟩ := ok
  obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 nb
  obtain ⟨x₀, hx₀⟩ := μ.support_nonempty
  obtain ⟨salt₀, h₁, h₂, hit⟩ := inv.fits x₀ hx₀ _ r hr
  obtain ⟨s, got, hit⟩ := hit i hi
  obtain ⟨⟨u, w, e⟩, hs⟩ := inv.good.got _ _ _ got
  obtain rfl : run = u := Option.some.inj (ow.symm.trans w)
  subst e
  by_cases ne : salt ≠ salt₀ ∨ A ≠ (x₀ r).1.2
  · exact (mean_le _ fun y hy => (next.stop y (lawWith_leaves (halted h₁ h₂ ne) h y hy)).le).trans zero_le
  obtain ⟨rfl, rfl⟩ : salt = salt₀ ∧ A = (x₀ r).1.2 := by simpa only [not_or, not_not] using ne
  let key := own (x₀ r).2.1 i; let pair (l) := (x₀ r).2.2 (min i l) (max i l); let y := (salt, (x₀ r).1.1, (x₀ r).1.2)
  let G (a : Pair) (X : Fin R → Full Γ) := mean (lawWith H (pads C i (t.step 1) m.board) h) fun b => mean (Common.unif Dig) fun e =>
    F' X ((e, done (strip m) i run t y key pair a b.1 0 e), b.2)
  refine le_trans (b := mean (ownNoise Γ.ρ) (fun a => both C μ (Commit.fixed ν (r, i) a) (G a)) + left R₀ Q m) ?_ (add_le_add_left (le_of_eq ?_) _)
  · refine (congrArg (fun p => mean (lawWith H p h) F) (three h₁ h₂ hit hs hi)).trans_le ?_
    simp only [mean_lawWith_sample_seq, mean_lawWith_seq _ _ (pads ..), mean_lawWith_map, mean_lawWith_sample, ← mean_add_const, G, ← mean_both]
    refine mean_mono _ fun a _ => mean_mono _ fun b _ => mean_le _ fun fresh _ => mean_mono _ fun e _ => ?_
    have := next.le e (done m i run t y key pair a b.1 fresh e) b.2 _ _ (inv_done inv hr hm)
    rwa [strip_done] at this
  · refine (mean_comm ..).trans (mean_congr _ fun x hx => ?_)
    obtain ⟨salt', a₁, a₂, hit'⟩ := inv.fits x hx _ r hr
    obtain ⟨s', got', hit'⟩ := hit' i hi
    obtain rfl := Option.some.inj (got.symm.trans got')
    obtain ⟨rfl, e₁⟩ := Prod.mk.inj (Option.some.inj (h₁.symm.trans a₁))
    obtain ⟨e₂, e₃⟩ := unique hit hit' hs hi
    rw [inv.noises r i fun v w => (inv.good.number _ _ hr).2 v w ▸ hm]
    refine congrArg _ (funext fun a => (mean_map ..).trans (congrArg _ (funext fun ψ => ?_)))
    refine .trans ?_ (congrArg (fun p => mean (lawWith H p h) _) (four h₁ h₂ hr)).symm
    generalize e₄ : @update _ _ (fun _ _ => propDecidable _) ψ (r, i) a = ψ'
    replace e₄ : (build C x ψ' r).2 i = a := e₄ ▸ @update_self _ _ (fun _ _ => propDecidable _) ..
    have e₅ : (fun l => (build C x ψ' r).1.2.2 (min i l) (max i l)) = pair := e₃.symm
    simp only [mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, own_build, ← e₂, e₄, e₅]
    rfl

end Glaze.Game.Generated.Plant.Writing
