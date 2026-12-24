import Gyre.Records.Proof.RareDeal
/-! # Bad events of game 4 are rare -/
noncomputable section
namespace Gyre.Records
namespace Rare
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay closed_calls calls_bind0 calls_bindL calls_each0 calls_elim)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

/-- The dealings that a move can name. -/
def named (s : State p π) (mv : Move p π) : Set (Dealing p π) :=
  (match mv with | .start _ job _ => job.dealt | .receive _ sid V .. => sid.1.dealt ∪ V.dealt sid | _ => ∅) ∪
  (s.procs[mv.proc]?).elim ∅ fun x => x.job.dealt ∪ x.members.elim ∅ fun M => x.script.elim ∅ (·.dealt (x.job, M.1)) ∪
    match mv with | .test _ D h _ _ => Script.dealt ⟨D, h, []⟩ (x.job, M.1) | _ => ∅
/-- A bound on the dealings that one call names. -/
def span (p : Setup) (π : Primitives) : ℕ := p.N * (π.slots + 1) + p.N + (p.N * (π.slots + 1) + (p.N + p.N))
theorem named_card (s : State p π) (mv : Move p π) : (named s mv).encard ≤ span p π := by
  have el {γ : Type} (o : Option γ) (f : γ → Set (Dealing p π)) (c : ℕ∞) (h : ∀ a, (f a).encard ≤ c) : (o.elim ∅ f).encard ≤ c := by
    cases o; simp; exact h _
  refine card_union ?_ (el _ _ _ fun x => card_union (Job.dealt_card _) (el _ _ _ fun M =>
    card_union (el _ _ _ fun _ => Script.dealt_card ..) ?_))
  · split
    exacts [(Job.dealt_card _).trans (by exact_mod_cast Nat.le_add_right ..), card_union (Job.dealt_card _) (Script.dealt_card ..), by simp]
  · split; exacts [Script.dealt_card .., by simp]
theorem strict_cases (m : Mem p π) (mv : Move p π) : strict 3 m mv = mv ∨ (strict 3 m mv).proc = mv.proc ∧
    (∀ n M e a b, strict 3 m mv ≠ .deal n M e a b) ∧ (∀ n D h a b, strict 3 m mv ≠ .test n D h a b) := by
  unfold strict sieve
  repeat' split
  all_goals first | exact .inl rfl | exact .inr ⟨rfl, by simp, by simp⟩

variable (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
theorem good_move {X : Ctx p π} (gifts) (m : Mem p π) (mv : Move p π) (hU : named X.t mv ⊆ X.U)
    (hm : ∀ n M e a b, mv = .deal n M e a b → X.t.procs[n]? = none) :
    Good X (ahead mv >>= fun _ => trueRun z (widthOf Γ H E) ω gifts (drive enc Γ H E (strict 3 m mv) X.t)) p.N fun y => Kept X.t y.2 := by
  obtain ⟨u1, u2⟩ := Set.union_subset_iff.1 hU
  have job (x) (hx : X.t.procs[mv.proc]? = some x) (M) (hM : x.members = some M) :
      x.job.dealt ⊆ X.U ∧ (∀ V ∈ x.script, V.dealt (x.job, M.1) ⊆ X.U) ∧
      ∀ n D h a b, mv = .test n D h a b → Script.dealt ⟨D, h, []⟩ (x.job, M.1) ⊆ X.U := by
    simp only [hx, hM, Option.elim, Set.union_subset_iff] at u2
    exact ⟨u2.1, fun V hV => by simpa [Option.mem_def.1 hV] using u2.2.1, fun n D h a b e => by subst e; exact u2.2.2⟩
  have pr : (strict 3 m mv).proc = mv.proc := (strict_cases m mv).elim (by intro e; rw [e]) (·.1)
  have hm' n M e a b (h : strict 3 m mv = .deal n M e a b) : X.t.procs[n]? = none :=
    (strict_cases m mv).elim (fun c => hm _ _ _ _ _ (c ▸ h)) fun c => (c.2.1 _ _ _ _ _ h).elim
  refine .bind0 ?_ fun _ => .trueRun z _ ω gifts ?_ ((mark_isK.driveN enc Γ H E _ _ hm' (fun _ _ _ _ _ _ => ⟨fun _ _ _ _ _ => rfl, rfl⟩)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl).mono (by omega)) (drive_leaves enc Γ H E _ _ hm')
  · unfold ahead; split
    · exact .map (Still.task u1).run
    · have a := Set.union_subset_iff.1 u1
      exact .map (Still.run (.bind (.batch a.1) fun _ => .bind (.view a.2) fun _ => .pure _))
    · refine .get fun s hs => ?_
      split; swap; · exact .pure ..
      split; swap; · exact .pure ..
      rename_i x hx _ M hM
      exact .map (Still.view ((job x (hs ▸ hx) M hM).2.2 _ _ _ _ _ rfl)).run
    · exact .pure ..
  · refine ((mark_outside X.U).driveN enc Γ H E _ _ hm' (fun x hx M hM V hV => ?_) fun x hx M hM n D h a b e i y hy => ?_).mono (by omega)
    · obtain ⟨a, b, -⟩ := job x (pr ▸ hx) M hM
      simp [outside, In.dealt, a, b V hV]
    · obtain ⟨c, -, d⟩ := job x (pr ▸ hx) M hM
      have e' : mv = .test n D h a b := (strict_cases m mv).elim (fun c => c ▸ e) fun c => (c.2.2 _ _ _ _ _ e).elim
      have : ((x.job, M.1), i, y.wires) ∈ X.U := d _ _ _ _ _ e' ⟨i, y, hy, rfl⟩
      simp only [outside, In.dealt, Set.union_subset_iff, Set.singleton_subset_iff, c, this, and_self, not_true, decide_false]

/-- With `m` of `L` calls left. -/
def Top (L m : ℕ) (u : World p π) : Prop := ∃ t U, Inv t (Dealt t) U u ∧
  U.encard + (span p π * m : ℕ) ≤ (span p π * L : ℕ) ∧ len u + p.N * m ≤ p.N * L
def Hit (u : World p π) : Prop := u.1.clash ∨ Met u.1.shadow
def rate (p : Setup) (π : Primitives) (L : ℕ) : ℝ≥0∞ := (p.N * L + span p π * L : ℕ) / Fintype.card Digest
theorem top_step {L m : ℕ} (hm : 1 ≤ m) (x) {u : World p π} (h : Top L m u) :
    (∀ r ∈ (under (ro Index.law) (hostDeep z keys ω enc Γ H E) x u).support, Top L (m - 1) r.2) ∧
    mean (under (ro Index.law) (hostDeep z keys ω enc Γ H E) x u) (fun r => ind (Hit r.2)) ≤ ind (Hit u) + (p.N + 1 : ℕ) * rate p π L := by
  obtain ⟨t, U, i, c1, c2⟩ := h
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have ctx (W : Set (Dealing p π)) (hW : W.encard ≤ span p π) : ∃ X : Ctx p π, X.t = t ∧ X.D = Dealt t ∧ X.U = U ∪ W ∧
      X.L = p.N * L ∧ X.δ = rate p π L ∧ X.Inv u ∧ X.U.encard + (span p π * m : ℕ) ≤ (span p π * L : ℕ) := by
    have c : (U ∪ W).encard + (span p π * m : ℕ) ≤ (span p π * L : ℕ) := by
      refine le_trans ?_ c1
      calc _ ≤ U.encard + span p π + (span p π * m : ℕ) := by gcongr; exact (Set.encard_union_le _ _).trans (by gcongr)
        _ = _ := by push_cast; ring
    exact ⟨⟨t, Dealt t, U ∪ W, p.N * L, rate p π L, fun _ _ h => h, fun S hS => mean_unif_set S _ (hS.trans
      ((add_le_add le_rfl (le_self_add.trans c)).trans (by push_cast; rfl)))⟩, rfl, rfl, rfl, rfl, rfl,
      ⟨i.state, i.logged, i.priv, fun e he => .inl (i.keys e he), i.nodup, fun x hx => (i.loose x hx).trans Set.subset_union_left⟩, c⟩
  have close {γ : Type} {l : PMF γ} {φ ψ : γ → Prop} {k : ℕ} (hk : k ≤ p.N + 1) (a : ∀ r ∈ l.support, ¬ u.1.clash → φ r → ψ r)
      (b : mean l (fun r => ind (ψ r)) ≤ ind (Met u.1.shadow) + k * rate p π L) :
      mean l (fun r => ind (φ r)) ≤ ind (Hit u) + (p.N + 1 : ℕ) * rate p π L := by
    by_cases c : u.1.clash
    · exact (mean_ind_le_one _ _).trans ((ind_pos (p := Hit u) (.inl c)).ge.trans le_self_add)
    · exact (mean_ind_mono _ fun r hr => a r hr c).trans (b.trans (add_le_add (ind_mono .inr) (by gcongr)))
  have other (gf) (mv) (hd : ∀ n M e a b, mv = .deal n M e a b → t.procs[n]? = none) (g : Sent p π × Full p π → Full p π)
      (hg : ∀ y, (g y).shadow.state = y.2.shadow.state ∧ (g y).shadow.hashed = y.2.shadow.hashed ∧
        (g y).shadow.entries = y.2.shadow.entries ∧ (g y).loose = y.2.loose ∧ (g y).clash = y.2.clash) :
      let l := (lawWith (ro Index.law) (deep (do
        ahead mv
        let y ← trueRun z (widthOf Γ H E) ω gf (drive enc Γ H E (strict 3 (Full.mem { u.1 with gifts := gf }) mv) u.1.shadow.state)
        modify fun s => { s with state := y.2 }
        pure y.1) { u.1 with gifts := gf } >>= fun y => pure (y.1, g y)) u.2).map fun r => (r.1.1, r.1.2, r.2)
      (∀ r ∈ l.support, Top L m r.2) ∧ mean l (fun r => ind (Hit r.2)) ≤ ind (Hit u) + (p.N + 1 : ℕ) * rate p π L := by
    obtain ⟨X, e1, e2, e3, e4, e5, j, c⟩ := ctx _ (named_card t mv)
    subst e1
    obtain ⟨a1, a2⟩ := (good_move z ω enc Γ H E gf (Full.mem { u.1 with gifts := gf }) mv (e3 ▸ Set.subset_union_right) hd).out
      ({ u.1 with gifts := gf }, u.2) ⟨j.state, j.logged, j.priv, j.keys, j.nodup, j.loose⟩ (by rw [e4]; show len u + _ ≤ _; nlinarith)
    have e {γ : Type} (c : Sim p π (Sent p π)) (k : Sent p π × Full p π → γ) (m : Full p π) : (lawWith (ro Index.law) (deep c m >>= fun y =>
        pure (y.1, k y)) u.2).map (fun r => (r.1.1, r.1.2, r.2)) = (den c (m, u.2)).map fun r => (r.1, k (r.1, r.2.1), r.2.2) := by
      simp only [bind_pure_comp, lawWith_map, den, PMF.map_comp]; rfl
    rw [e, i.state, ← bind_assoc, den_bind]
    simp only [den_bind (modify _), den_modify, den_pure, PMF.pure_bind, PMF.map_bind, PMF.pure_map, mean_bind, mean_pure]
    refine ⟨fun r hr => ?_, close (k := p.N) (by omega) (fun r hr n h => ?_) (e5 ▸ a2)⟩
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨v, hv, rfl⟩ := hr
      obtain ⟨k, l, -, gr⟩ := a1 v hv
      refine ⟨v.1.2, X.U, ⟨(hg _).1, by simpa only [(hg _).2.1] using k.logged, fun a b c d h => Dealt.grows gr (e2 ▸ k.priv a b c d h),
        by simpa only [(hg _).2.2.1] using k.keys, by simpa only [(hg _).2.2.1] using k.nodup,
        by simpa only [(hg _).2.2.2.1] using k.loose⟩, c, ?_⟩
      simp only [len, (hg _).2.1] at *; nlinarith
    · simp only [Hit, Met, (hg _).2.1, (hg _).2.2.1, (hg _).2.2.2.2, (a1 r hr).2.2.1] at h
      exact h.resolve_left n
  cases x with
  | inl x =>
    obtain ⟨X, e1, e2, e3, e4, e5, j, c⟩ := ctx _ (x.dealt_card.trans (by exact_mod_cast Nat.le_add_right ..))
    have k1 : (isK (.inr x : Service p.N π ⊕ _)).toNat ≤ p.N := by
      cases x
      case kappa i _ => exact i.pos
      all_goals exact Nat.zero_le _
    obtain ⟨a1, a2⟩ := ((Good.read z (widthOf Γ H E) False (X := X) (e3 ▸ Set.subset_union_right)).mono k1).out u j (by rw [e4]; nlinarith)
    refine ⟨fun r hr => ?_, close (k := p.N) (by omega) (fun r hr n h => h.resolve_left ((a1 r hr).2.2.1 ▸ n)) (e5 ▸ a2)⟩
    obtain ⟨k, l, -⟩ := a1 r hr
    exact ⟨t, X.U, by simpa only [Ctx.Inv, e1, e2] using k, c, by simp only [Nat.add_sub_cancel]; nlinarith⟩
  | inr mv =>
    simp only [under, hostDeep, Nat.add_sub_cancel]
    split
    · rename_i n M e a b x hx
      rw [i.state] at hx
      obtain ⟨X, e1, e2, e3, e4, e5, j, c⟩ := ctx _ (named_card t (.deal n M e a b))
      subst e1
      have job : x.job.dealt ⊆ X.U := by
        rw [e3]; exact fun d hd => .inr (.inr (by rw [hx]; exact .inl hd))
      have nil : Deals (α := Sent p π) X (Dealing.own '' X.U) (pure none) := .none e2
      have fin (C : Sim p π (Option (Sent p π × Digest))) (hC : Deals X (Dealing.own '' X.U) C) :
          let l := (lawWith (ro Index.law) (deep C u.1 >>= fun y => pure (y.1.elim (({} : Sent p π), y.2) fun w =>
            (w.1, { y.2 with clash := y.2.clash ∨ ∃ x ∈ u.1.loose, w.2 ∈ x.names }))) u.2).map fun r => (r.1.1, r.1.2, r.2)
          (∀ r ∈ l.support, Top L m r.2) ∧ mean l (fun r => ind (Hit r.2)) ≤ ind (Hit u) + (p.N + 1 : ℕ) * rate p π L := by
        obtain ⟨a1, a2⟩ := hC.out u j (by rw [e4]; nlinarith)
        simp only [lawWith_seq, lawWith_pure, PMF.map_bind, PMF.pure_map, mean_bind, mean_pure]
        simp only [den, mean_map, PMF.mem_support_map_iff, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at a1 a2
        refine ⟨fun r hr => ?_, close (k := 1) (by omega) (fun r hr n h => ?_) (by simpa only [e5, Nat.cast_one, one_mul] using a2)⟩
        · simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
          obtain ⟨v, hv, rfl⟩ := hr
          obtain ⟨⟨t', k⟩, l, -⟩ := a1 v hv
          refine ⟨t', X.U, ?_, c, ?_⟩
          · cases v.1.1 <;> exact ⟨k.state, k.logged, k.priv, k.keys, k.nodup, k.loose⟩
          · have : len (_, v.2) ≤ len u := l
            cases v.1.1 <;> simp only [len, Option.elim] at * <;> nlinarith
        · have cl := (a1 r hr).2.2
          cases hy : r.1.1 with
          | none => simp only [hy, Hit, Option.elim] at h; exact .inl (h.resolve_left (cl ▸ n))
          | some y =>
            simp only [hy, Hit, Option.elim] at h
            rcases h with (h | ⟨w, hw, h⟩) | h
            · exact (n (cl ▸ h)).elim
            · exact .inr ⟨y, rfl, Set.image_mono (j.loose w hw) (w.names_sub h)⟩
            · exact .inl h
      refine fin _ (.bind (.sample _) fun coins _ => .bind (.run z _ ((mark_outside _).admit0 enc _ n x M e a b coins)
        (mark_isK.admit0 enc ..) (admit_leaves enc ..)) fun r hr => ?_)
      split; swap; · exact nil
      refine .bind (Still.batch job).run fun _ _ => ?_
      split; swap; · exact nil
      exact .bind (.idealG _) fun _ _ => .bind (.sample _) fun _ _ => .core z _ enc e2 (Set.encard_image_le _ _) hx (hr rfl).1
        (hr rfl).2 _ _ _ _ _ (fun _ => _) _ _ (fun _ _ => _) fun _ _ _ => ⟨rfl, rfl, rfl⟩
    · rename_i mv _ _ nd
      refine other _ mv (fun n M e a b h => ?_) (fun _ => _) fun y => by split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      subst h
      cases hx : t.procs[n]? with
      | none => rfl
      | some x => exact (nd n M e a b x rfl (i.state ▸ hx)).elim
theorem top_short {L m : ℕ} (hN : p.N ≤ 2 ^ 20) (hs : π.slots ≤ 2 ^ 40) (hL : L ≤ 2 ^ 300) {u : World p π} (h : Top L m u) :
    u.1.shadow.entries.length < q ^ 16 := by
  obtain ⟨t, U, i, c, -⟩ := h
  have : ((u.1.shadow.entries.map Entry.key).toFinset.card : ℕ∞) ≤ (span p π * L : ℕ) := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    refine (Set.encard_le_encard fun d hd => ?_).trans (le_self_add.trans c)
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hd); exact i.keys e he
  rw [List.toFinset_card_of_nodup i.nodup, List.length_map, Nat.cast_le] at this
  calc _ ≤ (2 ^ 20 * (2 ^ 40 + 1) + 2 ^ 20 + (2 ^ 20 * (2 ^ 40 + 1) + (2 ^ 20 + 2 ^ 20))) * 2 ^ 300 :=
        this.trans (by unfold span; gcongr)
    _ < q ^ 16 := by decide +kernel
end Rare
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Suite)
open Gyre.Keyed (Digest dist dist_bind dist_sample dist_pure)
open scoped ENNReal
open Rare in
theorem rare (Γ : Suite) : Rare Γ := fun p π enc H E 𝒜 _ _ Q a ⟨hN, _, hs, _, _, c, hL, _⟩ => by
  refine Env.pr_le_ofReal _ (by positivity) ?_
  rw [show Env.closed.law _ = dist _ from Env.law_fixed _ _, ← mean_ind_true]
  simp only [dist_bind, dist_sample, dist_pure, mean_bind, mean_pure]
  refine mean_le _ fun z _ => mean_le _ fun keys _ => mean_le _ fun ω _ => ?_
  have all : Law.Calls (fun _ => true) (𝒜 z.public) (Q + a) :=
    (((c _).1.or (c _).2).of_le fun x _ => by cases x <;> rfl).law
  have start : Top (Q + a) (Q + a) ((.start, fun _ => none) : World p π) :=
    ⟨_, ∅, ⟨rfl, by simp, by simp, by simp [Full.start], by simp [Full.start], by simp [Full.start]⟩,
      by simp, by simp [len, Full.start]⟩
  have step := fun m (hm : 1 ≤ m) x u h => top_step z (nth keys) ω enc Γ H E (L := Q + a) (m := m) hm x (u := u) h
  rw [Env.mean_law]
  refine (mean_pure _ _).le.trans ?_
  refine (mean_ind_mono _ fun _ _ h => h.2).trans ?_
  refine (mean_lawWith_serve (ro Index.law) _ _ _ (fun _ => none) fun r => ind (Full.Bad r.1.2)).le.trans ?_
  refine (mean_ind_mono _ (E' := fun r => Hit r.2) fun r hr b => ?_).trans
    ((mean_lawWith_le_calls (Ψ := fun u => ind (Hit u)) (Inv := Top (Q + a)) (c := fun _ => true)
      (fun x u m l h => (step m l x u h).1)
      (fun x u m l h => by simpa using (step m l x u h).2) all all start).trans ?_)
  · obtain ⟨m, h⟩ := lawWith_inv_calls (Inv := Top (Q + a)) (o := fun _ => true) (fun x u m l h => (step m l x u h).1) all start r hr
    exact b.imp id fun b => b.resolve_left (top_short hN hs hL h).not_ge
  · have card : (Fintype.card Digest : ℝ≥0∞) = 2 ^ 512 := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, show (512 : ℕ) = 8 * 64 from rfl, pow_mul]; norm_num
    rw [ind_neg (by simp [Hit, Met, Full.start]), zero_add, rate, card, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← mul_div_assoc, ← mul_div_assoc]
    refine ENNReal.div_le_div_right ?_ _
    rw [show (8 * (p.N : ℝ) ^ 2 * (π.slots + 2) * (Q + a + 1) ^ 2) = (8 * p.N ^ 2 * (π.slots + 2) * (Q + a + 1) ^ 2 : ℕ) by push_cast; ring, ENNReal.ofReal_natCast]
    rw [← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
    generalize Q + a = L
    rcases p.N.eq_zero_or_pos with h0 | h0
    · simp [span, h0]
    calc _ = L * ((p.N + 1) * (p.N * (2 * π.slots + 6) * L)) := by unfold span; ring
      _ ≤ (L + 1) * ((2 * p.N) * (p.N * (4 * π.slots + 8) * (L + 1))) := by gcongr <;> omega
      _ = _ := by ring
end Gyre.Records
