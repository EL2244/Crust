import MoulinMajority.Sealed.Keys.Stored.Control
import MoulinMajority.Sealed.Keys.Stored.Made
import MoulinMajority.Sealed.Keys.Stored.Proof
import MoulinMajority.Sealed.Keys.Witness.Hands
import MoulinMajority.Sealed.Keys.Secret.Falls
/-! # A resharing whose masked key is moved -/
noncomputable section
namespace MoulinMajority.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval fixed_bind fixed_map)
open MoulinMajority.Sessions (types Memory)
open MoulinMajority.Sealed.Seen (needsAt tagsAt On sent put_at Stand)
open MoulinMajority.Witness hiding honest Keys Ready Signs Hands Stored Named
open Shared.Games Moulin.Proof

theorem round_bent {G : Setup} {W : Wire G} {o : Tables G} {dec p t rid d M c δ i₀} {b b' : Party G → Message G} (f : Flat o) (hW : Undoes W dec)
    (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid)
    (h₀ : tagging t d = everyone t) (h₁ : tagging t (d + 1) = everyone t) (going : ∀ i, ¬ Ends t i d) {P P' : Party G → Memory G → Prop} {v : Party G → Vals}
    {E E' : Party G → Finset (Party G)} {R Z x} (h : Now o dec p t rid d M P v b E R Z c x) (all : everyone t = univ)
    (step : ∀ i m, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare G i) rid x.1 th') (replied i t m (v i) rid 0 { joint t (everyone t) false b with sum := (joint t (everyone t) false b).sum + δ }
        (handedTo t false b i) fun j => tagsAt (inner o) 0 x.1 E b j i) =
        ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', none)) ∧ m'.batch.isSome ∧ Slim (b' i) ∧ P' i m') :
    ∃ x' c', ran o (bentOn W dec δ i₀ p t x) c = (x', c') ∧ Now o dec p t rid (d + 1) M P' v b' E' R (fun _ => none) c' x' := by
  obtain ⟨sum, list, hl, hsum, r₁⟩ := reply_ran h.carry t false c
  have : Nonempty (Memory G) := ⟨{}⟩
  have : Nonempty (Seat G) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  have mem (j) : j ∈ everyone t := all ▸ mem_univ j
  choose! a ha st pm sh ag using fun i u => h.seat i u (going i)
  choose! wt m e hb slim pm' using fun i u => step i _ (pm i u)
  obtain ⟨w', c', a', zz, r₂, tidy, car, went, off, fin⟩ := answers (b' := b') (z := fun _ => none) (m := m) (y' := tagsAt (inner o) 0 _ E' b') f hW hw h.tidy h₁.symm nb hM
    (fun i u => ⟨ha i u, st i u, wt i u⟩) hl (by rw [h₀]; exact hsum) (by rw [h₀]) (fun i u => ⟨by rw [sh i u]; exact e i u _, hb i u, slim i u⟩)
    fun j u => (u (mem j)).elim
  refine ⟨(_, w'), c', (ran_then o r₁).trans ((ran_then o (c' := c) rfl).trans ((ran_then o r₂).trans rfl)), tidy,
    fun i u v => ⟨a' i, by rw [went.desk, if_pos u]; exact update_self .., (fin i u).2.2.2.2.2.2 v,
    (fin i u).2.2.2.2.1 ▸ pm' i u, (fin i u).2.2.2.1.trans (sh i u), by rw [(fin i u).2.2.2.2.2.1, ag i u]⟩, car, fun i => ?_, fun i q u => ?_,
    went_line went (fun i u => by rw [(fin i u).1, ag i u]) h.line, fun i => ⟨(fin i (mem i)).2.1, fun u => by rw [(fin i u).1, ag i u]; rfl⟩⟩
  · rw [went.desk, if_pos (mem i), List.map_append, h.recs, Option.map_eq_none_iff.1 (fin i (mem i)).2.2.1]; exact List.append_nil _
  · rw [went.desk, if_pos (mem i)]; exact (update_of_ne u.ne' ..).trans (h.free i q u)
variable {W : Wire (trio 2)} {o : Tables (trio 2)} {dec : Bytes → Inner (trio 2)} {M : Task (trio 2) → Dig → Prop} {key : KeyInfo} {cy : ℕ → Vals}
  {c : Config (layered W)}
/-- Rounds 1 to 6. After them each new party is about to store the share δ on an empty reply. -/
theorem six_bent (f : Flat o) (hW : Undoes W dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c) (home : key.committee = 0) (c0 : cy 0 = 0)
    (hM : M (th key) 1) (name : ∀ u, o (.inl (.inr (.hash (.rid (th key) u)))) = (1 : Dig))
    (hT : ∀ q a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run 1 q))))) a b))) = (0 : Table (trio 2)) a b) {R}
    (recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (free : ∀ i q, 1 ≤ q → (c.state i).2.procs q = none)
    (line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = 1) ∧ (r = 1 → k < 0))
    (old : ∀ j ∈ (trio 2).members 0, ∃ κ, (c.state j).2.records.lookup key = some (curve 1 cy ((trio 2).point j), κ)) {δ} (hδ : cut (2944, 1280) δ = δ) (i₀) :
    ∃ x c' u q v, ran o (meetOn W 1 (th key) >>= roundsOn W dec 1 (th key) 2 >>= bentOn W dec δ i₀ 1 (th key) >>= roundOn W dec 1 (th key) false) c = (x, c') ∧
      Now o dec 1 (th key) 1 5 M (Holding u q) v (fun _ => {}) (fun _ => everyone (th key)) R (fun _ => none) c' x ∧
      ∀ j ∈ (trio 2).members 1, EveryL Calm1H Witness.Served (q j) ∧ ∃ s k sh k', q j = .send s k ∧ s.spread = false ∧ s.body (u j) = {} ∧ s.echo = everyone (th key) ∧
        k {} 0 = .ask (.store { key with runNo := code 1, committee := 1 } sh) (fun _ => .send { echo := (th key).receivers } k') ∧ sh (u j) = δ := by
  let t := th key
  have all : everyone t = univ := trio2_union
  have hne : t.receivers ≠ ∅ := by show (trio 2).members 1 ≠ ∅; decide
  let v (j) : Vals := if j ∈ (trio 2).members 0 then curve 1 cy ((trio 2).point j) else 0
  let u (j) : OutputShares := fun x => if j ∈ (trio 2).members 0 ∧ x = .key then v j else 0
  choose K₀ k₁ k₂ e₀ e₁ e₂ e₃ using hand_opens hne
  obtain ⟨x₁, c₁, r₁, b₁⟩ := meet_on (W := W) (dec := dec) (p := 1) (t := t) f h (More.th_ok home) nofun hM name hT recs free line (v := v) (fun i _ => by
    unfold Desk.holds; split_ifs with m
    · obtain ⟨κ, e⟩ := old i m; exact ⟨κ, e.trans (by rw [show v i = _ from if_pos m])⟩
    · exact ⟨_, by rw [show v i = 0 from if_neg m]⟩) fun j => ⟨_, e₀ j, e₁ j⟩
  have deal (j) : ({ deal := fun b => t.plan.entry t j ⟨fun _ => (0, 0), 0, 0⟩ b } : Message (trio 2)) = {} :=
    congrArg (fun z => ({ deal := z } : Message (trio 2))) (funext₂ fun b i => entry_zeroK t t.plan j i _ rfl b)
  obtain ⟨x₂, c₂, r₂, b₂⟩ := round_all f hW hw rfl all hM (by decide) (b₁.mono (P' := fun j => Bare _ (k₁ j) j) (b' := fun _ => {})
      (fun j _ m e => ⟨_, e, rfl, rfl, rfl, rfl⟩) (funext fun j => (if_pos (all ▸ mem_univ j)).trans (deal j)) rfl rfl rfl)
    (P' := fun j => Bare { echo := everyone t, step := .commit } (k₂ j) j) (b' := fun _ => {}) (E' := fun _ => everyone t) fun i m h => by
      obtain ⟨wt, a, hi, ow, z⟩ := bare_step (o := o) (t := t) (rid := 1) (th := x₁.1) (v := v i) (E := fun _ => ∅) rfl h rfl (deal i) fun _ => id
      exact ⟨wt, { batch := some { a with wait := some (k₂ i), log := ({ echo := everyone t, step := .commit }, {}) :: a.log } }, fun th' => ((z th').1 _ _ (e₂ i)).trans (by rw [sent keyed_bare false hi (E := fun _ => everyone t) (b := fun _ => {}) rfl rfl]),
        rfl, slim_blank, _, rfl, hi, ow, rfl, rfl⟩
  let b₃ (j) := (sent0 t j).body (u j)
  let y₀ := joint t (everyone t) false b₃
  let y : Broadcast (trio 2) := { y₀ with sum := y₀.sum + δ }
  obtain ⟨cx, hx⟩ := fit_zero_some (trio 2).point t.parties t.f
  have x0 : cx 0 = 0 := fit_zero_at _ _ (trio2_inj 0) (trio2_le 0) _ (by show (3 - 1) / 2 + 1 ≤ #((trio 2).members 0); decide) (fun _ _ => rfl) hx
  obtain ⟨cz, hz⟩ := fit_zero_some (trio 2).point t.receivers ((trio 2).f 1)
  have z0 : cz 0 = 0 := fit_zero_at _ _ (trio2_inj 1) (trio2_le 1) _ (by show (3 - 1) / 2 + 1 ≤ #((trio 2).members 1); decide) (fun _ _ => rfl) hz
  have tail₀ : skip (2944, 1280) y₀.sum = 0 := by
    have one (j) (k) : skip (2944, 1280) (b₃ j).sum k = 0 := by
      simp only [b₃, sent0]; split_ifs with m
      · simp [skip, cut, heldH, m, cat, u]
      · simp [skip]
    funext k
    refine Eq.trans (b := ∑ j ∈ t.parties, skip (2944, 1280) (b₃ j).sum k) ?_ (sum_eq_zero fun j _ => one j k)
    simp only [y₀, joint, skip, Finset.sum_apply]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have tail : skip (2944, 1280) y.sum = 0 := by
    funext k
    have a := congrFun tail₀ k
    have b : skip (2944, 1280) δ k = 0 := by rw [← hδ]; simp [skip, cut]
    simp only [skip, Prod.mk_eq_zero, Pi.zero_apply] at a b
    simp [skip, y, a.1, a.2, b.1, b.2]
  have head₀ : cut (2944, 1280) y₀.sum = 0 := by
    have := More.sum_four (key := key) c0 (own := u) fun j m => ⟨by simp [u, v, m], by simp [u], by simp [u]⟩
    rwa [show (th key).dealers.toFinset = t.parties from sort_toFinset _ _] at this
  have head : cut (2944, 1280) y.sum = δ := by
    refine Eq.trans (b := cut (2944, 1280) y₀.sum + cut (2944, 1280) δ) (funext fun k => ?_) (by rw [head₀, hδ, zero_add])
    simp only [cut, y, Pi.add_apply]; ext <;> dsimp <;> split_ifs <;> simp
  choose p₀ g₀ p₁ g₁ p₂ g₂ g₃ using fun j => hand_steps (t := t) key 1 (code 1) j y y.list hx hz (by
    rw [x0, z0, ResharingField.wide_zero, sub_zero, fitSum_zero_w _ _ tail])
  have v₀ (j) : EveryL Calm1H Witness.Served (.send (sent0 t j) (p₀ j)) := g₀ j ▸ everyH_handQ _ key 1 j (code 1)
  have v₁ (j) : EveryL Calm1H Witness.Served (.send (sent1 t j) (p₁ j)) := g₁ j ▸ (v₀ j).2 _ _
  have v₂ (j) : EveryL Calm1H Witness.Served (.send (sent2 t j (ResharingField.wide (cx 0))) (p₂ j)) := g₂ j ▸ (v₁ j).2 _ _
  have coin (j) : (sent1 t j).body (u j) = {} := congrArg (fun z => ({ entry := z } : Message (trio 2))) (funext fun _ => by simp [u])
  have sums (j) : (sent2 t j (ResharingField.wide (cx 0))).body (u j) = {} := congrArg (fun z => ({ entry := z } : Message (trio 2))) (funext fun _ => by
    rw [x0, ResharingField.wide_zero]
    split_ifs
    · refine fitSum_zero_w _ _ ?_
      unfold heldH; split_ifs <;> funext k <;> simp [u, skip, cat]
    · rfl)
  obtain ⟨x₃, c₃, r₃, b₃'⟩ := round_all f hW hw rfl all hM (by decide) b₂ (P' := Holding u fun j => .send (sent0 t j) (p₀ j)) (b' := b₃) (E' := fun _ => ∅) fun i m h => by
    obtain ⟨wt, a, hi, ow, z⟩ := bare_step (o := o) (t := t) (rid := 1) (th := x₂.1) (v := v i) (E := fun _ => everyone t) rfl h rfl rfl fun _ => id
    refine ⟨wt, ⟨some a, update m.phases 0 (some ⟨i, a.transcript, u i, [(sent0 t i, b₃ i)], some (p₀ i), none⟩)⟩, fun th' => ((z th').2 _ (e₃ i)).trans ?_, rfl,
      (on_resharing t i key 1 0).1 _ ⟨by simp [u, cut_zero'], by simp [u, cut_zero']⟩, _, _, _, rfl, put_at .., rfl, rfl, rfl, rfl, rfl⟩
    rw [entered_zero ow, show handQ _ key 1 i (code 1) = _ from g₀ i]
    exact eval_onward (s := sent0 t i) (k := p₀ i) _ (v₀ i) rfl rfl (E := fun _ => ∅) (b := b₃) rfl rfl
  obtain ⟨x₄, c₄, r₄, b₄⟩ := round_bent (δ := δ) (i₀ := i₀) f hW hw (fun _ _ _ (e : th key = _) => nomatch e) hM rfl rfl (fun _ e => absurd e.2.2 (by decide)) b₃' all
    (P' := Holding u fun j => .send (sent1 t j) (p₁ j)) (b' := fun _ => {})
    (E' := fun _ => t.parties) fun i m h => late_inner (q' := fun j => .send (sent1 t j) (p₁ j)) h (v₀ i) (l := y.list) (z := none) (b' := fun _ => {}) (E' := fun _ => t.parties) (fun s k e => by
      cases e; exact ⟨rfl, rfl, if_pos ⟨all ▸ mem_univ i, nofun⟩, nofun, by rw [g₁]; rfl, by rw [g₁]; rfl⟩) ⟨_, _, rfl, rfl, (coin i).symm⟩ slim_blank
  obtain ⟨x₅, c₅, r₅, b₅⟩ := round_all f hW hw rfl all hM (by decide) b₄ (P' := Holding u fun j => .send (sent2 t j (ResharingField.wide (cx 0))) (p₂ j))
    (b' := fun _ => {}) (E' := fun _ => everyone t) fun i m h => by
      rw [joint_blank]
      exact late_inner (q' := fun j => .send (sent2 t j (ResharingField.wide (cx 0))) (p₂ j)) h (v₁ i) (l := 0) (z := none)
        (b := fun _ => {}) (b' := fun _ => {}) (E' := fun _ => everyone t) (fun s k e => by
        cases e; exact ⟨rfl, (coin i).symm, rfl, fun _ m => ⟨m, rfl⟩, by rw [g₂]; rfl, by rw [g₂]; rfl⟩) ⟨_, _, rfl, rfl, (sums i).symm⟩ slim_blank
  refine ⟨x₅, c₅, u, _, v, (ran_then o ((ran_then o ((ran_then o r₁).trans ((ran_then o ((ran_then o (ran_pure o _ _)).trans r₂)).trans r₃))).trans r₄)).trans r₅, b₅,
    fun j m => ⟨v₂ j, ?_⟩⟩
  obtain ⟨k', e⟩ := g₃ j m
  exact ⟨_, _, _, k', rfl, rfl, sums j, rfl, e, by rw [show u j .keyMask = 0 by simp [u], zero_add, head]⟩
theorem fixed_parted {G : Setup} {W : Wire G} (o : Tables G) (g : Config (layered W)) :
    fixed o (parted () g) = .pure (((kept g).Torn fun ρ => o (.inl (.inl (.a ρ)))) ∧ Budget g.log ∧ Capped g.log) := by
  have via {α : Type} (p : Box.X α) : fixed o (p.via fun z => .ask (.inl (.inl z)) .ret) = fixed (fun z => o (.inl (.inl z))) p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg q.bind (funext ih)
    | ask x k ih => exact ih _
  rw [parted, fixed_bind, via, LateNames.fixed_torn, PMF.pure_bind]
  exact congrArg PMF.pure (by rw [decide_eq_true_eq])
/-- A goal that holds after a path has a chance above 0. -/
theorem reached {G : Setup} {W : Wire G} {o} {p : Net W Unit} {win : Goal (layered W) Unit} {y} (my : y ∈ (fixed o ((model W).play G.corrupt fun _ => p)).support)
    (f : fixed o (win () y.2) = .pure True) : 0 < risk W win fun _ => p := by
  rw [risk, Model.adv, MoulinMajority.Threshold.pr_lazy]
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 (Moulin.Base.Four.Wit.Walk.Walk.lazy (full o) (MoulinMajority.Witness.walk_of_mem_fixed o _ ?_) _ nofun))
    (PMF.apply_ne_top _ _)
  rw [fixed_map, Model.game, fixed_bind]
  refine (PMF.mem_support_map_iff ..).2 ⟨True, (PMF.mem_support_bind_iff ..).2 ⟨y, my, ?_⟩, by simp⟩
  show True ∈ (fixed o (win () y.2)).support
  rw [f]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem passes_nought (r : Row) : Moulin.Proof.Passes r 0 := by
  have p (n : ℕ) (j : Fin n) : Common.part (0 : Vec n ℤ) j = 0 := rfl
  have g : Moulin.Proof.gram r 0 = 0 := by funext k; simp [Moulin.Proof.gram, Moulin.Proof.paired, p, Shared.Gauss.times]
  simp [Moulin.Proof.Passes, gram', g, sides]
/-- Shares of 0 in committee 0 and shares of δ in committee 1 are torn exactly if δ is not 0. -/
theorem torn_iff {l : Kept (trio 2)} {A δ} {key' : KeyInfo} (home : key.committee = 0) (t0 : key.t = 0) (c0 : cy 0 = 0) (e' : key' = { key with runNo := code 1, committee := 1 })
    (h : ∀ x, x ∈ l ↔ x.1 ∈ (trio 2).members 0 ∧ x.2 = (key, curve 1 cy ((trio 2).point x.1)) ∨ x.1 ∈ (trio 2).members 1 ∧ x.2 = (key', δ)) : l.Torn A ↔ δ ≠ 0 := by
  have ne : key' ≠ key := fun e => by have := congrArg KeyInfo.committee e; rw [e', home] at this; cases this
  refine ⟨fun ⟨x, mx, n⟩ e => n ⟨0, fun y my _ => ?_⟩, fun n => by_contra fun w => n ?_⟩
  · have one (z) (mz : z ∈ l) : z.2.1.rho = key.rho ∧ z.2.1.t = 0 := by
      rcases (h z).1 mz with ⟨-, u⟩ | ⟨-, u⟩ <;> rw [u]; exacts [⟨rfl, t0⟩, ⟨by rw [e'], by rw [e']; exact t0⟩]
    refine ⟨(one y my).1.trans (one x mx).1.symm, by simp [InRange, size], passes_nought _, ?_, ?_⟩
    · rw [(one y my).2]; funext k; simp [Common.image, Mat.app, modq, ringMul]
    rcases (h y).1 my with ⟨-, u⟩ | ⟨-, u⟩ <;> rw [u]
    · refine ⟨cy, c0.trans (More.plain_zero' _).symm, fun j _ v mv => ?_⟩
      rcases (h _).1 mv with ⟨-, w⟩ | ⟨-, w⟩
      · rw [home]; exact congrArg Prod.snd w
      · exact (ne (congrArg Prod.fst w).symm).elim
    · refine ⟨fun _ => 0, (More.plain_zero' _).symm, fun j _ v mv => ?_⟩
      rcases (h _).1 mv with ⟨-, w⟩ | ⟨-, w⟩
      · exact (ne (congrArg Prod.fst w)).elim
      · rw [show v = δ from congrArg Prod.snd w, e]; simp [curve]
  let i₀ : Party (trio 2) := ⟨0, by decide⟩
  obtain ⟨k, -, -, b⟩ := LateNames.binds _ l A (trio_ok 2) w (i₀, key, curve 1 cy ((trio 2).point i₀)) ((h _).2 (.inl ⟨show i₀ ∈ (trio 2).members 0 by decide, rfl⟩))
  have b₀ := (b key ((trio 2).members 0) (fun j => curve 1 cy ((trio 2).point j)) rfl (home ▸ Subset.refl _) (by rw [home]; decide) fun j m => (h (j, key, _)).2 (.inl ⟨m, rfl⟩)).2.2
  have b₁ := (b key' ((trio 2).members 1) (fun _ => δ) (by rw [e']) (by rw [e']) (by rw [e']; show (trio 2).f 1 < _; decide) fun j m => (h (j, key', δ)).2 (.inr ⟨m, rfl⟩)).2.2
  rw [through_curve (trio2_inj 0) (trio2_le 0) (by decide)] at b₀
  have c₁ := through_curve (trio2_inj 1) (trio2_le 1) (f := 0) (by decide) (fun _ => δ) 0
  simp only [curve, zero_add, range_one, sum_singleton, pow_zero, one_smul] at c₁
  rw [c₁] at b₁
  refine b₁.trans (Eq.trans (b := keyAndGram ((trio 2).params key.committee).row k) rfl (b₀.symm.trans ?_))
  simp [curve, sum_range_succ', c0]
theorem _root_.MoulinMajority.Sealed.Keys.bends : Bends := by
  obtain ⟨key, cy, W, dec, T, N, home, t0, c0, hW, made⟩ := made_with
  let t := th key
  let key' : KeyInfo := { key with runNo := code 1, committee := 1 }
  let M (t' : Task (trio 2)) (rid : Dig) := t' = .keygen 0 ∧ rid = 0 ∨ t' = t ∧ rid = 1
  let i₀ : Party (trio 2) := ⟨0, by decide⟩
  have h₀ : i₀ ∈ (trio 2).members 0 := by decide
  refine ⟨trio 2, W, dec, table Chain.table T 0, N, i₀, key, key', fun j => curve 1 cy ((trio 2).point j), trio_ok 2, rfl, hW, by decide, by decide, home, rfl, rfl, fun δ hδ => ?_⟩
  refine (fun (P Q : Prop) (a : Q → P) (b : Q) => And.intro (a b) b) _ _ (fun h n => ?_) fun o like => ?_
  · obtain ⟨y, my, -, -, -, f⟩ := h _ fun _ _ => rfl
    exact reached my (f.trans (congrArg _ (eq_true n)))
  obtain ⟨x₀, c₀, d, P, b, E, r₀, -, n₀⟩ := made o like M (.inl ⟨rfl, rfl⟩) fun _ c => c
  have f := akin_flat like
  have hw := akin_wide like
  have hM : M t 1 := .inr ⟨rfl, rfl⟩
  obtain ⟨x, c₅, u, q, v, r₅, n₅, last⟩ := six_bent f hW hw n₀.tidy home c0 hM (akin_name like _)
    (fun _ _ _ => (akin_streams like ..).trans (if_neg one_ne)) n₀.recs n₀.free
    (fun i r => ⟨(n₀.line i r).1, fun k m => have z : r = 0 := ((n₀.line i r).2 k m).1.elim id id; ⟨.inl z, fun e => (one_ne (e.symm.trans z)).elim⟩⟩)
    (fun j m => look_up (l := (c₀.state j).2.records) (by rw [n₀.recs, if_pos m]; simp) (by rw [n₀.recs, if_pos m]; simp)) hδ i₀
  have all : everyone t = univ := trio2_union
  have apart (j) (m : j ∈ (trio 2).members 0) : j ∉ t.receivers := by show j ∉ (trio 2).members 1; revert j; decide
  have either (j : Party (trio 2)) : j ∈ (trio 2).members 0 ∨ j ∈ (trio 2).members 1 := by revert j; decide
  obtain ⟨sum, list, hl, hsum, r₆⟩ := reply_ran (W := W) n₅.carry t false c₅
  have : Nonempty (Memory (trio 2)) := ⟨{}⟩
  have : Nonempty (Seat (trio 2)) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i (m : i ∈ t.receivers) => n₅.seat i (all ▸ mem_univ i) fun e => e.2.1 m
  let E' : Party (trio 2) → Finset (Party (trio 2)) := within t.receivers ∅ fun _ => t.receivers
  have inner' (i) (m : i ∈ t.receivers) : ({ t := t, source := (0, 0), nonce := 0, memory := (a i).proc.memory } : Proc (trio 2)).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare _ i) 1 x.1 th') (replied i t (a i).proc.memory (a i).share 1 0 (joint t (everyone t) false fun _ => {}) (handedTo t false (fun _ => {}) i)
        fun j => tagsAt (inner o) 0 x.1 (fun _ => everyone t) (fun _ => {}) j i) = ((.sent {}, tagsAt (inner o) 0 th' E' (fun _ => {}) i), m', some (key', δ))) ∧
      m'.batch.isSome := by
    obtain ⟨ev, s, k, z, k', e, sp, bd, ec, nx, z0⟩ := last i m
    rw [joint_blank]
    exact (late_inner (q' := fun _ => .send { echo := t.receivers } k') (b' := fun _ => {}) (pm i m) ev (l := 0) (fun s' k'' e' => by
      cases e.symm.trans e'
      exact ⟨by rw [sp]; rfl, bd.symm, rfl, fun _ w => ⟨ec ▸ w, rfl⟩, by rw [nx]; rfl, by rw [nx, ← z0]; rfl⟩) ⟨_, _, rfl, if_pos m, rfl⟩ slim_blank).imp_right
      fun ⟨m', a, b, _⟩ => ⟨m', a, b⟩
  choose! wt m' ev hb using inner'
  obtain ⟨y₇, c₇, a₇, z₇, r₇, t₇, -, w₇, -, s₇⟩ := answers (p := 1) (d := 5) (b' := fun _ => {}) (y' := tagsAt (inner o) 0 _ E' fun _ => {}) (z := fun _ => some (key', δ)) f hW hw n₅.tidy
    (show t.receivers = _ from rfl) (fun _ _ _ (e : th key = _) => nomatch e) hM
    (fun i m => ⟨ha i m, st i m, wt i m⟩) hl (fun i _ => hsum i (all ▸ mem_univ i)) rfl (fun i m => ⟨ev i m _, hb i m, slim_blank⟩)
    fun j m => ⟨rfl, if_neg (by rw [show E' j = ∅ from if_neg m]; exact notMem_empty _)⟩
  have run : ran o (bending W dec N δ i₀) ⟨⟨([], ()), []⟩, fun _ => ((0, 0), {}), {}⟩ = ((), c₇) := by
    refine (ran_then o r₀).trans ?_
    rw [find_one (b := key) (fun i y m => by rw [(n₀.said i).1] at m; split_ifs at m <;> cases m; rfl)
      ⟨i₀, List.mem_finRange _, (n₀.said i₀).1.trans (if_pos h₀)⟩]
    exact (ran_then o r₅).trans ((ran_then o r₆).trans ((ran_then o r₇).trans rfl))
  have recs (j) : (c₇.state j).2.records.map (fun z => (z.1, z.2.1)) = [if j ∈ (trio 2).members 0 then (key, curve 1 cy ((trio 2).point j)) else (key', δ)] := by
    have one {z : Option (Record (trio 2))} {y} (e : z.map (fun x => (x.1, x.2.1)) = some y) : z.toList.map (fun x => (x.1, x.2.1)) = [y] := by
      cases z <;> cases e; rfl
    rw [w₇.desk]
    by_cases m : j ∈ (trio 2).members 0
    · rw [if_neg (apart j m), n₅.recs, if_pos m, if_pos m]
    · have m' : j ∈ t.receivers := (either j).resolve_left m
      rw [if_pos m', List.map_append, one (s₇ j m').2.2.1, n₅.recs, if_neg m, if_neg m]; rfl
  have held (x) : x ∈ kept c₇ ↔ x.1 ∈ (trio 2).members 0 ∧ x.2 = (key, curve 1 cy ((trio 2).point x.1)) ∨ x.1 ∈ (trio 2).members 1 ∧ x.2 = (key', δ) := by
    rw [mem_kept, and_iff_right (t₇.clear.clean _), ← List.mem_map (f := fun z : Record (trio 2) => (z.1, z.2.1)), recs, List.mem_singleton]
    by_cases m : x.1 ∈ (trio 2).members 0
    · rw [if_pos m]; exact ⟨fun e => .inl ⟨m, e⟩, fun e => e.elim (·.2) fun e => (apart _ m e.1).elim⟩
    · rw [if_neg m]; exact ⟨fun e => .inr ⟨(either _).resolve_left m, e⟩, fun e => e.elim (fun e => (m e.1).elim) (·.2)⟩
  have one (P : Dig → Prop) (x) (h : ∀ y, P y → y = x) : {y | P y}.ncard ≤ 1 := (Set.ncard_le_ncard (t := {x}) h).trans (Set.ncard_singleton x).le
  have bud : Budget c₇.log := fun t' rid w => by
    have g (r) : Good c₇.log i₀ r := ⟨t₇.clear.clean _, by rw [w₇.ages, if_neg (apart i₀ h₀)]; exact (n₅.line i₀ r).1⟩
    rcases t₇.marks t' rid w with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨i₀, mem_union_left _ h₀, g _⟩, ⟨i₀, mem_union_left _ h₀, g _⟩]
  have cap : Capped c₇.log := ⟨one _ 0 fun y ⟨_, w⟩ => (t₇.marks _ y w).elim (·.2) (nomatch ·.1), one _ 1 fun y ⟨_, _, _, w⟩ => (t₇.marks _ y w).elim (nomatch ·.1) (·.2)⟩
  refine ⟨_, play_mem rfl _, ?_⟩
  rw [run]
  exact ⟨bud, cap, held, (fixed_parted o c₇).trans (congrArg _ (propext (((and_iff_left ⟨bud, cap⟩)).trans (torn_iff home t0 c0 rfl held))))⟩
theorem _root_.MoulinMajority.Sealed.Keys.tears : Tears := fun G l A x mx h => ⟨x, mx, fun ⟨k, u⟩ => by
  obtain ⟨-, a, p, t, c, -, q⟩ := u x mx rfl
  rcases h with ⟨y, my, e, n⟩ | n | ⟨v, s, sub, held, n⟩ | ⟨m, v, n, held⟩
  · exact n (Prod.ext (u y my e).1 ((u y my e).2.2.2.1.symm.trans t))
  · exact n ⟨k, a, p, t⟩
  · rw [fit, dif_pos ⟨c, fun j m => q j (sub m) _ (held j m)⟩] at n; cases n
  · exact n ((q _ m _ held).trans (q _ m _ mx).symm)⟩
end MoulinMajority.Sealed.Keys.Seen
