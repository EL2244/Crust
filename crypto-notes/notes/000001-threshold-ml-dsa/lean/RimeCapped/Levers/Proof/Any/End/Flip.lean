import RimeCapped.Levers.Proof.Any.End.After
import RimeCapped.Levers.Proof.Any.End.Masses
/-! # Any T of N: the flip of one team

Wins at an input that the team m wrote and that was never flagged are bounded by wins at inputs of its candidates that it did not write. -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open RimeCapped.End (Table hro Loaded ball)
open Levers.End (Tidy fill fill_update len_input avg_mono tails ranked_some)
open scoped ENNReal
variable {G : Sharing} {x φ : Centre} {a : Rho × Mat} {shown : Key G} {img : Vec 6 Fq → Vec 6 Fq} {m : Name G} {t : Team G}

/-- The law ν arms with a fit value at the mass π and not at the mass π', and these masses meet the ratio l at the weight w. -/
def Mixed (ρ : Row) (ch : Out → Challenge) (ν : PMF (Option (Out × Challenge))) (l w : ℝ≥0∞) : Prop := ∃ π π' : ℝ≥0∞, (π ≠ 0 → ∃ o, ρ.Fits (ch o)) ∧
  (∀ φ, mean ν φ = π * mean (fitLaw ρ ch) (fun o => φ (some (o, ch o))) + π' * φ none) ∧
  (∀ N : ℕ, N + ρ.k = ρ.g → π / (ρ.g : ℕ) * w * (ρ.k : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N)) ∧
  ∀ N : ℕ, N + 1 + ρ.k = ρ.g → π / (ρ.g : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N)
/-- The weight of a win at a planted pick, for the signers S. -/
def weight (S : Signers G) : ℝ≥0∞ := .ofReal ((G.ρ.M ^ #S.honest - 1) / (G.ρ.M - 1))
/-- The pick of rank n. -/
def Aiming.pick (z : Aiming G) (cs : Fin G.ρ.G → Challenge) (n : Fin G.ρ.k) : Option (Bytes × Challenge) := picked z.x.rate z.x.mu z.k.I z.a cs n
section Sow
variable {z : Aiming G} {cs : Fin G.ρ.G → Challenge} {i : Fin G.ρ.g} {n : Fin G.ρ.k}
theorem sow_none (h : z.t.val.arm = none ∨ among cs (earlier cs) i = none) : sow z cs i n = (n, z.pick cs n, none, false) := by
  have : Levers.Sim.plant z.t.val.arm cs i = none := by obtain h | h := h <;> simp [Levers.Sim.plant, h]
  simp only [sow, this]; rfl
theorem sow_some {o c j} (ha : z.t.val.arm = some (o, c)) (h : among cs (earlier cs) i = some j) : sow z cs i n =
    let hit := Levers.Sim.ranked (update cs j c) (z.x.rate z.k.I z.a (update cs j c)) j
    (hit.getD n, z.pick (update cs j c) (hit.getD n), some (z.y j, o), hit.isSome) := by
  have : Levers.Sim.plant z.t.val.arm cs i = some (j, o, c) := by simp [Levers.Sim.plant, ha, h]
  simp only [sow, this]; rfl
theorem pick_ranked {j u} (h : Levers.Sim.ranked cs (z.x.rate z.k.I z.a cs) j = some u) : z.pick cs u = some (z.y j, cs j - G.ρ.fixed) := by
  simp only [Aiming.pick, picked, ranked_some h, Option.map_some]; rfl
end Sow

theorem aimed_self {S : Source G} (u : Joint S) (n z t y o) : (u.aimed n z t (some (y, o))).s.written y = some o := update_self ..
theorem aimed_ne {S : Source G} (u : Joint S) (n z t) {y y' o} (h : y' ≠ y) : (u.aimed n z t (some (y, o))).s.written y' = u.s.written y' := update_of_ne h ..

variable (hp : Tidy G.ρ) (hk : G.ρ.k ≤ G.ρ.g) (hM : 1 < G.ρ.M)
include hp hk hM
/-- The step that aims the team. -/
theorem aim_flip {ν l} {arm : Option (Out × Challenge) → Option (Box.Arm G)} (h0 : arm none = none) {u : Joint (own G x φ)} {T : Table} {n aim} {z : Aiming G}
    (hν : Mixed G.ρ (ball T) ν l (weight z.t.S)) (hs : Sound (u, T)) (A : aimedAt u.s n aim = some z) (hz : ∀ o, Sound (arms z.m z.t (fresh o) (arm o) u, T))
    (ho : ∀ y, u.owner y ≠ some z.m) (k : (Core.Call.reveal n aim).Reply → Core.Player G) :
    (mean ν fun o => val a shown img (Heads z.m) (.ask (.reveal n aim) k) (arms z.m z.t (fresh o) (arm o) u, T)) ≤
      l * mean ν fun o => val a shown img (Tails z.m) (.ask (.reveal n aim) k) (arms z.m z.t (fresh o) (arm o) u, T) := by
  obtain ⟨π, π', hf, hν, h1, h2⟩ := hν
  obtain ⟨A', new⟩ := aimedAt_some A
  obtain ⟨-, -, -, ht, -, len, -⟩ := aiming_some A'
  have inj : Injective z.y := fun _ _ e => hp.inj z.k.I z.a (w1Encode_injective (List.append_cancel_left e))
  have unw (j) : u.s.written (z.y j) = none := Option.not_isSome_iff_eq_none.1 fun c => new j (hs.written _ c).1
  have some : z.t.S.honest.Nonempty := ⟨_, (hs.member _ _ ht).1.1⟩
  let Z (o : Option (Out × Challenge)) : Aiming G := { z with t := { z.t with val := fresh o } }
  have AZ (o) : aimedAt (arms z.m z.t (fresh o) (arm o) u).s n aim = .some (Z o) :=
    (aimedAt_retoss (fresh o) ht n aim).trans (by rw [A, Option.map_some, tossed, if_pos rfl])
  let W (o : Option (Out × Challenge)) (q b) (p : Option (Bytes × Out)) := (arms z.m z.t (fresh o) (arm o) u).aimed n (Z o) ((Z o).team q b) p
  let K (ν : Fin G.ρ.k) := k (.some (z.v.val, .some (steps z.k.I z.k.r), ν))
  let V (os : Fin G.ρ.G → Out) (ν : Fin G.ρ.k) (j : Fin G.ρ.G) :=
    mean (Sim.short z.t.S) fun b => val a shown img (At (z.y j)) (K ν) (W none (z.pick (ball T ∘ os) ν) b none, fill T z.y os)
  have e (E : Joint (own G x φ) → Bytes → Bytes → Prop) (o) : val a shown img E (.ask (.reveal n aim) k) (arms z.m z.t (fresh o) (arm o) u, T) =
      Levers.End.avg fun ν os i => let w := sow (Z o) (ball T ∘ os) i ν
        mean (coinLaw z.t.S w.2.2.2) fun b => val a shown img E (K w.1) (W o w.2.1 b w.2.2.1, fill T z.y os) := by
    rw [val_ask, step_aim a shown img hp hs.loaded (hz o).table (AZ o)]
    simp only [mean_bind, mean_map, aimOut, Levers.End.avg]; rfl
  have sound (o q b os) {p : Option (Bytes × Out)} (c : ∀ w ∈ p, ∃ j, z.y j = w.1) : Sound (W o q b p, fill T z.y os) := (hz o).aim (aimedAt_some (AZ o)).1 q b os c
  have team (o q b p) : (W o q b p).s.log.teams z.m = .some ((Z o).team q b) := update_self ..
  have shut (o q b p) : Shut ((Z o).team q b) (W o q b p) := fun j hj => shut_aimed (hz o) (aimedAt_some (AZ o)).1 _ p j (member_team.1 hj)
  have mine {o q b p w} (c : (W o q b p).owner w = .some z.m) : ∃ j, z.y j = w := by_contra fun f => ho w ((if_neg f : claim u.owner z.y z.m w = u.owner w).symm.trans c)
  have only {o q b p Y} (c : ∀ j, ((W o q b p).s.written (z.y j)).isSome → z.y j ∈ Y) : Only z.m Y (W o q b p) :=
    .inr ⟨hs.name_lt ht, fun t' e => by cases (team ..).symm.trans e; exact .inr (shut _ _ _ _), fun w hw f => by obtain ⟨j, rfl⟩ := mine hw; exact c j f⟩
  have void (o q b os p) : val a shown img (Heads z.m) p (W o q b none, fill T z.y os) = 0 :=
    val_void hp _ (sound _ _ _ _ nofun) (only fun j f => nomatch (unw j ▸ f : (none : Option Out).isSome = true))
  have canon (o os j o' q b b') : unwrite (z.y j) o' (arms z.m ((Z o).team q b) ⟨none, ((Z o).team q b').val.coins, ((Z o).team q b).val.c⟩ none
      (W o q b (.some (z.y j, o'))), fill T z.y os) = (W none q b' none, fill T z.y (update os j o')) := by
    have w : update u.s.written (z.y j) none = u.s.written := update_eq_self_iff.2 (unw j).symm
    simp only [unwrite, fill_update inj, W, h0, blank, arms, retoss, Joint.aimed, show ∀ o, (Z o).m = z.m from fun _ => rfl, update_idem, Option.elim_some, Option.elim_none, w]
    rw [rearm_rearm (by cases q <;> rfl) (by cases q <;> rfl)]
    cases q <;> rfl
  have other {o q b j j' o'} (ne : z.y j' ≠ z.y j) : (W o q b (.some (z.y j, o'))).s.written (z.y j') = none :=
    (aimed_ne _ _ _ _ ne).trans (unw j')
  have wr {o q b j o'} : (W o q b (.some (z.y j, o'))).s.written (z.y j) = .some o' := aimed_self ..
  have zp (o) : (Z o).pick = z.pick := rfl
  have zy (o) : (Z o).y = z.y := rfl
  have zr (o) : (Z o).x.rate (Z o).k.I (Z o).a = z.x.rate z.k.I z.a := rfl
  have unsent {o q b p i} (hi : i ∈ z.t.S.honest) : Unsent (i, ((Z o).team q b).num i) (W o q b p) := fun ⟨v, ev, s⟩ => by
    have e : ((Z o).team q b).num i = z.t.num i := by cases q <;> rfl
    by_cases d : (i, z.t.num i) = n
    · cases (update_self ..).symm.trans (d ▸ e ▸ ev); simp [Sent] at s
    obtain ⟨h1, -, h3, -, -, -, h7⟩ := aiming_some A'
    obtain ⟨v', ev', s'⟩ := h7 i hi fun c => d (Prod.ext c (c ▸ ((hs.member_iff ht h1).2 h3).2.symm))
    cases ev'.symm.trans ((update_of_ne d _ _).symm.trans (e ▸ ev)); simp [Sent, s'] at s
  have same {o q b os j o'} (hb : b ∈ (Sim.short z.t.S).support) (p w) : val a shown img (At w) p (W none q b none, fill T z.y (update os j o')) =
      val a shown img (At w) p (W o q b (.some (z.y j, o')), fill T z.y os) := by
    obtain ⟨i, hi, ei⟩ := short_some hM _ some hb
    have ei' : ((Z o).team q b).val.coins i = false := by cases q; exacts [rfl, ei]
    rw [← canon o os j o' q b b]
    exact (after hp (y := z.y j) (o := o') (len_input len _) (by cases q <;> exact hi) ei' (fun _ _ _ => rfl) p _ _ (sound _ _ _ _ fun w hw => ⟨j, by cases hw; rfl⟩)
      (team ..) (shut _ _ _ _) wr (unsent hi)).2 ei' w
  rw [hν, hν]
  simp only [e]
  refine le_trans (add_le_add (mul_le_mul_right (mean_mono _ fun o' _ => avg_mono fun ν os i => ?_) _) (le_of_eq ?_))
    ((add_zero _).le.trans ((mix (ball T) (z.x.rate z.k.I z.a) V hk hf h1 h2).trans (mul_le_mul_right (add_le_add
      (mul_le_mul_right (mean_mono _ fun o' _ => avg_mono fun ν os i => ?_) _) (mul_le_mul_right (avg_mono fun ν os i => ?_) _)) _)))
  · rcases c : nth (ball T) os i with _ | j
    · simp only [sow_none (z := Z _) (.inr c), void, mean_const, Option.elim_none, le_refl]
    have hd {q b p} := heads_le (a := a) (shown := shown) (img := img) hp p (sound (.some (o', ball T o')) q b os fun w hw => ⟨j, by cases hw; rfl⟩)
      (only (p := .some (z.y j, o')) (Y := {z.y j}) fun j' f => by_contra fun ne => by rw [other ne] at f; cases f)
    simp only [sow_some (z := Z (.some (o', ball T o'))) rfl c, ← comp_update, Option.elim_some, heads, zp, zy, zr]
    rcases d : Levers.Sim.ranked (ball T ∘ update os j o') (z.x.rate z.k.I z.a (ball T ∘ update os j o')) j with _ | r
    · simp only [Option.isSome_none, Option.getD_none, Bool.false_eq_true, if_false, one_mul, coinLaw]
      refine mean_mono _ fun b hb => hd.trans (le_of_le_of_eq (mean_mono _ fun _ _ => ind_mono fun v => ⟨v.1, v.2.1⟩) (same hb ..).symm)
    · simp only [Option.isSome_some, Option.getD_some, if_true, coinLaw, mean_pure, V]
      rw [pick_ranked d]
      refine hd.trans ((unflagged_le hp rfl _ (sound _ _ _ _ fun w hw => ⟨j, by cases hw; rfl⟩) (team ..) (shut _ _ _ _)).trans (short_le hM _ fun i hi b hb hc => ?_))
      rw [← canon (.some (o', ball T o')) os j o' _ (fun _ => true) b]
      exact (after hp (y := z.y j) (o := o') (len_input len _) hi hb hc _ _ _ (sound _ _ _ _ fun w hw => ⟨j, by cases hw; rfl⟩) (team ..) (shut _ _ _ _) wr (unsent hi)).1
  · simp only [sow_none (z := Z none) (.inl rfl), void, Levers.End.avg, mean_const, mul_zero]
  · rcases c : nth (ball T) os i with _ | j
    · exact zero_le
    simp only [sow_some (z := Z (.some (o', ball T o'))) rfl c, ← comp_update, Option.elim_some, tails, zp, zy, zr]
    split_ifs with d
    swap; · exact zero_le
    rw [d]
    simp only [Option.isSome_none, Option.getD_none, Bool.false_eq_true, if_false, coinLaw, V, ← mean_sum]
    refine mean_mono _ fun b hb => (sum_congr rfl fun j' _ => same hb ..).trans_le (le_tails hp inj _ _ (sound _ _ _ _ fun w hw => ⟨j, by cases hw; rfl⟩) ?_)
    rintro _ ⟨j', hj, rfl⟩
    exact ⟨owner_on (z := Z _) j', other (inj.ne (ne_of_mem_erase hj)), met_on (z := Z _) j'⟩
  · simp only [sow_none (z := Z none) (.inl rfl), coinLaw, Bool.false_eq_true, if_false, V, ← mean_sum, zp]
    refine mean_mono _ fun b _ => le_tails hp inj _ _ (sound _ _ _ _ nofun) ?_
    rintro _ ⟨j', -, rfl⟩
    exact ⟨owner_on (z := Z _) j', unw j', met_on (z := Z _) j'⟩

theorem before {ch ν l} {arm : Option (Out × Challenge) → Option (Box.Arm G)} (h0 : arm none = none) (hν : Mixed G.ρ ch ν l (weight t.S)) (ha : t.aim = none)
    (p : Core.Player G) : ∀ (u : Joint (own G x φ)) T, Sound (u, T) → ball T = ch → u.s.log.teams m = some t → (∀ o, Sound (arms m t (fresh o) (arm o) u, T)) →
    (∀ y, u.owner y ≠ some m) → (mean ν fun o => val a shown img (Heads m) p (arms m t (fresh o) (arm o) u, T)) ≤
      l * mean ν fun o => val a shown img (Tails m) p (arms m t (fresh o) (arm o) u, T) := by
  induction p with
  | ret f => exact fun u T _ _ _ _ ho => mean_le _ fun o _ => (val_none (fun _ _ y e => ho y e.2.2) f).trans_le bot_le
  | draw q k ih =>
    intro u T hs hT ht hz ho
    simp only [val_draw]; rw [mean_comm, mean_comm ν, ← mean_mul]; exact mean_mono _ fun b _ => ih b u T hs hT ht hz ho
  | ask c k ih =>
    intro u T hs hT ht hz ho
    by_cases hc : ∀ n aim z, c = .reveal n aim → aimedAt u.s n aim = some z → z.m ≠ m
    · have no {n s z} (e : u.s.log.member n s = some z) (et : z.1.team = some m) : False := by
        obtain ⟨-, -, ⟨m', e2, e3⟩, e4⟩ := member_some e
        cases et.symm.trans e2
        rw [← Option.some.inj (ht.symm.trans e3), ha] at e4; cases e4
      have b (τ arm) : Blind m t τ arm c u := ⟨ht, hc, fun _ _ _ e et => (no e et).elim, fun _ _ _ e et => (no e et).elim⟩
      simp only [val_ask, step_arms a shown img hs hp (b _ _), mean_map]
      rw [mean_comm, mean_comm ν, ← mean_mul]
      refine mean_mono _ fun r hr => ?_
      have mv := move_of_mem hp hs hr
      refine ih r.1 r.2.1 r.2.2 (hs.step hp hr) ((mv.ball hs).trans hT) ?_ (fun o => ?_) (mv.owner hc ho)
      · obtain e | ⟨n, aim, z, -, -, ec, e, em, -⟩ := mv.team (hs.name_lt ht)
        exacts [e.trans ht, (hc n aim z ec e em).elim]
      · refine (hz o).step hp (a := a) (shown := shown) (img := img) (c := c) (r := (r.1, _, r.2.2)) ?_
        rw [step_arms a shown img hs hp (b _ _)]
        exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩
    simp only [not_forall, not_not] at hc
    obtain ⟨n, aim, z, rfl, e, rfl⟩ := hc
    cases ht.symm.trans (aiming_some (aimedAt_some e).1).2.2.2.1
    exact aim_flip hp hk hM h0 (hT ▸ hν) hs e hz ho k
end RimeCapped.Levers.Any.End
