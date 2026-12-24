import Glaze.Game.Quantum.Proof.Pool.TiedShares
import Glaze.Game.Quantum.Proof.Pool.TiedFind
/-! # Step 6 of a pool -/
noncomputable section
namespace Glaze.Game.Quantum.Pool
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open _root_.Quantum hiding mean mean_bind mean_map mean_mono mean_const mean_le mean_add mean_mul serve_map
open _root_.Quantum.Extract (Call lift)
open Finset hiding image
open Hybrid (Mid KeyOp SecOp TossOp PadOp CoinOp Rest Up CoinSt Seat upper coinLayer calling)
open Hybrid.Lay (Host Cp)
open scoped ENNReal
variable {Γ : Setting} {α β Z Q τ : Type} {V : Z → Type} {R : Q → Type}
open Hybrid (coin sec toss oracle mid pooling)
variable {g : Fix V Γ} {C : Finset (Party Γ.ρ)} {K : Party Γ.ρ → Party Γ.ρ → B32} {k : Public} {D : Store (Cell₂ Γ) (Label Γ × Dig) Dig τ} {Qa Qs Qr : ℕ}
  {i : Party Γ.ρ} {run : ℕ} {id : B32} {d : τ}
variable {c : Clerk Γ} {t : Lists Γ} {ys : List (Label Γ × Dig)} {value : Label Γ → Ext} {co : CoinSt Γ}
theorem Later.heard (F : Finds c.toLists ys t) : Later c value co { c with toLists := t } value co :=
  ⟨fun _ _ e => ⟨F.made ▸ e, rfl, rfl⟩, fun _ _ e => F.opened ▸ e, F.old, fun _ _ => rfl, F.written ▸ .refl _,
    fun _ q e => ⟨q, e, rfl, rfl, Subset.rfl, fun e => e⟩⟩
/-- Commitments to check shares are measured. -/
theorem Marks.heardShares {own listed} (m : Marks g C own c value listed) (F : Finds c.toLists ys t) (kind : ∀ y ∈ ys, y.1.1 = 2) {listed' : Set (Label Γ × Dig)}
    (old : listed ⊆ listed') (new : ∀ y ∈ ys, y ∈ listed') : Marks g C own { c with toLists := t } value listed' where
  made h v e := m.made h v (F.made ▸ e)
  opened h y e := F.made ▸ m.opened h y (F.opened ▸ e)
  found h cm e := by
    rcases F.new _ e with x | x
    exacts [⟨old (m.found h cm x).1, F.made ▸ (m.found h cm x).2⟩, ⟨new _ x.1, F.made ▸ x.2⟩]
  stands h cm e := (m.stands h cm e).trans ⟨fun x => by_contra fun y => (F.new _ y).elim (fun z => z x) fun z => e (kind _ z.1),
    fun x => by_contra fun y => y ((F.old _ y).symm.trans x)⟩
  stand h cm y e := F.opened ▸ m.stand h cm y e
/-- The stand-ins carry the shifts of the honest shares. -/
theorem sum_stand {S F : Finset (Party Γ.ρ)} {P : Party Γ.ρ → Prop} [DecidablePred P] (sh v : Party Γ.ρ → Ext) (hF : ∀ l, l ∈ F ↔ l ∈ S ∧ ¬ P l)
    (none : (∀ l ∈ S, P l) → ∀ l ∈ S, sh l = 0) : ∑ l ∈ S, (if P l then -sh l else v l + (if F.min = l then ∑ m ∈ S \ F, sh m else 0) - v l) = 0 := by
  have a : S.filter P = S \ F := by ext l; simp only [mem_filter, mem_sdiff, hF]; tauto
  have b : S.filter (¬ P ·) = F := by ext l; simp only [mem_filter, hF]
  rw [sum_ite, a, b, sum_neg_distrib]
  simp only [add_sub_cancel_left]
  rcases F.eq_empty_or_nonempty with e | e
  · rw [e, sum_empty, add_zero, sum_eq_zero fun l hl => none (fun l hl => not_not.1 fun n => by simpa [e] using (hF l).2 ⟨hl, n⟩) l (mem_sdiff.1 hl).1, neg_zero]
  · rw [sum_eq_single_of_mem _ (min'_mem _ e) fun l _ ne => if_neg fun x => ne (WithTop.coe_injective (x.symm.trans (coe_min' e).symm)),
      if_pos (coe_min' e).symm, neg_add_cancel]
/-- With no cheater in the list, no share is shifted. -/
theorem Core.unshifted {s t p p'} (B : Core g C K k s c t) (z : Sits g C K c s.2.2.value s.2.1 i id p p') {cms : Party Γ.ρ → Dig}
    (all : ∀ l ∈ p.set, c.made (2, id, l) = some (cms l)) (l) (hl : l ∈ p.set) : (c.chair l id).elim 0 (·.shift) = 0 := by
  obtain ⟨-, -, -, q₁, y, -⟩ := B.marks.made _ _ (all l hl)
  obtain ⟨p₁, p₁', -, -, z₁, -, f₁⟩ := B.ofChair y
  obtain ⟨k₁, x₁, s₁, -⟩ := z₁.coins
  obtain ⟨k₀, x₀, s₀, -⟩ := z.coins
  rw [show c.chair l id = some q₁ from y, Option.elim_some]
  refine f₁.plain (eq_empty_of_forall_notMem fun m hm => (B.marks.made _ _ (all m ?_)).1 (mem_inter.1 hm).2)
  rw [← s₀, Option.some.inj (x₀.symm.trans x₁), s₁]; exact (mem_inter.1 hm).1
theorem pooled6 (sw : D.Swaps) (commits) : Pooled g C K k D Qa Qs Qr i run id (.pool6 id commits) := by
  rintro ⟨lo, u, co, b⟩ c ⟨lo', u', co', T⟩ d q p p' a e₁ e₂ z one e f
  rw [clerkPool, Kit.middle, e₁, Option.elim_some, Clerk.before]
  dsimp only
  by_cases five : p.step = 5 ∧ commits i = p.commit
  swap
  · rw [if_neg fun n => five n.2, if_neg fun n => five ?_]
    · exact .pure fun _ => ⟨rfl, rfl, .refl _, a.core, a.owed⟩
    · have : p.step = 5 := by have := f.step; omega
      exact ⟨this, Option.some.inj (n.2.symm.trans (z.fifth this.ge).1)⟩
  have made : c.made (2, id, i) = some (commits i) := five.2 ▸ (z.fifth five.1.ge).1
  rw [if_pos ⟨z.honest, five⟩, if_pos ⟨by rw [f.step, five.1]; rfl, made⟩, f.set, lawWith_seq, law_hold, PMF.bind_map, LawfulMonad.bind_assoc, lawWith_seq,
    inside_finds fun l => ((2, id, l), commits l), law_inside, PMF.bind_map, show b.toLists = c.toLists from a.core.lists.symm, law_finds_filter c.made _ _ rfl,
    law_finds_perm sw (zs := (p.set.filter fun l => c.made (2, id, l) ≠ some (commits l)).toList.map fun l => ((2, id, l), commits l)) (by
      rw [List.filter_map]
      refine .map _ ((List.perm_ext_iff_of_nodup ((nodup_toList _).filter _) (nodup_toList _)).2 fun l => ?_)
      simp)]
  refine .draw _ fun r hr => ?_
  have F := lawWith_leaves (leaves_finds _ _) _ r hr
  obtain ⟨t, d₁, ⟨⟩⟩ := r
  set foreign := p.set.filter fun l => c.made (2, id, l) ≠ some (commits l) with hf
  set b₁ := b.heard (p.set.toList.map fun l => ((2, id, l), commits l)) t
  let stand (l) : Ext × B32 := ((t.found ((2, id, l), commits l)).join.elim 0 (·.1) +
    (if foreign.min = l then ∑ m ∈ p.set \ foreign, (c.chair m id).elim 0 (·.shift) else 0), c.salt i (2, id, l))
  let commits' (l) := if l ∈ foreign then (if l ∈ foreign then g.tab ((2, id, l), stand l) else 0) else commits l
  have mem (l) : l ∈ foreign ↔ l ∈ p.set ∧ ¬ c.made (2, id, l) = some (commits l) := mem_filter
  have hi : i ∉ foreign := fun n => ((mem i).1 n).2 made
  simp only [comp_def]
  rw [law_throughPool (s := (u, co, b₁)) _ _ z.honest e₁ a.core.tr, pooling, if_pos five, lawWith_map, law_showL, PMF.pure_map, PMF.pure_map, LawfulMonad.bind_assoc,
    (Gives.members (v := fun l => g.tab ((2, id, l), stand l)) fun l _ => gives_given (gives_askR ((2, id, l), stand l))).then_eq, pure_bind]
  dsimp only
  rw [lawWith_seq, law_passed (x := .pool6 id commits') rfl (fun _ => by simp) z.honest e₂ a.core.tr', pooling,
    if_pos ⟨z.step.trans five.1, (if_neg hi).trans (five.2.trans z.commit.symm)⟩, lawWith_map, (gives_showR _).law, PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  simp only [Option.getD_some, chair_sit, Clerk.after, map_pure]
  have share : p'.share + q.shift = p.share := by rw [f.share five.1.ge, sub_add_cancel]
  have val : b.value (2, id, i) = p.share := (z.fifth five.1.ge).2
  rw [share]
  refine .pure fun fine => ⟨rfl, rfl, .logged _ rfl _, ?_,
    a.owed.sit rfl e₁ (seats_sit ..) (fun _ _ y => seats_sit_ne _ _ y) rfl rfl (by show 1 ≤ 6; omega) (by show 6 ≠ 7; omega)⟩
  have sh := shiftOf_chair e
  have q5 : q.step = 5 := by rw [f.step, five.1]; rfl
  let c₁ := Clerk.sit { c with toLists := t } i id { q with set := p.set, stand }
  let c₂ : Clerk Γ := { c₁ with opened := update c₁.opened (2, id, i) (some (g.salt (2, id, i), b.value (2, id, i), commits i)) }
  let q₃ : Chair Γ := { q with set := p.set, stand, step := 6, commits }
  have made₁ : c₁.made (2, id, i) = some (commits i) := F.made ▸ made
  have m₀ : Marks g C (Owner c) { c with toLists := t } b.value b₁.listed := a.core.marks.heardShares F
    (fun y hy => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy; rfl) (fun _ => .inr) fun y hy => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact .inl (List.mem_map_of_mem (mem_toList.2 (mem_filter.1 (mem_toList.1 hl)).1))
  have m₁ : Marks g C (Owner c) c₁ b.value b₁.listed := m₀.sit fun _ => ⟨sh.symm, q5.ge⟩
  have m₂ : Marks g C (Owner c) c₂ b.value b₁.listed := m₁.show made₁ fun n => fine (.inr n)
  have sh₂ : q₃.shift = shiftOf c₂ (2, id, i) := (shiftOf_chair (c := c₂) (chair_sit ..)).symm
  have chairs (j id') (y : ¬ (j = i ∧ id' = id)) : (c₂.sit i id q₃).chair j id' = c.chair j id' := (chair_sit_ne _ _ y).trans (chair_sit_ne _ _ y)
  have m₃ : Marks g C (Owner (c₂.sit i id q₃)) (c₂.sit i id q₃) b.value b₁.listed := (m₂.sit fun _ => ⟨sh₂, by show 5 ≤ 6; omega⟩).owners fun j h cm o =>
    Owner.sit (fun q₀ y _ => ⟨by show 2 ≤ 6; omega, by rw [← Option.some.inj ((chair_sit ..).symm.trans y)]⟩) j h cm
      (Owner.sit (c := { c with toLists := t }) (q := { q with set := p.set, stand }) (fun q₀ y n => by rw [Option.some.inj (y.symm.trans e)] at n ⊢; exact ⟨n, rfl⟩) j h cm o)
  have A : Later c b.value co (c₂.sit i id q₃) b.value co :=
    (Later.heard F).trans ((Later.sit (c := { c with toLists := t }) (q := { q with set := p.set, stand }) fun _ => sh.symm).trans ((Later.show m₁ made₁).trans (.sit fun _ => sh₂)))
  have shifts (l) : shiftOf (c₂.sit i id q₃) (2, id, l) = (c.chair l id).elim 0 (·.shift) := by
    by_cases y : l = i
    · subst y; rw [shiftOf_chair (chair_sit ..), e]; rfl
    · simp only [shiftOf, if_true, chairs l id fun n => y n.1]
  suffices B : Core g C K k (Up.sit { u with tr := some (g.tr k) } i id { p with step := 6, commits }, co, b₁.shown (2, id, i) (g.salt (2, id, i))) (c₂.sit i id q₃)
      (Up.sit { u' with tr := some (g.tr k) } i id { p' with step := 6, commits := commits' }, co', T) by
    unfold c₂ at B; rw [val] at B; exact B
  refine a.core.moveOn (c' := c₂.sit i id q₃) (b' := b₁.shown (2, id, i) (g.salt (2, id, i))) e₁ (by omega) A chairs ?_ ?_ a.core.keys a.core.key rfl m₃
    F.written fun h y => (update_of_ne (fun n => y (by rw [n])) ..).trans (congrFun F.opened h)
  · exact { z with
      step := rfl
      free := fun n => absurd n (by show ¬ 6 < 3; omega)
      empty := fun n => absurd n (by show ¬ 6 = 0; omega)
      chair := fun _ => ⟨_, chair_sit .., { f with set := rfl, step := rfl, commits := rfl, share := fun _ => f.share five.1.ge }⟩
      first := fun _ => ⟨(A.made _ _ (z.first one).1).1, (A.made _ _ (z.first one).2).1⟩
      fifth := fun _ => ⟨(A.made _ _ (z.fifth five.1.ge).1).1, val⟩
      lines := fun _ l hl kind hk => ⟨A.held m₃ (z.lines (by omega) l hl kind hk).1, (z.lines (by omega) l hl kind hk).2⟩
      seeded := fun _ l hl n hn => A.write (z.seeded (by omega) l hl n hn)
      commits := fun _ q₀ y => by
        obtain rfl := Option.some.inj ((chair_sit ..).symm.trans y)
        have same : (c₂.sit i id q₃).made = c.made := F.made
        rw [same]
        refine ⟨fun l hl => ?_, ?_⟩
        · dsimp only
          split_ifs with y
          · exact if_neg fun n => ((mem l).1 n).2 y
          · have n : l ∈ foreign := (mem l).2 ⟨hl, y⟩
            exact ⟨(F.all _ (List.mem_map_of_mem (mem_toList.2 n))).resolve_left y, (if_pos n).trans (if_pos n)⟩
        · simp only [shifts]
          exact sum_stand (P := fun l => c.made (2, id, l) = some (commits l)) (fun l => (c.chair l id).elim 0 (·.shift))
            (fun l => (t.found ((2, id, l), commits l)).join.elim 0 (·.1)) mem (a.core.unshifted z) }
  · show ({ t with opened := _ } : Lists Γ) = { t with opened := _ }
    congr 2
    rw [show b₁.made (2, id, i) = some (commits i) from made₁]; rfl
theorem stepped_pool6 (sw : D.Swaps) (commits) : Stepped g C K k D Qa Qs Qr (.step i run (.inr (.pool6 id commits))) :=
  stepped_pool rfl (fun _ => by simp) (pooled6 sw commits)
end Glaze.Game.Quantum.Pool
