import LargeTables.Proof.Join.Blank.Pass.First
import LargeTables.Proof.Join.Blank.Pass.Second
import LargeTables.Proof.Join.Blank.Pass.Collect
import LargeTables.Proof.Join.Blank.Pass.Forms

/-! # Passes, and collected items -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
namespace Case
variable (c : Case)

theorem change_firstAt {M : Mode c.F} (hw : Rewrites c.C' M.change) (f : c.F.setting.Func) (i n rid g B) (P : c.F.setting.Program) (W y) :
    ∃ W', M.change (Over.firstAt f i n rid g B (P.outs c.C' W y)) g = Over.firstAt f i n rid g B (P.outs c.C' W' y) := by
  obtain ⟨new, e | e⟩ := hw (Over.firstAt f i n rid g B (P.outs c.C' W y)) g
  · exact ⟨reset new W, by rw [e, refill_outs (P := P) (w := W) (y := y) c.ok.sets.2 (by simp [Over.firstAt])]; simp [Over.firstAt]⟩
  · exact ⟨W, e⟩
theorem src_pass {i n e a y μ b u v} (h : c.Pair' μ b u v) : c.Sourced (.engine (.pass i n e a y)) u v := by
  by_cases fr : ∃ rid B, c.Fresh i n e a v.1.2 rid B
  swap
  · refine c.sourced_of_plain fun μ b u v' μ₁ b₁ p p₁ _ => ⟨fun o => (by obtain ⟨⟨_, _, _, _, _, _, _, o, -⟩, -⟩ := o; cases o), ?_⟩
    have no : ¬ ∃ rid B, c.Fresh i n e a u.1.2 rid B := fun ⟨rid, B, r⟩ => let ⟨B', _, r'⟩ := r.twin p₁.alike.funcs; fr ⟨rid, B', r'⟩
    have no' : ¬ ∃ rid B, c.Fresh i n e a v'.1.2 rid B := fun ⟨rid, B, r⟩ => let ⟨B', _, r'⟩ := r.twin p.alike.funcs.symm; no ⟨rid, B', r'⟩
    refine ⟨_, _, turn_later y (rewrites_setKey c.key) p.left no, turn_later y (rewrites_blank c.dealer (shownKey c.key)) p.right no', ⟨rfl, ?_, p.stock, fun _ s => s⟩, fun _ s => s⟩
    exact ⟨p.alike.homes, { p.alike.funcs with passed := later_eq p.alike.funcs }, p.alike.masks,
      fun g s => ⟨Firsts.same (f := u.1.2) (f' := v'.1.2) (fun _ => rfl) (fun _ => rfl) (p.alike.firsts g s).1, (p.alike.firsts g s).2⟩,
      fun g o g₂ s => Seconds.same (f := u.1.2) (f' := v'.1.2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (p.alike.seconds g o g₂ s), p.alike.items⟩
  obtain ⟨rid, B₀, r₀⟩ := fr
  obtain ⟨π, cπ, hπ⟩ := c.first_pass a B₀.prog
  refine ⟨_, _, B₀.prog.pieces, B₀.prog.pieces, fun w w' => w' = if Over.orderOf v.1.2 i n = some .first then π w else w,
    fun w s => ((), (s.1.1, c.opening i n e a y c.S s.1.2 rid ((s.1.2.records rid).getD B₀) w), s.2),
    fun w s => ((), (s.1.1, c.opening i n e a y c.B s.1.2 rid ((s.1.2.records rid).getD B₀) w), s.2), ?_, fun μ b s t μ₁ b₁ _ _ p p₁ _ _ => ?_⟩
  · split_ifs
    exacts [cπ, (Coupled.refl _).mono (fun _ _ => Eq.symm) le_rfl le_rfl]
  obtain ⟨B, tw₀, r⟩ := r₀.twin p₁.alike.funcs.symm
  obtain ⟨B', tw, r'⟩ := r.twin p.alike.funcs
  have pr := (veiled_eq tw₀).2.1; have pr' := (veiled_eq tw).2.1
  simp only [r.1.2.1, r'.1.2.1, Option.getD_some]
  refine ⟨pr ▸ turn_fresh y r, (pr.trans pr') ▸ turn_fresh y r', fun w w' hw sw sw' => ⟨⟨rfl, ?_, p.stock, fun _ s => s⟩, fun s => s⟩⟩
  obtain ⟨⟨⟨o, x⟩, hx, -⟩, -⟩ := p.left.1.record rid B r.1.2.1
  have ord : Over.orderOf s.1.2 i n = some o := orderOf_eq r.1.1 r.1.2.1 hx
  have ord' : Over.orderOf t.1.2 i n = some o := p.alike.funcs.order i n ▸ ord
  rw [← p₁.alike.funcs.order, ord] at hw
  simp only [opening, ord, ord', ← pr']
  rw [pr] at sw sw'
  have inj {o' x'} (k : B.x = .inl (o', x')) : o' = o := by rw [hx] at k; cases k; rfl
  by_cases first : o = .first
  · subst first
    rw [if_pos rfl] at hw; subst hw
    have key := hπ (i := i) (n := n) (g := c.chained e 0 rid) (y := y) p r.1.2.1 r'.1.2.1 hx pr.symm r.1.2.2.2 (pr ▸ r.2.2.2) (pr ▸ sw) (pr ▸ sw')
    simp only [pr] at key
    obtain ⟨W, e₁⟩ := c.change_firstAt (M := c.S) (rewrites_setKey c.key) s.1.2 i n rid (c.chained e 0 rid) B B.prog (valuesOf c.C' s.1.2 B w a) y
    obtain ⟨W', e₂⟩ := c.change_firstAt (M := c.B) (rewrites_blank c.dealer (shownKey c.key)) t.1.2 i n rid (c.chained e 0 rid) B' B.prog (valuesOf c.C' t.1.2 B' (π w) a) y
    rw [e₁, e₂] at key
    simp only [if_true, e₁, e₂]
    exact p.firstAt r.1.2.1 r'.1.2.1 r.2.2.1 (fun _ _ => key) (fun _ _ _ k => by cases inj k) fun _ _ _ k s => by cases inj k; cases s
  · have ne : ¬ (some o = some Order.first) := fun k => first (Option.some.inj k)
    rw [if_neg ne] at hw; subst hw
    simp only [if_neg ne]
    refine p.firstAt r.1.2.1 r'.1.2.1 r.2.2.1 (fun _ k => (first (inj k).symm).elim) (fun _ _ _ k => ?_) fun o' _ m k hm z₁ z₂ => ?_
    · have := p.second_pass (i := i) (n := n) (y := y) r.1.2.1 r'.1.2.1 k r.2.2.1 sw r.2.2.2
      exact this
    · cases inj k
      have pg := p.left.1.program r.1.2.1 hx
      have ws := r.2.2.2
      cases o with
      | first => cases hm
      | second => cases hm
      | attempts kid m' =>
        cases hm
        simp only [Rules.program, sketch] at pg; split_ifs at pg
        · have pg := Option.some.inj pg
          exact named_attempts c.ok kid m (c.X (.attempts kid m)) (pg ▸ sw) (pg ▸ ws) (by simp only [Over.firstAt, update_self, valuesOf, pg]; rfl)
            (by simp only [Over.firstAt, update_self, valuesOf, pg, ← pr']; rfl) _ _ _
        · cases pg
      | kits kid m' =>
        cases hm
        simp only [Rules.program, sketch] at pg; split_ifs at pg
        · have pg := Option.some.inj pg
          refine congrArg (trim c.C') (congrFun (congrFun (congrFun (congrFun (named_kits (C' := c.C') m (c.X (.kits kid m)) (y := y) (piece := w') (shift := a)
            (gv := givenOf s.1.2 B.prog) (gv' := givenOf t.1.2 B.prog) (pv := fun j => (B.priv j).getD 0) (pv' := fun j => (B'.priv j).getD 0) ?_ ?_) _) _) _) _)
          · simp only [Over.firstAt, update_self, valuesOf, pg]
          · simp only [Over.firstAt, update_self, valuesOf, pg, ← pr']
        · cases pg
theorem src_items {j n k μ b u v} (h : c.Pair' μ b u v) (yes : u.1.1.stage j = .stored k) : c.Sourced (.collect j n) u v := by
  refine ⟨_, _, c.wired (holds v.1 j n) v.2, c.wired (holds v.1 j n) v.2, Eq, fun w s => ((c.gathered j n s.1).1, ((c.gathered j n s.1).2, s.1.2), w),
    fun w s => ((c.gathered j n s.1).1, ((c.gathered j n s.1).2, s.1.2), w), Coupled.refl _, fun μ b s t _ _ _ _ p p₁ p₂ _ => ?_⟩
  refine ⟨by rw [turn_collect, p₁.wired_holds], by rw [turn_collect, ← p₂.wired_holds, h.wired_holds], ?_⟩
  rintro w _ rfl - -
  have hs : s.1.1.stage j = .stored k := bare_stored (p₁.alike.homes.stage j).symm (bare_stored (h.alike.homes.stage j) yes)
  have ht : t.1.1.stage j = .stored k := bare_stored (p.alike.homes.stage j) hs
  have key : s.1.1.desk.book.key ≠ none := p.alike.homes.book ▸ Reach.stored_key p.right p.keyed ht fun _ => by simp [shownKey, c.test]
  have form (s : c.St) (hs : s.1.stage j = .stored k) : c.gathered j n s = (none, match s.1.runs j n, s.2.passed j n with
      | some o, some d => collected c.C c.N s.1 j n o d (s.2.outs j d) | _, _ => s.1) := by
    unfold gathered; rw [hs]
    cases s.1.runs j n with
    | none => rfl
    | some o => cases s.2.passed j n <;> cases o <;> rfl
  simp only [form s.1 hs, form t.1 ht, ← p.alike.homes.runs, ← p.alike.funcs.passed]
  have H := p.alike.homes
  rcases s.1.1.runs j n with _ | o
  · exact ⟨⟨rfl, p.alike, rfl, fun _ e => e⟩, fun e => e⟩
  rcases s.1.2.passed j n with _ | d
  · exact ⟨⟨rfl, p.alike, rfl, fun _ e => e⟩, fun e => e⟩
  exact ⟨⟨rfl, ⟨⟨H.salts, by simp only [collected, H.runs], H.seeded, H.split, by simp only [collected, H.book], fun e => (key ((held_key₀ ..).symm.trans e)).elim, H.stage⟩,
    p.alike.funcs, p.alike.masks, p.alike.firsts, p.alike.seconds, p.alike.items⟩, rfl, fun _ e => e⟩, fun e => e⟩

end Case
end LargeTables.Run.Blank
