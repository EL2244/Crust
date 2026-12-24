import Refine.MoulinMajorityFull.Proof.PackedRunLand
import Refine.MoulinMajorityFull.Proof.PackedRunRules
import Refine.MoulinMajorityFull.Proof.PrepAppend
open Refine.MoulinMajorityFull.Packed _root_.Rust MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

omit X in
theorem field_clone (f : wire.Field) : wire.Field.Insts.CoreCloneClone.clone f = ok f := by
  simp [wire.Field.Insts.CoreCloneClone.clone, vec_clone wire.Vector.Insts.CoreCloneClone (fun _ => rfl),
    wire.Name.Insts.CoreCloneClone.clone, quorum.Side.Insts.CoreCloneClone.clone, Std.lift,
    alloc.sync.Arc.Insts.CoreCloneClone.clone, vec_clone core.clone.CloneU8 (fun _ => rfl)]
omit X in
theorem shown_eq {t : MoulinMajority.Task G} {i : Party G} {γ : ℕ → Broadcast G} {o : PartyState G} {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11)
    (len : (showsAt t (γ 3) n).length = openedIn t n) :
    MoulinMajority.pack [(false, openedIn t n)] ((sentAt t γ i n).body o).covered = MoulinMajority.pack [(false, openedIn t n)] (ofP fun j =>
      ((showsAt t (γ 3) n)[j]?.elim 0 fun x => onPoints (MoulinMajority.read (vals t i o)) (x.pairs, x.l)) -
        covers t i o (coverOf t (γ 3) n j)) := by
  have e : ((sentAt t γ i n).body o).covered = covered t i (γ 3) n (showsAt t (γ 3) n) o := by
    interval_cases n <;> rfl
  rw [e, Bits.pack_one, Bits.pack_one]
  refine congrArg _ (List.map_congr_left fun j hj => ?_)
  have hj : j < (showsAt t (γ 3) n).length := len ▸ List.mem_range.1 hj
  simp only [covered, ofP, List.getElem?_eq_getElem hj, Option.elim]
  rfl
omit X in
theorem held_read {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} : Packed.eval t i o = MoulinMajority.read (vals t i o) := rfl
omit X in
theorem sum_seven {t : MoulinMajority.Task G} {i : Party G} {γ : ℕ → Broadcast G} {o : PartyState G} : ((sentAt t γ i 7).body o).sum =
    o.padded t i 7 (256 * t.attempts) fun j => (crossRelations t (γ 3))[j]?.elim 0 (onPoints (Packed.eval t i o)) := by
  rw [sentAt_show (by omega) (by omega)]; simp only [if_true]

theorem lead_spec (hC : C.Ok) {n : ℕ} {x : Self} {s : S} {γ : ℕ → Broadcast G} {c c₁ : packed.program.Packed} {mw ms : Prog} (hx : C.At n x s)
    (hc : Is c C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms)
    (hseven : n = 7 → ms.landed = 0 ∧ ms.values = [] ∧ ms.count = 256 * C.t.attempts ∧
      ms.boarding (ms.path 0) = (crossRelations C.t (γ 3)).map (onPoints (MoulinMajority.read (C.V s)))) (e : c₁.summed = c.summed) (a b : Usize) :
    (if decide (n = 7) = true then do
      let i4 ← program.Program.waiting c₁.summed
      let f ← wire.Field.revealed i4
      let fs ← alloc.vec.Vec.push (alloc.vec.Vec.with_capacity wire.Field a) f
      let v ← C.run.revealed x c₁.summed
      let ds ← alloc.vec.Vec.push (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) b) v
      ok (fs, ds)
    else ok (alloc.vec.Vec.with_capacity wire.Field a, alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) b)) ⦃ z =>
      List.Forall₂ (FieldIs C.t (n - 1) (decide (n = 3))) z.1.val (if n = 7 then [.sum C.t.dealers [(false, 256 * C.t.attempts)]] else []) ∧
      (∀ f ∈ z.1.val, Thin f) ∧
      owned z.2.val = (if n = 7 then [Field.sum C.t.dealers [(false, 256 * C.t.attempts)]] else []).map
        (entryAt C.party C.t C.i C.A C.R s ((sentAt C.t γ C.i n).body (C.p.own s))) ⦄ := by
  by_cases h7 : n = 7
  · subst h7
    obtain ⟨s1, s2, s3, s4⟩ := hseven rfl
    have w : ms.waiting = 256 * C.t.attempts := by rw [Prog.waiting, s2, s3]; rfl
    rw [if_pos (by simp), if_pos rfl, e]
    refine spec_bind (Prog.waiting_spec hc.summed.1 hc.summed.2.1.shown) fun k hk => ?_
    refine spec_bind (field_shown_spec k) fun f hf => ?_
    simp only [alloc.vec.Vec.with_capacity]
    step as ⟨fs, efs⟩
    have keeps (m : C.party = true) (d : C.i ∈ C.t.dealers) : C.keeps = true := by
      simpa [Setting.keeps, m] using (Packed.sizes G C.t hC.task).sizes.2.2.2.2.2.2.2.1 (List.mem_toFinset.2 d)
    refine spec_bind (hC.laws.shown x s _ ms hx hc.summed.1 (fun m d => by rw [hc.summed.2.2, keeps m d]; rfl) (by rw [s1, s2]; rfl) w)
      fun v hv => ?_
    step as ⟨ds, eds⟩
    rw [hk, w] at hf
    refine ⟨by rw [efs]; exact .cons (shown_fieldIs hf _ _) .nil, fun y m => ?_, ?_⟩
    · obtain rfl : y = f := by simpa [efs] using m
      rw [Thin, hf.2.2.2.2.1, hf.2.2.2.1.length_eq, hf.2.2.2.2.2.2]; simp
    · rw [eds]
      refine congrArg (· :: []) (hv.trans ?_)
      unfold entryAt
      cases hm : C.party
      · simp
      · by_cases d : C.i ∈ C.t.dealers
        · rw [if_pos ⟨rfl, d⟩, if_pos rfl, if_pos (show C.i ∈ (Field.sum C.t.dealers _ : MoulinMajority.Field G).senders C.t from d), s4]
          dsimp only
          rw [sum_seven]
          have : (fun j => ((crossRelations C.t (γ 3)).map (onPoints (MoulinMajority.read (C.V s)))).getD j 0) =
              fun j => (crossRelations C.t (γ 3))[j]?.elim 0 (onPoints (Packed.eval C.t C.i (C.p.own s))) := funext fun j => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, Setting.V, valsOf, if_pos hm, held_read]
            cases (crossRelations C.t (γ 3))[j]? <;> simp only [Option.map, Option.getD, Option.elim]
          rw [this]
        · rw [if_neg fun h => d h.2, if_pos rfl, if_neg (show C.i ∉ (Field.sum C.t.dealers _ : MoulinMajority.Field G).senders C.t from d)]
  · rw [if_neg (by simpa using h7)]
    simp only [if_neg h7, List.map_nil]
    exact (spec_ok _).2 ⟨.nil, fun f m => absurd m List.not_mem_nil, rfl⟩

theorem carried (hC : C.Ok) {n : ℕ} (h3 : 3 ≤ n) (h11 : n ≤ 11) {x : Self} {s : S} {γ : ℕ → Broadcast G}
    {c c₁ : packed.program.Packed} {mw ms : Prog} {g : packed.prepare.Ground} {shows : alloc.vec.Vec packed.reveal.Reveal} (hx : C.At n x s)
    (hr : 4 ≤ n → γ 3 = C.R.r3 s ∧ Packed.Test C.t γ 3)
    (hc : Is c C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms)
    (hb : Boardable c C.t C.party (C.V s) γ n mw)
    (hA : Aloft c₁ C.t C.party C.keeps (C.V s) (valsQ C.t C.i (C.p.own s)) (covers C.t C.i (C.p.own s)) γ n mw ms)
    (hB : AfterBoard C.t (γ 3) n c c₁ shows.val) (hS : ShowsAre C.t (γ 3) n shows.val) (hg : GroundIs C.party C.t (C.R.told s) g)
    (hsix : n = 6 → ∀ e ∈ c.named.val.drop c.next.val, ∃ b < C.t.attempts / 4,
      e.1.val = placesTo C.t 6 + 44 * polysPerUnit C.t * b ∧ e.2.1.covers.val.length = 44 * polysPerUnit C.t)
    (hreads : ∀ e ∈ c.reads.val, e.1.val < placesTo C.t n)
    (hroom : mw.Fits (2 ^ 24) ∧ ms.Fits (2 ^ 24) ∧ ms.kept.length ≤ 2 ^ 30) (hwait : n ≠ 7 → ∀ w, ms.wait w = false)
    (hseven : n = 7 → ms.values = [] ∧ ms.count = 256 * C.t.attempts) {a : Usize} (ha : a.val = giveAt n)
    {fs more : alloc.vec.Vec wire.Field} {ds data : alloc.vec.Vec (alloc.vec.Vec U8)} {e : alloc.vec.Vec U8}
    (l1 : fs.val.length ≤ 2) (l2 : ds.val.length ≤ 1) (l3 : more.val.length ≤ 3 ∧ data.val.length ≤ 3)
    (hf : FieldsAre C.t n g shows.val (fs.val ++ more.val))
    (hd : owned (ds.val ++ [e] ++ data.val) = (codeFields (C.t.rounds.getD (n - 1) [])).map
      (entryAt C.party C.t C.i C.A C.R s ((sentAt C.t γ C.i n).body (C.p.own s)))) {W : Type} (w : secret.Secret W) :
    Meets X.toTables (fun z : Self × packed.program.Packed => C.line z.1) endKind (do
        let ds1 ← alloc.vec.Vec.push ds e
        core.mem.drop w
        let fs1 ← alloc.vec.Vec.extend_from_slice wire.Field.Insts.CoreCloneClone fs (alloc.vec.Vec.deref more)
        let ds2 ← prep.append ds1 data
        let (r, x1) ← C.run.carry x fs1 ds2
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | .Continue ld => landing C.run x1 g shows c₁ a (decide (n = 7)) ld
        | .Break residual => do
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (link.received.Received × Usize) (core.convert.FromSame End) residual
          ok (r1, x1, c₁))
      ((sendOn C.p (decide (n ≠ 4)) (sentAt C.t γ C.i n)).run s) (C.line x) fun r z w => ∃ d y, r = .Ok d ∧ w.1 = .done y ∧
        d.2.val = giveAt n + 1 ∧ (if n = 4 then C.Mid d.1 z.1 w.2 else C.At (n + 1) z.1 w.2) ∧
        LandsAt C.party C.t C.i C.R n d.1 y.1 (C.p.own s) (C.p.own w.2) w.2 ∧ ∃ ms', Flew C n γ s c mw ms y.1 w.2 z.2 ms' := by
  have big := wide_max hC.wide
  refine meets_pre (alloc.vec.Vec.push_spec _ _ (by omega)) fun ds1 e1 => ?_
  refine meets_pre (Q := fun _ => True) ((spec_ok _).2 trivial) fun _ _ => ?_
  refine meets_pre (Audit.extend_spec _ field_clone _ _ (by rw [Audit.deref_val]; omega)) fun fs1 e2 => ?_
  refine meets_pre (append_spec _ _ (by rw [e1]; simp; omega)) fun ds2 e3 => ?_
  rw [Audit.deref_val] at e2
  rw [← bind_pure ((sendOn C.p _ _).run s)]
  refine meets_seq (hC.laws.carry n x s γ g shows.val fs1 ds2 hx h3 h11 (fun h => (hr h).1) hg hS (e2 ▸ hf) (by rw [e3, e1]; exact hd))
    ?_ fun e x' => ⟨(x', c₁), by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  rintro _ x' ⟨_, s'⟩ ⟨ld, y, rfl, rfl, h1, h2, h4⟩
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  obtain ⟨⟨r, x'', c'⟩, ez, i, rfl, hi, rfl, hF⟩ := spec_imp_exists (landing_spec hC h3 h11 (x := x') (s' := s')
    (by split at h1; exacts [.inr ⟨_, h1⟩, .inl ⟨_, h1⟩]) h2 h4 hc hb hA hB hg.shape hsix hreads hroom hwait hseven ha)
  exact meets_pure ez rfl ⟨_, y, rfl, rfl, hi, h1, h4, hF⟩
end Refine.MoulinMajorityFull.PackedRun
