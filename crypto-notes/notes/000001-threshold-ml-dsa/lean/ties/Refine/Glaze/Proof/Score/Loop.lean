import Refine.Glaze.Proof.Sums
import Refine.Glaze.Proof.Prove.Rules
/-! # The parts of Score -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

open Rules
theorem opened_spec [Ext] {g K O ρ} (S : Premises g K O ρ) (p : session.Pool) (b : Usize) (bd : session.Bound) (seeds : Slice Seed)
    (ht : p.set.val.length < 2 ^ 16) (h1 : bd.cms.val.length = p.set.val.length) (h2 : seeds.val.length = p.set.val.length) :
    p.opened g b bd seeds ⦃ r => Res (fun v y => v.val.map (fun x => cellsOf x.val) = y ∧ v.length = g.per_block.val ∧
        ∀ x ∈ v.val, x.length = (setting g).k ∧ ∀ c ∈ cellsOf x.val, c < 2 ^ (setting g).bits) r
      ((poolOf p).opens ((List.range (poolOf p).set.length).map fun l =>
          padCommit cshake (poolOf p).id (poolOf p).set[l]! b.val (strs seeds.val)[l]!) (boundOf bd).cms >>= fun _ =>
        orElse (openSums cshake (setting g) (poolOf p).id (poolOf p).set b.val (boundOf bd).sums (strs seeds.val)) .malformed) ⦄ := by
  have hw := S.words
  have hmax := hw.max
  have et : (poolOf p).set.length = p.set.val.length := by simp [poolOf]
  unfold session.Pool.opened
  have made : session.Pool.opened_loop ⟨0#usize, p.set.len⟩ p.id p.set b seeds (alloc.vec.Vec.with_capacity _ p.set.len) ⦃ v =>
      strs v.val = (List.range p.set.val.length).map fun l =>
        padCommit cshake (poolOf p).id (poolOf p).set[l]! b.val (strs seeds.val)[l]! ⦄ := by
    unfold session.Pool.opened_loop
    refine index_loop _ (fun k (v : Vec _) => strs v.val = (List.range k).map fun l =>
      padCommit cshake (poolOf p).id (poolOf p).set[l]! b.val (strs seeds.val)[l]!) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' v hi e hv
      have hi : i.val < p.set.val.length := by simpa using hi
      have lv : v.val.length = i.val := by simpa [strs] using congrArg List.length hv
      simp only [session.Pool.opened_loop.body, e, tries]
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      step as ⟨c, hc⟩
      step as ⟨v', hv'⟩
      refine ⟨v', rfl, ?_⟩
      have e1 : (poolOf p).set[i.val]! = j.val := by rw [hj]; exact Rules.map_get _ hi
      have e2 : (strs seeds.val)[i.val]! = bytes a.val := by rw [ha]; exact Rules.map_get _ (by omega)
      rw [List.range_succ, List.map_append, ← hv, hv', List.map_singleton, e1, e2]
      simp only [strs, List.map_append, List.map_singleton, hc]; rfl
    · intro it it' v e hv
      simp only [session.Pool.opened_loop.body, e, tries, spec_ok]
      exact ⟨v, rfl, by simpa using hv⟩
  apply spec_bind made
  intro v hv
  have lv : v.val.length = p.set.val.length := by simpa [strs] using congrArg List.length hv
  apply spec_bind (first_miss_spec p v.deref bd.cms.deref p.set.len (by simp) (by simpa using lv) (by simpa using h1))
  rintro m ⟨m1, m2, m3⟩
  simp only [deref_val] at m2 m3
  rw [et, ← hv, show (boundOf bd).cms = strs bd.cms.val from rfl]
  split
  · rename_i c
    apply spec_bind (m3 (by simpa using c))
    intro e he
    rw [he, err_bind, spec_ok]; rfl
  · rename_i c
    rw [m2 (by simp at c m1 ⊢; omega), ok_bind]
    apply spec_bind (open_sums_spec hw g S.group p.id p.set.deref b bd.sums.deref seeds (by simpa using ht))
    rintro o ⟨o1, o2⟩
    simp only [deref_val] at o1
    rw [show openSums cshake (setting g) (poolOf p).id (poolOf p).set b.val (boundOf bd).sums (strs seeds.val) = _ from o1.symm]
    cases o with
    | none => simp only [core.option.Option.ok_or, spec_ok]; rfl
    | some v => simp only [core.option.Option.ok_or, spec_ok]; exact ⟨rfl, o2 v rfl⟩

theorem sent_score_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (c : Ints) (lat : latent.Latent) (e : Fp) (d) {f i}
    (hc : Small 1 (ip c)) (hl : ρ.latent (latentOf lat)) (he : Canon e) (hd : Gives d f i) :
    Runs (session.sent_score g K 0#i64 c lat e d) (Pool.sentScore O (setting g) (keyOf K) (ip c) (latentOf lat) (fp e) f i).run
      fun r y => Res (fun a z => Canon a ∧ fp a = z.1 ∧ Gives r.2 f z.2) r.1 y ∧ ∀ x, r.1 = .Err x → x = .Nobody := by
  obtain ⟨b0, b1, -⟩ := S.group.scale
  have hb : |g.derived.b.val| < 2 ^ 31 := by
    have : (setting g).b = g.derived.b.val := rfl
    rw [abs_lt]; constructor <;> omega
  unfold session.sent_score Pool.sentScore
  refine Runs.step (spec_mono (pad_spec K.tested.kappa c g.derived.b hc S.key.2 hb) ?_)
  rintro o ⟨o1, o2⟩
  rw [show ip K.tested.kappa = (keyOf K).kappa from rfl] at o1 o2
  rw [show g.derived.b.val = (setting g).b from rfl] at o1
  dsimp only
  generalize intProduct (keyOf K).kappa (ip c) = kc' at o1 o2 ⊢
  cases o with
  | none =>
    rw [need_neg (fun c => Bool.noConfusion (o1.2 c)), run_err]
    exact Runs.ok ⟨rfl, fun _ h => by cases h; rfl⟩
  | some x =>
    obtain ⟨kc, vs⟩ := x
    obtain rfl : ip kc = kc' := o2 (kc, vs) rfl
    have hn := o1.1 rfl
    rw [need_pos hn, run_ok, run_opt]
    simp only [tries]
    refine Runs.step (spec_mono (S.computes.padded kc lat hl hn) fun θ hθ => ?_)
    have ok := S.shaped.padded _ _ hl hn
    rw [← hθ] at ok ⊢
    refine Runs.bind (S.computes.dithered d f i θ hd ok) ?_
    rintro ⟨u, d1⟩ ⟨y, j⟩ hy ⟨h1, h2⟩
    have hu := S.shaped.dithered _ _ _ ok _ hy
    dsimp only at h1 h2 hu
    subst h1
    simp only [tries]
    refine Runs.some ?_
    step as ⟨w, hw⟩
    have hw : w.val = u.val := by simpa using hw
    step with from_i64_spec w (hw ▸ hu) as ⟨x, x1, x2⟩
    step as ⟨x', x3, x4⟩
    step as ⟨x'', x5⟩
    subst x5
    exact ⟨⟨x3, by rw [x4, x2, hw], h2⟩, nofun⟩

/-- One turn of the loop of Score. -/
def turn (O : Outside) (Γ : Setting) (κ : Key) (picks : List (Option Pick)) (drawn : List (Latent × Nonce)) (coins : List Coin)
    (b : ℕ) (f : Flow) (x : List F × ℕ) (k : ℕ) : Run (List F × ℕ) :=
  match picks[k]! with
  | none => pure (x.1 ++ [0], x.2)
  | some pick => do
    let y ← Pool.sentScore O Γ κ pick.c drawn[k]!.1 coins[b * Γ.perBlock + k]!.e f x.2
    pure (x.1 ++ [y.1], y.2)

theorem steer_all_spec [Ext] {g K O ρ} (S : Premises g K O ρ) (mu) (opened : Slice (Vec (Std.Array U16 256#usize))) (n : Usize)
    (ht : n.val < 2 ^ 16) (h1 : opened.val.length = g.per_block.val)
    (h2 : ∀ x ∈ opened.val, x.length = (setting g).k ∧ ∀ c ∈ cellsOf x.val, c < 2 ^ (setting g).bits) :
    session.steer_all g mu opened n ⦃ v =>
      v.val.map (·.map pickOf) = (opened.val.map fun x => cellsOf x.val).map fun x => O.steer (bytes mu.val) x n.val ⦄ := by
  have hmax := S.words.max
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  generalize e : ((opened.val.map fun x => cellsOf x.val).map fun x => O.steer (bytes mu.val) x n.val) = picks
  have np : picks.length = g.per_block.val := by simp [← e, h1]
  unfold session.steer_all session.steer_all_loop
  refine index_loop _ (fun k (v : Vec (Option steer.Pick)) => v.val.map (·.map pickOf) = picks.take k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' ps hk e0 hps
    have lp : ps.val.length = k.val := by simpa [np, hk.le] using congrArg List.length hps
    simp only [session.steer_all_loop.body, e0, tries]
    step as ⟨v, ev⟩
    have mv := h2 v (ev ▸ List.getElem_mem _)
    refine spec_bind (S.computes.steer mu v.deref n (by simpa using mv.1) (by simpa using mv.2) ht) fun pick hpick => ?_
    have ep : picks[k.val]! = pick.map pickOf := by
      rw [hpick, ev, deref_val, ← e]; simp only [List.map_map]; exact Rules.map_get _ (by omega)
    step as ⟨ps', hps'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by omega), ← getElem!_pos _ _ (by omega), ep, ← hps, hps']; simp
  · intro it it' ps e0 hps
    simp only [session.steer_all_loop.body, e0, tries, spec_ok]
    exact ⟨_, rfl, hps.trans (List.take_of_length_le np.le)⟩

theorem scores_loop_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (coins : Vec session.Coin) (b : Usize)
    (drawn : Slice session.Drawn) (ps : Vec (Option steer.Pick)) {picks} (d) {f} (hd : Gives d f 0)
    (hb : b.val < 2 ^ 16) (hc : (b.val + 1) * g.per_block.val ≤ coins.val.length)
    (wc : ∀ c ∈ coins.val, CoinWords c) (dr : DrawnOk (setting g) ρ (drawnOf drawn.val)) (hps : ps.val.map (·.map pickOf) = picks)
    (np : picks.length = g.per_block.val) (sm : ∀ p, some p ∈ picks → Small 1 p.c) :
    Runs (session.Pool.scores_loop ⟨0#usize, g.per_block⟩ coins g.row g.derived g.public g.steering g.samplers g.proof
        g.per_block g.centre g.«name» K.id K.share K.scale K.tested K.pairs K.set K.group K.list 0#i64 b drawn ps d
        (alloc.vec.Vec.with_capacity _ g.per_block) true)
      ((List.range g.per_block.val).foldlM
        (turn O (setting g) (keyOf K) picks (drawnOf drawn.val) (coins.val.map coinOf) b.val f) ([], 0)).run
      fun r y => match y with
        | .ok y => r.2 = true ∧ Holds r.1.val y.1 ∧ r.1.val.length = g.per_block.val
        | .error e => r.2 = false ∧ e = .nobody := by
  have hw := S.words
  have hmax := hw.max
  have hp : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have big : b.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hb.le hp
  have nd : drawn.val.length = g.per_block.val := by simpa [drawnOf, setting] using dr.1
  have lp : ps.val.length = g.per_block.val := by rw [← np, ← hps]; simp
  rw [Nat.succ_mul] at hc
  rw [foldlM_run, List.range_eq_range', show g.per_block.val = g.per_block.val - (0#usize).val from rfl]
  unfold session.Pool.scores_loop
  refine Runs.index_loop _ _ (fun k (s : draw.Draw × Vec Fp × Bool) (t : Except Abort (List F × ℕ)) =>
    match t with
    | .ok y => s.2.2 = true ∧ Gives s.1 f y.2 ∧ Holds s.2.1.val y.1 ∧ s.2.1.val.length = k
    | .error e => s.2.2 = false ∧ e = .nobody) _ 0#usize g.per_block _ _ (by simp) ⟨rfl, hd, Holds.nil, rfl⟩ ?_ ?_
  · rintro k it it' ⟨d, xs, fit⟩ (e | ⟨ys, i⟩) - hk e0 hR
    · obtain ⟨rfl, rfl⟩ : fit = false ∧ e = .nobody := hR
      simp only [session.Pool.scores_loop.body, e0, tries, Bool.false_eq_true, if_false]
      exact Runs.ok ⟨_, rfl, rfl, rfl⟩
    obtain ⟨rfl, hd, hx, lx⟩ : fit = true ∧ Gives d f i ∧ Holds xs.val ys ∧ xs.val.length = k.val := hR
    simp only [session.Pool.scores_loop.body, e0, tries, if_true]
    refine Runs.step ?_; step as ⟨i3, h3⟩
    refine Runs.step ?_; step as ⟨i4, h4⟩
    refine Runs.step ?_; step as ⟨c, ec⟩
    refine Runs.step ?_; step as ⟨pick, hpick⟩
    have ep : picks[k.val]! = pick.map pickOf := by rw [hpick, ← hps]; exact Rules.map_get _ (by omega)
    have mp : pick.map pickOf ∈ picks := by rw [← ep, getElem!_pos _ _ (by omega)]; exact List.getElem_mem _
    have ec' : (coins.val.map coinOf)[b.val * (setting g).perBlock + k.val]! = coinOf c := by
      rw [ec, show b.val * (setting g).perBlock + k.val = i4.val by rw [h4, h3]; rfl]; exact Rules.map_get _ (by omega)
    have ce : Canon c.e := wc c (ec ▸ List.getElem_mem _) _ (by simp)
    simp only [stuck, turn, ep, ec']
    clear hpick
    cases pick with
    | none =>
      simp only [Option.map_none, run_pure]
      refine Runs.some ?_
      step as ⟨z, z1, z2⟩
      step as ⟨xs', hxs⟩
      exact ⟨_, rfl, rfl, hd, hxs ▸ hx.push z1 (by simpa using z2), by simp [hxs, lx]⟩
    | some pk =>
      simp only [Option.map_some, run_bind, bind_assoc]
      refine Runs.step ?_; step as ⟨x, ex⟩
      have ed : (drawnOf drawn.val)[k.val]! = (latentOf x.latent, nonceOf x.nonce) := by rw [ex]; exact Rules.map_get _ (by omega)
      have md : (latentOf x.latent, nonceOf x.nonce) ∈ drawnOf drawn.val :=
        List.mem_map_of_mem (f := fun x : session.Drawn => (latentOf x.latent, nonceOf x.nonce)) (ex ▸ List.getElem_mem _)
      rw [ed]
      have sm : Small 1 (ip pk.c) := sm (pickOf pk) mp
      refine Runs.bind (sent_score_runs S pk.c x.latent c.e d sm (dr.2 _ md).1 ce hd) ?_
      rintro ⟨o | e, d'⟩ (e' | ⟨y, j⟩) - ⟨hr, hn⟩
      · exact hr.elim
      · obtain ⟨r1, r2, r3⟩ := hr
        simp only [tries]
        refine Runs.some ?_
        step as ⟨xs', hxs⟩
        exact ⟨_, rfl, rfl, r3, hxs ▸ hx.push r1 r2, by simp [hxs, lx]⟩
      · obtain rfl := hn e rfl
        simp only [tries]
        exact Runs.ok ⟨_, rfl, rfl, (show abort .Nobody = e' from hr).symm⟩
      · exact hr.elim
  · rintro it it' ⟨d, xs, fit⟩ t e0 hR
    simp only [session.Pool.scores_loop.body, e0, tries, spec_ok]
    refine ⟨_, rfl, ?_⟩
    cases t with
    | error e => exact hR
    | ok y => exact ⟨hR.1, hR.2.2.1, hR.2.2.2⟩

end Refine.Glaze
