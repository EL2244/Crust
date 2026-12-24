import Refine.Pingo.Proof.Steps.Roots.Kappa
import Refine.Pingo.Proof.Steps.Roots.Tree
/-! # Roots -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes kappaWidths)
open ControlFlow
variable {Γ : Family} {σ β γ : Type}

/-- The masked values that were written are read back. -/
theorem read_back (hx : 50 ≤ Γ.row.extra) (p : Place Γ) (v : ℕ → List ℤ) (l : List ℕ) (h : ∀ n ∈ l, Γ.Active n p → KappaFits Γ (v n))
    (h' : ∀ n, ¬ Γ.Active n p → v n = []) (rest : Bytes) :
    (l.mapM (fun n => if Γ.Active n p then signed (kappaWidths Γ) else pure [])
      ((l.map fun n => if Γ.Active n p then putSigned (kappaWidths Γ) (v n) else []).flatten ++ rest)).run = some (.ok (l.map v, rest)) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    have ih := ih fun n hn => h n (List.mem_cons_of_mem _ hn)
    rw [List.mapM_cons, List.map_cons, List.flatten_cons, List.append_assoc, run_bind]
    by_cases q : Γ.Active n p
    · obtain ⟨h1, h2⟩ := h n List.mem_cons_self q
      have w : (kappaWidths Γ).length = 128 := List.length_replicate
      have g : getSigned (kappaWidths Γ) (putSigned (kappaWidths Γ) (v n)) = some (v n) :=
        (getSigned_iff _ _ _ fun k hk => by rw [List.eq_of_mem_replicate hk]; omega).2 ⟨h1.trans w.symm, fun i hi => by
          rw [getElem!_pos (kappaWidths Γ) i hi]; simp only [kappaWidths, List.getElem_replicate]; exact h2 i (w ▸ hi), rfl⟩
      have one (r : Bytes) : (signed (kappaWidths Γ) (putSigned (kappaWidths Γ) (v n) ++ r)).run = some (.ok (v n, r)) := by
        rw [signed, run_bind, run_take, if_pos (by rw [List.length_append, putSigned_length]; omega),
          List.take_left' (putSigned_length ..), List.drop_left' (putSigned_length ..)]
        simp only [Option.bind_eq_bind, Option.bind_some, run_orElse, g, Option.elim_some]
      rw [if_pos q, if_pos q, one]
      simp only [Option.bind_eq_bind, Option.bind_some, run_bind, ih, run_pure, List.map_cons]
    · rw [if_neg q, if_neg q, run_pure, List.nil_append]
      simp only [Option.bind_eq_bind, Option.bind_some, run_bind, ih, run_pure, List.map_cons, h' n q]

theorem clone_all {T : Type} (i : core.clone.Clone T) (v : alloc.vec.Vec T) (h : ∀ x ∈ v.val, i.clone x = ok x) :
    (core.clone.CloneallocvecVec i).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) h)
  show alloc.vec.CloneVec.clone i v = _
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem clone_new {T : Type} (i : core.clone.Clone T) : (core.clone.CloneallocvecVec i).clone (alloc.vec.Vec.new T) = ok (alloc.vec.Vec.new T) :=
  clone_all i _ fun x hx => by simp at hx

variable [Ext] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live)
include c

theorem plant_runs {p : session.Pool} (hk : p.key.val = key) (hl : IsLayout K p.layout) (he : p.stage = .Ended) (pid : Digest)
    (coins : engine.Coins) (hc : coins.masked.length = K.blocks * K.size) (fresh) (m : Bytes) :
    Runs (session.Pool.plant p pid coins fresh) ((K.plant O (bytes pid.val) (nats coins.masked.val, bytes coins.digest.val) (bytes fresh.val) m).run.map
      fun | .ok r => (.ok r.1.1, r.1.2) | .error e => (.error e, .ended)) (Gave (Stands K O live key)) := by
  have mx := c.words.max
  have tn := c.turns
  have bl := c.blocks
  have b1 := hl.1
  unfold session.Pool.plant Signer.plant
  simp only [arc_deref, bind_tc_ok, hk]
  refine Runs.step (spec_mono (roots_len_spec c.words c.row p.layout (by omega) K.j key.place c.isKey.set.2) fun n _ => ?_)
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ key.group.val.d.row.active (clone_new _)) fun v ⟨hv, lv⟩ => ?_)
  refine Runs.step (spec_mono (turns_len_spec c.row p.layout) fun t ht => ?_)
  have cl := clone_all (core.clone.CloneallocvecVec field.Fe.Insts.CoreCloneClone) v fun x hx => by
    rw [hv] at hx; rw [List.eq_of_mem_replicate hx]; exact clone_new _
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ v t cl) fun v1 ⟨hv1, lv1⟩ => ?_)
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair, lift,
    alloc.vec.Vec.deref_mut, run_bind]
  have m0 : Masked' K (bytes pid.val) 0 [] v1.val := ⟨rfl, by rw [hv1, List.length_replicate, ht, b1],
    fun z hz => by rw [hv1] at hz; rw [List.eq_of_mem_replicate hz, lv, c.row.1.active], fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  rw [Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (mask_all_runs c hk pid v1.slice m0 _ rfl m) ?_
  rintro ⟨r, ka, o⟩ (e | ⟨ys, s⟩) - h
  · cases (show r = .Err e from h)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact gave_err ⟨hk, hl, he ▸ trivial⟩ _
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, Option.bind_eq_bind, Option.bind_assoc]
  have lp : Runs (session.Pool.plant_loop ⟨0#usize, p.layout.blocks⟩ p.key p.layout.blocks p.layout.attempts p.stage pid fresh o
      (alloc.vec.Vec.with_capacity session.Block p.layout.blocks))
      ((List.range K.blocks).mapM (rootOf K O (bytes pid.val) (bytes fresh.val)) s).run fun r y => ∃ zs, y = .ok (zs, s) ∧ zs.length = K.blocks ∧
        bytes r.1.val = ys.flatten ++ (zs.map (·.1)).flatten ∧ r.1.length < 2 ^ 32 ∧ r.2.length = K.blocks ∧
        ∀ b, ∀ u ∈ r.2.val[b]?, ∀ tr, BlockIs K O (bytes pid.val) tr b u (zs.map (·.2))[b]! := by
    unfold session.Pool.plant_loop
    rw [← b1]
    refine mapM_loop _ _ (fun zs s' (x : alloc.vec.Vec U8 × alloc.vec.Vec session.Block) => s' = s ∧
      bytes x.1.val = ys.flatten ++ (zs.map (·.1)).flatten ∧ x.1.val.length ≤ 2 ^ 16 + 64 * zs.length ∧ x.2.val.length = zs.length ∧
      ∀ b, ∀ u ∈ x.2.val[b]?, ∀ tr, BlockIs K O (bytes pid.val) tr b u (zs.map (·.2))[b]!) _ _ _ _
      ⟨rfl, by simpa using h3, h4, rfl, fun b u hu => by cases hu⟩ ?_ ?_
    · rintro k it it' ⟨o1, bs⟩ zs s' hk' e zl ⟨rfl, g1, g2, g3, g4⟩
      dsimp only at g1 g2 g3 g4
      simp only [session.Pool.plant_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      have rr := root_runs c (p := ⟨p.key, ⟨p.layout.blocks, p.layout.attempts⟩, p.stage⟩) hk hl pid k fresh o1 (by show o1.val.length < _; omega) s'
      rcases hy : (rootOf K O (bytes pid.val) (bytes fresh.val) k.val s').run with _ | y <;> rw [hy] at rr
      · rw [show session.Pool.root _ pid k fresh o1 = div from rr]; show _ = _; simp
      refine Runs.step (spec_mono rr ?_)
      rintro ⟨u, o2⟩ ⟨z, rfl, f1, f2, f3⟩
      dsimp only at f1 f3
      refine Runs.some ?_
      simp only [uncurry_apply_pair]
      step as ⟨bs1, hb⟩
      have lo := congrArg List.length f1
      rw [List.length_append, bytes_length, bytes_length] at lo
      refine ⟨_, rfl, by simp [f1, g1], by rw [List.length_append, List.length_singleton]; dsimp only; omega, by simp [hb, g3], fun b w hw tr => ?_⟩
      rw [hb] at hw
      rcases lt_or_ge b bs.val.length with q | q
      · rw [List.getElem?_append_left q] at hw
        have := g4 b w hw tr
        rwa [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega), ← getElem!_pos (zs.map (·.2)) b (by simp; omega)]
      · have : b = bs.val.length := by have := (List.getElem?_eq_some_iff.1 hw).1; simp at this; omega
        subst this
        rw [List.getElem?_concat_length] at hw
        cases hw
        rw [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
        simpa [g3, zl] using f3 tr
    · rintro it it' ⟨o1, bs⟩ zs s' e zl ⟨rfl, g1, g2, g3, g4⟩
      simp only [session.Pool.plant_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, zs, rfl, zl, g1, by dsimp only at g2; show o1.val.length < _; omega, g3.trans zl, g4⟩
  refine Runs.bind lp ?_
  rintro ⟨o2, bs⟩ y - ⟨zs, rfl, zl, g1, g2, g3, g4⟩
  dsimp only at g1 g2 g3 g4
  simp only [uncurry_apply_pair, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ p.layout.blocks (clone_new _)) fun ah ⟨ha, la⟩ => ?_)
  rw [vec_clone, bind_tc_ok]
  have := gave_ok (S := Stands K O live key) (q := { p with stage := .Rooted ⟨pid, coins, ⟨ka⟩, bs, ah⟩ o2 })
    (s := .rooted ⟨bytes pid.val, bytes coins.digest.val, nats coins.masked.val, zs.map (·.2), .replicate K.blocks false⟩ (bytes o2.val))
    ⟨hk, hl, fun tr => ⟨rfl, rfl, rfl, by simpa [nats] using hc, g3, by simp [zl], la.trans b1, List.length_replicate, h5.2.1, h5.2.2.1,
      fun b u hu => ⟨g4 b u hu tr, .inr fun w hw => ?_⟩⟩, rfl, by simpa using g2, fun s0 m0 s' hm => ?_⟩ o2
  · rw [g1] at this; exact this
  · have hb : b < K.blocks := by have := (List.getElem?_eq_some_iff.1 hu).1; exact g3 ▸ this
    rw [ha] at hw
    obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.1 hw
    dsimp only
    rw [getElem!_pos _ _ (by simpa using hb), List.getElem_replicate, List.getElem_replicate]
    rfl
  · have e : m0.1 = (List.range (min K.blocks Γ.turns)).map (ownKappa K (bytes pid.val)) := by
      rw [run_within, g1, h5.1, Signer.readRoots, run_bind, read_back c.row.bounds.extra.1 K.j _ _
        (fun n hn => (h5.2.2.2 n (List.mem_range.1 hn)).1) (fun n hn => if_neg hn)] at hm
      simp only [Option.bind_eq_bind, Option.bind_some, run_bind] at hm
      revert hm
      generalize ExceptT.run ((List.mapM (fun b => if Γ.Active b K.j then take 64 else pure (.replicate 64 0)) (List.range K.blocks) : P _) _) = z
      rcases z with _ | _ | z <;> simp only [Option.bind_some, Option.bind_none, run_pure,
        Option.map_some, Option.map_none] <;> intro hm
      any_goals cases hm
      split at hm <;> cases hm
      rfl
    intro n hn a h' w hw u hu
    rw [e, getElem!_pos _ _ (by simpa using hn), List.getElem_map, List.getElem_range]
    exact (h5.2.2.2 n hn).2 a h' w hw u hu

theorem roots_step {p s} (h : Stands K O live key p s) (x : Slice U8) (fresh) :
    Runs (session.Pool.roots p x fresh) (Signer.pooling (K.roots O (bytes fresh.val)) (bytes x.val) s) (Gave (Stands K O live key)) := by
  obtain ⟨hk, hl, this⟩ := h
  have en : Stands K O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  unfold session.Pool.roots
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact gave_err en _ | skip
  rename_i pid e' _ _
  obtain ⟨rfl, rfl, lv⟩ := this
  simp only [c.meets.verdict, bind_tc_ok, Signer.pooling, Signer.roots, run_bind, run_need, arc_deref, hk]
  cases hv : O.verdict e'
  · simp only [Bool.false_eq_true, if_false]; exact gave_err en _
  simp only [if_true, Option.bind_eq_bind, Option.bind_some, run_get, run_ends]
  have st := c.meets.step e' _ x lv
  rcases hy : O.step e' (bytes x.val) with _ | y <;> rw [hy] at st
  · rw [show engine.Engine.step e' key x = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st fun r hr => ?_)
    rcases r with (⟨e2, out⟩ | cs) | a <;> rcases y with a' | (y | ⟨y1, y2⟩) <;> first | exact hr.elim | skip
    · rw [branch_ok, bind_tc_ok]; exact gave_err en _
    · obtain ⟨rfl, rfl, h3⟩ := hr
      rw [branch_ok, bind_tc_ok]
      exact plant_runs c (p := { p with stage := .Ended }) hk hl rfl pid cs h3 fresh _
    · cases (show a = a' from hr)
      rw [branch_err, bind_tc_ok]
      simp only [residual_err, bind_tc_ok]
      exact gave_err en _

end Refine.Pingo
