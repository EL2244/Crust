import Refine.Glaze.Witness.Reach.Prove
import Refine.Glaze.Proof.Game.Rows
import Refine.Glaze.Proof.InBytes
import Refine.Glaze.Statement.Reached
/-! # A signer of the game on the text answers a block -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Reach
variable {o : Out} {w : Twist .spec} {z : Sealed} {K : Calls Y₀} {pub : Public × Pair} {dealt : Party row → Public × Ledger Y₀.G × Vault Y₀.G}
  (all : ∀ y, Coupled K (table o w z) pub dealt y) (hg : Y₀.Drawn (table o w z))
/-- A value at the own place, another at the next one, and zero elsewhere. -/
def split {α : Type} [Zero α] (a b : α) (j : Party row) : α := if j = 0 then a else if j = 1 then b else 0
theorem split_sum {α : Type} [AddCommMonoid α] (a b : α) : ∑ j, split a b j = a + b := by simp [split, Fin.sum_univ_succ]
theorem row_start : 0 ≤ row.start ∧ row.start < 2 ^ 43 := by
  have a := Real.log_two_gt_d9
  have e : (row.level : ℝ) / 100 / Glaze.unit = 2.41 * (3 * 2 ^ 37) / Real.log 2 := by
    rw [Glaze.unit]; norm_num; field_simp; norm_num
  have := abs_le.1 (abs_sub_round ((row.level : ℝ) / 100 / Glaze.unit))
  rw [Row.start, Glaze.Game.units]
  generalize round (_ : ℝ) = v at this ⊢
  have lo : (1 : ℝ) ≤ 2.41 * (3 * 2 ^ 37) / Real.log 2 := by rw [le_div_iff₀ (by linarith)]; linarith [Real.log_two_lt_d9]
  have hi : 2.41 * (3 * 2 ^ 37) / Real.log 2 ≤ (2 ^ 42 : ℝ) := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [e] at this
  constructor
  · have : (0 : ℝ) ≤ v := by linarith [this.2]
    exact_mod_cast this
  · have : (v : ℝ) < 2 ^ 43 := by linarith [this.1]
    exact_mod_cast this
local instance : Kit Y₀.G := kit Y₀.ρ Y₀.Δ Y₀.rules Y₀.heavy Y₀.shape
theorem grown_zero {δ : Type} [Zero δ] : ∀ d p, (grown (fun _ _ => (0 : δ)) d fun _ => 0).top = 0 ∧ (grown (fun _ _ => (0 : δ)) d fun _ => 0).path d p = .replicate d 0
  | 0, _ => ⟨rfl, rfl⟩
  | d + 1, p => by
    refine ⟨rfl, ?_⟩
    rw [grown, HashTree.path]
    split <;> rw [(grown_zero d 0).1, (grown_zero d _).2, List.replicate_succ]
/-- The crate's bytes of the made-up proof give it back. -/
theorem blank_back (b : Name Y₀.G) (s d x) : fixed (argued (table o w z)) (Argument.rebuilt b s d x (Argument.crateBytes blank)) = .pure (some blank) := by
  refine Argument.recovers.2 Y₀.G _ b s d x blank (fun _ => 0) _ (Argument.fixed_grown _ 13 _) (grown_zero 13 0).1 (by norm_num [blank])
    (by show places.card = 27; simp [places]) (fun p => ?_) fun p y hy => ?_
  · show (if p ∈ places then _ else _ : Option _).isSome ↔ p ∈ places
    split <;> simp [*]
  · simp only [blank] at hy
    split at hy <;> cases hy
    exact ⟨(grown_zero 13 p).2.symm, rfl⟩
theorem statement_at {Y : Setup} {g : Y.Tables} {X φ} (R : ReadsAll X g φ 0) {d} {i j : Party Y.ρ} {S f} {p : Pool} {t : Toss} {id : B32} {seed root ct : Dig}
    {lam c x l block vals} (e : p.id = str id) (hs : t.seed = str seed) (hl : t.lambda = four lam) :
    p.statement (programsFor X d i S f) (Y.numbers X d.1) t j 0 0 (chal c) (str ct) (field x) (four l) block vals =
      some (statement (Y.numbers X d.1) (id, j, root) (⟨0, ct, c, Answer.twistAt g seed j 0, lam, x, l⟩ : FullClaim Y.G) block vals) := by
  obtain ⟨w1, rot, w2, -, w3⟩ := R.gives (.inl (.inr (.inl (.inr (.tossOut seed j 0))))) (by norm_num)
  have sh (x y z) : shifts (programsFor X d i S f).H x y z = shifts X.H x y z := by rw [shifts, shifts, stream_other _ _ _ _ _ (by decide)]
  unfold Pool.statement
  simp only [sh]
  simp only [zero_mul, Nat.add_zero, programsFor, hs, show Rotation.expand _ _ _ _ = _ from w2, Option.bind_eq_bind, Option.bind_some, ← w1, w3,
    statement, Nat.zero_div, Late.chal_list, hl, e]
  rfl
attribute [local irreducible] Argument.crateBytes in
/-- A made-up reply is accepted. -/
theorem accepted {X φ V} (hg : Y₀.Drawn (table o w z)) (R : ReadsAll X (table o w z) φ 0) (hV : Vets (table o w z) (V X.H)) {d} {p : Pool} {t : Toss} {seed ct : Dig} {lam c x l} {j : Party row} {n : ℕ}
    (e : p.id = str (0 : B32)) (hs : t.seed = str seed) (hl : t.lambda = four lam) (hn : p.set[n]! = j) (hr : p.roots[n]! = str (0 : Dig))
    (hb : p.blocks = 1) (hc : ∀ k, |c k| ≤ 1) {pick : Pick} (hp : pick.c = chal c) :
    (p.checkReply (programsFor (Y := Y₀) (X.recode φ V) d me Finset.univ fun _ => 0) (Y₀.numbers X d.1) t 0 0 (str ct) pick n (field x)
      (viewBytes (Y := Y₀) ((ct, 0, x), l) ++ openingBytes (made (Glaze.Game.depth Y₀.G 1)) (Argument.crateBytes blank))).run = some (.ok (four l)) := by
  obtain ⟨r1, r2⟩ := Answer.read_of (Y := Y₀) (Γ := Y₀.numbers X d.1) rfl (((ct, 0, x), l), made (Glaze.Game.depth Y₀.G 1))
    List.length_replicate List.length_replicate ((Argument.crate_short blank).trans (by norm_num))
  have hT (a b) : str (argued (table o w z) (.tree a b)) = node (programsFor (Y := Y₀) X d me Finset.univ fun _ => 0).H (str a) (str b) := by
    rw [node, Answer.own_H (by decide)]; exact R.gives (.inl (.inr (.inr (.tree a b))))
  let cl : FullClaim Y₀.G := ⟨0, ct, c, Answer.twistAt (table o w z) seed j 0, lam, x, l⟩
  obtain ⟨-, l1, l2, l3⟩ := (Answer.checks_iff _ hT _ _ cl.shown List.length_replicate List.length_replicate).1
    (checks (o := o) (w := w) (z := z) (id := 0) (j := j) (B := 1) (s := cl.shown) (by show 0 < 12; norm_num) hc)
  dsimp only [cl, FullClaim.shown] at l2
  rw [Nat.zero_div] at l2
  have v := hV X d.1 (0, j, 0) cl 0 0 (Argument.crateBytes blank) (by show 0 / 12 < _; norm_num) (by show 0 < _; norm_num) (twist_small hg seed j 0)
  rw [decide_eq_true ⟨blank, blank_back .., l3⟩, ← show (programsFor (Y := Y₀) (X.recode φ V) d me Finset.univ fun _ => 0).verify = V X.H by
    simp only [programsFor, Outer.recode]] at v
  refine (Answer.check_of (O := programsFor (Y := Y₀) (X.recode φ V) d me Finset.univ fun _ => 0) (b := 0) (k := 0) (ct := str ct) (o := field x) (l := n) (c := pick)
    ⟨?_, by rw [show Pool.head _ (Y₀.numbers X d.1) (str ct) pick = str ct from if_pos rfl]; exact r2⟩ (by rw [hb]; exact r1)
    (by rw [hn, hp]; exact statement_at (d := d) (i := me) (S := Finset.univ) (f := fun _ => 0) (root := 0) R e hs hl) v).trans ?_
  · have := congrArg List.length r2
    rw [List.length_take, Honest.view_length (str_length _)] at this
    dsimp only at this
    omega
  · rw [if_pos]
    · rfl
    refine ⟨?_, by rw [hr]; exact l2, rfl⟩
    have en := R.gives (.inl (.inr (.inr (.entries (0, j, 0) 0 0 0)))) (by norm_num) (by norm_num)
    rw [hr, hn, e, hb]
    exact (congrArg (Leads _ _ · _ _) en).mpr l1
include all hg
theorem answered (hw : w.shift = 0 ∧ w.shift' = 0) (fit : JointTest.Fit (Common.sampleInBall o)) (keys : Keys (Y := Y₀) dealt) {c₀}
    (h₀ : Sim (table o w z) pub dealt {} {} c₀) (hf : ∀ y, Heeded K (table o w z) pub dealt y) {V} (hV : Vets (table o w z) (V (K.X (table o w z) 0).H)) :
    ∃ A : Prog (Y₀.Point ⊕ Move Y₀) (Replies Y₀) (Bytes × Bytes), ∃ r ∈ (lawWith (host (K.toFuns.recode V) (table o w z) dealt) A {}).support,
      r.2.broke = false ∧ r.2.answered ≠ [] := by
  have X := K.reads _ 0 hg
  obtain ⟨p, t, h, b, ht, tl, rt⟩ := ready all hg keys h₀
  have R : Ready p t := ⟨b.id, b.set, b.place, b.blocks, ht, tl, rt⟩
  obtain ⟨drawn, bd, pick, h, r0, h0, hc, sc⟩ := scored all hg hw fit keys h R b.fixed b.fresh
  obtain ⟨_, st, id, x, r, M, -, key, -, -, hB, -, L⟩ := h.live mine
  have idl : p.id.length = 32 := by rw [R.id, str_length]
  have b0 : 0 < p.blocks := by rw [R.blocks]; norm_num
  have sl : 0 < p.state.length := by have := L.lengths.2.2.2.2; simp only [Pool.put, List.length_set] at this; rw [this]; exact b0
  let own : Score := field.symm bd.scores[0]!
  let os : Party row → Score := split own (row.start - own)
  let sent := across (G := Y₀.G) Finset.univ fun j => field (os j)
  have ok : sent[(p.put 0 (.bound drawn bd)).place]! = bd.scores[0]! ∧ InWindow (Y₀.numbers (K.X (table o w z) 0) (dealt me).1) sent := by
    refine ⟨((L.place mine).2.get _).trans (RingEquiv.apply_symm_apply ..), (Late.inWindow (G := Y₀.G) (Γ := Y₀.numbers _ _) ⟨rfl, rfl⟩ _ _).2 ?_⟩
    have := row_start
    have v : (((row.start : ℤ) : Score).val : ℤ) = row.start := by rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt this.1 (this.2.trans (by norm_num))
    rw [split_sum, add_sub_cancel]
    show row.InWindow _
    rw [Row.InWindow, v, window_eq]
    omega
  have cl := Honest.called_eq (Γ := Y₀.numbers (K.X (table o w z) 0) (dealt me).1) (p := p.put 0 (.bound drawn bd)) (k := 0) sent idl b0 (by norm_num)
    (by show 0 < 12; norm_num) (by norm_num) ((across_length _).trans (L.place mine).1.symm) (History.put_same p sl) fun e => by rw [e] at h0; cases h0
  obtain ⟨q, h, links, rfl⟩ := h.step all mine le_rfl (.prove (p.id ++ two 0 ++ two 0 ++ putF sent)) Bool.false_ne_true
    (fun f seed q => q.prove (programsFor _ _ _ _ f) _ _ (p.id ++ two 0 ++ two 0 ++ putF sent) (str seed))
    (fun q => ∃ links, q = ((p.put 0 (.bound drawn bd)).wipe (Y₀.numbers (K.X (table o w z) 0) (dealt me).1) 0).put 0 (.proved drawn[0]!.2.y links bd 0 sent))
    (fun _ _ _ => rfl) fun f seed y p' f0 k => by
      rw [f0 Bool.false_ne_true, Pool.prove] at k
      erw [cl] at k
      rcases Honest.keep_split k with ⟨a, -, k⟩ | ⟨out, -, k⟩
      · simp only [Honest.err_bind, Honest.err_pure, and_false, exists_false, or_false] at k
        refine (leaf_opens X L key hB b0 (by decide) (History.put_same p sl) h0 hc ht ok (fun e dir ct y eκ fx hy he => ?_) k).elim
        rw [r0]
        exact proves_still keys fit hw eκ (b.fixed.symm.trans fx) (field.injective (by rw [hy, sc, map_add, he, map_intCast]; rfl))
      · obtain ⟨⟨_, links⟩, -, e⟩ := run_bind.1 k
        exact ⟨links, (Prod.mk.inj (run_pure.1 e)).2.symm⟩
  clear L key hB
  obtain ⟨_, st, id, x, r, M, -, -, -, -, -, -, L⟩ := h.live mine
  generalize hq : Pool.put _ 0 (.proved ..) = q at h L
  have qs : q.state[0]! = .proved drawn[0]!.2.y links bd 0 sent := by
    rw [← hq]; exact History.put_same _ (by simpa [Pool.wipe, Pool.put] using sl)
  have Q : Ready q t := hq ▸ ⟨R.id, R.set, R.place, R.blocks, R.toss, R.links, R.roots⟩
  have lk := L.link
  rw [L.tag.2.1.1 (by rw [Q.toss]; rfl)] at lk
  obtain ⟨⟨e1, e2⟩, -⟩ := lk.2 t Q.toss
  have at' := L.stages 0 (by rw [Q.blocks]; norm_num)
  rw [qs] at at'
  obtain ⟨ct, hct⟩ : ∃ ct : Dig, str ct = bd.content := by
    revert at'; cases x.stage 0 <;> first | exact fun a => ⟨_, a.2.1⟩ | exact fun a => a.elim
  obtain ⟨l, rfl⟩ := exists_four links
  let at8 (n : ℕ) : Party row := Fin.ofNat 8 n
  let raw (n : ℕ) := viewBytes (Y := Y₀) ((ct, 0, os (at8 n)), split l (-l) (at8 n)) ++ openingBytes (made (Glaze.Game.depth Y₀.G 1)) (Argument.crateBytes blank)
  have rp := Honest.replies_eq (p := q) raw Q.set (by decide) (show 0 ∈ set by decide) Q.place fun n _ => by
    have := Argument.crate_short blank
    have d : Glaze.Game.depth Y₀.G 1 = 4 := by decide
    simp only [raw, viewBytes, openingBytes, made, d, List.length_append, Honest.view_length (str_length ct), Honest.putF_len, List.length_ofFn,
      Answer.leaf_length, str_length, le_length, List.reverse_replicate, List.map_replicate, List.length_flatten, List.sum_replicate, smul_eq_mul]
    generalize (Argument.crateBytes blank).length = k at this ⊢
    omega
  have rel := Honest.release_ok (O := programsFor ((K.X (table o w z) 0).recode K.φ V) (dealt me) me Finset.univ fun _ => 0)
    (Γ := Y₀.numbers (K.X (table o w z) 0) (dealt me).1) (κ := keyFor (K.X (table o w z) 0) (dealt me) me Finset.univ) (b := 0) (k := 0)
    (y := drawn[0]!.2.y) (sent := sent) (fun n => four (split l (-l) (at8 n))) Q.set (by decide) (show 0 ∈ set by decide) Q.place rp Q.toss h0
    (fun n hn ne => by
      have hn : n < 8 := hn
      rw [Q.place] at ne
      have s1 : set[n]! = n := by interval_cases n <;> rfl
      have s2 : sent[n]! = field (os (at8 n)) := by interval_cases n <;> rfl
      have s3 : (set.map fun j => if j = 0 then [] else raw j)[n]! = raw n := by interval_cases n <;> first | rfl | exact (ne rfl).elim
      have := accepted hg X hV (d := dealt me) (p := q) (ct := ct) (x := os (at8 n)) (l := split l (-l) (at8 n)) (j := at8 n) (n := n) Q.id e1.symm e2.symm
        (by rw [Q.set, s1]; exact (Nat.mod_eq_of_lt hn).symm) (Q.roots n hn ne) Q.blocks fit.2.2 hc
      rw [s1, s2, s3, ← hct]
      exact ⟨fun e k => (nomatch this.symm.trans k), fun y k => (Except.ok.inj (Option.some.inj (this.symm.trans k))).symm⟩)
    (by
      rw [Q.links]
      show (0 : Four) = four l + (four (-l) + (four 0 + (four 0 + (four 0 + (four 0 + (four 0 + (four 0 + 0)))))))
      funext k; simp [four])
  obtain ⟨s, t', c, a1, a2, a3, hp⟩ := h
  generalize set.flatMap _ = rest at rel rp
  obtain ⟨fo, A, hA⟩ := a1.player hf hg hV ⟨_, _, h₀⟩
  obtain ⟨r, hr⟩ := (host (K.toFuns.recode V) (table o w z) dealt (.inr (.send me Finset.univ (.answer (q.id ++ two 0 ++ rest)))) s).support_nonempty
  have sound : r.2.broke = false := let ⟨⟨_, _, u⟩, _⟩ := fo.keeps hf hg hV hr; u.sound
  refine ⟨A >>= fun _ => .ask (.inr (.send me Finset.univ (.answer (q.id ++ two 0 ++ rest)))) fun _ => pure ([], []), (([], []), r.2),
    Common.mem_lawWith_seq.2 ⟨_, hA, (PMF.mem_support_bind_iff _ _ _).2 ⟨_, hr, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩, sound, ?_⟩
  rw [host, if_neg (not_not.2 mine)] at hr
  obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
  dsimp only at hr
  rw [if_pos (by simp [a3])] at hr
  obtain ⟨f, y, σ', f0, st, -, an⟩ := runs_support hr sound
  have ql : q.id.length = 32 := by rw [Q.id, str_length]
  have b2 : number (((q.id ++ two 0 ++ rest).drop 32).take 2) = 0 := Honest.blockIn_head ql (by norm_num)
  rw [f0 Bool.false_ne_true, Request.call, Signer.step, Signer.onPool, hp] at st
  simp only [Pool.answer, b2, qs] at st
  have l34 : (q.id ++ two 0).length = 34 := by rw [List.length_append, ql, Honest.two_length]
  rw [if_neg (by rw [List.length_append, l34]; omega), if_pos ⟨by rw [List.append_assoc, List.take_left' ql], by rw [Q.blocks]; norm_num⟩,
    List.drop_left' l34] at st
  obtain ⟨⟨y', _⟩, k, e⟩ := Option.map_eq_some_iff.1 st
  obtain ⟨y'', k, e'⟩ := Option.map_eq_some_iff.1 k
  rw [show y'' = y from (Prod.mk.inj e').1.trans (Prod.mk.inj e).1] at k
  show r.2.answered ≠ []
  rw [an]
  cases y with
  | error a => exact (rel.1 a k).elim
  | ok _ => exact List.cons_ne_nil _ _
omit all hg

theorem host_same {Y : Setup} {F F' : Funs Y} {g : Y.Tables} (e : F.X g = F'.X g) : host F g = host F' g := by
  funext dealt y s
  rcases y with z | ⟨i, S, x⟩ | _ <;> simp only [host, runs, e]
theorem reaches_of (h : Handles fun _ => True) (se : Sees fun x => ¬ (x matches .start _)) : ReachesInBytes := by
  obtain ⟨o, fit⟩ := exists_fit_out
  obtain ⟨w, hw, sh⟩ := exists_twist
  obtain ⟨z, hz⟩ := (sealing 0).support_nonempty
  obtain ⟨r, hs⟩ := Glaze.Game.Witness.dealer_sound row_mem fun _ => True
  have hg := drawn (o := o) hw hz
  refine ⟨Y₀, r, table o w z, row_mem, hs, by decide, hg, fun C V φ st hV => ?_⟩
  obtain ⟨φ₀, own⟩ := own_form
  obtain ⟨K, -, -, eK⟩ := bridge own C row_mem
  have H : (K.X (table o w z) 0).H = (C.X (table o w z) 0).H := congrArg (fun u => (u (table o w z) 0).H) (eK st (V (table o w z)))
  rw [host_same (F := ⟨φ, C.under V⟩) (F' := K.toFuns.recode (V (table o w z))) (congrFun (eK st _) _).symm]
  obtain ⟨x, hx⟩ := (fixed (table o w z) Y₀.S.setup).support_nonempty
  have hx' := hx
  rw [setup_law] at hx'
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
  obtain ⟨a, -, d, hd, P, -, e⟩ := hx'
  have keys : Keys (Y := Y₀) fun i => (x.2.1 i).1.1.1 := ⟨row_mem, fun i S ⟨_, hi, hS, hl⟩ => by
    have : Y₀.Δ.rest (d.heldBy i) S i = Y₀.Δ.rest d S i := by unfold Dealer.rest; rw [held_twice (Y := Y₀)]
    rw [e]
    show Short (Y₀.Δ.shape (Y₀.Δ.rest (d.heldBy i) S i)) ∧
      (Y₀.ρ.checked (Y₀.Δ.rest (d.heldBy i) S i) (Y₀.Δ.shape (Y₀.Δ.rest (d.heldBy i) S i))).Passes 49 44.76 0.0159925
    rw [this]
    exact hs.check d (passes (Y := Y₀) hs hd) S hS hl i hi⟩
  obtain ⟨A, s, hA, k⟩ := answered (pub := x.1) (coupled_all K _ _ _ h hg keys) hg sh fit keys (c₀ := ⟨⟨x.1, []⟩, x.2.1, x.2.2⟩) (by
    subst e
    refine ⟨rfl, rfl, fun i => by simp [Log.Corrupt], rfl, rfl, rfl, ?_, fun _ => ⟨rfl, rfl, rfl, rfl⟩, nofun, ?_, nofun, fun _ _ _ => ⟨rfl, rfl⟩⟩
    · rintro i run x ⟨o, n, m⟩; cases m
    · rintro i - id (n | n | ⟨_, n⟩ | ⟨_, n⟩)
      exacts [(n rfl).elim, n.elim, n.elim, nomatch n]) (heeded_all h se hg keys) (H ▸ hV)
  exact ⟨fun _ => A, x, hx, _, hA, k⟩
end Reach

end Refine.Glaze.Play
