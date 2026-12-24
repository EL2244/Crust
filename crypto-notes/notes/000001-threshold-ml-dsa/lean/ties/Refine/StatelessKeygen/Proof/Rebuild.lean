import Rust.NunatakStatelessKeygen.Funs.Keygen
import Refine.StatelessKeygen.Proof.Key
import Refine.StatelessKeygen.Proof.TagsMacs
import Refine.StatelessKeygen.Proof.SeedsMake3
/-! # The final state and the key tags that a party gives -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives xor)
open Refine.Nunatak (RustTag)

theorem range_filter_flatMap {α : Type} (p : ℕ → Bool) (f : ℕ → List α) (l : List ℕ) :
    (l.filter p).flatMap f = l.flatMap fun i => if p i then f i else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law
theorem signing_seeds_loop (disk : keygen.disk.Disk) (kd seeds) {k} (hk : IsSeeds disk.me.val seeds k) (hm : disk.me.val < 4) :
    keygen.rebuild_loop disk ⟨0#usize, params.PARTIES⟩ kd seeds (Array.repeat 4#usize (Array.repeat 32#usize 0#u8)) ⦃ r =>
      IsSeeds disk.me.val r (fun l => E.key (k l) "signing-seed" (bytes kd.val)) ∧
      bytes (r.val[disk.me.val]!).val = zeros 32 ⦄ := by
  unfold keygen.rebuild_loop
  rw [parties_eq]
  refine index_loop _ (fun n (r : Std.Array (Std.Array U8 32#usize) 4#usize) =>
    (∀ l < n, l ≠ disk.me.val → bytes (r.val[l]!).val = E.key (k l) "signing-seed" (bytes kd.val)) ∧
    bytes (r.val[disk.me.val]!).val = zeros 32) _ _ _ _ (by simp)
    ⟨by simp, by generalize disk.me.val = m at hm; interval_cases m <;> rfl⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj' : j.val < 4 := by simpa using hj
    simp only [keygen.rebuild_loop.body, e, bind_tc_ok]
    refine key_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun l hl ne => h1 l (by scalar_tac) ne, h2⟩
    have ne : j.val ≠ disk.me.val := by scalar_tac
    step with Nunatak.at_array as ⟨a, ea⟩
    step as ⟨s, es⟩
    step with signing_key_spec law a kd s (by simp [es]) as ⟨y, ey⟩
    step as ⟨r', er⟩
    have at' (l : ℕ) : r'.val[l]! = if l = j.val then y else r.val[l]! := by
      rw [er, Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hj')]
    refine ⟨_, rfl, fun l hl nl => ?_, by rw [at', if_neg ne.symm]; exact h2⟩
    rw [at']
    by_cases d : l = j.val
    · rw [if_pos d, ey "signing-seed" (by rw [es]; rfl), ea, hk _ hj' ne, d]
    · rw [if_neg d]; exact h1 l (by omega) nl
  · rintro it it' r e hI
    simp only [keygen.rebuild_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hI⟩
/-- rebuild derives the final state, beside the crate's disk. -/
theorem rebuild_spec (disk : keygen.disk.Disk) (list bytes') (replies : Slice (alloc.vec.Vec U32))
    (hπ : bytes disk.purpose.val = E.π) (hm : disk.me.val < 4) (hl : (toList list).Fits) (hb : GoodHeld bytes')
    (lo : ∀ v ∈ replies.val, Low v.val) : keygen.rebuild disk list bytes' replies ⦃ r =>
      Gives r (E.derive (toList list) (toHeld bytes') (vectors replies.val)) (IsFinal E (toDisk disk)) ⦄ := by
  have hv := key_values
  unfold keygen.rebuild Setting.derive
  simp only [Stateless.array_wipe]
  step with list_digest_spec law disk.purpose list hπ (by simpa [toList] using hl.1) as ⟨Λ, eΛ⟩
  step with ending_spec law disk.purpose Λ replies hπ lo as ⟨o, ho⟩
  by_cases fit : RepliesFit (vectors replies.val)
  swap
  · rw [if_neg fit] at ho
    simp only [ho, core.option.Option.ok_or, bind_tc_ok, Stateless.branch_err, Stateless.try_err, if_pos fit]
    exact (spec_ok _).2 rfl
  rw [if_pos fit] at ho
  obtain ⟨kd, body, rfl, ekd, ebody, -⟩ := ho
  simp only [core.option.Option.ok_or, bind_tc_ok, Stateless.branch_ok, if_neg (not_not.2 fit)]
  obtain ⟨a, b, c, d, e, la, lb, lc, ld⟩ := fit.lengths
  have lr : replies.val.length = 4 := by simp [e]
  have la' : Low a.val := lo a (by simp [e])
  have lc' : Low c.val := lo c (by simp [e])
  have ld' : Low d.val := lo d (by simp [e])
  have v0 : (vectors replies.val)[0]! = vals a.val := by simp [e, vectors]
  have v2 : (vectors replies.val)[2]! = vals c.val := by simp [e, vectors]
  have v3 : (vectors replies.val)[3]! = vals d.val := by simp [e, vectors]
  rw [eΛ] at ekd ebody
  simp only [v0, v2, v3] at ebody ⊢
  step with first_digest_spec law disk.purpose Λ hπ as ⟨kd0, e0⟩
  rw [eΛ] at e0
  step as ⟨c', ec⟩
  obtain rfl : c' = c := by simp [ec, e]
  step as ⟨s, es, _⟩
  have vs : vals s.val = (vals c'.val).take 5635 := by rw [es, hv]; simp [vals]
  step with factors_spec s (by rw [es]; exact lc'.take _) (by simp [es, hv, lc]) as ⟨r, hr⟩
  rw [vs] at hr
  cases r with
  | Err x =>
    cases hf : factors ((vals c'.val).take 5635) with
    | ok _ => rw [hf] at hr; exact hr.elim
    | error y =>
      rw [hf] at hr
      simp only [Stateless.branch_err, bind_tc_ok, Stateless.try_err]
      exact (spec_ok _).2 hr
  | Ok x =>
    cases hf : factors ((vals c'.val).take 5635) with
    | error _ => rw [hf] at hr; exact hr.elim
    | ok f =>
      rw [hf] at hr
      simp only [Stateless.branch_ok, bind_tc_ok]
      step as ⟨c2, ec2⟩
      obtain rfl : c2 = c' := by simp [ec2, e]
      step as ⟨s1, es1, _⟩
      step with rho_of_spec s1 (by rw [es1]; exact lc'.drop _) as ⟨ρ, eρ⟩
      have eρ' : bytes ρ.val = rhoOf ((vals c2.val).drop 5635) := by rw [eρ, es1, hv]; simp [vals]
      step as ⟨d', ed⟩
      obtain rfl : d' = d := by simp [ed, e]
      step with public_key_spec ρ d'.deref (by simpa using ld') (by simpa using ld) as ⟨pk, t0, epk, et0, _⟩
      rw [Stateless.deref_val] at epk et0
      step with set_seeds_spec law kd0 list disk.me bytes' hl hb as ⟨seeds, hs⟩
      step with first_view_spec law kd0 0#u32 rfl as ⟨U, eU⟩
      step as ⟨a', ea⟩
      obtain rfl : a' = a := by simp [ea, e]
      step with pieces_spec law seeds disk.me U a'.deref hs (by simpa using la') (by simpa using la) hr as ⟨ps, hps⟩
      rw [Stateless.deref_val, eU, e0] at hps
      rw [e0] at hs
      let F : Final := ⟨E.kd0 (E.lambda (toList list)), E.kd (E.lambda (toList list)) (vectors replies.val),
        rhoOf ((vals c2.val).drop 5635), vals d'.val,
        fun l => let k := E.setSeed (E.kd0 (E.lambda (toList list))) (toList list) (toHeld bytes') l
          let U := E.firstView (E.kd0 (E.lambda (toList list)))
          keyFrom f (E.stream k (Calls.label "trit" U 0)) fun s =>
            E.stream k (Calls.label "square-mask" U 0) s + if l = 0 then (vals a'.val)[s]! else 0,
        fun l => E.key (E.setSeed (E.kd0 (E.lambda (toList list))) (toList list) (toHeld bytes') l) "signing-seed"
          (E.kd (E.lambda (toList list)) (vectors replies.val))⟩
      step with signing_pairs_spec law disk kd0 kd F e0 ekd hm as ⟨pair, hp⟩
      step with pair_names_spec law kd0 disk.me disk.sigma disk.parts (toDisk disk) F e0 rfl rfl rfl as ⟨names, hn⟩
      step with cookie_key_spec law disk.sigma kd as ⟨cookie, ec⟩
      step with signing_seeds_loop law disk kd seeds hs hm as ⟨ks, hk, hz⟩
      rw [ekd] at hk ec
      show IsFinal E (toDisk disk) _ F
      rw [eρ'] at epk
      exact ⟨⟨ekd, e0, ebody, ec⟩, ⟨le_length .., epk, et0⟩, hps, ⟨hk, hz⟩, hp, hn⟩
theorem key_tags_spec (x : keygen.Party) (dn : keygen.Done) {d f} (h : IsFinal E d dn f) (p w : Usize) (hp : p.val < 4)
    (hw : w.val < 4) (np : p.val ≠ d.me) (nw : w.val ≠ d.me) : keygen.Party.key_tags x dn p w ⦃ t =>
      tagged t.val = E.tagSet (f.seed p.val) f.kd w.val (f.piece w.val) ∧ t.val.length = 2816 ∧ ∀ y ∈ t.val, Low y.val ⦄ := by
  unfold keygen.Party.key_tags
  step with Nunatak.at_array as ⟨a, ea⟩
  step with Nunatak.at_array as ⟨v, ev⟩
  refine spec_mono (make_key_tags_spec law a dn.kd w v.deref hw
    (by rw [Stateless.deref_val, ev]; exact h.pieces _ hw nw)) fun t ht => ?_
  rwa [ea, h.seeds.1 _ hp np, h.names.1] at ht
/-- The given tags for (P, W) under a pair key that the party holds. -/
theorem gives_one (x : keygen.Party) (dn : keygen.Done) {d f} (h : IsFinal E d dn f) (me p w : Usize) (k) (hm : me.val = d.me)
    (h4 : d.me < 4) (hp : p.val < 4) (hw : w.val < 4) (ek : dn.pair.val[p.val]! = some k) (full : Bool)
    (t : alloc.vec.Vec RustTag) (ht : tagged t.val = E.tagSet (f.seed p.val) f.kd w.val (f.piece w.val) ∧ t.val.length = 2816 ∧
      ∀ y ∈ t.val, Low y.val) : keygen.key.give_one k dn.kd me p w full t.deref ⦃ g =>
        E.gives d f p.val w.val full = some (toGiven g) ∧ (toGiven g).Fits ⦄ := by
  refine spec_mono (give_one_spec law k dn.kd me p w full t.deref (by omega) hp hw (by simpa using ht.2.1)
    (by simpa using ht.2.2)) fun g hg => ⟨?_, hg.2⟩
  rw [Setting.gives, ← h.pairs.1, toKeys_at _ hp, ek, hg.1, Stateless.deref_val, ht.1, h.names.1, hm]; rfl
theorem give_spec (x : keygen.Party) (dn : keygen.Done) {d f} (h : IsFinal E d dn f) (hm : x.me.val = d.me) (h4 : d.me < 4) :
    keygen.Party.give x dn ⦃ g => g.val.map toGiven = ((others d.me d.me).flatMap fun P => (others d.me P).filterMap fun W =>
      E.gives d f P W ((if P < W then (givers P W).1 else (givers P W).2) = d.me)) ∧ GoodGiven g.val ⦄ := by
  have big := usize_big
  let one (P W : ℕ) : List Given := if P ≠ d.me ∧ W ≠ d.me ∧ W ≠ P then
    (E.gives d f P W ((if P < W then (givers P W).1 else (givers P W).2) = d.me)).toList else []
  have small (P W) : (one P W).length ≤ if W ≠ d.me then 1 else 0 := by
    simp only [one]; split_ifs <;> simp_all [Option.length_toList_le]
  have row (P n : ℕ) (hn : n ≤ 4) : ((List.range n).flatMap (one P)).length ≤ 3 := by
    have a := small P 0; have b := small P 1; have c := small P 2; have e := small P 3
    interval_cases n <;> simp only [List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_nil, List.length_append, List.length_nil, List.nil_append] <;> split_ifs at a b c e <;> omega
  unfold keygen.Party.give keygen.Party.give_loop0
  rw [parties_eq]
  refine index_loop _ (fun n (s : keygen.Done × alloc.vec.Vec keygen.wire.Given) => s.1 = dn ∧
    s.2.val.map toGiven = ((List.range n).flatMap fun P => (List.range 4).flatMap (one P)) ∧ s.2.val.length ≤ 3 * n ∧
    ∀ y ∈ s.2.val, (toGiven y).Fits) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro p it it' ⟨dn', o⟩ hp e ⟨rfl, h1, h2, h3⟩
    dsimp only at h h1 h2 h3
    have hp' : p.val < 4 := by simpa using hp
    simp only [keygen.Party.give_loop0.body, e, bind_tc_ok, parties_eq]
    unfold keygen.Party.give_loop0_loop0
    refine spec_bind (Pₘ := fun (s : keygen.Done × alloc.vec.Vec keygen.wire.Given) => s.1 = dn' ∧
      s.2.val.map toGiven = o.val.map toGiven ++ (List.range 4).flatMap (one p.val) ∧ ∀ y ∈ s.2.val, (toGiven y).Fits)
      (index_loop _ (fun n (u : alloc.vec.Vec keygen.wire.Given) =>
        u.val.map toGiven = o.val.map toGiven ++ (List.range n).flatMap (one p.val) ∧ ∀ y ∈ u.val, (toGiven y).Fits)
        _ _ _ _ (by simp) ⟨by simp, h3⟩ ?_ ?_) ?_
    · rintro w it it' u hw e ⟨g1, g2⟩
      have hw' : w.val < 4 := by simpa using hw
      have lu : u.val.length ≤ 15 := by
        have := congrArg List.length g1
        have := row p.val w.val hw'.le
        simp only [List.length_map, List.length_append] at *; omega
      have skip (z : one p.val w.val = []) : (ok (.cont (it', u)) :
          Result (ControlFlow (Span × alloc.vec.Vec keygen.wire.Given) (keygen.Done × alloc.vec.Vec keygen.wire.Given))) ⦃ r =>
          ∃ s', r = .cont (it', s') ∧ s'.val.map toGiven = o.val.map toGiven ++ (List.range (w.val + 1)).flatMap (one p.val) ∧
            ∀ y ∈ s'.val, (toGiven y).Fits ⦄ :=
        (spec_ok _).2 ⟨_, rfl, by rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, z, List.append_nil, g1], g2⟩
      simp only [keygen.Party.give_loop0_loop0.body, e, bind_tc_ok, Stateless.vec_wipe]
      step with Nunatak.at_array as ⟨k, ek⟩
      cases k with
      | none => exact skip (by simp [one, Setting.gives, ← h.pairs.1, toKeys_at _ hp', ← ek])
      | some k =>
        refine key_ite (fun c1 => key_ite (fun c2 => key_ite (fun c3 => ?_) fun c => skip (if_neg (by scalar_tac)))
          fun c => skip (if_neg (by scalar_tac))) fun c => skip (if_neg (by scalar_tac))
        have n1 : p.val ≠ d.me := by scalar_tac
        have n2 : w.val ≠ d.me := by scalar_tac
        have n3 : w.val ≠ p.val := by scalar_tac
        refine spec_bind (key_tags_spec law _ dn' h p w hp' hw' n1 n2) fun t ht => ?_
        step with full_giver_spec p w hp' hw' n3 as ⟨i, ei⟩
        step with gives_one law x dn' h x.me p w k hm h4 hp' hw' ek.symm (decide (i = x.me)) t ht as ⟨g, eg, fg⟩
        step as ⟨u', eu⟩
        refine ⟨_, rfl, ?_, fun y hy => (List.mem_append.1 (eu ▸ hy)).elim (g2 y) fun c => List.mem_singleton.1 c ▸ fg⟩
        have same : decide (i = x.me) = decide ((if p.val < w.val then (givers p.val w.val).1 else (givers p.val w.val).2) = d.me) := by
          rw [← ei, ← hm]; exact decide_eq_decide.2 ⟨fun c => c ▸ rfl, UScalar.eq_of_val_eq⟩
        rw [eu, List.map_append, g1, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        simp only [one, if_pos (⟨n1, n2, n3⟩ : _ ∧ _ ∧ _), ← same, eg]; rfl
    · rintro it it' u e hI
      simp only [keygen.Party.give_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, hI⟩
    · rintro ⟨_, u⟩ ⟨rfl, g1, g2⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, by rw [g1, h1, List.range_succ (n := p.val), List.flatMap_append, List.flatMap_singleton], ?_, g2⟩
      have := congrArg List.length g1
      have := row p.val 4 le_rfl
      simp only [List.length_map, List.length_append] at *; omega
  · rintro it it' ⟨dn', o⟩ e ⟨rfl, h1, h2, h3⟩
    simp only [keygen.Party.give_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_, h2, h3⟩
    rw [others, range_filter_flatMap]
    refine List.flatMap_congr fun P _ => ?_
    by_cases c : P = d.me
    · simp [one, c]
    · rw [if_pos (by simpa using c), others, List.filterMap_eq_flatMap_toList, range_filter_flatMap]
      exact List.flatMap_congr fun W _ => by simp only [one, ne_eq, c, not_false_eq_true, true_and, decide_eq_true_eq]
theorem tags_in_full_spec (x : keygen.Party) (p : Party) (h : Holds E x p) (P W : Usize) (hp : P.val < 4) (hw : W.val < 4) :
    keygen.Party.tags_in_full x P W ⦃ r x' => x' = x ∧ (E.onTags p P.val W.val).2 = p ∧
      Gives r (E.onTags p P.val W.val).1 fun a b => toReply a = b ∧ GoodReply a ⦄ := by
  have hm : x.me.val = p.disk.me := by rw [h.own.1, ← h.disk.1]; rfl
  have h4 : p.disk.me < 4 := by rw [← h.disk.1]; exact h.disk.2.me
  have hf := h.final
  unfold keygen.Party.tags_in_full Setting.onTags
  simp only [core.option.Option.as_ref, bind_tc_ok, Stateless.vec_wipe]
  cases hd : x.done <;> cases hq : p.final <;> rw [hd, hq] at hf
  · exact (spec_ok _).2 ⟨rfl, trivial, rfl⟩
  · exact hf.elim
  · exact hf.elim
  rename_i dn f
  dsimp only
  have order {c : Prop} [Decidable c] {z : Except Abort Reply} (hc : c) : (ok (.Err .Order, x) :
      Result (core.result.Result keygen.wire.Reply Abort × keygen.Party)) ⦃ r x' => x' = x ∧ True ∧
        Gives r (if c then .error .Order else z) fun a b => toReply a = b ∧ GoodReply a ⦄ := by
    rw [if_pos hc]; exact (spec_ok _).2 ⟨rfl, trivial, rfl⟩
  refine key_ite (fun c => order (by scalar_tac)) fun c1 => key_ite (fun c => order (by scalar_tac)) fun c2 =>
    key_ite (fun c => order (by scalar_tac)) fun c3 => ?_
  rw [if_neg (by scalar_tac)]
  step with Nunatak.at_array as ⟨k, ek⟩
  cases k with
  | none =>
    rw [show E.gives p.disk f P.val W.val true = none by simp [Setting.gives, ← hf.pairs.1, toKeys_at _ hp, ← ek]]
    simp [Gives]
  | some k =>
    refine spec_bind (key_tags_spec law x dn hf P W hp hw (by scalar_tac) (by scalar_tac)) fun t ht => ?_
    step with gives_one law x dn hf x.me P W k hm h4 hp hw ek.symm true t ht as ⟨g, eg, fg⟩
    rw [eg]
    exact ⟨rfl, fg⟩

end Refine.StatelessKeygen
