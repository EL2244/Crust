import Common.Hops.Proof.Logged
import Graupel.Adaptive.Quantum.Proof.Strong.SplitBase
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops
/-! # The strong forms under adaptive corruption: from the two goals to the packed list -/
noncomputable section
namespace Graupel.Adaptive.Strong
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (avg Game Gains Sends onSide)
open Graupel.Falls.Mirror (Real first begin host pure_le watch)
open Graupel.Marked.Up (head48 take_head48)
open Graupel.OneMore (pack unpack)
open Graupel.OneMore.Up (boxed Fine either yields_mapM yields_accepts)
open Graupel.Proof.Hops.Core (muOf highOf)
open Graupel.Proof.Sign (Yields yields_recompute)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (g : (z : Query) → z.Ans)
namespace Split
theorem ora {δ : Type} (y) : Yields (fixed g : Prog _ _ δ → _) (ask y) (hashOf g y) := fun _ => rfl
theorem sure {a : Prop} {i : Decidable a} (h : a) : 1 ≤ PMF.pure (@decide a i) true :=
  ((congrArg (PMF.pure · true) (decide_eq_true h)).trans (PMF.pure_apply_self _)).ge
theorem lost {a : Prop} {i : Decidable a} {x : ℝ≥0∞} (h : a → 1 ≤ x) : PMF.pure (@decide a i) true ≤ x := by
  by_cases u : a
  · exact (PMF.coe_le_one ..).trans (h u)
  · rw [decide_eq_false u]; exact le_of_eq_of_le (PMF.pure_apply_of_ne _ _ (by decide)) zero_le
theorem sum_le {p p' p'' : Prog Query Query.Ans Bool} (h : ∀ g, fixed g p true ≤ fixed g p' true + fixed g p'' true) :
    (lazy Query.law p (fun _ => none) true).toReal ≤
      (lazy Query.law p' (fun _ => none) true).toReal + (lazy Query.law p'' (fun _ => none) true).toReal := by
  rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  exact (lazy_le Query.law _ _ _ 1 0 fun g => by rw [one_mul, add_zero]; exact h g).trans_eq (by rw [one_mul, add_zero])

/-! ## Lists -/
def spot (pk : PK) (m : Bytes) (s : Sig) : Bytes := muOf (hashOf g) pk m ++ w1Encode (highOf (hashOf g) pk s)
def sieve (pk : PK) (m : Bytes) (L : List Sig) : List Sig := (L.filter fun s => decide (Fine (hashOf g) pk m s)).dedup
variable {F T N g} in
/-- Distinct valid signatures, one at a point that was not picked or two at one point. Two of them have one commitment and
solve MSIS, or the packed list holds a point that was not picked. -/
theorem packed {k o m l} {w : Log (scheme F T N)} (fine : ∀ x ∈ l, Fine (hashOf g) w.pub.pk m x) (nd : l.Nodup)
    (prot : (model F T N).Protects w true o) (win : (∃ s ∈ l, spot g w.pub.pk m s ∉ pickedVal F T N g w k o m) ∨
      ¬ (l.map (spot g w.pub.pk m)).Nodup) : let x := OneMore.Up.marks (hashOf g) w.pub.pk m l
    Beyond F T N g w k (boxed (o, m, l) x) ∨ OneMore.Up.Solves w.pub.A (OneMore.Up.gap x) := by
  refine (either (pk := w.pub.pk) (a := (o, m, l)) fine nd).imp_left fun e => ⟨prot, ?_⟩
  have some : l ≠ [] := by rintro rfl; simp at win
  simp only [boxed] at e ⊢
  split_ifs at e ⊢ with c
  swap; · exact (some (List.eq_nil_of_length_eq_zero (e.symm.trans (by simp [unpack])))).elim
  obtain ⟨x, hx, new⟩ := win.resolve_right (not_not.2 (by
    have := c.2
    simp only [OneMore.Up.marks, List.map_map] at this
    exact (List.nodup_map_iff_inj_on nd).2 fun a ha b hb e => (List.nodup_map_iff_inj_on nd).1 this a ha b hb
      (Games.encodings.2.1 (List.append_cancel_left e))))
  refine ⟨(highOf (hashOf g) w.pub.pk x, x), ?_, new⟩
  rw [OneMore.unpacks _ fun e he => ?_]
  · exact List.mem_map.2 ⟨_, List.mem_map_of_mem hx, rfl⟩
  · obtain ⟨_, he', rfl⟩ := List.mem_map.1 he
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he'
    exact (congrArg List.length (fine y hy).1.2).trans (length_take48 _)
/-- What the goal by points means at the table g. -/
def Off (l : List Mark) (a : Many) (w : Log (scheme F T N)) : Prop := let ok := Fine (hashOf g) a.1.key a.2.1
  (model F T N).Protects w true a.1 ∧ ((∃ s ∈ a.2.2, ok s ∧ spot g a.1.key a.2.1 s ∉ pickedVal F T N g w l a.1 a.2.1) ∨
    ∃ s ∈ a.2.2, ∃ s' ∈ a.2.2, ok s ∧ ok s' ∧ s ≠ s' ∧ spot g a.1.key a.2.1 s = spot g a.1.key a.2.1 s')
theorem fixed_point (l a) (c : Config (scheme F T N)) : fixed g (pointGoal F T N l a c) = .pure (Off F T N g l a c.log) := by
  refine (yields_mapM (w := fun s => (s, Fine (hashOf g) a.1.key a.2.1 s, spot g a.1.key a.2.1 s))
    (f := fun s => accepts ask 55 a.1.key a.2.1 s >>= fun ok => recompute ask a.1.key a.2.1 s >>= fun r => pure (s, ok, r.1 ++ w1Encode r.2.1))
    (fun s => (yields_accepts (ora g) _ _ s).bind ((yields_recompute (ora g) a.1.key a.2.1 s).bind
      (f := fun r => pure (s, Fine (hashOf g) a.1.key a.2.1 s, r.1 ++ w1Encode r.2.1)) (.pure _))) _ _).trans ((fixed_bind ..).trans
      ((congrArg (PMF.bind · _) (fixed_picked ..)).trans ((PMF.pure_bind ..).trans (congrArg PMF.pure ?_))))
  simp only [Off, List.mem_map, exists_exists_and_eq_and]
theorem fixed_sifted (n) (A : Plays F T N Many) (i s) : fixed g (((sifting F T N n).run A i).serve (answer F T N) s) =
    (fixed g ((A i).serve (answer F T N) s)).map fun r => ((r.1.1, r.1.2.1, sieve g i.1.pk r.1.2.1 (r.1.2.2.take n)), r.2) := by
  refine fixed_ending F T N g _ (fun pk (a : Many) => ((a.1, a.2.1, sieve g pk a.2.1 (a.2.2.take n)) : Many)) (fun _ _ pk a u => ?_) A i s
  convert (yields_mapM (fun s => (yields_accepts u pk a.2.1 s).map (·, s)) (a.2.2.take n)).map
    fun m => ((a.1, a.2.1, ((m.filter fun e => decide e.1).map (·.2)).dedup) : Many) using 1
  simp only [sieve, List.filter_map, List.map_map, comp_def, List.map_id']
theorem points_le (A : Plays F T N Many) (k : ℕ) (short : ∀ x, Leaves (·.2.2.length ≤ k) (A x)) :
    forgePoints F T N A ≤ World.rom.msis65 ((msis F T N k).run A) + beyond F T N ((sorted F T N k).run A) := by
  have e : (msis F T N k).run A = (toMsis F T N k).run ((sifting F T N k).run A) := composes ..
  have e' : (sorted F T N k).run A = (packing F T N k).run ((sifting F T N k).run A) := composes ..
  rw [e, e', forgePoints, beyond, success_eq, success_eq, msis_eq]
  refine sum_le fun g => ?_
  rw [fixed_play, fixed_play, fixed_solver, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  rw [fixed_packed, fixed_sifted, avg_map, avg_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨len, kept, -⟩ := run_facts F T N g (short _) ρ d hd r hr
  obtain ⟨⟨o, m, l⟩, c, k'⟩ := r
  have pub : c.log.pub = d.1 := kept.1
  simp only [comp_apply, fixed_beyond, fixed_map, fixed_point, PMF.pure_map, List.take_of_length_le len]
  refine lost fun ⟨prot, win⟩ => ?_
  have key : o.key = d.1.pk := kept.origin F T N prot
  have mem {s} : s ∈ sieve g d.1.pk m l ↔ s ∈ l ∧ Fine (hashOf g) d.1.pk m s := by
    rw [sieve, List.mem_dedup, List.mem_filter, decide_eq_true_iff]
  have nd : (sieve g d.1.pk m l).Nodup := List.nodup_dedup _
  have short' : (sieve g d.1.pk m l).length ≤ k := (List.dedup_sublist _).length_le.trans ((List.length_filter_le ..).trans len)
  dsimp only at win
  rw [key, ← pub] at win
  rw [List.take_of_length_le short', ← (dealt_facts F T N g ρ d hd).1, ← pub] at *
  refine (packed (k := k') (fun _ u => (mem.1 u).2) nd prot (win.imp (.imp fun _ v => ⟨mem.2 ⟨v.1, v.2.1⟩, v.2.2⟩)
    fun ⟨s, u, s', u', a, b, ne, e⟩ v => ne ((List.nodup_map_iff_inj_on nd).1 v s (mem.2 ⟨u, a⟩) s' (mem.2 ⟨u', b⟩) e))).elim
    (fun e => le_add_left (sure e)) fun e => le_add_right (sure e)

/-! ## A signature and a second one -/
section
variable (y : Forgery types × Sig) (c : Config (scheme F T N))
/-- The first signature is valid under a protected key. -/
def First : Prop := Fine (hashOf g) y.1.origin.key y.1.msg y.1.sig ∧ (model F T N).Protects c.log true y.1.origin
/-- The second is valid, differs and has the same hash. -/
def Second : Prop := Fine (hashOf g) y.1.origin.key y.1.msg y.2 ∧ y.2.ct = y.1.sig.ct ∧ y.2 ≠ y.1.sig
theorem fixed_two (P : Prop → Prop → Prop) : fixed g ((fun b : Prop => decide b) <$> ((model F T N).valid c.log 4 y.1 >>= fun ok =>
    accepts ask 55 y.1.origin.key y.1.msg y.2 >>= fun ok' => pure (P ok ok'))) =
    .pure (decide (P (First F T N g y c) (Fine (hashOf g) y.1.origin.key y.1.msg y.2))) :=
  ((((yields_accepts (δ := Bool) (ora g) y.1.origin.key y.1.msg y.1.sig).bind
    (f := fun a => pure (a ∧ (model F T N).Protects c.log true y.1.origin)) (.pure _)).bind
    (f := fun a => accepts ask 55 y.1.origin.key y.1.msg y.2 >>= fun b => pure (P a b))
    ((yields_accepts (ora g) _ _ _).bind (.pure _))).map fun b : Prop => decide b).fixed
/-- Two different valid signatures with one hash. -/
def twice : Prog Query Query.Ans Bool := (fun b : Prop => decide b) <$> ((model F T N).valid c.log 4 y.1 >>= fun ok =>
  accepts ask 55 y.1.origin.key y.1.msg y.2 >>= fun ok' => pure (ok ∧ ok' ∧ y.2.ct = y.1.sig.ct ∧ y.2 ≠ y.1.sig))
/-- The two points differ, and their answers begin with the same 48 bytes. -/
def clashing : Prog Query Query.Ans Bool :=
  recompute ask y.1.origin.key y.1.msg y.1.sig >>= fun a => recompute ask y.1.origin.key y.1.msg y.2 >>= fun b =>
    ask (a.1 ++ w1Encode a.2.1) >>= fun o => ask (b.1 ++ w1Encode b.2.1) >>= fun o' =>
      pure (decide (a.1 ++ w1Encode a.2.1 ≠ b.1 ++ w1Encode b.2.1 ∧ take 48 o = take 48 o'))
theorem fixed_clashing : let z := spot g y.1.origin.key y.1.msg
    fixed g (clashing y) = .pure (decide (z y.1.sig ≠ z y.2 ∧ take 48 (hashOf g (z y.1.sig)) = take 48 (hashOf g (z y.2)))) :=
  (yields_recompute (ora g) _ _ _ _).trans ((yields_recompute (ora g) _ _ _ _).trans ((ora g _ _).trans (ora g _ _)))
end
variable (A : Plays F T N (Forgery types × Sig))
theorem fixed_listed (f : Forgery types × Sig → Many) (i s) :
    fixed g (((ending F T N fun _ _ y => pure (f y)).run A i).serve (answer F T N) s) =
      (fixed g ((A i).serve (answer F T N) s)).map fun r => (f r.1, r.2) :=
  fixed_ending F T N g _ (fun _ => f) (fun _ _ _ _ _ => .pure _) A i s
theorem hashes_le : forgeHashes F T N A ≤ beyond F T N ((alone F T N).run A) +
    (lazy Query.law (play (first F T N (·, [])) (answer F T N) (fun y s => twice F T N y s.1) A) (fun _ => none) true).toReal := by
  have e : (alone F T N).run A = (packing F T N 1).run ((single F T N).run A) := composes ..
  rw [e, forgeHashes, beyond, success_eq, success_eq]
  refine sum_le fun g => ?_
  rw [fixed_play, fixed_play, fixed_play, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  rw [fixed_packed, single, fixed_listed, avg_map, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨-, kept, whole⟩ := run_facts F T N g (leaves_true _) ρ d hd r hr
  obtain ⟨y, c, k⟩ := r
  have pub : c.log.pub = d.1 := kept.1
  refine (congrArg (· true) (fixed_two F T N g y c fun ok ok' => ok ∧ (¬ Excused F T N c.log k y.1.origin y.1.msg y.1.sig.ct ∨
    ok' ∧ y.2.ct = y.1.sig.ct ∧ y.2 ≠ y.1.sig))).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· true + · true) (decide_beyond ..)
      (fixed_two F T N g y c fun ok ok' => ok ∧ ok' ∧ y.2.ct = y.1.sig.ct ∧ y.2 ≠ y.1.sig)).symm)
  refine lost fun ⟨⟨ok, prot⟩, win⟩ => win.elim (fun new => le_add_right (sure ?_)) fun two => le_add_left (sure ⟨⟨ok, prot⟩, two⟩)
  rw [kept.origin F T N prot] at ok
  refine ⟨prot, (highOf (hashOf g) d.1.pk y.1.sig, y.1.sig), ?_, fun u => new ?_⟩
  swap
  · rw [pub] at u
    exact ok.1.2.symm ▸ excused_of whole u
  show _ ∈ unpack (ite _ (pack [(highOf (hashOf g) d.1.pk y.1.sig, y.1.sig)]) _)
  rw [if_pos ⟨fun e he => by obtain rfl := List.mem_singleton.1 he; exact ok, List.nodup_singleton _⟩, OneMore.unpacks _ fun e he => by
    obtain rfl := List.mem_singleton.1 he; exact (congrArg List.length ok.1.2).trans (length_take48 _)]
  exact List.mem_singleton_self _
theorem twice_le : (lazy Query.law (play (first F T N (·, [])) (answer F T N) (fun y s => twice F T N y s.1) A) (fun _ => none) true).toReal ≤
    World.rom.msis65 ((msisBoth F T N).run A) +
      (lazy Query.law (play (first F T N (·, [])) (answer F T N) (fun y _ => clashing y) A) (fun _ => none) true).toReal := by
  have e : (msisBoth F T N).run A = (toMsis F T N 2).run ((both F T N).run A) := composes ..
  rw [e, msis_eq]
  refine sum_le fun g => ?_
  rw [fixed_play, fixed_play, fixed_solver, ← Hyb.avg_add]
  refine avg_le_avg fun ρ _ => ?_
  rw [← Hyb.avg_add]
  refine avg_le_avg fun d hd => ?_
  rw [both, fixed_listed, avg_map, ← Hyb.avg_add]
  refine avg_le_avg fun r hr => ?_
  obtain ⟨-, kept, -⟩ := run_facts F T N g (leaves_true _) ρ d hd r hr
  obtain ⟨⟨⟨o, m, x⟩, x'⟩, c, k⟩ := r
  refine (congrArg (· true) (fixed_two F T N g (⟨o, m, x⟩, x') c fun ok ok' => ok ∧ ok' ∧ x'.ct = x.ct ∧ x' ≠ x)).trans_le
    (le_of_le_of_eq ?_ (congrArg (_ + · true) (fixed_clashing g (⟨o, m, x⟩, x'))).symm)
  refine lost fun ⟨⟨ok, prot⟩, ok', ct, ne⟩ => ?_
  have key : o.key = d.1.pk := kept.origin F T N prot
  dsimp only at ok ok'
  by_cases same : highOf (hashOf g) o.key x = highOf (hashOf g) o.key x'
  · refine le_add_right (sure ?_)
    dsimp only [comp_apply]
    rw [show c.log.pub = d.1 from kept.1, ← (dealt_facts F T N g ρ d hd).1]
    rw [key] at ok ok' same
    refine (either (v := hashOf g) (pk := d.1.pk) (a := (o, m, [x, x'])) (by simp [ok, ok']) (by simp [ne.symm])).resolve_left fun e => ?_
    simp [boxed, OneMore.Up.marks, same, unpack] at e
  · exact le_add_left (sure ⟨fun e => same (Games.encodings.2.1 (List.append_cancel_left e)), ok.1.2.symm.trans (ct.symm.trans ok'.1.2)⟩)
/-- The game that is won by such points, and the first 48 bytes of the hash. -/
abbrev clash : Game (Given E) (Moves F T N) (Forgery types × Sig) :=
  .on Query.law (first F T N (begin F T N)) (host F T N) fun y _ => clashing y
def heads : (z : Query) → z.Ans → (Fin 48 → Fin 256) | .inl (.H _), v => head48 v | _, _ => 0
theorem clash_ge : (lazy Query.law (play (first F T N (·, [])) (answer F T N) (fun y _ => clashing y) A) (fun _ => none) true).toReal ≤
    (clash F T N).chance A := by
  unfold clash
  rw [chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (Text.lazy_of_fixed _ fun g => ?_)
  refine Out.play_le g (fun (s : Config (scheme F T N) × List Mark) (t : Real F T N) => s.1 = t.g)
    (Falls.Mirror.first_le F T N (·, []) (begin F T N) g _ fun _ => rfl) (fun x s t G G' e le => ?_) (fun _ _ _ _ => ?_) A
  swap; · exact le_rfl
  obtain ⟨_, k⟩ := s
  obtain rfl := e
  rw [answer, fixed_map, avg_map]
  exact Falls.Mirror.host_avg F T N g x t _ _ fun r u _ => le _ _ _ rfl
theorem spread : Spread (clash F T N) watch heads (1 / 2 ^ 384) := fun z z' y' h _ _ => by
  rcases z with ((y | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _) <;> try cases h
  have law : (unif Out).map head48 = unif (Fin 48 → Fin 256) := (Text.map_first' (n := 48) (by decide)).trans Text.unif_pi.symm
  show (unif Out).toOuterMeasure (head48 ⁻¹' {heads z' y'}) ≤ _
  rw [← PMF.toOuterMeasure_map_apply, law, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem steps : (clash F T N).Steps Move.isOracle (onSide watch) (fun _ => True) (2 ^ 15) := by
  refine Proof.Up.steps_of (fun _ => Falls.Mirror.calls_lower (Law.calls_mono (Falls.Mirror.first_calls F T N) (Nat.zero_le _)))
    (fun x s hx => Falls.Mirror.calls_lower (Law.calls_mono (Falls.Mirror.host_calls F T N x s hx).1 (by decide)))
    fun y s => Falls.Mirror.calls_lower ?_
  have again (x) : Law.Calls watch (recompute ask y.1.origin.key y.1.msg x) 3 :=
    calls_add (n := 2) (m := 1) (calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (m := 0) (calls_one _) fun _ =>
      calls_pure _) fun _ => calls_add (m := 0) (calls_one _) fun _ => calls_pure _
  exact calls_le (again _) (fun _ => calls_add (again _) fun _ => calls_add (calls_one _) fun _ => calls_add (m := 0)
    (calls_one _) fun _ => calls_pure _) (by decide)
set_option exponentiation.threshold 600 in
theorem clash_rare {M : ℕ} (b : Sends Move.isOracle A M) {v : Gains} (gains : v.Bounds Move.isOracle A) :
    (clash F T N).chance A ≤ v.collide 1 (2 ^ 15 * (M + 2)) (1 / 2 ^ 384) := by
  refine collide_le _ _ _ A watch Move.isOracle _ heads (fun _ _ => True) (leaves_true _) (fun _ _ _ _ _ => leaves_true _)
    (fun _ _ _ _ _ => leaves_true _) (fun y _ L _ => ?_) v 1 _ _ (by positivity) ?_ gains (spread F T N)
    ((owns _ _ _ _ _ _ _ _ (clash F T N) Move.isOracle (onSide watch) A M b).1 _ _ (steps F T N))
  · intro _ _ _ _ _ _ o o' u apart
    obtain ⟨ne, e⟩ := of_decide_eq_true u
    exact ne (Oracle.H.inj (Sum.inl.inj (apart ⟨_, o⟩ (.tail _ (.head _)) ⟨_, o'⟩ (.head _)
      (List.ofFn_injective ((take_head48 _).symm.trans (e.trans (take_head48 _)))))))
  · rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
end Split
theorem splitHashes : SplitHashes := fun _ F T N A _ _ _ _ b _ gains => (Split.hashes_le F T N A).trans ((add_le_add_right
  ((Split.twice_le F T N A).trans (add_le_add_right ((Split.clash_ge F T N A).trans (Split.clash_rare F T N A b gains)) _)) _).trans_eq
    (add_comm ..))
theorem splitPoints : SplitPoints := fun _ F T N A _ _ _ _ _ => Split.points_le F T N A
end Graupel.Adaptive.Strong
