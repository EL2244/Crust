import Graupel.Resets.Proof.MirrorInv
/-! # Graupel under copies: the answers below the layer front, at fixed tables -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law)
open Graupel.Falls.Mirror (eval_ite)
open Graupel.Resets.Wide (Memory Step At Live Content Fixed Seeds Handle Held handle plain table)
variable {E : Evaluator}

/-- The xor of two disjoint families of keys is the xor of their union. -/
theorem fold_split (p q : Party → Prop) [DecidablePred p] [DecidablePred q] {r : Party → Prop} [DecidablePred r] (f g v : Party → Key)
    (hr : ∀ k, r k ↔ p k ∨ q k) (apart : ∀ k, p k → ¬ q k) (hf : ∀ k, p k → v k = f k) (hg : ∀ k, q k → v k = g k) :
    ∀ (l : List Party) (a b : Key), (l.filterMap fun k => if r k then some (v k) else none).foldl xor (xor a b) =
      xor ((l.filterMap fun k => if p k then some (f k) else none).foldl xor a) ((l.filterMap fun k => if q k then some (g k) else none).foldl xor b)
  | [], _, _ => rfl
  | k :: l, a, b => by
    have ih := fold_split p q f g v hr apart hf hg l
    by_cases c : p k
    · simp only [List.filterMap_cons, if_pos c, if_neg (apart k c), if_pos ((hr k).2 (.inl c)), List.foldl_cons, hf k c, ← ih]
      rw [Gate.xor_assoc, Gate.xor_comm b, ← Gate.xor_assoc]
    · by_cases d : q k
      · simp only [List.filterMap_cons, if_neg c, if_pos d, if_pos ((hr k).2 (.inr d)), List.foldl_cons, hg k d, ← ih]
        rw [Gate.xor_assoc]
      · simp only [List.filterMap_cons, if_neg c, if_neg d, if_neg (mt (hr k).1 (not_or.2 ⟨c, d⟩)), ih]
theorem xor_nil (a : Key) : xor 0 a = a := funext fun i => Fin.ext (by rw [xor, Gate.xor_val]; exact Nat.zero_xor _)

namespace Scene
variable (G : Scene E) (m : Memory E)
theorem ask_step (x : Wide.Call E) : Step G.P m (G.ask x m).2 := by
  have all {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {q : α → Prop} {p : Prog Z V α} (h : Leaves q p) : q (eval g p) := by
    induction p with
    | ret a => exact h
    | draw d k ih => exact ih _ (h _)
    | ask z k ih => exact ih _ (h _)
  exact all _ (Wide.serve_step G.P _ x m ())
theorem eval_tests (stem L o) (s : Unit) : ∀ l : List Party, eval G.D.low ((plain G.P G.κ).tests stem L o l s) =
    (fun k => if k ∈ l then G.D.passes (stem k) ((L k).getD 0) ((o k).getD 0) else none, ())
  | [] => by simp [Wide.Code.tests]
  | k :: l => by
    have e : eval G.D.low ((plain G.P G.κ).test (stem k) ((L k).getD 0) ((o k).getD 0) s) =
      (G.D.passes (stem k) ((L k).getD 0) ((o k).getD 0), ()) := rfl
    simp only [Wide.Code.tests, eval_bind, eval_map, e, eval_tests stem L o () l]
    refine Prod.ext (funext fun j => ?_) rfl
    by_cases h : j = k
    · subst h; simp
    · simp [h]

/-! ## The answers, request by request -/
theorem ask_ora (z : Oracle) : G.ask (.ora z) m = (G.D.oracle z, m) := by cases z <;> rfl
theorem ask_coin (x : Start) : G.ask (.coin x) m = if x.party ∈ G.P.honest x.task.signers ∧ G.P.n ≤ #x.task.signers then
      match m.slot x, handle none m.starts with
      | some y, _ => (some y.c, m)
      | none, some (_ : Handle) => if ∃ t ∈ m.tasks, t ≠ x.task ∧ G.P.tid t = G.P.tid x.task then (none, m.spoil) else
          (some (G.commit x), { m with
            starts := m.starts + 1, slot := update m.slot x (some ⟨m.starts, G.commit x⟩), tasks := x.task :: m.tasks })
      | none, none => (none, m.spoil)
    else (none, m) := by
  simp only [ask, Wide.Code.serve]; split_ifs
  · split <;> simp only [*] <;> rfl
  · split <;> simp only [*] <;> rfl
  · rfl
theorem ask_reveal {x : Start} (L) {y} {h : Handle} (e : m.slot x = some y) (q : handle none y.no = some h) :
    G.ask (.reveal x L) m = if On (· ∈ x.task.signers) L ∧ L x.party = some y.c then
      if (m.kept (x, L)).isSome then (m.opener h, m)
      else if ¬ m.next + x.task.extra < caps.blocks then (none, m.spoil)
      else if m.opened h then (m.opener h, m.keep x L)
      else (some (G.opC x), { (m.keep x L).opens h (G.opC x) with listed := (x.task, L) :: m.listed })
    else (none, m) := by
  simp only [ask, Wide.Code.serve, e, q, Option.bind_eq_bind, Option.bind_some, Option.pure_def, eval_ite, eval_bind, eval_tests, eval_pure]
  split_ifs <;> rfl
theorem ask_toss {x : Start} {L} (o) {y} (e : m.kept (x, L) = some y) : G.ask (.toss x L o) m =
    (G.tossed x.task L o).elim (none, m) fun B => if m.Twice G.P x y B then (none, m.spoil) else (some B, m.toss x y B) := by
  simp only [ask, Wide.Code.serve, e, eval_bind, eval_tests, Finset.mem_sort, eval_ite, eval_pure, tossed]
  have e (k) (hk : k ∈ x.task.signers) : (if k ∈ x.task.signers then
      G.D.passes (.coin (G.P.tid x.task) k) ((L k).getD 0) ((o k).getD 0) else none) =
    G.D.passes (.coin (G.P.tid x.task) k) ((L k).getD 0) ((o k).getD 0) := if_pos hk
  rw [if_congr (forall₂_congr fun k hk => by rw [e k hk]) rfl rfl]
  by_cases c : ∀ k ∈ x.task.signers, (G.D.passes (.coin (G.P.tid x.task) k) ((L k).getD 0) ((o k).getD 0)).isSome
  · rw [if_pos c, if_pos c, List.map_congr_left fun k hk => by rw [e k ((Finset.mem_sort _).1 hk)]]
    exact apply_ite (fun r : Option (Fixed E) × Memory E × Unit => (r.1, r.2.1)) ..
  · rw [if_neg c, if_neg c]; rfl
theorem ask_fix_old {j B a f} (e : m.fixed (j, B, a) = some f) : G.ask (.fix j B a) m = (some f.2, m) := by
  simp only [ask, Wide.Code.serve, e]; rfl
theorem ask_fix {j B} {a : Attempt} {b block} {h : Handle} (n : m.fixed (j, B, a) = none) (e : m.bound (j, B) = some b)
    (k : B.blocks[a.val / 7]? = some block) (q : handle (some a.position) (b.2 + a / 7) = some h) :
    G.ask (.fix j B a) m = (some (G.fixes ⟨j, b.1, B, a, block⟩),
      { m with fixed := update m.fixed (j, B, a) (some (block, G.fixes ⟨j, b.1, B, a, block⟩)) }) := by
  simp only [ask, Wide.Code.serve, n, e, k, q, Option.bind_eq_bind, Option.bind_some, Option.pure_def, eval_map]
  simp only [plain, eval_bind, eval_pure]; rfl
theorem ask_ask (j B x I msg) : G.ask (.ask j B x I msg) m = let W : Content E := ⟨B, x, I, G.D.mu G.P.T.pk msg⟩
    if I.Nonempty ∧ ∀ a ∈ I, On (· ∈ B.t.signers) (x a).2 ∧ ∃ u ∈ m.at' j B a, (x a).2 j = some u.2.2 then
      if ∃ W' ∈ m.views, W' ≠ W ∧ W'.view G.P = W.view G.P then (none, m.spoil) else (some W.μ, { m with
        asked := update m.asked (j, W) (some ((m.asked (j, W)).getD msg)), views := W :: m.views })
    else (none, m) := by
  have e : eval G.D.low (digest (Up.hashing (plain G.P G.κ).up) G.P.T.pk msg) = G.D.mu G.P.T.pk msg := rfl
  simp only [ask, Wide.Code.serve, eval_ite, eval_map, eval_pure, e]
  split_ifs <;> rfl
theorem ask_settle (W : Content E) (a) : G.ask (.settle W a) m = ((), let H := G.P.honest W.t.signers
    if a ∈ W.I ∧ H.Nonempty ∧ (∀ k ∈ H, (m.asked (k, W)).isSome) ∧ m.settled (W.toFixed, a) ≠ some W then
      if m.settled (W.toFixed, a) = none ∧ W.toFixed ∈ m.born ∧ m.count < caps.tries ∧ ¬ m.Clashes G.P (.w W.toFixed a) then { m with
        settled := update m.settled (W.toFixed, a) (some W), count := m.count + 1
        book := m.book.all (Falls.Wide.Input.name G.P) G.P.among (.w W.toFixed a), mus := W.μ :: m.mus }
      else m.spoil
    else m) := by
  simp only [ask, Wide.Code.serve, eval_ite, eval_map, eval_pure]
  split_ifs <;> rfl
theorem ask_unseal {j} {W : Content E} {a u h c} (e : m.at' j W.toFixed a = some (u, h, c)) : G.ask (.unseal j W a) m = ((),
    if ¬ m.opened h ∧ m.settled (W.toFixed, a) = some W then m.opens h ((m.opener h).getD (G.opW u.j u.s (u.B.rid G.P) u.a)) else m) := by
  simp only [ask, Wide.Code.serve, e, eval_ite, eval_bind, eval_map, eval_pure]
  split_ifs
  · cases m.opener h <;> rfl
  · rfl
theorem ask_emit_old {j W y} (e : m.sent (j, W) = some y) : G.ask (.emit j W) m = (some y, m) := by
  simp only [ask, Wide.Code.serve, e]; rfl
theorem ask_steer_old {z p} (e : m.steered z = some p) : G.ask (.steer z) m = (some p, m) := by
  simp only [ask, Wide.Code.serve, e]; rfl
theorem ask_steer {z : Wide.Spot E} {u h c} (n : m.steered z = none) (e : m.at' z.j z.W.toFixed z.a = some (u, h, c))
    (g : (m.sent (z.j, z.W)).isSome ∧ z.a ∈ z.W.I) {r} (hr : (m.opener h).getD (G.opW u.j u.s (u.B.rid G.P) u.a) = r) :
    ∃ m', (m' = m ∧ G.steered z r = none ∨ m' = { m with opener := update m.opener h (some r) }) ∧ G.ask (.steer z) m =
      (G.steered z r, (G.steered z r).elim m' fun p => { m' with steered := update m.steered z (some p) }) := by
  have t (k) (hk : k ∈ z.W.t.signers) : (if k ∈ z.W.t.signers then
      G.D.passes (.w (z.W.rid G.P) z.a k) (((z.W.x z.a).2 k).getD 0) ((z.o z.a k).getD 0) else none) =
    G.D.passes (.w (z.W.rid G.P) z.a k) (((z.W.x z.a).2 k).getD 0) ((z.o z.a k).getD 0) := if_pos hk
  simp only [ask, Wide.Code.serve, n, e, if_pos g, eval_bind, eval_tests, Finset.mem_sort, eval_ite, eval_pure, steered, eval_map]
  rw [if_congr (forall₂_congr fun k hk => by rw [t k hk]) rfl rfl]
  have o' : eval G.D.low ((m.opener h).elim ((plain G.P G.κ).unseal h u ()) fun r => pure (r, ())) = (r, ()) := by
    rw [← hr]; cases m.opener h <;> rfl
  by_cases all : ∀ k ∈ z.W.t.signers, (G.D.passes (.w (z.W.rid G.P) z.a k) (((z.W.x z.a).2 k).getD 0) ((z.o z.a k).getD 0)).isSome
  · refine ⟨_, .inr rfl, ?_⟩
    rw [if_pos all, o']
    by_cases q : z.o z.a z.j = some r
    · rw [if_pos q, if_pos ⟨all, q⟩, sum_congr rfl fun k hk => by rw [t k hk]]; rfl
    · rw [if_neg q, if_neg fun v => q v.2]; rfl
  · exact ⟨_, .inl ⟨rfl, if_neg fun v => all v.1⟩, by rw [if_neg all, if_neg fun v => all v.1]; rfl⟩
theorem ask_tell_old {z v} (e : m.told z = some v) : G.ask (.tell z) m = (some v, m) := by
  simp only [ask, Wide.Code.serve, e]; rfl
theorem ask_tell {z y} (n : m.told z = none) (e : m.live z = some y) : G.ask (.tell z) m =
    if m.Bars G.P (y.onValue G.P) z.j then (none, m.spoil)
    else (some (G.told y), { m.send G.P (y.onValue G.P) z.j with told := update m.told z (some (G.told y)) }) := by
  have v : eval G.D.low ((plain G.P G.κ).tell m y ()) = (G.told y, ()) := eval_map ..
  simp only [ask, Wide.Code.serve, n, e, eval_ite, eval_map, eval_pure, v]
  split_ifs <;> rfl
theorem ask_close_old {z v' v} (e : m.closed (z, v') = some v) : G.ask (.close z v') m = (some v, m) := by
  simp only [ask, Wide.Code.serve, e]; rfl
theorem ask_close {z : Wide.Spot E} {v' y l'} (n : m.closed (z, v') = none) (e : m.live z = some y) (l : v' z.a = some l')
    (t : (m.told z).isSome) : G.ask (.close z v') m =
    if m.Bars G.P (y.onResponse G.P v') z.j ∨ m.Bars G.P (y.onLock G.P v' l') z.j then (none, m.spoil) else
      let m' := { (m.send G.P (y.onResponse G.P v') z.j).send G.P (y.onLock G.P v' l') z.j with
        closed := update m.closed (z, v') (some (G.closed y v' l')) }
      (some (G.closed y v' l'), if m.Last G.P (y.onLock G.P v' l') z.j then (plain G.P G.κ).note G.P m' z l' else m') := by
  have v : eval G.D.low ((plain G.P G.κ).close m y v' l' ()) = (G.closed y v' l', ()) := eval_map ..
  simp only [ask, Wide.Code.serve, n, e, l, if_pos t, eval_ite, eval_map, eval_pure, v]
  split_ifs <;> rfl

/-! ## The message of step W1 -/
theorem kappa_eq {j : Party} (d : Digest) (S : Finset Party) (c : j ∉ G.C) : G.kappa d S j = xor
    (((List.finRange 128).filterMap fun k => if k ∈ (G.P.honest S).erase j then some (G.D.value (Gate.edgeOf d j k)) else none).foldl xor 0)
    (G.P.shift d S j) := by
  refine (congrArg (List.foldl xor · _) (xor_nil 0).symm).trans (fold_split _ _ _ _ _ (fun k => ?_) (fun k u v => ?_) (fun k u => ?_)
    (fun k u => ?_) _ 0 0)
  · simp only [Wide.Setting.honest, mem_erase, mem_sdiff, mem_inter]
    by_cases q : k ∈ G.C
    · exact ⟨fun u => .inr ⟨u.2, q⟩, fun u => u.elim (fun v => absurd q v.2.2) fun v => ⟨fun e => c (e ▸ q), v.1⟩⟩
    · exact ⟨fun u => .inl ⟨u.1, u.2, q⟩, fun u => u.elim (fun v => ⟨v.1, v.2.1⟩) fun v => absurd v.2 q⟩
  · exact (mem_sdiff.1 (mem_of_mem_erase u)).2 (mem_inter.1 v).2
  · exact if_neg (not_or.2 ⟨c, (mem_sdiff.1 (mem_of_mem_erase u)).2⟩)
  · exact if_pos (.inr (mem_inter.1 u).2)
theorem values_eq {j : Party} (d : Digest) (S : Finset Party) (c : j ∉ G.C) (k : Party) :
    (if k ∈ S ∩ G.C then some (G.P.value d k j) else if k ∈ (G.P.honest S).erase j then some (G.D.value (Gate.edgeOf d k j)) else none) =
      if k ∈ S.erase j then some (G.value d k j) else none := by
  by_cases q : k ∈ G.C
  · have n : k ≠ j := fun e => c (e ▸ q)
    simp [Wide.Setting.honest, value, q, n]
  · simp [Wide.Setting.honest, value, q, c]
theorem eval_emit (j s) (W : Content E) : eval G.D.low ((plain G.P G.κ).emit j s W ()) = let d := W.view G.P
    ((fun a => if a ∈ W.I then some (xor (G.opW j s (W.rid G.P) a) (G.D.mask (d, j, xor (((List.finRange 128).filterMap fun k =>
      if k ∈ (G.P.honest W.t.signers).erase j then some (G.D.value (Gate.edgeOf d j k)) else none).foldl xor 0)
        (G.P.shift d W.t.signers j), a))) else none,
      fun k => if k ∈ (G.P.honest W.t.signers).erase j then some (G.D.value (Gate.edgeOf d k j)) else none), ()) := by
  have e (x : Shifted.Call) : Hop.eval G.D.low (call (Sum.inl x)) = G.D.low (.inl x) := rfl
  simp only [plain, eval_bind]
  erw [eval_map, e, eval_each]
  have v (p : Party → Prop) [DecidablePred p] (f : Party → Gate.Edge) : Hop.eval G.D.box (each 128 fun k => if p k then
      some <$> call (R := Shifted.Cell.Ans) (Sum.inl (f k)) else pure none) = fun k => if p k then some (G.D.value (f k)) else none := by
    simp only [eval_each, eval_ite, eval_map, eval_pure]; rfl
  simp only [Data.low, Wide.sending, Shifted.answer, eval_bind]
  erw [v, v]
  simp only [eval_map, eval_each, eval_ite, eval_pure]
  refine Prod.ext (Prod.ext (funext fun a => ?_) rfl) rfl
  dsimp only; split_ifs <;> rfl
variable {G m} {s : Real E} (h : G.Low s m)
include h
theorem Low.own {j B a u} (e : m.at' j B a = some u) :
    (m.opener u.2.1).getD (G.opW u.1.j u.1.s (u.1.B.rid G.P) u.1.a) = G.opW j u.1.s (B.rid G.P) a := by
  obtain ⟨d1, d2, d3, -⟩ := Wide.at'_data e
  cases q : m.opener u.2.1
  · rw [d1, d2, d3]; rfl
  · exact h.opener _ _ _ _ e _ q
theorem Low.ask_emit {j} {W : Content E} {b} (n : m.sent (j, W) = none) (e : m.bound (j, W.toFixed) = some b) : G.ask (.emit j W) m =
    if (m.asked (j, W)).isSome ∧ ((∀ k ∈ (G.P.honest W.t.signers).erase j, (m.sent (k, W)).isSome) → m.Shown G.P W) then
      (some (G.message j b.1 W), { m with sent := update m.sent (j, W) (some (G.message j b.1 W)) }) else (none, m) := by
  have hon := (h.good.signer e).1
  have c : j ∉ G.C := (mem_sdiff.1 hon).2
  simp only [ask, Wide.Code.serve, n, e]
  by_cases g : (m.asked (j, W)).isSome ∧ ((∀ k ∈ (G.P.honest W.t.signers).erase j, (m.sent (k, W)).isSome) → m.Shown G.P W)
  swap; · rw [if_neg g, if_neg g]; rfl
  rw [if_pos g, if_pos g, eval_map]
  suffices q : ∀ r : (ByAttempt Opener × ByParty Key) × Unit, r = eval G.D.low (if ((G.P.honest W.t.signers).erase j).Nonempty then
      (plain G.P G.κ).emit j b.1 W () else (fun u => ((u, fun _ => none), ())) <$> (plain G.P G.κ).alone G.P m j W ()) →
      (r.1.1, fun k => if k ∈ W.t.signers ∩ G.C then some (G.P.value (W.view G.P) k j) else r.1.2 k) = G.message j b.1 W by
    exact congrArg (fun y => (some y, { m with sent := update m.sent (j, W) (some y) })) (q _ rfl)
  rintro _ rfl
  split_ifs with t
  · rw [eval_emit]
    exact Prod.ext (by simp only [message, G.kappa_eq _ _ c]) (funext (G.values_eq _ _ c))
  · have t := not_nonempty_iff_eq_empty.1 t
    refine Prod.ext (funext fun a => ?_) (funext fun k => ((G.values_eq _ _ c k).symm.trans ?_).symm)
    · simp only [message, G.kappa_eq _ _ c, t, eval_map, Wide.Code.alone, eval_each, eval_ite, eval_pure]
      split_ifs with u; swap; · rfl
      obtain ⟨y, e1, e2⟩ := (g.2 (by simp [t]) a u).2 j hon
      obtain ⟨o, e3⟩ := Option.isSome_iff_exists.1 (h.good.seals.opened _ e2)
      obtain ⟨-, -, -, ⟨_, e4⟩, -⟩ := Wide.at'_data e1
      rw [Option.mem_def.1 e1, Option.bind_some, e3, h.opener _ _ _ _ e1 _ e3, congrArg (·.1) (Option.some.inj (e.symm.trans e4))]
      simp only [notMem_empty, if_false, List.filterMap_none, List.foldl_nil, xor_nil]; rfl
    · rw [t, eval_map]; rfl
end Scene
end Graupel.Resets.Mirror
