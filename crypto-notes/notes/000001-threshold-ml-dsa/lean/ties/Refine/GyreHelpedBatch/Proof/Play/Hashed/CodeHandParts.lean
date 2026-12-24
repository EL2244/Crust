import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
/-! # Parts of a hand-off: names, the node and the sender -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s : Rec c} {T : Tab c} {C C' : Cells c} {x : Code c}
  {t t' : Trace c} {B : Back c} {n : ℕ} {e : Entry c} {o : KeyOut c.p lock slots} {m : Proc c.p c.k} {y : Node}

/-- One name in bytes stands for one batch of the model. -/
theorem hand_rid (M : Mirror D ω k t B) {ρ ρ' rid} (h : RidIs D k ρ rid) (h' : RidIs D k ρ' rid) : ρ = ρ' := by
  obtain ⟨τ, b, -, h1, -, h2, h3, h4⟩ := h
  obtain ⟨τ', b', -, g1, -, g2, g3, g4⟩ := h'
  have rd {z} (hz : z ∈ k.seen.map (·.1)) : Spot.dig z ∈ t.read := let ⟨y, hy, e⟩ := List.mem_map.1 hz; e ▸ (M.seen y hy).2
  have := M.numbered.apart.dig_inj (rd h4) (rd g4) (h3.symm.trans g3)
  simp only [Prod.mk.injEq, List.cons.injEq, true_and, and_true] at this
  obtain ⟨e1, e2, rfl⟩ := this
  obtain rfl := List.ofFn_injective e2
  obtain ⟨r, a, ns⟩ := ρ
  obtain ⟨r', a', ns'⟩ := ρ'
  obtain rfl : r = r' := Fin.ext (dig_inj (run_lt _) (run_lt _) e1)
  obtain rfl : a = a' := h1.trans g1.symm
  obtain rfl : ns = ns' := funext fun a => (h2 a).trans (g2 a).symm
  rfl
theorem hand_cell {r : Run c.p} {d : TaskNo c.p × (Fin c.M → Nonce c.p)} (tk : Fin 2) (u : Fin 3) {a b : Fin c.M} {v}
    (h : C ⟨r, d.1, d.2⟩ tk u a b = some v) (i : ℕ) : (tableOf ω C).streams r (.inl d) tk (.inl a) (.inl b) (Nat.pair u i) = flat v i := by
  unfold Table.streams
  have := tk.2
  have := u.2
  split_ifs with lt
  · simp only [tableOf, Nat.unpair_pair]
    rw [dif_pos ⟨tk.2, u.2⟩, h]; rfl
  · unfold flat
    split_ifs with small
    swap; · rfl
    refine (lt ⟨by omega, ?_⟩).elim
    show Nat.pair u i < 2 ^ 60
    unfold Nat.pair
    split_ifs
    · calc i * i + u ≤ (2 ^ 30 - 1) * (2 ^ 30 - 1) + 2 := Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        _ < _ := by norm_num
    · calc u * u + u + i ≤ 2 * 2 + 2 + 2 := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
        _ < _ := by norm_num
theorem hand_cor {tk u : ℕ} (ht : tk < 2) (hu : u < 3) {b x y : Fin c.M} (hb : b ∈ c.Ch) (hx : x = e.j ∧ y = b ∨ x = b ∧ y = e.j) :
    (D.cor e).values (dealInp D.zero e tk u b x y).1 (dealInp D.zero e tk u b x y).2 =
      D.O.values (dealInp D.zero e tk u b x y).1 (dealInp D.zero e tk u b x y).2 := by
  have mem : (Point.val (dealInp D.zero e tk u b x y), false) ∈ bought D.zero e := by
    simp only [bought, List.mem_flatMap, List.mem_range, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false]
    rcases hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨tk, ht, u, hu, _, hb, _, .inl rfl, rfl⟩, ⟨tk, ht, u, hu, _, hb, _, .inr rfl, rfl⟩]
  have one (o) (h : (Point.val (dealInp D.zero e tk u b x y), o) ∈ bought D.zero e) : o = false := by
    simp only [bought, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
    exact (Prod.mk.inj h).2.symm
  funext i
  simp only [Lot.cor, Lot.O, oraclesOf]
  rw [show ((dealInp D.zero e tk u b x y).1, (dealInp D.zero e tk u b x y).2) = dealInp D.zero e tk u b x y from rfl, fetched_hit mem one]
  rfl
/-- Under the crate's oracles and keys the specification stands where the model's process stands. -/
theorem hand_node (S : D.Sound) (M : Mirror D ω k t B) (cl : CellsOk D k B.C) (J : Joined D k B.T B.C e) (lc : B.C.Le C') {pk}
    (r : Reach (tableOf ω C') B.s) (hm : B.s.batches[n]? = some (procOf (D.cor e) D.zero e pk)) :
    e.y.node D.O (e.part D.key (GyreHelped.expand pk.1)) =
      (procOf (D.cor e) D.zero e pk).signAt GyreHelped.expand (tableOf ω C') e.y.view := by
  obtain ⟨hj, hc⟩ := counted_of r hm
  have cell {tk : ℕ} (ht : tk < 2) {u : ℕ} (hu : u < 3) {a b : Fin c.M} (h : (B.C e.rid ⟨tk, ht⟩ ⟨u, hu⟩ a b).isSome) (i) :
      (tableOf ω C').streams e.r (.inl (e.t, e.ns)) tk (.inl a) (.inl b) (Nat.pair u i) = D.O.values (label "deal")
        [ofFn (D.key e.r (.inl a) (.inl b)), e.y.rid, [.ofNat 256 (tk + 1), .ofNat 256 u], le 4 a, le 4 b] i := by
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨rid, h1, h2⟩ := cl _ _ _ _ _ _ hv
    obtain rfl := RidIs.unique M h1 J.rid
    exact (hand_cell (d := (e.t, e.ns)) ⟨tk, ht⟩ ⟨u, hu⟩ (lc _ _ _ _ _ _ hv) i).trans (congrFun h2 i)
  have key (tk u b x y) (hb : b ∈ c.Ch) : dealInp D.key e tk u b x y = dealInp D.zero e tk u b x y := by
    rw [dealInp, S.bad _ _ (.inl b) (.inr hb)]; rfl
  have held {tk} (ht : tk < 2) : e.y.held D.O (e.part D.key (GyreHelped.expand pk.1)) tk =
      (procOf (D.cor e) D.zero e pk).held (tableOf ω C') (.inl (e.t, e.ns)) e.y.view tk := by
    unfold Helper.held Proc.held
    simp only [procOf]
    split_ifs with lt
    swap
    · rfl
    have o : Out (g := c.g) e.j (e.y.streams D.O (e.part D.key (GyreHelped.expand pk.1)) tk)
        ((procOf (D.cor e) D.zero e pk).streams (tableOf ω C') (.inl (e.t, e.ns)) tk) := fun b u i hu => by
      rw [streams_out _ rfl, Proc.streams, Proc.stream, show (procOf (D.cor e) D.zero e pk).party = .inl e.j from rfl,
        if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl e.j)) fun z => hj z.2]
      by_cases bad : b ∈ c.Ch
      · rw [if_pos ⟨rfl, bad⟩, key _ _ _ _ _ bad, ← hand_cor ht hu bad (.inl ⟨rfl, rfl⟩), ← streams_out (A := 0) _ rfl,
          List.getD_eq_getElem?_getD, show (procOf (D.cor e) D.zero e pk).dealNamed[tk]? = some (e.named (D.cor e) D.zero tk true) by
            simp [procOf, lt.trans_le hc.2]]
        rfl
      · rw [if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl b)) fun z => bad z.2]
        exact (cell ht hu (J.cells _ _ b bad).1 i).symm
    have i : Into (g := c.g) e.j (e.y.streams D.O (e.part D.key (GyreHelped.expand pk.1)) tk)
        ((procOf (D.cor e) D.zero e pk).streams (tableOf ω C') (.inl (e.t, e.ns)) tk) := fun a u i hu => by
      rw [streams_in _ rfl, Proc.streams, Proc.stream, show (procOf (D.cor e) D.zero e pk).party = .inl e.j from rfl]
      by_cases bad : a ∈ c.Ch
      · rw [if_pos ⟨rfl, bad⟩, key _ _ _ _ _ bad, ← hand_cor ht hu bad (.inr ⟨rfl, rfl⟩), ← streams_in (A := 0) _ rfl,
          List.getD_eq_getElem?_getD, show (procOf (D.cor e) D.zero e pk).takeNamed[tk]? = some (e.named (D.cor e) D.zero tk false) by
            simp [procOf, hc.1 ▸ lt]]
        rfl
      · rw [if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl a)) fun z => bad z.2, if_neg (c := _ ∧ Role.Bad (p := c.p) (.inl e.j)) fun z => hj z.2]
        refine Eq.trans ?_ (cell ht hu (J.cells _ _ a bad).2 i).symm
        rw [dealInp, S.symm _ (.inl e.j) (.inl a) hj bad]
    have g : (fun a => (e.y.got.map fun v => (Sum.elim v fun _ => [] : Role c.p → List Fq)).getD tk (fun _ => []) (.inl a)) =
        e.y.got.getD tk fun _ => [] := by
      funext a
      rw [List.getD_eq_getElem _ _ (by simpa [hc.1] using lt), List.getD_eq_getElem _ _ (hc.1 ▸ lt), List.getElem_map]; rfl
    rw [g]
    exact Prod.ext (o.tape i _) (o.covers i _ _)
  rw [node_part, held (by omega), held (tk := 1) (by omega)]; rfl

theorem hand_sends [Wide] (h : NodeOk D ω e m o y) (hs : e.y.stage = .passed) {outs}
    (hm : HEq (m.signAt GyreHelped.expand ω m.view) (Plan.pass outs : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq)))
    (hn : e.y.node D.O (e.part D.key (GyreHelped.expand o.rho)) = .pass outs) :
    ∃ z, @Node.sends (calls D.O) y = ok (some z) ∧ IsSender z (senderOf D.key e o outs) := by
  cases hz : y.sender with
  | some z =>
    obtain ⟨-, outs', e1, e2⟩ := h.sender z hz
    obtain rfl : outs' = outs := Plan.pass.inj (eq_of_heq (e1.symm.trans hm))
    exact ⟨z, by unfold Node.sends; rw [hz], e2⟩
  | none =>
    letI := calls D.O
    have st := h.inv.ends.1.2 hs
    obtain ⟨⟨k1, k2⟩, f⟩ := h.inv.facts
    rw [st] at f
    obtain ⟨-, nm, a, ya, na⟩ := f
    obtain rfl : a = outs := Plan.pass.inj (na.symm.trans hn)
    obtain ⟨l, el, hl⟩ := readies ya
    have len : l.length = e.t.val := by simpa using hl.length_eq
    have big : l.length ≤ Usize.max := by have := e.t.2; have := c.caps.2; have := usize_big; dsimp only [Scene.p] at *; omega
    have rd : List.Forall₂ IsReady l (ofFn fun g => readyOf (a g)) := by
      rw [show (ofFn fun g => readyOf (a g)) = (ofFn a).map readyOf by rw [List.map_ofFn]; rfl, List.forall₂_map_right_iff]
      exact hl.imp fun _ _ h => h.1
    obtain ⟨r, er, hr⟩ := WP.spec_imp_exists ((@sends _ (calls D.O).toExt D.O _ _ (plays_ext D.O) h.pub).1 y.sk _ y.helper.kid y.helper.rid
      y.helper.shape (.from l big) h.sk)
    have pre : ((bytes y.helper.kid.val = (c.setting e.r (o.rho, o.t)).kid ∧ nats y.helper.shape.val = [c.M, c.h, c.k]) ∧
        ∀ g ∈ l, g.kid = y.helper.kid) := ⟨⟨k1, k2⟩, fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      exact Aeneas.Std.Array.ext _ _ (bytes_injective (((List.forall₂_iff_get.1 hl).2 i hi (hl.length_eq ▸ hi)).2.trans k1.symm))⟩
    rw [show l = (alloc.vec.Vec.from l big).val from (alloc.vec.Vec.from_val _ _).symm] at pre rd
    cases r with
    | none => exact absurd ⟨pre, _, rd⟩ hr
    | some z =>
      obtain ⟨-, G, hG, eg, hz'⟩ := hr
      refine ⟨z, ?_, hz'.key, hz'.rid.trans nm.rid, ?_, ?_, hz'.kid⟩
      · obtain ⟨back, e1⟩ : ∃ back, y.helper.program_mut (@program (calls D.O)) = ok (some y.helper.program, back) := by
          unfold engine.Helper.program_mut
          rw [step_passed, bind_tc_ok, if_pos (by simp [st])]
          exact ⟨_, rfl⟩
        unfold Node.sends
        rw [hz]
        dsimp only
        rw [e1]
        rw [bind_tc_ok]
        show (List.mapM _ y.helper.program.parts.val >>= vecOf) >>= _ = _
        rw [el, bind_tc_ok, vecOf, dif_pos big, bind_tc_ok]
        simp only [engine.Helper.impl.kid, engine.Helper.impl.rid, engine.Helper.impl.shape, bind_tc_ok, er, need]
      · rw [eg]
        have : List.Forall₂ (fun v (g : Ready c.k × Bool) => IsReady v g.1) (alloc.vec.Vec.from l big).val
            (ofFn fun g => (readyOf (a g), decide (g.val ∈ e.spent))) := by
          refine List.forall₂_iff_get.2 ⟨by simpa using len, fun i h1 h2 => ?_⟩
          simpa using (List.forall₂_iff_get.1 rd).2 i h1 (rd.length_eq ▸ h1)
        exact this
      · have : G.length = e.t.val := by rw [← hG.length_eq, alloc.vec.Vec.from_val]; exact len
        rw [hz'.spent]
        show _ = (ofFn fun g : Fin e.t => (readyOf (a g), decide (g.val ∈ e.spent))).map (·.2)
        rw [h.fresh hz]
        exact List.ext_getElem (by simp [this]) fun i _ _ => by simp
/-- The crate's call gives the specification's reply and a sender. -/
theorem hand_call [Wide] (b : Bytes) (hb : GyreHelped.Small b) (hs : e.y.stage = .passed) {outs}
    (hm : HEq (Proc.signAt GyreHelped.expand ω m m.view) (Plan.pass outs : Plan c.k Fq (Fin e.t → Circuit.Out c.k Fq)))
    (hn : e.y.node D.O (e.part D.key (GyreHelped.expand o.rho)) = .pass outs) (hy : x.procs n = some y)
    (ok' : NodeOk D ω e m o y) : ∃ z, IsSender z ((senderOf D.key e o outs).handOff D.O b).2 ∧ ∀ ω' s' h,
      @act c D.key (calls D.O) ω' s' h (.handOff n b) x = ok (some ((senderOf D.key e o outs).handOff D.O b).1,
        { x with procs := update x.procs n (some { y with sender := some z }) }) := by
  obtain ⟨z, e1, hz⟩ := hand_sends ok' hs hm hn
  obtain ⟨v, e2, rfl, sm⟩ := slice?_small hb
  obtain ⟨⟨r, z'⟩, e3, h1, h2⟩ := WP.spec_imp_exists (((@sends _ (calls D.O).toExt D.O _ _ (plays_ext D.O) ok'.pub).2.2 z _ hz).2 v sm)
  refine ⟨z', h2, fun ω' s' h => ?_⟩
  have : sent (bytes ·.val) r = ((senderOf D.key e o outs).handOff D.O (bytes v.val)).1 := sent_eq h1
  simp only [act, hy, e1, e2, need, bind_tc_ok, e3]
  rw [← this]; rfl
/-- A helper that has not passed gives nothing out. -/
theorem hand_early [Wide] (b : Bytes) (hs : e.y.stage ≠ .passed) (hy : x.procs n = some y) (ok' : NodeOk D ω e m o y) (ω' s' h) :
    @act c D.key (calls D.O) ω' s' h (.handOff n b) x = ok (some (.error .Step), x) := by
  have no : y.sender = none := Option.eq_none_iff_forall_not_mem.2 fun z hz => hs (ok'.sender z hz).1
  letI := calls D.O
  have st : y.helper.step ≠ .Passed := fun t => hs (ok'.inv.ends.1.1 t)
  obtain ⟨back, e2⟩ : ∃ back, y.helper.program_mut (@program (calls D.O)) = ok (none, back) := by
    unfold engine.Helper.program_mut
    rw [step_passed, bind_tc_ok, if_neg (by simp [st])]
    exact ⟨_, rfl⟩
  have e3 : @Node.sends (calls D.O) y = ok none := by
    unfold Node.sends; rw [no]; dsimp only; rw [e2, bind_tc_ok]; rfl
  simp only [act, hy, e3, bind_tc_ok]
end Refine.GyreHelpedBatch.Play.Hashed
