import MoulinMajority.Sealed.Adaptive.Moves.Witness.Run
import MoulinMajority.Sealed.Adaptive.Moves.Witness.Chosen
import MoulinMajority.Witness.NonzeroKey.Facts
import MoulinMajority.Witness.Runs.MoreSigAll
import MoulinMajority.Adaptive.Witness.Thief
import MoulinMajority.Proof.AlgFit
import Moulin.Proof.Gauss.Top.Wit
/-! # The goals can be reached, and the bound on falls is needed -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Witness.Keyed (s₁ key_facts)
variable {G : Setup} {α : Type} {T : Site} {K : MoulinMajority.Kem} {o : Tables G}

/-- The steps and falls of one path, as a list. -/
theorem scripted (p : Net T K G α) (w) : ∃ xs : List (Threshold.Move (onBytes T K G)), ∀ (β : Type) (a : β) y, ran o (script xs a y) w = (a, (ran o p w).2) ∧
    Law.Calls Threshold.Move.isOracle (script xs a y) 0 ∧ ∀ c n, Law.Calls c p n → Law.Calls c (script xs a y) n := by
  induction p generalizing w with
  | ret a => exact ⟨[], fun _ _ _ => ⟨rfl, trivial, fun _ _ _ => trivial⟩⟩
  | draw q k ih =>
    obtain ⟨xs, e⟩ := ih q.support_nonempty.some w
    exact ⟨xs, fun β a y => ⟨(e β a y).1, (e β a y).2.1, fun c n u => (e β a y).2.2 c n (u _ q.support_nonempty.some_mem)⟩⟩
  | ask x k ih =>
    obtain ⟨xs, e⟩ := ih (eval o ((modelOnBytes T K G).answer x w)).1 (eval o ((modelOnBytes T K G).answer x w)).2
    cases h : x.isOracle
    · exact ⟨x :: xs, fun β a y => ⟨by rw [ran_ask o x k, ← (e β a y).1]; exact ran_ask .., ⟨by rw [h]; rfl, fun _ => (Nat.zero_sub _).symm ▸ (e β a y).2.1⟩,
        fun c n u => ⟨u.1, fun _ => (e β a y).2.2 c _ (u.2 _)⟩⟩⟩
    · obtain ⟨z, rfl⟩ : ∃ z, x = .oracle z := by cases x <;> first | exact ⟨_, rfl⟩ | cases h
      exact ⟨xs, fun β a y => ⟨(e β a y).1, (e β a y).2.1, fun c n u => Law.calls_mono ((e β a y).2.2 c _ (u.2 _)) (Nat.sub_le ..)⟩⟩
/-- The game keeps the state of a machine that has fallen. -/
theorem ran_frozen (p : Net T K G α) (w : Board T K G) {i} (c : w.log.Corrupt i) : (ran o p w).2.state i = w.state i := by
  induction p generalizing w with
  | ret a => rfl
  | draw q k ih => exact ih _ w c
  | ask x k ih =>
    rw [ran_ask]
    cases x with
    | oracle z => exact ih _ _ c
    | ideal _ x => rw [Model.answer]; split_ifs <;> exact ih _ _ c
    | corrupt j => rw [Model.answer, eval_pure]; split_ifs; exacts [ih _ _ (List.mem_cons_of_mem _ c), ih _ _ c]
    | step j run x =>
      rw [answer_step]; split_ifs with u
      · refine (ih _ _ (by exact List.mem_cons_of_mem _ c)).trans (update_of_ne (fun e : i = j => u.1 (e ▸ c)) ..)
      · exact ih _ _ c
theorem fixed_left (pk cx) (p : X α) : fixed o ((p.via fun z => (.ask (.inl (.inl z)) .ret : Prog (Oracle G) (Oracle.Ans G) _)).via (T.oracle pk cx)) = fixed (fun z => o (.inl z)) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask z k ih => exact ih _
attribute [local irreducible] verify digest in
/-- At the table with a constant H, Verify takes a short response under each key. -/
theorem verify_flat (e : ∀ z, o (.inl z) = Chain.table z) (pub k m pk cx) :
    fixed o (((layered (gear K G)).verify pub k m ⟨take 48 Chain.full, 0, fun _ => false⟩).via (T.oracle pk cx)) = .pure True := by
  have ok (k : PK) := MoulinMajority.Witness.More.verify_short k m (z := 0) (Finset.sup_le fun i _ => by simp [centred])
  have hh : Adaptive.hash = MoulinMajority.hash := rfl
  show fixed _ (Prog.via _ (Prog.via _ _)) = _
  rw [fixed_left, funext e]
  simp only [KeyOnly.accepts, Hop.fixed_bind, call, fixed, PMF.pure_bind, hh, Hop.fixed_eval _ (MoulinMajority.Witness.More.noDraw_verify _ _ _), Hop.fixed_pure]
  exact congrArg PMF.pure (eq_true ⟨ok _, by simp [KeyOnly.weight]⟩)
theorem judge_forged (e : ∀ z, o (.inl z) = Chain.table z) {z : Board T K G} {key} (w : Within key z) :
    fixed o (judge T K forged (key, [], ⟨take 48 Chain.full, 0, fun _ => false⟩) z) = .pure True := by
  rw [judge, forged, Hop.via_bind, Hop.fixed_bind, verify_flat e, PMF.pure_bind]
  exact congrArg PMF.pure (eq_true ⟨trivial, w.2.2.2.1, w.2.2.2.2 _, w.1, w.2.1⟩)
/-- The path on which the goals are reached. -/
theorem winning : ∃ (T : Site) (K : MoulinMajority.Kem), T.Even K ∧ (∀ n ≤ 2 ^ 200, ∀ m ≤ 2 ^ 59, Fits (gear K twin) n m) ∧ ∀ F, twin.Bears F →
    ∃ (xs : List (Threshold.Move (onBytes T K twin))) (f : Claim) (i : _) (u : _) (v : _) (o : _) (x : _) (z : _),
    (∀ (α : Type) (a : α), (∀ y, Law.Calls Threshold.Move.isOracle (script xs a y) 0) ∧ Paced (script xs a) (77 * 256) 2 ∧ ∀ y, (a, z) ∈ outcomes o (script xs a y) (opening T K 0 0 x)) ∧
    Amid F f.1 z ∧ fixed o (judge T K forged f z) = .pure True ∧ ∀ a ∈ [Guess.key f.1 s₁, .modP i f.1 u, .modQ i f.1 v], fixed o (judge T K exposed a z) = .pure True := by
  obtain ⟨T, K, x, ev, fits, inj, ok⟩ := fits_twin
  obtain ⟨A, key, c, home, fin, zero, co⟩ := key_course twin_ready Chain.table key_facts.1 key_facts.2.2.1
  obtain ⟨o, ch, ap, un, new⟩ := chosenExists twin twin_ready T K 0 x Chain.table A 0 ev inj fun j => ok _ _ _
  refine ⟨T, K, ev, fits, fun F hF => ?_⟩
  let at' (i : Party twin) : Option ℕ := if i ∈ F then some (if i ∈ twin.members 0 then 2 else 31) else none
  have bears : twin.Bears {i | (at' i).isSome} := by convert hF using 1; ext i; simp [at']
  obtain ⟨name, z, r, bt, made⟩ := made_run (S := 0) twin_ready ev home fin zero co ch ap (un _ _) bears
  obtain ⟨key', name', c', z', r', e⟩ := moved_run twin_ready ev home zero ch ap (un _ _) bears bt (Hop.fixed_eval o (noDraw_hash key)) rfl (un _ _) (new _ _ _ _ _)
  obtain ⟨xs, s⟩ := scripted (o := o) (making T K at' >>= moving T K at') (opening T K 0 0 x)
  have fl : fallen z' = F := by
    ext i; rw [mem_fallen, (e.fell i).1]
    by_cases m : i ∈ F <;> simp [at', m]
    split_ifs <;> decide
  obtain ⟨i, mi, si⟩ := stands_in twin_ready.1 twin_ready.2.2.1 (full twin_ready.1 twin_ready.2.2.1) subset_rfl ((hF 1).trans (Nat.le_succ _))
  obtain ⟨-, -, κ, rc, -⟩ := e.new i (mem_sdiff.2 ⟨mi, fl ▸ si⟩)
  have keep (P : Vals → Prop) (u : P (curve (twin.f 1) c' (twin.point i))) : Keeps (asRead z') i key' P :=
    ⟨read_bad.not.2 (mem_fallen.not.1 (fl ▸ si)), (key', curve (twin.f 1) c' (twin.point i), κ), by show _ ∈ List.map _ (z'.state i).2.named; rw [rc]; exact List.mem_singleton_self _, rfl, u⟩
  have frozen (j) (c : z.w.log.Corrupt j) : z'.state j = z.w.state j := by have := ran_frozen (o := o) (moving T K at' ((key, name), z.d)) z.w c; rwa [r'] at this
  have pc := paced (T := T) (K := K) at'
  obtain ⟨-, e₁, e₂⟩ : key'.keyNo = key.keyNo ∧ key'.rho = key.rho ∧ key'.t = key.t := by simpa using e.same.2.1
  refine ⟨xs, (key', [], ⟨take 48 Chain.full, 0, fun _ => false⟩), i, both fun k => (curve (twin.f 1) c' (twin.point i) k).1, fun k => (curve (twin.f 1) c' (twin.point i) k).2, o, x, z',
    fun α a => ⟨fun y => (s α a y).2.1, ⟨fun y => (s α a y).2.2 _ _ (pc.1 y), fun y j => (s α a y).2.2 _ _ (pc.2 y j)⟩, fun y => mem_of_ran _ (by rw [(s α a y).1, ran_then o r, r'])⟩,
    ⟨key, _, home, e.within.1.2.2.2.1, e.handover, fl, fun j m => ?_⟩, judge_forged ch.1 e.within.2, fun a m => ?_⟩
  · by_cases u : j ∈ twin.members 0
    · have a : at' j = some 2 := by simp [at', m, u]
      obtain ⟨a₁, a₂⟩ := (made.fell j).2 2 a u one_le_two (by decide)
      rw [if_pos u, frozen j ((made.fell j).1.2 ⟨2, a, by decide⟩)]
      exact ⟨a₂.2 (by decide), a₁⟩
    · have a : at' j = some 31 := by simp [at', m, u]
      have u' : j ∈ twin.members 1 := mem_filter.2 ⟨mem_univ _, by
        have : ¬ j.val / 128 = 0 := fun w => u (mem_filter.2 ⟨mem_univ _, w⟩)
        have : j.val < 256 := j.2
        show j.val / 128 = 1
        omega⟩
      obtain ⟨a₁, a₂⟩ := (e.fell j).2 31 a (by decide) (by decide)
      rw [if_neg u]
      exact ⟨(a₂ u').2 (by decide), a₁ (.inl u')⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [congrArg PMF.pure (eq_true ⟨⟨e.within.2.2.2.2.1, by rw [e₁, e₂]; exact made.secret.2.1⟩, e.within.2.1, e.within.2.2.1⟩),
      congrArg PMF.pure (eq_true ⟨keep _ rfl, e.within.2.1, e.within.2.2.1⟩), congrArg PMF.pure (eq_true ⟨keep _ fun _ => rfl, e.within.2.1, e.within.2.2.1⟩)]
theorem Paced.more {A : Threshold.Adversary (onBytes T K G) α} {M M' r} (h : Paced A M r) (e : M ≤ M') : Paced A M' r := ⟨fun y => Law.calls_mono (h.1 y) e, h.2⟩
theorem canBeWon : CanBeWon := by
  obtain ⟨T, K, ev, fits, h⟩ := winning
  refine ⟨T, K, ev, fits _ (by norm_num [twin]) _ (by norm_num [twin]), fun F hF => ?_⟩
  obtain ⟨xs, f, i, u, v, o, x, z, a, b, c, d⟩ := h F hF
  exact ⟨xs, f, s₁, i, u, v, fun α y => ⟨(a α y).1, Paced.more (a α y).2.1 (by norm_num)⟩, fun e => by simpa [s₁] using congrFun e ⟨768, by norm_num⟩,
    outright_pos ((a _ f).2.2 _) c b, fun y my => outright_pos ((a _ y).2.2 _) (d y my) b⟩
open Shared.Gauss.Top (mass_one after_caps layered_shadow) in
theorem canBeWonQuantum : CanBeWonQuantum := by
  obtain ⟨T, K, ev, fits, h⟩ := winning
  refine ⟨T, K, ev, fits _ (by norm_num [twin]) _ (by norm_num [twin]), fun F hF => ?_⟩
  obtain ⟨xs, f, -, -, -, o, x, z, a, b, c, -⟩ := h F hF
  obtain ⟨u, v, m⟩ := a _ f
  let y₀ : (Sessions.types twin Unit).Pub × (Party twin → Option (onBytes T K twin).State) := (([], ()), fun _ => none)
  have s := funext (layered_shadow (I := (Sessions.types twin Unit).Pub × (Party twin → Option (onBytes T K twin).State)) (Threshold.Move.oracle (.inl (.h []))) (script xs f y₀))
  refine ⟨Shared.Gauss.Top.layered (.oracle (.inl (.h []))) (script xs f y₀), f.1, ⟨mass_one, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (u y₀)⟩⟩, ?_⟩
  rw [show Quantum.Attacker.shadow _ = _ from s]
  refine ⟨⟨fun _ => ⟨Nat.zero_le _, fun _ => Law.calls_mono (v.1 y₀) (show _ ≤ 2 ^ 58 - 0 by norm_num)⟩, fun _ i => ⟨Nat.zero_le _, fun _ => v.2 y₀ i⟩⟩, (outright_pos (o := o) (S := 0) (h := 0) (x := x) (a := f) (z := z) (by exact m y₀) ?_ b).1⟩
  rw [judge, Hop.via_map, Hop.fixed_map, show fixed o (Prog.via _ _) = _ from c, PMF.pure_map]
  exact congrArg PMF.pure (eq_true ⟨trivial, rfl⟩)

/-! ## The bound on falls -/
theorem point_back (fit : G.Fit) {ρ} {F : Finset (Party G)} (sub : F ⊆ G.members ρ) {f : ℕ} (many : f + 1 ≤ #F) {r : Row} {s : Pair} (rng : InRange s) {c : ℕ → Vals}
    (zero : c 0 = keyAndGram r s) {v : Party G → Vals} (h : ∀ j ∈ F, v j = curve f c (G.point j)) : (both fun k => (MoulinMajority.through G.point F v 0 k).1.valMinAbs) = s := by
  have e : MoulinMajority.through G.point F v 0 = c 0 := by
    rw [show MoulinMajority.through G.point F v 0 = MoulinMajority.through G.point F (fun j => curve f c (G.point j)) 0 from sum_congr rfl fun j m => by rw [h j m],
      through_curve (x := G.point) (s := F) ((fit.2 ρ).1.injOn.mono sub) (fun a _ => (fit.1 a).2) many]
    simp [curve, sum_range_succ']
  rw [e, zero]; exact Adaptive.Witness.key_back r rng
theorem pastBound : PastBound := by
  have past (G : Setup) (T : Site) (K : MoulinMajority.Kem) (z : Board T K G) (ρ) (h : G.f ρ < #(G.members ρ ∩ fallen z)) (b : Budget (asRead z).log) : False :=
    absurd (b.1 ρ) (by rw [read_fallen]; exact not_le.2 h)
  refine ⟨past, fun G hG T K o h x y s key key' name name' c c' z z' made moved ρ le C sub hC => ?_⟩
  have up (i) : ¬ z'.log.Corrupt i := by simp [(moved.fell i).1]
  obtain ⟨w, r', st, ev, ag⟩ := ran_falls (o := o) C id injective_id z' up
  have fl : fallen w = C := by ext j; simpa [mem_fallen, Log.Corrupt, ev] using fun m => (up j m).elim
  have ne : (G.members ρ).Nonempty := by interval_cases ρ; exacts [hG.2.1, hG.2.2.1]
  have old {i run x y n} : .step i run x y n ∈ w.log.events ↔ .step i run x y n ∈ z'.log.events := by simp [ev]
  have ran {t rid} (v : Ran (asRead w).log t rid) : Ran (asRead z').log t rid :=
    let ⟨_, _, _, _, _, _, m, e⟩ := v; let ⟨_, m, _⟩ := read_step.1 m; ⟨_, _, _, _, _, _, read_step.2 ⟨_, old.1 m, rfl⟩, e⟩
  obtain ⟨j, mj, sj⟩ := stands_in (C := C) hG.1 ne (full hG.1 ne) subset_rfl (by rw [inter_eq_right.2 sub, hC])
  obtain ⟨j₀, m₀, s₀⟩ : ∃ j ∈ G.members 0, j ∉ C := by
    interval_cases ρ
    exacts [⟨j, mj, sj⟩, let ⟨k, m⟩ := hG.2.1; ⟨k, m, fun u => old_new m (sub u)⟩]
  obtain ⟨-, e₁, e₂⟩ : key'.keyNo = key.keyNo ∧ key'.rho = key.rho ∧ key'.t = key.t := by simpa using moved.same.2.1
  have cap := moved.within.1.2.1
  have grow : z'.log.events <:+ w.log.events := by have := ran_grows (o := o) (each G.n fun j => if id j ∈ C then fall T K (id j) else pure none) z'; rwa [r'] at this
  refine ⟨w, mem_of_ran o ((ran_then o r').trans (congrArg (·, w) ?_)), fl, past _ _ _ _ ρ (by rw [fl, inter_eq_right.2 sub]; omega), ?_,
    ⟨⟨le_trans (Set.ncard_le_ncard (by exact fun _ ⟨_, v⟩ => ⟨_, ran v⟩)) cap.1.1, le_trans (Set.ncard_le_ncard (by exact fun _ ⟨_, _, _, v⟩ => ⟨_, _, _, ran v⟩)) cap.1.2⟩, fed_read _,
      trusted_grows cap.2.2 grow fun _ _ _ _ _ m => .inl (old.1 m)⟩, fun t rid v => ⟨j₀, ?_, read_bad.not.2 (mem_fallen.not.1 (fl ▸ s₀)), ag j₀ rid ▸ (moved.plain.1 t rid (ran v)).2 j₀⟩,
    ⟨j, mem_sdiff.2 ⟨mj, sj⟩⟩, fun i m => ⟨read_bad.not.2 (mem_fallen.not.1 (fl ▸ (mem_sdiff.1 m).2)), ?_⟩⟩
  · interval_cases ρ
    · refine point_back hG.1 sub hC.ge made.secret.2.1.1 made.secret.2.2 fun j m => ?_
      obtain ⟨κ, rc⟩ := moved.old j (mem_sdiff.2 ⟨sub m, mem_fallen.not.2 (up j)⟩)
      simp [m, rc, Desk.records]
    · refine point_back hG.1 sub hC.ge made.secret.2.1.1 (moved.same.2.2.trans made.secret.2.2) fun j m => ?_
      obtain ⟨-, -, κ, rc, -⟩ := moved.new j (mem_sdiff.2 ⟨sub m, mem_fallen.not.2 (up j)⟩)
      simp [m, rc, Desk.records]
  · obtain ⟨i, run, _, u, n, m, v⟩ := moved.within.2.2.2.2.1
    obtain ⟨_, m, -⟩ := read_step.1 m
    exact congrArg PMF.pure (eq_true ⟨⟨i, run, _, u, n, read_step.2 ⟨_, old.2 m, rfl⟩, v⟩, by rw [e₁, e₂]; exact made.secret.2.1⟩)
  · rcases (moved.plain.1 t rid (ran v)).1 with rfl | rfl <;> exact mem_union_left _ m₀
  · show ∃ y ∈ List.map _ (w.state i).2.named, _
    rw [st]
    interval_cases ρ
    · obtain ⟨κ, rc⟩ := moved.old i (mem_sdiff.2 ⟨(mem_sdiff.1 m).1, mem_fallen.not.2 (up i)⟩)
      rw [rc]; exact ⟨_, List.mem_singleton_self _, rfl, trivial⟩
    · obtain ⟨-, -, κ, rc, -⟩ := moved.new i (mem_sdiff.2 ⟨(mem_sdiff.1 m).1, mem_fallen.not.2 (up i)⟩)
      rw [rc]; exact ⟨_, List.mem_singleton_self _, rfl, trivial⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
