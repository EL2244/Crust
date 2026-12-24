import Ml87.Glaze.Joined.Proof.Wire.Top
import Ml87.Glaze.SmallPool.Proof.Wire.Names
import Ml87.Glaze.SmallPool.Proof.Wire.Rest
-- At the constants of ML-DSA-87.
/-! # From real messages to the late session

The steps of the same file of the joined form that read the layout, for both families. -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Joined.OnEngine.Wire.Squares
open Common hiding Vec
open Common.Threshold Function Classical
open Finset hiding image
open Moulin.Engine (Crs Top)
open MoulinUnaided.EngineWire (Suite)
open MoulinUnaided.EngineWire.Faces
open MoulinUnaided.JoinedReal (cnt_shared)
open MoulinUnaided.Joined (lazyT_eq Cnt cnt_mode serve_calls)
open Glaze.Game.OnWire (limits desk)
attribute [local irreducible] Prog.Same layout
variable [Cap] {Γ : Setting} {C : Finset (Party Γ.ρ)} {Φ : Suite (setup Γ C)} {τ : Testing} {r : ℕ} {n : Numbers}

theorem compiles (hρ : Γ.ρ ∈ keys) (hC : #C < Γ.ρ.T) {A : MoulinUnaided.EngineWire.Attacker (above τ n Φ).face Φ (Forgery (types Γ))} {m q} (hA : MoulinUnaided.EngineWire.Bounded A m q) :
    Game.OnWire.chance (rules r) ((above τ n Φ).after layout) A ≤
      (MoulinUnaided.Engine.Shared.game (MoulinUnaided.EngineWire.naming limits _) (rules r) ((above τ n Φ).after layout)).chance (Game.OnWire.compile A) +
        Game.OnWire.cost (rules r) ((above τ n Φ).after layout) A m q := by
  have hG := setup_ok hρ hC
  have h₁ := MoulinUnaided.EngineWire.From.reals (rules r) ((above τ n Φ).after layout) (Game.OnWire.wired A) fun w x => MoulinUnaided.EngineWire.From.calls_from limits w hA x _
  have h₂ := MoulinUnaided.EngineWire.From.middle (rules r) limits (above τ n Φ) A hG (fits Γ C) (fun _ _ _ _ => rfl) hA (fun s => (desk s).seeded) fun s h a u e => by
    simp only [desk] at e
    split_ifs at e with c
    cases c; cases e
    refine ⟨rfl, rfl, fun j _ => ?_⟩
    have : j.val < 128 := (hG.1 j).2
    simp [Moulin.Engine.nth, this]
  have h₃ := MoulinUnaided.EngineWire.From.ideals (rules r) limits ((above τ n Φ).after layout) (Game.OnWire.wired A) hG (fits Γ C)
  exact h₁.trans (add_le_add_left (h₂.trans h₃) _)
theorem total_mono {A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))} {m q} {x y : ℝ} (h : x ≤ y) : total n A m q x ≤ total n A m q y :=
  add_le_add_left (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) (Real.exp_pos _).le) _) _
/-! ## Counts -/
/-- The marked moves on real messages, if a call of the network costs `k` where `o` marks it, and a member's step `j`. -/
theorem coupled_calls {A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))} {o : Move (scheme₂ Γ τ (wired Φ r)) → Bool} {c : MoulinUnaided.EngineWire.Move (above τ n Φ).face Φ → Bool}
    {d : Act Φ → Bool} {f k N : ℕ} (base : ∀ y, c (.base y) = false) (moved : ∀ y : Act Φ, (y.on ()).Calls c (d y).toNat) (start : ∀ j t, d (.start j t) = false)
    (reply : ∀ n x held tags, (d (.reply n x held tags)).toNat ≤ f) (act : ∀ a y, (d y).toNat ≤ k * (o (.ideal a (.inl (.act y)))).toNat) (step : ∀ i run y, 3 * f ≤ k * (o (.step i run y)).toNat)
    (hA : ∀ x, (A x).Calls o N) (x) : (coupled (n := n) (defer A) x).Calls c (k * N) := by
  let e : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ → Bool | .inl (.inl y) => d y | _ => false
  have free (y) : (call (R := MoulinUnaided.EngineWire.Move.Reply) (MoulinUnaided.EngineWire.Move.base (F := (above τ n Φ).face) (Γ := Φ) y)).Calls c 0 := ⟨by rw [base]; rfl, fun _ => trivial⟩
  have net (y z) : ((couple r x.2 y z).via fun
      | .inl (.inl y) => y.on () | .inl (.inr none) => (fun _ => ()) <$> call (R := MoulinUnaided.EngineWire.Move.Reply) (MoulinUnaided.EngineWire.Move.base (F := (above τ n Φ).face) (.inl (.inr ())))
      | .inl (.inr (some _)) => pure ()
      | .inr y => (·.getD y.refuse) <$> (·.getD none) <$> call (R := MoulinUnaided.EngineWire.Move.Reply) (MoulinUnaided.EngineWire.Move.base (F := (above τ n Φ).face) (.inl (.inl (.ideal none (.inl y)))))).Calls c
      (price e 0 f y) := by
    refine one_mul (price e 0 f y) ▸ Prog.Calls.via (fun q => ?_) (couple_calls rfl (fun _ => le_rfl) (fun _ _ => le_rfl) reply y z)
    rcases q with (q | _ | q) | q
    exacts [(moved q).mono (one_mul _).ge, (free _).map, trivial, (free _).map.map]
  rw [coupled, defer]
  refine Prog.Calls.map ?_
  dsimp only
  rw [serve_via]
  refine Prog.Calls.serve (fun y z => ?_) (hA _) _
  rcases y with y | ⟨i, run, y⟩ | i | ⟨a, y | y⟩ <;> simp only [serve_call, serve_seq, serve_pure]
  · exact ((free _).map.map).mono (Nat.zero_le _)
  · refine Prog.Calls.bind_le (a := 0) (b := 3 * f) (free _).map.map (fun u => ?_) (by simpa using step i run y)
    cases y.getRight?.bind In₂.waits
    · trivial
    simp only [Option.elim_some, serve_seq, serve_call, serve_pure]
    exact Prog.Calls.bind_le (b := 0) (.ite (Prog.Calls.map ((net _ _).mono (Nat.zero_add _).le)) trivial) (fun _ => trivial) le_rfl
  · trivial
  · refine .ite (Prog.Calls.map ((net _ _).mono ?_)) trivial
    rcases y with _ | _ | y | _ | _ <;> simp only [price, e, start, Bool.toNat_false, mul_zero, Nat.zero_le]
    exact act a y
  · rcases y with y | y
    · trivial
    · exact ((free _).map.map).mono (Nat.zero_le _)
theorem bounded {A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))} {m q} (h : Sends A m q) : MoulinUnaided.EngineWire.Bounded (coupled (n := n) (defer A)) m q := by
  refine ⟨fun x => (coupled_calls (d := fun | .begin .. | .reply .. | .pass .. => true | _ => false) (f := 1) (k := 3) (fun _ => rfl) (fun y => ?_) (fun _ _ => rfl) (fun _ _ _ _ => le_rfl)
    (fun a y => ?_) (fun _ _ _ => le_rfl) (fun x => (h.2 x).2) x).mono (by omega), fun x => one_mul q ▸ coupled_calls (d := fun | .G _ => true | _ => false) (f := 0) (k := 1) (fun _ => rfl)
      (fun y => ?_) (fun _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun a y => ?_) (fun _ _ _ => Nat.zero_le _) (fun x => (h.2 x).1) x, h.1⟩
  · cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
  · cases y <;> first | exact Nat.zero_le _ | exact (by decide : 1 ≤ 3 * 1)
  · cases y <;> exact ⟨le_rfl, fun _ => trivial⟩
  · cases y <;> first | exact Nat.zero_le _ | exact le_rfl
/-- The simulator makes at most three calls of the late session for a call of the network. -/
theorem simulating_calls (x z) : Law.Calls (fun _ => true) ((simulating Φ r).net x z) 3 := by
  let c : (Act Φ ⊕ Notice Γ C) ⊕ Late.Net Γ → Bool | .inl (.inl (.pass ..)) | .inl (.inr (some _)) | .inr _ => true | _ => false
  refine Law.calls_map.2 (serve_calls (c := c) (fun q u => ?_)
    (Law.calls_mono (couple_calls (k := 1) (f := 0) rfl (fun _ => Bool.toNat_le _) (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) x z.2.1).law ?_) _)
  swap; · rcases x with (_ | _ | y | _ | _) | _ <;> simp only [price] <;> first | omega | exact (Bool.toNat_le _).trans (by decide)
  rcases q with (q | _ | ⟨id, i, k, t⟩) | q
  · refine Law.calls_map.2 (serve_calls (c := finals) (fun y w => ?_) (serve_calls (c := passMove) (fun y w => ?_) (Law.calls_mono (Prog.Calls.serve (pass_compiling _ _)
      (m := (c (.inl (.inl q))).toNat) ?_ _).law (one_mul _).le) _) _)
    · rcases y with (_ | ⟨a, v, out⟩) | _ | _
      · exact Hop.calls_ite (fun _ _ => trivial) trivial
      · refine Hop.calls_ite (Law.calls_map.2 ?_) trivial
        cases decode (Γ := Γ) out.told
        exacts [trivial, Law.calls_map.2 (Hop.calls_one _)]
      · exact fun _ _ => trivial
      · trivial
    · exact cnt_network ..
    · cases q <;> simp only [Act.on, serve_call, serve_map] <;> first | exact pass_wire .. | exact (pass_wire ..).map
  · trivial
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact Law.calls_map.2 (Hop.calls_one _)
theorem reduce_counted {A : Adversary (scheme₂ Γ τ (wired Φ r)) (Forgery (types Γ))} (h : Counted₂ n A) : Counted₂ n.delayed (reduce A) := fun x => by
  have := Delay.run_counted (C := C) (T := simulating Φ r) (k := 3) (by decide) simulating_calls (Delay.defer_counted h) x
  exact ⟨this.1, Law.calls_mono this.2 (by simp only [Numbers.delayed]; omega)⟩
/-- A call of the network keeps the task of each name. -/
theorem carry_task (s) (x : Net Φ) (z : Record Φ) : Leaves (fun y => ∀ id, ∀ t ∈ z.task id, y.2.task id = some t) (x.forward s z) := by
  rcases x with _ | _ | y | ⟨id, c⟩ | _
  · exact fun _ _ h => h
  · exact fun y _ _ h => by cases y <;> exact h
  · cases y with
    | start => exact fun _ _ h => h
    | «begin» => exact fun y _ _ h => by cases y <;> exact h
    | reply c x held tags =>
      show Leaves _ (Option.elim _ _ _)
      rcases z.runs[c]? with _ | a
      · exact fun _ _ h => h
      show Leaves _ (ite _ _ _)
      split
      exacts [fun _ _ h => h, fun y _ _ h => by cases y <;> exact h]
    | pass c tags =>
      intro y
      show Leaves _ (ite _ _ _)
      split_ifs
      exacts [fun _ _ _ h => h, fun _ _ h => h]
    | G | key => exact fun _ _ _ h => h
  · show Leaves _ (Option.elim _ _ _)
    rcases z.runs[c]? with _ | a
    · exact fun _ _ h => h
    show Leaves _ (ite _ _ _)
    split_ifs with q
    swap; · exact fun _ _ h => h
    intro _ id' t h
    show update z.task id _ id' = _
    by_cases e : id' = id
    · subst e; rw [update_self, q.2.2.1 t h]
    · rw [update_of_ne e]; exact h
  · exact fun _ _ h => h
theorem own_task {bad i x z} : ∀ y ∈ ((wired Φ r).own bad i x z).support, y.2.2.1.task = z.2.1.task := by
  intro y hy
  dsimp only [wired] at hy
  split_ifs at hy
  · rw [(PMF.mem_support_pure_iff ..).1 hy]
  cases x with
  | take =>
    rw [(PMF.mem_support_pure_iff ..).1 hy]
    simp only [Option.elim]
    split
    · beta_reduce; split_ifs <;> rfl
    · rfl
  | passed => rw [(PMF.mem_support_pure_iff ..).1 hy]
  | _ =>
    simp only [Option.elim] at hy
    split at hy
    · beta_reduce at hy
      split_ifs at hy
      · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact OnEngine.lawWith_leaves (P := fun u : _ × Record Φ => u.2.task = z.2.1.task) _ (fun m => by cases m <;> rfl) _ u hu
      · rw [(PMF.mem_support_pure_iff ..).1 hy]
    · rw [(PMF.mem_support_pure_iff ..).1 hy]
omit [Cap] in
theorem ordered : Ordered := @fun _ Γ C Φ r => by
  refine ⟨fun z id => (z.2.1.task id).map order, fun bad x z y hy id B hB => ?_, fun bad i x z y hy id B hB => by beta_reduce; rw [own_task y hy]; exact hB,
    fun bad i id T B z _ y hy ne => ?_⟩
  · obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hB
    exact congrArg (Option.map order) (OnEngine.lawWith_leaves _ (carry_task z.1 x z.2.1) _ y' hy' id t ht)
  · beta_reduce
    rw [own_task y hy]
    dsimp only [wired] at hy
    split_ifs at hy
    · exact absurd (congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 hy)) ne
    rw [(PMF.mem_support_pure_iff ..).1 hy] at ne
    rcases ht : z.2.1.task id with _ | t
    · simp [ht] at ne
    simp only [Option.elim] at ne
    split at ne
    swap; · exact absurd rfl ne
    rename_i p hp
    beta_reduce at ne
    split_ifs at ne with q
    swap; · exact absurd rfl ne
    have : p.1 = t := by
      simp only [ht, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
      obtain ⟨_, -, _, -, rfl⟩ := hp; rfl
    rw [← q.2.1, this]; rfl
omit [Cap] in
theorem toSession_of (hD : Defers)
    (hR : ∀ [Cap] Γ τ C (Φ : Suite (setup Γ C)) r n (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ))), Γ.OnLines → RealTie r n B)
    (hI : ∀ [Cap] Γ τ C (Φ : Suite (setup Γ C)) r n (B : Adversary (scheme₂ Γ τ (deferred (wired Φ r))) (Forgery (types Γ))), Γ.OnLines → IdealTie r n B) :
    ToSession := @fun _ Γ τ C Φ r n A m q ok hC hS => by
  refine ⟨?_, reduce_counted⟩
  have h₁ := compiles (r := r) ok.1 hC (bounded (n := n) hS)
  have h₂ := MoulinUnaided.Engine.claimSharedDrawn _ _ _ (alarmedDraw (draw C τ n)) (rules r) (MoulinUnaided.EngineWire.naming limits _) (Game.OnWire.compile (coupled (n := n) (defer A)))
    (setup_ok ok.1 hC) (MoulinUnaided.matrix_names _ _ (setup_ok ok.1 hC)) (fits Γ C) (alarmed_right draw_right)
  rw [hD Γ τ _ n C A rfl]
  refine (hR Γ τ C Φ r n _ ok).trans ((real_game _).symm.le.trans (h₁.trans ((add_le_add_left h₂ _).trans (total_mono (A := A) ?_))))
  exact (ideal_game _).le.trans ((hI Γ τ C Φ r n _ ok).trans (sim_game _).symm.le)
end Glaze.Game.Joined.OnEngine.Wire.Squares
