import Block.Controls.Proof.WireRun
/-! # On real messages the resharing ends in a stored share, and the relay delivers -/
noncomputable section
namespace Block.Controls.Wire
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle Suite
open MoulinUnaided hiding Functions suite wireForgery
open Block.Wire (Functions suite wireForgery)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open scoped ENNReal

variable {f : Functions} {g : Table} {α β : Type}
def start (f : Functions) (s : Pair) : Cfg f :=
  ⟨⟨(), ({1, 3} : Finset ℕ).toList.map .corrupt⟩, fun _ => blank f, (.empty, s), .init _, fun _ => none⟩
theorem at_start (s) : At (start f s) [] [] 0 (blank f) (blank f) ((.empty, s), .init _, fun _ => none) :=
  ⟨good0, funext fun i => by simp [start, Log.Corrupt, bad], fun _ _ _ => by simp [start, Log.Started],
    fun _ _ _ => by simp [start, Log.Noted], nofun, rfl, rfl, rfl⟩
def wins (g : Table) (win : Goal (Real (protocol caps) (suite f)) β) (b : β) (c : Cfg f) : ℝ≥0∞ := fixed g (win b c) True
theorem game_eq (p : Net f α) (out : Option α → β) (win : Goal (Real (protocol caps) (suite f)) β) :
    fixed g ((wired (model caps)).game {1, 3} win fun _ => out <$> p.run) True =
      mean Stock.key fun s => mean (law g p (start f s)) fun r => wins g win (out r.1) r.2 := by
  rw [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => ?_)
  refine (congrArg (mean · _) (fixed_bind' g _ _)).trans ((mean_bind ..).trans ?_)
  show mean (fixed g ((out <$> p.run).serve _ (start f s))) _ = _
  rw [serve_map, fixed_map, mean_map]
  exact mean_congr _ fun r _ => mean_ind_true _
theorem Mix.lower {Ω} {μ : PMF Ω} {p : Net f α} {c} {E : Ω → Prop} {φ : Option α → Cfg f → ℝ≥0∞}
    (h : Mix g μ p c fun ω o c => E ω → φ o c = 1) : mean μ (fun ω => ind (E ω)) ≤ mean (law g p c) fun r => φ r.1 r.2 :=
  Mixes.le_mean (Mixes.mono h fun _ _ _ => le_of_ind)
theorem mix_moved {msg s} (hs : s ∈ Stock.key.support) (k : Key → Auth × Vec 5 ℤ → Net f α) (P : Keying → Keying → kit.Pub × Batch → Option α → Cfg f → Prop)
    (h : ∀ x x' χ c m l w T z, Short x' → Plain T → Unused l 32 1 → Before s 1 z → Idle m 1 → Holder m 2 1 (key g s x) x' (authOf s χ - x'.M) →
      At c (moves (key g s x)) [(2, 1, .key (key g s x)), (0, 0, .key (key g s x))] 2 (m, l) w (z, T) →
      Mix g blocks (k (key g s x) (authOf s χ - x'.M, dqOf (authOf s χ - x'.M) (conv x').1)) c (P x x')) :
    Mix g (draws s) (keygen >>= fun r => reshare r.1 >>= k r.1) (start f s)
      fun ω o c => (tr g msg s ω.1 ω.2.1 ω.2.2.2).Moves → P ω.1 ω.2.1 ω.2.2 o c := by
  refine Mix.bind ((mix_keygen (at_start s) rfl).mono fun x hx o c ⟨e, l, T, z, N, U, R, A⟩ => ⟨_, e, ?_⟩)
  by_cases ok : Stores true true g s x
  swap; · exact Must.mix fun _ _ _ _ M => absurd (stores hs hx M.1) ok
  rw [if_pos ok] at A
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  rw [Mix, law_bind]
  refine Mixes.bind (Mixes.mono (mix_reshare A N U R (keyed_holder ok) hM (Stock.key_short hs).1) fun x' _ ⟨o, c⟩ y => ?_)
  by_cases sh : Short x'
  swap; · exact .const fun _ _ _ _ M => absurd M.2 sh
  obtain ⟨e, m, l, w, T, z, N, U, R, I, H, A⟩ := y sh
  obtain rfl : o = _ := e
  exact Mixes.mono (h x x' χ c m l w T z sh N U R I H A) fun _ _ _ p _ => p

/-! ## The log -/
variable {c : Cfg f} {cmds notes i m w z} {k : Key}
theorem party {w : Log (Real (protocol caps) (suite f))} {j : ℕ} {P : ℕ → Prop} : w.Party j P ↔ P j :=
  ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨j, rfl, p⟩⟩
theorem At.protects (A : At c (cmds ++ moves k) notes i m w z) (h₁ : (0, 0, .key k) ∈ notes)
    (h : ∀ j n h new aux, (j, n, Command.reshare h new aux) ∉ cmds) : (wired (model caps)).Protects c.log false ⟨k, com 0⟩ := by
  refine ⟨.inr ⟨0, by simp [com], party.2 ⟨0, _, (A.started ..).2 (by simp; exact .inr rfl), (A.noted ..).2 h₁⟩⟩, fun x r => ?_⟩
  have : ∃ j, Good j ∧ x = ⟨k, com j⟩ := by
    induction r with
    | first => exact ⟨0, good0, rfl⟩
    | next _ a _ =>
      obtain ⟨aux, j, -, p⟩ := a
      obtain ⟨n, p⟩ := party.1 p
      rcases List.mem_append.1 ((A.started ..).1 p) with i | i
      · exact absurd i (h _ _ _ _ _)
      · simp only [List.mem_cons, Prod.mk.injEq, Command.reshare.injEq, List.not_mem_nil, reduceCtorEq, and_false, or_false] at i
        rcases i with ⟨-, -, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, -⟩ <;> exact ⟨2, good2, rfl⟩
  obtain ⟨j, G, rfl⟩ := this
  exact bears (e := id) G fun c p => by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
theorem mem_notes {w : Log (Real (protocol caps) (suite f))} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
theorem signed_of {w : Log (Real (protocol caps) (suite f))} {p : Session τ} {r : Request τ} {σ} (h : ∀ y, y ∈ w.notes p.i p.run ↔ y = .signature σ)
    (ok : Hop.eval g ((Real (protocol caps) (suite f)).verify () r.share.key r.msg σ)) : NoDraw (w.signed p r) ∧ Hop.eval g (w.signed p r) := by
  unfold Log.signed
  refine ⟨Hop.noDraw_bind (eval_mapM (g := g) _ fun y m => ?_).1 fun _ => Hop.noDraw_pure _, ?_⟩
  · obtain rfl := (h y).1 m; exact fun _ _ _ _ _ => trivial
  · rw [Hop.eval_bind, (eval_mapM _ fun y m => by obtain rfl := (h y).1 m; exact fun _ _ _ _ _ => trivial).2]
    exact ⟨_, List.mem_map.2 ⟨_, (h _).2 rfl, rfl⟩, ok⟩

theorem reshares : Reshares := fun f => by
  refine (random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]; rfl)
  rw [Nat.cast_one, one_mul, trial_draws]
  refine le_trans (mean_mono _ fun s hs => ?_) (game_eq (keygen >>= fun r => reshare r.1) _ _).ge
  rw [show (keygen >>= fun r => reshare r.1 : Net f _) = keygen >>= fun r => reshare r.1 >>= pure by simp only [bind_pure]]
  exact Mix.lower (φ := fun _ c => wins g moved () c) (mix_moved hs (fun _ => pure) (fun _ _ _ _ c => wins g moved () c = 1)
    fun x x' χ c m l w T z _ _ _ _ _ H A => Must.mix (Must.pure fun _ _ => by
      obtain ⟨n, e, -⟩ := H.stored
      refine (PMF.pure_apply ..).trans (if_pos (eq_true ?_).symm)
      exact ⟨_, At.protects (cmds := []) A (by simp) nofun, (A.noted ..).2 (by simp), _, by rw [A.state]; exact e, rfl⟩))
attribute [local irreducible] pickOf in
theorem reaches {msg} {E : Trial → Prop} (hE : ∀ r, E r → r.Passes) {win : Goal (Real (protocol caps) (suite f)) (Session τ × Request τ)}
    (hw : ∀ s x x' b c, let o := (⟨⟨key g s x, com 0⟩, 2, 4⟩, request 2 (key g s x) msg); E (tr g msg s x x' b) →
      Ended g msg s x b (c.log.Noted 2 4) c.shared.1 → fixed g ((wired (model caps)).delivered o c) = .pure True → wins g win o c = 1) :
    fixed g (E <$> trial msg) True ≤ fixed g ((wired (model caps)).game {1, 3} win (relay msg)) True := by
  rw [trial_draws]
  let F (k : Key) (r : Auth × Vec 5 ℤ) : Net f Key := sign k r.1 r.2 msg >>= fun y => do
    let _ ← go 2 4 (.inl (.coordinate (request 2 k msg))) .none; let _ ← go 2 4 (.inr (.last 0 y.1 y.2)) .none; pure k
  let out (o : Option Key) : Session τ × Request τ := (⟨⟨o.getD default, com 0⟩, 2, 4⟩, request 2 (o.getD default) msg)
  refine le_trans (mean_mono _ fun s hs => ?_) (game_eq (keygen >>= fun r => reshare r.1 >>= F r.1) out _).ge
  refine Mix.lower (φ := fun o c => wins g win (out o) c) (Mix.mono (mix_moved (msg := msg) hs F
    (fun x x' b o c => E (tr g msg s x x' b.2) → wins g win (out o) c = 1)
    fun x x' χ c m l w T z sh N U R I H A => ?_) fun _ _ _ _ h P => h (hE _ P).1 P)
  dsimp only [F]
  refine Mix.must ((mix_sign (χ := χ) A N U R I H (add_sub_cancel ..) fun n t h => by simp; omega).mono fun ω _ o c h => ?_)
  obtain ⟨κ, b⟩ := ω
  dsimp only at h ⊢
  by_cases P : E (tr g msg s x x' b)
  swap; · cases o; exacts [fun h => absurd h P, fun _ _ h => absurd h P]
  obtain ⟨⟨K, -⟩, p, hp, acc, bd⟩ := hE _ P
  obtain ⟨rfl, ⟨m, l⟩, ⟨z, T⟩, aft, A⟩ := h p hp
  have cv : coverOf true (authOf s χ) 0 b p.c = 0 := by
    have : (b.tries 0).errors row b.M.1 (loadOf (authOf s χ) 0 b).1 p.c (b.tries 0).mw (vOf (authOf s χ) 0 b p.c) = 0 :=
      (Try.errors_eq_zero ..).2 ⟨rfl, rfl, by rw [vOf_true]; exact acc⟩
    simp only [coverOf, tryCheck, this, Pi.zero_apply, mul_zero, sum_const_zero, if_true, cover_hides.1]
  have ok := @accepted _ _ g msg s x x' b p hs K hp bd
  have sum := reduce_sum (D := authOf s χ - x'.M) cv (Stock.key_short hs).1 (add_sub_cancel ..) sh
  rw [← sum] at ok
  simp only [Option.elim_some]
  refine must_go (m' := m.set 4 (Run.gathering (key g s x) msg)) (o := none) (nt := []) (acts := []) (x := .inl (.coordinate (request 2 (key g s x) msg)))
    A (.inl (by simp) nofun) (fun _ => rfl) hear_none rfl fun _ _ c A => must_go A .inr nofun hear_none (by
      simp only [Machine.step, set_runs]; exact run_gather _ _ _ _ hp (ok (Middle.blank g) _ fun _ => rfl)) fun _ _ c A => Must.pure fun _ => ?_
  generalize hσ : Sig.mk _ _ _ = σ at A
  have notes (y) : y ∈ c.log.notes 2 4 ↔ y = .signature σ := by rw [mem_notes, A.noted]; simp
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (A.corrupt ▸ party.1 q)⟩
  have st : c.log.Started 2 1 (cmd₁ (key g s x) true) := (A.started ..).2 (by simp [begun])
  have live : (wired (model caps)).Live c.log true ⟨⟨key g s x, com 0⟩, 2, 4⟩ (request 2 (key g s x) msg) := by
    refine ⟨A.corrupt ▸ good2.hon, (A.started ..).2 (by simp [begun]), ⟨Subset.rfl, le_rfl, fun j hj cl => ?_, .inl rfl⟩,
      bears (e := id) good2 fun x p => by_contra fun b => p (clean b), At.protects (cmds := [_, _, _, _]) A (by simp) (by simp),
      .next (c' := (2 : ℕ)) (new := com 2) .first ⟨.reshare 1 0 {0, 1} false, le_trans (show 2 ≤ #({0, 1} : Finset ℕ) by decide)
        (card_le_card (s := {0, 1}) fun j hj => mem_filter.2 ⟨hj, ?_⟩)⟩ (by simp [com]) (party.2 ⟨1, _, st, (A.noted ..).2 (by simp)⟩)⟩
    · obtain rfl : j = 2 := (mem_insert.1 hj).resolve_right fun e => cl.2 (party.2 (A.corrupt ▸ .inr (mem_singleton.1 e)))
      refine ⟨.inr (party.2 ⟨1, _, .inr ⟨_, st⟩, (A.noted ..).2 (by simp [request])⟩), fun p => ?_,
        party.2 ⟨3, (A.started ..).2 (by simp [begun])⟩, nofun⟩
      obtain ⟨n, p⟩ := party.1 p; simpa using (A.noted ..).1 p
    · rcases mem_insert.1 hj with rfl | hj
      · exact .inl (party.2 ⟨1, (A.started ..).2 (by simp [begun])⟩)
      · exact .inr fun h => h.2 (party.2 ⟨A.corrupt ▸ .inl (mem_singleton.1 hj), fun x => x.1⟩)
  obtain ⟨nd, ev⟩ := signed_of (g := g) (p := ⟨⟨key g s x, com 0⟩, 2, 4⟩) (r := request 2 (key g s x) msg) notes (by
    subst hσ; exact (congrArg (Hop.eval g) (via_self _)).mpr ((Hop.eval_bind g (call (Oracle.expandA _)) _).mpr (ok g (call <| Oracle.hash ·) fun _ => rfl)))
  refine hw s x x' b c P ⟨⟨κ, by rw [A.shared]; exact aft⟩, p, _, hp, by rw [← sum]; exact mem_notes.1 ((notes _).2 (congrArg _ hσ))⟩ ?_
  rw [Model.delivered, Hop.fixed_eval g (Hop.noDraw_bind nd fun _ => Hop.noDraw_pure _), Hop.eval_bind, Hop.eval_pure]
  exact congrArg _ (eq_true ⟨live, ev⟩)
theorem delivers : Delivers := fun f msg => by
  refine (sub_sub_cancel ..).trans_le ((random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]; rfl))
  rw [Nat.cast_one, one_mul]
  exact reaches (fun _ => id) fun _ _ _ _ _ _ _ e => by rw [wins, e]; exact PMF.pure_apply_self _
end Block.Controls.Wire
