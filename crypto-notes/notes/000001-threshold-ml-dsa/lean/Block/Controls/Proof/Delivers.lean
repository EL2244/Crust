import Block.Controls.Proof.Glue
import Common.Tools.RingRot
import Moulin.Cover.Main
/-! # The resharing ends in a stored share, and the new committee delivers a signature -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)
open Witness (pub_zero lift_zero)
open scoped ENNReal

variable {g : Table} {α : Type}
theorem ideal_eq : (protocol caps).ideal = edited caps (edit true true) := by
  funext bad i x z
  cases x
  · rfl
  · exact (id_map _).symm.trans (congrArg (· <$> _) (funext fun ⟨r, _⟩ => by cases r <;> rfl))
  · rfl
  · rfl
abbrev moves (k : Key) : List (ℕ × ℕ × Command τ) := [(0, 1, cmd₁ k false), (2, 1, cmd₁ k true), cmd₀]
def draws (s : Pair) : PMF (Keying × Keying × kit.Pub × Batch) :=
  (law₀ s).bind fun x => (law₁.bind fun x' => blocks.map (x', ·)).map (x, ·)
theorem trial_draws (msg) (E : Trial → Prop) : fixed g (E <$> trial msg) True =
    mean Stock.key fun s => mean (draws s) fun ω => ind (E (tr g msg s ω.1 ω.2.1 ω.2.2.2)) := by
  simp only [trial_eq, draws, blocks, mean_bind, mean_map]
theorem le_of_ind {p : Prop} {a : ℝ≥0∞} (h : p → a = 1) : ind p ≤ a := by
  by_cases x : p; exacts [(ind_pos x).trans_le (h x).ge, (ind_neg x).trans_le zero_le]
theorem Mix.lower {e Ω} {μ : PMF Ω} {p : Relay e α} {c} {E : Ω → Prop} {φ : Option α → Cfg e → ℝ≥0∞}
    (h : Mix g μ p c fun ω o c => E ω → φ o c = 1) : mean μ (fun ω => ind (E ω)) ≤ mean (law g p c) fun r => φ r.1 r.2 :=
  Mixes.le_mean (Mixes.mono h fun _ _ _ => le_of_ind)
/-- Key generation and the resharing, and then `f`. -/
theorem mix_moved {cov chk msg s} (hs : s ∈ Stock.key.support) (f : Key → Auth × Vec 5 ℤ → Relay (edit cov chk) α)
    (P : Keying → Keying → kit.Pub × Batch → Option α → Cfg (edit cov chk) → Prop)
    (h : ∀ x x' χ c m m' B z, x.M = authOf s χ → Short x' → Fresh B 32 → Before s 1 z → Idle m 1 → Holder m 2 1 (key g s x) x' (authOf s χ - x'.M) →
      At c (moves (key g s x)) [(2, 1, .key (key g s x)), (0, 0, .key (key g s x))] 2 m m' (z, B) →
      Mix g blocks (f (key g s x) (authOf s χ - x'.M, dqOf (authOf s χ - x'.M) (conv x').1)) c (P x x')) :
    Mix g (draws s) (keygen >>= fun r => reshare r.1 >>= f r.1) (start s)
      fun ω o c => (tr g msg s ω.1 ω.2.1 ω.2.2.2).Moves → P ω.1 ω.2.1 ω.2.2 o c := by
  refine Mix.bind ((mix_keygen (at_start s)).mono fun x hx o c ⟨e, m, B, z, F, R, I, A⟩ => ⟨_, e, ?_⟩)
  by_cases ok : Stores cov chk g s x
  swap; · exact Must.mix fun _ _ _ _ M => absurd (stores hs hx M.1) ok
  rw [if_pos ok] at A
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  rw [Mix, law_bind]
  refine Mixes.bind (Mixes.mono (mix_reshare A.2 F R A.1 hM (Stock.key_short hs).1) fun x' _ ⟨o, c⟩ y => ?_)
  by_cases sh : Short x'
  swap; · exact .const fun _ _ _ _ M => absurd M.2 sh
  obtain ⟨e, m, m', B, z, F, R, I, H, A⟩ := y sh
  obtain rfl : o = _ := e
  exact Mixes.mono (h x x' χ c m m' B z hM sh F R I H A) fun _ _ _ p _ => p
theorem At.protects_moved {e} {c : Cfg e} {k cmds notes i m w z} (A : At c (cmds ++ moves k) notes i m w z) (h₁ : (0, 0, .key k) ∈ notes)
    (h : ∀ j n h new aux, (j, n, Command.reshare h new aux) ∉ cmds) : (capped _ caps).Protects c.log false ⟨k, com 0⟩ :=
  A.protects (by simp) h₁ fun j n h' new aux i => by
    rcases List.mem_append.1 i with i | i
    · exact absurd i (h _ _ _ _ _)
    · simp only [List.mem_cons, Prod.mk.injEq, Command.reshare.injEq, List.not_mem_nil, reduceCtorEq, and_false, or_false] at i
      rcases i with i | i <;> exact ⟨i.2.2.1, i.2.2.2.1⟩
def movedOn (R : Resource) : Goal (upon caps R) Unit := fun _ g => pure (∃ key, (capped _ caps).Protects g.log false ⟨key, com 0⟩ ∧
  g.log.Noted 2 1 (.key key) ∧ ∃ x ∈ (g.state 2).stored 1, x.hold = ⟨key, com 2⟩)
theorem wins_pure {e β} {win : Goal (upon caps (edited caps e)) β} {b c} {p : Prop} (h : win b c = pure p) : wins g win b c = ind p := by
  rw [wins, h, ← mean_ind_true]; exact mean_pure ..
theorem reshares : Reshares := by
  suffices ∀ R, R = edited caps (edit true true) → chance [] Trial.Moves ≤ (capped (upon caps R) caps).adv (.random Oracle.law) {1, 3} (movedOn R) mover from
    this _ ideal_eq
  rintro _ rfl
  refine (random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]; rfl)
  rw [Nat.cast_one, one_mul, trial_draws]
  refine le_trans (mean_mono _ fun s hs => ?_) (game_eq' (keygen >>= fun r => reshare r.1) _ _).ge
  rw [show (keygen >>= fun r => reshare r.1 : Relay (edit true true) _) = keygen >>= fun r => reshare r.1 >>= pure by simp only [bind_pure]]
  exact Mix.lower (φ := fun _ c => wins g (movedOn _) () c) (mix_moved hs (fun _ => pure) (fun _ _ _ _ c => wins g (movedOn _) () c = 1)
    fun x x' χ c m m' B z _ _ _ _ _ H A => Must.mix (Must.pure fun _ _ => by
      obtain ⟨n, e, -⟩ := H.stored
      exact (wins_pure rfl).trans (ind_pos ⟨_, At.protects_moved (cmds := []) A (by simp) nofun, (A.noted ..).2 (by simp), _, A.state ▸ e, rfl⟩)))

/-! ## The signature -/
attribute [local irreducible] ranked hashPoint sampleInBall take in
theorem pick_spec {A mu w p} (h : Hop.eval g (pick (call <| Oracle.hash ·) A mu w) = some p) :
    ∃ j, p.offset = ranked A w j ∧ p.ct = take 48 (g (.hash (hashPoint A mu w j))) ∧ p.c = sampleInBall (g (.hash p.ct)) := by
  rw [pick, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each] at h
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨j, rfl, Hop.eval_map .., Hop.eval_map ..⟩
theorem app_unitAt (A : Mat) (j) : A.app (unitAt j) = column A j := by
  funext c
  simp only [Mat.app, ringMul, unitAt, column, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  simp
theorem lie_zero : lie 0 = 0 := Prod.ext (funext fun j => by simp [lie, group_zero]) rfl
theorem reduce_add (a b : Vec 5 Fq) : reduce (embed a + embed b) = a + b := by
  simpa [add_comm] using response_adds Bool (fun x => if x then b else a) (by simp)
theorem vOf_true {s χ} (b : Batch) (c) : vOf (authOf s χ) 0 b c =
    (linearForm c (cross row (b.tries 0).x s) (gram row s) : ℤ) + (b.tries 0).E + (b.tries 0).r :=
  Try.sum_test _ row_scales c (by rw [loadOf, lie_zero, add_zero]; exact add_sub_cancel ..)
theorem loadCheck_true {chk s χ} (b : Batch) : loadCheck chk (authOf s χ) 0 b = 0 := by
  simp [loadCheck, loadOf, lie_zero, keyError_load]
/-- With no cover left, the responses sum to `y + c s₁`. -/
theorem reduce_sum {cov K γ b x D c} {s : Pair} (h : coverOf cov K γ b c = 0) (hs : size s.1 ≤ 4) (hD : x.M.1 + D.1 = keyVec s) (hx : Short x) :
    reduce (sumOf cov K γ b x D c) = (nonce (b.tries 0)).1 + scale c (modq s.1) := by
  rw [sumOf, h, add_zero, reduce_add, dq_eq hs hD hx, add_assoc, ← scale_add, modq_sub]; congr 2; abel
theorem accepted_core (H : Bytes → Out) (rho A s msg) (y : Vec 5 Fq × Vec 6 Fq) (k : Fin 8192) :
    let pk := PK.of (rho, A) (image A s); let w₁ := bucket (offsetBy A (phase (A.app y.1 + y.2)) k); let c := Correct.challenge H pk msg w₁
    let z := y.1 + offsetVec k + scale c (modq s.1)
    size (centred z) < 524288 - 196 → size (centred (y.2 + scale c (modq s.2) - scale c (modq (low (image A s))))) ≤ 228350 →
      weight (hintsFor pk c z w₁) ≤ 55 → Correct.Accepted H pk msg (Correct.signature H pk msg w₁ z) := by
  have := honest_attempt H (rho, A) s msg Unit (fun _ => y) (fun _ => modq s.1) 2
    ![rot (k.val : ZMod 512) (column A 0), rot ((k.val / 512 : ℕ) : ZMod 512) (column A 1)] (offsetVec k) 0
    Empty (fun _ => Unit) nofun (nofun, 0, 0) (fun _ => Moulin.total (S := Fp) nofun (nofun, 0, 0)) nofun (by simp) (by decide) (by simp)
    (by simp [offsetVec, app_add, app_rot, app_unitAt]) (by simp) nofun
  have w : Correct.committed (n := 2) A (fun _ : Unit => y)
      ![rot (k.val : ZMod 512) (column A 0), rot ((k.val / 512 : ℕ) : ZMod 512) (column A 1)] = bucket (offsetBy A (phase (A.app y.1 + y.2)) k) := by
    have := packing_adds Unit (fun _ => phase (A.app y.1 + y.2)) (by simp)
    simp only [Correct.committed, offsetBy, Fin.sum_univ_two, this, add_assoc]; simp
  dsimp only at this
  rw [w] at this
  obtain ⟨e, this⟩ := this
  rw [e] at this
  simpa only [univ_unique, sum_singleton, add_zero, Correct.signature] using this
attribute [local irreducible] weight hintsFor size sampleInBall take nonce scale centred offsetVec bucket offsetBy phase in
theorem accepted {msg s x x' b p} (hs : s ∈ Stock.key.support) (K : (tr g msg s x x' b).Keeps) (hp : pickOf g (key g s x) b msg = some p)
    (B : (tr g msg s x x' b).Bounds p) {Z : Type} {V : Z → Type} (G : (z : Z) → V z) (hash : Bytes → Prog Z V Out) (h : ∀ y, Hop.eval G (hash y) = g (.hash y)) :
    let pk : PK := ⟨(key g s x).1, A0 g x, (key g s x).2⟩; let z := (nonce (b.tries 0)).1 + scale p.c (modq s.1) + offsetVec p.offset
    Hop.eval G (accepts hash 55 pk msg ⟨p.ct, z, hintsFor pk p.c z (bucket (offsetBy (A0 g x) (unpack (wOf g (key g s x) b 0)) p.offset))⟩) := by
  have hpk : (⟨(key g s x).1, A0 g x, (key g s x).2⟩ : PK) = .of (x.sd.rho, A0 g x) (image (A0 g x) s) := by
    rw [← reduceQ_maskedImage (A := A0 g x) (κ := x.κ) (Stock.key_short hs) K.1.2]; rfl
  obtain ⟨j, ho, hct, hc⟩ := pick_spec (A := A0 g x) (mu := Correct.mu (fun y => g (.hash y)) ⟨(key g s x).1, A0 g x, (key g s x).2⟩ msg)
    (w := phase ((A0 g x).app (nonce (b.tries 0)).1 + (nonce (b.tries 0)).2))
    (by rw [← hp]; simp only [pickOf, pickAt, Core.pickOn, digest, Hop.eval_bind, Hop.eval_call, Hop.eval_pure]; rfl)
  rw [hashPoint, ← ho, hpk] at hct
  obtain ⟨o, ct, c⟩ := p
  dsimp only at hct hc
  subst hct; subst hc
  have := accepted_core (fun y => g (.hash y)) x.sd.rho (A0 g x) s msg (nonce (b.tries 0)) o B.1 B.2.1 B.2.2
  rw [Correct.Accepted, Hop.fixed_eval _ (p := accepts call 55 _ _ _) fun _ _ _ _ => trivial] at this
  have := (PMF.mem_support_pure_iff _ _).1 ((congrArg PMF.support this).subset (Witness.mem_pure _))
  rw [hpk, unpack_w, add_right_comm]
  simp only [accepts, verify, recompute, digest, Hop.eval_bind, Hop.eval_pure, Hop.eval_call, h] at this ⊢
  exact of_eq_true this
theorem mem_notes {e} {w : Log (upon caps (edited caps e))} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
theorem eval_mapM {γ : Type} {f : γ → Prog Oracle Oracle.Answer Prop} (l : List γ) (h : ∀ y ∈ l, NoDraw (f y)) :
    NoDraw (l.mapM f) ∧ Hop.eval g (l.mapM f) = l.map fun y => Hop.eval g (f y) := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons y l ih =>
    obtain ⟨a, b⟩ := ih fun y m => h y (List.mem_cons_of_mem _ m)
    rw [List.mapM_cons]
    exact ⟨Hop.noDraw_bind (h y List.mem_cons_self) fun _ => Hop.noDraw_bind a fun _ => trivial, by simp only [Hop.eval_bind, b]; rfl⟩
theorem signed_of {e} {w : Log (upon caps (edited caps e))} {p : Session τ} {r : Request τ} {σ} (h : ∀ y, y ∈ w.notes p.i p.run ↔ y = .signature σ)
    (ok : Hop.eval g ((upon caps (edited caps e)).verify () r.share.key r.msg σ)) : NoDraw (w.signed p r) ∧ Hop.eval g (w.signed p r) := by
  unfold Log.signed
  refine ⟨Hop.noDraw_bind (eval_mapM (g := g) _ fun y m => ?_).1 fun _ => Hop.noDraw_pure _, ?_⟩
  · obtain rfl := (h y).1 m; exact fun _ _ _ _ _ => trivial
  · rw [Hop.eval_bind, (eval_mapM _ fun y m => by obtain rfl := (h y).1 m; exact fun _ _ _ _ _ => trivial).2]
    exact ⟨_, List.mem_map.2 ⟨_, (h _).2 rfl, rfl⟩, ok⟩
attribute [local irreducible] pick in
theorem run_gather {e i k msg b p n} {T : Type} {A : Acts T} (m : Machine) (Z z) (B : T) (hp : pickOf g k b msg = some p) :
    let pk : PK := ⟨k.1, g (.expandA k.1), k.2⟩; let y := reduce Z + offsetVec p.offset
    let σ : Sig := ⟨p.ct, y, hintsFor pk p.c y (bucket (offsetBy pk.A (unpack (wOf g k b 0)) p.offset))⟩
    Hop.eval (blank g) (accepts (ora <| .hash ·) 55 pk msg σ) →
    RunOn e g i A (m.gather n k msg 0 (wOf g k b 0) Z) z B = .pure (((none, [.signature σ]), m.set n none), z, B) := by
  intro pk y σ ok
  refine (run_ora ..).trans ((law_then (law_digest (fun _ _ => rfl) ..) _).trans ((law_then (law_pick (fun _ _ => rfl) ..) _).trans ?_))
  rw [pub_zero, add_zero, show Hop.eval g (pick _ _ _ _) = some p by
    rw [← hp, unpack_w]; simp only [pickOf, pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call]]
  refine (law_then (law_plain (g := g) (fun _ _ => rfl) (noDraw_assemble _ _ _ _ _ _ _) (plain_assemble _ _ _ _ _ _ _) _) _).trans ?_
  have y : liftVec (n := 5) kit.size.lift₁ (0 : Vec 5 Fp × Vec 6 Fp).1 0 = 0 := funext fun _ => lift_zero _
  simp only [assemble, add_zero, y, Hop.eval_bind, Hop.eval_pure]
  exact congrArg (fun o : Option Sig => PMF.pure (((none, o.toList.map (Note.signature (τ := τ))), m.set n none), z, B)) (if_pos ok)
variable (g) in
/-- The resource after the batch, and the signature that the coordinator noted. -/
def Ended (msg : Bytes) (s : Pair) (x : Keying) (b : Batch) (noted : Note τ → Prop) (z : Prep × Pair) : Prop :=
  (∃ κ, @After _ ⟨κ⟩ 2 1 (key g s x) b s z) ∧ ∃ p h, pickOf g (key g s x) b msg = some p ∧
    noted (.signature ⟨p.ct, (nonce (b.tries 0)).1 + scale p.c (modq s.1) + offsetVec p.offset, h⟩)
attribute [local irreducible] pickOf in
/-- At each table, the relay reaches each goal that follows from delivery and the last state, as often as an event that implies a pass. -/
theorem reaches {msg} {E : Trial → Prop} (hE : ∀ r, E r → r.Passes) {win : Goal (upon caps (edited caps (edit true true))) (Session τ × Request τ)}
    (hw : ∀ s x x' b c, let o := (⟨⟨key g s x, com 0⟩, 2, 4⟩, request 2 (key g s x) msg); E (tr g msg s x x' b) →
      Ended g msg s x b (c.log.Noted 2 4) c.shared.1 → fixed g ((capped _ caps).delivered o c) = .pure True → wins g win o c = 1) :
    fixed g (E <$> trial msg) True ≤ fixed g ((capped _ caps).game {1, 3} win (relay msg)) True := by
  rw [trial_draws]
  let f (k : Key) (r : Auth × Vec 5 ℤ) : Relay (edit true true) Key := sign 2 1 k r.1 r.2 msg 0 >>= fun y => do
    let _ ← go 2 4 (.inl (.coordinate (request 2 k msg))); let _ ← go 2 4 (.inr (.last 0 y.1 y.2.2)); pure k
  let out (o : Option Key) : Session τ × Request τ := (⟨⟨o.getD default, com 0⟩, 2, 4⟩, request 2 (o.getD default) msg)
  refine le_trans (mean_mono _ fun s hs => ?_) (game_eq' (keygen >>= fun r => reshare r.1 >>= f r.1) out _).ge
  refine Mix.lower (φ := fun o c => wins g win (out o) c) (Mix.mono (mix_moved (msg := msg) hs f
    (fun x x' b o c => E (tr g msg s x x' b.2) → wins g win (out o) c = 1)
    fun x x' χ c m m' B z hM sh F R I H A => ?_) fun _ _ _ _ h P => h (hE _ P).1 P)
  dsimp only [f]
  refine Mix.must ((mix_sign (K := authOf s χ) A F one_lt_two R I H (add_sub_cancel ..) fun n t h => by simp; omega).mono fun ω _ o c h => ?_)
  obtain ⟨κ, b⟩ := ω
  dsimp only at h ⊢
  replace h := h.1
  by_cases P : E (tr g msg s x x' b)
  swap; · cases o; exacts [fun h => absurd h P, fun _ _ h => absurd h P]
  obtain ⟨⟨K, -⟩, p, hp, acc, bd⟩ := hE _ P
  obtain ⟨rfl, m, z, B, aft, -, A⟩ := h p (loadCheck_true b) hp
  have cv : coverOf true (authOf s χ) 0 b p.c = 0 := by
    have : (b.tries 0).errors row b.M.1 (loadOf (authOf s χ) 0 b).1 p.c (b.tries 0).mw (vOf (authOf s χ) 0 b p.c) = 0 :=
      (Try.errors_eq_zero ..).2 ⟨rfl, rfl, by rw [vOf_true]; exact acc⟩
    simp only [coverOf, tryCheck, this, Pi.zero_apply, mul_zero, sum_const_zero, if_true, cover_hides.1]
  have ok := @accepted _ _ g msg s x x' b p hs K hp bd
  have sum := reduce_sum (D := authOf s χ - x'.M) cv (Stock.key_short hs).1 (add_sub_cancel ..) sh
  rw [← sum] at ok
  simp only [Option.elim_some]
  refine (yields_go (m' := m.set 4 (Run.gathering (key g s x) msg)) (o := none) (l := []) (x := .inl (.coordinate (request 2 (key g s x) msg))) A
    (.inl (by simp) nofun) rfl).bind fun _ A => (yields_go A .inr (by
      simp only [Machine.step, set_runs]; exact run_gather _ _ _ _ hp (ok (blank g) _ fun _ => rfl))).bind fun c A => Must.pure fun _ => ?_
  generalize hσ : Sig.mk _ _ _ = σ at A
  have notes (y) : y ∈ c.log.notes 2 4 ↔ y = .signature σ := by rw [mem_notes, A.noted]; simp
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (A.corrupt ▸ party.1 q)⟩
  have st : c.log.Started 2 1 (cmd₁ (key g s x) true) := (A.started ..).2 (by simp [begun])
  have live : (capped _ caps).Live c.log true ⟨⟨key g s x, com 0⟩, 2, 4⟩ (request 2 (key g s x) msg) := by
    refine ⟨A.corrupt ▸ good2.hon, (A.started ..).2 (by simp [begun]), ⟨Subset.rfl, le_rfl, fun j hj cl => ?_, .inl rfl⟩,
      bears good2 fun x p => by_contra fun b => p (clean b), At.protects_moved (cmds := [_, _, _, _]) A (by simp) (by simp),
      .next (c' := (2 : ℕ)) (new := com 2) .first ⟨.reshare 1 0 {0, 1} false, le_trans (show 2 ≤ #({0, 1} : Finset ℕ) by decide) (card_le_card (s := {0, 1}) fun j hj => mem_filter.2 ⟨hj, ?_⟩)⟩
        (by simp [com]) (party.2 ⟨1, _, st, (A.noted ..).2 (by simp)⟩)⟩
    · obtain rfl : j = 2 := (mem_insert.1 hj).resolve_right fun e => cl.2 (party.2 (A.corrupt ▸ .inr (mem_singleton.1 e)))
      refine ⟨.inr (party.2 ⟨1, _, .inr ⟨_, st⟩, (A.noted ..).2 (by simp [request])⟩), fun p => ?_,
        party.2 ⟨3, (A.started ..).2 (by simp [begun])⟩, nofun⟩
      obtain ⟨n, p⟩ := party.1 p; simpa using (A.noted ..).1 p
    · rcases mem_insert.1 hj with rfl | hj
      · exact .inl (party.2 ⟨1, (A.started ..).2 (by simp [begun])⟩)
      · exact .inr fun h => h.2 (party.2 ⟨A.corrupt ▸ .inl (mem_singleton.1 hj), fun x => x.1⟩)
  obtain ⟨nd, ev⟩ := signed_of (g := g) (p := ⟨⟨key g s x, com 0⟩, 2, 4⟩) (r := request 2 (key g s x) msg) notes (by
    subst hσ; exact (Hop.eval_bind g (call (Oracle.expandA _)) _).mpr (ok g (call <| Oracle.hash ·) fun _ => rfl))
  refine hw s x x' b c P ⟨⟨κ, by rw [A.shared]; exact aft⟩, p, _, hp, by rw [← sum]; exact mem_notes.1 ((notes _).2 (congrArg _ hσ))⟩ ?_
  rw [Model.delivered, Hop.fixed_eval g (Hop.noDraw_bind nd fun _ => Hop.noDraw_pure _), Hop.eval_bind, Hop.eval_pure]
  exact congrArg _ (eq_true ⟨live, ev⟩)
theorem delivers : Delivers := fun msg => by
  suffices ∀ R, R = edited caps (edit true true) → chance msg Trial.Passes ≤
    (capped (upon caps R) caps).adv (.random Oracle.law) {1, 3} (capped _ caps).delivered (relay msg) from
    (sub_sub_cancel ..).trans_le (this _ ideal_eq)
  rintro _ rfl
  refine (random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]; rfl)
  rw [Nat.cast_one, one_mul]
  exact reaches (fun _ => id) fun _ _ _ _ _ _ _ e => by rw [wins, e]; exact PMF.pure_apply_self _
end Block.Controls
