import Refine.PingoHelped.Proof.Ahead.Frame
import Refine.PingoHelped.Proof.Steps.Frame
/-! # Helpers ahead: the frame of a step of a block -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open Holder (put blocking)
variable {Γ : Family} {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live : engine.Engine → ℕ → Prop} {z : Sizes} {r : Ready}

/-- The state of a block reads the name, the powers and tr alone. -/
theorem BlockIs.move {r' : Ready} (e1 : r'.x.pid = r.x.pid) (e2 : r'.x.μ = r.x.μ) (e3 : r'.tr = r.tr) {b u y} (h : BlockIs H O r b u y) :
    BlockIs H O r' b u y := by
  obtain ⟨⟨pid, _, _, μ, _, _⟩, tr, _⟩ := r'
  dsimp only at e1 e2 e3
  subst e1 e2 e3
  cases u <;> cases y <;> exact h
theorem BlockIs.used {b y} (h : BlockIs H O r b .Used y) : y = .used := by cases y <;> first | rfl | exact h.elim
theorem BlockIs.of_used {b u} (h : BlockIs H O r b u .used) : u = .Used := by cases u <;> first | rfl | exact h.elim
theorem put_put (b y y') : put (put r b y) b y' = put r b y' := by simp [put]
theorem ReadyIs.lengths {q} (h : ReadyIs key H O z r q) : q.pool.blocks.val.length = H.Z.series * H.Z.blocks ∧ r.x.blocks.length = H.Z.series * H.Z.blocks ∧
    q.pool.series.val.length = H.Z.series ∧ r.x.series.length = H.Z.series := by
  obtain ⟨s, ⟨-, -, -, -, -, p6, p7, p8, -⟩, -⟩ := h
  have := p8 s
  exact ⟨p7.trans this.2, this.2, p6.trans this.1, this.1⟩
/-- A block of a ready pool takes a new state. -/
theorem ReadyIs.put {q} (h : ReadyIs key H O z r q) (b : ℕ) {u y} (hu : BlockIs H O r b u y) (w) (hw : w.val = q.pool.blocks.val.set b u) :
    ReadyIs key H O z (put r b y) { q with pool := { q.pool with blocks := w } } := by
  have l := h.lengths
  obtain ⟨s, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩, rest⟩ := h
  refine ⟨s, ⟨p1, p2, p3, p4, p5, p6, by simp [hw, Holder.put, l.1, l.2.1], fun a => ⟨(p8 a).1, by simp [Holder.put, l.2.1]⟩, p9, fun i v hv => ?_⟩, rest⟩
  dsimp only at hv
  rw [hw] at hv
  refine BlockIs.move (r := r) rfl rfl rfl ?_
  by_cases e : b = i
  · subst e
    have lt : b < q.pool.blocks.val.length := by simpa using (List.getElem?_eq_some_iff.1 hv).1
    obtain rfl : u = v := by simpa [List.getElem?_set_self lt] using hv
    rwa [show (Holder.put r b y).x.blocks[b]! = y by simp [Holder.put, show b < r.x.blocks.length by omega]]
  · rw [show (Holder.put r b y).x.blocks[i]! = r.x.blocks[i]! by simp [Holder.put, List.getElem?_set_ne e]]
    exact p10 i v (by simpa [List.getElem?_set_ne e] using hv)
/-- The same for a series. -/
theorem ReadyIs.series {q} (h : ReadyIs key H O z r q) (n : ℕ) {u y} (hu : SeriesIs H r.x.pid r.x.μ n u y) (w) (hw : w.val = q.pool.series.val.set n u) :
    ReadyIs key H O z { r with x := { r.x with series := r.x.series.set n y } } { q with pool := { q.pool with series := w } } := by
  have l := h.lengths
  obtain ⟨s, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩, rest⟩ := h
  refine ⟨s, ⟨p1, p2, p3, p4, p5, by simp [hw, l.2.2.1, l.2.2.2], p7, fun a => ⟨by simp [l.2.2.2], (p8 a).2⟩, fun i v hv => ?_,
    fun i v hv => BlockIs.move (r := r) rfl rfl rfl (p10 i v hv)⟩, rest⟩
  dsimp only at hv ⊢
  rw [hw] at hv
  by_cases e : n = i
  · subst e
    have lt : n < q.pool.series.val.length := by simpa using (List.getElem?_eq_some_iff.1 hv).1
    obtain rfl : u = v := by simpa [List.getElem?_set_self lt] using hv
    rwa [show (r.x.series.set n y)[n]! = y by simp [show n < r.x.series.length by omega]]
  · rw [show (r.x.series.set n y)[i]! = r.x.series[i]! by simp [List.getElem?_set_ne e]]
    exact p9 i v (by simpa [List.getElem?_set_ne e] using hv)
/-- take reads the number of a block and leaves it used up. -/
theorem take_spec {q} (hq : ReadyIs key H O z r q) {rd s} (h : Left rd s) : blocks.take q rd ⦃ y q' rd' => rd'.b = rd.b ∧
    if s.length < 2 then y = .Err .Malformed ∧ q' = q else if r.x.blocks.length ≤ number (s.take 2) then y = .Err .Refused ∧ q' = q else
      ∃ b u, y = .Ok (b, u) ∧ b.val = number (s.take 2) ∧ Left rd' (s.drop 2) ∧ BlockIs H O r b.val u r.x.blocks[b.val]! ∧
        ReadyIs key H O z (put r b.val .used) q' ∧ q'.pool.blocks.val[b.val]? = some .Used ⦄ := by
  have l := hq.lengths
  unfold blocks.take
  step with number_spec' h as ⟨y, r1, hy⟩
  obtain ⟨hb, ⟨b, _, l2, ⟨⟩, rfl, eb, lf⟩ | ⟨-, e, -⟩ | ⟨l2, rfl, rfl⟩⟩ := hy.cases
  · simp only [branch_ok, bind_tc_ok]
    split
    · refine (spec_ok _).2 ⟨hb, ?_⟩
      rw [if_neg (by omega), if_pos (by scalar_tac)]; exact ⟨rfl, rfl⟩
    have lt : b.val < q.pool.blocks.val.length := by scalar_tac
    step as ⟨u, back, hu, hback⟩
    refine ⟨hb, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨b, u, rfl, eb, lf, hq.2.1.2.2.2.2.2.2.2.2.2 b.val u (by rw [hu]; exact List.getElem?_eq_getElem _),
      hq.put b.val (u := .Used) (y := .used) trivial _ (by simp [hback]), by simp [hback, lt]⟩
  · cases e
  · simp only [branch_err, bind_tc_ok, residual_err, spec_ok]
    exact ⟨rfl, by rw [if_pos l2]; exact ⟨rfl, rfl⟩⟩

/-- What a step of block b leaves, where it first changes the pool to r'. -/
def After (key : glaze_helped.key.Key) (H : Holder Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) (r' : Ready) (b : ℕ)
    (a : core.result.Result (alloc.vec.Vec U8) Abort × pool.Pool) : Except Abort ((Bytes × Block) × Bytes) → Prop
  | .ok v => ∃ out, a.1 = .Ok out ∧ bytes out.val = v.1.1 ∧ Stands key H O live a.2 (.ready (put r' b v.1.2))
  | .error e => a.1 = .Err e ∧ Stands key H O live a.2 (.ready (put r' b .used))
theorem block_frame_g {p : pool.Pool} {q} (hk : p.key.val = key) (hz : IsSizes p.z Γ H.Z) (hq : ReadyIs key H O p.z r q) (req : Slice U8)
    (g : Ready → ℕ → Ready) (f : Ready → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × blocks.Block) Abort × pool.Ready × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × pool.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q }))
    (go : ∀ (b : Usize) u q' rd s, b.val < H.Z.series * H.Z.blocks → Left rd s → s = (bytes req.val).drop 2 → 2 ≤ req.length →
      BlockIs H O r b.val u r.x.blocks[b.val]! → ReadyIs key H O p.z (put r b.val .used) q' → q'.pool.blocks.val[b.val]? = some .Used →
      Runs (k (.Ok (b, u), q', rd)) (f r b.val r.x.blocks[b.val]! s).run (After key H O live (g r b.val) b.val)) :
    Runs (wire.Reader.new req >>= fun rd => blocks.take q rd >>= k) (blocking g f (bytes req.val) (.ready r)) (Gave (Stands key H O live)) := by
  have l := hq.lengths
  refine Runs.step (spec_mono (reader_new_spec req) fun rd ⟨_, h0⟩ => Runs.step (spec_mono (take_spec hq h0) ?_))
  rintro ⟨y, q', r'⟩ ⟨-, h⟩
  simp only [Holder.blocking]
  split_ifs at h ⊢ with h1 h2
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hz, hq⟩
  · obtain ⟨rfl, rfl⟩ := h
    rw [err]; exact Runs.ok ⟨rfl, hk, hz, hq⟩
  obtain ⟨b, u, rfl, hb, lf, hu, h3, h4⟩ := h
  rw [← hb] at h2 ⊢
  have run := go b u q' r' _ (by omega) lf rfl (by simp at h1; show 2 ≤ req.val.length; omega) hu h3 h4
  rcases hy : (f r b.val r.x.blocks[b.val]! ((bytes req.val).drop 2)).run with _ | (e | v) <;> rw [hy] at run
  · exact run
  · exact spec_mono run fun a e => ⟨by rw [e.1]; rfl, e.2⟩
  · exact spec_mono run fun a ⟨out, e1, e2, e3⟩ => ⟨by rw [e1]; exact e2, e3⟩

/-- The same for a step that changes its block alone: its reply with a new state of the block, or its refusal. -/
def Left' (H : Holder Γ) (O : Outside) (p : pool.Pool) (q : pool.Ready) (r : Ready) (b : ℕ)
    (a : core.result.Result (alloc.vec.Vec U8) Abort × pool.Pool) : Except Abort ((Bytes × Block) × Bytes) → Prop
  | .ok v => ∃ out u w, a = (.Ok out, { p with stage := .Ready { q with pool := { q.pool with blocks := w } } }) ∧ bytes out.val = v.1.1 ∧
      w.val = q.pool.blocks.val.set b u ∧ BlockIs H O r b u v.1.2
  | .error e => a = (.Err e, { p with stage := .Ready q })
theorem block_frame {p : pool.Pool} {q} (hk : p.key.val = key) (hz : IsSizes p.z Γ H.Z) (hq : ReadyIs key H O p.z r q) (req : Slice U8)
    (f : Ready → ℕ → Block → P (Bytes × Block))
    (k : core.result.Result (Usize × blocks.Block) Abort × pool.Ready × wire.Reader → Result (core.result.Result (alloc.vec.Vec U8) Abort × pool.Pool))
    (err : ∀ e q r, k (.Err e, q, r) = ok (.Err e, { p with stage := .Ready q }))
    (go : ∀ (b : Usize) u q' rd s, b.val < H.Z.series * H.Z.blocks → Left rd s → s = (bytes req.val).drop 2 → 2 ≤ req.length →
      BlockIs H O r b.val u r.x.blocks[b.val]! → ReadyIs key H O p.z (put r b.val .used) q' → q'.pool.blocks.val[b.val]? = some .Used →
      Runs (k (.Ok (b, u), q', rd)) (f r b.val r.x.blocks[b.val]! s).run (Left' H O p q' r b.val)) :
    Runs (wire.Reader.new req >>= fun rd => blocks.take q rd >>= k) (blocking (fun r _ => r) f (bytes req.val) (.ready r))
      (Gave (Stands key H O live)) := by
  refine block_frame_g hk hz hq req _ f k err fun b u q' rd s h1 h2 h3 h4 h5 h6 h7 => (go b u q' rd s h1 h2 h3 h4 h5 h6 h7).mono ?_
  rintro a (e | v) - h
  · cases h; exact ⟨rfl, hk, hz, h6⟩
  · obtain ⟨out, u', w, rfl, e, hw, hu⟩ := h
    exact ⟨out, rfl, e, hk, hz, put_put (r := r) b.val .used v.1.2 ▸ h6.put b.val (hu.move rfl rfl rfl) w hw⟩
/-- A stage that is not ready refuses and stays. -/
theorem unready {p : pool.Pool} {s} (h : Stands key H O live p s) (hp : ∀ a, p.stage ≠ .Ready a) (g f req) :
    Runs (ok (.Err .Refused, p)) (blocking g f req s) (Gave (Stands key H O live)) := by
  have := h.2.2
  cases s <;> first | exact Runs.ok ⟨rfl, h⟩ | skip
  cases e : p.stage <;> rw [e] at this <;> first | exact this.elim | exact (hp _ e).elim
theorem Stands.ready {p : pool.Pool} {s q} (h : Stands key H O live p s) (e : p.stage = .Ready q) : ∃ r, s = .ready r ∧ ReadyIs key H O p.z r q := by
  have := h.2.2
  rw [e] at this
  cases s <;> first | exact this.elim | exact ⟨_, rfl, this⟩

variable [glaze_helped.Ext] (c : Ctx key H O live) (hz : IsSizes z Γ H.Z)
include c hz
theorem own_values_spec {q} (hq : ReadyIs key H O z r q) (s : Usize) (hs : s.val < H.Z.series) :
    blocks.own_values key q s ⦃ o => OwnIs H r.x.pid r.x.μ s.val o ⦄ := by
  have k := hq.2.1.2.2.2.2.1
  unfold blocks.own_values
  rw [parts_eq', bind_tc_ok]
  refine spec_bind (screens_spec (c.rigged hz) k s) fun a ha => spec_bind (of_series_spec (c.rigged hz) k s hs a ha) ?_
  rintro ⟨x, y⟩ h
  exact (spec_ok _).2 ⟨h, ha⟩
theorem among_spec (hs : Signs H.rig) : blocks.among z key.place ⦃ w a => Is w H.among ∧ H.τ.byte a.val = H.amongL ⦄ := by
  have f := c.c.facts; have n := hz.2.2.2.2.2.1; have pl := c.place
  have hs' : H.K.j.val < Γ.row.active := hs
  unfold blocks.among
  step with weights_spec (c.rigged hz) z.signers (by omega) (by rw [n]; exact hs') as ⟨v, h1, h2⟩
  have h1' : v.val.length = z.signers.val := h1
  step as ⟨w, hw⟩
  step with lagrange_spec H.rig f.2.2.2.1 z.signers key.place (by omega) pl as ⟨a, ha⟩
  rw [getElem!_pos _ _ (by show H.K.j.val < _; omega), n] at h2
  rw [n] at ha
  exact ⟨by rw [hw]; simpa only [pl, Holder.among] using h2, ha⟩
omit hz in
theorem turn_eq (b : ℕ) : H.key.turn b = 0 := by rw [Signer.turn, c.active.2.2.2, Nat.mod_one]
omit hz in
/-- The one turn of a pool. -/
theorem turn_zero : glaze_helped.session.turn_of key 0#usize ⦃ r =>
    Res (fun t _ => key.turns.val[0]? = some (some t)) r ((H.K.part 0).elim (.error .Refused) .ok) ⦄ := by
  have := turn_of_spec c.c 0#usize
  rw [turn_eq c] at this
  exact this
omit [glaze_helped.Ext] c hz in
theorem staged_spec (vw : Digest) (k : U8) : blocks.staged vw k ⦃ v => bytes v.val = bytes vw.val ++ [byte k] ⦄ := by
  have big := @usize_big
  unfold blocks.staged
  step as ⟨s, hs⟩
  step as ⟨v, hv⟩
  have : v.val.length = 64 := by simp [hv, hs]
  step as ⟨w, hw⟩
  simp [hw, hv, hs, bytes]

end Refine.PingoHelped.Ahead
