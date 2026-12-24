import Refine.Nunatak.Proof.Whole.HonestRare
import Refine.Nunatak.Proof.Joins.Served
import Refine.Nunatak.Witness.Whole
/-! # An honest batch is kept with a chance above 0 -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical Function
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Alive)

variable {α β : Type}
/-- Some run with draws of a chance above 0 meets P. -/
def Some' (P : α → Prop) : world.Prog α → Prop
  | .ret a => P a
  | .draw l k => ∃ b ∈ l.support, Some' P (k b)
  | .ask .. => False
theorem some_of_leaves {P : α → Prop} {p : world.Prog α} (h : Leaves P p) : Some' P p := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact ⟨_, l.support_nonempty.choose_spec, ih _ (h _)⟩
  | ask x => exact x.elim
theorem some_bind {P : β → Prop} {p : world.Prog α} {f : α → world.Prog β} (h : Some' (fun a => Some' P (f a)) p) :
    Some' P (p >>= f) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact h.imp fun b x => ⟨x.1, ih b x.2⟩
  | ask x => exact x.elim
theorem pr_pos {P : α → Prop} {p : world.Prog α} (h : Some' P p) : 0 < world.Pr (P <$> p) := by
  refine ENNReal.toReal_pos (show Code.odds _ ≠ 0 from ?_) (PMF.apply_ne_top _ _)
  induction p with
  | ret a => rw [Code.odds_ret, eq_true (show P a from h)]; simp
  | draw l k ih =>
    obtain ⟨b, hb, x⟩ := h
    rw [Code.odds_draw]
    exact fun z => mul_ne_zero hb (ih b x) (ENNReal.tsum_eq_zero.1 z b)
  | ask x => exact x.elim
variable {Y : Scene} {plan : nunatak.engine.Plan} {m : Plan}
/-- With keys that differ, some run keeps the batch with no loss. -/
theorem some_inTurn (alive : Alive Y.K) (idle : Y.c.active = false) (hp : IsPlan plan m) (ok : m.Ok) (old : m.old = [])
    (apart : ∀ n₁ n₂, (keysAt Y ⟨m, n₁, n₂⟩).Nodup) : Some' (fun r => Noted' plan m r.1.1 r.1.2 ∧ ¬ Off r.2)
      (((inTurn plan m.roles).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) noBooks).serve Y.host firstU) := by
  have lp := planBytes_length ok old
  have move {B u} {x : Move} {f : x.Reply → Net Bool} {P} (h : Some' (fun r => Some' P
      (((f r.1.1).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) r.1.2).serve Y.host r.2)) (Y.above x B u)) :
      Some' P (((play' x >>= f).serve (relay Y.c Y.C.O.mac (Y.K.a, image Y.K.a.2 Y.K.s)) B).serve Y.host u) := by
    rw [serve_seq, play', serve_call, serve_seq]; exact some_bind h
  have said {len prog B u} {Φ : Bytes → Books → U → Prop} (l : len < 2 ^ 30) (h : Passes Y prog B u Φ) :=
    leaves_drawn alive idle (p := m.roles 1) (Ψ := fun a B u => ∃ x, a = some (.ok x) ∧ Φ x B u) l (h.mono fun a B u x => ⟨a, rfl, x⟩)
  refine move (some_of_leaves (Delivery.leaves_mono (said (len := plan.old.val.length) (by rw [no_old hp old]; norm_num)
    (passes_begin hp ok old (fun a _ => not_at' idle _ a) (fun _ => rfl) rfl calm_first rfl clean_first)) ?_))
  rintro ⟨⟨_, B⟩, u⟩ ⟨_, rfl, n₁, rfl, s₁, s₂, n, c, z, w⟩
  obtain ⟨B', F, e, j⟩ := join_eq hp ok old (fun a _ => not_at' idle _ a) s₁ s₂ n c z w
  obtain ⟨n₂, ne⟩ := exists_ne n₁
  have l := slice_spec (y := planBytes m ++ b32Bytes n₁) (by rw [List.length_append, b32Bytes_length]; omega)
  refine move ?_
  change Some' _ ((shown <$> play Y.c (Y.K.a, image Y.K.a.2 Y.K.s) _ _ B _ >>= spare B).serve Y.host u)
  rw [serve_seq, serve_map, serve_play, if_pos ⟨l.2, alive, fun x => by rw [idle] at x; cases x.1⟩, l.1, e]
  refine ⟨n₂, PMF.mem_support_uniformOfFintype _, some_of_leaves (leaves_spare' (some_of_leaves (Delivery.leaves_mono
    (goes_rest (rq := ⟨m, n₁, n₂⟩) hp ok old alive idle (j n₂)) fun _ x => ⟨⟨x.1, x.2.full⟩, (x.2.tidy (.inl idle) ne.symm (apart ..)).on⟩)))⟩

/-- A stream of the byte b. -/
def flat (b : Fin 256) : mldsa.keccak.Stream := ⟨Std.Array.repeat 25#usize (UScalar.ofNatCore (b.val * 72340172838076673)
  (show _ < 2 ^ 64 by omega)), 8#usize, 0#usize, 0#usize⟩
theorem flat_gives (b : Fin 256) : Mldsa.Gives (flat b) (fun _ => b) 0 := by
  refine ⟨⟨show 0 < 8 by decide, show 8 % 8 = 0 by decide, show 8 ≤ 200 by decide⟩, show 0 ≤ 24 by decide, show 0 ≤ 8 by decide,
    Mldsa.st (flat b).state, 0, fun j => ?_, rfl, rfl⟩
  have : Fips204.Keccak.keccakP ((flat b).rounds).val = id := funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A
  rw [this, Function.iterate_id]
  have l : j % (flat b).rate.val < 8 := Nat.mod_lt _ (show 0 < 8 by decide)
  exact (by decide +kernel : ∀ b : Fin 256, ∀ m < 8, b = Fips204.Keccak.readByte (Mldsa.st (flat b).state) m) b _ l
/-- The byte of each stream: the salt's, the link key's under the key 0 and under others, and 255. -/
def byteOf (k l : Bytes) : Fin 256 := if l.length = 12 then 1 else if l.length = 16 then if k = b32Bytes 0 then 3 else 4 else 255
@[reducible] def flatExt (O : Oracles) : nunatak.Ext :=
  { onesExt O with hash_stream := fun k _ l _ => ok (flat (byteOf (bytes k.val) (bytes l.val))) }
theorem runs_restream {X : nunatak.Ext} {O : Oracles} (R : @Refine.Nunatak.Runs X O) (f) : @Refine.Nunatak.Runs { X with hash_stream := f } O :=
  @Refine.Nunatak.Runs.mk { X with hash_stream := f } O R.1 R.2 R.3 R.4 R.5 R.6 R.7 R.8 R.9
theorem flat_outside_at {e : B32 ≃ GF} (h : IsBits e) (O : Oracles) :
    ∃ C : Outside, C.Fw = recordsFrom e (fun k _ l _ _ => byteOf k l) O := by
  have R : @Refine.Nunatak.Runs (flatExt O) O := runs_restream (ones_runs O) _
  have points (k s : Bytes) (i : Signer) (n : ℕ) : Pointed fun _ => byteOf k (labelOf "coins" i) := by
    rw [show byteOf k (labelOf "coins" i) = 255 by fin_cases i <;> rfl]; exact ones_pointed
  obtain ⟨C, -, -, x⟩ := outside_of h (atop_runs someTables noPlan _ O.mac [] R) (atop_defined someTables noPlan _ _ [] R
    (str := fun k _ l _ _ => byteOf k l) (fun _ _ _ _ => (WP.spec_ok _).2 (flat_gives _)) points (coinWords_made bodies (flatExt O)))
    (str := fun k _ l _ _ => byteOf k l) (fun _ _ _ _ => (WP.spec_ok _).2 (flat_gives _)) points
  exact ⟨C, x⟩
theorem flat_outside (O : Oracles) : ∃ (C : Outside) (e : B32 ≃ GF), C.Fw = recordsFrom e (fun k _ l _ _ => byteOf k l) O :=
  isBits.elim fun e h => (flat_outside_at h O).elim fun C x => ⟨C, e, x⟩
theorem flat_keys (e : B32 ≃ GF) (O : Oracles) (s : Sid) (c : B32) : let F := recordsFrom e (fun k _ l _ _ => byteOf k l) O
    (keysOf 0 (F 0 s).1 ++ keysOf 1 (F 1 s).1 ++ keysOf 2 (F c s).1).Nodup := by
  have one : b32Bytes 1 ≠ b32Bytes 0 := fun y => one_ne_zero (b32Bytes_inj y)
  have link (k) : byteOf k (Labels.ascii Labels.Label.linkMac.text) = if k = b32Bytes 0 then 3 else 4 := rfl
  show List.Nodup [Labels.bitsAt (fun _ => byteOf (b32Bytes 0) (Labels.ascii Labels.Label.linkMac.text)) 0 256,
    Labels.bitsAt (fun _ => byteOf (b32Bytes 1) (Labels.ascii Labels.Label.linkMac.text)) 0 256, Labels.bitsAt (fun _ => 1) 0 256,
    Labels.bitsAt (fun _ => 255) 0 256]
  rw [link, link, if_pos rfl, if_neg one]
  exact List.Nodup.of_map (fun f => (f 0, f 1, f 2)) (by decide)
theorem apart_of {e O} {rq : Request} (idle : Y.c.active = false) (x : Y.C.Fw = recordsFrom e (fun k _ l _ _ => byteOf k l) O)
    (a : Y.k (rq.plan.roles (lacking 0)) = 0) (b : Y.k (rq.plan.roles (lacking 1)) = 1) : (keysAt Y rq).Nodup := by
  have key (p) : Y.key p = Y.k p := if_pos (hidden_all idle p)
  simp only [keysAt, Scene.seed, key, a, b, x]
  exact flat_keys e O _ _
theorem pr_swap {p : world.Prog α} {q : world.Prog β} {E : α → Prop} {F : β → Prop}
    (h : world.Pr ((¬ E ·) <$> p) ≤ world.Pr ((¬ F ·) <$> q)) : world.Pr (F <$> q) ≤ world.Pr (E <$> p) := by
  have n₁ := Env.pr_not world.env (E <$> p)
  have n₂ := Env.pr_not world.env (F <$> q)
  rw [Functor.map_map] at n₁ n₂
  exact (sub_le_sub_iff_left 1).1 (n₁.symm.le.trans (h.trans n₂.le))
theorem kept_pos {C : Outside} {e O} (x : C.Fw = recordsFrom e (fun k _ l _ _ => byteOf k l) O) (T h) (hp : IsPlan plan m)
    (ok : m.Ok) (old : m.old = []) : 0 < world.Pr ((fun r : Ending => Noted' plan m r.2.1.1.2 r.2.1.2 ∧ ¬ Off r.2.2) <$>
      onTables C T ⟨0, false⟩ h (network 0 0 (inTurn plan m.roles))) := by
  refine pr_pos ?_
  rw [onTables_eq]
  let k : Party → PairKey := fun p => if p = m.roles (lacking 0) then 0 else 1
  obtain ⟨s, hs⟩ := Stock.key.support_nonempty
  refine ⟨k, PMF.mem_support_uniformOfFintype _, 0, PMF.mem_support_uniformOfFintype _, s, hs, some_bind (p := .ret _) ?_⟩
  simp only [Some', network, via_pure, pure_bind, serve_map, bind_map_left]
  exact some_bind (some_inTurn (Y := scene C T ⟨0, false⟩ h (_, k, 0)) Witness.seed_zero rfl hp ok old fun n₁ n₂ =>
    apart_of rfl x (show k _ = 0 from if_pos rfl) (show k _ = 1 from if_neg fun y => absurd (m.roles.injective y) (by decide)))
theorem happens_of (M : Moves) : Happens := by
  intro W
  obtain ⟨C, e, x⟩ := flat_outside realOracles
  obtain ⟨plan, m, hp, ok, old⟩ : ∃ (plan : nunatak.engine.Plan) (m : Plan), IsPlan plan m ∧ m.Ok ∧ m.old = [] :=
    ⟨⟨⟨0#usize, 1#usize, 2#usize⟩, 1#usize, .new _, .from [0#usize] (by scalar_tac)⟩, ⟨Equiv.refl _, 1, [], [0]⟩,
      ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, .nil⟩, by simp [Plan.Ok, Plan.nonces, cap], rfl⟩
  refine ⟨C, someTables, 0, plan, m, 0, 0, hp, ok, old, (kept_pos x someTables coded hp ok old).trans_le (pr_swap ?_)⟩
  have le := split_le (E := fun r => ¬ Kept plan m.roles r) (F := fun r : Ending => ¬ (Noted' plan m r.2.1.1.2 r.2.1.2 ∧ ¬ Off r.2.2))
    (G := fun r => r.2.1.2.notes.forged = true) (sim_run C someTables ⟨0, false⟩ coded M W (short_inTurn (plan := plan) (m := m) 0 0))
    (fun a b ⟨_, _, e, n, J⟩ x y => x (kept_of rfl J (e ▸ y.1))) fun b x => x.elim .inr fun y => .inl fun z => z.2 y
  rwa [Code.pr_zero (Delivery.leaves_mono (leaves_inTurn coded C someTables 0 0 0 hp ok old) fun _ x => x.2), add_zero] at le

end Refine.Nunatak.Whole
