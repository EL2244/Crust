import Refine.RimeStamped.Witness.Whole
import Refine.RimeStamped.Witness.Forges
import Refine.RimeStamped.Proof.GameReads
import Refine.Rime87.Witness.Reach
import Refine.Rime87.Proof.Coordinator.Bytes
/-! # In the game on random tables, an honest session makes a signature with a chance above zero -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Witness.Reach
attribute [local instance] plainForm someShown
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Mldsa87.Encoding Stamped Common.Hop Finset
open Common hiding fixed
open MaskedForm.Tie.Witness.Reach (text text_bytes cut_congr read_congr decode_eq decode_inj)
attribute [local irreducible] gaussianSample keyCheckOne cells Wide.intt narrow
set_option linter.unusedSectionVars false
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## The honest network, and the end of its session -/
abbrev Net (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ)
/-- A call, and one call to each of two processes. A refusal counts as no bytes. -/
def ask (y : Call φ κ) (k : Bytes → Net φ κ α) : Net φ κ α := .ask (.inr y) fun r => k (Option.getD r [])
def twice (y : ℕ → Call φ κ) (k : (ℕ → Bytes) → Net φ κ α) : Net φ κ α := ask (y 0) fun a => ask (y 1) fun b => k fun m => if m = 0 then a else b
/-- What the network reads from the replies: the batch, the request and the responses. -/
structure Read (ρ : Row) where (c : Batch ρ) (y : Asked ρ) (z : Fin ρ.n → Fin ρ.K → Option (Vec 7 Fq))
/-- It names p, lets both parties recover from the data, and then builds each request from the replies, as the coordinator
does, with the counter zero. -/
def network (p : Description (G φ κ)) (data : Bytes) (who : ℕ → Fin ρ.n) (S : SignerSet (G φ κ)) : Net φ κ (Read ρ) :=
  ask (.name p) fun _ => twice (fun m => .recover (who m) (text data)) fun _ => twice .offer fun h =>
  twice (fun m => .commit m (text (commitRequestBytes (fix 64 (h m)) 0 S))) fun c =>
  let v (j : Fin ρ.n) : Dig × Wh ρ × Dig := (decode (commitBytes · = c j)).getD (0, (fun _ _ => .ofNat _ 0, fun _ _ => .ofNat _ 0), 0)
  let b : Batch ρ := ⟨fun j => (v j).1, totalOf S fun j => (v j).2.1⟩
  twice (fun m => .bind m (text (h m ++ listedBytes S b))) fun e =>
  let y : Asked ρ := ⟨fun j => fix 48 (e j), 0, [], []⟩
  twice (fun m => .sign m (text (h m ++ askedBytes S y)) 3#u16 (text []) (text [])) fun a =>
  .ret ⟨b, y, fun j => (decode (answerBytes · = a j)).getD fun _ => none⟩
def hashed (x : Stamped.Point ρ (φ.world87 κ)) : X (T φ κ) (Streamed.Ans x) := call (Ora.s (T := T φ κ) x)
/-- The digest of the batch, and the offset of attempt k with the value that it steers. -/
def stampOf (S : SignerSet (G φ κ)) (g : Group (G φ κ)) (f : Read ρ) : X (T φ κ) Dig :=
  each ρ.n (fun j => hashed (.commit g.gid j (f.y.sd j))) >>= fun pads => hashed (.stamp g.gid S (f.c.cms ·) f.c.total fun j => (pads j).2)
def aimOf (g : Group (G φ κ)) (f : Read ρ) (D mu : Dig) (k : Fin ρ.K) : X (T φ κ) (Offsets × Vec 8 Fq) :=
  hashed (.offset D mu k) >>= fun o => hashed (.digits D mu k) >>= fun u =>
    pure (Streamed.offsetOf o, aim g.A (partsOf f.c.total) k (Streamed.offsetOf o) (Streamed.digitsOf u))
/-- Combine, as in combined. -/
def joined (g : Group (G φ κ)) (v : Offsets × Vec 8 Fq) (x : Pick) (z : Fin ρ.n → Option (Vec 7 Fq)) : Option Sig :=
  combine g.A g.key (cells g.A ρ.hidden v.2).w1 x.ctilde x.c (modq v.1.vec + (∑ j, (z j).getD 0) + shiftOf (cells g.A ρ.hidden v.2).shift)
/-- Check accepts the data r. At some attempt both parties sent a response and the host logged their answers, and the sum of
the responses combines to a signature that the verifier accepts under the stamped context. -/
def ends (S : SignerSet (G φ κ)) (r : RecoveryData (G φ κ)) (f : Read ρ) (s : Model.State ρ (φ.world87 κ)) : X (T φ κ) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p r).run).elim (pure false) fun g => do
      let D ← stampOf S g f
      let mu ← muOf hf g.pk (format (D.bytes ++ f.y.ctr.bytes ++ f.y.ctx) f.y.msg)
      let ok ← each ρ.K fun k => do
        let v ← aimOf g f D mu k
        (← pick hf ρ.filt (pointAt g.A ρ.hidden mu v.2)).elim (pure False) fun x =>
          (joined g v x (f.z · k)).elim (pure False) fun σ => do
            pure ((← verify hf g.pk (format (D.bytes ++ f.y.ctr.bytes ++ f.y.ctx) f.y.msg) σ) ∧ (∀ j, (f.z j k).isSome) ∧
              Given (Mldsa87.under (G := G φ κ) s.log g.gid) (format (D.bytes ++ f.y.ctr.bytes ++ f.y.ctx) f.y.msg) x.point)
      pure (decide (∃ k, ok k))
/-- The chance of such an end with no crash, on the tables g, under the host of Statement/Game. -/
def signs (code : Tables φ κ → rime.Ext) (S : SignerSet (G φ κ)) (y : RecoveryData (G φ κ)) (A : Net φ κ (Read ρ)) (g : Tables φ κ) : ENNReal :=
  ((unif (Fin ρ.n → Key)).bind fun seed => (returned (identities (κ := κ) (X := code g) seed)).elim (.pure false) fun vk =>
    (lawWith (host code g) A ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, []⟩).map
      fun z => !z.2.crashed && value (oracle g.oracles) () (ends S y z.1 z.2.judged)) true
/-- At the row ρ, with no corrupt party and for some fixed description and data, this chance is measurable in the tables, and
its mean is above zero. -/
def Reaches (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (φ : Fns) (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∃ p y who S, let A := network p (recordBytes p y) who S
    Measurable (signs code S y A) ∧ 0 < ∫⁻ g, signs code S y A g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure

/-! ## The code and the model end alike -/
variable {S : SignerSet (G φ κ)}
abbrev start (vk : Model.Keys ρ (φ.world87 κ)) (seed : Fin ρ.n → Key) : Model.State ρ (φ.world87 κ) :=
  ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
def keysAt (O : Oracles φ κ) (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world87 κ) :=
  fun j => if j ∉ κ.C then some (φ.pub (hk O (.identity (seed j)))) else none
def both (g : Tables φ κ) (vk : Model.Keys ρ (φ.world87 κ)) (x : (face φ κ).O ⊕ Call φ κ) (u : Front φ κ × Model.State ρ (φ.world87 κ)) :=
  (Common.fixed g ((front vk x u.1).serve (Model.host tests (face φ κ)) u.2)).map fun r => (r.1.1, r.1.2, r.2)
abbrev modelled (S : SignerSet (G φ κ)) (y : RecoveryData (G φ κ)) (A : Net φ κ (Read ρ)) :=
  play (Model.setup.via (face φ κ).text) (Model.host tests (face φ κ)) (fun z m => (ends S y z m).via (face φ κ).text) (toModel fun _ => A)
theorem still_parts (g : Group (G φ κ)) (f : Read ρ) : (∀ k m, NoDraw (muOf (hf (φ := φ) (κ := κ)) k m)) ∧
    (∀ k m, NoDraw (pick (hf (φ := φ) (κ := κ)) k m)) ∧ (∀ k m σ, NoDraw (verify (hf (φ := φ) (κ := κ)) k m σ)) ∧
    NoDraw (stampOf S g f) ∧ ∀ D mu k, NoDraw (aimOf g f D mu k) :=
  have h (y) : NoDraw (hf (φ := φ) (κ := κ) y) := noDraw_call _
  ⟨fun _ _ => noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial,
    fun _ _ => noDraw_bind (noDraw_map _ (h _)) fun _ => noDraw_bind (h _) fun _ => trivial,
    fun _ _ _ => noDraw_bind (MaskedForm.Tie.still_recompute h _ _ _) fun _ => noDraw_bind (h _) fun _ => trivial,
    noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => noDraw_call _,
    fun _ _ _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial⟩
attribute [local irreducible] joined pointAt muOf pick verify stampOf aimOf each check in
theorem still_ends (y f) (s : Model.State ρ (φ.world87 κ)) : NoDraw (ends S y f s) := by
  refine still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun g => ?_
  obtain ⟨mu, pk, ve, st, am⟩ := still_parts (S := S) g f
  refine noDraw_bind st fun D => noDraw_bind (mu _ _) fun m => noDraw_bind (noDraw_each fun k => noDraw_bind (am _ _ _) fun v => ?_) fun _ => trivial
  refine noDraw_bind (p := pick hf ρ.filt (pointAt g.A ρ.hidden m v.2)) (pk _ _) fun o => ?_
  cases o with
  | none => trivial
  | some x =>
    rw [Option.elim_some]
    cases joined g v x (f.z · k) with
    | none => trivial
    | some σ => exact noDraw_bind (ve _ _ _) fun _ => trivial
theorem model_law (y) (A : Net φ κ (Read ρ)) (g : Tables φ κ) : Common.fixed g (modelled S y A) =
    (unif (Fin ρ.n → Key)).bind fun seed => (lawWith (both g (keysAt g.oracles seed)) A
      (Front.start, start (keysAt g.oracles seed) seed)).map fun z => value (oracle g.oracles) () (ends S y z.1 z.2.2) := by
  have first : Common.fixed g (Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (keysAt g.oracles seed, start (keysAt g.oracles seed) seed) := by
    have once : Once (Fin ρ.n → Key) (Model.setup (ρ := ρ) (W := φ.world87 κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = keysAt g.oracles seed := funext fun j => by simp only [keysAt, value_ite]; split <;> rfl
    simp only [Model.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [modelled, play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map]
  congr 1; funext seed
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_ends ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  rfl
theorem code_law (R : Refines) (hρ : ρ ∈ served) (st : Stays φ ρ) (code : Tables φ κ → rime.Ext)
    (hc : ∀ g, Computes (X := code g) φ g.oracles) (all : ∀ x, φ.made x) (y) (A : Net φ κ (Read ρ)) (g : Tables φ κ) :
    signs code S y A g = Common.fixed g (modelled S y A) true := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  rw [model_law, signs]
  refine congrArg (fun p : PMF Bool => p true) (congrArg _ (funext fun seed => ?_))
  have ids : identities (κ := κ) seed = ok (keysAt g.oracles seed) := each_ok _ _ fun j => by
    unfold keysAt; split
    · rfl
    · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
      rw [key_arr] at hr; dsimp only at hr
      rw [if_pos (all _)] at hr
      obtain ⟨y, rfl, a⟩ := hr
      rw [e, bind_tc_ok]; simp only [a, fixed, fix_B]
  rw [ids, returned_ok, Option.elim_some]
  refine MaskedForm.Tie.lawWith_together (fun s u => Sim g.oracles L (keysAt g.oracles seed) s u.1 u.2) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · have e : s.judged.log = u.2.log := (h.log.2 st).symm
    have d : s.judged.description = u.2.description := h.desc
    simp only [h.alive, Bool.not_false, Bool.true_and, ends, e, d]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s with crashed := true }),
        fun τ => ((under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).1.1,
          (under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).1.2, (under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law u.2 g _ y u.1)).trans (PMF.map_comp ..)
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h τ y
        simp only [e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨all _, if_pos hj⟩, rfl, rfl, fun _ a => by simp [start] at a, .refl _, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, fun _ => ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩, rfl⟩

/-! ## One path of a network -/
def walk (g : Tables φ κ) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world87 κ)) : Net φ κ α → Front φ κ × Model.State ρ (φ.world87 κ) → α × Front φ κ × Model.State ρ (φ.world87 κ)
  | .ret a, u => (a, u)
  | .draw p k, u => walk g τ vk (k p.support_nonempty.some) u
  | .ask (.inl o) k, u => let r := (both g vk (.inl o) u).support_nonempty.some; walk g τ vk (k r.1) r.2
  | .ask (.inr y) k, u => let r := under g.oracles τ (front vk (.inr y) u.1) u.2; walk g τ vk (k r.1.1) (r.1.2, r.2)
theorem walk_mem (g : Tables φ κ) (τ vk) : ∀ (p : Net φ κ α) u, walk g τ vk p u ∈ (lawWith (both g vk) p u).support
  | .ret _, _ => (PMF.mem_support_pure_iff ..).2 rfl
  | .draw p k, u => (PMF.mem_support_bind_iff ..).2 ⟨_, p.support_nonempty.some_mem, walk_mem g τ vk _ u⟩
  | .ask (.inl o) k, u => (PMF.mem_support_bind_iff ..).2 ⟨_, (both g vk (.inl o) u).support_nonempty.some_mem, walk_mem g τ vk _ _⟩
  | .ask (.inr y) k, u => (PMF.mem_support_bind_iff ..).2 ⟨(_, _, _), by
      rw [both, front_law, PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨τ, PMF.mem_support_uniformOfFintype _, rfl⟩,
    walk_mem g τ vk _ _⟩
/-- The tables that hold the streams O as far as the model reads them. -/
def tables (O : Oracles φ κ) : Tables φ κ
  | .inl p => (O.shake128 (spotBytes p)).cut 0 1344 | .inr (.o y) => (O.shake256 y).cut 0 _ | .inr (.a _) => (0 : Mat)
set_option maxRecDepth 20000 in
theorem read_tables (O : Oracles φ κ) : oracle (tables O).oracles = oracle O := by
  have low (y p) (h : p < (coding φ κ).L) : (tables O).oracles.shake256 y p = O.shake256 y p := by
    show Whole.stream ((O.shake256 y).cut 0 (coding φ κ).L) p = _
    rw [Whole.stream, dif_pos h, Encoding.Stream.cut, Nat.zero_add]
  have big : 100 + 5888 * (pieceSets (G φ κ)).length + 32 * (G φ κ).width + (280 * ρ.m + 900) ≤ (coding φ κ).L := by
    show _ ≤ reach (G φ κ) (280 * ρ.m)
    rw [reach]; omega
  funext z
  cases z with
  | a rho =>
    funext r s
    have e : ∃ q, spotBytes q = spotBytes (rho, r, s) := ⟨_, rfl⟩
    simp only [oracle, MaskedForm.Tie.Oracles.matrix, Tables.oracles, dif_pos e, spotBytes_injective e.choose_spec, tables, cut_stream]
  | f y =>
    show ((tables O).oracles.shake256 y).cut 0 256 = (O.shake256 y).cut 0 256
    exact cut_congr (low y) 0 256 (le_trans (by generalize (pieceSets (G φ κ)).length = a; generalize (G φ κ).width = b; omega) big)
  | s x =>
    have c := cut_congr (low (Joined.input x))
    show Joined.read _ x = Joined.read _ x
    cases x
    case commit => exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
    all_goals exact c _ _ (by omega)
  | h x => exact read_congr (low _) ((Nat.le_add_right ..).trans big) x
theorem under_congr {O O' : Oracles φ κ} (h : oracle O = oracle O') (τ) : ∀ (p : Below φ κ α) m, under O τ p m = under O' τ p m
  | .ret _, _ => rfl
  | .draw _ k, m => under_congr h τ (k _) m
  | .ask (.inl (.inl _)) k, m => under_congr h τ (k _) m
  | .ask (.inl (.inr _)) k, m => under_congr h τ (k _) m
  | .ask (.inr y) k, m => by simp only [under, answerAt, h]; exact under_congr h τ _ _

theorem walk_ask {g : Tables φ κ} {O : Oracles φ κ} (h : oracle g.oracles = oracle O) {τ vk y f m r f' m'} (k : Bytes → Net φ κ α)
    (e : under O τ (front vk (.inr y) f) m = ((r, f'), m')) : walk g τ vk (ask y k) (f, m) = walk g τ vk (k (r.getD [])) (f', m') := by
  simp only [ask, walk, under_congr h, e]

/-! ## The steps of one process -/
section
variable (O : Oracles φ κ) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world87 κ)) (f : Front φ κ) (m : Model.State ρ (φ.world87 κ))
  {n : ℕ} {g a} (e : m.processes[n]? = some (g, a)) (b : Slice U8)
theorem do_recover {p y z i} (hf : f.description = some p) (hm : m.description = some p) (hi : i ∉ κ.C) (hb : IsRecord p (bytes b.val) y)
    (h : run O () (recover p (m.seed i) i y) = some z) : under O τ (front vk (.inr (.recover i b)) f) m =
      ((some [], { f with processes := f.processes ++ [i] }), { m with processes := m.processes ++ [z] }) := by
  simp only [front, bind_eq hf, decode_eq hb fun _ a => record_unique a hb, Option.elim_some, under_map,
    at_recover O τ m i y p hm, if_neg hi, h]; rfl
/-- A step of process n leaves the other processes alone, and adds to the log. -/
structure Beside (n : ℕ) (f' : Front φ κ) (m' : Model.State ρ (φ.world87 κ)) : Prop where
  (front : f'.processes = f.processes) (model : m'.processes = m.processes) (desc : m'.description = m.description) (log : m.log ⊆ m'.log)
  (others : ∀ n' ≠ n, f'.drawn n' = f.drawn n' ∧ f'.bound n' = f.bound n' ∧ m'.kept n' = m.kept n')
theorem beside_of {f' : Front φ κ} {gid i st l} (h1 : f'.processes = f.processes) (h2 : ∀ n' ≠ n, f'.drawn n' = f.drawn n' ∧ f'.bound n' = f.bound n') :
    Beside f m n f' (after m n gid i st l) :=
  ⟨h1, rfl, rfl, List.subset_append_right .., fun n' h => ⟨(h2 n' h).1, (h2 n' h).2, update_of_ne h ..⟩⟩
include e
theorem do_offer : ∃ m', under O τ (front vk (.inr (.offer n)) f) m = ((some (hs O (.handle τ.2)).bytes, f), m') ∧ Beside f m n f m' ∧
    (m'.kept n).offered (hs O (.handle τ.2)) :=
  ⟨_, by simp only [front, under_map, at_request O τ m n _ g a e, Model.Store.take]; rw [step_offer]; rfl,
    beside_of f m rfl fun _ _ => ⟨rfl, rfl⟩, by simp [after, Model.Store.put]⟩
theorem do_commit (hρ : ρ ∈ served) {hd : Dig} {w} (e' : f.processes[n]? = some a.i) (hb : bytes b.val = commitRequestBytes hd 0 S) (hi : a.i ∈ S.1)
    (h1 : (m.kept n).offered hd) (h2 : Body.of (drawAt O a (tauAt O g a hd 0 S)) = some w) : ∃ f' m', under O τ (front vk (.inr (.commit n b)) f) m =
      ((some (commitBytes ((tokenAt O g a hd 0 S w).cm, shown g.A w, hs O (.handle τ.2))), f'), m') ∧
      Beside f m n f' m' ∧ f'.drawn n hd = some S ∧ (m'.kept n).drawn hd = some (tokenAt O g a hd 0 S w) := by
  obtain rfl : handle b = hd := head_eq (by rw [hb, commitRequestBytes, List.append_assoc])
  have rd : ReadsCommit (φ := φ) (κ := κ) (handle b) a.i (bytes b.val) (0, S) := ⟨hb, hi⟩
  refine ⟨{ f with drawn := update f.drawn n (update (f.drawn n) (handle b) S) }, _, by
    simp only [front, e', Option.bind_some, decode_eq rd fun _ x => commit_unique hρ x rd, Option.elim_some, under_map,
      at_request O τ m n _ g a e, Model.Store.take, h1, if_true]
    rw [step_commit _ _ _ _ _ _ _ hi, h2]; rfl,
    beside_of f m rfl fun n' h => ⟨update_of_ne h .., rfl⟩, ?_, ?_⟩ <;> simp [after, Model.Store.put]
theorem do_bind (hρ : ρ ∈ served) {k : Token ρ (φ.world87 κ)} {c} (hb : ReadsBind k.u S (bytes b.val) c) (h0 : f.drawn n k.u = some S)
    (h1 : (m.kept n).drawn k.u = some k) (h2 : c.cms a.i = k.cm) : ∃ f' m', under O τ (front vk (.inr (.bind n b)) f) m = ((some k.sd.bytes, f'), m') ∧
      Beside f m n f' m' ∧ f'.bound n k.u = some S ∧ (m'.kept n).bound k.u = some (k, c) := by
  have hu : handle b = k.u := head_eq hb.1
  refine ⟨{ f with bound := update f.bound n (update (f.bound n) k.u S) }, _, by
    simp only [front, hu, h0, Option.bind_some, decode_eq hb fun _ x => bind_unique hρ x hb, Option.map_eq_map, Option.map_some, Option.elim_some,
      under_map, at_request O τ m n _ g a e, Model.Store.take, h1]
    rw [hu, step_bind, if_pos h2]; rfl,
    beside_of f m rfl fun n' h => ⟨rfl, update_of_ne h ..⟩, ?_, ?_⟩ <;> simp [after, Model.Store.put]
theorem do_sign {k : Token ρ (φ.world87 κ)} {c y z l} {u : U16} {nil : Slice U8} (hb : ReadsAsk k.u S (bytes b.val) y) (hu : Approves u nil nil S y)
    (h0 : f.bound n k.u = some S) (h1 : (m.kept n).bound k.u = some (k, c))
    (h2 : step O g a τ.2 (y.req k.u) ⟨none, some (k, some c)⟩ = (some z, ⟨none, none⟩, l)) :
    ∃ m', under O τ (front vk (.inr (.sign n b u nil nil)) f) m = ((some (answerBytes z), f), m') ∧ Beside f m n f m' ∧
      ∀ x ∈ l, (g.gid, a.i, x) ∈ m'.log := by
  have hd : handle b = k.u := head_eq hb.1.2
  refine ⟨_, by
    simp only [front, hd, h0, Option.bind_some, decode_eq hb fun _ x => ask_unique x hb, Option.filter_some, hu, decide_true, if_true,
      Option.elim_some, under_map, at_request O τ m n _ g a e, Model.Store.take, h1, Option.map_some]
    rw [hd, h2]; rfl, beside_of f m rfl fun _ _ => ⟨rfl, rfl⟩, fun x hx => List.mem_append_left _ (List.mem_map_of_mem hx)⟩
omit e in
theorem ends_true (hA : Assembles) {p y x σ} {r : Read ρ} (k) (h1 : m.description = some p) (h2 : run O () (check p y) = some g)
    (hM : g.A = O.matrix g.rho) (hc : r.y.ctx.length ≤ 189) (hf' : ρ.filt ≤ 3042) (hx : pickAt O g S r.c r.y k = some x)
    (hσ : combined O g S r.c r.y k x (∑ j, (r.z j k).getD 0) = some σ) (hz : ∀ j, (r.z j k).isSome)
    (h4 : Given (Mldsa87.under (G := G φ κ) m.log g.gid) (format (stamped O g S r.c r.y) r.y.msg) x.point) :
    value (oracle O) () (ends S y r m) = true := by
  have acc := ((hA _ _ O g S r.c r.y k x _ hM hc hf' hx).1 σ hσ).1
  unfold run at h2
  have h (x) : value (oracle O) () (hashed x) = hs O x := rfl
  have st : value (oracle O) () (stampOf S g r) = digestOf O g S r.c r.y := by rw [stampOf, value_bind, value_each]; rfl
  have am : value (oracle O) () (aimOf g r (digestOf O g S r.c r.y) (muAt O g S r.c r.y) k) =
      (offsetAt O g S r.c r.y k, aimAt O g S r.c r.y k) := by rw [aimOf, value_bind, value_bind, h, h, value_pure, aimAt, offsetAt, digitsAt]
  rw [ends, h1, Option.elim_some, value_bind, h2, Option.elim_some, value_bind, st, value_bind, ← stamped, ← muAt, value_bind, value_each, value_pure]
  refine decide_eq_true ⟨k, ?_⟩
  dsimp only
  rw [value_bind, am, value_bind, ← pickAt, hx, Option.elim_some, joined, ← combined, hσ, Option.elim_some, value_bind]
  exact ⟨acc, hz, h4⟩
end

/-! ## The run of two parties -/
theorem commit_inj (hρ : ρ ∈ served) {x y : Dig × Wh ρ × Dig} (h : commitBytes x = commitBytes y) : x = y := by
  obtain ⟨a, b⟩ := List.append_inj' h (by simp)
  obtain ⟨c, d⟩ := List.append_inj a (by simp)
  obtain ⟨e, f⟩ := List.append_inj d (by rw [Joined.tops_len, Joined.tops_len])
  exact Prod.ext (inj_B.1 c) (Prod.ext (Prod.ext (Joined.tops_inj (by decide) e)
    (Joined.tops_inj (by rw [(sizes ρ hρ).2.2.2.2.2.2.2.2.2.2.2.2.2.1]; decide) f)) (inj_B.1 b))
theorem record_small {a b a' b'} (toy : Toy ρ a b a' b') (hn : ρ.n = 2) (ht : ρ.t = 2) :
    (recordBytes (description toy) (record toy 0)).length < 2 ^ 20 := by
  obtain ⟨c, e, ⟨l, -⟩, -⟩ := (isRecord toy 0).parts
  rw [e, List.length_append, l]
  have : (idsLens (fns ρ) (caps toy)).sum ≤ 2 * 128 := (List.sum_le_card_nsmul _ 128 fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; have := j.isLt; simp [idsLen, hn]; omega).trans (by simp [idsLens, parties, hn])
  simp [headBytes, paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description, publicLen, imagesAt0, count, boxLen, pieceSets_length, hn, ht]
  omega
set_option maxRecDepth 20000 in
theorem reaches (R : Refines) (hA : Assembles) {a b a' b'} (toy : Toy ρ a b a' b') (hn : ρ.n = 2) (ht : ρ.t = 2) : Reaches ρ := by
  have hρ := toy.mem
  let _ := outside (fns ρ) (oracles toy)
  let O := oracles toy; let p := description toy; let y := record toy 0; let g := group toy 0
  let S : SignerSet (G (fns ρ) (caps toy)) := ⟨univ, by rw [card_univ, Fintype.card_fin]; exact hn.trans ht.symm⟩
  let i : Fin ρ.n := ⟨0, by omega⟩; let j : Fin ρ.n := ⟨1, by omega⟩
  have each {P : Fin ρ.n → Prop} (h₀ : P i) (h₁ : P j) (l) : P l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  choose s hr hi hz using recovers toy 0 hρ
  let hd : Dig := hs O (.handle 0)
  choose w ew hw using fun l => drawn toy (s l) (tauAt O g (s l) hd 0 S)
  let tk (l) := tokenAt O g (s l) hd 0 S (w l)
  let c : Batch ρ := ⟨fun l => (tk l).cm, totalOf S fun l => shown g.A (w l)⟩
  let q : Asked ρ := ⟨fun l => (tk l).sd, 0, [], []⟩
  obtain ⟨-, -, -, K, -, K', -, mm, -, -, filt, -, -, nu, -⟩ := sizes ρ hρ
  let k : Fin ρ.K := ⟨0, by omega⟩
  obtain ⟨x, σ, hx, hσ, -⟩ := Witness.signs toy (fresh := 0) (S := S) (c := c) (y := q) hA w (fun l _ => hw l) rfl rfl k
  have h₁ := text_bytes (recordBytes p y) (record_small toy hn ht)
  have h₂ := text_bytes (commitRequestBytes hd 0 S) (by simp [commitRequestBytes, le16])
  have h₃ := text_bytes (hd.bytes ++ listedBytes S c) (by
    have := congrArg List.length (members_eq S.1 c.cms)
    rw [row_length, listOf_length, S.2] at this
    simp only [listedBytes, totalBytes, this, Joined.tops_len, List.length_append, length_B, nu]
    change _ + (64 * ρ.t + _) < _; omega)
  have h₄ := text_bytes (hd.bytes ++ askedBytes S q) (by
    simp only [askedBytes, List.length_append, List.length_cons, row_length, listOf_length, S.2, length_B]
    change _ + (48 * ρ.t + _ + (0 + 1) + 0) < _; omega)
  have hnil := text_bytes [] (by decide)
  have named : (3#u16).val = setNo S.1 := by
    show 3 = ∑ l : Fin ρ.n, 2 ^ l.val
    rw [← Finset.sum_range (f := (2 ^ ·)), hn]; rfl
  let who (m : ℕ) : Fin ρ.n := if m = 0 then i else j
  let A := network p (recordBytes p y) who S
  let code (t : Tables (fns ρ) (caps toy)) := outside (fns ρ) t.oracles
  have law := code_law (S := S) R hρ (stays toy) code (fun t => outside_computes ..) (fun _ => rfl) y A
  have : ∀ z, DiscreteMeasurableSpace ((face (fns ρ) (caps toy)).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face (fns ρ) (caps toy)).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by simp [avg, tsum_fintype]
  refine ⟨hρ, _, _, code, rfl, fun t => outside_computes .., p, y, who, S, ?_, ?_⟩
  · show Measurable (signs code S y A); rw [funext law]; simp only [← one]; exact measurable_fixed _ _
  show 0 < ∫⁻ t, signs code S y A t ∂_
  simp only [law]
  rw [show (∫⁻ t, Common.fixed t (modelled S y A) true ∂Measure.infinitePi fun z => ((face (fns ρ) (caps toy)).ν z).toMeasure) =
    lazy (face (fns ρ) (caps toy)).ν (modelled S y A) (fun _ => none) true by simp only [← one]; exact (Common.drawn _ _ _ _ _ _).symm, pos_iff_ne_zero]
  refine MaskedForm.Tie.Witness.Forges.lazy_pos _ (tables O) (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with _ | _ | _
    · exact PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
    · exact PMF.mem_support_uniformOfFintype (α := B (coding (fns ρ) (caps toy)).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have same := read_tables O
  rw [model_law, PMF.mem_support_bind_iff]
  refine ⟨seedOf, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).2 ⟨_, walk_mem _ (0, 0) _ _ _, ?_⟩⟩
  have vk : keysAt (tables O).oracles seedOf = fun l => some (p.keys l) := funext fun l => by
    rw [keysAt, if_pos (show l ∉ (caps toy).C from Finset.notMem_empty _), hk, same]; exact congrArg some (lists toy l).2.symm
  rw [vk, same]
  have r₁ : IsRecord p (bytes (text (recordBytes p y)).val) y := by rw [h₁]; exact isRecord toy 0
  have r₃ (l) : ReadsBind (tk l).u S (bytes (text (hd.bytes ++ listedBytes S c)).val) c := ⟨h₃, fun l n => absurd (mem_univ l) n⟩
  have r₄ (l) : ReadsAsk (tk l).u S (bytes (text (hd.bytes ++ askedBytes S q)).val) q := ⟨⟨Nat.zero_le _, h₄⟩, fun l n => absurd (mem_univ l) n⟩
  have op : Opens O g c q S := fun l _ => by
    show (hs O (.commit g.gid l (tk l).sd)).1 = (hs O (.commit g.gid (s l).i (tk l).sd)).1
    rw [hi]
  have sg (l) : step O g (s l) (0 : Seed) (q.req (tk l).u) ⟨none, some (tk l, some c)⟩ = _ :=
    step_signs toy (hz l) (k := tk l) (hw l) (q := q) ⟨rfl, rfl⟩ op _
  let ks : Model.Keys ρ ((fns ρ).world87 (caps toy)) := fun l => some (p.keys l)
  let m₀ : Model.State ρ _ := { start ks seedOf with description := p, processes := [(g, s i), (g, s j)] }
  let f₀ : Front (fns ρ) (caps toy) := { Front.start with description := p, processes := [i, j] }
  have at₀ {m : Model.State ρ _} (h : m.processes = m₀.processes) : m.processes[0]? = some (g, s i) := by rw [h]; rfl
  have at₁ {m : Model.State ρ _} (h : m.processes = m₀.processes) : m.processes[1]? = some (g, s j) := by rw [h]; rfl
  obtain ⟨m₁, e₁, n₁, a₁⟩ := do_offer O (0, 0) ks f₀ m₀ (at₀ rfl)
  obtain ⟨m₂, e₂, n₂, a₂⟩ := do_offer O (0, 0) ks f₀ m₁ (at₁ n₁.model)
  have t₂ := n₂.model.trans n₁.model
  obtain ⟨f₃, m₃, e₃, n₃, a₃, a₃'⟩ := do_commit O (0, 0) ks f₀ m₂ (at₀ t₂) _ hρ (by rw [hi]; rfl) h₂ (mem_univ _) ((n₂.others 0 (by decide)).2.2 ▸ a₁) (ew i)
  have t₃ := n₃.model.trans t₂
  obtain ⟨f₄, m₄, e₄, n₄, a₄, a₄'⟩ := do_commit O (0, 0) ks f₃ m₃ (at₁ t₃) _ hρ (by rw [n₃.front, hi]; rfl) h₂ (mem_univ _)
    ((n₃.others 1 (by decide)).2.2 ▸ a₂) (ew j)
  have t₄ := n₄.model.trans t₃
  obtain ⟨f₅, m₅, e₅, n₅, a₅, a₅'⟩ := do_bind O (0, 0) ks f₄ m₄ (at₀ t₄) _ hρ (r₃ i) ((n₄.others 0 (by decide)).1 ▸ a₃)
    ((n₄.others 0 (by decide)).2.2 ▸ a₃') (by rw [hi])
  have t₅ := n₅.model.trans t₄
  obtain ⟨f₆, m₆, e₆, n₆, a₆, a₆'⟩ := do_bind O (0, 0) ks f₅ m₅ (at₁ t₅) _ hρ (r₃ j) ((n₅.others 1 (by decide)).1 ▸ a₄)
    ((n₅.others 1 (by decide)).2.2 ▸ a₄') (by rw [hi])
  have t₆ := n₆.model.trans t₅
  obtain ⟨m₇, e₇, n₇, l₇⟩ := do_sign O (0, 0) ks f₆ m₆ (at₀ t₆) _ (r₄ i) ⟨named, hnil, hnil⟩ ((n₆.others 0 (by decide)).2.1 ▸ a₅)
    ((n₆.others 0 (by decide)).2.2 ▸ a₅') (sg i)
  obtain ⟨m₈, e₈, n₈, l₈⟩ := do_sign O (0, 0) ks f₆ m₇ (at₁ (n₇.model.trans t₆)) _ (r₄ j) ⟨named, hnil, hnil⟩ a₆
    ((n₇.others 1 (by decide)).2.2 ▸ a₆') (sg j)
  replace e₁ : _ = ((some hd.bytes, f₀), m₁) := e₁
  replace e₂ : _ = ((some hd.bytes, f₀), m₂) := e₂
  replace e₃ : _ = ((some (commitBytes ((tk i).cm, shown g.A (w i), hd)), f₃), m₃) := e₃
  replace e₄ : _ = ((some (commitBytes ((tk j).cm, shown g.A (w j), hd)), f₄), m₄) := e₄
  rw [hi] at e₇ e₈ l₇ l₈
  have pick {β : Type} (F : Fin ρ.n → β) (l : Fin ρ.n) : (if l.val = 0 then F i else F j) = F l := each (P := fun l => (if l.val = 0 then F i else F j) = F l) rfl rfl l
  have seen {l z} (h : (g.gid, l, z) ∈ m₈.log) : (l, z) ∈ Mldsa87.under (G := G (fns ρ) (caps toy)) m₈.log g.gid :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, decide_eq_true rfl⟩, rfl⟩
  have mem (l) : (k.val, x.point) ∈ (List.finRange ρ.K).filterMap fun u =>
      (answersAt O g (s l) (tk l) c q u).bind fun _ => (pickAt O g S c q u).map (u.val, ·.point) :=
    List.mem_filterMap.2 ⟨k, List.mem_finRange k, by rw [answered toy (hz l) (hw l), hx]; rfl⟩
  have last : value (oracle O) () (ends S y ⟨c, q, fun l _ => some (resp toy S l)⟩ m₈) = true :=
    ends_true (σ := σ) O m₈ hA k (by rw [n₈.desc, n₇.desc, n₆.desc, n₅.desc, n₄.desc, n₃.desc, n₂.desc, n₁.desc]) (checks toy 0) rfl (Nat.zero_le _)
      (by omega) hx hσ (fun _ => rfl) ⟨S, sessionOf O g S c q, k, ⟨i, seen (n₈.log (l₇ _ (.head _)))⟩, fun l _ _ =>
        each (P := fun l => ∃ pts, (l, Note.answer (sessionOf O g S c q) pts) ∈ _ ∧ (k.val, x.point) ∈ pts)
          ⟨_, seen (n₈.log (l₇ _ (.tail _ (.head _)))), mem i⟩ ⟨_, seen (l₈ _ (.tail _ (.head _))), mem j⟩ l⟩
  have v (l : Fin ρ.n) (d) : (decode (commitBytes · = commitBytes ((tk l).cm, shown g.A (w l), hd))).getD d = ((tk l).cm, shown g.A (w l), hd) :=
    decode_inj (fun _ _ => commit_inj hρ) _ _
  have back (z : Fin ρ.K → Option (Vec 7 Fq)) : (decode (answerBytes · = answerBytes z)).getD (fun _ => none) = z :=
    decode_inj (fun _ _ => MaskedForm.Tie.answerBytes_inj) _ _
  simp only [A, network, twice, show who 0 = i from rfl, show who 1 = j from rfl]
  rw [walk_ask same _ (show under O (0, 0) (front ks (.inr (.name p)) Front.start) (start ks seedOf) =
      ((none, { Front.start with description := p }), { start ks seedOf with description := p }) by
    simp only [front, under_map, at_name]; rw [if_pos ⟨rfl, names toy, fun _ _ => rfl⟩, if_pos ⟨trivial, names toy, fun _ _ => rfl⟩]),
    walk_ask same (f' := { f₀ with processes := [i] }) (m' := { m₀ with processes := [(g, s i)] }) _
      (do_recover O _ _ _ _ _ (i := i) rfl rfl (Finset.notMem_empty _) r₁ (by exact hr i)),
    walk_ask same (f' := f₀) (m' := m₀) _ (do_recover O _ _ _ _ _ (i := j) rfl rfl (Finset.notMem_empty _) r₁ (by exact hr j)), walk_ask same _ e₁, walk_ask same _ e₂]
  simp only [Option.getD_some, ite_self, fix_B]
  rw [walk_ask same _ e₃, walk_ask same _ e₄]
  simp only [Option.getD_some, pick fun l => commitBytes ((tk l).cm, shown g.A (w l), hd), v]
  rw [walk_ask same _ e₅, walk_ask same _ e₆]
  simp only [Option.getD_some, pick fun l => (tk l).sd.bytes, fix_B]
  rw [walk_ask same _ e₇, walk_ask same _ e₈]
  simp only [Option.getD_some, show ∀ l, (tk l).S = S from fun _ => rfl, pick fun l => answerBytes fun _ : Fin ρ.K => some (resp toy S l), back, walk]
  exact last
theorem runs (h : Refines) (hA : Assembles) : Reaches rowTwo := reaches h hA toyTwo rfl rfl
end Rime.Mldsa87.StampedTie.Witness.Reach
