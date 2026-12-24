import Refine.Rime.Witness.Whole
import Refine.Rime.Witness.Forges
import Refine.Rime.Proof.Unique
/-! # In the game on random tables, an honest session makes a signature with a chance above zero -/
noncomputable section
namespace Rime.Tie.Witness.Reach
variable [Form]
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Masked Common.Hop Finset Whole
open Common hiding fixed
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
set_option linter.unusedSectionVars false
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## The honest network, and the end of its session -/
abbrev Net (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ)
def text (b : Bytes) : Slice U8 := (returned (slice b)).getD (alloc.vec.Vec.new U8).deref
/-- A call, and one call to each of two processes. A refusal counts as no bytes. -/
def ask (y : Call φ κ) (k : Bytes → Net φ κ α) : Net φ κ α := .ask (.inr y) fun r => k (Option.getD r [])
def twice (y : ℕ → Call φ κ) (k : (ℕ → Bytes) → Net φ κ α) : Net φ κ α := ask (y 0) fun a => ask (y 1) fun b => k fun m => if m = 0 then a else b
/-- What the network reads from the replies: the sum of the padded cells, the seeds of the pads, and the responses. -/
structure Read (φ : Fns) {ρ : Row} (κ : Caps ρ.n) where (sum : Wraps ρ) (sd : Fin ρ.n → Seed) (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq))
/-- It names p, lets both parties recover from the data, and then builds each request from the replies, as the coordinator does. -/
def network (p : Description (G φ κ)) (data : Bytes) (who : ℕ → Fin ρ.n) (S : SignerSet (G φ κ)) : Net φ κ (Read φ κ) :=
  ask (.name p) fun _ => twice (fun m => .recover (who m) (text data)) fun _ => twice .offer fun h =>
  twice (fun m => .commit m (text (h m ++ B.bytes (0 : Key)))) fun c =>
  let v (j : Fin ρ.n) : Dig × Wraps ρ × Dig := (decode (commitBytes · = c j)).getD 0
  twice (fun m => .reveal m (text (revealBytes (fix 64 (h m)) S (fun j => (v j).1) (∑ j, (v j).2.1) [] [])) 3#u16 (text []) (text [])) fun e =>
  twice (fun m => .sign m (text (signBytes (fix 64 (h m)) S fun j => fix 48 (e j)))) fun a =>
  let done (a : ℕ → Bytes) : Net φ κ (Read φ κ) :=
    .ret ⟨∑ j, (v j).2.1, fun j => fix 48 (e j), fun j => (decode (answerBytes · = a j)).getD fun _ => none⟩
  if Form.mode = .flags then
    let want := firstFour fun k => ∀ j : Fin ρ.n, (decode (flagBytes · = a j)).getD (fun _ : Fin ρ.K => false) k
    twice (fun m => .respond m (text (h m ++ flagBytes want))) fun r => done fun m => flagBytes want ++ r m
  else done a
/-- Combine, as in Desk.combined. -/
def combined (g : Group (G φ κ)) (mu : Bytes) (W : Vec 6 Fq) (x : Pick) (z : Vec 5 Fq) : Option Sig :=
  let C := cells g.A ρ.hidden W
  ((List.finRange 8).find? fun j => decide (x.point = mu ++ w1Encode (C.w1 j))).bind fun j =>
    combine g.A g.key (C.w1 j) x.ctilde x.c (z + shiftOf C.shift)
def padOf (g : Group (G φ κ)) (j : Fin ρ.n) (sd : Seed) : X (T φ κ) (Dig × Wraps ρ) := call (Ora.s (T := T φ κ) (Masked.Point.commit g.gid j sd))
/-- Check accepts the data y. At some attempt both parties sent a response and the host logged their answers, and the sum of
the responses combines to a signature that the verifier accepts. -/
def ends (y : RecoveryData (G φ κ)) (f : Read φ κ) (s : Model.State ρ (φ.world κ)) : X (T φ κ) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p y).run).elim (pure false) fun g => do
      let mu ← digest hf g.pk (format [] [])
      let pads ← each ρ.n fun j => padOf g j (f.sd j)
      let ok ← each ρ.K fun k => let W := openSum ρ.t (f.sum k - (∑ j, (pads j).2) k); do
        (← steer hf g.A g.key ρ.hidden mu W).elim (pure False) fun x =>
          (combined g mu W x (∑ j, (f.z j k).getD 0)).elim (pure False) fun σ => do
            pure ((← accepts hf 55 g.pk (format [] []) σ) ∧ (∀ j, (f.z j k).isSome) ∧ Model.Released (Rime.under (G := G φ κ) s.log g.gid) x.point)
      pure (decide (∃ k, ok k))
/-- The chance of such an end with no crash, on the tables g, under the host of Statement/Game. -/
def signs (code : Tables φ κ → rime.Ext) (y : RecoveryData (G φ κ)) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) : ENNReal :=
  ((unif (Fin ρ.n → Key)).bind fun seed => (returned (identities (κ := κ) (X := code g) seed)).elim (.pure false) fun vk =>
    (lawWith (host code g) A ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩).map
      fun z => !z.2.crashed && value (oracle g.oracles) () (ends y z.1 z.2.judged)) true
/-- At the row ρ, with no corrupt party and for some fixed description and data, this chance is measurable in the tables, and
its mean is above zero. -/
def Reaches (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (φ : Fns) (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∃ p y who S, let A := network p (recordBytes p y) who S
    Measurable (signs code y A) ∧ 0 < ∫⁻ g, signs code y A g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure

/-! ## The code and the model end alike -/
abbrev start (vk : Model.Keys ρ (φ.world κ)) (seed : Fin ρ.n → Key) : Model.State ρ (φ.world κ) :=
  ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩
def keysAt (O : Oracles φ κ) (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world κ) :=
  fun j => if j ∉ κ.C then some (φ.pub (hk O (.identity (seed j)))) else none
def both (g : Tables φ κ) (vk : Model.Keys ρ (φ.world κ)) (x : (face φ κ).O ⊕ Call φ κ) (u : Front φ κ × Model.State ρ (φ.world κ)) :=
  (Common.fixed g ((front vk x u.1).serve (Model.host tests (face φ κ)) u.2)).map fun r => (r.1.1, r.1.2, r.2)
abbrev modelled (y : RecoveryData (G φ κ)) (A : Net φ κ (Read φ κ)) :=
  play (Model.setup.via (face φ κ).text) (Model.host tests (face φ κ)) (fun z m => (ends y z m).via (face φ κ).text) (toModel fun _ => A)
theorem still_ends (y f) (s : Model.State ρ (φ.world κ)) : NoDraw (ends y f s) :=
  have h (y) : NoDraw (hf (φ := φ) (κ := κ) y) := noDraw_call _
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ => noDraw_bind (still_digest h _ _) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (still_steer h _ _ _ _ _) fun _ =>
      still_elim trivial fun _ => still_elim trivial fun _ => noDraw_bind (noDraw_bind (noDraw_bind (still_recompute h _ _ _) fun _ =>
        noDraw_bind (h _) fun _ => trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem model_law (y) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) : Common.fixed g (modelled y A) =
    (unif (Fin ρ.n → Key)).bind fun seed => (lawWith (both g (keysAt g.oracles seed)) A
      (Front.start, start (keysAt g.oracles seed) seed)).map fun z => value (oracle g.oracles) () (ends y z.1 z.2.2) := by
  have first : Common.fixed g (Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (keysAt g.oracles seed, start (keysAt g.oracles seed) seed) := by
    have once : Once (Fin ρ.n → Key) (Model.setup (ρ := ρ) (W := φ.world κ)) :=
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
theorem code_law (R : Refines) (hρ : ρ ∈ served) (md : Form.mode ≠ .wanted) (code : Tables φ κ → rime.Ext)
    (hc : ∀ g, Computes (X := code g) φ g.oracles) (all : ∀ x, φ.made x) (y) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) :
    signs code y A g = Common.fixed g (modelled y A) true := by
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
  refine lawWith_together (fun s u => Sim g.oracles L ∅ (keysAt g.oracles seed) s u.1 u.2) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · have (l : Model.Log ρ (φ.world κ)) : heard l = l := List.filter_eq_self.2 fun _ _ => by simp [read, md]
    have e : s.judged.log = u.2.log := (this _).symm.trans (h.log.trans (this _))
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
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h τ y fun _ _ => Finset.notMem_empty _
        simp only [e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨all _, if_pos hj⟩, rfl, rfl, fun _ a => by simp [start] at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩

/-! ## One path of a network -/
def walk (g : Tables φ κ) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world κ)) : Net φ κ α → Front φ κ × Model.State ρ (φ.world κ) → α × Front φ κ × Model.State ρ (φ.world κ)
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
omit [Form] in
theorem cut_congr {o o' : Encoding.Stream} {N : ℕ} (h : ∀ p < N, o p = o' p) (a m) (l : a + m ≤ N) : o.cut a m = o'.cut a m :=
  funext fun i => h _ (by have := i.isLt; omega)
theorem read_congr {G : Setting} {o o' : Encoding.Stream} {N : ℕ} (h : ∀ p < N, o p = o' p)
    (l : 100 + 4416 * (pieceSets G).length + 32 * G.width ≤ N) (x : Point G) : Encoding.read o x = Encoding.read o' x := by
  have c := cut_congr h
  cases x
  case draw x => cases x <;> simp only [Encoding.read, readName] <;> exact c _ _ (by omega)
  case dealDraw x => cases x <;> simp only [Encoding.read, readDeal] <;> exact c _ _ (by omega)
  case pad => exact funext fun k => c _ _ (by have := k.isLt; omega)
  case image i _ =>
    have : (dealtBy i).length ≤ (pieceSets G).length := List.length_filter_le ..
    simp only [Encoding.read]
    exact Prod.ext (c _ _ (by omega)) (funext fun k => wide_congr fun p hp => h _ (by have := k.isLt; omega))
  case rootKey => simp only [Encoding.read]; exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
  case rho => simp only [Encoding.read]; exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
  all_goals simp only [Encoding.read]; exact c _ _ (by omega)
omit [Form] in
theorem masked_congr {W : World ρ.n} {o o' : Encoding.Stream} {N : ℕ} (h : ∀ p < N, o p = o' p) (l : 100 + 1920 * ρ.K ≤ N)
    (x : Masked.Point ρ W) : readMasked o x = readMasked o' x := by
  cases x
  case commit =>
    simp only [readMasked]
    refine Prod.ext (cut_congr h _ _ (by omega)) (funext fun k => funext fun i => ?_)
    have := k.isLt; have := i.isLt
    have : 1920 * k.val + 1920 ≤ 1920 * ρ.K := by omega
    simp only [Stream.wrap, Stream.field, show bits 1 = 10 by decide]
    rw [h, h (_ + 1), h (_ + 2), h (_ + 3)] <;> omega
  all_goals simp only [readMasked]; exact cut_congr h _ _ (by omega)
set_option maxRecDepth 20000 in
theorem read_tables (hρ : ρ ∈ served) (O : Oracles φ κ) : oracle (tables O).oracles = oracle O := by
  have low (y p) (h : p < (coding φ κ).L) : (tables O).oracles.shake256 y p = O.shake256 y p := by
    show Whole.stream ((O.shake256 y).cut 0 (coding φ κ).L) p = _
    rw [Whole.stream, dif_pos h, Encoding.Stream.cut, Nat.zero_add]
  have t2 := (masked_sizes hρ).1
  have b10 : 10 ≤ bits ρ.t := (show bits 1 = 10 by decide) ▸ Nat.size_le_size (by omega)
  have big : 100 + 4416 * (pieceSets (G φ κ)).length + 32 * (G φ κ).width + 1920 * (ρ.K + 4) ≤ (coding φ κ).L :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by show _ ≤ 192 * bits ρ.t; omega)) _
  funext z
  cases z with
  | a rho =>
    funext r s
    have e : ∃ q, spotBytes q = spotBytes (rho, r, s) := ⟨_, rfl⟩
    simp only [oracle, Oracles.matrix, Tables.oracles, dif_pos e, spotBytes_injective e.choose_spec, tables, cut_stream]
  | f y =>
    show ((tables O).oracles.shake256 y).cut 0 256 = (O.shake256 y).cut 0 256
    exact cut_congr (low y) 0 256 (le_trans (by generalize (pieceSets (G φ κ)).length = a; generalize (G φ κ).width = b; omega) big)
  | s x => exact masked_congr (low _) (by omega) x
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
theorem text_bytes (b : Bytes) (h : b.length < 2 ^ 20) : bytes (text b).val = b := by
  obtain ⟨d, e, hd⟩ := slice_ok b (by have := usize_big; omega)
  rw [text, e, returned_ok]; exact hd

/-! ## The steps of one process -/
section
variable (O : Oracles φ κ) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world κ)) (f : Front φ κ) (m : Model.State ρ (φ.world κ))
  {n : ℕ} {g a} (e : m.processes[n]? = some (g, a)) (b : Slice U8)
theorem decode_eq {P : α → Prop} {y} (h : P y) (u : ∀ x, P x → x = y) : decode P = some y := by
  rw [decode, dif_pos ⟨y, h⟩]; exact congrArg some (u _ (Exists.choose_spec _))
theorem do_recover {p y z i} (hf : f.description = some p) (hm : m.description = some p) (hi : i ∉ κ.C) (hb : IsRecord p (bytes b.val) y)
    (h : run O () (recover p (m.seed i) i y) = some z) : under O τ (front vk (.inr (.recover i b)) f) m =
      ((some [], { f with processes := f.processes ++ [i] }), { m with processes := m.processes ++ [z] }) := by
  simp only [front, bind_eq hf, decode_eq hb fun _ a => record_unique a hb, Option.elim_some, under_map,
    at_recover O τ m i y p hm, if_neg hi, h]; rfl
omit [Form] in
theorem decode_inj {β : Type} {F : α → β} (h : Injective F) (y d : α) : (decode (F · = F y)).getD d = y := by
  have e : ∃ x, F x = F y := ⟨y, rfl⟩
  rw [decode, dif_pos e]; exact h e.choose_spec
/-- A step of process n leaves the other processes alone, and adds to the log. -/
structure Beside (n : ℕ) (f' : Front φ κ) (m' : Model.State ρ (φ.world κ)) : Prop where
  (front : f'.processes = f.processes) (model : m'.processes = m.processes) (desc : m'.description = m.description) (log : m.log ⊆ m'.log)
  (others : ∀ n' ≠ n, f'.dropped n' = f.dropped n' ∧ f'.signers n' = f.signers n' ∧ m'.kept n' = m.kept n')
theorem beside_of {f' : Front φ κ} {gid i st l} (h1 : f'.processes = f.processes) (h2 : ∀ n' ≠ n, f'.dropped n' = f.dropped n' ∧ f'.signers n' = f.signers n') :
    Beside f m n f' (after m n gid i st l) :=
  ⟨h1, rfl, rfl, List.subset_append_right .., fun n' h => ⟨(h2 n' h).1, (h2 n' h).2, update_of_ne h ..⟩⟩
theorem do_respond {hd : Dig} {want z} (hb : bytes b.val = hd.bytes ++ flagBytes want) (h : f.held n hd = some z) (four : (univ.filter (want ·)).card ≤ 4) :
    under O τ (front vk (.inr (.respond n b)) f) m = ((some (responsesBytes (cut want z)), f.hold n hd none), m) := by
  obtain rfl := handle_eq hb
  simp only [front, under_pure, h, Option.bind_some]
  rw [decode_eq (y := want) ⟨hb, four⟩ fun _ a => flagBytes_inj (List.append_cancel_left (a.1.symm.trans hb))]; rfl
include e
theorem do_offer : ∃ f' m', under O τ (front vk (.inr (.offer n)) f) m = ((some (hs O (.handle τ.2)).bytes, f'), m') ∧ Beside f m n f' m' ∧
    f'.dropped n 0 (hs O (.handle τ.2)) = false ∧ (m'.kept n).offered (hs O (.handle τ.2)) := by
  refine ⟨f.mark n 0 (hs O (.handle τ.2)) false, _, by
    simp only [front, under_map, at_request O τ m n _ g a e]; rw [step_offer]; rfl, beside_of f m rfl (mark_other f n 0 _ false), ?_, ?_⟩ <;>
    simp [Front.mark, after]
theorem do_commit {hd : Dig} {salt : Key} (hb : bytes b.val = hd.bytes ++ salt.bytes) (h0 : f.dropped n 0 hd = false) (h1 : (m.kept n).offered hd)
    (h2 : ∀ k, ((valuesAt O g a hd salt).nonce k).isSome) : ∃ f' m', under O τ (front vk (.inr (.commit n b)) f) m =
      ((some (commitBytes ((valuesAt O g a hd salt).commit, paddedAt g (valuesAt O g a hd salt), hs O (.handle τ.2))), f'), m') ∧
      Beside f m n f' m' ∧ f'.dropped n 1 hd = false ∧ (m'.kept n).committed hd = some (valuesAt O g a hd salt) := by
  have l : b.length = 96 := by simpa using congrArg List.length hb
  obtain rfl : fixed 32 (b.val.drop 64) = salt := by rw [fixed, bytes_drop, hb, List.drop_left' (length_B _), fix_B]
  obtain rfl := handle_eq hb
  refine ⟨(f.mark n 0 (hs O (.handle τ.2)) false).mark n 1 (handle b) false, _, by
    simp only [front, l, h0, ne_eq, not_true, Bool.false_eq_true, or_self, if_false, under_map, at_request O τ m n _ g a e]
    rw [step_commit, if_pos h1, if_pos h2]; rfl,
    beside_of f m rfl fun n' h => ⟨(mark_other _ n 1 _ false n' h).1.trans (mark_other f n 0 _ false n' h).1, rfl⟩, ?_, ?_⟩ <;> simp [Front.mark, after]
theorem do_reveal (hρ : ρ ∈ served) {hd S cms sum v} {u : U16} {nil : Slice U8} (e' : f.processes[n]? = some a.i)
    (hb : ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val) (.reveal hd S cms sum [] [])) (hu : Approves u nil nil S [] [])
    (h0 : f.dropped n 1 hd = false) (h1 : (m.kept n).committed hd = some v) (h2 : cms a.i = v.commit) :
    ∃ f' m', under O τ (front vk (.inr (.reveal n b u nil nil)) f) m = ((some v.sd.bytes, f'), m') ∧ Beside f m n f' m' ∧
      f'.dropped n 2 hd = false ∧ f'.signers n hd = some S ∧ (m'.kept n).revealed hd = some (v, Tie.named O g S cms sum [] []) ∧
      (g.gid, a.i, .bind S (Tie.named O g S cms sum [] []).ssid (format [] [])) ∈ m'.log := by
  refine ⟨{ f.mark n 2 hd false with signers := update f.signers n (update (f.signers n) hd S) }, _, by
    simp only [front, e', Option.bind_some, decode_eq hb fun _ a => reveal_unique hρ a hb, hu, h0, and_self, if_true, under_map,
      at_request O τ m n _ g a e]
    rw [step_reveal _ _ _ _ _ _ _ _ _ _ _ hb.1.1 hb.1.2.1, h1, Option.elim_some, if_pos h2]; rfl,
    beside_of f m rfl fun n' h => ⟨(mark_other f n 2 _ false n' h).1, update_of_ne h ..⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Front.mark, after]
theorem do_sign {hd S sd v c z} (hb : ReadsSign (φ := φ) (κ := κ) hd S (bytes b.val) (sd, fun _ => true)) (h0 : f.dropped n 2 hd = false)
    (h3 : f.signers n hd = some S) (h1 : (m.kept n).revealed hd = some (v, c)) (h2 : signAt O g a c v sd = some z) :
    ∃ m', under O τ (front vk (.inr (.sign n b)) f) m = ((some (shown (fun _ => true) z), f.hold n hd z), m') ∧ Beside f m n (f.hold n hd z) m' ∧
      (g.gid, a.i, .answer c.ssid (Tie.answered O g c sd (answerBytes z))) ∈ m'.log := by
  obtain rfl : handle b = hd := handle_eq (hb.1.trans (by rw [signBytes, List.append_assoc]))
  refine ⟨after m n g.gid a.i { m.kept n with revealed := update (m.kept n).revealed (handle b) none }
    [.answer c.ssid (Tie.answered O g c sd (answerBytes z))], ?_, beside_of f m rfl fun _ _ => ⟨rfl, rfl⟩, by simp [after]⟩
  simp only [front, h0, h3, Option.bind_some, decode_eq hb fun _ a => sign_unique a hb, under_map, at_request O τ m n _ g a e]
  rw [step_sign, h1]; simp only [Option.elim_some, h2, Option.map_some]
omit e in
theorem ends_true {p y x σ} {r : Read φ κ} (d : Desk φ κ) (k) (h1 : m.description = some p) (h2 : run O () (check p y) = some g)
    (hA : g.A = O.matrix g.rho) (hc : d.ctx = [] ∧ d.msg = [])
    (hW : openSum ρ.t (r.sum k - (∑ j, (hs O (.commit g.gid j (r.sd j))).2) k) = d.opened k) (hx : d.pick O g k = some x)
    (hσ : d.combined O g k x (∑ j, (r.z j k).getD 0) = some σ) (hz : ∀ j, (r.z j k).isSome)
    (h4 : Model.Released (Rime.under (G := G φ κ) m.log g.gid) x.point) : value (oracle O) () (ends y r m) = true := by
  have acc := (Combine.assembles _ _ O g d k x _ hA (by rw [hc.1]; decide) hx).1 σ hσ
  have mu : value (oracle O) () (digest hf g.pk (format [] [])) = d.mu O g := by rw [Desk.mu, hc.1, hc.2]
  rw [hc.1, hc.2] at acc
  unfold run at h2
  have pad (j) : value (oracle O) () (padOf g j (r.sd j)) = hs O (.commit g.gid j (r.sd j)) := rfl
  simp only [ends, h1, Option.elim_some, value_bind, h2, mu, value_each, pad]
  refine (value_pure ..).trans (decide_eq_true ⟨k, ?_⟩)
  rw [hW, show value (oracle O) () (steer hf g.A g.key ρ.hidden (d.mu O g) (d.opened k)) = some x from hx, Option.elim_some,
    show combined g (d.mu O g) (d.opened k) x _ = some σ from hσ, Option.elim_some, value_bind]
  exact ⟨acc, hz, h4⟩
end

/-! ## The run of two parties -/
theorem combining {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) (fresh) (d : Desk (fns ρ) (caps toy)) (k : Fin ρ.K)
    (ho : d.opened k = fun _ => (w : Fq)) : ∃ x σ, d.pick (oracles toy) (group toy fresh) k = some x ∧
      d.combined (oracles toy) (group toy fresh) k x (ρ.t • modq fun _ => a) = some σ := by
  obtain ⟨x, hx⟩ : ∃ x, d.pick (oracles toy) (group toy fresh) k = some x :=
    Option.isSome_iff_exists.1 (picked toy _ (d.mu (oracles toy) (group toy fresh)) (d.opened k))
  obtain ⟨j, -, e⟩ := Combine.pick_facts _ _ d k hx
  have key : (group toy fresh).key = 0 := sum_eq_zero fun C _ => congrFun (publics_img toy fresh hρ) C
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (combines toy j x.ctilde x.c (cells (group toy fresh).A ρ.hidden (d.opened k)).shift)
  refine ⟨x, s, hx, ?_⟩
  rw [Combine.combined_eq _ _ d k (congrArg Pick.point e), key]
  simpa only [ho, show (group toy fresh).A = 0 from matrix_zero toy _] using hs
theorem commit_inj {x y : Dig × Wraps ρ × Dig} (h : commitBytes x = commitBytes y) : x = y := by
  obtain ⟨a, b⟩ := List.append_inj' h (by simp)
  obtain ⟨c, d⟩ := List.append_inj a (by simp)
  exact Prod.ext (inj_B.1 c) (Prod.ext (wraps_inj d) (inj_B.1 b))
theorem rows_K (hρ : ρ ∈ served) (hn : ρ.n = 2) : ρ.K ≤ 12 :=
  lowered (P := fun ρ => ρ.n = 2 → ρ.K ≤ 12) (fun ρ m _ _ b e => b.trans ((by decide : ∀ ρ ∈ rows, ρ.n = 2 → ρ.K ≤ 12) ρ m e)) ρ (served_rows hρ) hn
theorem record_small {a b w v} (toy : Toy ρ a b w v) (hn : ρ.n = 2) (ht : ρ.t = 2) :
    (recordBytes (description toy) (record toy 0)).length < 2 ^ 20 := by
  obtain ⟨c, e, ⟨l, -⟩, -⟩ := (isRecord toy 0).parts
  rw [e, List.length_append, l]
  have : (idsLens (fns ρ) (caps toy)).sum ≤ 2 * 128 := (List.sum_le_card_nsmul _ 128 fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; have := j.isLt; simp [idsLen, hn]; omega).trans (by simp [idsLens, parties, hn])
  have a : ((attempts ρ).elim [] le16).length ≤ 2 := by rw [attempt_length]; split <;> omega
  simp [headBytes, paramsBytes, Wire.attemptBytes, List.length_flatMap, parties, description, publicLen, imagesAt0, count, boxLen, pieceSets_length, hn, ht]
  omega
/-- On the tables of the toy functions, one path of the network ends in a signature. -/
theorem walks {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) (md : Form.mode ≠ .wanted) (hn : ρ.n = 2) (ht : ρ.t = 2) : ∃ who S,
    true ∈ (Common.fixed (tables (oracles toy)) (modelled (record toy 0)
      (network (description toy) (recordBytes (description toy) (record toy 0)) who S))).support := by
  let _ := outside (fns ρ) (oracles toy)
  let O := oracles toy; let p := description toy; let y := record toy 0; let g := group toy 0
  let S : SignerSet (G (fns ρ) (caps toy)) := ⟨univ, by rw [card_univ, Fintype.card_fin]; exact hn.trans ht.symm⟩
  let i : Fin ρ.n := ⟨0, by omega⟩; let j : Fin ρ.n := ⟨1, by omega⟩
  have each {P : Fin ρ.n → Prop} (h₀ : P i) (h₁ : P j) (l) : P l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  choose s hr hi hz using recovers toy 0 hρ
  let hd : Dig := hs O (.handle 0)
  let u (l : Fin ρ.n) := valuesAt O g (s l) hd 0
  have dr : Drawn toy g u := ⟨fun j k => values_nonce .., fun j => by dsimp only [u]; have := hi j; generalize s j = z at this ⊢; subst this; rfl⟩
  have K := masked_facts ρ hρ
  let k : Fin ρ.K := ⟨0, by omega⟩
  let c := Whole.named toy S g u
  obtain ⟨x, σ, hx, hσ⟩ := combining toy hρ 0 (deskAt toy S g (fun _ => hd) u) k (opens toy (matrix_zero toy _) S u dr.1 k)
  have h₁ := text_bytes (recordBytes p y) (record_small toy hn ht)
  have h₂ := text_bytes (hd.bytes ++ B.bytes (0 : Key)) (by simp)
  have h₃ := text_bytes (revealBytes hd S (fun l => (u l).commit) (∑ l, paddedAt g (u l)) [] []) (by
    have := congrArg List.length (members_eq S.1 fun l => (u l).commit)
    rw [row_length, listOf_length, S.2] at this
    simp only [revealBytes, this, wraps_length, le16, List.length_append, List.length_cons, List.length_nil, length_B]
    change _ + _ + 64 * ρ.t + _ + _ + _ < _
    have := rows_K hρ hn; omega)
  have h₄ := text_bytes (signBytes hd S fun l => (u l).sd) (by
    rw [signBytes, List.length_append, row_length, listOf_length, S.2, length_B]; change _ + 48 * ρ.t < _; omega)
  have hnil := text_bytes [] (by decide)
  have named : (3#u16).val = setNo S.1 := by
    show 3 = ∑ l : Fin ρ.n, 2 ^ l.val
    rw [← Finset.sum_range (f := (2 ^ ·)), hn]; rfl
  let who (m : ℕ) : Fin ρ.n := if m = 0 then i else j
  let A := network p (recordBytes p y) who S
  refine ⟨who, S, ?_⟩
  show true ∈ (Common.fixed (tables O) (modelled y A)).support
  have same := read_tables hρ O
  rw [model_law, PMF.mem_support_bind_iff]
  refine ⟨seedOf, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).2 ⟨_, walk_mem _ (0, 0) _ _ _, ?_⟩⟩
  have vk : keysAt (tables O).oracles seedOf = fun l => some (p.keys l) := funext fun l => by
    rw [keysAt, if_pos (show l ∉ (caps toy).C from Finset.notMem_empty _), hk, same]; exact congrArg some (lists toy l).2.symm
  rw [vk, same]
  have r₁ : IsRecord p (bytes (text (recordBytes p y)).val) y := by rw [h₁]; exact isRecord toy 0
  have r₃ (l) : ReadsReveal (φ := fns ρ) (κ := caps toy) (s l).i (bytes (text (revealBytes hd S (fun l => (u l).commit) (∑ l, paddedAt g (u l)) [] [])).val) (.reveal hd S (fun l => (u l).commit) (∑ l, paddedAt g (u l)) [] []) :=
    ⟨⟨mem_univ _, by decide, h₃⟩, fun _ _ _ _ _ _ e l n => by cases e; exact absurd (mem_univ l) n⟩
  have r₄ : ReadsSign (φ := fns ρ) (κ := caps toy) hd S (bytes (text (signBytes hd S fun l => (u l).sd)).val) (fun l => (u l).sd, fun _ => true) :=
    ⟨by rw [IsSign, if_neg md, List.append_nil, h₄], fun l n => absurd (mem_univ l) n, fun _ => rfl⟩
  have sg (l) := sign_all toy hρ hi hz S dr l (sd := fun l => (u l).sd) fun _ => rfl
  have nonce (l k) : ((valuesAt O g (s l) hd 0).nonce k).isSome := by rw [values_nonce]; rfl
  let ks : Model.Keys ρ ((fns ρ).world (caps toy)) := fun l => some (p.keys l)
  let m₀ : Model.State ρ _ := { start ks seedOf with description := p, processes := [(g, s i), (g, s j)] }
  let f₀ : Front (fns ρ) (caps toy) := { Front.start with description := p, processes := [i, j] }
  have at₀ {m : Model.State ρ _} (h : m.processes = m₀.processes) : m.processes[0]? = some (g, s i) := by rw [h]; rfl
  have at₁ {m : Model.State ρ _} (h : m.processes = m₀.processes) : m.processes[1]? = some (g, s j) := by rw [h]; rfl
  obtain ⟨f₁, m₁, e₁, n₁, a₁, a₁'⟩ := do_offer O (0, 0) ks f₀ m₀ (at₀ rfl)
  obtain ⟨f₂, m₂, e₂, n₂, a₂, a₂'⟩ := do_offer O (0, 0) ks f₁ m₁ (at₁ n₁.model)
  have t₂ := n₂.model.trans n₁.model
  obtain ⟨f₃, m₃, e₃, n₃, a₃, a₃'⟩ := do_commit O (0, 0) ks f₂ m₂ (at₀ t₂) _ h₂ ((n₂.others 0 (by decide)).1 ▸ a₁) ((n₂.others 0 (by decide)).2.2 ▸ a₁') (nonce i)
  have t₃ := n₃.model.trans t₂
  obtain ⟨f₄, m₄, e₄, n₄, a₄, a₄'⟩ := do_commit O (0, 0) ks f₃ m₃ (at₁ t₃) _ h₂ ((n₃.others 1 (by decide)).1 ▸ a₂) ((n₃.others 1 (by decide)).2.2 ▸ a₂') (nonce j)
  have t₄ := n₄.model.trans t₃
  have w₄ : f₄.processes = [(s i).i, (s j).i] := by rw [n₄.front, n₃.front, n₂.front, n₁.front, hi, hi]
  obtain ⟨f₅, m₅, e₅, n₅, a₅, c₅, a₅', l₅⟩ := do_reveal O (0, 0) ks f₄ m₄ (at₀ t₄) _ hρ (by rw [w₄]; rfl) (r₃ i) ⟨named, hnil, hnil⟩
    ((n₄.others 0 (by decide)).1 ▸ a₃) ((n₄.others 0 (by decide)).2.2 ▸ a₃') (by rw [hi])
  have t₅ := n₅.model.trans t₄
  obtain ⟨f₆, m₆, e₆, n₆, a₆, c₆, a₆', -⟩ := do_reveal O (0, 0) ks f₅ m₅ (at₁ t₅) _ hρ (by rw [n₅.front, w₄]; rfl) (r₃ j) ⟨named, hnil, hnil⟩
    ((n₅.others 1 (by decide)).1 ▸ a₄) ((n₅.others 1 (by decide)).2.2 ▸ a₄') (by rw [hi])
  have t₆ := n₆.model.trans t₅
  obtain ⟨m₇, e₇, n₇, l₇⟩ := do_sign O (0, 0) ks f₆ m₆ (at₀ t₆) _ r₄ ((n₆.others 0 (by decide)).1 ▸ a₅) ((n₆.others 0 (by decide)).2.1 ▸ c₅)
    ((n₆.others 0 (by decide)).2.2 ▸ a₅') (sg i)
  obtain ⟨m₈, e₈, n₈, l₈⟩ := do_sign O (0, 0) ks (f₆.hold 0 hd (some fun _ => some (resp toy S i))) m₇ (at₁ (n₇.model.trans t₆)) _ r₄ ((n₇.others 1 (by decide)).1 ▸ a₆)
    ((n₇.others 1 (by decide)).2.1 ▸ c₆) ((n₇.others 1 (by decide)).2.2 ▸ a₆') (sg j)
  replace e₁ : _ = ((some hd.bytes, f₁), m₁) := e₁
  replace e₂ : _ = ((some hd.bytes, f₂), m₂) := e₂
  replace e₃ : _ = ((some (commitBytes ((u i).commit, paddedAt g (u i), hd)), f₃), m₃) := e₃
  replace e₄ : _ = ((some (commitBytes ((u j).commit, paddedAt g (u j), hd)), f₄), m₄) := e₄
  replace e₅ : _ = ((some (u i).sd.bytes, f₅), m₅) := e₅
  replace e₆ : _ = ((some (u j).sd.bytes, f₆), m₆) := e₆
  have pick {β : Type} (F : Fin ρ.n → β) (l : Fin ρ.n) : (if l.val = 0 then F i else F j) = F l := each (P := fun l => (if l.val = 0 then F i else F j) = F l) rfl rfl l
  have seen {l z} (h : (g.gid, l, z) ∈ m₈.log) : (l, z) ∈ Rime.under (G := G (fns ρ) (caps toy)) m₈.log g.gid :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, decide_eq_true rfl⟩, rfl⟩
  have pads : (∑ l, (hs O (.commit g.gid l (u l).sd)).2) = ∑ l ∈ S.1, (u l).pad := sum_congr rfl fun l _ => by rw [dr.2]
  have mem (z : Vec 5 Fq) : (k.val, x.point) ∈ Tie.answered O g c (fun l => (u l).sd) (answerBytes fun _ : Fin ρ.K => some z) := by
    refine List.mem_filterMap.2 ⟨k, List.mem_finRange k, ?_⟩
    rw [answerBytes, flag_bit, if_pos (Option.isSome_some ..), picks, value_each,
      show (∑ l ∈ c.S.1, (hs O (.commit g.gid l (u l).sd)).2) = ∑ l ∈ S.1, (u l).pad from pads]
    have : value (oracle O) () (steer hf g.A g.key ρ.hidden c.mu (openSum ρ.t (c.sum k - (∑ l ∈ S.1, (u l).pad) k))) = some x := by
      rw [← hx, Desk.pick, show c.mu = (deskAt toy S g (fun _ => hd) u).mu O g by
        simp only [c, sessionAt, muAt, Desk.mu, deskAt, desk, digest, value_bind, value_pure, value_hf, O]]
      simp only [c, sessionAt, Desk.opened, Desk.sum, deskAt, desk, g, O]
    beta_reduce; rw [this]; rfl
  have last (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)) (h : ∀ l, z l k = some (resp toy S l)) :
      value (oracle O) () (ends y ⟨∑ l, paddedAt g (u l), fun l => (u l).sd, z⟩ m₈) = true := by
    refine ends_true (σ := σ) O m₈ (deskAt toy S g (fun _ => hd) u) k (by rw [n₈.desc, n₇.desc, n₆.desc, n₅.desc, n₄.desc, n₃.desc, n₂.desc, n₁.desc])
      (Whole.checks toy 0) rfl ⟨rfl, rfl⟩ (by dsimp only; rw [pads]; simp only [Desk.opened, Desk.sum, deskAt, desk, g, S]) hx ?_ (fun l => by dsimp only; rw [h]; rfl)
      ⟨S, c.ssid, k, ⟨_, _, seen (n₈.log (n₇.log (n₆.log l₅)))⟩, fun l _ _ => each (P := fun l => ∃ pts, (l, Note.answer c.ssid pts) ∈ _ ∧ (k.val, x.point) ∈ pts)
        ⟨_, hi i ▸ seen (n₈.log l₇), mem _⟩ ⟨_, hi j ▸ seen l₈, mem _⟩ l⟩
    simp only [h, Option.getD_some, sum_add_distrib, show ∑ l, Whole.spread S.1 l = 0 from spread_sum S.1, add_zero, sum_const, show #(univ : Finset (Fin ρ.n)) = ρ.t from S.2]
    exact hσ
  have v (l : Fin ρ.n) : (decode (commitBytes · = commitBytes ((u l).commit, paddedAt g (u l), hd))).getD 0 = ((u l).commit, paddedAt g (u l), hd) :=
    decode_inj (fun _ _ => commit_inj) _ _
  have back (z : Fin ρ.K → Option (Vec 5 Fq)) : (decode (answerBytes · = answerBytes z)).getD (fun _ => none) = z :=
    decode_inj (fun _ _ => answerBytes_inj) _ _
  simp only [A, network, twice, show who 0 = i from rfl, show who 1 = j from rfl]
  rw [walk_ask same _ (show under O (0, 0) (front ks (.inr (.name p)) Front.start) (start ks seedOf) =
      ((none, { Front.start with description := p }), { start ks seedOf with description := p }) by
    simp only [front, under_map, at_name]; rw [if_pos ⟨rfl, names toy, fun _ _ => rfl⟩, if_pos ⟨trivial, names toy, fun _ _ => rfl⟩]),
    walk_ask same (f' := { f₀ with processes := [i] }) (m' := { m₀ with processes := [(g, s i)] }) _
      (do_recover O _ _ _ _ _ (i := i) rfl rfl (Finset.notMem_empty _) r₁ (by exact hr i)),
    walk_ask same (f' := f₀) (m' := m₀) _ (do_recover O _ _ _ _ _ (i := j) rfl rfl (Finset.notMem_empty _) r₁ (by exact hr j)), walk_ask same _ e₁, walk_ask same _ e₂]
  simp only [Option.getD_some, ite_self]
  rw [walk_ask same _ e₃, walk_ask same _ e₄]
  simp only [Option.getD_some, fix_B, pick fun l => commitBytes ((u l).commit, paddedAt g (u l), hd), v]
  rw [walk_ask same _ e₅, walk_ask same _ e₆]
  simp only [Option.getD_some, pick fun l => (u l).sd.bytes, fix_B]
  rw [walk_ask same _ e₇, walk_ask same _ e₈]
  simp only [Option.getD_some, pick fun l => shown (fun _ => true) fun _ : Fin ρ.K => some (resp toy S l)]
  split
  · rename_i fl
    have all (l : Fin ρ.n) : (decode (flagBytes · = shown (fun _ => true) fun _ : Fin ρ.K => some (resp toy S l))).getD (fun _ : Fin ρ.K => false) =
        fun _ => true := by rw [shown, fl]; dsimp only; exact decode_inj (fun _ _ => flagBytes_inj) _ _
    simp only [all]
    generalize hw : (firstFour fun _ : Fin ρ.K => ∀ _ : Fin ρ.n, True) = want
    have low (k : Fin ρ.K) : want k = decide (k.val < 4) := by simp [← hw, firstFour, Fin.card_Iio, filter_gt_eq_Iio]
    have four : (univ.filter (want ·)).card ≤ 4 := by
      simpa using card_le_card_of_injOn (t := range 4) Fin.val (fun k h => by simpa [low] using h) Fin.val_injective.injOn
    have h₅ := text_bytes (hd.bytes ++ flagBytes want) (by have := rows_K hρ hn; simp [flagBytes]; omega)
    rw [walk_ask same _ (do_respond O _ _ _ _ (n := 0) _ (z := fun _ => some (resp toy S i)) h₅ (by simp [Front.hold, fl]) four),
      walk_ask same _ (do_respond O _ _ _ _ (n := 1) _ (z := fun _ => some (resp toy S j)) h₅ (by simp [Front.hold, fl]) four)]
    have joined (z : Vec 5 Fq) : flagBytes want ++ responsesBytes (cut want fun _ => some z) = answerBytes (cut want fun _ => some z) := by
      rw [answerBytes, show (fun k => (cut want (fun _ => some z) k).isSome) = want from funext fun k => by unfold cut; cases want k <;> rfl]; rfl
    simp only [Option.getD_some, pick fun l => responsesBytes (cut want fun _ : Fin ρ.K => some (resp toy S l)), joined, back, walk]
    exact last _ fun l => by rw [cut, low]; rfl
  · rename_i fl
    have plain (z : Fin ρ.K → Option (Vec 5 Fq)) : shown (fun _ => true) z = answerBytes z := by
      unfold shown; cases e : Form.mode <;> simp_all
    simp only [plain, back, walk]
    exact last _ fun _ => rfl
theorem reaches (R : Refines) {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) (md : Form.mode ≠ .wanted) (hn : ρ.n = 2) (ht : ρ.t = 2) :
    Reaches ρ := by
  obtain ⟨who, S, path⟩ := walks toy hρ md hn ht
  let O := oracles toy; let p := description toy; let y := record toy 0
  let A := network p (recordBytes p y) who S
  let code (t : Tables (fns ρ) (caps toy)) := outside (fns ρ) t.oracles
  have law := code_law R hρ md code (fun t => outside_computes ..) (fun _ => rfl) y A
  have : ∀ z, DiscreteMeasurableSpace ((face (fns ρ) (caps toy)).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face (fns ρ) (caps toy)).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by simp [avg, tsum_fintype]
  refine ⟨hρ, _, _, code, rfl, fun t => outside_computes .., p, y, who, S, ?_, ?_⟩
  · show Measurable (signs code y A); rw [funext law]; simp only [← one]; exact measurable_fixed _ _
  show 0 < ∫⁻ t, signs code y A t ∂_
  simp only [law]
  rw [show (∫⁻ t, Common.fixed t (modelled y A) true ∂Measure.infinitePi fun z => ((face (fns ρ) (caps toy)).ν z).toMeasure) =
    lazy (face (fns ρ) (caps toy)).ν (modelled y A) (fun _ => none) true by simp only [← one]; exact (drawn _ _ _ _ _ _).symm, pos_iff_ne_zero]
  refine Forges.lazy_pos _ (tables O) (fun z => ?_) true _ _ (fun _ _ e => by cases e) path
  rcases z with _ | _ | _
  · exact PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
  · exact PMF.mem_support_uniformOfFintype (α := B (coding (fns ρ) (caps toy)).L) _
  · exact PMF.mem_support_uniformOfFintype (α := Mat) _
omit [Form] in
/-- The runs: suites 1, 5 and 2, at 2 of 2, with the row's K and with K = 3 under fewer attempts. -/
def Runs : Prop := @Reaches { mode := .plain } (rowAt 12) ∧ @Reaches { mode := .plain } rowGauss ∧ @Reaches { mode := .flags } (rowAt 5) ∧
  @Reaches plainFew (rowAt 3) ∧ @Reaches plainFew { rowGauss with K := 3 } ∧ @Reaches flagsFew (rowAt 3)
omit [Form] in
theorem runs (h : ∀ [Form], Form.bound = false → Refines) : Runs :=
  ⟨@reaches { mode := .plain } _ (@h { mode := .plain } rfl) _ _ _ _ (toyAt 12) (List.mem_append_left _ (.head _)) nofun rfl rfl,
    @reaches { mode := .plain } _ (@h { mode := .plain } rfl) _ _ _ _ toyGauss (List.mem_append_right _ (.head _)) nofun rfl rfl,
    @reaches { mode := .flags } _ (@h { mode := .flags } rfl) _ _ _ _ (toyAt 5) (.head _) nofun rfl rfl,
    @reaches plainFew _ (@h plainFew rfl) _ _ _ _ (toyAt 3)
      (@lower_served plainFew (rowAt 12) (List.mem_append_left _ (.head _)) 3 (by decide) (by decide) nofun) nofun rfl rfl,
    @reaches plainFew _ (@h plainFew rfl) _ _ _ _ (toyGaussAt 3)
      (@lower_served plainFew rowGauss (List.mem_append_right _ (.head _)) 3 (by decide) (by decide) nofun) nofun rfl rfl,
    @reaches flagsFew _ (@h flagsFew rfl) _ _ _ _ (toyAt 3) (@lower_served flagsFew (rowAt 5) (.head _) 3 (by decide) (by decide) nofun) nofun rfl rfl⟩
end Rime.Tie.Witness.Reach
