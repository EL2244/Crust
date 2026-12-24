import Refine.Rime.Witness.Reach
import Refine.Rime.Witness.GatedSession
import Refine.Rime.Proof.Gated.GameTop
import Refine.Rime.Proof.Gated.Unique
/-! # Bound sessions: in the game on random tables, an honest session makes a signature with a chance above zero -/
noncomputable section
namespace Rime.Tie.Gated.Play.Reach
variable [Form]
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop Finset
open Common hiding fixed
open Rime.Masked (Values Wraps)
open Tie.Witness Tie.Witness.Whole
open Tie.Witness.Reach (text Read combined keysAt text_bytes decode_eq decode_inj cut_congr commit_inj rows_K record_small combining)
attribute [local irreducible] gaussianSample keyCheck cells choose Wide.intt
set_option linter.unusedSectionVars false
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## The honest network, and the end of its session -/
abbrev Net (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ)
def ask (y : Call φ κ) (k : Bytes → Net φ κ α) : Net φ κ α := .ask (.inr y) fun r => k (Option.getD r [])
def twice (y : ℕ → Call φ κ) (k : (ℕ → Bytes) → Net φ κ α) : Net φ κ α := ask (y 0) fun a => ask (y 1) fun b => k fun m => if m = 0 then a else b
/-- The network of Witness/Reach, which also lists the handles at Commit, removes the gates and passes the tags on. -/
def network (p : Description (G φ κ)) (data : Bytes) (who : ℕ → Fin ρ.n) (S : SignerSet (G φ κ)) : Net φ κ (Read φ κ) :=
  ask (.name p) fun _ => twice (fun m => .recover (who m) (text data)) fun _ => twice .offer fun h =>
  twice (fun m => .commit m (text (commitRequest (fix 64 (h m)) 0 S fun j => fix 64 (h j)))) fun c =>
  let v (j : Fin ρ.n) : Dig × Wraps ρ × Dig := (decode (commitBytes · = c j)).getD 0
  twice (fun m => .reveal m (text (revealBytes (fix 64 (h m)) S (fun j => (v j).1) (∑ j, (v j).2.1) [] [])) 3#u16 (text []) (text [])) fun e =>
  let w (j : Fin ρ.n) : Seed × (Fin ρ.n → B 80) := (fix 48 (e j), fun _ => fix 80 ((e j).drop 48))
  twice (fun m => .sign m (text (signRequest (who m) (fix 64 (h m)) S (cleared S w) (tagsFor w (who m))))) fun a =>
  let done (a : ℕ → Bytes) : Net φ κ (Read φ κ) :=
    .ret ⟨∑ j, (v j).2.1, cleared S w, fun j => (decode (answerBytes · = a j)).getD fun _ => none⟩
  if Form.mode = .flags then
    let want := firstFour fun k => ∀ j : Fin ρ.n, (decode (flagBytes · = a j)).getD (fun _ : Fin ρ.K => false) k
    twice (fun m => .respond m (text (h m ++ flagBytes want))) fun r => done fun m => flagBytes want ++ r m
  else done a
def hashed (y : Bytes) : BoundSessions.X (T φ κ) Out := call (BoundSessions.Ora.f y)
def padOf (g : Group (G φ κ)) (j : Fin ρ.n) (sd : Seed) : BoundSessions.X (T φ κ) (Dig × Wraps ρ) :=
  call (BoundSessions.Ora.s (T := T φ κ) (BoundSessions.Masked.Point.commit g.gid j sd))
/-- Check accepts the data y. At some attempt both parties sent a response and the host logged their answers, and the sum of
the responses combines to a signature that the verifier accepts. -/
def ends (y : RecoveryData (G φ κ)) (f : Read φ κ) (s : Table φ κ) : BoundSessions.X (T φ κ) Bool :=
  s.description.elim (pure false) fun p => do
    (← (BoundSessions.check p y).run).elim (pure false) fun g => do
      let mu ← digest hashed g.pk (format [] [])
      let pads ← each ρ.n fun j => padOf g j (f.sd j)
      let ok ← each ρ.K fun k => let W := openSum ρ.t (f.sum k - (∑ j, (pads j).2) k); do
        (← steer hashed g.A g.key ρ.hidden mu W).elim (pure False) fun x =>
          (combined g mu W x (∑ j, (f.z j k).getD 0)).elim (pure False) fun σ => do
            pure ((← accepts hashed 55 g.pk (format [] []) σ) ∧ (∀ j, (f.z j k).isSome) ∧ Model.Released (Rime.under (G := G φ κ) s.log g.gid) x.point)
      pure (decide (∃ k, ok k))
def signs (code : Tables φ κ → rime.Ext) (y : RecoveryData (G φ κ)) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) : ENNReal :=
  ((unif (Fin ρ.n → Key)).bind fun seed => (returned (identities (κ := κ) (X := code g) seed)).elim (.pure false) fun vk =>
    (lawWith (host code g) A (⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩, [], false⟩,
      fun _ _ _ => 0)).map fun z => !z.2.1.crashed && value (oracle g.oracles) () (ends y z.1 (judged z.2.1))) true
/-- At the row ρ, with no corrupt party and for some fixed description and data, the chance of such an end with no crash is
measurable in the tables, and its mean is above zero. -/
def Reaches (ρ : Row) : Prop := ρ ∈ served ∧ ∃ (φ : Fns) (κ : Caps ρ.n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∃ p y who S, let A := network p (recordBytes p y) who S
    Measurable (signs code y A) ∧ 0 < ∫⁻ g, signs code y A g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure

/-! ## The code and the model end alike -/
abbrev start (vk : Model.Keys ρ (φ.world κ)) (seed : Fin ρ.n → Key) : Table φ κ := ⟨seed, vk, none, [], [], fun _ => .empty, []⟩
def both (g : Tables φ κ) (vk : Model.Keys ρ (φ.world κ)) (x : (face φ κ).O ⊕ Call φ κ) (u : Front φ κ × Table φ κ) :=
  (Common.fixed g ((front vk x u.1).serve (BoundSessions.Model.host tests (face φ κ)) u.2)).map fun r => (r.1.1, r.1.2, r.2)
abbrev modelled (y : RecoveryData (G φ κ)) (A : Net φ κ (Read φ κ)) := play (BoundSessions.Model.setup.via (face φ κ).text)
  (BoundSessions.Model.host tests (face φ κ)) (fun z m => (ends y z m).via (face φ κ).text) (toModel fun _ => A)
theorem still_ends (y f) (s : Table φ κ) : NoDraw (ends y f s) :=
  have h (y) : NoDraw (hashed (φ := φ) (κ := κ) y) := noDraw_call _
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ => noDraw_bind (still_digest h _ _) fun _ =>
    noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (still_steer h _ _ _ _ _) fun _ =>
      still_elim trivial fun _ => still_elim trivial fun _ => noDraw_bind (noDraw_bind (noDraw_bind (still_recompute h _ _ _) fun _ =>
        noDraw_bind (h _) fun _ => trivial) fun _ => trivial) fun _ => trivial) fun _ => trivial
theorem model_law (y) (A : Net φ κ (Read φ κ)) (g : Tables φ κ) : Common.fixed g (modelled y A) =
    (unif (Fin ρ.n → Key)).bind fun seed => (lawWith (both g (keysAt g.oracles seed)) A
      (Front.start, start (keysAt g.oracles seed) seed)).map fun z => value (oracle g.oracles) () (ends y z.1 z.2.2) := by
  have first : Common.fixed g (BoundSessions.Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (keysAt g.oracles seed, start (keysAt g.oracles seed) seed) := by
    have once : Once (Fin ρ.n → Key) (BoundSessions.Model.setup (ρ := ρ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (BoundSessions.H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = keysAt g.oracles seed := funext fun j => by simp only [keysAt, value_ite]; split <;> rfl
    simp only [BoundSessions.Model.setup, value_bind, value_sample, value_each, value_pure]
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
theorem code_law [Gates] (R : Refines) (same : Same) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext)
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
  refine lawWith_together (fun (s : State φ κ) u => Sim g.oracles L (keysAt g.oracles seed) s.1 s.2 u.1 u.2) _ _ (fun z s u h => ?_)
    (fun x s u h => ?_) _ _ _ ?_
  · have e : (judged s.1).log = u.2.log := h.log
    have d : (judged s.1).description = u.2.description := h.desc
    simp only [h.alive, Bool.not_false, Bool.true_and, ends, e, d]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s.1 with crashed := true }, s.2),
        fun τ => ((under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).1.1,
          (under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).1.2, (under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law u.2 g _ y u.1)).trans (PMF.map_comp ..)
      · obtain ⟨s', l', e, h'⟩ := keeps same M ack h τ y
        simp only [show serve g.oracles τ.1 τ.2 y s = _ from e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, fun j hj => ⟨all _, if_pos hj⟩, rfl, rfl, fun _ a => by simp [start] at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩

/-! ## One path of a network -/
def walk (g : Tables φ κ) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world κ)) : Net φ κ α → Front φ κ × Table φ κ → α × Front φ κ × Table φ κ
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
theorem read_congr {G : Setting} {o o' : Encoding.Stream} {N : ℕ} (h : ∀ p < N, o p = o' p)
    (l : 100 + 4416 * (pieceSets G).length + 32 * G.width ≤ N) (x : BoundSessions.Point G) : BoundSessions.Encoding.read o x = BoundSessions.Encoding.read o' x := by
  have c := cut_congr h
  cases x
  case draw x => cases x <;> simp only [BoundSessions.Encoding.read, readName] <;> exact c _ _ (by omega)
  case dealDraw x => cases x <;> simp only [BoundSessions.Encoding.read, readDeal] <;> exact c _ _ (by omega)
  case pad => exact funext fun k => c _ _ (by have := k.isLt; omega)
  case image i _ =>
    have : (dealtBy i).length ≤ (pieceSets G).length := List.length_filter_le ..
    simp only [BoundSessions.Encoding.read]
    exact Prod.ext (c _ _ (by omega)) (funext fun k => wide_congr fun p hp => h _ (by have := k.isLt; omega))
  case rootKey => simp only [BoundSessions.Encoding.read]; exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
  case rho => simp only [BoundSessions.Encoding.read]; exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
  all_goals simp only [BoundSessions.Encoding.read]; exact c _ _ (by omega)
omit [Form] in
theorem masked_congr {W : World ρ.n} {o o' : Encoding.Stream} {N : ℕ} (h : ∀ p < N, o p = o' p) (l : 100 + 1920 * ρ.K ≤ N)
    (x : BoundSessions.Masked.Point ρ W) : BoundSessions.Whole.readMasked o x = BoundSessions.Whole.readMasked o' x := by
  cases x
  case commit =>
    simp only [BoundSessions.Whole.readMasked]
    refine Prod.ext (cut_congr h _ _ (by omega)) (funext fun k => funext fun i => ?_)
    have := k.isLt; have := i.isLt
    have : 1920 * k.val + 1920 ≤ 1920 * ρ.K := by omega
    simp only [Stream.wrap, Stream.field, show bits 1 = 10 by decide]
    rw [h, h (_ + 1), h (_ + 2), h (_ + 3)] <;> omega
  all_goals simp only [BoundSessions.Whole.readMasked]; exact cut_congr h _ _ (by omega)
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

/-! ## The steps of one process -/
section
variable (O : Oracles φ κ) (τ : Key × Seed) (vk : Model.Keys ρ (φ.world κ)) (f : Front φ κ) (m : Table φ κ)
  {n : ℕ} {g a} (e : m.processes[n]? = some (g, holding a)) (e' : f.processes[n]? = some a.i) (b : Slice U8)
theorem do_recover (same : Same) {p y z i} (hf : f.description = some p) (hm : m.description = some p) (hi : i ∉ κ.C) (hb : IsRecord p (bytes b.val) y)
    (h : Tie.run O () (recover p (m.seed i) i y) = some z) : under O τ (front vk (.inr (.recover i b)) f) m =
      ((some [], { f with processes := f.processes ++ [i] }), { m with processes := m.processes ++ [(z.1, holding z.2)] }) := by
  simp only [front, bind_eq hf, decode_eq hb fun _ a => record_unique a hb, Option.elim_some, under_map,
    at_recover O τ m same i y p hm, if_neg hi, h]; rfl
/-- A step of process n leaves the other processes alone, and adds to the log. -/
structure Beside (n : ℕ) (f' : Front φ κ) (m' : Table φ κ) : Prop where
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
theorem do_offer : ∃ f' m', under O τ (front vk (.inr (.offer n)) f) m = ((some (Tie.hs O (.handle τ.2)).bytes, f'), m') ∧ Beside f m n f' m' ∧
    f'.dropped n 0 (Tie.hs O (.handle τ.2)) = false ∧ (m'.kept n).offered (Tie.hs O (.handle τ.2)) := by
  refine ⟨f.mark n 0 (Tie.hs O (.handle τ.2)) false, _, by
    simp only [front, under_map, at_request O τ m n _ g a e]; rw [Gated.step_offer]; rfl, beside_of f m rfl (mark_other f n 0 _ false), ?_, ?_⟩ <;>
    simp [Front.mark, after]
include e'
theorem do_commit (hρ : ρ ∈ served) {hd salt S hds} (hb : ReadsCommit (φ := φ) (κ := κ) a.i hd (bytes b.val) (salt, S, hds)) (h0 : f.dropped n 0 hd = false)
    (h1 : (m.kept n).offered hd) (h2 : ∀ k, ((stampedAt O a g hd salt S hds τ.2).nonce k).isSome) :
    ∃ f' m', under O τ (front vk (.inr (.commit n b)) f) m = ((some (commitBytes ((stampedAt O a g hd salt S hds τ.2).commit,
      paddedAt g (stampedAt O a g hd salt S hds τ.2), Tie.hs O (.handle τ.2))), f'), m') ∧
      Beside f m n f' m' ∧ f'.dropped n 1 hd = false ∧ (m'.kept n).committed hd = some (stampedAt O a g hd salt S hds τ.2, S, hds) := by
  obtain rfl : handle b = hd := handle_eq (hb.1.trans (by rw [commitRequest, List.append_assoc, List.append_assoc]))
  refine ⟨(f.mark n 0 (Tie.hs O (.handle τ.2)) false).mark n 1 (handle b) false, _, by
    simp only [front, h0, e', Option.bind_some, decode_eq hb fun _ a => commit_unique hρ a hb, under_map, at_request O τ m n _ g a e]
    rw [Gated.step_commit, if_pos ⟨h1, hb.2.1, hb.2.2.1⟩]; dsimp only; rw [if_pos h2]; rfl,
    beside_of f m rfl fun n' h => ⟨(mark_other _ n 1 _ false n' h).1.trans (mark_other f n 0 _ false n' h).1, rfl⟩, ?_, ?_⟩ <;> simp [Front.mark, after]
theorem do_reveal (hρ : ρ ∈ served) {hd S cms sum v hds} {u : U16} {nil : Slice U8}
    (hb : ReadsReveal (φ := φ) (κ := κ) a.i (bytes b.val) (.reveal hd S cms sum [] [])) (hu : Approves u nil nil S [] [])
    (h0 : f.dropped n 1 hd = false) (h1 : (m.kept n).committed hd = some (v, S, hds)) (h2 : cms a.i = v.commit) :
    let c := Gated.sessionOf O g S cms sum [] [] hds
    ∃ f' m', under O τ (front vk (.inr (.reveal n b u nil nil)) f) m = ((some (valueBytes a.i S (valueAt a S v.sd c.ssid)), f'), m') ∧
      Beside f m n f' m' ∧ f'.dropped n 2 hd = false ∧ f'.signers n hd = some S ∧ (m'.kept n).revealed hd = some (v, c) ∧
      (g.gid, a.i, .bind S c.ssid (format [] [])) ∈ m'.log := by
  refine ⟨{ f.mark n 2 hd false with signers := update f.signers n (update (f.signers n) hd S) }, _, by
    simp only [front, e', Option.bind_some, decode_eq hb fun _ a => reveal_unique hρ a hb, Option.map_eq_map, Option.map_some, hu, h0, and_self,
      if_true, under_map, at_request O τ m n _ g a e]
    rw [Gated.step_reveal _ _ _ _ _ _ _ _ _ _ _ hb.1.1 hb.1.2.1, h1, Option.elim_some, if_pos rfl]; dsimp only; rw [if_pos h2]; rfl,
    beside_of f m rfl fun n' h => ⟨(mark_other f n 2 _ false n' h).1, update_of_ne h ..⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Front.mark, after]
theorem do_sign {hd S sd t v c z} (hb : ReadsSign (φ := φ) (κ := κ) a.i hd S (bytes b.val) (sd, t)) (h0 : f.dropped n 2 hd = false)
    (h3 : f.signers n hd = some S) (h1 : (m.kept n).revealed hd = some (v, c)) (h2 : signedAt O a g c v sd t = some z) :
    ∃ m', under O τ (front vk (.inr (.sign n b)) f) m = ((some (shown (fun _ => true) z), f.hold n hd z), m') ∧ Beside f m n (f.hold n hd z) m' ∧
      (g.gid, a.i, .answer c.ssid (Tie.answered O g (bare c) sd (answerBytes z))) ∈ m'.log := by
  obtain rfl : handle b = hd := handle_eq (hb.1.trans (by rw [signRequest, signBytes, List.append_assoc]))
  refine ⟨after m n g.gid a.i { m.kept n with revealed := update (m.kept n).revealed (handle b) none }
    [.answer c.ssid (Tie.answered O g (bare c) sd (answerBytes z))], ?_, beside_of f m rfl fun _ _ => ⟨rfl, rfl⟩, by simp [after]⟩
  simp only [front, h0, h3, e', Option.bind_some, decode_eq hb fun _ a => sign_unique a hb, under_map, at_request O τ m n _ g a e]
  rw [Gated.step_sign, h1]; simp only [Option.elim_some, h2, Option.map_some]
omit e e' in
theorem ends_true (same : Same) {p y x σ} {r : Read φ κ} (d : Desk φ κ) (k) (h1 : m.description = some p) (h2 : Tie.run O () (check p y) = some g)
    (hA : g.A = O.matrix g.rho) (hc : d.ctx = [] ∧ d.msg = [])
    (hW : openSum ρ.t (r.sum k - (∑ j, (Tie.hs O (.commit g.gid j (r.sd j))).2) k) = d.opened k) (hx : d.pick O g k = some x)
    (hσ : d.combined O g k x (∑ j, (r.z j k).getD 0) = some σ) (hz : ∀ j, (r.z j k).isSome)
    (h4 : Model.Released (Rime.under (G := G φ κ) m.log g.gid) x.point) : value (oracle O) () (ends y r m) = true := by
  have acc := (Combine.assembles _ _ O g d k x _ hA (by rw [hc.1]; decide) hx).1 σ hσ
  have h (y) : value (oracle O) () (hashed y) = value (Tie.oracle O) () (hf y) := rfl
  have mu : value (oracle O) () (digest hashed g.pk (format [] [])) = d.mu O g := by
    simp only [Desk.mu, hc.1, hc.2, digest, value_bind, value_pure, h]
  have st : value (oracle O) () (steer hashed g.A g.key ρ.hidden (d.mu O g) (d.opened k)) = some x := by
    rw [← hx]; simp only [Desk.pick, steer, value_bind, value_each, value_map, value_pure, h]
  have ac : value (oracle O) () (accepts hashed 55 g.pk (format [] []) σ) = value (Tie.oracle O) () (accepts hf 55 g.pk (format [] []) σ) := by
    simp only [accepts, verify, recompute, digest, value_bind, value_map, value_pure, h]
  rw [hc.1, hc.2, ← ac] at acc
  rw [← (same _ _ O p 0 (κ.h) y "" 0 0).1, run] at h2
  have pad (j) : value (oracle O) () (padOf g j (r.sd j)) = Tie.hs O (.commit g.gid j (r.sd j)) := rfl
  simp only [ends, h1, Option.elim_some, value_bind, h2, mu, value_each, pad]
  refine (value_pure ..).trans (decide_eq_true ⟨k, ?_⟩)
  rw [hW, st, Option.elim_some, show combined g (d.mu O g) (d.opened k) x _ = some σ from hσ, Option.elim_some, value_bind]
  exact ⟨acc, hz, h4⟩
end

/-! ## The run of two parties -/
set_option maxHeartbeats 400000 in
theorem reaches [Gates] (R : Refines) (sm : Same) {a b w v} (toy : Toy ρ a b w v) (hρ : ρ ∈ served) (hn : ρ.n = 2) (ht : ρ.t = 2) :
    Reaches ρ := by
  let _ := outside (fns ρ) (oracles toy)
  let O := oracles toy; let p := description toy; let y := record toy 0; let g := group toy 0
  let S : SignerSet (G (fns ρ) (caps toy)) := ⟨univ, by rw [card_univ, Fintype.card_fin]; exact hn.trans ht.symm⟩
  let i : Fin ρ.n := ⟨0, by omega⟩; let j : Fin ρ.n := ⟨1, by omega⟩
  have each {P : Fin ρ.n → Prop} (h₀ : P i) (h₁ : P j) (l) : P l := by
    obtain e | e : l = i ∨ l = j := by have := l.isLt; simp only [i, j, Fin.ext_iff]; omega
    exacts [e ▸ h₀, e ▸ h₁]
  choose s hr hi hz using recovers toy 0 hρ
  have md := Gates.mode
  let hd : Dig := Tie.hs O (.handle 0)
  let u (l : Fin ρ.n) := stampedAt O (s l) g hd 0 S (fun _ => hd) 0
  have dr : Drawn toy g u := ⟨fun j k => toy.nonce, fun j => by dsimp only [u]; have := hi j; generalize s j = z at this ⊢; subst this; rfl⟩
  have K := masked_facts ρ hρ
  let k : Fin ρ.K := ⟨0, by omega⟩
  let c := Witness.session toy S g u fun _ => hd
  obtain ⟨x, σ, hx, hσ⟩ := combining toy hρ 0 (deskAt toy S g (fun _ => hd) u) k (opens toy (matrix_zero toy _) S u dr.1 k)
  have h₁ := text_bytes (recordBytes p y) (record_small toy hn ht)
  have h₂ := text_bytes (commitRequest hd 0 S fun _ => hd) (by
    have := congrArg List.length (members_eq S.1 fun _ => hd)
    rw [row_length, listOf_length, S.2] at this
    simp only [commitRequest, this, le16, List.length_append, List.length_cons, List.length_nil, length_B]
    change _ + _ + _ + 64 * ρ.t < _
    omega)
  have h₃ := text_bytes (revealBytes hd S (fun l => (u l).commit) (∑ l, paddedAt g (u l)) [] []) (by
    have := congrArg List.length (members_eq S.1 fun l => (u l).commit)
    rw [row_length, listOf_length, S.2] at this
    simp only [revealBytes, this, wraps_length, le16, List.length_append, List.length_cons, List.length_nil, length_B]
    change _ + _ + 64 * ρ.t + _ + _ + _ < _
    have := rows_K hρ hn; omega)
  have ne : i ≠ j := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  let tg (l : Fin ρ.n) : Fin ρ.n → Key := fun m => if m = l then 0 else fun _ => 255
  have h₄ (l) := text_bytes (signRequest l hd S (fun l => (u l).sd) (tg l)) (by
    have := beside_length (S := S) (mem_univ l)
    rw [signRequest, signBytes, List.length_append, List.length_append, row_length, row_length, listOf_length, S.2, length_B]
    change _ + 48 * ρ.t + _ < _; omega)
  let wv (l : Fin ρ.n) : Seed × (Fin ρ.n → B 80) := (fix 48 (valueBytes l S (Witness.sent toy S u l)), fun _ => fix 80 ((valueBytes l S (Witness.sent toy S u l)).drop 48))
  have one' (l) : wv l = ((Witness.sent toy S u l).1, fun _ _ => 255) := by
    obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 (show (beside l S).length = 1 by have := beside_length (S := S) (mem_univ l); omega)
    have mz : z ∈ S.1.erase l := (mem_listOf ..).1 (show z ∈ beside l S from hz ▸ List.mem_singleton_self z)
    simp only [wv, valueBytes, hz, List.flatMap_singleton, List.drop_left' (length_B _), fix_B]
    rw [← fix_of_take (m := 48) _ le_rfl, List.take_left' (length_B _), fix_B, Witness.sent]; dsimp only
    rw [Witness.pass, if_pos mz]
  have clr : cleared S wv = fun l => (u l).sd := funext fun l => by
    rw [← Witness.cleared_eq toy S l (mem_univ l), cleared, cleared, one']
    refine congrArg _ (funext fun z => ?_)
    split
    · rename_i h; rw [one', Witness.sent]; exact (if_pos (mem_erase.2 ⟨(ne_of_mem_erase h).symm, mem_univ l⟩)).symm
    · rfl
  have req (l) : signRequest l hd S (fun l => (u l).sd) (tagsFor wv l) = signRequest l hd S (fun l => (u l).sd) (tg l) := by
    unfold signRequest
    refine congrArg _ (List.flatMap_congr fun z hz => congrArg _ ?_)
    rw [tagsFor, one', show tg l z = fun _ => 255 from if_neg (ne_of_mem_erase ((mem_listOf ..).1 hz))]
    exact funext fun x => dif_pos (by have := x.isLt; omega)
  have hnil := text_bytes [] (by decide)
  have named : (3#u16).val = setNo S.1 := by
    show 3 = ∑ l : Fin ρ.n, 2 ^ l.val
    rw [← Finset.sum_range (f := (2 ^ ·)), hn]; rfl
  let who (m : ℕ) : Fin ρ.n := if m = 0 then i else j
  let A := network p (recordBytes p y) who S
  let code (t : Tables (fns ρ) (caps toy)) := outside (fns ρ) t.oracles
  have law := code_law R sm hρ code (fun t => outside_computes ..) (fun _ => rfl) y A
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
  refine Forges.lazy_pos _ (tables O) (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with _ | _ | _
    · exact PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
    · exact PMF.mem_support_uniformOfFintype (α := B (coding (fns ρ) (caps toy)).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have same := read_tables hρ O
  rw [model_law, PMF.mem_support_bind_iff]
  refine ⟨seedOf, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).2 ⟨_, walk_mem _ (0, 0) _ _ _, ?_⟩⟩
  have vk : keysAt (tables O).oracles seedOf = fun l => some (p.keys l) := funext fun l => by
    rw [keysAt, if_pos (show l ∉ (caps toy).C from Finset.notMem_empty _),
      show Tie.hk (tables O).oracles (.identity (seedOf l)) = Tie.hk O (.identity (seedOf l)) from congrFun same (.h (.identity (seedOf l)))]
    exact congrArg some (lists toy l).2.symm
  rw [vk, same]
  have r₁ : IsRecord p (bytes (text (recordBytes p y)).val) y := by rw [h₁]; exact isRecord toy 0
  have r₃ (l) : ReadsReveal (φ := fns ρ) (κ := caps toy) (s l).i (bytes (text (revealBytes hd S (fun l => (u l).commit) (∑ l, paddedAt g (u l)) [] [])).val) (.reveal hd S (fun l => (u l).commit) (∑ l, paddedAt g (u l)) [] []) :=
    ⟨⟨mem_univ _, by decide, h₃⟩, fun _ _ _ _ _ _ e l n => by cases e; exact absurd (mem_univ l) n⟩
  have r₂ (l) : ReadsCommit (φ := fns ρ) (κ := caps toy) (s l).i hd (bytes (text (commitRequest hd 0 S fun _ => hd)).val) (0, S, fun _ => hd) :=
    ⟨h₂, mem_univ _, rfl, fun l n => absurd (mem_univ l) n⟩
  have r₄ (l) : ReadsSign (φ := fns ρ) (κ := caps toy) (s l).i hd S (bytes (text (signRequest l hd S (fun l => (u l).sd) (tg l))).val) (fun l => (u l).sd, tg l) := by
    rw [hi]; exact ⟨h₄ l, fun l n => absurd (mem_univ l) n, fun z n => if_pos (by_contra fun c => n (mem_erase.2 ⟨c, mem_univ z⟩))⟩
  have sg (l) := Witness.sign_all toy hρ hi hz S dr (hd := fun _ => hd) l (sd := fun l => (u l).sd) (t := tg l) (fun _ => rfl)
    fun z h => if_neg (ne_of_mem_erase h)
  have nonce (l k) : ((u l).nonce k).isSome := by rw [dr.1]; rfl
  let ks : Model.Keys ρ ((fns ρ).world (caps toy)) := fun l => some (p.keys l)
  let m₀ : Table (fns ρ) (caps toy) := { start ks seedOf with description := p, processes := [(g, holding (s i)), (g, holding (s j))] }
  let f₀ : Front (fns ρ) (caps toy) := { Front.start with description := p, processes := [i, j] }
  have at₀ {m : Table (fns ρ) (caps toy)} (h : m.processes = m₀.processes) : m.processes[0]? = some (g, holding (s i)) := by rw [h]; rfl
  have at₁ {m : Table (fns ρ) (caps toy)} (h : m.processes = m₀.processes) : m.processes[1]? = some (g, holding (s j)) := by rw [h]; rfl
  obtain ⟨f₁, m₁, e₁, n₁, a₁, a₁'⟩ := do_offer O (0, 0) ks f₀ m₀ (at₀ rfl)
  obtain ⟨f₂, m₂, e₂, n₂, a₂, a₂'⟩ := do_offer O (0, 0) ks f₁ m₁ (at₁ n₁.model)
  have t₂ := n₂.model.trans n₁.model
  obtain ⟨f₃, m₃, e₃, n₃, a₃, a₃'⟩ := do_commit O (0, 0) ks f₂ m₂ (at₀ t₂) (by rw [n₂.front, n₁.front, hi]; rfl) _ hρ (r₂ i) ((n₂.others 0 (by decide)).1 ▸ a₁) ((n₂.others 0 (by decide)).2.2 ▸ a₁') (nonce i)
  have t₃ := n₃.model.trans t₂
  obtain ⟨f₄, m₄, e₄, n₄, a₄, a₄'⟩ := do_commit O (0, 0) ks f₃ m₃ (at₁ t₃) (by rw [n₃.front, n₂.front, n₁.front, hi]; rfl) _ hρ (r₂ j) ((n₃.others 1 (by decide)).1 ▸ a₂) ((n₃.others 1 (by decide)).2.2 ▸ a₂') (nonce j)
  have t₄ := n₄.model.trans t₃
  have w₄ : f₄.processes = [(s i).i, (s j).i] := by rw [n₄.front, n₃.front, n₂.front, n₁.front, hi, hi]
  obtain ⟨f₅, m₅, e₅, n₅, a₅, c₅, a₅', l₅⟩ := do_reveal O (0, 0) ks f₄ m₄ (at₀ t₄) (by rw [w₄]; rfl) _ hρ (r₃ i) ⟨named, hnil, hnil⟩
    ((n₄.others 0 (by decide)).1 ▸ a₃) ((n₄.others 0 (by decide)).2.2 ▸ a₃') (by rw [hi])
  have t₅ := n₅.model.trans t₄
  obtain ⟨f₆, m₆, e₆, n₆, a₆, c₆, a₆', -⟩ := do_reveal O (0, 0) ks f₅ m₅ (at₁ t₅) (by rw [n₅.front, w₄]; rfl) _ hρ (r₃ j) ⟨named, hnil, hnil⟩
    ((n₅.others 1 (by decide)).1 ▸ a₄) ((n₅.others 1 (by decide)).2.2 ▸ a₄') (by rw [hi])
  have t₆ := n₆.model.trans t₅
  obtain ⟨m₇, e₇, n₇, l₇⟩ := do_sign O (0, 0) ks f₆ m₆ (at₀ t₆) (by rw [n₆.front, n₅.front, w₄]; rfl) _ (r₄ i) ((n₆.others 0 (by decide)).1 ▸ a₅) ((n₆.others 0 (by decide)).2.1 ▸ c₅)
    ((n₆.others 0 (by decide)).2.2 ▸ a₅') (sg i)
  obtain ⟨m₈, e₈, n₈, l₈⟩ := do_sign O (0, 0) ks (f₆.hold 0 hd (some fun _ => some (resp toy S i))) m₇ (at₁ (n₇.model.trans t₆))
    (by rw [n₇.front, n₆.front, n₅.front, w₄]; rfl) _ (r₄ j) ((n₇.others 1 (by decide)).1 ▸ a₆)
    ((n₇.others 1 (by decide)).2.1 ▸ c₆) ((n₇.others 1 (by decide)).2.2 ▸ a₆') (sg j)
  replace e₁ : _ = ((some hd.bytes, f₁), m₁) := e₁
  replace e₂ : _ = ((some hd.bytes, f₂), m₂) := e₂
  replace e₃ : _ = ((some (commitBytes ((u i).commit, paddedAt g (u i), hd)), f₃), m₃) := e₃
  replace e₄ : _ = ((some (commitBytes ((u j).commit, paddedAt g (u j), hd)), f₄), m₄) := e₄
  rw [Witness.value_eq toy hi S (u := u), hi] at e₅ e₆
  have pick {β : Type} (F : Fin ρ.n → β) (l : Fin ρ.n) : (if l.val = 0 then F i else F j) = F l := each (P := fun l => (if l.val = 0 then F i else F j) = F l) rfl rfl l
  have seen {l z} (h : (g.gid, l, z) ∈ m₈.log) : (l, z) ∈ Rime.under (G := G (fns ρ) (caps toy)) m₈.log g.gid :=
    List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, decide_eq_true rfl⟩, rfl⟩
  have pads : (∑ l, (Tie.hs O (.commit g.gid l (u l).sd)).2) = ∑ l ∈ S.1, (u l).pad := sum_congr rfl fun l _ => by rw [dr.2]
  have mem (z : Vec 5 Fq) : (k.val, x.point) ∈ Tie.answered O g (bare c) (fun l => (u l).sd) (answerBytes fun _ : Fin ρ.K => some z) := by
    refine List.mem_filterMap.2 ⟨k, List.mem_finRange k, ?_⟩
    rw [answerBytes, flag_bit, if_pos (Option.isSome_some ..), Masked.picks, value_each,
      show (∑ l ∈ (bare c).S.1, (Tie.hs O (.commit g.gid l (u l).sd)).2) = ∑ l ∈ S.1, (u l).pad from pads]
    have : value (Tie.oracle O) () (steer hf g.A g.key ρ.hidden (bare c).mu (openSum ρ.t ((bare c).sum k - (∑ l ∈ S.1, (u l).pad) k))) = some x := by
      rw [← hx, Desk.pick, show (bare c).mu = (deskAt toy S g (fun _ => hd) u).mu O g by
        simp only [c, bare, Gated.sessionOf, muAt, Desk.mu, deskAt, desk, digest, value_bind, value_pure, value_hf, O]]
      simp only [c, bare, Gated.sessionOf, Desk.opened, Desk.sum, deskAt, desk, g, O]
    beta_reduce; rw [this]; rfl
  have last (z : Fin ρ.n → Fin ρ.K → Option (Vec 5 Fq)) (h : ∀ l, z l k = some (resp toy S l)) :
      value (oracle O) () (ends y ⟨∑ l, paddedAt g (u l), fun l => (u l).sd, z⟩ m₈) = true := by
    refine ends_true (σ := σ) O m₈ sm (deskAt toy S g (fun _ => hd) u) k (by rw [n₈.desc, n₇.desc, n₆.desc, n₅.desc, n₄.desc, n₃.desc, n₂.desc, n₁.desc])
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
    walk_ask same (f' := { f₀ with processes := [i] }) (m' := { m₀ with processes := [(g, holding (s i))] }) _
      (do_recover O _ _ _ { start ks seedOf with description := p } _ sm (z := (g, s i)) (i := i) rfl rfl (Finset.notMem_empty _) r₁ (hr i)),
    walk_ask same (f' := f₀) (m' := m₀) _ (do_recover O _ _ _ { m₀ with processes := [(g, holding (s i))] } _ sm (z := (g, s j)) (i := j) rfl rfl
      (Finset.notMem_empty _) r₁ (hr j)), walk_ask same _ e₁, walk_ask same _ e₂]
  simp only [Option.getD_some, ite_self, fix_B]
  rw [walk_ask same _ e₃, walk_ask same _ e₄]
  simp only [Option.getD_some, fix_B, pick fun l => commitBytes ((u l).commit, paddedAt g (u l), hd), v]
  rw [walk_ask same _ e₅, walk_ask same _ e₆]
  simp only [Option.getD_some, pick fun l => valueBytes l S (Witness.sent toy S u l), fix_B]
  simp only [wv] at clr req
  simp only [clr, req]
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
omit [Form] in
/-- The runs with bound sessions: suites 1, 5 and 2, at 2 of 2. -/
def Runs : Prop := @Reaches { mode := .plain, bound := true } (rowAt 12) ∧ @Reaches { mode := .plain, bound := true } rowGauss ∧
  @Reaches { mode := .flags, bound := true } (rowAt 5)
omit [Form] in
theorem runs (h : ∀ [Form], Form.bound = true → Form.mode ≠ .wanted → Refines ∧ Same) : Runs :=
  have at' (F : Form) (b : Form.bound = true) (m : Form.mode ≠ .wanted) ρ := @reaches F ρ ⟨b, m⟩ (h b m).1 (h b m).2
  ⟨at' _ rfl Mode.noConfusion _ (toyAt 12) (List.mem_append_left _ (.head _)) rfl rfl,
    at' _ rfl Mode.noConfusion _ toyGauss (List.mem_append_right _ (.head _)) rfl rfl, at' _ rfl Mode.noConfusion _ (toyAt 5) (.head _) rfl rfl⟩
end Rime.Tie.Gated.Play.Reach
