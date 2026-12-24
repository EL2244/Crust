import Refine.RimeOpen.Proof.GameTop
import Refine.RimeOpen.Proof.GameReads
import Refine.Rime.Witness.Reach
/-! # A network that sends a list of messages to the game on the code, and what it reaches -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Reach
attribute [local instance] plainForm
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Rime.Open Common.Hop Finset
open Common hiding fixed
open Rime.Tie.Witness.Reach (cut_congr read_congr)
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type}

/-- The network sends the messages in turn, and ends with the replies after those of r. -/
def script : List (Call φ κ) → List (Option Bytes) → Prog ((face φ κ).O ⊕ Call φ κ) (Replies φ κ) (List (Option Bytes))
  | [], r => .ret r | y :: l, r => .ask (.inr y) fun x => script l (r ++ [x])
def kind : Call φ κ → String
  | .name _ => "name" | .start _ => "start" | .deliver .. => "deliver" | .recover .. => "recover" | .ack .. => "ack" | .offer _ => "offer"
  | .commit .. => "commit" | .reveal .. => "reveal" | .sign .. => "sign" | .pair .. => "pair"
/-- Each message but the first was answered, and the certifications of the recovery data are among the replies r. Check accepts these
data, each signer of S bound the message, and the signature is valid on a point that their session gave away. -/
def ends (S : SignerSet (G φ κ)) (f : Forgery (G φ κ)) (r : List (Option Bytes)) (s : Outer.State ℓ (φ.world κ)) : X (T φ κ) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.recoveryData).run).elim (pure false) fun g => do
      let a ← pointOf stockHash g.pk (format f.ctx f.msg) f.first
      let l := Rime.under (G := G φ κ) s.log g.gid
      pure (decide ((∀ x ∈ r.tail, x.isSome) ∧ (∀ j, some (certBytes (f.recoveryData.certifications j)) ∈ r) ∧
        (∀ j ∈ S.1, ∃ ct, (j, .bind S ct (format f.ctx f.msg)) ∈ l) ∧ ∃ y ∈ a, Given l (format f.ctx f.msg) y))
/-- The chance of such an end, with no crash and no void, on the tables g, under the host of Statement/Game. -/
def signs (code : Tables φ κ → rime.Ext) (S : SignerSet (G φ κ)) (f : Forgery (G φ κ)) (calls : List (Call φ κ)) (g : Tables φ κ) : ENNReal :=
  ((unif (Fin ℓ.n → Key)).bind fun seed => (returned (identities (κ := κ) (X := code g) seed)).elim (.pure false) fun vk =>
    (lawWith (host code g) (script calls [])
      ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, [], false, false⟩).map
      fun z => !z.2.crashed && !z.2.void && value (oracle g.oracles) () (ends S f z.1 z.2.judged)) true
/-- With no corrupt party, all parties make a key and recover, and each signer set then runs a session to this end, with a chance
above zero over the tables. -/
def Reaches (ℓ : Line) : Prop := ∃ (φ : Fns) (κ : Caps (rowOf ℓ).n) (code : Tables φ κ → rime.Ext), κ.C = ∅ ∧
  (∀ g, Computes (X := code g) φ g.oracles) ∧ ∀ S, ∃ f calls, calls.map kind = ([("name", 1), ("start", ℓ.n), ("deliver", 4 * ℓ.n),
    ("recover", ℓ.n), ("offer", ℓ.t), ("commit", ℓ.t), ("reveal", ℓ.t), ("sign", ℓ.t)].flatMap fun x => .replicate x.2 x.1) ∧
    Measurable (signs code S f calls) ∧ 0 < ∫⁻ g, signs code S f calls g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure

/-! ## The code and the model end alike -/
abbrev start (vk : Outer.Keys ℓ (φ.world κ)) (seed : Fin ℓ.n → Key) : Outer.State ℓ (φ.world κ) :=
  ⟨seed, vk, none, [], [], fun _ => ⟨fun _ => none, fun _ => none, fun _ => none⟩, []⟩
def keysAt (O : Oracles φ κ) (seed : Fin ℓ.n → Key) : Outer.Keys ℓ (φ.world κ) :=
  fun j => if j ∉ κ.C then some (φ.pub (hk O (.identity (seed j)))) else none
def both (g : Tables φ κ) (vk : Outer.Keys ℓ (φ.world κ)) (x : (face φ κ).O ⊕ Call φ κ) (u : Front φ κ × Outer.State ℓ (φ.world κ)) :=
  (Common.fixed g ((front vk x u.1).serve (Outer.host false (face φ κ)) u.2)).map fun r => (r.1.1, r.1.2, r.2)
variable (S : SignerSet (G φ κ)) (f : Forgery (G φ κ)) (calls : List (Call φ κ))
abbrev modelled := play (Outer.setup.via (face φ κ).text) (Outer.host false (face φ κ)) (fun z m => (ends S f z m).via (face φ κ).text)
  (toModel fun _ => script calls [])
theorem still_ends (r s) : NoDraw (ends S f r s) :=
  still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
    noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial
theorem model_law (g : Tables φ κ) : Common.fixed g (modelled S f calls) =
    (unif (Fin ℓ.n → Key)).bind fun seed => (lawWith (both g (keysAt g.oracles seed)) (script calls [])
      (Front.start, start (keysAt g.oracles seed) seed)).map fun z => value (oracle g.oracles) () (ends S f z.1 z.2.2) := by
  have first : Common.fixed g (Outer.setup.via (face φ κ).text) = (unif (Fin ℓ.n → Key)).map fun seed =>
      (keysAt g.oracles seed, start (keysAt g.oracles seed) seed) := by
    have once : Once (Fin ℓ.n → Key) (Outer.setup (ℓ := ℓ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (Rime.H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = keysAt g.oracles seed := funext fun j => by simp only [keysAt, value_ite]; split <;> rfl
    simp only [Outer.setup, value_bind, value_sample, value_each, value_pure]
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
theorem code_law (R : Refines) (I : Identifies) (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext)
    (hc : ∀ g, Computes (X := code g) φ g.oracles) (all : ∀ x, φ.made x) (g : Tables φ κ) :
    signs code S f calls g = Common.fixed g (modelled S f calls) true := by
  let X := code g
  obtain ⟨ack, id⟩ := @I X φ ℓ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hℓ (hc g)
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
  refine lawWith_together (fun s u => Sim g.oracles L (keysAt g.oracles seed) s u.1 u.2) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · have e : s.judged.log = u.2.log := h.log
    have d : s.judged.description = u.2.description := h.desc
    simp only [h.alive, h.valid, Bool.not_false, Bool.true_and, ends, e, d]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles τ.1 τ.2 y s)).getD (none, { s with crashed := true }),
        fun τ => ((under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).1.1,
          (under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).1.2, (under g.oracles τ (front (keysAt g.oracles seed) (.inr y) u.1) u.2).2),
        (if_neg (by simp [h.valid])).trans (PMF.monad_map_eq_map _ _), ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law u.2 g _ y u.1)).trans (PMF.map_comp ..)
      · obtain ⟨a, s', e, h'⟩ := keeps M ack h τ y
        simp only [e, returned_ok, Option.getD_some]; exact h'.resolve_right fun b => b.2.2 all
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun j hj => ⟨all _, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩, fun _ => .inl ⟨rfl, rfl⟩⟩⟩

/-! ## The list of messages on one table -/
/-- The replies so far, the front and the model. -/
abbrev Walk (φ : Fns) {ℓ : Line} (κ : Caps (rowOf ℓ).n) := List (Option Bytes) × Front φ κ × Outer.State ℓ (φ.world κ)
def next (O : Oracles φ κ) (τ : Key × Seed) (vk : Outer.Keys ℓ (φ.world κ)) (w : Walk φ κ) (y : Call φ κ) : Walk φ κ :=
  let z := under O τ (front vk (.inr y) w.2.1) w.2.2; (w.1 ++ [z.1.1], z.1.2, z.2)
theorem script_mem (g : Tables φ κ) (τ vk) : ∀ l (w : Walk φ κ), l.foldl (next g.oracles τ vk) w ∈ (lawWith (both g vk) (script l w.1) w.2).support
  | [], _ => (PMF.mem_support_pure_iff ..).2 rfl
  | y :: l, w => (PMF.mem_support_bind_iff ..).2 ⟨(_, (next g.oracles τ vk w y).2), by
      rw [both, front_law, PMF.map_comp]; exact (PMF.mem_support_map_iff ..).2 ⟨τ, PMF.mem_support_uniformOfFintype _, rfl⟩,
    script_mem g τ vk l (next g.oracles τ vk w y)⟩
/-- The tables that hold the streams O as far as the model reads them. -/
def tables (O : Oracles φ κ) : Tables φ κ
  | .inl p => (O.shake128 (spotBytes p)).cut 0 1344 | .inr (.o y) => (O.shake256 y).cut 0 _ | .inr (.a _) => (0 : Mat)
theorem open_congr {W : World ℓ.n} {o o' : Encoding.Stream} {N : ℕ} (h : ∀ p < N, o p = o' p) (l : 100 + 192 * bits ℓ.t * (ℓ.K + 4) ≤ N)
    (l' : 256 ≤ N) (x : Open.Point ℓ W) : readOpen o x = readOpen o' x := by
  have c := cut_congr h
  cases x
  case cm =>
    simp only [readOpen]
    refine Prod.ext (c _ _ (by omega)) (funext fun k => funext fun i => ?_)
    have a : 192 * bits ℓ.t * (k.val + 1) ≤ 192 * bits ℓ.t * (ℓ.K + 4) := Nat.mul_le_mul_left _ k.isLt
    have b : bits ℓ.t * i.val ≤ bits ℓ.t * 1536 := Nat.mul_le_mul_left _ i.isLt.le
    rw [Nat.mul_succ] at a
    simp only [Stream.wrap, Stream.field]
    rw [h, h (_ + 1), h (_ + 2), h (_ + 3)] <;> omega
  case ns => simp only [readOpen]; exact Prod.ext (c _ _ (by omega)) (Prod.ext (c _ _ (by omega)) (c _ _ (by omega)))
  case cs => simp only [readOpen]; exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
  case nonce => simp only [readOpen]; exact Prod.ext (c _ _ (by omega)) (c _ _ (by omega))
  all_goals simp only [readOpen]; exact c _ _ (by omega)
set_option maxRecDepth 20000 in
theorem read_tables (hℓ : ℓ ∈ lines) (O : Oracles φ κ) : oracle (tables O).oracles = oracle O := by
  have low (y p) (h : p < (coding φ κ).L) : (tables O).oracles.shake256 y p = O.shake256 y p := by
    show Whole.stream ((O.shake256 y).cut 0 (coding φ κ).L) p = _
    rw [Whole.stream, dif_pos h, Encoding.Stream.cut, Nat.zero_add]
  have b : 1 * 4 ≤ bits ℓ.t * (ℓ.K + 4) := Nat.mul_le_mul ((by decide : ∀ ℓ ∈ lines, 1 ≤ bits ℓ.t) ℓ hℓ) (by omega)
  have big : (coding φ κ).L = 100 + 4416 * (pieceSets (G φ κ)).length + 32 * (G φ κ).width + 192 * bits ℓ.t * (ℓ.K + 4) := rfl
  rw [Nat.mul_assoc 192] at big
  funext z
  cases z with
  | a rho =>
    funext r s
    have e : ∃ q, spotBytes q = spotBytes (rho, r, s) := ⟨_, rfl⟩
    simp only [oracle, Oracles.matrix, Tables.oracles, dif_pos e, spotBytes_injective e.choose_spec, tables, cut_stream]
  | f y =>
    show ((tables O).oracles.shake256 y).cut 0 256 = (O.shake256 y).cut 0 256
    exact cut_congr (low y) 0 256 (by omega)
  | s x => exact open_congr (low _) (by rw [Nat.mul_assoc 192]; omega) (by omega) x
  | h x => exact read_congr (G := G φ κ) (low _) (by omega) x
theorem under_congr {O O' : Oracles φ κ} (h : oracle O = oracle O') (τ) : ∀ (p : Below φ κ α) m, under O τ p m = under O' τ p m
  | .ret _, _ => rfl
  | .draw _ k, m => under_congr h τ (k _) m
  | .ask (.inl (.inl _)) k, m => under_congr h τ (k _) m
  | .ask (.inl (.inr _)) k, m => under_congr h τ (k _) m
  | .ask (.inr y) k, m => by
    have : answerAt O τ y m = answerAt O' τ y m := by cases y <;> simp only [answerAt, h]
    simp only [under, this]; exact under_congr h τ _ _
/-- A run on the streams O, from the seeds seed, gives a chance above zero. -/
theorem above_zero (R : Refines) (I : Identifies) (hℓ : ℓ ∈ lines) (code : Tables φ κ → rime.Ext)
    (hc : ∀ g, Computes (X := code g) φ g.oracles) (all : ∀ x, φ.made x) (O : Oracles φ κ) (seed τ)
    (h : let w := calls.foldl (next O τ (keysAt O seed)) ([], Front.start, start (keysAt O seed) seed)
      value (oracle O) () (ends S f w.1 w.2.2) = true) :
    Measurable (signs code S f calls) ∧ 0 < ∫⁻ g, signs code S f calls g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
  have law := code_law S f calls R I hℓ code hc all
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (q : PMF Bool) : avg q (fun b => if b then 1 else 0) = q true := by simp [avg, tsum_fintype]
  refine ⟨by rw [funext law]; simp only [← one]; exact measurable_fixed _ _, ?_⟩
  simp only [law]
  rw [show (∫⁻ t, Common.fixed t (modelled S f calls) true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) =
    lazy (face φ κ).ν (modelled S f calls) (fun _ => none) true by simp only [← one]; exact (drawn _ _ _ _ _ _).symm, pos_iff_ne_zero]
  refine Rime.Tie.Witness.Forges.lazy_pos _ (tables O) (fun z => ?_) true _ _ (fun _ _ e => by cases e) ?_
  · rcases z with _ | _ | _
    · exact PMF.mem_support_uniformOfFintype (α := Wide.Stream) _
    · exact PMF.mem_support_uniformOfFintype (α := B (coding φ κ).L) _
    · exact PMF.mem_support_uniformOfFintype (α := Mat) _
  have same := read_tables hℓ O
  have vk : keysAt (tables O).oracles seed = keysAt O seed := funext fun l => by simp only [keysAt, hk, same]
  have nx : next (tables O).oracles τ = next O τ := by funext _ _ _; simp only [next, under_congr same]
  rw [model_law, PMF.mem_support_bind_iff]
  refine ⟨seed, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff ..).2 ⟨_, script_mem _ τ _ calls ([], _), ?_⟩⟩
  rw [vk, nx, same]; exact h
end Rime.Tie.OpenTie.Code.Reach
