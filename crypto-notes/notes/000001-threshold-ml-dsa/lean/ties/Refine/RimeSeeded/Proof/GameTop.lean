import Refine.RimeSeeded.Proof.GameReveal
import Refine.RimeSeeded.Statement.Bound
import Refine.RimeSeeded.Abs
import Refine.Rime.Proof.GameQuantum
import Rime.Estimates.Main
import Rime.Estimates.Repair.Proof.Forgery.Closed
/-! # A win against the code is a win in the model's game, and the model's bounds follow -/
noncomputable section
namespace Rime.Tie.Seeded.Play
attribute [local instance] flagsForm
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Common.Hop
open Common hiding fixed
open Rime.Encoding hiding entryBytes publicBytes
open Rime.Estimates.Repair.Model (Counts Move setup final)
variable {φ : Fns} {ρ : Estimates.Row} {κ : Tie.Caps ρ.n} {α β : Type}

theorem description_room (hρ : ρ ∈ Estimates.rows) {p : Description (G φ κ)} (h : Names p) : (paramsBytes (wire φ κ) p).length ≤ Usize.max := by
  have n := (sizes ρ hρ).2.2.1
  have l := h.1
  have : ((parties (G φ κ)).flatMap fun j => B.bytes (n := 2592) (p.keys j)).length = 2592 * ρ.n := by
    simp [List.length_flatMap, parties, Nat.mul_comm]
  simp only [paramsBytes, Wire.attemptBytes, Option.elim_none, List.length_append, List.length_cons, List.length_nil]
  erw [this]; scalar_tac
theorem meets [X : rime.Ext] (R : Refines) (hρ : ρ ∈ Estimates.rows) {O : Oracles (ρ := ρ.toRow) φ κ} (hc : Computes φ O) : ∃ D K L, Meets O D K L := by
  obtain ⟨-, -, -, all⟩ := @R X φ ρ hρ κ O hc
  have : ∀ p : Description (G φ κ), ∃ (d : Slice U8) (K : KeyLinks φ κ) (L : Links φ κ), Names p → slice (paramsBytes (wire φ κ) p) = ok d ∧
      Keys O p d K ∧ ∀ x g a, K.signer x g a → Signs O L x g a := fun p => by
    by_cases h : Names p
    · obtain ⟨d, e1, e2⟩ := slice_ok _ (description_room hρ h)
      obtain ⟨-, -, K, L, a1, -, a2, -⟩ := all p d h e2
      exact ⟨d, K, L, fun _ => ⟨e1, a1, a2⟩⟩
    · exact ⟨(alloc.vec.Vec.new U8).deref, ⟨fun _ _ _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ => True, fun _ _ => True⟩,
        ⟨fun _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ _ _ => True, fun _ _ _ => True⟩,
        fun a => absurd a h⟩
  choose D K L E using this
  exact ⟨D, K, L, E⟩
theorem final_same {O : Oracles (ρ := ρ.toRow) φ κ} {K L vk s f m} (h : Sim O K L vk s f m) (k least c z) :
    final k least c z s.judged = final k least c z m := by
  have l : s.runs.map (·.1) = m.runs.map (·.1) := List.ext_getElem? fun n => by
    obtain ⟨e1, e2, -⟩ | ⟨x, y, _, e1, e2, -, a, -⟩ := h.runs.cases n <;> simp [*]
  have n (j) : (s.runs.map fun x => (x.1, (none : Option (Run (G φ κ))))).countP (·.1 = j) = m.runs.countP (·.1 = j) := by
    have := congrArg (List.countP (· = j)) l
    simpa [List.countP_map, comp_def] using this
  have w : Estimates.Repair.Model.Within k least s.judged = Estimates.Repair.Model.Within k least m := by
    simp only [Estimates.Repair.Model.Within, State.judged, h.log, List.length_map, h.runs.1, n, h.made, h.helped, h.restores]
  have e1 : s.judged.description = m.description := h.desc
  have e2 : s.judged.log = m.log := h.log
  simp only [final, w]
  simp only [e1, e2]
/-- On each table the code loses no more often than the model's game behind the front. -/
theorem wins_le (R : Refines) (hρ : ρ ∈ Estimates.rows) (code : Tables φ κ → rime.Ext) (S : Sound φ)
    (hc : ∀ g, Computes (X := code g) φ g.oracles ∧ @Lengths (code g)) (k : Counts) (least c) (A : Player φ κ (Forgery (G φ κ))) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF ((Fin ρ.n → Key) × (Fin k.devices → Key))) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code k least c A g)
      (Common.fixed g (Hop.play (down (setup k.devices)) (Estimates.Repair.Model.host k.devices (face φ κ))
        (fun z m => down (final k least c z m)) (toModel A)) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g).1
  obtain ⟨D, K, L, E⟩ := meets R hρ (hc g).1
  have hn := (sizes ρ hρ).2.2.1
  let vk (seed : Fin ρ.n → Key) : Identities φ κ := fun j => if j ∉ κ.C then some (φ.pub (hk g.oracles (.identity (seed j)))) else none
  have first : Common.fixed g (down (setup k.devices)) = (unif ((Fin ρ.n → Key) × (Fin k.devices → Key))).map fun seed =>
      (vk seed.1, (⟨seed.1, vk seed.1, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none, fun _ => none⟩, [],
        fun l => if h : l < k.devices then seed.2 ⟨l, h⟩ else 0, [], [], [], [], 0⟩ : Outer φ κ)) := by
    rw [unif_prod, PMF.map_bind]
    refine congrArg (unif _).bind (funext fun seed => ?_)
    rw [PMF.map_comp]
    refine congrArg (unif _).bind (funext fun more => ?_)
    have calm : NoDraw (each ρ.n fun j => if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none) :=
      noDraw_each fun _ => still_ite (calm_H _).still (noDraw_pure _)
    refine (law_still g (noDraw_bind calm fun _ => noDraw_pure _)).trans (congrArg PMF.pure ?_)
    have : (fun j => (value (oracle g.oracles) () (if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = vk seed := funext fun j => by simp only [vk, value_ite]; split <;> rfl
    simp only [value_bind, value_each, value_pure]
    erw [this]; rfl
  rw [Hop.play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
  have ids : identities (φ := φ) (κ := κ) seed.1 = ok fun j => if j ∈ κ.C then none else
      if φ.made (hk g.oracles (.identity (seed.1 j))) then some (φ.pub (hk g.oracles (.identity (seed.1 j)))) else none :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed.1 j)))
        rw [key_arr] at hr; dsimp only at hr
        rw [e, bind_tc_ok]; split at hr
        · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
        · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
  rw [ids, returned_ok, Option.elim_some]
  split
  · rename_i bad
    obtain all | low := lost
    · obtain ⟨j, hj, e⟩ := bad; simp [hj, all] at e
    · simpa using low _
  rename_i good
  have made (j) (hj : j ∉ κ.C) : φ.made (hk g.oracles (.identity (seed.1 j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  rw [show (fun j => if j ∈ κ.C then none else if φ.made (hk g.oracles (.identity (seed.1 j))) then
    some (φ.pub (hk g.oracles (.identity (seed.1 j)))) else none) = vk seed.1 from funext fun j => by
      by_cases hj : j ∈ κ.C <;> simp [vk, hj, made]]
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × Front φ κ), Prod.fst <$> q = q.bind fun a => .ret a.1 from fun _ => rfl,
    serve_bind', fixed_bind', nested]
  simp only [law_still g (still_final ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (fun s u => Sim g.oracles K L (vk seed.1) s u.1 u.2) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.alive, Bool.false_or, final_same h k least c z]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      refine ⟨_, unif (Key × Seed), fun τ => (returned (serve g.oracles k.devices τ.1 τ.2 y s)).getD (none, { s with crashed := true }), fun τ => ((under g.oracles k.devices τ (front (vk seed.1) (.inr y) u.1) u.2).1.1,
        (under g.oracles k.devices τ (front (vk seed.1) (.inr y) u.1) u.2).1.2, (under g.oracles k.devices τ (front (vk seed.1) (.inr y) u.1) u.2).2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · exact (congrArg (PMF.map _) (front_law k.devices u.2 g (vk seed.1) y u.1)).trans (PMF.map_comp ..)
      · have : Keeps g.oracles K L (vk seed.1) k.devices τ y s u.1 u.2 := by
          cases y
          exacts [keeps_name τ h _, keeps_start τ E h _, keeps_deliver τ E S h _ _, keeps_recover τ E h _ _, keeps_ack τ ack h _ _,
            keeps_offer τ E h _, keeps_commit τ E h _ _, keeps_reveal τ E h .., keeps_pair τ E h .., keeps_sign τ E h _ _, keeps_respond τ E h _ _,
            keeps_request τ hn E h .., keeps_give τ hn E h (hc g).2 .., keeps_take τ hn E h .., keeps_reload τ hn E h ..]
        obtain ⟨s', e, h'⟩ := this
        simp only [e, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl, rfl, rfl, rfl, rfl,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩, rfl, fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-! ## Means and counts -/
theorem chance_le (R : Refines) (hρ : ρ ∈ Estimates.rows) (code : Tables φ κ → rime.Ext) (S : Sound φ)
    (hc : ∀ g, Computes (X := code g) φ g.oracles ∧ @Lengths (code g)) (k : Counts) (least c) (A : Player φ κ (Forgery (G φ κ))) :
    chance code k least c A ≤ Estimates.forgeChance (wire φ κ) k least c (toModel A) ∧
      ((∀ x, φ.made x) → chance code k least c A = Estimates.forgeChance (wire φ κ) k least c (toModel A)) := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable (B 1344)) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  rw [Estimates.forgeChance, Estimates.Repair.Model.chance, Estimates.Repair.Model.game, chance_on]
  have le := fun g => wins_le R hρ code S hc k least c A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le)
  have eq := fun all g => wins_le R hρ code S hc k least c A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
  change ∀ _ _, _ = Common.fixed _ (Hop.play _ _ _ (toModel A)) true at eq
  generalize Hop.play _ _ _ (toModel A) = p at le eq ⊢
  have mean : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : wins code k least c A ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans mean.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun all => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => mean.le.trans (lintegral_mono fun g => (eq all g).ge.trans (h g))
/-- The front sends moves alone, two at most. -/
theorem front_moves (vk) (y : Call φ κ) (f : Front φ κ) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧
    Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 2 := by
  cases y <;> simp only [front, Option.elim] <;> repeat' split
  all_goals first
    | exact ⟨trivial, trivial⟩
    | exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
    | exact ⟨⟨le_rfl, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩,
        ⟨one_le_two, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
theorem calls_front (vk) (c : (face φ κ).O ⊕ Call φ κ → Bool) (c' : (face φ κ).O ⊕ Move ρ (world φ κ) → Bool) (w : ℕ)
    (h : ∀ x f, Law.Calls c' (front vk x f) (w * (c x).toNat)) : ∀ (p : Prog _ (Replies φ κ) α) f n, Law.Calls c p n →
    Law.Calls c' (p.serve (front vk) f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_front vk c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_front vk c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])
theorem carries_of (R : Refines) : Carries := fun φ ρ hρ κ code S hc k least c A =>
  ⟨(chance_le R hρ code S hc k least c A).1, (chance_le R hρ code S hc k least c A).2,
    fun q h vk => calls_le (calls_front vk _ _ 1 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega),
    fun N h vk => calls_le (calls_front vk _ _ 2 (fun x f => by
      cases x with
      | inl o => exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (front_moves vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)⟩

/-! ## Gains, quantum adversaries and the bounds -/
section
open Shared.Games Rime.Model.Hosted Rime.Model.Small
/-- The front with the keys in its state. -/
def keeping (x : (face φ κ).O ⊕ Call φ κ) (s : Identities φ κ × Front φ κ) :
    Below φ κ (Replies φ κ x × (Identities φ κ × Front φ κ)) := (front s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
variable (φ κ α) in
def layer : Layer (Identities φ κ) (Replies φ κ) α (Identities φ κ) (Estimates.Repair.Model.Replies (face φ κ)) α where
  σ := Identities φ κ × Front φ κ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := .ret (vk, vk, Front.start)
  host x s := widened (keeping x s)
  last a _ := .ret a
theorem serve_keeping (vk) : ∀ (p : Prog _ (Replies φ κ) α) (f : Front φ κ),
    (p.serve keeping (vk, f)).bind (fun r => .ret r.1) = Prod.fst <$> p.serve (front vk) f
  | .ret _, _ => rfl
  | .draw p k, f => congrArg (Prog.draw p) (funext fun b => serve_keeping vk (k b) f)
  | .ask x k, f => by
    show Prog.bind (Prog.bind (Prog.bind (front vk x f) _) _) _ = Prog.bind (Prog.bind (front vk x f) _) _
    rw [assoc, assoc, assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × Front φ κ => serve_keeping vk (k r.1) r.2)
theorem run_layer (A : Player φ κ α) : (layer φ κ α).run A = toModel A := funext fun vk => by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A vk).serve (layer φ κ α).host (vk, Front.start)) _).trans ?_)
  have e : ((A vk).serve (layer φ κ α).host (vk, Front.start)).via strip = (A vk).serve keeping (vk, Front.start) :=
    (Model.Hosted.via_serve (layer φ κ α).host strip (A vk) _).trans
      (congrArg (fun h => (A vk).serve h (vk, Front.start)) (funext fun x => funext fun s => strip_widened (keeping x s)))
  exact (congrArg (· >>= _) e).trans (serve_keeping vk (A vk) Front.start)

theorem lifts : Lifts := fun φ ρ κ => by
  refine ⟨fun α A v h => ?_, fun o => ?_, fun vk => ?_, fun F q d n => ?_⟩
  · rw [← run_layer]
    refine bounds_run (layer φ κ α) (fun _ => none, Front.start) _ _ ?_ (fun _ => trivial) ?_ (fun _ _ => trivial) h
    · rintro (o | y) s hx
      · exact ⟨.ask (.inl (.inl o)) .ret, rfl, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
      · cases hx
    · rintro (o | y) s hx
      · exact absurd rfl hx
      · exact calls_widened _ _ _ (Hop.calls_le (front_moves s.1 y s.2).1 (fun _ => Hop.calls_pure _) (m := 0) le_rfl)
  · rcases o with p | y
    · exact ⟨.inl p, id, fun _ _ _ _ => PMF.pure_map _ _⟩
    · exact ⟨.inr (.o y), Estimates.Repair.Whole.shown _ false y, fun _ _ _ _ => PMF.pure_map _ _⟩
  · rintro (z | y) s c
    exacts [⟨call (Sum.inl z), ⟨rfl, Nat.one_pos, fun _ => trivial⟩, rfl⟩, by cases c]
  · have one (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, Sum.isLeft x → ∃ z, ∃ m : Estimates.Repair.Model.Replies (face φ κ) z → Replies φ κ x,
        Sum.isLeft z ∧ front vk x s = .ask z fun r => .ret (m r, s) := by
      rintro (z | y) s c
      exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
    have msg (vk) : ∀ (x : (face φ κ).O ⊕ Call φ κ) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (front vk x s) 0 := by
      rintro (z | y) s c
      exacts [(c rfl).elim, (front_moves vk y s).1]
    have last : ∀ (a : Forgery (G φ κ)) (_ : Front φ κ), Law.Calls Sum.isLeft (.ret a : Below φ κ _) 0 := fun _ _ => trivial
    refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
      tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
      fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩⟩
    obtain ⟨z | y, hx, rfl⟩ := k
    · exact ⟨rfl, .inl z, rfl, congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
    · cases hx
end
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ code hc U i k pre cap δ d γ up spread c A qH qM calls sends =>
  have a := fun least => h φ ρ hρ κ code pre.sound hc k least c A
  have b := Estimates.unforgeable.1 ρ hρ _ U i _ k δ d γ pre cap up spread c _ qH _ ((a True).2.2.1 qH calls) ((a True).2.2.2 qM sends)
  ⟨(a True).1.trans b.1, (a False).1.trans b.2⟩
theorem exact_of (h : Carries) : Exact := fun φ ρ hρ κ code hc U i k pre δ s up y ok c qM =>
  ⟨fun A qH calls sends => have a := h φ ρ hρ κ code pre.sound hc k True c A
    a.1.trans (Estimates.unforgeable.2.2.1 ρ hρ _ U i _ k δ s pre up y ok c _ qH _ (a.2.2.1 qH calls) (a.2.2.2 qM sends)),
  fun F q d n caps sends => by
    have a := h φ ρ hρ κ code pre.sound hc k True c F.shadow
    obtain ⟨e, caps', -⟩ := (lifts φ κ).2.2.2 F q d n
    have := Estimates.unforgeable.2.2.2.1 ρ hρ _ U i _ k δ s pre up y ok c F.lifted q d n _ (caps' caps) (e ▸ a.2.2.2 qM sends)
    exact a.1.trans (by rw [← e]; exact this)⟩
theorem exactNamedRnd_of (h : Carries) : ExactNamedRnd := fun φ ρ hρ κ code hc U i k pre y ok c qM A v sends gains => by
  have a := h φ ρ hρ κ code pre.sound hc k True c A
  have l := lifts φ κ
  have n := a.2.2.2 qM sends
  refine a.1.trans ?_
  obtain ⟨b, m, q⟩ := Estimates.Repair.Model.claims.2.1
  obtain g | ⟨qH, e, g⟩ | ⟨F, q', d, h', e, rfl, g⟩ := gains
  · exact (((b ρ hρ _ U i y pre.fit ok k c v _ pre.counts).2 _ pre.encodes).2 _ ⟨g.1, l.1 _ A v g.2⟩ n).2
  · exact (((m ρ hρ _ U i y pre.fit ok k c v _ pre.counts).2 _ pre.encodes).2 _ ⟨qH, e, a.2.2.1 qH g⟩ n).2
  · exact (((q ρ hρ _ U i y pre.fit ok k c v _ pre.counts).2 _ pre.encodes).2 _
      ⟨F.lifted, q', d, h', e, (l.2.2.2 F q' d h').1.symm, (l.2.2.2 F q' d h').2.1 g⟩ n).2
theorem boundedNamedRnd_of (h : Carries) : BoundedNamedRnd := fun φ ρ hρ κ code hc U i k pre cap c A qH qM calls sends =>
  have a := fun least => h φ ρ hρ κ code pre.sound hc k least c A
  have b := Estimates.Repair.Model.closedForm ρ hρ _ U i k pre.fit
    ⟨⟨cap.runs, cap.offers, cap.commits, cap.sessions⟩, cap.devices, cap.messages, cap.restores⟩ pre.counts c qH _ _ _ _ pre.encodes
    ((a True).2.2.1 qH calls) ((a True).2.2.2 qM sends) le_rfl
  ⟨fun x hx => (a True).1.trans (b.1 x hx), fun x hx => (a False).1.trans (b.2 x hx)⟩
theorem expanded : Expanded := fun φ ρ κ O p y g hg => by
  simp only [check, run_bind, run_H, run_expandA, Option.bind_some, run_pure, Option.mem_def, Option.bind_eq_some_iff, Option.some.injEq] at hg
  obtain ⟨_, -, _, -, rfl⟩ := hg
  rfl
set_option maxRecDepth 20000 in
theorem wired (φ : Fns) (κ : Tie.Caps ρ.n) : Estimates.Repair.Model.Wired (wire φ κ) :=
  have i {n : ℕ} : Injective (B.bytes (n := n)) := fun _ _ => inj_B.1
  ⟨⟨i (n := 2592), i (n := 1568), i (n := 1568), length_B (n := 2592), length_B (n := 1568)⟩, length_B (n := 1568), rfl⟩
end Rime.Tie.Seeded.Play
