import Refine.Rime.Proof.ReasonsSays
import Refine.Rime.Proof.ReasonsForget
/-! # A win against the code that shows reasons is a win in the model's game with reasons -/
noncomputable section
namespace Rime.Tie.Told
variable [Form]
set_option linter.unusedSectionVars false
open Classical Function MeasureTheory Aeneas Aeneas.Std Result Rust rime Rime.Encoding Common.Hop
open Common hiding fixed
open Model.Adaptive (Side)
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {α : Type}

/-! ## Means, counts and lifts, for either game -/
theorem mean_le (w : Tables φ κ → ENNReal) (p : Prog (face φ κ).Z (face φ κ).V Bool) (c : Prop) (le : ∀ g, w g ≤ Common.fixed g p true)
    (eq : c → ∀ g, w g = Common.fixed g p true) : mean w ≤ (lazy (face φ κ).ν p (fun _ => none) true).toReal ∧
      (c → mean w = (lazy (face φ κ).ν p (fun _ => none) true).toReal) := by
  have : ∀ z, DiscreteMeasurableSpace ((face φ κ).V z) := fun _ => ⟨fun _ => trivial⟩
  have : ∀ z, Countable ((face φ κ).V z) := fun
    | .inl _ => inferInstanceAs (Countable Wide.Stream) | .inr (.o _) => inferInstanceAs (Countable (B _))
    | .inr (.a _) => inferInstanceAs (Countable Mat)
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  have all : lazy (face φ κ).ν p (fun _ => none) true = ∫⁻ g, Common.fixed g p true ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Tables φ κ => Common.fixed g p true := by simp only [← one]; exact measurable_fixed p _
  have up : (⨅ (u : Tables φ κ → ENNReal) (_ : Measurable u) (_ : w ≤ u),
      ∫⁻ g, u g ∂Measure.infinitePi fun z => ((face φ κ).ν z).toMeasure) ≤ lazy (face φ κ).ν p (fun _ => none) true :=
    (iInf_le _ fun g => Common.fixed g p true).trans ((iInf_le _ ms).trans ((iInf_le _ le).trans all.ge))
  refine ⟨ENNReal.toReal_mono (PMF.apply_ne_top _ _) up, fun a => congrArg ENNReal.toReal (le_antisymm up ?_)⟩
  exact le_iInf fun u => le_iInf fun _ => le_iInf fun h => all.le.trans (lintegral_mono fun g => (eq a g).ge.trans (h g))
section
open Shared.Games Rime.Model.Hosted Rime.Model.Small
variable {I O Q Q' σ β : Type} {Rep : O → Type} {R : Q → Type} {R' : Q' → Type}
  (F : I → (x : O ⊕ Q) → σ → Prog (O ⊕ Q') (Two Rep R') (Two Rep R x × σ)) (s₀ : σ)
theorem calls_serve (vk) (c : O ⊕ Q → Bool) (c' : O ⊕ Q' → Bool) (w : ℕ) (h : ∀ x f, Law.Calls c' (F vk x f) (w * (c x).toNat)) :
    ∀ (p : Prog _ (Two Rep R) α) f n, Law.Calls c p n → Law.Calls c' (p.serve (F vk) f) (w * n)
  | .ret _, _, _, _ => trivial
  | .draw _ k, f, n, a => fun b hb => calls_serve vk c c' w h (k b) f n (a b hb)
  | .ask x k, f, n, a => calls_le (h x f) (fun r => calls_serve vk c c' w h (k r.1) r.2 _ (a.2 _))
      (by rw [← Nat.mul_add, Nat.add_sub_cancel' a.1])
def keeping (x : O ⊕ Q) (s : I × σ) : Prog (O ⊕ Q') (Two Rep R') (Two Rep R x × I × σ) := (F s.1 x s.2).bind fun r => .ret (r.1, s.1, r.2)
def layer (α : Type) : Layer I (Two Rep R) α I (Two Rep R') α where
  σ := I × σ
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := .ret (vk, vk, s₀)
  host x s := widened (keeping F x s)
  last a _ := .ret a
theorem serve_keeping (vk) : ∀ (p : Prog _ (Two Rep R) α) (f : σ),
    (p.serve (keeping F) (vk, f)).bind (fun r => .ret r.1) = Prod.fst <$> p.serve (F vk) f
  | .ret _, _ => rfl
  | .draw p k, f => congrArg (Prog.draw p) (funext fun b => serve_keeping vk (k b) f)
  | .ask x k, f => by
    show Prog.bind (Prog.bind (Prog.bind (F vk x f) _) _) _ = Prog.bind (Prog.bind (F vk x f) _) _
    rw [assoc, assoc, assoc]
    exact congrArg (Prog.bind _) (funext fun r : _ × σ => serve_keeping vk (k r.1) r.2)
theorem run_layer (A : I → Prog _ (Two Rep R) α) : (layer F s₀ α).run A = fun vk => Prod.fst <$> (A vk).serve (F vk) s₀ := funext fun vk => by
  refine (aside_strip _ _).trans ((Model.Hosted.via_bind _ ((A vk).serve (layer F s₀ α).host (vk, s₀)) _).trans ?_)
  have e : ((A vk).serve (layer F s₀ α).host (vk, s₀)).via strip = (A vk).serve (keeping F) (vk, s₀) :=
    (Model.Hosted.via_serve (layer F s₀ α).host strip (A vk) _).trans
      (congrArg (fun h => (A vk).serve h (vk, s₀)) (funext fun x => funext fun s => strip_widened (keeping F x s)))
  exact (congrArg (· >>= _) e).trans (serve_keeping F vk (A vk) s₀)
variable (h1 : ∀ vk o s, F vk (.inl o) s = .ask (.inl o) fun r => .ret (r, s))
  (h2 : ∀ vk y s, Law.Calls Sum.isLeft (F vk (.inr y) s) 0 ∧ Law.Calls (!Sum.isLeft ·) (F vk (.inr y) s) 2)
include h1 h2
theorem counts (i₀ : I) (A : I → Prog _ (Two Rep R) α) : let A' := fun vk => Prod.fst <$> (A vk).serve (F vk) s₀
    (∀ q, (∀ vk, Law.Calls Sum.isLeft (A vk) q) → ∀ vk, Law.Calls Sum.isLeft (A' vk) q) ∧
    (∀ N, Sends Sum.isLeft A N → Sends Sum.isLeft A' (2 * N)) ∧ ∀ v : Gains, v.Bounds Sum.isLeft A → v.Bounds Sum.isLeft A' := by
  refine ⟨fun q h vk => ?_, fun N h vk => ?_, fun v h => ?_⟩
  · exact calls_le (calls_serve F vk _ _ 1 (fun x f => by
      cases x with
      | inl o => rw [h1]; exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (h2 vk y f).1) _ _ q (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)
  · exact calls_le (calls_serve F vk _ _ 2 (fun x f => by
      cases x with
      | inl o => rw [h1]; exact ⟨le_rfl, fun _ => trivial⟩
      | inr y => exact (h2 vk y f).2) _ _ N (h vk)) (fun _ => calls_pure _) (m := 0) (by omega)
  · rw [← run_layer]
    refine bounds_run (layer F s₀ α) (i₀, s₀) _ _ ?_ (fun _ => trivial) ?_ (fun _ _ => trivial) h
    · rintro (o | y) s hx
      · refine ⟨.ask (.inl (.inl o)) .ret, ?_, fun _ => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
        show widened (Told.keeping F (.inl o) s) = _
        exact (congrArg (fun p => widened (Prog.bind p fun r => .ret (r.1, s.1, r.2))) (h1 s.1 o s.2)).trans rfl
      · cases hx
    · rintro (o | y) s hx
      · exact absurd rfl hx
      · exact calls_widened _ _ _ (Hop.calls_le (h2 s.1 y s.2).1 (fun _ => Hop.calls_pure _) (m := 0) le_rfl)
theorem lifted (E : Quantum.Attacker I (O ⊕ Q) (Two Rep R) α) (q d n) :
    let E' : Quantum.Attacker I (O ⊕ Q') (Two Rep R') α := ⟨E.S, E.start, fun vk => tree (F vk) (fun a _ => .ret a) (E.tree vk) s₀⟩
    (E'.shadow = fun vk => Prod.fst <$> (E.shadow vk).serve (F vk) s₀) ∧ (E.Caps Sum.isLeft 1 q d n → E'.Caps Sum.isLeft 1 q d n) ∧
    (∀ enc enc', (∀ z r, enc' (.inl z) r = enc (.inl z) r) → E.Usual Sum.isLeft enc q d n → E'.Usual Sum.isLeft enc' q d n) ∧
    ∀ N, E.Caps Sum.isLeft 1 q d n → Sends Sum.isLeft (fun i => (E.tree i).skel) N → Sends Sum.isLeft (fun i => (E'.tree i).skel) (2 * N) := by
  have one (vk) : ∀ (x : O ⊕ Q) s, Sum.isLeft x → ∃ z, ∃ m : Two Rep R' z → Two Rep R x,
      Sum.isLeft z ∧ F vk x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, h1 ..⟩, by cases c]
  have msg (vk) : ∀ (x : O ⊕ Q) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (F vk x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, (h2 vk y s).1]
  have last : ∀ (a : α) (_ : σ), Law.Calls Sum.isLeft (.ret a : Prog (O ⊕ Q') (Two Rep R') _) 0 := fun _ _ => trivial
  refine ⟨funext fun vk => tree_shadow .., fun c => ⟨c.1, fun vk =>
    tree_caps _ _ (one vk) (msg vk) last (fun f s k => plain_kept _ (one vk) f s 1 k) _ _ _ _ _ (c.2 _)⟩,
    fun enc enc' same c => ⟨c.1, fun vk => tree_caps _ _ (one vk) (msg vk) last (fun f s k => ?_) _ _ _ _ _ (c.2 _)⟩, fun N c s vk => ?_⟩
  · obtain ⟨z | y, hx, rfl⟩ := k
    · have e : Prog.serve (F vk) (.ask (.inl z) fun r => .ret (enc (.inl z) r)) s = .ask (.inl z) fun r => .ret (enc (.inl z) r, s) := by
        show Prog.bind (F vk (.inl z) s) _ = _
        rw [h1]; rfl
      exact ⟨by rw [Model.Hosted.Kept, e]; rfl, .inl z, rfl,
        by rw [e]; exact congrArg (Prog.ask _) (funext fun r => congrArg Prog.ret (same z r).symm)⟩
    · cases hx
  · have := Model.Adaptive.Lifting.under_skel (F vk) id (o := Sum.isLeft) (c := (!Sum.isLeft ·)) (a := 0) (w := 2)
      (by rintro (z | y) s c; exacts [by rw [h1]; exact ⟨le_rfl, fun _ => trivial⟩, by cases c])
      (by rintro (z | y) s c; exacts [(c rfl).elim, (h2 vk y s).2])
      (fun f s k => (plain_kept _ (one vk) f s 1 k).1) (E.tree vk) s₀ q d n N (c.2 vk) (s vk)
    rw [Nat.zero_mul, Nat.zero_add] at this
    exact this
end
theorem calls_listen {Q : Type} {R : Q → Type} (ask) (c : (face φ κ).O ⊕ Model.Move ρ (φ.world κ) → Bool) (c' : Q → Bool)
    (h : ∀ x, Law.Calls c' (ask x : Prog Q R _) (c x).toNat) : ∀ (p : Below φ κ α) t n, Law.Calls c p n → Law.Calls c' (p.serve (listen ask) t) n
  | .ret _, _, _, _ => trivial
  | .draw _ k, t, n, a => fun b hb => calls_listen ask c c' h (k b) t n (a b hb)
  | .ask x k, t, n, a => calls_le (show Law.Calls c' (listen ask x t) (c x).toNat by
      cases x <;> exact calls_le (h _) (fun _ => calls_pure _) (m := 0) le_rfl) (fun r => calls_listen ask c c' h (k r.1) r.2 _ (a.2 _))
      (by rw [Nat.add_sub_cancel' a.1])
theorem heed_moves {Q' : Type} {R' : Q' → Type} (ask) (h : ∀ x : (face φ κ).O ⊕ Model.Move ρ (φ.world κ), Law.Calls Sum.isLeft (ask x : Prog (_ ⊕ Q') (Two (face φ κ).Rep R') _) x.isLeft.toNat ∧
    Law.Calls (!Sum.isLeft ·) (ask x) (!x.isLeft).toNat) (vk y s) :
    Law.Calls Sum.isLeft (heed ask vk y s) 0 ∧ Law.Calls (!Sum.isLeft ·) (heed ask vk y s) 2 :=
  ⟨calls_le (calls_listen ask _ _ (fun x => (h x).1) _ _ _ (Tie.front_moves vk y s.1).1) (fun _ => calls_pure _) (m := 0) le_rfl,
    calls_le (calls_listen ask _ _ (fun x => (h x).2) _ _ _ (Tie.front_moves vk y s.1).2) (fun _ => calls_pure _) (m := 0) le_rfl⟩
theorem cell (o : (face φ κ).O) : ∃ (z : (face φ κ).Z) (m : (face φ κ).V z → (face φ κ).Rep o), ∀ g : Tables φ κ,
    Common.fixed g ((face φ κ).shown o) = .pure (m (g z)) := by
  rcases o with p | y
  exacts [⟨.inl p, id, fun _ => rfl⟩, ⟨.inr (.o y), Whole.shown _ false y, fun _ => rfl⟩]
/-- The reason after an answer draws nothing. -/
theorem tell_law (t : Tables φ κ) {σ : Type} (y : Model.Move ρ (φ.world κ)) (C m) (a : X (T φ κ) (y.Reply × σ)) (F : Key × Seed → y.Reply × σ)
    (e : Common.fixed t (a.via (face φ κ).text) = (unif _).map F) :
    Common.fixed t ((a >>= fun r => (fun w => ((r.1, w), r.2)) <$> if Reasons.refuses y r.1 then (Reasons.why C y m).run else pure none).via
      (face φ κ).text) = (unif _).map fun τ => (((F τ).1, told t.oracles C m y (F τ).1), (F τ).2) := by
  rw [Model.Hosted.via_bind, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (G : _ → Prog (face φ κ).Z (face φ κ).V _), p >>= G = p.bind G from
    fun _ _ => rfl, fixed_bind', e, PMF.bind_map]
  refine congrArg _ (funext fun τ => ?_)
  simp only [comp_def]
  rw [law_still t (noDraw_map _ (still_ite (still_why C y m) (noDraw_pure _))), value_map, value_ite]; rfl


/-! ## Static corruption -/
section
variable (t : Tables φ κ) (m : Model.State ρ (φ.world κ)) (u : Seen × Option (Option Reasons.Why))
abbrev judge (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Reasons.host (Reasons.reasons (φ.world κ)) tests (face φ κ)
theorem answer_law (y : Model.Move ρ (φ.world κ)) : Common.fixed t (judge φ κ (.inr y) m) = (unif (Key × Seed)).map fun τ =>
    (((answerAt t.oracles τ y m).1, told t.oracles κ.C m y (answerAt t.oracles τ y m).1), (answerAt t.oracles τ y m).2) :=
  tell_law t y κ.C m _ _ (Tie.answer_law t y m)
def outcome (O : Oracles φ κ) (C) (τ : Key × Seed) (p : Below φ κ α) (u) (m : Model.State ρ (φ.world κ)) :=
  (((under O τ p m).1, trail O C τ p u m), (under O τ p m).2)
theorem map_law (y : Model.Move ρ (φ.world κ)) (F : y.Reply → α) : Common.fixed t (((F <$> move y).serve (listen call) u).serve (judge φ κ) m) =
    (unif (Key × Seed)).map fun τ => outcome t.oracles κ.C τ (F <$> move y) u m := by
  show Common.fixed t (Prog.bind (judge φ κ (.inr y) m) _) = _
  rw [fixed_bind', answer_law, PMF.bind_map]; rfl
theorem pure_law (x : α) : Common.fixed t (((pure x : Below φ κ α).serve (listen call) u).serve (judge φ κ) m) =
    (unif (Key × Seed)).map fun τ => outcome t.oracles κ.C τ (pure x) u m := (PMF.map_const _ _).symm
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) : Common.fixed t (((Tie.front vk (.inr y) f).serve (listen call) u).serve (judge φ κ) m) =
    (unif (Key × Seed)).map fun τ => outcome t.oracles κ.C τ (Tie.front vk (.inr y) f) u m := by
  cases y <;> simp only [Tie.front, Option.elim]
  case pair n b _ c e =>
    split
    swap
    · exact pure_law t m u _
    split
    · rename_i i hd S cms sum ctx msg _ _
      show Common.fixed t (Prog.bind (judge φ κ (.inr (.request n (.reveal hd S cms sum ctx msg))) m) _) = _
      rw [fixed_bind', answer_law, PMF.bind_map]
      have q (τ) := quiet t.oracles m n (y := .reveal hd S cms sum ctx msg) (by simp) τ (0, 0)
      simp only [outcome, under_bind, trail_bind, comp_def, q]
      rw [PMF.bind_const]
      generalize answerAt t.oracles (0, 0) _ m = r
      obtain ⟨_ | own, m'⟩ := r
      · exact pure_law t m' _ (none, f)
      · exact map_law t m' _ (.request n (.sign hd _)) _
    · exact pure_law t m u _
  all_goals repeat' split
  all_goals first | exact map_law t m u _ _ | exact pure_law t m u _
end
/-- The parties of the front's runs and processes are honest. -/
def Honest (f : Front φ κ) : Prop := (∀ x ∈ f.runs, x.1 ∉ κ.C) ∧ ∀ i ∈ f.processes, i ∉ κ.C
theorem Honest.next {O : Oracles φ κ} {τ vk m} {f : Front φ κ} (h : Honest f) (y : Call φ κ) : Honest (under O τ (Tie.front vk (.inr y) f) m).1.2 := by
  cases y <;> simp only [Tie.front, Option.elim]
  case start i =>
    rw [under_map]; dsimp only; split
    · rename_i c; exact ⟨fun x hx => (List.mem_append.1 hx).elim (h.1 x) fun a => by rw [List.mem_singleton.1 a]; exact c.2, h.2⟩
    · exact h
  case deliver n b =>
    cases e : f.runs[n]? with
    | none => exact h
    | some x => exact ⟨fun z hz => (List.mem_or_eq_of_mem_set hz).elim (h.1 z) fun a => a ▸ h.1 x (List.mem_of_getElem? e), h.2⟩
  case recover i b =>
    cases f.description.bind fun p => decode (IsRecord p (bytes b.val))
    · exact h
    dsimp only; rw [under_map]; dsimp only; split
    · rename_i c
      refine ⟨h.1, fun x hx => (List.mem_append.1 hx).elim (h.2 x) fun a => ?_⟩
      rw [List.mem_singleton.1 a]; intro hi
      simp only [answerAt, Model.answer, hi, not_true, if_false] at c
      split at c <;> cases c
    · exact h
  case pair n b u c e =>
    repeat' split
    · rw [under_bind]; generalize answerAt O τ _ m = r; obtain ⟨_ | x, m'⟩ := r
      · exact h
      · simp only [under_map]; generalize answerAt O τ _ m' = r; obtain ⟨_ | x, _⟩ := r <;> exact h
    all_goals exact h
  all_goals repeat' split
  all_goals first | exact h | (rw [under_map]; generalize answerAt O τ _ m = r; obtain ⟨_ | x, _⟩ := r <;> exact h)
theorem wins_le (R : Refines) (hρ : ρ ∈ served) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world κ))) (g : Tables φ κ) (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF (Fin ρ.n → Key)) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code k least weak A g)
      (Common.fixed g (play (Model.setup.via (face φ κ).text) (judge φ κ)
        (fun z m => (Model.final k least weak z m).via (face φ κ).text) fun vk => (·, 0) <$> toModel A vk) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  let vk (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world κ) := fun j => if j ∉ κ.C then some (φ.pub (hk g.oracles (.identity (seed j)))) else none
  have first : Common.fixed g (Model.setup.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩) := by
    have once : Once (Fin ρ.n → Key) (Model.setup (ρ := ρ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => still_ite (calm_H _).still trivial) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    have : (fun j => (value (oracle g.oracles) seed (if j ∉ κ.C then (H (T := T φ κ) (.identity (seed j))).run else pure none)).map
        fun y => φ.pub y) = vk seed := funext fun j => by simp only [vk, value_ite]; split <;> rfl
    simp only [Model.setup, value_bind, value_sample, value_each, value_pure]
    erw [value_sample, this]
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
  have ids : identities (κ := κ) seed = ok fun j => if j ∈ κ.C then none else
      if φ.made (hk g.oracles (.identity (seed j))) then some (φ.pub (hk g.oracles (.identity (seed j)))) else none :=
    each_ok _ _ fun j => by
      split
      · rfl
      · obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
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
  have made (j) (hj : j ∉ κ.C) : φ.made (hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, hj, by simp [hj, a]⟩
  rw [show (fun j => if j ∈ κ.C then none else if φ.made (hk g.oracles (.identity (seed j))) then
    some (φ.pub (hk g.oracles (.identity (seed j)))) else none) = vk seed from funext fun j => by
      by_cases hj : j ∈ κ.C <;> simp [vk, hj, made]]
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Prog _ (Reasons.Replies (face φ κ) (Option Reasons.Why)) (Model.Output ρ (φ.world κ) × Front φ κ × Seen),
      (·, 0) <$> Prod.fst <$> q = q.bind fun a => .ret (a.1, 0) from fun _ => assoc .., serve_bind', fixed_bind', nested]
  simp only [law_still g (still_final ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (fun s u => Sim g.oracles L ∅ (vk seed) s u.1.1 u.2 ∧ u.1.2 = shape u.2 ∧ Honest u.1.1) _ _ (fun z s u h => ?_)
    (fun x s u h => ?_) _ _ _ ?_
  · simp only [h.1.alive, Bool.false_or, final_same h.1 k least weak _ hw]
  · cases x with
    | inl o =>
      refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    | inr y =>
      obtain ⟨⟨f, _⟩, m⟩ := u
      obtain ⟨h, e, hh⟩ := h
      dsimp only at h e hh
      subst e
      obtain ⟨⟨-, p2⟩, -, p4⟩ := Adaptive.parties h
      have own : ∀ j ∈ Adaptive.party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y, byName y = true ∨ j ∉ κ.C := by
        rw [← p2, ← p4]; intro j hj
        cases y <;> first | exact .inl rfl | cases hj | exact .inr (hh.2 j (List.mem_of_getElem? hj)) | skip
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hj); exact .inr (hh.1 x hx)
      refine ⟨_, unif (Key × Seed), _, fun τ => let r := under g.oracles τ (Tie.front (vk seed) (.inr y) f) m
        ((r.1.1, voice g.oracles κ.C τ (vk seed) y f m), (r.1.2, (trail g.oracles κ.C τ (Tie.front (vk seed) (.inr y) f) (shape m, none) m).1), r.2),
        PMF.monad_map_eq_map _ _, ?_, fun τ => ?_⟩
      · show PMF.map _ (Common.fixed g ((Prog.bind _ _).serve _ _)) = _
        rw [serve_bind', fixed_bind', front_law, PMF.bind_map, PMF.map_bind]
        exact congrArg _ (funext fun τ => PMF.pure_map _ _)
      · obtain ⟨s', e, h'⟩ := keeps hρ M ack h τ y fun _ _ => Finset.notMem_empty _
        have w := says_all κ.C τ M h hρ ack y fun j hj => by
          split
          exacts [⟨Finset.notMem_empty _, Iff.rfl⟩, (own j hj).resolve_left ‹_›]
        simp only [e, w, bind_tc_ok, returned_ok, Option.getD_some]
        exact ⟨trivial, h', trail_shape _ _ _ _ _ y f _ own, hh.next y⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl, fun j hj => ⟨made j hj, if_pos hj⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩, rfl, nofun, nofun⟩
theorem carries_of (R : Refines) : Carries := fun φ ρ hρ κ code hc k least weak hw A => by
  show chance code k least weak A ≤ Game.chance _ _ ∧ (_ → chance code k least weak A = Game.chance _ _)
  rw [Reasons.game, chance_on]
  exact mean_le _ _ _ (fun g => wins_le R hρ code hc k least weak hw A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le))
    fun all g => wins_le R hρ code hc k least weak hw A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
theorem front_moves (vk) (y : Call φ κ) (s) : Law.Calls Sum.isLeft (front vk (.inr y) s) 0 ∧ Law.Calls (!Sum.isLeft ·) (front vk (.inr y) s) 2 :=
  heed_moves call (fun x => by cases x <;> exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩) vk y s
theorem lifts : Lifts := fun φ ρ κ =>
  ⟨fun _ A => counts front start (fun _ _ _ => rfl) front_moves (fun _ => none) A,
    fun o => (cell o).imp fun _ => .imp fun _ e _ g s => (congrArg (PMF.map (·, s)) (e g)).trans (PMF.pure_map _ _),
    fun F q d n => lifted front start (fun _ _ _ => rfl) front_moves F q d n⟩
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ code hc U i k pre weak w cap A qH qM calls sends =>
  have c := fun least => (h φ ρ hρ κ code hc k least weak w A).1
  have q := ((lifts φ κ).1 _ A).1 qH calls
  have m := ((lifts φ κ).1 _ A).2.1 qM sends
  ⟨fun δ d up => have b := Reasons.numbers ρ (served_rows hρ) _ U i _ k δ d pre cap up weak _ qH _ q m
      ⟨(c True).trans b.1, (c False).trans b.2⟩,
    have b := Reasons.numbersNamedRnd ρ (served_rows hρ) _ U i _ k pre cap weak _ qH _ q m
    ⟨(c True).trans b.1, (c False).trans b.2⟩⟩
theorem exact_of (h : Carries) : Exact := fun φ ρ hρ κ code hc U i k pre weak w m fine y ok qM => by
  have l := lifts φ κ
  have fit : Bound.Fit U i := ⟨pre.honest, pre.covers, pre.deals, pre.runs, pre.sound⟩
  obtain ⟨-, -, -, -, -, -, ⟨b, c, q⟩, -⟩ := withReasons.2.1
  refine ⟨fun A v sends gains => (h φ ρ hρ κ code hc k True weak w A).1.trans ?_,
    fun F out q' d h' a sends => (h φ ρ hρ κ code hc k True weak w F.shadow).1.trans ?_⟩
  · have n := (l.1 _ A).2.1 qM sends
    obtain a | ⟨qH, e, a⟩ := gains
    · exact (((b ρ (served_rows hρ) _ U i y fit ok m tests k weak v _ fine (.inl rfl) pre.counts).2 _ (Adaptive.wired φ κ)).2.1 _
        ⟨a.1, (l.1 _ A).2.2 v a.2⟩ n).2
    · exact (((c ρ (served_rows hρ) _ U i y fit ok m tests k weak v _ fine (.inl rfl) pre.counts).2 _ (Adaptive.wired φ κ)).2.1 _
        ⟨qH, e, (l.1 _ A).1 qH a⟩ n).2
  · obtain ⟨e, caps, -⟩ := l.2.2 F q' d h'
    obtain ⟨gc, -, -, gs, same⟩ := withReasons.1.2.2.2.2.2.2.1.2.2.2.1 _ _ _ _ F.lifted Sum.isLeft out q' d h' (2 * qM) (caps a)
      (by rw [e]; exact (l.1 _ F.shadow).2.1 qM sends)
    rw [← e]
    refine le_of_eq_of_le (same _ (·, 0) (Reasons.game (Reasons.reasons _) checks _ k True weak)).symm ?_
    exact (((q ρ (served_rows hρ) _ U i y fit ok m tests k weak _ _ fine (.inl rfl) pre.counts).2 _ (Adaptive.wired φ κ)).2.1 _
      ⟨_, q', d, h', rfl, rfl, gc⟩ gs).2
theorem adds : Adds := fun ρ hρ W qM => by
  have := withReasons.1.2.2.2.1 ρ (served_rows hρ) W (2 * qM); omega
theorem blames (R : Refines) : Blames := fun φ ρ hρ κ O hc p d hn hd => by
  obtain ⟨-, -, L, K, -, S, -⟩ := (R φ ρ hρ κ O hc).2.2.2 p d hn hd
  refine ⟨L, K, S, fun s r f m b => ⟨fun i sd a a' y hr hm hy dead => ?_, fun i y hp hi listed hy dead => ?_,
    fun x g a st c z y hx hk hs hz kept hy dead => ?_⟩⟩
  · obtain ⟨v, e, -, h3⟩ := WP.spec_imp_exists (K.reply i sd a a' b hr)
    have h3 := fault_matches (h3 y hy)
    rw [dead] at h3
    simp only [reason, hm, e, map_ok, h3]; rfl
  · obtain ⟨d', e', hd'⟩ := slice_ok (paramsBytes (wire φ κ) p) (hd ▸ by simpa using d.property)
    obtain rfl : d' = d := (Slice.eq_iff ..).2 (Rust.bytes_injective (hd'.trans hd.symm))
    obtain ⟨v, e, -, -, h3⟩ := WP.spec_imp_exists (K.recover (arr 32#usize (s.seed i)) b)
    have h3 := (h3 y hy).2 i (by rw [key_arr]; exact listed)
    rw [key_arr] at h3
    have h3 := fault_matches h3
    rw [dead] at h3
    simp only [reason, hp, Option.elim_some, if_neg hi, e', bind_tc_ok, e, map_ok, h3]; rfl
  · have hx : s.processes[m]? = some x := hx
    have hk : (s.kept m).revealed (handle b) = some c := hk
    simp only [reason, hx, Option.elim_some, hk]
    unfold IsSign at hy
    cases em : Form.mode
    · obtain ⟨v, e, hr⟩ := WP.spec_imp_exists ((S _ g a st hs).sign c.1 _ _ b hz kept)
      rw [if_neg (by simp [em])] at hr
      rw [e, map_ok, (onSign_fault hr fun _ => rfl).2 y.1 (by simpa [em] using hy), dead]; rfl
    · obtain ⟨v, e, hr⟩ := WP.spec_imp_exists ((S _ g a st hs).flag c.1 _ _ b hz kept)
      rw [if_neg (by simp [em])] at hr
      rw [e, map_ok, (onSign_fault hr fun _ => rfl).2 y.1 (by simpa [em] using hy), dead]; rfl
    · obtain ⟨v, e, hr⟩ := WP.spec_imp_exists ((S _ g a st hs).wants c.1 _ _ b hz kept)
      rw [if_neg (by simp [em])] at hr
      have hy : bytes b.val = signBytes (handle b) z.2.S y.1 ++ flagBytes y.2 := by simpa [em] using hy
      rw [e, map_ok, (onSign_fault (hr.2 _ _ hy) fun _ => by rw [signBytes, fix_append]).2 y.1 rfl, dead]; rfl

/-! ## Adaptive corruption -/
namespace Seizing
open Adaptive (Act party owner spent used bad_elim)
abbrev judge (φ : Fns) {ρ : Row} (κ : Caps ρ.n) := Reasons.Adaptive.host (face φ κ) tests
section
variable (t : Tables φ κ) (hC : κ.C = ∅) (m : Model.State ρ (φ.world κ)) (B : Side ρ) (u : Seen × Option (Option Reasons.Why))
include hC in
theorem answer_law (y : Model.Move ρ (φ.world κ)) (hn : ∀ p, y ≠ .name p) (h : ∀ j ∈ owner m y, j ∉ B.bad) :
    Common.fixed t (judge φ κ (.inr (.move y)) (m, B)) = (unif (Key × Seed)).map fun τ =>
      (((answerAt t.oracles τ y m).1, told t.oracles B.bad m y (answerAt t.oracles τ y m).1), (answerAt t.oracles τ y m).2,
        (owner m y).elim B (B.note · (spent τ m y (answerAt t.oracles τ y m).1))) := by
  have := tell_law t y B.bad m (Model.Adaptive.answer tests (.move y) (m, B)) _ (Adaptive.answer_law t hC m B y hn h)
  refine Eq.trans (congrArg (fun p => Common.fixed t (Prog.via (face φ κ).text p)) ?_) this
  simp only [Reasons.Adaptive.answer, Reasons.Adaptive.refused, Reasons.Adaptive.reason]
  refine congrArg _ (funext fun r => ?_)
  congr
include hC in
theorem map_law (y : Model.Move ρ (φ.world κ)) (F : y.Reply → α) (hn : ∀ p, y ≠ .name p) (h : ∀ j ∈ owner m y, j ∉ B.bad) :
    Common.fixed t (((F <$> move y).serve (listen raise) u).serve (judge φ κ) (m, B)) = (unif (Key × Seed)).map fun τ =>
      ((F (answerAt t.oracles τ y m).1, trail t.oracles B.bad τ (F <$> move y) u m), (answerAt t.oracles τ y m).2,
        (owner m y).elim B (B.note · (spent τ m y (answerAt t.oracles τ y m).1))) := by
  show Common.fixed t (Prog.bind (judge φ κ (.inr (.move y)) (m, B)) _) = _
  rw [fixed_bind', answer_law t hC m B y hn h, PMF.bind_map]; rfl
theorem pure_law (x : α) : Common.fixed t (((pure x : Tie.Below φ κ α).serve (listen raise) u).serve (judge φ κ) (m, B)) =
    (unif (Key × Seed)).map fun _ => ((x, u), m, B) := (PMF.map_const _ _).symm
include hC in
theorem front_law (vk) (y : Call φ κ) (f : Front φ κ) (hn : ∀ p, y ≠ .name p)
    (h : ∀ j ∈ party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y, j ∉ B.bad) :
    Common.fixed t (((Tie.front vk (.inr y) f).serve (listen raise) u).serve (judge φ κ) (m, B)) = (unif (Key × Seed)).map fun τ =>
      let r := under t.oracles τ (Tie.front vk (.inr y) f) m
      ((r.1, trail t.oracles B.bad τ (Tie.front vk (.inr y) f) u m), r.2,
        (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))) := by
  have one {y' : Model.Move ρ (φ.world κ)} {F : y'.Reply → _} (e : Tie.front vk (.inr y) f = F <$> move y') (n : ∀ p, y' ≠ .name p)
      (o : party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y = owner m y')
      (v : ∀ τ a, used τ.1 τ.2 m.description.isSome (F a).1 y = spent τ m y' a) :
      Common.fixed t (((Tie.front vk (.inr y) f).serve (listen raise) u).serve (judge φ κ) (m, B)) = (unif (Key × Seed)).map fun τ =>
      let r := under t.oracles τ (Tie.front vk (.inr y) f) m
      ((r.1, trail t.oracles B.bad τ (Tie.front vk (.inr y) f) u m), r.2,
        (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))) := by
    rw [e, map_law t hC m B u y' F n (o ▸ h), o]; simp only [under_map, v]
  have zero {x} (e : Tie.front vk (.inr y) f = pure x) (v : ∀ τ : Key × Seed, used τ.1 τ.2 m.description.isSome x.1 y = []) :
      Common.fixed t (((Tie.front vk (.inr y) f).serve (listen raise) u).serve (judge φ κ) (m, B)) = (unif (Key × Seed)).map fun τ =>
      let r := under t.oracles τ (Tie.front vk (.inr y) f) m
      ((r.1, trail t.oracles B.bad τ (Tie.front vk (.inr y) f) u m), r.2,
        (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))) := by
    rw [e, pure_law]; simp only [under_pure, trail_pure, v, Adaptive.note_nil]
  cases y with
  | «name» p => exact absurd rfl (hn p)
  | start i => exact one rfl (fun _ a => by cases a) rfl fun _ _ => rfl
  | deliver n b =>
    cases e : f.runs[n]? with
    | none => exact zero (by simp only [Tie.front, e]; rfl) fun _ => rfl
    | some x => exact one (by simp only [Tie.front, e]; rfl) (fun _ a => by cases a) List.getElem?_map fun _ _ => rfl
  | recover i b =>
    cases e : f.description.bind fun p => decode (IsRecord p (bytes b.val)) with
    | none => exact zero (by simp only [Tie.front, e]; rfl) fun _ => rfl
    | some x => exact one (by simp only [Tie.front, e]; rfl) (fun _ a => by cases a) rfl fun _ _ => rfl
  | ack i gid => exact one rfl (fun _ a => by cases a) rfl fun _ _ => rfl
  | offer n => exact one rfl (fun _ a => by cases a) List.getElem?_map fun _ a => by cases a <;> rfl
  | commit n b =>
    by_cases c : b.length ≠ 96 ∨ f.dropped n 0 (handle b) = true
    · exact zero (by simp only [Tie.front, if_pos c]; rfl) fun _ => rfl
    · exact one (by simp only [Tie.front, if_neg c]; rfl) (fun _ a => by cases a) List.getElem?_map fun _ a => by cases a <;> rfl
  | respond n b => exact zero rfl fun _ => rfl
  | reveal n b v c e =>
    simp only [Tie.front]
    split
    · split
      · rw [map_law t hC m B u _ _ (fun _ a => by cases a) (by simpa only [owner, party, List.getElem?_map] using h)]
        simp only [under_map, used, spent, Adaptive.note_nil]
      · rw [pure_law]; simp only [under_pure, trail_pure, used, Adaptive.note_nil]
    · rw [pure_law]; simp only [under_pure, trail_pure, used, Adaptive.note_nil]
  | sign n b =>
    simp only [Tie.front]
    split
    · rw [map_law t hC m B u _ _ (fun _ a => by cases a) (by simpa only [owner, party, List.getElem?_map] using h)]
      simp only [under_map, used, spent, Adaptive.note_nil]
    · rw [pure_law]; simp only [under_pure, trail_pure, used, Adaptive.note_nil]
  | pair n b v c e =>
    simp only [Tie.front, used, Adaptive.note_nil]
    have h : ∀ j ∈ (m.processes[n]?).map (·.2.i), j ∉ B.bad := by simpa only [party, List.getElem?_map] using h
    split
    swap
    · exact pure_law t m B u _
    split
    · rename_i i hd S cms sum ctx msg _ _
      show Common.fixed t (Prog.bind (judge φ κ (.inr (.move (.request n (.reveal hd S cms sum ctx msg)))) (m, B)) _) = _
      rw [fixed_bind', answer_law t hC m B (.request n (.reveal hd S cms sum ctx msg)) (fun _ a => by cases a) h, PMF.bind_map]
      have q (τ) := quiet t.oracles m n (y := .reveal hd S cms sum ctx msg) (by simp) τ (0, 0)
      simp only [under_bind, trail_bind, comp_def, q, spent, Adaptive.note_nil]
      rw [PMF.bind_const]
      have same := same_processes t.oracles (0, 0) m n (.reveal hd S cms sum ctx msg)
      generalize answerAt t.oracles (0, 0) _ m = r at same
      obtain ⟨_ | own, m'⟩ := r
      · exact pure_law t m' B _ (none, f)
      · refine (map_law t hC m' B _ (.request n (.sign hd _)) _ (fun _ a => by cases a) (by rw [owner, show m'.processes = _ from same]; exact h)).trans ?_
        simp only [spent, Adaptive.note_nil]; rfl
    · exact pure_law t m B u _
end
def Sims (O : Oracles φ κ) (L : Description (G φ κ) → Links φ κ) (vk : Model.Keys ρ (φ.world κ)) (s : Adaptive.State φ κ)
    (u : ((Front φ κ × Seen) × Finset (Fin ρ.n)) × Model.Adaptive.State ρ (φ.world κ)) : Prop :=
  Adaptive.Sims O L vk s ((u.1.1.1, u.1.2), u.2) ∧ u.1.1.2 = shape u.2.1
theorem front_eq (vk) {y : Call φ κ} (hn : ∀ p, y ≠ .name p) (s D) : front vk (.inr (.call y)) (s, D) =
    if ∃ j ∈ party (s.1.runs.map (·.1)) s.1.processes y, j ∈ D then pure ((none, none), s, D) else
      (fun z => (z.1, z.2, D)) <$> heed raise vk y s := by
  cases y <;> first | exact absurd rfl (hn _) | rfl
theorem step_law [X : rime.Ext] (hρ : ρ ∈ served) (hC : κ.C = ∅) (t : Tables φ κ) {D L vk} (M : Meets t.oracles D L) (A : Acknowledges t.oracles)
    (y : Call φ κ) {s B u} (h : Sims t.oracles L vk (s, B) u) : ∃ F : Key × Seed → (Option Bytes × Option Why) × _,
      ((Common.fixed t ((front vk (.inr (.call y)) u.1).serve (judge φ κ) u.2)).map fun r => (r.1.1, r.1.2, r.2)) = (unif _).map F ∧
      ∀ τ, ∃ s', Adaptive.serve t.oracles τ.1 τ.2 y (s, B) = ok ((F τ).1.1, s') ∧ Sims t.oracles L vk s' (F τ).2 ∧
        (if ∃ j ∈ party (s.runs.map (·.1)) (s.processes.map (·.2.1)) y, j ∈ B.bad then ok none else reason τ.1 τ.2 y s) = ok (F τ).1.2 := by
  obtain ⟨⟨⟨f, _⟩, _⟩, m, _⟩ := u
  obtain ⟨⟨h, e1, e2⟩, e3⟩ := h
  dsimp only at h e1 e2 e3 ⊢
  subst e3 e2 e1
  rename_i B
  by_cases hn : ∃ p, y = .name p
  · obtain ⟨p, rfl⟩ := hn
    by_cases c : m.description = none ∧ Names p ∧ ∀ j ∉ B.bad, vk j = some (p.keys j)
    · refine ⟨fun _ => ((none, none), (({ f with description := p }, shape m), B.bad), { m with description := p }, B), ?_,
        fun τ => ⟨({ s with description := p }, B), by simp only [Adaptive.serve, h.desc, h.vk1, if_pos c], ⟨⟨?_, rfl, rfl⟩, rfl⟩, ite_self _⟩⟩
      · simp only [front, h.desc', if_pos c]
        show PMF.map _ (Common.fixed t (Prog.bind ((Reasons.Adaptive.answer tests (.move (.name p)) (m, B)).via (face φ κ).text) _)) = _
        simp only [Reasons.Adaptive.answer, Model.Adaptive.answer, h.vk2, if_pos (show _ ∧ _ ∧ _ ∧ _ from ⟨c.1, c.2.1.1, c.2.1.2, c.2.2⟩)]
        exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
      · have no {P : Description (G φ κ) → Prop} : ¬ ∃ q ∈ m.description, P q := fun ⟨_, a, _⟩ => by rw [c.1] at a; cases a
        exact { h with
          desc := rfl, desc' := rfl, names := fun q a => by cases a; exact ⟨c.2.1, fun j _ a => c.2.2 j a⟩
          runs := h.runs.mono fun _ _ _ a => (no a.2.2).elim, processes := h.processes.mono fun _ _ _ a => (no a.2.2.2).elim
          kept := fun n => (h.kept n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a
          held := fun n => (h.held n).mono (fun q a => by rw [c.1] at a; cases a) fun _ a => a }
    · refine ⟨fun _ => ((none, none), ((f, shape m), B.bad), m, B), ?_,
        fun τ => ⟨(s, B), by simp only [Adaptive.serve, h.desc, h.vk1, if_neg c], ⟨⟨h, rfl, rfl⟩, rfl⟩, ite_self _⟩⟩
      simp only [front, h.desc', if_neg c]
      show PMF.map _ (Common.fixed t (Prog.bind ((Reasons.Adaptive.answer tests (.move (.name p)) (m, B)).via (face φ κ).text) _)) = _
      simp only [Reasons.Adaptive.answer, Model.Adaptive.answer, h.vk2,
        if_neg (show ¬ (_ ∧ _ ∧ _ ∧ _) from fun a => c ⟨a.1, ⟨a.2.1, a.2.2.1⟩, a.2.2.2⟩)]
      exact (PMF.pure_map _ _).trans (PMF.map_const _ _).symm
  have hn : ∀ p, y ≠ .name p := fun p e => hn ⟨p, e⟩
  obtain ⟨⟨p1, p2⟩, p3, p4⟩ := Adaptive.parties h
  rw [front_eq vk hn]; simp only [Adaptive.serve_eq _ _ _ hn, p1, p2, p3, p4]
  split
  · exact ⟨fun _ => ((none, none), ((f, shape m), B.bad), m, B), (PMF.pure_map _ _).trans (PMF.map_const _ _).symm,
      fun τ => ⟨(s, B), rfl, ⟨⟨h, rfl, rfl⟩, rfl⟩, rfl⟩⟩
  rename_i c
  have c : ∀ j ∈ party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y, j ∉ B.bad := fun j a b => c ⟨j, a, b⟩
  refine ⟨fun τ => let r := under t.oracles τ (Tie.front vk (.inr y) f) m; ((r.1.1, voice t.oracles B.bad τ vk y f m),
    ((r.1.2, (trail t.oracles B.bad τ (Tie.front vk (.inr y) f) (shape m, none) m).1), B.bad), r.2,
    (party (m.runs.map (·.1)) (m.processes.map (·.2.i)) y).elim B (B.note · (used τ.1 τ.2 m.description.isSome r.1.1 y))), ?_, fun τ => ?_⟩
  · show PMF.map _ (Common.fixed t ((Prog.bind (Prog.bind _ _) _).serve _ _)) = _
    rw [assoc, serve_bind', fixed_bind', front_law t hC m B _ vk y f hn c, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun τ => PMF.pure_map _ _)
  · obtain ⟨s', e, h'⟩ := keeps hρ M A h τ y (by rintro i (rfl | ⟨b, rfl⟩) <;> exact c i rfl)
    refine ⟨(s', _), by rw [e, map_eq_pure_bind, bind_tc_ok, h.desc]; rfl, ⟨⟨?_, (bad_elim ..).symm, rfl⟩,
      trail_shape _ _ _ _ _ y f _ fun j a => .inr (c j a)⟩, says_all B.bad τ M h hρ A y fun j a => ?_⟩
    · exact (bad_elim B _ _).symm ▸ h'
    · split
      exacts [⟨c j a, by simp [hC, c j a]⟩, c j a]
theorem wins_le (R : Refines) (hρ : ρ ∈ served) (hC : κ.C = ∅) (code : Tables φ κ → rime.Ext) (hc : ∀ g, Computes (X := code g) φ g.oracles)
    (c k least weak) (hw : Form.mode = .wanted → weak = true) (A : Player φ κ (Model.Output ρ (φ.world κ))) (g : Tables φ κ)
    (r : ENNReal → ENNReal → Prop) (refl : ∀ x, r x x)
    (sum : ∀ (p : PMF (Fin ρ.n → Key)) (a b : _ → ENNReal), (∀ s, r (a s) (b s)) → r (∑' s, p s * a s) (∑' s, p s * b s))
    (lost : (∀ x, φ.made x) ∨ ∀ x, r 0 x) : r (wins code c k least weak A g)
      (Common.fixed g (play (Model.Adaptive.opening.via (face φ κ).text) (judge φ κ)
        (fun z m => (Model.Adaptive.final c k least weak z m).via (face φ κ).text) (toModel A)) true) := by
  let X := code g
  obtain ⟨id, ack, -⟩ := @R X φ ρ hρ κ g.oracles (hc g)
  obtain ⟨D, L, M⟩ := meets R hρ (hc g)
  have nc (j : Fin ρ.n) : j ∉ κ.C := by simp [hC]
  let vk (seed : Fin ρ.n → Key) : Model.Keys ρ (φ.world κ) := fun j => some (φ.pub (hk g.oracles (.identity (seed j))))
  have first : Common.fixed g (Model.Adaptive.opening.via (face φ κ).text) = (unif (Fin ρ.n → Key)).map fun seed =>
      (vk seed, ⟨seed, vk seed, none, [], [], fun _ => ⟨fun _ => false, fun _ => none, fun _ => none⟩, []⟩, ⟨∅, fun _ => []⟩) := by
    have once : Once (Fin ρ.n → Key) (Model.Adaptive.opening (ρ := ρ) (W := φ.world κ)) :=
      once_early once_sample fun _ => noDraw_bind (noDraw_each fun _ => (calm_H _).still) fun _ => trivial
    rw [law_once g once]
    congr 1; funext seed
    simp only [Model.Adaptive.opening, value_bind, value_sample, value_each, value_pure]
    erw [value_sample]; rfl
  rw [play, show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', first, PMF.bind_map, wins, PMF.bind_apply, PMF.bind_apply]
  refine sum _ _ _ fun seed => ?_
  have ids : identities (κ := κ) seed = ok fun j =>
      if φ.made (hk g.oracles (.identity (seed j))) then some (φ.pub (hk g.oracles (.identity (seed j)))) else none :=
    each_ok _ _ fun j => by
      obtain ⟨r, e, hr⟩ := WP.spec_imp_exists (id (arr 32#usize (seed j)))
      rw [key_arr] at hr; dsimp only at hr
      rw [if_neg (nc j), e, bind_tc_ok]; split at hr
      · obtain ⟨y, rfl, a⟩ := hr; simp only [*, if_true, fixed, fix_B]
      · obtain ⟨y, rfl, -⟩ := hr; simp only [*, if_false, Bool.false_eq_true]
  rw [ids, returned_ok, Option.elim_some]
  split
  · rename_i bad
    obtain all | low := lost
    · obtain ⟨j, e⟩ := bad; simp [all] at e
    · simpa using low _
  rename_i good
  have made (j) : φ.made (hk g.oracles (.identity (seed j))) = true := by
    by_contra a; exact good ⟨j, by simp [a]⟩
  rw [show (fun j => if φ.made (hk g.oracles (.identity (seed j))) then
    some (φ.pub (hk g.oracles (.identity (seed j)))) else none) = vk seed from funext fun j => by simp [vk, made]]
  refine (show ∀ a b, a = b → r a b from fun a _ e => e ▸ refl a) _ _ (congrArg (fun p : PMF Bool => p true) ?_)
  simp only [comp_def, toModel]
  rw [show ∀ (p : Prog (face φ κ).Z (face φ κ).V _) (F : _ → Prog (face φ κ).Z (face φ κ).V Bool), p >>= F = p.bind F from
    fun _ _ => rfl, fixed_bind', show ∀ q : Below φ κ (_ × (Front φ κ × Seen) × Finset (Fin ρ.n)), Prod.fst <$> q = q.bind fun a => .ret a.1 from
      fun _ => rfl, serve_bind', fixed_bind', nested]
  have still (z m) : NoDraw (Model.Adaptive.final (ρ := ρ) (W := φ.world κ) c k least weak z m) :=
    still_elim trivial fun _ => noDraw_bind (calm_check ..).still fun _ => still_elim trivial fun _ =>
      noDraw_bind (still_pointOf (fun _ => noDraw_call _) _ _ _) fun _ => trivial
  simp only [law_still g (still ..), Prog.serve, Common.fixed, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, comp_def]
  refine lawWith_together (Sims g.oracles L (vk seed)) _ _ (fun z s u h => ?_) (fun x s u h => ?_) _ _ _ ?_
  · obtain ⟨f, m, B⟩ := u
    obtain ⟨⟨h, -, rfl⟩, -⟩ := h
    simp only [h.alive, Bool.false_or, Adaptive.final_same h _ c k least weak z hw]
  · rcases x with o | y | i
    · refine ⟨_, Common.fixed g ((face φ κ).shown o), (·, s), (·, u), rfl, ?_, fun _ => ⟨rfl, h⟩⟩
      show (Common.fixed g (Prog.bind (Prog.bind ((face φ κ).shown o) fun a => .ret (a, u.2)) fun r => .ret ((r.1, u.1), r.2))).map _ = _
      simp only [fixed_bind', Common.fixed, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
    · obtain ⟨s, B⟩ := s
      obtain ⟨F, e, hF⟩ := step_law hρ hC g M ack y h
      refine ⟨_, unif (Key × Seed), _, F, PMF.monad_map_eq_map _ _, e, fun τ => ?_⟩
      obtain ⟨s', e, h', w⟩ := hF τ
      have : (do
          let z ← Adaptive.serve g.oracles τ.1 τ.2 y (s, B)
          let w ← if ∃ j ∈ party (s.runs.map (·.1)) (s.processes.map (·.2.1)) y, j ∈ B.bad then .ok none else reason τ.1 τ.2 y s
          .ok ((z.1, w), z.2) : Result ((Option Bytes × Option Why) × Adaptive.State φ κ)) = ok ((F τ).1, s') := by
        rw [e, bind_tc_ok]; split <;> rename_i a
        · rw [if_pos a] at w; rw [w, bind_tc_ok]
        · rw [if_neg a] at w; rw [w, bind_tc_ok]
      simp only [this, returned_ok, Option.getD_some]; exact ⟨trivial, h'⟩
    · obtain ⟨s, B⟩ := s
      obtain ⟨⟨⟨f, _⟩, _⟩, m, _⟩ := u
      obtain ⟨⟨h, e1, e2⟩, e3⟩ := h
      dsimp only at h e1 e2 e3 ⊢
      subst e3 e2 e1
      rename_i B
      refine ⟨Unit, .pure (), fun _ => ((s.seed i, B.past i), s, { B with bad := insert i B.bad }),
        fun _ => ((m.seed i, B.past i), ((f, shape m), insert i B.bad), m, { B with bad := insert i B.bad }), by rw [PMF.pure_map]; rfl,
        (PMF.pure_map _ _).trans (by rw [PMF.pure_map]; rfl), fun _ => ⟨by rw [h.seed], ⟨?_, rfl, rfl⟩, rfl⟩⟩
      exact { h with names := fun p a => ⟨(h.names p a).1, fun j b e => (h.names p a).2 j b fun x => e (Finset.mem_insert_of_mem x)⟩ }
  · exact ⟨⟨⟨rfl, rfl, rfl, rfl, fun j _ => ⟨made j, rfl⟩, rfl, rfl, fun _ a => by simp at a, rfl, ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      ⟨rfl, rfl, fun _ _ _ _ a => by simp at a⟩,
      fun _ => ⟨fun _ => .inl rfl, fun _ => .inl rfl, fun _ => .inl rfl⟩, fun _ _ => .inl rfl⟩, rfl, rfl⟩, rfl⟩
theorem carries_of (R : Refines) : Carries := fun φ ρ hρ κ hC code hc weak hw c k least A => by
  show chance code c k least weak A ≤ Game.chance _ _ ∧ (_ → chance code c k least weak A = Game.chance _ _)
  rw [Reasons.Adaptive.game, chance_on]
  exact mean_le _ _ _ (fun g => wins_le R hρ hC code hc c k least weak hw A g (· ≤ ·) le_refl
    (fun _ _ _ h => ENNReal.tsum_le_tsum fun s => mul_le_mul_right (h s) _) (.inr fun _ => zero_le))
    fun all g => wins_le R hρ hC code hc c k least weak hw A g (· = ·) (fun _ => rfl) (fun _ _ _ h => by simp only [h]) (.inl all)
theorem front_moves (vk) (y : Act φ κ) (f) : Law.Calls Sum.isLeft (front vk (.inr y) f) 0 ∧ Law.Calls (!Sum.isLeft ·) (front vk (.inr y) f) 2 := by
  obtain ⟨f, D⟩ := f
  rcases y with y | i
  swap
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
  by_cases hn : ∃ p, y = .name p
  · obtain ⟨p, rfl⟩ := hn; exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨one_le_two, fun _ => trivial⟩⟩
  rw [front_eq vk fun p e => hn ⟨p, e⟩]
  split
  · exact ⟨trivial, trivial⟩
  · have := heed_moves raise (fun x => by cases x <;> exact ⟨⟨le_rfl, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩⟩) vk y f
    exact ⟨calls_le this.1 (fun _ => calls_pure _) (m := 0) le_rfl, calls_le this.2 (fun _ => calls_pure _) (m := 0) le_rfl⟩
theorem lifts : Lifts := fun φ ρ κ =>
  ⟨fun _ A => counts front (start, ∅) (fun _ _ _ => rfl) front_moves (fun _ => none) A,
    fun o => (cell o).imp fun _ => .imp fun _ e _ g s => (congrArg (PMF.map (·, s)) (e g)).trans (PMF.pure_map _ _),
    fun F q d n => lifted front (start, ∅) (fun _ _ _ => rfl) front_moves F q d n⟩
theorem bounded_of (h : Carries) : Bounded := fun φ ρ hρ κ hC code hc weak w m k least y v N A B U i fine ok under fit sends gains => by
  have l := lifts φ κ
  have n := (l.1 _ A).2.1 N sends
  refine (h φ ρ hρ κ hC code hc weak w ρ.t k least A).1.trans ?_
  obtain ⟨-, -, -, -, ⟨b, c, q⟩, -⟩ := withReasons.2.2.2.2.1
  obtain ⟨rfl, a | ⟨q, e, a⟩⟩ | ⟨F, q', d, h', out, e, rfl, a, rfl⟩ := gains
  · exact ((b ρ (served_rows hρ) _).2 _ (Adaptive.wired φ κ)).2.2.2 m tests k least weak y v _ _ U i fine ok (.inl rfl) under fit
      ⟨a.1, (l.1 _ A).2.2 v a.2⟩ n
  · exact ((c ρ (served_rows hρ) _).2 _ (Adaptive.wired φ κ)).2.2.2 m tests k least weak y v _ _ U i fine ok (.inl rfl) under fit
      ⟨q, e, (l.1 _ A).1 q a⟩ n
  · obtain ⟨e', caps, -⟩ := l.2.2 F q' d h'
    obtain ⟨gc, -, -, gs, same⟩ := withReasons.1.2.2.2.2.2.2.1.2.2.2.1 _ _ _ _ F.lifted Sum.isLeft out q' d h' (2 * N) (caps a) (e' ▸ n)
    have same := same _ id (Reasons.Adaptive.game (face φ κ) tests ρ.t k least weak)
    simp only [id_map] at same
    rw [← e']
    refine le_of_eq_of_le same.symm ?_
    exact ((q ρ (served_rows hρ) _).2 _ (Adaptive.wired φ κ)).2.2.2 m tests k least weak y v _ _ U i fine ok (.inl rfl) under fit
      ⟨_, q', d, h', e, rfl, gc⟩ gs
end Seizing
theorem claim (R : Refines) : Claim :=
  ⟨carries_of R, agrees, blames R, forgets, fun _ _ _ O => ⟨of_round O, of_recover O, of_sign O⟩, lifts, bounded_of (carries_of R),
    exact_of (carries_of R), adds, Seizing.forgets, Seizing.carries_of R, Seizing.lifts,
    Seizing.bounded_of (Seizing.carries_of R)⟩
end Rime.Tie.Told
