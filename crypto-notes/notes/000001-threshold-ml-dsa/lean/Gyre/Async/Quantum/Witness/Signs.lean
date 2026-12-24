import Gyre.Async.Quantum.Proof.Hashed.Loc
import Gyre.Async.Quantum.Proof.Hashed.SignRun
import Gyre.Async.Quantum.Witness.Signed
import Gyre.Async.Witness.Chance.Chance
import Quantum.Proof.BaseServe
/-! # The game with hashed digests opens a key and signs: the proofs -/
open Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Game.Wit Common Quantum
set_option linter.unusedSectionVars false
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async.Hashed.Witness
open Gyre.Async.Arith Gyre.Async.Arith.Witness Gyre.Async.Base Gyre.Async.Base.Cover Gyre.Async.JoinRun.Kg Gyre.Async.Wit48
open Gyre.Async.Hashed.Sign Gyre.Async.Quantum Classical Filter
open Gyre.Async.Digests.Witness (plainOut plainOut_verify plainOut_hints table_zero)
section
variable {L : Type} [Field L] [Algebra Fq L]
theorem serve_kept {X Y Q S α β : Type} {R : Q → Type} (D : Link.Look X Y Q R S) (o h) (K : α × S → Coin.P β) :
    ∀ (q : Coin.Prog Q R α) s r, (q.serve (fun x s => pure (D.h h x s)) s >>= K) =
      (q.serve (fun x z => pure (D.kept o h x z)) (s, r) >>= fun y => K (y.1, y.2.1))
  | .ret _, _, _ => rfl
  | .coin n k, s, r => congrArg (Coin.Prog.coin n) (funext fun i => serve_kept D o h K (k i) s r)
  | .ask _ k, _, _ => serve_kept D o h K (k _) _ _
theorem game_result (p : Game.Setup L) (u H τ υ π s) :
    (p.game u H τ υ π).circ.result s = (p.base H (p.keyAt u s)).result s := by
  rw [show (p.game u H τ υ π).circ = p.circuit u H from rfl]
  simp only [Setup.circuit, Plan.circ, Setup.whole]
variable (L) [Fintype L]
theorem tied : Tied L := fun p H Ex S 𝒜 => by
  unfold real recorded
  refine congrArg Coin.Pr ?_
  iterate 6 refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine (serve_kept (look _ _ _ _ _ _ fun _ _ _ => True) oracle _ _ _ _ []).trans (congrArg (Bind.bind _) (funext fun y => ?_))
  obtain ⟨b, e, -⟩ := Coupling.forged_iff H y.1 (keysIn p _ _ y.2.1)
  refine e.trans (congrArg pure ?_)
  beta_reduce
  rw [e]
  cases b
  exacts [(decide_eq_false nofun).symm, (decide_eq_true rfl).symm]
theorem idle : Idle L := fun p H Ex S k f => Pr_zero fun l => by
  iterate 6 obtain ⟨_, -, l⟩ := leaf_bind.1 l
  obtain ⟨r, l₁, l⟩ := leaf_bind.1 l
  obtain rfl := leaf_pure.1 l₁
  obtain ⟨⟨_, k, _⟩, -⟩ := of_decide_eq_true (leaf_pure.1 l).symm
  cases k
end

/-- The program that names the listed actions in turn. -/
def script (f : Forgery) : List (Act ℕ U × Way U) → HashedSeeded.Adversary K48
  | [], _ => .ret f
  | y :: l, v => .ask (.inl (.act y.1 y.2)) fun _ => script f l v
section
variable [Pick]
/-- The state and the record after the listed actions. -/
def trace (p : Game.Setup K48) (h : In U → Ans K48) (τ : Place U → U) (l : List (Act ℕ U × Way U))
    (z : State ℕ U × List (In U)) : State ℕ U × List (In U) :=
  l.foldl (fun z y => ((look p pubAt Pick.H τ 0 0 fun _ _ _ => True).kept oracle h (.act y.1 y.2) z).2) z
theorem under_script {g p h τ} (f : Forgery) : ∀ l z, Witness.Under g ((HashedSeeded.seeded (script f l) pubAt).serve
    (fun x z => pure ((look p pubAt Pick.H τ 0 0 fun _ _ _ => True).kept oracle h x z)) z) (f, trace p h τ l z)
  | [], _ => .ret _
  | _ :: l, _ => under_script f l _
theorem trace_loc {T : Type} {F : Filter T} {t₀ : T} {h : T → In U → Ans K48} {τ : T → Place U → U} (p)
    (hh : ∀ x, Loc F t₀ fun t => h t x) (hτ : ∀ x, Loc F t₀ fun t => τ t x) : ∀ l z, Loc F t₀ fun t => trace p (h t) (τ t) l z
  | [], _ => .const _
  | y :: l, z => Loc.app (fun t z => trace p (h t) (τ t) l z) ((Near.kept_loc (H := Pick.H) p pubAt (ς := fun _ => 0) (π := fun _ => 0)
      hh hτ (fun _ => .const _) (fun _ => .const _) _ (.act y.1 y.2) z).comp Prod.snd) (trace_loc p hh hτ l _)
omit [Pick] in
/-- The tables h and ones, cut to the inputs S. -/
def cutH (h : In U → Ans K48) (S : Inputs K48) : In U → Ans K48 := table S.2.1 fun x => h x
def cutT (S : Inputs K48) : Place U → U := inField sidOf (table S.1 fun x => ones x)
theorem cut_near (p h l z) : ∀ᶠ S in atTop, trace p (cutH h S) (cutT S) l z = trace p h ones l z ∧
    ∀ x ∈ (trace p h ones l z).2, cutH h S x = h x := by
  have hh (x) : ∀ᶠ S in atTop, cutH h S x = h x := by
    filter_upwards [eventually_ge_atTop ((∅, {x}, ∅, ∅) : Inputs K48)] with S hS
    exact dif_pos (hS.2.1 (Finset.mem_singleton_self x))
  have hτ (x) : ∀ᶠ S in atTop, cutT S x = ones x := by
    filter_upwards [eventually_ge_atTop (({x}, ∅, ∅, ∅) : Inputs K48)] with S hS
    exact (Lifts.field_eq (τ := table S.1 fun x => ones x) (τ' := ones) rfl
      (dif_pos (hS.1 (Finset.mem_singleton_self x)))).trans (congrFun ones_lies.fixed x)
  have e := (trace_loc (F := map some atTop) (t₀ := none) (h := fun t => t.elim h (cutH h)) (τ := fun t => t.elim ones cutT)
    p hh hτ l z).ev
  exact (eventually_map.1 e).and ((eventually_all_finite (List.finite_toSet _)).2 fun x _ => hh x)
theorem recorded_pos [Fintype K48] {p h l f S} {last : Last K48} (k : last pubAt (cutH h S) (game p pubAt Pick.H (cutH h S) (cutT S) 0)
    (trace p (cutH h S) (cutT S) l (.init, [])).1 (trace p (cutH h S) (cutT S) l (.init, [])).2 f) :
    0 < Coin.Pr (recorded p Pick.H Pick.Ex S (HashedSeeded.seeded (script f l)) last) := by
  refine Witness.Under.Pr_pos (h := 0) ((Witness.Under.unif pubAt.1).bind ((Witness.Under.unif pubAt.2.1).bind
    ((Witness.Under.unif fun x : S.1 => ones x).bind ((Witness.Under.unif fun x : S.2.1 => h x).bind
      ((Witness.Under.unif 0).bind ((Witness.Under.unif 0).bind ?_))))))
  have eb : bytes S.2.2.1 0 = 0 := funext fun x => by rw [bytes, table_zero]; rfl
  simp only [table_zero, eb]
  exact (under_script f l _).bind (decide_eq_true k ▸ .ret _)
theorem game_calls (p : Game.Setup K48) (h h' τ τ') : game p pubAt Pick.H h' τ' 0 =
    Rename.withCalls (game p pubAt Pick.H h τ 0) (game p pubAt Pick.H h' τ' 0) := rfl

/-- The run on its tables: each action is accepted, the scene is sound and the last state holds the signature. -/
theorem ran : ∃ h l σ f, let p := capped 100000 100000 (2 ^ 26); let S : Scene K48 := ⟨p, pubAt, Pick.H, h, ones, 0, 0, l⟩
    l.length ≤ 100000 ∧ (∀ y ∈ l, y.2 = Sign.bare ∨ ∃ pid b, y.1 = .loc pid b) ∧ runs p h ones l .init = some σ ∧
    (∀ x ∈ σ.procs, x.party < 5) ∧ S.Ok ∧ S.last = σ ∧ Unlucky S.c σ ∧ (∃ n ≤ 100000, ∀ g : Fin (n + 1) → Forgery, Function.Injective g →
      ∃ i, ∀ x ∈ σ.procs, ∀ s m, ¬ Outputs p pubAt Pick.H S.c x s m (g i)) ∧ Signed p pubAt Pick.H S.c σ picked f := by
  obtain ⟨h, l, e, υ, s, z, flat, len, form, go, ok, R, G, hr, luck, few, ⟨ns, hn, mem⟩, -, hz, hl, hp, hk, hy⟩ := Sign.run
  obtain ⟨f, hf⟩ := signed_of (H := Pick.H) (game_result _ _ _ _ _ _) G hr hz hl hp hk hy
  refine ⟨h, l, _, f, len, form, go, List.forall_mem_map.2 few, ok, ?_, ?_⟩
  · simp only [Scene.last, Scene.at', List.take_length]
    exact kept_of_runs _ go
  · rw [Scene.c, game_zero flat]
    refine ⟨⟨_, _, υ, R, rfl, G, hr, luck⟩, ⟨_, hn, fun g inj => ?_⟩, hf.open R⟩
    exact (outputs_few G hr luck mem g inj).imp fun i k => List.forall_mem_map.2 fun x hx s m o => k x hx s m (o.close R)
end
theorem each_key {C} (h : ∀ [Pick], C Pick.H Pick.Ex Pick.enc picked) : EachKey C := fun H Ex enc rho _ _ h1 h2 =>
  let ⟨a, c, e⟩ := pick_of H Ex rho enc h1 h2; e ▸ @h ⟨H, Ex, rho, enc, a, c⟩
theorem staged : Staged := each_key <|
  let ⟨_, _, _, f, _, _, _, _, ok, e, u, _, hf⟩ := ran; ⟨_, f, rfl, rfl, rfl, ok, fun _ => by norm_num, e ▸ hf, e ▸ u⟩
/-- The output with all coefficients n and no hint. -/
def flat (m : Bytes) (n : ℕ) : Forgery := ⟨m, take 48 0, fun _ => (n : Fq), fun _ => false⟩
theorem flat_ok (m : Bytes) {n : ℕ} (hn : n ≤ 100000) : (∀ k : Key, PrH 0 (Circuit.verify k.rho k.A k.t (flat m n)) = 1) ∧
    ∃ psi, flat m n = Strong.sigH 0 0 0 (fun _ => 1) m [] [] psi [] := by
  refine ⟨fun k => ?_, List.ofFn fun _ : Fin (5 * 256) => ((8 * (n + 523488) : ℕ) : Fq), ?_⟩
  · have : infNorm (fun _ => (n : Fq) : Vec 5 Fq) < 524092 :=
      (Signs.norm_of_int (B := 100000) fun _ => ⟨n, by omega, by omega, by simp⟩).trans_lt (by decide)
    refine Strong.valid_of ?_ (by simp [Circuit.hints, flat])
    simp only [Arith.verify, Arith.recompute, flat, Pi.zero_apply]
    simp [this]
  have e1 (c : Fin (5 * 256)) : (List.ofFn fun _ : Fin (5 * 256) => ((8 * (n + 523488) : ℕ) : Fq)).getD c 0 = ((8 * (n + 523488) : ℕ) : Fq) :=
    congrFun (Forms.getD_ofFn fun _ : Fin (5 * 256) => ((8 * (n + 523488) : ℕ) : Fq)) c
  have e2 : (fun i => (Arith.high ((0 : Vec 6 Fq) i) * 2 ^ 13 : Fq)) = (0 : Vec 6 Fq) := funext fun _ => by simp [Arith.high_form, modpm]
  have e3 : ((8 * (n + 523488) : ℕ) : Fq).val / 8 = n + 523488 := by
    rw [ZMod.val_natCast_of_lt (by show _ < 8380417; omega), Nat.mul_div_cancel_left _ (by norm_num)]
  generalize (List.ofFn fun _ : Fin (5 * 256) => ((8 * (n + 523488) : ℕ) : Fq)) = psi at e1
  simp only [Strong.sigH, flat, JoinRun.app_zero, e1, e2, e3, Witness.scale_zero, List.getD_nil, ZMod.val_zero, Nat.zero_div,
    Nat.zero_mod, Nat.cast_zero, sub_zero, zero_add, Forgery.mk.injEq, true_and]
  refine ⟨rfl, funext fun _ => ?_, funext fun _ => by rw [Pi.zero_apply]; decide⟩
  push_cast
  ring
attribute [local irreducible] PrH signature Circuit.verify Strong.sigH in
theorem strict : Strict := by
  let _ := Pick.zero
  obtain ⟨h, l, σ, f, -, -, -, -, -, e, -, ⟨n, hn, few⟩, hf⟩ := ran
  have key : picked = ⟨0, 0, 0⟩ := by
    refine congrArg (Key.mk 0 0) ((congrArg (· + _) (JoinRun.app_zero _)).trans (funext fun i => ?_))
    simp [material, Base.Wit.Sg.coef, Base.Wit.Sg.trit, show ∀ i, Pick.slot i = 1 from fun _ => rfl]
  have val (i : Fin (n + 1)) : ((i.val : ℕ) : Fq).val = i := ZMod.val_natCast_of_lt (by have := i.2; show _ < 8380417; omega)
  obtain ⟨i, hi⟩ := few (fun i => flat f.msg i) fun i j k =>
    Fin.ext ((val i).symm.trans ((congrArg ZMod.val (congrFun (congrArg Forgery.z k) 0)).trans (val j)))
  obtain ⟨k1, psi, k2⟩ := flat_ok f.msg (n := i) (by have := i.2; omega)
  refine ⟨_, picked, f, flat f.msg i, e ▸ hf, rfl, k1 _, ⟨fun _ => 1, [], [], psi, [], ?_⟩, e ▸ hi⟩
  rw [key]
  exact (Strong.PrH_map_eq_one (Strong.distH_signature 0 0 _ f.msg ..) _).2 (decide_eq_true k2)
theorem script_calls (f : Forgery) (c : Call U ⊕ Omega → Bool) (v) : ∀ l : List (Act ℕ U × Way U),
    (script f l v).Calls c (l.countP fun y => c (.inl (.act y.1 y.2)))
  | [] => trivial
  | y :: l => by
    rw [List.countP_cons]
    refine ⟨?_, fun _ => ?_⟩ <;> cases c (.inl (.act y.1 y.2)) <;> simp [script_calls f c v l]
/-- A program as an adversary with no register. -/
def foe (c : HashedSeeded.Adversary K48) : HashedSeeded.Foe K48 :=
  ⟨{ X := Unit, V := Unit, W := Unit, K := 0 }, fun _ => 1, fun v => _root_.Quantum.after (ofCoins (c v)) .ret⟩
theorem foe_meets (f l) (o ok) : (foe (script f l)).Meets o ok 0 0 (l.countP fun y => o (.inl (.act y.1 y.2))) := by
  refine ⟨show mass (S := { X := Unit, V := Unit, W := Unit, K := 0 }) (fun _ => 1) = 1 by simp [mass], fun v => ?_⟩
  induction l with
  | nil => trivial
  | cons y l ih =>
    rw [List.countP_cons]
    refine ⟨?_, fun _ => ?_⟩ <;> cases o (.inl (.act y.1 y.2)) <;> simp
    all_goals exact ih ok
theorem foe_plays (f l) : (foe (script f l)).Plays (script f l) := fun v => by
  induction l with
  | nil => exact .ret _
  | cons y l ih => exact .ask _ fun _ => ih
theorem short_all (l : List (Act ℕ U × Way U)) : ∃ ℓ, ∀ y ∈ l, Lazy.short ℓ y.1 := by
  have one (a : Act ℕ U) : ∀ᶠ ℓ in atTop, Lazy.short ℓ a := by
    unfold Lazy.short
    split
    swap; · exact .of_forall fun _ => rfl
    rename_i s
    rcases s.out with _ | o
    · exact .of_forall fun _ => rfl
    simp only [Option.all_some, List.all_eq_true]
    refine (eventually_all_finite (List.finite_toSet _)).2 fun z _ => ?_
    cases z with
    | encrypted _ z => exact (eventually_ge_atTop z.length).mono fun _ => decide_eq_true
    | shown => exact .of_forall fun _ => rfl
  exact ((eventually_all_finite (List.finite_toSet l)).2 fun y _ => one y.1).exists
set_option exponentiation.threshold 600 in
theorem loss_le (p : Game.Setup K48) (he : p.eps = wide) {a : ℕ} (ha : a ≤ 100000) :
    chainBound (sizes p) (28 * p.eps / (6 * Common.q ^ 16)) 0 0 (2 ^ 16 * a : ℕ) (31 * a : ℕ) ≤ 1 / 2 ^ 190 := by
  have ha' : (a : ℝ) ≤ 100000 := by exact_mod_cast ha
  have hε : (28 * p.eps / (6 * Common.q ^ 16) : ℝ) ≤ 1 / 2 ^ 222 := by
    rw [he, div_le_div_iff₀ (by norm_num [Common.q]) (by positivity)]
    unfold wide
    norm_num [Common.q]
  generalize hε' : (28 * p.eps / (6 * Common.q ^ 16) : ℝ) = ε at hε
  have ε0 : 0 ≤ ε := hε' ▸ by positivity
  have hn : ((2 ^ 16 * a : ℕ) : ℝ) ≤ 2 ^ 33 := by push_cast; linarith
  have hm : ((31 * a : ℕ) : ℝ) * ε ≤ (1 / 2 ^ 100) ^ 2 := by
    refine (mul_le_mul (b := 2 ^ 22) (by push_cast; linarith) hε ε0 (by positivity)).trans (by norm_num)
  have m0 : 0 ≤ ((31 * a : ℕ) : ℝ) * ε := by positivity
  have n0 : 0 ≤ ((2 ^ 16 * a : ℕ) : ℝ) := by positivity
  simp only [chainBound, sizes, mul_zero, Real.sqrt_zero, zero_mul, zero_add]
  generalize ((31 * a : ℕ) : ℝ) * ε = m at hm m0
  generalize ((2 ^ 16 * a : ℕ) : ℝ) = n at hn n0
  have h1 : √(n * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 239 :=
    Real.sqrt_le_iff.2 ⟨by positivity, (mul_le_mul_of_nonneg_right hn (by positivity)).trans (by norm_num)⟩
  have h2 : √(((2 ^ 16 : ℕ) : ℝ) + 1) ≤ 2 ^ 9 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
  have h3 : √m ≤ 1 / 2 ^ 100 := Real.sqrt_le_iff.2 ⟨by positivity, hm⟩
  have hA : n * √(((2 ^ 16 : ℕ) : ℝ) + 1) * √(n * (1 / 2 ^ 512)) ≤ 1 / 2 ^ 197 :=
    (mul_le_mul (mul_le_mul hn h2 (by positivity) (by positivity)) h1 (by positivity) (by positivity)).trans (by norm_num)
  have A0 : 0 ≤ n * √(((2 ^ 16 : ℕ) : ℝ) + 1) * √(n * (1 / 2 ^ 512)) := by positivity
  generalize n * √(((2 ^ 16 : ℕ) : ℝ) + 1) * √(n * (1 / 2 ^ 512)) = A at hA A0
  have h4 : √(m + 2 * A * √m) ≤ 1 / 2 ^ 99 := Real.sqrt_le_iff.2 ⟨by positivity, (add_le_add hm
    (mul_le_mul (mul_le_mul_of_nonneg_left hA two_pos.le) h3 (by positivity) (by positivity))).trans (by norm_num)⟩
  exact (pow_le_pow_left₀ (by positivity) (add_le_add hA h4) 2).trans (show _ ≤ (1 : ℝ) / 2 ^ 190 by norm_num)
theorem modest [Pick] : Modest (capped 100000 100000 (2 ^ 26)) := ⟨le_rfl, le_rfl, le_rfl, show wide ≤ _ by rw [wide]⟩
theorem signs : Signs := each_key <| by
  intro _
  obtain ⟨h, l, σ, f, len, -, -, -, ok, e, -, -, hf⟩ := ran
  set p := capped 100000 100000 (2 ^ 26)
  obtain ⟨ℓ, hs⟩ := short_all l
  let _ := Fintype.ofFinite K48
  refine ⟨p, foe (script f l), script f l, l.length, ℓ, rfl, ok.ok, modest, len, ⟨?_, ?_⟩, foe_plays f l,
    fun v => ⟨?_, ?_⟩, loss_le _ rfl len, ?_⟩
  · simpa [HashedSeeded.calls] using foe_meets f l HashedSeeded.calls _
  · simpa [HashedSeeded.calls] using foe_meets f l (!HashedSeeded.calls ·) _
  · simpa [HashedSeeded.calls] using script_calls f (!HashedSeeded.calls ·) v l
  · refine (List.countP_eq_zero.2 fun y hy => ?_) ▸ script_calls f _ v l
    simp [hs y hy]
  filter_upwards [cut_near p h l (.init, [])] with S ⟨e1, e2⟩
  refine recorded_pos (h := h) ?_
  have e3 : (trace p h ones l (.init, [])).1 = σ := by
    rw [Scene.last, Scene.at', List.take_length] at e
    exact e
  rw [e1, e3]
  refine ⟨hf.calls (game_calls ..), fun x hx x' hx' eq => ?_, Wit48.binds⟩
  rw [e2 x hx, e2 x' hx'] at eq
  by_contra ne
  have mem {y} (hy : y ∈ (trace p h ones l (.init, [])).2) :
      (y, h y) ∈ (⟨p, pubAt, Pick.H, h, ones, 0, 0, l⟩ : Scene K48).D := by
    simp only [Scene.D, Scene.at', List.take_length, Link.graph, List.mem_toFinset]
    exact List.mem_map_of_mem hy
  exact ok.apart ⟨_, mem hx, _, mem hx', ne, congrArg Fin.val eq⟩
theorem claims (L : Type) [Field L] [Algebra Fq L] [Fintype L] : Signs ∧ Staged ∧ Tied L ∧ Local L ∧ Idle L ∧ Strict :=
  ⟨signs, staged, tied L, local_, idle L, strict⟩
end Gyre.Async.Hashed.Witness
