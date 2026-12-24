import Graupel.Proof.LastMessage.EndBox
import Graupel.Proof.LastMessage.EndQuiet
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: a quiet caller's valid signature in the solvers' game gives a key-only forgery -/
noncomputable section
namespace Graupel
namespace LastMessage
namespace End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign
open Graupel.Proof.Games
open Common.Hop (val play)
open Common (Gains)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind' muOf length_muOf pure_le)
open Common (length_take64)
open Common (World accepts)
open Graupel.Key (Mixed bothLaw noting Tidy Hinted accepting keys)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable {α σ : Type} (C : Caps) (E : Engine)

/-! ## Runs at a fixed table -/
theorem lazy_outer (p : Prog Sign.Inner Inner.Ans Bool) :
    lazy bothLaw (p.via outer) (fun _ => none) = lazy Inner.dist p fun _ => none := by
  rw [← Moment.tables.1 _ _ _ _ Both Inner.dist bothLaw toBoth fromBoth _
      (by rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl) (by rintro ((_ | _) | _) <;> exact PMF.map_id _),
    show (fun z => fromBoth z <$> call (toBoth z)) = outer from funext (by rintro ((_ | _) | _) <;> rfl)]
theorem fixed_outer (g : (z : Bytes ⊕ Sign.Inner) → Both z) (p : Prog Sign.Inner Inner.Ans α) :
    fixed g (p.via outer) = fixed (inside g) p := fixed_through _ (fun z => (yields_outer g z).fixed) p
theorem fixed_hosted (G : (z : Sign.Inner) → z.Ans) (code : Sign.Plain → Code Inner.Ans Inner.Ans E.Block (Fin 8) Unit σ)
    (last : Output → Sign.Plain × Tries E.Block × σ → Prog Sign.Inner Inner.Ans Bool) (k s) (p : Prog (Call Sign.Inner (Fin 8)) InReply Output) :
    fixed G (p.serve (hosting C code (·.pk)) (k, s) >>= fun r => last r.1 r.2) true =
      val (fun x s => fixed G ((code k).serve C k.pk x s)) (fun o s => fixed G (last o (k, s)) true) p s :=
  (congrArg (fixed G · true) ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))).trans
    (fixed_run G _ (fun o s => last o (k, s)) p s)
theorem val_leaves {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {f f' : α → σ → ℝ≥0∞} {P : α → Prop}
    (e : ∀ a s, P a → f a s ≤ f' a s) {p : Prog Q R α} (l : Leaves P p) : ∀ s, val h f p s ≤ val h f' p s := by
  induction p with
  | ret a => intro s; rw [val_ret, val_ret]; exact e a s l
  | draw q k ih => intro s; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b (l b) s
  | ask x k ih => intro s; rw [val_ask, val_ask]; exact avg_le_avg fun r _ => ih r.1 (l _) r.2
theorem val_proj {Q τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (proj : τ → σ)
    (step : ∀ x t, h x (proj t) = (h' x t).map fun r => (r.1, proj r.2)) (f : α → σ → ℝ≥0∞) (p : Prog Q R α) (t) :
    val h f p (proj t) = val h' (fun a t => f a (proj t)) p t :=
  SetAt.val_live proj (fun _ => True) (fun x t _ => step x t) (fun _ _ => rfl) (fun _ _ n => (n trivial).elim)
    (fun _ _ n => (n trivial).elim) (fun _ _ n => (n trivial).elim) p t
theorem val_add {Q : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (f f' : α → σ → ℝ≥0∞) (p : Prog Q R α) (s) :
    val h (fun a s => f a s + f' a s) p s = val h f p s + val h f' p s := avg_add ..
theorem real_le {a b c : ℝ≥0∞} {x y : ℝ} (h : a ≤ .ofReal x * b + c + .ofReal y) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a.toReal ≤ x * b.toReal + c.toReal + y := by
  have m := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := x)) hb
  have n := ENNReal.add_ne_top.2 ⟨m, hc⟩
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨n, ENNReal.ofReal_ne_top⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add n ENNReal.ofReal_ne_top, ENNReal.toReal_add m hc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_ofReal hy]
theorem pure_decide (p : Prop) {_ : Decidable p} : PMF.pure (decide p) true = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

/-! ## From the solvers' game to the game with two tables -/
variable (g : (z : Bytes ⊕ Sign.Inner) → Both z) (k : Sign.Plain)
def simulating (x : Call Sign.Inner (Fin 8)) (s : Tries E.Block × Cover) := fixed (inside g) ((simulated C E call k).serve C k.pk x s)
def listing (o : Output) (s : Tries E.Block × Cover) : ℝ≥0∞ :=
  if Won (seen (inside g) s.2) k.pk s.1.mus (fun _ => True) o then 1 else 0
theorem loop_last (o) (s : Key.Noted E) (h : Tidy E g k.pk s) :
    fixed (inside g) ((simulated C E call k).forges k.pk o (blank s.1)) true ≤
      listing E g k o s.1 + fixed g (Key.loops k.pk s.2) true := by
  rw [(yields_forges _ _ o (blank s.1) (yields_vis (inside g) s.1.2)).fixed]
  by_cases n : Key.tr g k.pk ∈ s.1.1.mus
  · refine le_trans (le_of_le_of_eq ?_ (congrArg (· true) ((fixed_map g _ (reads (s.2.map fun m =>
      Sum.inl (Key.tr g k.pk ++ m)))).trans ((congrArg _ (Key.fixed_reads g _)).trans (PMF.pure_map ..)))).symm) le_add_self
    obtain ⟨m, a, b⟩ := h.2 n
    refine pure_le fun _ => decide_eq_true ⟨⟨.inl (Key.tr g k.pk ++ m), g _⟩, List.mem_map_of_mem (List.mem_map_of_mem a), ?_⟩
    exact b.trans (List.take_left' (length_take64 _)).symm
  refine le_add_right ?_
  rw [listing, ← pure_decide]
  refine pure_le fun ok => decide_eq_true ?_
  cases o with
  | none => cases ok
  | some f => exact ⟨f, rfl, (of_decide_eq_true ok).1, off_key (inside g) h.1 k.pk ▸ n, trivial⟩
theorem loop_le (p : Prog (Call Sign.Inner (Fin 8)) InReply Output) :
    val (simulating C E g k) (fun o s => fixed (inside g) ((simulated C E call k).forges k.pk o (blank s)) true) p
      (.start, fun _ => none) ≤ val (simulating C E g k) (listing E g k) p (.start, fun _ => none) +
      fixed g (p.serve (noting C E k) (Key.begin E) >>= fun r => Key.loops k.pk r.2.2) true := by
  have step (x) (s : Key.Noted E) : simulating C E g k x s.1 = (fixed g (noting C E k x s)).map fun r => (r.1, r.2.1) := by
    have e := Table.via_code outer C (simulated C E call k) k.pk x s.1
    rw [routed_simulated, call_via] at e
    rw [noting, fixed_map, PMF.map_comp, ← e, fixed_outer]; exact (PMF.map_id _).symm
  have e (f : Output → Tries E.Block × Cover → ℝ≥0∞) : val (simulating C E g k) f p (.start, fun _ => none) =
      val (fun x s => fixed g (noting C E k x s)) (fun o s => f o s.1) p (Key.begin E) :=
    val_proj (h := simulating C E g k) (h' := fun x s => fixed g (noting C E k x s)) Prod.fst step f p (Key.begin E)
  rw [e, e, fixed_run g (noting C E k) (fun _ s => Key.loops k.pk s.2) p, ← val_add]
  refine val_le_rel (fun s s' => s = s' ∧ Tidy E g k.pk s)
    (fun o s _ e => e.1 ▸ loop_last C E g k o s e.2) (fun x s _ F F' e i => ?_) p _ _
    ⟨rfl, fun _ h => (h rfl).elim, fun h => (List.not_mem_nil h).elim⟩
  obtain ⟨rfl, e⟩ := e
  exact avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, Key.noting_tidy C E g k x s e r hr⟩
theorem fixed_spared' (G : (z : Sign.Inner) → z.Ans) (o s) : fixed G (spared E k o s) true =
    if Won (seen G (vis s.2)) k.pk s.1.mus (s.2.1 · = none) o ∧ SetAt.Good k.pk.A then 1 else 0 := by
  rw [spared, ((yields_tested (yields_vis _ _) _ _ _ _).map _).fixed, ← pure_decide, Bool.decide_and]
theorem listing_le (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (fine : Fine k) (p : Prog (Call Sign.Inner (Fin 8)) InReply Output)
    (q : Keeps (exactInner (truth (inside g)) k.pk) Record.note (Spared (truth (inside g)) k.pk) p ⟨[], []⟩) :
    val (simulating C E g k) (listing E g k) p (.start, fun _ => none) ≤ .ofReal unseen *
      val (answers C E (inside g) k true) (fun o s => fixed (inside g) (spared E k o s) true) p
        (.start, fun _ => none, fun _ => none) := by
  have a := val_proj (h := simulating C E g k) (h' := watched C E (inside g) k) (fun s => (s.1.1, vis s.1.2))
    (fun x s => (serve_split' C E _ cap fine x s.1).trans (by rw [watched, PMF.map_comp]; rfl)) (listing E g k) p (outset E)
  have b := val_proj (h := answers C E (inside g) k true) (h' := watched C E (inside g) k) Prod.fst
    (fun x s => by rw [watched, PMF.map_comp]; exact (PMF.map_id _).symm) (fun o s => fixed (inside g) (spared E k o s) true) p (outset E)
  refine a.trans_le ((watched_le C E _ k fine.1.1 p q).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun o => funext fun s => ?_)
  simp only [fixed_spared', fine.1, and_true]; rfl
theorem same_key {pk pk' : PK} (e : pk.encode = pk'.encode) (v : Bytes → Out) :
    exactInner v pk = exactInner v pk' ∧ Spared v pk = Spared v pk' := by
  refine ⟨funext fun x => funext fun r => ?_, funext fun o => funext fun s => by simp only [Spared, muOf, e]⟩
  rcases x with ((y | _) | _) | _ | _ <;> simp only [exactInner, Exact, e]
theorem plain_le (bits : C.bits = 400) (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (B) (quiet : Quiet B) :
    (Two.Sign.Blind.plain C E fun A => Stock.key.map (image A)).chance B ≤
      unseen * (paired C E true).chance B + (Key.looped C E).chance B + 1 / 2 ^ 198 := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  have u : 0 ≤ unseen := by
    have := most_pos; have := most_lt; have := phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  rw [Two.Sign.Blind.plain, paired, chance_on, chance_on, Key.looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le (lazy_le bothLaw _ _ _ _ _ fun g => ?_) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) u (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few C bits))
  rw [← avg_mul, ← avg_add, ← avg_add, keys, avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun A _ => ?_)
  rw [avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun T _ => (bind_true ..).trans_le (avg_le_avg fun k hk => ?_))
  by_cases fine : Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  have e : (key k.given.1 k.given.2.2).encode = k.pk.encode := by
    simp only [plains, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨_, -, _, -, rfl⟩ := hk; rfl
  have q := quiet (truth (inside g)) k.given
  rw [(same_key e _).1, (same_key e _).2] at q
  refine le_add_right ((fixed_hosted C E _ (simulated C E call) (fun o s => (simulated C E call s.1).forges s.1.pk o (blank s.2))
    k _ _).trans_le ((loop_le C E g k _).trans (add_le_add ((listing_le C E g k cap fine _ q).trans_eq (congrArg _ ?_)) le_rfl)))
  exact (fixed_hosted C E _ (twin C E true) (fun o s => spared E s.1 o s.2) k _ _).symm

/-! ## From the game that reads the true hash to the forger -/
theorem serve_spared (G : (z : Sign.Inner) → z.Ans) (x) (s : Tries E.Block × Cover) :
    answers C E G k false x (s.1, s.2, fun _ => none) =
      (fixed G ((sparing C E call k).serve C k.pk x s)).map fun r => (r.1, r.2.1, r.2.2, fun _ => none) := by
  obtain ⟨t, s⟩ := s
  have v : vis (s, fun _ => none) = s := funext fun _ => Option.or_none
  have rd : (reading call fun _ => none : (z : Sign.Inner) → Prog Sign.Inner Inner.Ans z.Ans) = call :=
    funext (by rintro ((_ | _) | _) <;> rfl)
  unfold answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; simp only [twin, v]; rfl
  · rw [serve_more, serve_more]
    show fixed G (_ <$> fresh C E nb _ (s, _)) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.Anew.fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none => rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, fixed_map, fixed_map, PMF.map_comp]; rfl
    | some m =>
      have o (mu) : (twin C E false k).opens x mu b (s, fun _ => none) =
          (fun r => (r.1, r.2.1, r.2.2, fun _ => none)) <$> (sparing C E call k).opens x mu b s :=
        congrArg (fun u => _ <$> (sparing C E u k).opens x mu b s) rd
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E false k).hash _) (yields_vis _ _),
        yields_digest (hash := (sparing C E call k).hash s) (yields_vis _ _), v, fixed_bind, fixed_bind, o, fixed_map,
        PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
theorem moves_solving (G : (z : Sign.Inner) → z.Ans) {x} {s : Board E} {r} (m : Moves C E G k false x s r)
    (h : Solving E (s.1, vis s.2)) : Solving E (r.2.1, vis r.2.2) := by
  obtain ⟨-, ⟨a, b, -⟩ | ⟨y, m, w, l, o, -, -, -, -, a, c | c⟩⟩ := m
  · exact fun z u => a ▸ h z (b ▸ u)
  · exact solving_put h (length_muOf ..) a fun z u => Sign.put_ne (by rwa [c, vis_moved] at u)
  · refine solving_put (x := y) (A := k.pk.A) (w := w) h (length_muOf ..) a fun z u => or_iff_not_imp_right.2 fun n => ?_
    rw [c] at u
    simpa only [vis, erase, n, if_false, Bool.false_eq_true] using u
theorem spared_le (p : Prog (Call Sign.Inner (Fin 8)) InReply Output) (few : Leaves Hinted p) :
    val (answers C E (inside g) k false) (fun o s => fixed (inside g) (spared E k o s) true) p (.start, fun _ => none, fun _ => none) ≤
      fixed g (run (sparing C E outer k) C k.pk (fun o _ => accepting k.pk o) p (.start, fun _ => none)) true := by
  have step (x s) : fixed g ((sparing C E outer k).serve C k.pk x s) = fixed (inside g) ((sparing C E call k).serve C k.pk x s) := by
    have e := Table.via_code outer C (sparing C E call k) k.pk x s
    rw [routed_sparing, call_via] at e
    rw [← e, fixed_outer]
  let f (o : Output) : ℝ≥0∞ := if ∃ f ∈ o, Valid (Key.hashOf g) k.pk f then 1 else 0
  refine le_trans (val_le_rel (h' := answers C E (inside g) k false) (fin' := fun o _ => f o) (fun s s' => s = s' ∧ s.2.2 = (fun _ => none) ∧ Solving E (s.1, vis s.2))
    (fun o s _ e => ?_) (fun x s _ F F' e i => ?_) p _ _ ⟨rfl, rfl, fun _ h => (h rfl).elim⟩) ?_
  · rw [fixed_spared']
    split_ifs with w
    swap; · exact zero_le
    obtain ⟨⟨y, rfl, a, b, c⟩, -⟩ := w
    exact (if_pos ⟨y, rfl, valid_true (inside g) e.2.2 k.pk a b (by simp only [vis, c, e.2.1, Option.or_none])⟩).ge
  · obtain ⟨rfl, e, e'⟩ := e
    refine avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, ?_, moves_solving C E k _ (answers_moves C E _ k false x s r hr) e'⟩
    obtain ⟨-, ⟨-, b, -⟩ | ⟨y, m, w, l, o, -, -, -, -, -, c | c⟩⟩ := answers_moves C E _ k false x s r hr
    exacts [b ▸ e, c ▸ e, c ▸ e]
  refine le_of_le_of_eq ?_ (fixed_run g _ (fun o _ => accepting k.pk o) p _).symm
  simp only [step]
  have e (f : Output → ℝ≥0∞) := val_proj (fun s : Tries E.Block × Cover => (s.1, s.2, fun _ => none))
    (serve_spared C E k (inside g)) (fun o _ => f o) p (.start, fun _ => none)
  refine (e f).trans_le (val_leaves (fun o _ h => ?_) few _)
  simp only [f]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨y, rfl, a⟩ := w
  rw [Key.fixed_accepting, decide_eq_true ⟨a, h y rfl⟩]; exact (PMF.pure_apply_self _).ge
def forging (B : Key.Caller) : Mixed Bool := sample (keys C) >>= fun k =>
  run (sparing C E outer k) C k.pk (fun o _ => accepting k.pk o) (B k.given) (.start, fun _ => none)
theorem hosted {β : Type} (k : Sign.Plain) (p : Prog (Call Sign.Inner (Fin 8)) InReply α) (s) (l : α × Sign.Plain × Tries E.Block × Cover → Mixed β)
    (K : β → Mixed Bool) : (p.serve (hosting C (sparing C E outer) (·.pk)) (k, s) >>= l) >>= K =
      p.serve ((sparing C E outer k).serve C k.pk) s >>= fun r => l (r.1, k, r.2) >>= K :=
  (LawfulMonad.bind_assoc (m := Mixed) ..).trans ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))
theorem nma_eq (B) : World.rom.nma65 true ((toForger C E).run B) = (lazy bothLaw (forging C E B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p = (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forging, Core.lazy_sample, Key.keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Sign.Inner) → PMF (Both z)) (p p' : Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun r => ?_))
    fun z => ?_).trans rfl
  · cases z <;> rfl
  · exact hosted C E ⟨Common.PK.of a (image a.2 s), image a.2 s, r⟩ _ _ _ _
  · cases z <;> rfl
theorem paired_le (B) (few : ∀ i, Leaves Hinted (B i)) :
    (paired C E false).chance B ≤ World.rom.nma65 true ((toForger C E).run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired, chance_on, nma_eq, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  exact (fixed_hosted C E _ (twin C E false) (fun o s => spared E s.1 o s.2) k _ _).trans_le (spared_le C E g k _ (few _))
end End
theorem ending : Ending := fun C E B v bits cap _ b few quiet => by
  have u : 0 ≤ unseen := by
    have := End.most_pos; have := End.most_lt; have := Sign.phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (End.paired_le C E B few) _) le_rfl (End.near C E B v b))
  have c := End.plain_le C E bits cap B quiet
  have d := Key.looped_le C E B v b
  have e := mul_le_mul_of_nonneg_left a u
  linarith
end LastMessage
end Graupel
