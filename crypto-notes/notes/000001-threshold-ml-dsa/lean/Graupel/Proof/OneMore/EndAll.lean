import Graupel.Proof.LastMessage.EndAll
import Graupel.Proof.OneMore.EndCount
import Graupel.Proof.OneMore.EndLuck
import Graupel.Proof.OneMore.EndQuiet
import Graupel.Proof.Top.KeyChain
open Common Common.Hop Graupel.LastMessage Graupel.LastMessage.End Graupel.OneMore Graupel.Proof Graupel.Proof.Hops
/-! # Graupel: a valid signature below the layer drop gives a key-only forgery -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
open Graupel.Key (Mixed bothLaw noting Hinted accepting keys)
open Graupel.OneMore (drop)
open Common (World weight)
open Common (Gains)
variable {α : Type} (C : Caps) (E : Engine) (g : (z : Bytes ⊕ Inner) → Both z) (k : Plain)

/-! ## From the solvers' game to the game with two tables -/
theorem listing_le (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (fine : End.Fine k) (luck : Lucky (inside g))
    (key : (⟨k.given.1, k.given.2.1, high k.given.2.2⟩ : PK) = k.pk) (B) :
    val (End.simulating C E g k) (End.listing E g k) ((drop C).run B k.given) (.start, fun _ => none) ≤ .ofReal unseen *
      val (answers C E (inside g) k true) (fun o s => fixed (inside g) (spared E k o s) true) ((drop C).run B k.given)
        (.start, fun _ => none, fun _ => none) := by
  have a := val_proj (h := End.simulating C E g k) (h' := watched C E (inside g) k) (fun s => (s.1.1, vis s.1.2))
    (fun x s => (serve_split' C E _ cap fine x s.1).trans (by rw [watched, PMF.map_comp]; rfl)) (End.listing E g k)
    ((drop C).run B k.given) (outset E)
  have b := val_proj (h := answers C E (inside g) k true) (h' := watched C E (inside g) k) Prod.fst
    (fun x s => by rw [watched, PMF.map_comp]; exact (PMF.map_id _).symm) (fun o s => fixed (inside g) (spared E k o s) true)
    ((drop C).run B k.given) (outset E)
  refine a.trans_le ((watched_le C E _ k fine.1 luck key B).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun o => funext fun s => ?_)
  simp only [fixed_spared', fine.1, and_true]; rfl
theorem plain_le (fair : 0.035 ≤ Graupel.filterRate) (bits : C.bits = 400) (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (B) :
    (Two.Sign.Blind.plain C E fun A => Stock.key.map (image A)).chance ((drop C).run B) ≤
      unseen * (paired C E true).chance ((drop C).run B) + (Graupel.Key.looped C E).chance ((drop C).run B) +
        (1 / 2 ^ 198 + 1 / 2 ^ 300) := by
  have u : 0 ≤ unseen := by
    have := most_pos; have := most_lt; have := phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  rw [Two.Sign.Blind.plain, paired, chance_on, chance_on, Graupel.Key.looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le ((lazy_luck fair _ _ _ _ (.ofReal (1 / 2 ^ 198)) fun g luck => ?_).trans_eq (congrArg _
    (ENNReal.ofReal_add (by positivity) (by positivity)).symm)) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) u (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few C bits))
  rw [← avg_mul, ← avg_add, ← avg_add, keys, avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun A _ => ?_)
  rw [avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun T _ => (bind_true ..).trans_le (avg_le_avg fun k hk => ?_))
  by_cases fine : End.Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  have e : (⟨k.given.1, k.given.2.1, high k.given.2.2⟩ : PK) = k.pk := by
    simp only [plains, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hk
    obtain ⟨_, -, _, -, rfl⟩ := hk; rfl
  refine le_add_right ((fixed_hosted C E _ (simulated C E call) (fun o s => (simulated C E call s.1).forges s.1.pk o (blank s.2))
    k _ _).trans_le ((loop_le C E g k _).trans (add_le_add ((listing_le C E g k cap fine luck e B).trans_eq (congrArg _ ?_)) le_rfl)))
  exact (fixed_hosted C E _ (twin C E true) (fun o s => spared E s.1 o s.2) k _ _).symm

/-! ## From the game that reads the true hash to the forger -/
theorem serve_single (G : (z : Inner) → z.Ans) (x) (s : Tries E.Block × Cover) :
    answers C E G k false x (s.1, s.2, fun _ => none) =
      (fixed G ((single C E call k).serve C k.pk x s)).map fun r => (r.1, r.2.1, r.2.2, fun _ => none) := by
  obtain ⟨t, s⟩ := s
  have v : vis (s, fun _ => none) = s := funext fun _ => Option.or_none
  have rd : (reading call fun _ => none : (z : Inner) → Prog Inner Inner.Ans z.Ans) = call :=
    funext (by rintro ((_ | _) | _) <;> rfl)
  unfold answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; simp only [twin, End.twin, v]; rfl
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
          (fun r => (r.1, r.2.1, r.2.2, fun _ => none)) <$> (single C E call k).opens x mu b s :=
        congrArg (fun u => _ <$> (single C E u k).opens x mu b s) rd
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E false k).hash _) (yields_vis _ _),
        yields_digest (hash := (single C E call k).hash s) (yields_vis _ _), v, fixed_bind, fixed_bind, o, fixed_map,
        PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
theorem spared_le (p : Prog (Call Inner (Fin 8)) InReply Output) (few : Leaves Hinted p) :
    val (answers C E (inside g) k false) (fun o s => fixed (inside g) (spared E k o s) true) p (.start, fun _ => none, fun _ => none) ≤
      fixed g (run (single C E outer k) C k.pk (fun o _ => accepting k.pk o) p (.start, fun _ => none)) true := by
  have step (x s) : fixed g ((single C E outer k).serve C k.pk x s) = fixed (inside g) ((single C E call k).serve C k.pk x s) := by
    have e := Table.via_code outer C (single C E call k) k.pk x s
    rw [routed_single, call_via] at e
    rw [← e, fixed_outer]
  let f (o : Output) : ℝ≥0∞ := if ∃ f ∈ o, Valid (Graupel.Key.hashOf g) k.pk f then 1 else 0
  refine le_trans (val_le_rel (h' := answers C E (inside g) k false) (fin' := fun o _ => f o)
    (fun s s' => s = s' ∧ s.2.2 = (fun _ => none) ∧ Solving E (s.1, vis s.2))
    (fun o s _ e => ?_) (fun x s _ F F' e i => ?_) p _ _ ⟨rfl, rfl, fun _ h => (h rfl).elim⟩) ?_
  · rw [fixed_spared']
    split_ifs with w
    swap; · exact zero_le
    obtain ⟨⟨y, rfl, a, b, c⟩, -⟩ := w
    exact (if_pos ⟨y, rfl, valid_true (inside g) e.2.2 k.pk a b (by simp only [vis, c, e.2.1, Option.or_none])⟩).ge
  · obtain ⟨rfl, e, e'⟩ := e
    refine avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, ?_⟩
    obtain ⟨-, -, ⟨a, b, -⟩ | ⟨y, m, w, l, -, -, -, -, a, c⟩⟩ := answers_moves C E _ k false x s r hr
    · exact ⟨b ▸ e, fun z u => a ▸ e' z (b ▸ u)⟩
    · refine ⟨(c.2 rfl).trans e, solving_put (x := y) (A := k.pk.A) (w := w) e' (length_muOf ..) (congrArg (·.mus) a) fun z u => or_iff_not_imp_right.2 fun n => ?_⟩
      rwa [vis, (c.1 z n).1, (c.1 z n).2] at u
  refine le_of_le_of_eq ?_ (fixed_run g _ (fun o _ => accepting k.pk o) p _).symm
  simp only [step]
  have e (f : Output → ℝ≥0∞) := val_proj (fun s : Tries E.Block × Cover => (s.1, s.2, fun _ => none))
    (serve_single C E k (inside g)) (fun o _ => f o) p (.start, fun _ => none)
  refine (e f).trans_le (val_leaves (fun o _ h => ?_) few _)
  simp only [f]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨y, rfl, a⟩ := w
  rw [Graupel.Key.fixed_accepting, decide_eq_true ⟨a, h y rfl⟩]; exact (PMF.pure_apply_self _).ge
def forging (B : Graupel.Key.Caller) : Key.Mixed Bool := sample (keys C) >>= fun k =>
  run (single C E outer k) C k.pk (fun o _ => accepting k.pk o) (B k.given) (.start, fun _ => none)
theorem hosted {β : Type} (k : Plain) (p : Prog (Call Inner (Fin 8)) InReply α) (s) (l : α × Plain × Tries E.Block × Cover → Key.Mixed β)
    (K : β → Key.Mixed Bool) : (p.serve (hosting C (single C E outer) (·.pk)) (k, s) >>= l) >>= K =
      p.serve ((single C E outer k).serve C k.pk) s >>= fun r => l (r.1, k, r.2) >>= K :=
  (LawfulMonad.bind_assoc (m := Key.Mixed) ..).trans ((congrArg (· >>= _) (serve_hosting ..)).trans (bind_map_left ..))
theorem nma_eq (B) : World.rom.nma65 true ((OneMore.toForger C E).run B) = (lazy bothLaw (forging C E B) (fun _ => none) true).toReal := by
  have a (p : Common.P Prop) : World.rom.env.Pr p = (lazy (fun _ => unif Out) ((fun b : Prop => decide b) <$> p) (fun _ => none) true).toReal := by
    rw [lazy_map, Core.map_decide]
    exact congrArg (fun q : PMF Prop => (q True).toReal) ((PMF.pure_bind ..).trans (Graupel.Key.random_law ..))
  refine (a _).trans (congrArg (fun p : PMF Bool => (p true).toReal) ?_)
  rw [forging, Core.lazy_sample, Graupel.Key.keys_eq, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun a => ?_)
  rw [PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [PMF.bind_map]
  refine (congrArg (lazy _ · _) ((_root_.map_bind (m := Common.P) ..).trans (aside_bind ..))).trans ((Common.moved ..).trans ?_)
  have same (ν ν' : (z : Bytes ⊕ Inner) → PMF (Both z)) (p p' : Key.Mixed Bool) (U : Tab Both) (e : ∀ z, ν z = ν' z)
      (e' : p = p') (u : ∀ z, U z = none) : lazy ν p U = lazy ν' p' fun _ => none := by
    rw [funext u, funext e, e']
  refine (same _ bothLaw _ (sample (Rejection.gridGaussian C.bits) >>= fun r => _) _ (fun z => ?_) (congrArg (Prog.draw _) (funext fun r => ?_))
    fun z => ?_).trans rfl
  · cases z <;> rfl
  · exact hosted C E ⟨Common.PK.of a (image a.2 s), image a.2 s, r⟩ _ _ _ _
  · cases z <;> rfl
theorem paired_le (B) (few : ∀ i, Leaves Hinted (B i)) :
    (paired C E false).chance B ≤ World.rom.nma65 true ((OneMore.toForger C E).run B) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  rw [paired, chance_on, nma_eq, ← lazy_outer]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_mono _ fun g => ?_)
  rw [fixed_outer]
  refine (bind_true ..).trans_le (le_of_le_of_eq (avg_le_avg fun k _ => ?_) (bind_true ..).symm)
  exact (fixed_hosted C E _ (twin C E false) (fun o s => spared E s.1 o s.2) k _ _).trans_le (spared_le C E g k _ (few _))
theorem drop_hinted (B i) : Leaves Hinted ((drop C).run B i) := by
  refine Graupel.Key.leaves_run (P := fun _ => True) _ (fun _ => leaves_true _) (fun o s _ => ?_) i
  rcases o with _ | f
  · exact nofun
  · refine leaves_map _ fun r x hx => ?_
    split_ifs at hx with h
    · cases hx; exact h.2
    · cases hx
end Graupel.Proof.Sign.Once
theorem Graupel.OneMore.ending : Ending := fun fair C E B v bits cap b => by
  have u : 0 ≤ unseen := by
    have := End.most_pos; have := End.most_lt; have := Sign.phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..) (chains.2.2.1 _ _ _ _ _ _ _
    (add_le_add_left (Sign.Once.paired_le C E _ (Sign.Once.drop_hinted C B)) _) le_rfl (Sign.Once.near C E _ v b))
  have c := Sign.Once.plain_le C E fair bits cap B
  have d := Graupel.Key.looped_le C E _ v b
  have e := mul_le_mul_of_nonneg_left a u
  linarith
