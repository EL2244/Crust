import Graupel.Proof.LastMessage.EndAll
import Graupel.Proof.Release.EndTwin
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel: a valid signature on a value μ that was not released gives a key-only forgery -/
noncomputable section
namespace Graupel.Release
namespace End
open Classical Function Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_mul avg_add avg_bind' length_muOf pure_le)
open Graupel.Key (bothLaw Tidy keys)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine)

/-! ## A share of the chance lies at points that were not written -/
section
variable (G : (z : Sign.Inner) → z.Ans) (k : Sign.Plain)
def anywhere (o : Sign.Output) (s : Tracked E) := event E G k (fun _ z => z.take 64 ∉ s.2.freed) o s.1
theorem last_split (o s) (h : LastMessage.End.Kept G k s.1) :
    anywhere E G k o s ≤ ∑' τ, hit E G k τ true o s + unwrittenAt E G k o s.1 := by
  rw [anywhere, event]
  split_ifs with w
  swap; · exact zero_le
  obtain ⟨f, rfl, valid, n, new⟩ := w
  by_cases e : s.1.1.2.1 (point (seen G (vis s.1.1.2)) k.pk f) = none
  · exact le_add_left (if_pos ⟨f, rfl, valid, n, e⟩).ge
  obtain ⟨τ, own⟩ := Option.ne_none_iff_exists'.1 (mt (h.owned _) e)
  exact le_add_right (le_trans (by exact (if_pos ⟨f, rfl, valid, n, own, new, Option.isSome_iff_ne_none.2 e⟩).ge) (ENNReal.le_tsum τ))
theorem hits_le (o s) : ∑' τ, hit E G k τ false o s ≤ unwrittenAt E G k o s.1 := by
  refine (ENNReal.tsum_le_tsum fun τ => ?_).trans (LastMessage.End.hits_le E G k o (s.1.1, s.1.2.1, ⟨[], []⟩))
  rw [hit, event]
  split_ifs with w
  exacts [(if_pos (w.imp fun f u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1, List.not_mem_nil, u.2.2.2.2.2⟩)).ge, zero_le]
theorem tracked_le (smooth : Smooth k.pk.A) (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (tracked C E G k) (anywhere E G k) p (outset E, .start) ≤
      .ofReal unseen * val (tracked C E G k) (fun o s => unwrittenAt E G k o s.1) p (outset E, .start) := by
  have a := most_pos; have a' := most_lt; have ph := phi_nonneg
  refine (val_le_rel (h' := tracked C E G k) (fin' := fun o s => ∑' τ, hit E G k τ true o s + unwrittenAt E G k o s.1)
    (fun s s' => s = s' ∧ LastMessage.End.Kept G k s.1) (fun o s _ e => e.1 ▸ last_split E G k o s e.2)
    (fun x s _ F F' e i => ?_) p _ _ ⟨rfl, fun _ h => (h rfl).elim, fun _ _ => rfl, fun _ _ e => by cases e⟩).trans ?_
  · obtain ⟨rfl, e⟩ := e
    rw [tracked, Core.avg_map, Core.avg_map]
    exact avg_le_avg fun r hr => i _ _ _ ⟨rfl, (kept_step C E G k x s.1 e r hr).1⟩
  rw [unseen, ENNReal.ofReal_add zero_le_one (div_nonneg (by positivity) (by linarith)), ENNReal.ofReal_one, add_mul, one_mul,
    add_comm, val, avg_add, avg_tsum]
  refine add_le_add ((ENNReal.tsum_le_tsum fun τ => hit_le C E G k τ smooth p _ fun _ e => by cases e).trans ?_) le_rfl
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right ((avg_tsum ..).symm.trans_le (avg_le_avg fun r _ => hits_le E G k _ _)) _
end

/-! ## From the simulated game to the game with two tables -/
variable (g : (z : Bytes ⊕ Sign.Inner) → Both z) (k : Sign.Plain)
abbrev Noted := (Tries E.Block × Cover) × Freed
def simulating (x : Sign.Call Sign.Inner (Fin 8)) (s : Noted E) := fixed (inside g) (serving (simulated C E call k) C k.pk x s)
def listing (o : Sign.Output) (s : Noted E) : ℝ≥0∞ :=
  if Won (seen (inside g) s.1.2) k.pk s.1.1.mus (·.take 64 ∉ s.2.freed) o then 1 else 0
/-- The value tr is the μ of an attempt. -/
def looping (s : Tries E.Block × Cover) : ℝ≥0∞ := if take 64 (seen (inside g) s.2 k.pk.encode) ∈ s.1.mus then 1 else 0
theorem forges_le (o) (s : Noted E) : fixed (inside g) ((simulated C E call k).forges k.pk o (listed s)) true ≤
    listing E g k o s + looping E g k s.1 := by
  rw [(yields_forges _ _ o (listed s) (yields_vis (inside g) s.1.2)).fixed, looping]
  split_ifs with n
  · exact le_add_left (PMF.coe_le_one ..)
  rw [add_zero, listing, ← pure_decide]
  refine pure_le fun ok => decide_eq_true ?_
  cases o with
  | none => cases ok
  | some f =>
    obtain ⟨a, b⟩ := of_decide_eq_true ok
    exact ⟨f, rfl, a, n, fun c => b (by rwa [point, List.take_left' (length_muOf ..)] at c)⟩
theorem looping_le (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (simulating C E g k) (fun _ s => looping E g k s.1) p ((.start, fun _ => none), .start) ≤
      fixed g (p.serve (Key.noting C E k) (Key.begin E) >>= fun r => Key.loops k.pk r.2.2) true := by
  have step (x) (s : Key.Noted E) :
      LastMessage.End.simulating C E g k x s.1 = (fixed g (Key.noting C E k x s)).map fun r => (r.1, r.2.1) := by
    have e := Table.via_code outer C (simulated C E call k) k.pk x s.1
    rw [routed_simulated, call_via] at e
    rw [Key.noting, fixed_map, PMF.map_comp, ← e, fixed_outer]; exact (PMF.map_id _).symm
  refine (val_proj (h := LastMessage.End.simulating C E g k) Prod.fst (fun x s => ?_) (fun _ s => looping E g k s) p _).symm.trans_le
    ((val_proj Prod.fst step _ p (Key.begin E)).trans_le ?_)
  · rw [simulating, fixed_serving, PMF.map_comp]; exact (PMF.map_id _).symm
  rw [fixed_run g (Key.noting C E k) (fun _ s => Key.loops k.pk s.2) p]
  refine val_le_rel (fun s s' => s = s' ∧ Tidy E g k.pk s) (fun o s _ e => ?_) (fun x s _ F F' e i => ?_) p _ _
    ⟨rfl, fun _ h => (h rfl).elim, fun h => (List.not_mem_nil h).elim⟩ <;> obtain ⟨rfl, e⟩ := e
  swap; · exact avg_le_avg fun r hr => i r.1 r.2 r.2 ⟨rfl, Key.noting_tidy C E g k x s e r hr⟩
  rw [looping, off_key (inside g) e.1]
  split_ifs with n
  swap; · exact zero_le
  obtain ⟨m, a, b⟩ := e.2 n
  refine le_of_le_of_eq ?_ (congrArg (· true) ((fixed_map g _ (reads (s.2.map fun m => Sum.inl (Key.tr g k.pk ++ m)))).trans
    ((congrArg _ (Key.fixed_reads g _)).trans (PMF.pure_map ..)))).symm
  exact ((pure_decide _).trans (if_pos ⟨⟨.inl (Key.tr g k.pk ++ m), g _⟩, List.mem_map_of_mem (List.mem_map_of_mem a),
    b.trans (List.take_left' (length_take64 _)).symm⟩)).ge
theorem listing_le (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (fine : End.Fine k)
    (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (simulating C E g k) (listing E g k) p ((.start, fun _ => none), .start) ≤ .ofReal unseen *
      val (End.answers C E (inside g) k true) (fun o s => fixed (inside g) (spared E k o s) true) p
        (.start, fun _ => none, fun _ => none) := by
  have a := val_proj (h := simulating C E g k) (h' := tracked C E (inside g) k) (fun s => ((s.1.1.1, vis s.1.1.2), s.2))
    (fun x s => by
      rw [simulating, fixed_serving, serve_split' C E _ cap fine x s.1.1, tracked, watched, PMF.map_comp, PMF.map_comp,
        PMF.map_comp]; rfl) (listing E g k) p (outset E, .start)
  have b := val_proj (h := End.answers C E (inside g) k true) (h' := tracked C E (inside g) k) (·.1.1)
    (fun x s => by rw [tracked, watched, PMF.map_comp, PMF.map_comp]; exact (PMF.map_id _).symm)
    (fun o s => fixed (inside g) (spared E k o s) true) p (outset E, .start)
  refine a.trans_le ((tracked_le C E _ k fine.1.1 p).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun o => funext fun s => ?_)
  simp only [fixed_spared', fine.1, and_true]; rfl
theorem plain_le (bits : C.bits = 400) (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (B) :
    (plain C E fun A => Stock.key.map (image A)).chance B ≤
      unseen * (paired C E true).chance B + (Key.looped C E).chance B + 1 / 2 ^ 198 := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  have u : 0 ≤ unseen := by
    have := most_pos; have := most_lt; have := phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  rw [plain, paired, chance_on, chance_on, Key.looped_eq, ← lazy_outer, ← lazy_outer]
  refine real_le (lazy_le bothLaw _ _ _ _ _ fun g => ?_) (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) u (by positivity)
  rw [fixed_outer, fixed_outer]
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_right (bind_true ..).ge _) (bind_true ..).ge) (fine_few C bits))
  rw [← avg_mul, ← avg_add, ← avg_add, keys, avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun A _ => ?_)
  rw [avg_bind']
  refine (bind_true ..).trans_le (avg_le_avg fun T _ => (bind_true ..).trans_le (avg_le_avg fun k _ => ?_))
  by_cases fine : End.Fine k
  swap; · rw [if_neg fine]; exact le_add_left (PMF.coe_le_one ..)
  refine le_add_right ((fixed_noted C (simulated C E call) (·.pk) _
    (fun o s => (simulated C E call s.1.1).forges s.1.1.pk o (read s)) k _ ((.start, fun _ => none), .start)).trans_le
      ((avg_le_avg fun r _ => forges_le C E g k r.1 r.2).trans ((avg_add ..).trans_le
        (add_le_add ((listing_le C E g k cap fine _).trans_eq (congrArg _ ?_)) (looping_le C E g k _)))))
  exact (fixed_hosted C E _ (twin C E true) (fun o s => spared E s.1 o s.2) k _ _).symm
end End
open Graupel.LastMessage in
theorem ending : Ending := fun C E B v bits cap _ b few => by
  have u : 0 ≤ unseen := by
    have := End.most_pos; have := End.most_lt; have := Sign.phi_nonneg
    exact add_nonneg zero_le_one (div_nonneg (by positivity) (by linarith))
  have a := chains.2.2.2 _ _ _ _ (Sign.chance_nonneg ..)
    (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (End.paired_le C E B few) _) le_rfl (End.near C E B v b))
  have c := End.plain_le C E bits cap B
  have d := Key.looped_le C E B v b
  have e := mul_le_mul_of_nonneg_left a u
  linarith
end Graupel.Release
