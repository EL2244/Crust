import Common.OracleGames.Proof.WholeTop
import Graupel.Proof.Gauss.Core.CallNear
import Graupel.Proof.SignSetLayer
open Common Common.Hop Graupel.Proof.Hops
noncomputable section
namespace Graupel.Proof.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Lock (with_bind with_map with_pure)
variable {α δ : Type} (C : Caps) (E : Engine) (new : Bool)
attribute [local irreducible] Signer.least offsetPoint firstGood

def mode : Bool → Mode | true => .set | false => .real
def boxed : Bool → Cover → Cover | true, T => T | false, _ => fun _ => none

section
variable (G : (z : Inner) → z.Ans) (k : Holder) (T : Cover)
theorem code_hash (y) : Yields (fixed G : Prog Inner _ δ → _) ((code C E (mode new) k).hash T y) (seen G (boxed new T) y) := by
  cases new; exacts [.call G _, yields_read (fun z => .call G z) T y]
theorem code_ora (z) : Yields (fixed G : Prog Inner _ δ → _) ((code C E (mode new) k).ora T z) (look G (boxed new T) z) := by
  rcases z with (y | _) | _
  · cases new; exacts [.call G _, yields_read (fun z => .call G z) T y]
  all_goals cases new <;> exact .call G _
theorem code_more : (code C E (mode new) k).more = fresh C E := by cases new <;> rfl
theorem code_split (x b) : (code C E (mode new) k).split x b = image k.pk.A <$> sample (dither E x b) := by cases new <;> rfl
theorem code_closes : (code C E (mode new) k).closes = locked C call k.D := by cases new <;> rfl
theorem code_opens (h : Apart k.pk.A) (x mu b) : fixed G ((code C E (mode new) k).opens x mu b T) =
    (dither E x b).bind fun y => values.map fun o => let T' := if new then T.put (x.cells k.pk.A mu (image k.pk.A y)) o else T
      (image k.pk.A y, kept E (seen G (boxed new T')) k x mu b y, T') := by
  cases new
  · refine congrArg (PMF.bind _) (funext fun y => ?_)
    exact (yields_after E (v := seen G fun _ => none) (fun y => .call G _) k x mu b T y).fixed.trans (PMF.map_const ..).symm
  · have hash {δ : Type} (y) : Yields (fixed G : Prog Inner _ δ → _) (read call T y) (seen G T y) :=
      yields_read (fun z => .call G z) T y
    refine (congrArg values.bind (funext fun o => ?_)).trans (PMF.bind_comm ..)
    refine (yields_arm hash E b x.k k.s k.γ o _).trans (congrArg (PMF.bind _) (funext fun y => ?_))
    refine ((yields_keep hash k.s y o _).map _).fixed.trans (congrArg PMF.pure ?_)
    simp only [kept, boxed, if_true, seen_put G T x mu _ o h, arm_put, keep_put]
end

variable (g : Table)
theorem boxed_put (T c o) : (if new then (boxed new T).put c o else boxed new T) = boxed new (if new then T.put c o else T) := by
  cases new <;> rfl
theorem down_after (t k x mu b y) : down C g new t (after E asking k x mu b () y) =
    .pure ((image k.pk.A y, kept E (seen (merged g) t.2) k x mu b y, ()), t) :=
  down_of C g new (yields_after E (yields_hash C g new t) k x mu b () y)
theorem serve_eq {k : Holder} (good : Good k.pk.A) (x) (t : Tries E.Block) (T : Cover) :
    down C g new (t.used.length, boxed new T) ((setting C E k).serve C k.pk x (t, ())) =
      (fixed (merged g) ((code C E (mode new) k).serve C k.pk x (t, T))).map
        fun r => ((r.1, r.2.1, ()), r.2.1.used.length, boxed new r.2.2) := by
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, ((code_ora C E new _ k T z).map _).fixed, PMF.pure_map]
    exact down_of C g new ((yields_ask C g new _ z).map _)
  · rw [serve_more, serve_more, code_more]
    refine (with_map ..).trans ((congrArg _ (down_fresh ..)).trans ?_)
    unfold fresh; split_ifs
    · simp only [fixed_map, fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, PMF.pure_map]; rfl
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none =>
      rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, code_split]
      simp only [setting, with_map, down_split C g new _ h.2.2.2, fixed_map, fixed_sample, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (code_hash C E new _ k T), fixed_bind,
        code_opens C E new _ k T good.2]
      refine (yields_digest (yields_hash C g new _) _ _ _).trans ?_
      simp only [setting, with_bind, down_listed C E g new good.1 x b _ h.2.2.2, boxed_put, PMF.bind_bind, PMF.bind_map,
        PMF.map_bind, comp_def, down_after, PMF.pure_bind, with_pure,
        fixed_pure, PMF.pure_map]
      rfl
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, PMF.pure_map]; rfl
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, code_closes]
    simp only [setting, with_map, down_locked, fixed_map, PMF.map_comp]; rfl
theorem forges_eq (k : Holder) (o) (t : Tries E.Block) (T : Cover) (n) :
    down C g new (n, boxed new T) ((setting C E k).forges k.pk o (t, ())) =
      (fixed (merged g) ((code C E (mode new) k).forges k.pk o (t, T))).map (·, n, boxed new T) := by
  rw [(yields_forges _ _ o (t, T) (code_hash C E new _ k T)).fixed, PMF.pure_map]
  exact down_of C g new (yields_forges _ _ o (t, ()) (yields_hash C g new _))

theorem fixed_route (p : Prog Inner Inner.Ans α) : fixed g (p.via fun z => back z <$> call (place z)) = fixed (merged g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext ih)
  | ask z k ih => exact ih _
theorem place_injective : Injective place := by
  rintro ((_ | _) | _) ((_ | _) | _) h <;> cases h <;> rfl
theorem back_law (z : Inner) : (laws Inner.dist (fun _ : Bytes => unif Out) (place z)).map (back z) = Inner.dist z := by
  rcases z with (_ | _) | _ <;> exact PMF.map_id _
instance (z : Both) : Countable z.Ans := by cases z <;> infer_instance
def box : (x : Boxed) → ℕ × Cover → Common.P (Redraw.Call.Reply Out x × ℕ × Cover) := Core.Anew.low C.tries eCell new
theorem fixed_under (p : Prog Below Below.Ans α) (t) : fixed g (p.serve (under Inner.Ans (box C new)) t) = down C g new t p := by
  refine (fixed_serve ..).trans (congrArg (lawWith · p t) (funext fun y => funext fun t => ?_))
  rcases y with (y | p) | z
  · simp only [under, box, Core.Anew.low, low, seen]
    cases t.2 y <;> rfl
  · simp only [under, box, Core.Anew.low, low]
    split_ifs <;> rfl
  · rfl
def proj (s : Holder × Tries E.Block × Cover) : (Holder × Tries E.Block × Unit) × ℕ × Cover :=
  ((s.1, s.2.1, ()), s.2.1.used.length, boxed new s.2.2)
end Graupel.Proof.Sign.SetAt
