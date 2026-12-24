-- Counterpart under static corruption: `MoulinHelped.Proof.Simulation.FirstMakeLaw`.
import MoulinHelped.Adaptive.Static.Proof.Fast.UpFirstLaw
import MoulinHelped.Adaptive.Static.Proof.Simulation.FirstHandBase
open Moulin Moulin.Proof Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinHelped.Adaptive.Sim
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Up
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_call fixed_sample)
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {a : PrepRun G} {κ : PrepResult G} {l : List KeyState} {ρ : ℕ}

theorem nth_cons {n : ℕ} (x : ℤ) (v : Fin n → ℤ) : nth (Fin.cons x v : Fin (n + 1) → ℤ) = fun | 0 => x | k + 1 => nth v k := by
  funext k
  cases k with
  | zero => rfl
  | succ k =>
    simp only [nth_eq, Nat.succ_lt_succ_iff]
    split_ifs <;> rfl
def joined (m : ℕ) (x y : ℕ → ℤ) (k : ℕ) : ℤ := if k < m then x k else y (k - m)
theorem mean_each_add (p : PMF ℤ) (n : ℕ) : ∀ (m : ℕ) (F : (ℕ → ℤ) → ℝ≥0∞), avg (each (n + m) fun _ => p) (fun v => F (nth v)) =
    avg (each m fun _ => p) fun x => avg (each n fun _ => p) fun y => F (joined m (nth x) (nth y))
  | 0, F => (Up.mean_pure' (Fin.elim0 : Fin 0 → ℤ) fun x => avg (each n fun _ => p) fun y => F (joined 0 (nth x) (nth y))).symm
  | m + 1, F => by
    show avg (each (n + m + 1) fun _ => p) _ = _
    simp only [each, Up.mean_bind', Up.mean_pure', nth_cons]
    refine congrArg _ (funext fun x => (mean_each_add p n m fun v => F fun | 0 => x | k + 1 => v k).trans ?_)
    refine congrArg _ (funext fun u => congrArg _ (funext fun y => congrArg F (funext fun k => ?_)))
    cases k with
    | zero => exact (if_pos (Nat.succ_pos m)).symm
    | succ k => simp only [joined, Nat.succ_lt_succ_iff, Nat.add_sub_add_right]

theorem under_last (k : KeyState) (x : IdealSigner.Step) : onBox G g (under l.length x) (l ++ [k]) =
    (fixed g (IdealSigner.step G.caps x k)).map fun o => o.elim (none, l ++ [k]) fun r => (some r.1, l ++ [r.2]) := by
  rw [onBox_under g _ (List.getElem?_concat_length ..)]
  congr 1; funext o
  cases o with
  | none => rfl
  | some r => simp
section
variable (cls : Proof.Class) (s : Pair) (rid : Dig) (D : Vec 5 ℤ) (ω : Omega) (Xi : Fin 21 → ℤ)
theorem mean_move1 (F) : avg (onBox G g (under l.length (.mask 0 rid)) (l ++ [⟨cls, s, [], none, none, ⟨[], []⟩⟩])) F =
    avg (each (5 * 256) fun _ => gauss sW) fun wm =>
      F (some (s.1 - wm), l ++ [⟨cls, s, [(0, ⟨rid, s.1 - wm, none, none⟩)], none, none, ⟨[], []⟩⟩]) := by
  rw [under_last, Up.mean_map, IdealSigner.step, if_pos ⟨rfl, Nat.zero_le _, .inl rfl⟩, fixed_bind, fixed_sample, Up.mean_bind]
  exact congrArg _ (funext fun _ => Up.mean_pure ..)
theorem mean_omega (F) : avg (onBox G g (under l.length (.seed 0)) (l ++ [⟨cls, s, [(0, ⟨rid, D, none, none⟩)], none, none, ⟨[], []⟩⟩])) F =
    avg (unif Omega) fun ω => F (some ω, l ++ [⟨cls, s, [(0, ⟨rid, D, some ω, none⟩)], none, none, ⟨[], []⟩⟩]) := by
  rw [under_last, Up.mean_map]
  show avg (fixed g (_ <$> sample _)) _ = _
  rw [fixed_map, fixed_sample, Up.mean_map]; rfl
theorem mean_move2 (F) :
    avg (onBox G g (under l.length (.sums 0)) (l ++ [⟨cls, s, [(0, ⟨rid, D, some ω, none⟩)], none, none, ⟨[], []⟩⟩])) F =
    avg (each 21 fun _ => gauss sW) fun wb => F (some (weigh (g (.tie rid ω)) s.1 + wb),
      l ++ [⟨cls, s, [(0, ⟨rid, D, some ω, some (weigh (g (.tie rid ω)) s.1 + wb)⟩)], none, none, ⟨[], []⟩⟩]) := by
  rw [under_last, Up.mean_map]
  show avg (fixed g (call (Ora.tie rid ω) >>= fun _ => sample _ >>= _)) _ = _
  rw [fixed_bind, fixed_call, PMF.pure_bind, fixed_bind, fixed_sample, Up.mean_bind]
  exact congrArg _ (funext fun _ => Up.mean_pure ..)
theorem mean_opens (F) :
    avg (onBox G g (under l.length .publish) (l ++ [⟨cls, s, [(0, ⟨rid, D, some ω, some Xi⟩)], none, none, ⟨[], []⟩⟩])) F =
    avg (unif Proof.Quotient) fun qm => let A := g (.a (rhoOf ω)); let Tz := opened A s qm
      F (some (bits cls.row s, Tz), l ++ [⟨cls, s, [(0, ⟨rid, D, some ω, some Xi⟩)], some (qm, Tz),
        if Lives (bits cls.row s) Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none, ⟨[], []⟩⟩]) := by
  rw [under_last, Up.mean_map]
  show avg (fixed g (call (Ora.a (rhoOf ω)) >>= fun _ => sample _ >>= _)) _ = _
  rw [fixed_bind, fixed_call, PMF.pure_bind, fixed_bind, fixed_sample, Up.mean_bind]
  exact congrArg _ (funext fun _ => Up.mean_pure ..)
end
def madeKey (g : Oracles) (cls : Proof.Class) (rid : Dig) (s : Pair) (wm : Vec 5 ℤ) (ω : Omega) (wb : Fin 21 → ℤ) (qm : Proof.Quotient) : KeyState :=
  let A := g (.a (rhoOf ω)); let Tz := opened A s qm
  ⟨cls, s, [(0, ⟨rid, s.1 - wm, some ω, some (weigh (g (.tie rid ω)) s.1 + wb)⟩)], some (qm, Tz),
    if Lives (bits cls.row s) Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none, ⟨[], []⟩⟩
def midKey (r : Row) (s : Pair) (qm : Proof.Quotient) (ω : Omega) (x : Vals × Vals × Vals) : OutputShares := fun
  | .key => cut (2944, 0) (keyAndGram r s) | .quotient => ofP (nth fun c => ((qm c).val : Fp)) | .seedCoin => ofP (nth ω)
  | .testBits => ofP (nth ![(bits r s).1.toNat, (bits r s).2.toNat]) | .tieMask => x.1 | .macKeys => x.2.1 | .tagTest => x.2.2 | _ => 0
def simKey (b : Bool × Bool) (Tz : Vec 6 Fp) (ω : Omega) (x : Vals × Vals × Vals) : OutputShares := fun
  | .testBits => ofP (nth ![b.1.toNat, b.2.toNat]) | .seedCoin => ofP (nth ω) | .quotient => ofP ((q : Fp)⁻¹ • nth Tz) | .tieMask => x.1
  | .macKeys => x.2.1 | .tagTest => x.2.2 | _ => 0
def simWide (D : Vec 5 ℤ) (Xi : Fin 21 → ℤ) : Vals := fun k => (if k < 1280 then -nth D k else nth Xi (k - 1280) : ℤ)
def keyVals (n : ℕ × ℕ) (u : Three) : Vals × Vals × Vals :=
  (cut (21, 1301) (nth (u 0)), cat (16, 32) 0 (cut (2952, 1296) (nth (u 1))), testMasks (cut n (nth (u 2))))
theorem mean_keyVals (F : Vals × Vals × Vals → ℝ≥0∞) : avg (unif (Fin 1301 → Twin)) (fun u =>
    avg (unif ((Fin 2968 → Twin) × (Fin 112 → Twin))) fun x => F (cut (21, 1301) (nth u),
      cat (16, 32) 0 (skip (16, 32) (cut (2968, 1328) (nth x.1))), testMasks (cut (56, 112) (nth x.2)))) =
    avg (unif Three) fun u => F (keyVals (56, 112) u) := by
  let f (x : (Fin 1301 → Twin) × (Fin 2968 → Twin) × (Fin 112 → Twin)) : Vals × Vals × Vals := (cut (21, 1301) (nth x.1),
    cat (16, 32) 0 (skip (16, 32) (cut (2968, 1328) (nth x.2.1))), testMasks (cut (56, 112) (nth x.2.2)))
  have sc (x : Vals) : skip (16, 32) (cut (2968, 1328) x) = cut (2952, 1296) (skip (16, 32) x) := skip_cut (16, 32) (2952, 1296) x
  refine (Up.mean_unif_prod fun x => F (f x)).symm.trans (mean_alike (fun x y => ?_) (fun x y => ?_) (fun x => ⟨![upTo 5912 (nth x.1),
    upTo 5912 (skip (16, 32) (nth x.2.1)), upTo 5912 (nth x.2.2)], ?_⟩) (fun u => ⟨(upTo 1301 (nth (u 0)),
    upTo 2968 (cat (16, 32) 0 (nth (u 1))), upTo 112 (nth (u 2))), ?_⟩) F)
  · simp only [f, Prod.fst_add, Prod.snd_add, nth_plus, cut_plus, skip_plus, cat_plus, testMasks_add, Prod.mk_add_mk]
  · simp only [keyVals, Pi.add_apply, nth_plus, cut_plus, cat_plus, testMasks_add, Prod.mk_add_mk]
  · simp only [f, keyVals, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide), sc]
  · simp only [f, keyVals]
    rw [cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide), sc, skip_cat]
theorem ideal_make (ht : a.transcript.task = .keygen ρ) {law} (F : OutputShares → ℝ≥0∞) :
    avg (w.idealOn law a κ) (fun aim => F (a.transcript.task.untagged (a.transcript.task.unguarded aim))) = avg keyLaw fun s => avg (unif Proof.Quotient) fun qm =>
      avg (unif Omega) fun ω => avg (unif Three) fun u => F (midKey (G.params ρ).row s qm ω (keyVals (56, 112) u)) := by
  unfold World.idealOn; rw [ht]
  simp only [Up.mean_bind', Up.mean_pure']
  refine congrArg _ (funext fun s => congrArg _ (funext fun qm => congrArg _ (funext fun ω => ?_)))
  refine Eq.trans ?_ (mean_keyVals fun x => F (midKey (G.params ρ).row s qm ω x))
  refine congrArg _ (funext fun u => congrArg _ (funext fun x => congrArg F (funext fun y => ?_)))
  cases y <;> simp [Task.untagged, Task.unguarded, midKey] <;> rfl
theorem first_make (hG : G.Ok) (ok : a.transcript.task.Ok) (ht : a.transcript.task = .keygen ρ) (hl : l.length < G.maxKeys) (p)
    (F : (Party G → OutputShares) × List KeyState → ℝ≥0∞) : let rid := (a.transcript.reply 1).sid
    avg (onBox G g (firstCommit { w with committed := p } a κ) l) F = avg (unif (Table G × Three)) fun x =>
      avg keyLaw fun s => avg (each (5 * 256) fun _ => gauss sW) fun wm => avg (unif Omega) fun ω =>
      avg (each 21 fun _ => gauss sW) fun wb => avg (unif Proof.Quotient) fun qm =>
        F (w.added a κ (simKey (bits (G.params ρ).row s) (opened (g (.a (rhoOf ω))) s qm) ω (keyVals (64, 128) x.2)) x.1 +
          fun j => Pi.single .wideMask (if a.transcript.task.IsLeader j then simWide (s.1 - wm) (weigh (g (.tie rid ω)) s.1 + wb) else 0),
          l ++ [madeKey g (G.params ρ) rid s wm ω wb qm]) := by
  intro rid
  obtain ⟨h, hh⟩ := leads_exists hG ok
  have le (j) : a.transcript.task.IsLeader j ↔ j = h := ⟨fun c => leads_unique c hh, fun c => c ▸ hh⟩
  have add (aim π) : w.added a κ aim π = fun j => shiftTo a.transcript.task (w.secrets a κ) aim j +
      Pi.single .pad (padOver j (a.transcript.task.padSet j \ G.corrupt) (fun i => (π j i, π i j)) .online) := funext fun j => by
    have : j ∉ a.transcript.task.receivers := by rw [ht]; exact notMem_empty _
    rw [added_old this, Task.side_old this]; rfl
  unfold Task.IsLeader at hh
  unfold firstCommit
  simp only [hh, le, onBox_bind, onBox_sample, Up.mean_bind, Up.mean_map, add, keyVals, testMasks_cut]
  refine congrArg _ (funext fun x => ?_)
  simp only [ht, onBox_bind, onBox_key g l _ hl, Up.mean_bind, Up.mean_map, Option.getD_some, onBox_pure, Up.mean_pure]
  refine congrArg _ (funext fun s => (mean_move1 ..).trans (congrArg _ (funext fun wm => (mean_omega ..).trans ?_)))
  refine congrArg _ (funext fun ω => (mean_move2 ..).trans (congrArg _ (funext fun wb => (mean_opens ..).trans ?_)))
  rfl
end MoulinHelped.Adaptive.Up
