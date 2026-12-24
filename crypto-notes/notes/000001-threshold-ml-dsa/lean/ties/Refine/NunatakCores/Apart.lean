import Refine.NunatakCores.Statement.Sign
/-! # No two pads of signing read one stream

The inputs of pads and of the digests of views fix what they name, and each message reads its pads under the name and number of its step. -/
noncomputable section
namespace Refine.NunatakCores.Apart
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine
open Common (Bytes)

/-- The batch, the attempt and the digest of the message, then the common part of each reply. -/
inductive Trail | start (g : Bytes) (k : ℕ) (h : Bytes) | reply (t : Trail) (b : Bytes)
def Trail.d : Trail → Bytes
  | start g k h => first g k h
  | reply t b => next t.d b
/-- All calls of the oracle that give d. -/
def Trail.queries : Trail → List (String × Bytes)
  | start g k h => [("nunatak-cores/view", g ++ le 1 k ++ h)]
  | reply t b => ("nunatak-cores/reply", t.d ++ b) :: t.queries
def Trail.Formed : Trail → Prop
  | start g k _ => g.length = 64 ∧ k < 256
  | reply t _ => t.Formed
def padInput (P : Pads) (i l : ℕ) : Bytes := P.kid ++ P.d ++ le 1 i ++ le 1 (min P.j l) ++ le 1 (max P.j l)
/-- The input of a pad fixes kid, d, the number and the pair, and d fixes its trail unless two of the calls that give it collide. -/
def Inputs : Prop :=
  (∀ (P : Pads) label i l, P.tape label i l = prf P.layer[l]! label (padInput P i l)) ∧
  (∀ (P P' : Pads) i i' l l', P.kid.length = 64 → P'.kid.length = 64 → P.d.length = 64 → P'.d.length = 64 → i < 256 → i' < 256 →
    max P.j l < 256 → max P'.j l' < 256 → padInput P i l = padInput P' i' l' →
    P.kid = P'.kid ∧ P.d = P'.d ∧ i = i' ∧ min P.j l = min P'.j l' ∧ max P.j l = max P'.j l') ∧
  ∀ t t' : Trail, t.Formed → t'.Formed → t.d = t'.d → t = t' ∨ ∃ x ∈ t.queries, ∃ y ∈ t'.queries, x ≠ y ∧ digest x.1 x.2 = digest y.1 y.2
/-- Step `i` reads its pads under `stepName n i` and the number `i`, and tags under a name of their own. -/
def Names : Prop := ∀ (sh : key.Share) layer S d, let n := sh.group.profile.stages.val; let P := padsOf sh layer S d
  (∀ a, ∃ x, topMessage sh layer S d a = P.bits (stepName n 0) 0 768 x) ∧
  (∀ i c x, 1 ≤ i → i ≤ n → ∃ y, blockMessage sh layer S d i c x = P.residues (stepName n i) i y) ∧
  (∀ c a x b, nonceMessage sh layer S d c a x = some b → ∃ y z, P.residues (stepName n (n + 1)) (n + 1) y = some z ∧ z <+: b.1) ∧
  (∀ a u, (∃ w y, releaseMessage sh layer S d a u = some (P.values (stepName n (n + 2)) (n + 2) w y)) ∨
    ∃ y, releaseMessage sh layer S d a u = P.residues (stepName n (n + 2)) (n + 2) y) ∧
  ∀ i, stepName n i ≠ "nunatak-cores/tag"

theorem le_one {a b : ℕ} (ha : a < 256) (hb : b < 256) (h : le 1 a = le 1 b) : a = b := by
  simpa only [number_le, pow_one, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using congrArg number h
theorem fixed (t : Trail) : ∀ t' : Trail, t.Formed → t'.Formed → t.d = t'.d →
    t = t' ∨ ∃ x ∈ t.queries, ∃ y ∈ t'.queries, x ≠ y ∧ digest x.1 x.2 = digest y.1 y.2 := by
  have len (t : Trail) : t.d.length = 64 := by cases t <;> simp [Trail.d, first, next, digest, Mldsa.read]
  induction t with
  | start g k h =>
    rintro (⟨g', k', h'⟩ | _) f f' e
    · refine (Classical.em _).imp (fun q : g ++ le 1 k ++ h = g' ++ le 1 k' ++ h' => ?_) fun n => ⟨_, .head _, _, .head _, by simpa using n, e⟩
      obtain ⟨z, rfl⟩ := List.append_inj q (by simp [f.1, f'.1])
      obtain ⟨rfl, y⟩ := List.append_inj z (f.1.trans f'.1.symm)
      rw [le_one f.2 f'.2 y]
    · exact .inr ⟨_, .head _, _, .head _, by simp, e⟩
  | reply t b ih =>
    rintro (_ | ⟨t', b'⟩) f f' e
    · exact .inr ⟨_, .head _, _, .head _, by simp, e⟩
    · by_cases q : t.d ++ b = t'.d ++ b'
      · obtain ⟨z, rfl⟩ := List.append_inj q ((len _).trans (len _).symm)
        exact (ih t' f f' z).imp (congrArg (Trail.reply · b)) fun ⟨x, hx, y, hy, c⟩ => ⟨x, .tail _ hx, y, .tail _ hy, c⟩
      · exact .inr ⟨_, .head _, _, .head _, by simpa using q, e⟩
theorem apart : Inputs ∧ Names := by
  have len (a : ℕ) : (le 1 a).length = 1 := by simp
  refine ⟨⟨fun _ _ _ _ => rfl, fun P P' i i' l l' a b c d e f g h z => ?_, fixed⟩, fun sh layer S d => ⟨fun _ => ⟨_, rfl⟩, fun i c x a b => ?_,
    fun c a x b z => ?_, fun a u => ?_, fun i => ?_⟩⟩
  · obtain ⟨z, z5⟩ := List.append_inj' z ((len _).trans (len _).symm)
    obtain ⟨z, z4⟩ := List.append_inj' z ((len _).trans (len _).symm)
    obtain ⟨z, z3⟩ := List.append_inj' z ((len _).trans (len _).symm)
    obtain ⟨z1, z2⟩ := List.append_inj z (a.trans b.symm)
    exact ⟨z1, z2, le_one e f z3, le_one (by omega) (by omega) z4, le_one g h z5⟩
  · exact ⟨_, by rw [stepName, if_neg (by omega), if_pos b]; rfl⟩
  · obtain ⟨y, hy, z⟩ := Option.bind_eq_some_iff.1 z
    obtain ⟨t, -, z⟩ := Option.bind_eq_some_iff.1 z
    cases z
    exact ⟨_, y, by rw [stepName, if_neg (by omega), if_neg (by omega), if_pos rfl]; exact hy, List.prefix_append ..⟩
  · rw [stepName, if_neg (by omega), if_neg (by omega), if_neg (by omega), releaseMessage]
    split
    exacts [.inl ⟨_, _, rfl⟩, .inr ⟨_, rfl⟩]
  · unfold stepName; split_ifs <;> decide
end Refine.NunatakCores.Apart
