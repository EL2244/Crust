import Refine.MoulinMajorityFull.Proof.KeyShareGame
import Refine.MoulinMajorityFull.Proof.KeyShareWrite
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.LocalCode
import Rust.MoulinMajorityFull.Funs.Key
open _root_.Rust MoulinMajority
open moulin_majority_full moulin_majority_full.key_share
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP Classical Shared.Games
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem onHost_not_bare {l : Line} {is : Answer → Bool} {make : Host → Answer × Host}
    (hb : link.line.Line.bare l = false) : link.line.Line.bare (l.onHost is make).2 = false := by
  unfold link.line.Line.bare at hb ⊢
  unfold Line.onHost
  split
  · exact hb
  · split
    · split <;> simp_all
    · split <;> simp_all

def lacksOf : Option Answer → Bool
  | some (.lacks b) => b
  | _ => false
def createOf : Option Answer → Bool
  | some (.create b) => b
  | _ => false

omit X in
theorem lacks_eq {l : link.line.Line} {a : Std.Array U8 64#usize} (hb : link.line.Line.bare l = false)
    {q : Option Answer} {l₁ : link.line.Line} (h : Line.lacks l (fixed 64 a.val) = (q, l₁)) :
    link.line.Line.lacks l a = ok (lacksOf q, l₁) := by
  unfold link.line.Line.lacks
  rw [if_neg (by simp [hb]), h]
  rcases q with _ | (_ | _ | _ | _ | _ | _) <;> rfl

omit X in
theorem create_eq {l : link.line.Line} {a : Std.Array U8 64#usize} {x : Slice U8}
    (hb : link.line.Line.bare l = false) {q : Option Answer} {l₂ : link.line.Line}
    (h : Line.create l (fixed 64 a.val) (bytes x.val) = (q, l₂)) :
    link.line.Line.create l a x = ok (createOf q, l₂) := by
  unfold link.line.Line.create
  rw [if_neg (by simp [hb]), h]
  rcases q with _ | (_ | _ | _ | _ | _ | _) <;> rfl

theorem store_code {line l₁ : link.line.Line} {p : KeyShare} {rh : Std.Array U8 64#usize}
    (hh : Committee.hash p.committee = ok rh) (hb : link.line.Line.bare line = false) {q : Option Answer}
    (hl : Line.lacks line (fixed 64 rh.val) = (q, l₁)) :
    moulin_majority_full.key.store line p = if lacksOf q then moulin_majority_full.key.write l₁ rh p else ok (.Err (.Failed .FreeName), l₁) := by
  unfold moulin_majority_full.key.store
  rw [hh, bind_tc_ok, lacks_eq hb hl, bind_tc_ok]
  cases lacksOf q <;> simp [moulin_majority_full.check, holds, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem write_code {l l₂ : link.line.Line} {p : KeyShare} {rh : Std.Array U8 64#usize}
    {y : alloc.vec.Vec U8} (hw : p.write = ok y)
    (hsame : link.same (alloc.vec.Vec.deref y) (alloc.vec.Vec.deref y) = ok true)
    (hb : link.line.Line.bare l = false) {q : Option Answer}
    (hc : Line.create l (fixed 64 rh.val) (bytes y.val) = (q, l₂)) :
    moulin_majority_full.key.write l rh p = if createOf q then ok (.Ok (), l₂) else ok (.Err .Disk, l₂) := by
  have hc' : Line.create l (fixed 64 rh.val) (bytes (alloc.vec.Vec.deref y).val) = (q, l₂) := by
    simpa [alloc.vec.Vec.deref] using hc
  unfold moulin_majority_full.key.write
  simp only [hw, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref, core.hint.black_box, hsame,
    guard.hold, guard.clear, hash.unspent, if_true, core.result.Result.Insts.CoreOpsTry.branch]
  rw [create_eq hb hc', bind_tc_ok]
  rfl

theorem store_meets_of {d : Duty G} {key : KeyInfo} {share : Vals} {H : Here G} (line : Line)
    (p : KeyShare) (rh : Std.Array U8 64#usize) (y : alloc.vec.Vec U8)
    (hh : Committee.hash p.committee = ok rh) (hw : p.write = ok y)
    (hrh : bytes rh.val = (storedAt X.toTables d key share H).rh) (hy : bytes y.val = (storedAt X.toTables d key share H).keyShare)
    (hb : link.line.Line.bare line = false) :
    Meets X.toTables (fun l => l) endKind (moulin_majority_full.key.store line p) ((store d key share).run H) line
      (fun t _ _ => t = .Ok ()) := by
  intro _
  rw [store_exec]
  dsimp only
  have fx : fixed 64 rh.val = fix 64 (storedAt X.toTables d key share H).rh := by rw [fixed, hrh]
  generalize storedAt X.toTables d key share H = s at fx hy ⊢
  have hsame : link.same (alloc.vec.Vec.deref y) (alloc.vec.Vec.deref y) = ok true := by
    obtain ⟨r, e, hr⟩ := spec_imp_exists (link.same_spec (alloc.vec.Vec.deref y) (alloc.vec.Vec.deref y))
    simp at hr; rw [e, hr]
  rcases hl : line.lacks (fix 64 s.rh) with ⟨q, l₁⟩
  rw [store_code hh hb (by rw [fx]; exact hl)]
  rcases q with _ | (_ | _ | (_ | _) | _ | _ | _) <;> dsimp only
  case some.lacks.true =>
    have hb₁ : link.line.Line.bare l₁ = false := by
      have e := congrArg Prod.snd hl
      simp only [Line.lacks] at e
      rw [← e]; exact onHost_not_bare hb
    rcases hc : l₁.create (fix 64 s.rh) s.keyShare with ⟨q, l₂⟩
    rw [write_code hw hsame hb₁ (by rw [fx, hy]; exact hc)]
    rcases q with _ | (_ | _ | _ | (_ | _) | _ | _) <;> dsimp only
    all_goals first | exact ⟨_, _, rfl, rfl, rfl⟩ | exact ⟨_, _, rfl, rfl, .disk, rfl⟩ | exact fun _ => ⟨_, _, rfl, rfl, .disk, rfl⟩
  all_goals first | exact ⟨_, _, rfl, rfl, rfl⟩ | exact ⟨_, _, rfl, rfl, .disk, rfl⟩ | exact fun _ => ⟨_, _, rfl, rfl, .disk, rfl⟩

theorem store_meets (ok : G.Ok) (close : Gapless G) {d : Duty G} {key : KeyInfo} {H : Here G} {p : KeyShare}
    {r : Saved} (hp : KeyShareIs X.toTables p r) (fits : r.Fits) (hat : r.At H.l.party H.keys) (called : r.called = H.l.digest)
    (roster : r.committee = d.committee) (point : r.party = d.point) (rho : r.rho = key.rho) (T : r.t = key.t)
    (origin : r.origin = d.origin) (line : Line) (hb : link.line.Line.bare line = false) :
    Meets X.toTables (fun l => l) endKind (moulin_majority_full.key.store line p) ((store d key r.share).run H) line
      (fun t _ _ => t = .Ok ()) := by
  have e := storedAt_saved (X := X.toTables) ok close fits hat called roster point rho T origin
  obtain ⟨rh, hh, hrh⟩ := spec_imp_exists (committee_hash_spec p.committee)
  obtain ⟨y, hw, hy⟩ := spec_imp_exists (keyShare_write_spec hp fits)
  exact store_meets_of line p rh y hh hw (by rw [e]; exact hrh.trans (by rw [hp.committee])) (by rw [e]; exact hy) hb

omit X in
theorem allM_zip_self (l : List U8) :
    List.allM (fun x : U8 × U8 => Result.ok (decide (x.1.val = x.2.val))) (l.zip l) = Result.ok true := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
omit X in
theorem array_eq_self (a : Std.Array U8 64#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = ok true := by
  simp only [core.array.equality.PartialEqArray.eq, if_true]
  simpa [core.cmp.PartialEqU8, liftFun2, core.cmp.impls.PartialEqU8.ne] using allM_zip_self a.val

theorem degree_holds_spec (roster : Committee) (named : Std.Array U8 64#usize) (degree : Usize)
    (hf : CommitteeFits (bytes roster.val)) (hn : bytes named.val = X.hashed "cohort" [bytes roster.val])
    (hd : degree.val = (committeeThreshold (bytes roster.val) - 1) / 2) :
    moulin_majority_full.key.degree_holds (roster, named) degree ⦃ _ => True ⦄ := by
  unfold moulin_majority_full.key.degree_holds
  step with committee_hash_spec as ⟨h1, hh1⟩
  have eq : h1 = named := Std.Array.ext h1 named (bytes_injective (hh1.trans hn.symm))
  subst eq
  rw [array_eq_self, bind_tc_ok, if_pos rfl]
  step with committee_f_spec hf as ⟨i, hi⟩
  have : i = degree := by scalar_tac
  simp [this, guard.hold]

end Refine.MoulinMajorityFull
