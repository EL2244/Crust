import NilasRoot.Proof.Flurry
import NilasRoot.Witness.Nilas
import Flurry.Witness.At
import Common.Tools.Ring
import Common.Tools.Norm
import Common.Tools.Encoding
set_option maxRecDepth 4000
/-! # Flurry under a root: controls

With an identity scheme that accepts every vouch, a certificate on the game's list and one signature under a key of the
adversary's own are counted as a forgery, so the leaf can be won. Before a list is fixed the same output is not counted,
which is the limit that the header of `NilasRoot.Statement.Flurry` states. -/
noncomputable section
namespace NilasRoot.FlurryLeaf.Toy
open Classical Function Finset Common Flurry Flurry.Setup Flurry.Strong NilasRoot.Toy NilasRoot.FlurryLeaf
abbrev one (piece : PMF Pair) (row : ℕ → Row) : Setting := ⟨1, 1, 0, 0, ∅, 0, 0, piece, row⟩
abbrev noKem : Kem Bytes (fun _ => Out) PairKey := ⟨Unit, Unit, Unit, pure ((), ()), fun _ => pure ((), 0), fun _ _ => pure 0⟩
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}
variable {piece : PMF Pair} {row : ℕ → Row} (S : Strings (one piece row) noKem)
def h0 : Bytes := List.replicate 64 0
def own (a : Rho × Mat) : PK := ⟨a.1, a.2, 0⟩
def cert (a : Rho × Mat) : Vouched (one piece row) lax := ⟨h0, fun _ => (), ⟨univ, 0, (own a).encode, []⟩, univ, fun _ => ()⟩
def sigOf (o : Out) : Sig := ⟨take 48 o, 0, fun _ => false⟩
def w0 : Vec 6 (ZMod 16) := fun _ => useHint false 0
/-- Signs under the key with t1 = 0, after fixing the list or not. -/
def plays (fix : Bool) : (leaf lax 1 S).Adversary (Vouched (one piece row) lax × Signed 1) := fun i =>
  let rest : Prog _ (Two (sharedH.sum (labels (one piece row))).V (leaf lax 1 S).R) _ :=
    .ask (.inl (.inl (own i.1).encode)) fun tr => .ask (.inl (.inl (take 64 tr ++ []))) fun mu =>
      .ask (.inl (.inl (take 64 mu ++ w1Encode w0))) fun o => .ret (cert i.1, ⟨own i.1, [], 1, le_rfl, fun _ => sigOf o⟩)
  if fix then .ask (.inr ⟨.list h0 (fun _ => ()) fun _ => (), nofun⟩) fun _ => rest else rest
theorem check_cert (a) : testVouches S (cert a) = pure (some ⟨h0, (own a).encode, [], by simp [h0], PK.length_encode _⟩) := by
  unfold testVouches
  rw [dif_pos ⟨⟨by simp [cert, h0], PK.length_encode _⟩, subset_rfl, by simp [cert]⟩]
  simp [cert, each, onH, Ladder.bind_def, Ladder.pure_def, Prog.bind, Prog.via]
theorem signed_ok (g : (z : (sharedH.sum (labels (one piece row))).Z) → (sharedH.sum (labels (one piece row))).V z) (a f) (e : f.pk = (own a).encode) :
    Wit.At g (fun x => x) (testSigned (G := one piece row) a f ⟨own a, [], 1, le_rfl, fun _ =>
      sigOf (g (.inl (take 64 (g (.inl (take 64 (g (.inl (own a).encode)) ++ []))) ++ w1Encode w0)))⟩) := by
  have z (c) : (fun i => useHint false (((own a).A.app 0 - scale c fun i => (((own a).t1 i).val * 2 ^ 13 : Fq)) i)) = w0 := by
    have : (fun i => (((own a).t1 i).val * 2 ^ 13 : Fq)) = 0 := by funext i; simp [own]
    rw [this]; funext i; simp [w0, Common.app_zero, Common.scale_zero]
  refine ⟨fun i => ?_, fun i j _ => Subsingleton.elim i j, e, fun _ => rfl⟩
  obtain rfl : i = 0 := Subsingleton.elim ..
  refine ⟨by simp [sigOf, size, centred], ?_⟩
  show take 48 _ = take 48 (g (.inl (_ ++ w1Encode (fun i => useHint false _))))
  exact congrArg (fun v => take 48 (g (.inl (_ ++ w1Encode v)))) (z _).symm
attribute [local irreducible] PK.encode take w1Encode testVouches testSigned h0 w0 sigOf
theorem pr_one' {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, Wit.At g (fun a => a) p) :
    (Env.random ν).Pr p = 1 := by
  rw [pr_of, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff]
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨PMF.support_nonempty _, fun a ha => ?_⟩
  exact eq_true (Wit.at_all (fun g _ => h g) a ha)
theorem pr_zero' {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : ∀ g, Wit.At g Not p) :
    (Env.random ν).Pr p = 0 := by
  rw [pr_of, (PMF.apply_eq_zero_iff _ _).2 fun ha => Wit.at_all (fun g _ => h g) True ha trivial]; rfl
theorem none_complete (r m) : complete (G := one piece row) .empty r m = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ct h => ?_
  obtain ⟨i, hi⟩ := h.2.1
  have x := h.2.2 i hi
  simp [Mem.empty] at x
def outAt (g : (z : (sharedH.sum (labels (one piece row))).Z) → (sharedH.sum (labels (one piece row))).V z) (a : Rho × Mat) : Signed 1 :=
  ⟨own a, [], 1, le_rfl, fun _ => sigOf (g (.inl (take 64 (g (.inl (take 64 (g (.inl (own a).encode)) ++ []))) ++ w1Encode w0)))⟩
/-- Limit: with no list fixed, approver and verifier accept with chance 1, and nothing is counted. -/
theorem unlisted : (leaf lax 1 S).adv (fun f s => do
      (← (leaf lax 1 S).check f.1).elim (pure False) fun x => (leaf lax 1 S).passes x f.2 s) (plays S false) = 1 ∧
    (leaf lax 1 S).forge (plays S false) = 0 := by
  refine ⟨pr_one' _ fun g o a => ?_, pr_zero' _ fun g o a => ?_⟩
  · show Wit.At g _ (testVouches S (cert a) >>= fun x => Option.elim x (pure False) fun f => testSigned a f (outAt g a))
    rw [check_cert]
    exact signed_ok g a _ rfl
  · show Wit.At g _ (testVouches S (cert a) >>= fun x => Option.elim x (pure False) fun f =>
      testSigned a f (outAt g a) >>= fun ok => pure (ok ∧ none = some h0 ∧ _))
    rw [check_cert]
    show Wit.At g _ (testSigned a _ (outAt g a) >>= _)
    exact (Wit.at_bind ..).2 ((signed_ok g a _ rfl).mono fun _ _ y => by have := y.2.1; simp at this)
/-- Control: with the list fixed the same output is counted, so the leaf's advantage is 1. -/
theorem listed : (leaf lax 1 S).forge (plays S true) = 1 := by
  refine pr_one' _ fun g o a => ?_
  have e : ∀ d : Setup.Desk (one piece row) lax noKem, d.h = none → d.signed = [] → ∀ ek ow, ∃ r sent,
      (host S False ek ow (.list h0 (fun _ => ()) fun _ => ())).run d =
        pure (some r, { d with h := some h0, vk := fun _ => (), sent := sent }) := by
    intro d a b ek ow
    show ∃ r sent, ((test (d.h = none ∧ ∀ x ∈ d.signed, ¬ S.Reserved h0 x.2) >>= _ : Act _ _ _).run d) = _
    rw [test, if_pos ⟨a, by simp [b]⟩]
    simp only [each, lt_self_iff_false, and_false, if_false]
    exact ⟨_, _, rfl⟩
  obtain ⟨r, sent, e⟩ := e ⟨none, fun _ => (), fun _ _ => none, ∅, [], []⟩ rfl rfl (fun _ => ()) o
  show Wit.At g _ (Prog.bind (Prog.bind (Prog.bind (Prog.serve _ ((host (I := lax) S False (fun _ => ()) o (.list h0 (fun _ => ()) fun _ => ())).run ⟨none, fun _ => (), fun _ _ => none, ∅, [], []⟩) _) _) _) _)
  rw [e]
  show Wit.At g _ (testVouches S (cert a) >>= fun x => Option.elim x (pure False) fun f =>
      testSigned a f (outAt g a) >>= fun ok => pure (ok ∧ some h0 = some h0 ∧ (∀ j ∈ univ, (fun _ => () : Party (one piece row) → Unit) j = () ) ∧ (complete (G := one piece row) .empty (cert (piece := piece) (row := row) a).r []).encard < (1 : ℕ)))
  rw [check_cert]
  show Wit.At g _ (testSigned a _ (outAt g a) >>= _)
  refine (Wit.at_bind ..).2 ((signed_ok g a _ rfl).mono fun _ y => ⟨y, rfl, fun _ _ => rfl, ?_⟩)
  rw [none_complete]; simp
/-- Control: a certificate string of Nilas is a free string in Flurry's join, so a root that certifies both kinds of
keys is within each claim, and the two kinds cannot be read as one another. -/
theorem apart (S : Strings G K) (Z₀ root holds) (f : NilasRoot.Fields) :
    (join I w S Z₀ root holds).free (formatted certContext f.bytes) := by
  rintro ⟨t, ht⟩
  have h1 := congrArg (fun l : Bytes => l[1]?) ht
  simp only [formatted, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
  have e1 : flurryContext.length = 17 := by
    have : ("nilas-root/flurry".toList).length = 17 := by decide
    exact (List.length_map _).trans this
  have e2 : certContext.length = 22 := by
    have : ("nilas-root/certificate".toList).length = 22 := by decide
    exact (List.length_map _).trans this
  rw [e1, e2] at h1
  exact absurd h1 (by decide)
end NilasRoot.FlurryLeaf.Toy

