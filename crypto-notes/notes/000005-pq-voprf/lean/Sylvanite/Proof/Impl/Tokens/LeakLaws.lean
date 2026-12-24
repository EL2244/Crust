import Sylvanite.Proof.Impl.Tokens.Matches
import Sylvanite.Spec.Leak.Protocol
import Sylvanite.Spec.Lemmas.Eqns.Spec.Leak.Protocol
/-! `Laws` and `Matches` for the parties that show what the code declassifies. -/
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok Final Final.Scheme Final.Strings Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {k : Kind} {L}

theorem leak_laws (p : Laws T.S₁ (2 ^ 31)) : Laws (scheme T.W (Leak.parties L T.W) T.Good T.β) (2 ^ 31) := by
  have fin O st resp l ys st' (h : May O ((scheme T.W (Leak.parties L T.W) T.Good T.β).finalize st resp) ((l, ys), st')) :
      st' = none ∧ (st = none → ys = none) ∧ ∀ y, ys = some y → y.length = P.nMain ∧ ∀ z ∈ y, z.length = num(digestBytes) := by
    have h := T.may_lower O (c := (typed T.W (Leak.parties L T.W) T.Good).finalize st resp) h
    rcases st with _ | st
    · cases may_pure h; exact ⟨rfl, fun _ => rfl, nofun⟩
    · obtain ⟨o, -, e⟩ := may_map h
      cases e
      refine ⟨rfl, nofun, fun y e => ?_⟩
      obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨List.length_ofFn, fun z hz => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hz; exact encD_len _⟩
  refine ⟨p.fn, fun O _ _ _ _ _ _ _ _ y _ m => ((fin O _ _ _ _ _ m).2.2 y rfl).1, fun O _ _ o _ m _ o' _ m' => ?_,
    p.derive, fun O pk r l ck h => ?_, fun O sh r l ck h => ?_,
    fun O _ _ _ y _ m => ((fin O _ _ _ _ _ m).2.2 y rfl).2, fun sk t x y => Det.subst (det_liftR ?_) (det_read _), p.cheap⟩
  · exact (fin O _ _ o'.1 o'.2 _ m').2.1 (fin O _ _ o.1 o.2 _ m).1
  · obtain ⟨o, -, e⟩ := may_map (T.may_lower O (c := (typed T.W (Leak.parties L T.W) T.Good).validate pk (some r)) h)
    exact (of_decide_eq_true (Option.filter_eq_some_iff.1 (Prod.mk.inj e).2).2).symm
  · obtain ⟨o, -, e⟩ := may_map (T.may_lower O (c := (typed T.W (Leak.parties L T.W) T.Good).stored sh r) h)
    exact (of_decide_eq_true (Option.filter_eq_some_iff.1 (Prod.mk.inj e).2).2).symm
  · change (Leak.verify T.W sk.1 t x y).Det
    unfold Leak.verify
    split
    · refine Det.bind (det_zlift (.ask _)) fun _ => ?_
      split
      exacts [Det.bind (T.det_wPrf ..) fun _ => .pure _, .pure _]
    · exact .pure _

theorem leak_matches (m : Matches k T.S₁) (s : Leak.SameResults (Leak.parties L T.W) (attempts T.W)) :
    Matches k (scheme T.W (Leak.parties L T.W) T.Good T.β) :=
  ⟨m.kind, m.outputs, m.entry, fun O sk t r l y h => by
    have e : Prod.snd <$> (scheme T.W (Leak.parties L T.W) T.Good T.β).blindEval sk t r =
        Prod.snd <$> T.S₁.blindEval sk t r := by
      have := congrArg (fun c => (liftR c : Comp (TQ C N) (TR C N) _).subst T.β.lower) (s.blindEval sk.1 t r)
      simp only [liftR, subst_map] at this
      exact this
    have : May O (Prod.snd <$> T.S₁.blindEval sk t r) (some y) := by
      rw [← e, May, eval_map]; exact (PMF.mem_support_map_iff ..).2 ⟨_, h, rfl⟩
    obtain ⟨⟨l', _⟩, u, rfl⟩ := may_map this
    exact m.response O _ _ _ _ _ u⟩

end Sylvanite.Impl.Tok
