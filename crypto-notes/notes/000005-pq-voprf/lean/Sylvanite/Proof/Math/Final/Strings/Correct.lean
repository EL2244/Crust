import Sylvanite.Proof.Math.Final.Strings.Basic
import Sylvanite.Proof.Math.Final.ClientVerif
import Sylvanite.Proof.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.PlayedExact
import Sylvanite.Proof.Math.Live.EndFinal
import Sylvanite.Proof.Math.Final.LawsSim
/-! Sylvanite is correct under every hash function. -/
open Function
namespace Sylvanite.Final
open Suite Seeding Bridge Consts _root_.Sylvanite.Comp
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N}

theorem Setting.det_blindN (T : Setting C N) (ck t xs rnd) : ((C.seeding N).blindN ck t xs rnd).Det := by
  refine Det.bind (Det.bind ?_ fun _ => Det.bind (det_forFin fun _ => ?_) fun _ =>
    det_forFin fun _ => ?_) fun ts => det_zlift ((det_hash _).bind fun r => ?_)
  · exact .ask _
  · exact .ask _
  · exact .ask _
  split
  · refine (det_forFin fun _ => (det_hash _).map _).bind fun x => ?_
    split_ifs
    · exact .pure _
    refine det_liftCl ?_
    generalize List.ofFn ts = l
    induction l with
    | nil => exact .pure _
    | cons a l ih =>
      refine Det.bind ?_ fun | some _ => .pure _ | none => ih.map _
      unfold Seeding.blindAttempt
      dsimp only
      split
      · split
        · refine (T.detCl ..).bind fun o => ?_
          cases o
          · exact .pure _
          · dsimp only; split_ifs <;> exact .pure _
        · exact .pure _
      · exact .pure _
  · exact .pure _

theorem typed_correctAt (u : T.Uncut) {H : ∀ q, TR C N q} {seed a k}
    (hk : ((C.seeding N).keyGen seed).val (zf H) = some (some (a, k))) (b) :
    (typed T.W (attempts T.W) T.Good).CorrectAt H (k, b) ⟨k.kid, k.full⟩ := by
  intro t xs l req st hb
  obtain ⟨rnd, -, hb⟩ := may_bind hb
  obtain ⟨⟨n, o⟩, ho, e⟩ := may_map hb
  replace ho := may_liftR ho
  simp only [attempts, wBlind] at ho
  split at ho
  swap; · cases may_pure ho; cases e
  rename_i tag ins ht hx
  obtain ⟨⟨_, _ | ⟨r, s⟩⟩, h, e'⟩ := may_map ho <;> cases e' <;> cases e
  obtain rfl := partialInv_some hx
  refine ⟨List.length_ofFn, fun val hval o ho => ?_⟩
  have hv : ∀ i, ∃ y, ((C.seeding N).lift ((C.suite N).direct k tag (ins i))).val (zf H) = some (some y) ∧
      val (T.W.input (ins i)) = encD y := fun i => by
    obtain ⟨l, e⟩ := hval _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    have e' := Setting.evaluate_snd T.plain_attempts (H := H) (k, b) t (T.W.input (ins i))
    rw [e, PMF.pure_map] at e'
    simp only [wPrf, ht, partialInv_left T.W_ok.input] at e'
    obtain ⟨y, hy⟩ := (det_zlift (Z := C.seeding N) (det_prf k.kid k.coins.k tag (ins i))).eval_pure (zf H)
    erw [hy, PMF.pure_map] at e'
    obtain ⟨y, rfl, e⟩ := Option.map_eq_some_iff.1 (eq_of_pure e').symm
    exact ⟨y, (det_zlift (det_prf ..)).val_of_eval hy, e.symm⟩
  obtain ⟨v, e⟩ := (T.det_blindN ⟨k.kid, k.full⟩ tag ins rnd).eval_pure (zf H)
  obtain rfl := may_eq h e
  obtain ⟨resp, out, h₁, h₂, h₃⟩ := Seeding.correct T.supported T.noWrap T.bounded T.completeCl
    T.costCl.det hk (tag := tag) (inputs := ins) (rnd := rnd) (req := r) (st := s)
    (by unfold Seeding.blind; rw [val_map, (T.det_blindN ..).val_of_eval e]; rfl)
    fun i => by obtain ⟨y, e, -⟩ := hv i; simp [e]
  have g₁ : Gives H ((typed T.W (attempts T.W) T.Good).blindEval (k, b) t (T.W.req r))
      (0, some (T.W.resp resp)) := by
    simp only [Gives, typed, attempts, eval_zf, eval_map, u.req _ _ _ _ _ _ _ _ h, wEvaluate, ht,
      partialInv_left T.req_inj, eval_of_val h₁, PMF.pure_map, Option.map_some]
  obtain rfl := may_eq ho g₁
  refine ⟨_, rfl, fun o' ho' => ?_⟩
  have g₂ : Gives H ((typed T.W (attempts T.W) T.Good).finalize (some s) (T.W.resp resp))
      ((0, some (List.ofFn fun i => encD (out i))), none) := by
    simp only [Gives, typed, attempts, eval_zf, eval_map, wFinalize, partialInv_left T.resp_inj,
      eval_of_val h₂, PMF.pure_map, Option.map_some]
  obtain rfl := may_eq ho' g₂
  simp only [Codec.inputs, List.map_ofFn, Option.some.injEq]
  refine congrArg List.ofFn (funext fun i => ?_)
  obtain ⟨y, e₁, e₂⟩ := hv i
  cases (h₃ i).symm.trans e₁
  exact e₂.symm

variable (O : Bytes → Block)

/-- Sylvanite is correct under every hash function, for every generated key. -/
theorem scheme_correctAt (u : T.Uncut) {s l sk pk}
    (h : May O ((scheme T.W (attempts T.W) T.Good T.β).keyGen s) (l, some (sk, pk))) :
    (scheme T.W (attempts T.W) T.Good T.β).CorrectAt O sk ⟨sk.1.kid, sk.1.full⟩ := by
  simp only [scheme, Scheme.lower, May, T.eval_subst_lower O] at h
  obtain ⟨_, _, hk, -⟩ := Setting.of_keyGen T.plain_attempts h
  simp only [Scheme.CorrectAt, scheme, Scheme.lower, May, Gives, T.eval_subst_lower O]
  exact typed_correctAt u hk sk.2

end Sylvanite.Final
