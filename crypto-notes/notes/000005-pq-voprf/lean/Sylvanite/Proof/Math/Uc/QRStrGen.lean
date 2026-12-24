import Sylvanite.Proof.Math.Uc.QRunsDefs
import Sylvanite.Proof.Math.Uc.QMixCost
import Sylvanite.Proof.Math.Uc.QCost
import Sylvanite.Proof.Math.Uc.QRealEnds
import Sylvanite.Proof.Math.Uc.QMixPeel
/-! The hash queries of the wrappers under a tariff. -/
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Comp
variable {X K α β : Type} {RX : X → Type} {t : Tariff X K} {s : Option K} {c : Comp X RX α} {n m : ℕ}

theorem Runs.add_cost {v w : X → ℕ} (hw : ∀ x, w x ≤ t.w x + v x) (h : Runs t s c n) (h' : c.Cost v m) :
    Runs { t with w := w } s c (n + m) := by
  induction h generalizing m with
  | pure s a n => exact .pure ..
  | sample s p f n _ ih => exact .sample _ _ _ _ fun b => ih b (h'.of_sample b)
  | enter s k c n l hx _ ih => exact .enter _ k _ (n + m) _ (by dsimp only; omega) (ih h')
  | hit x f k n hx _ ih =>
    exact .hit _ _ _ _ hx fun r => (ih r (h'.of_query.2 r)).mono (by omega)
  | idle s x f n hx _ ih => exact .idle _ _ _ _ hx fun r => (ih r (h'.of_query.2 r)).mono (by omega)
  | pay s x f n l hx _ ih =>
    have := h'.of_query.1
    have := hw x
    exact .pay _ _ _ (n + (m - v x)) _ (by dsimp only; omega) fun r => ih r (h'.of_query.2 r)

theorem runs_mapM {f : β → Comp X RX α} (h : ∀ b, Runs t none (f b) n) (l : List β) :
    Runs t none (l.mapM f) (l.length * n) := by
  induction l with
  | nil => exact .pure ..
  | cons b l ih =>
    rw [List.mapM_cons]
    exact ((h b).bind fun _ => ih.bind (m := 0) fun _ => .pure ..).mono (by simp [add_mul, add_comm])

theorem runs_take {f : β → Comp X RX α} (h : ∀ b, Runs t none (f b) n) (l : List β) (m : ℕ) :
    Runs t none ((l.take m).mapM f) (m * n) :=
  (runs_mapM h _).mono (Nat.mul_le_mul_right _ (List.length_take_le ..))
end Comp

namespace Final
open Model Quantum
open Sylvanite.Comp hiding pure
variable {Q K G G' σ α β Leak : Type} {R : Q → Type} {RG : G → Type} {RG' : G' → Type} {M : Model Q R}
  {t : Tariff Q K} {n m : ℕ}

/-- Hash queries under `t` and calls weighted by `w`. -/
abbrev Model.Pays (t : Tariff Q K) (w : G → ℕ) (A : M.Adv G RG α) (n : ℕ) : Prop := Runs (M.tariff t w) none A n

namespace Model.Pays
variable {w : G → ℕ} {w' : G' → ℕ}

theorem hon {c : Comp Q R α} (h : Runs t none c n) : Pays t w (alone (hon c) : M.Adv G RG α) n := by
  rw [Model.alone, Model.hon, subst_subst]
  refine Runs.subst (g := id) (s := none) le_rfl (fun x e => ?_) (fun x k e => ?_) (fun x => ?_) h <;>
    erw [subst_ask]
  exacts [.ask (.inl e), .ask (.inr ⟨nofun, e⟩), .ask _ le_rfl]

theorem call (q : G) (h : w q ≤ n) : Pays t w (call q : M.Adv G RG _) n := .ask _ h

theorem wrap {k : ∀ q, σ → M.Adv G' RG' (RG q × σ)} (hk : ∀ q s, Pays t w' (k q s) (w q))
    {A : M.Adv G RG α} (h : Pays t w A n) (s : σ) : Pays t w' (wrap k A s) n := by
  rw [wrap_eq]
  refine Runs.sim (t := M.tariff t w) (t' := M.tariff t w') (g := id) (s := none) (Nat.le_refl t.e) ?_ ?_ ?_ h s
  · rintro ((e | q) | q) u x <;> try exact x.elim
    exact .query _ _ (.inl (show t.idle q from x)) fun _ => .pure _
  · rintro ((e | q) | q) k u x <;> try cases x
    exact .query _ _ (.inr ⟨Option.some_ne_none k, show t.cls q = some k from x⟩) fun _ => .pure _
  · rintro ((e | q) | q) u
    exacts [.map (.ask _ le_rfl) _, .map (.ask _ le_rfl) _, hk q u]

theorem of {A : M.Adv G RG α} (h : Reads t A n) (h' : Calls A w m) : Pays t w A (n + m) :=
  Runs.add_cost (w := (M.tariff t w).w) (by rintro ((_ | _) | _) <;> simp [tariff]) h h'
end Model.Pays

theorem Model.Hashes.reads {A : M.Adv G RG α} (ht : ∀ q, t.w q ≤ 1) (h : Hashes A n) : Reads t A n :=
  .of_cost (Cost.mono_weight (by rintro ((_ | _) | _) <;> simp [tariff, ht]) h)

/-- `Scheme.Costs` under a tariff. -/
structure Scheme.Paces (S : Scheme Q R Leak) (X : S.ClientSim) (t : Tariff Q K)
    (cKey cLoad cBlind cEval cFin cVal : ℕ) : Prop where
  derive : ∀ m l, Runs t none (S.derive m l) 1
  keyGen : ∀ s, Runs t none (S.keyGen s) cKey
  upkeep : ∀ k, Runs t none (S.upkeep k) cKey
  validate : ∀ pk r, Runs t none (S.validate pk r) cLoad
  shorten : ∀ pk, Runs t none (S.shorten pk) cLoad
  stored : ∀ sh r, Runs t none (S.stored sh r) cLoad
  blind : ∀ k a xs, Runs t none (S.blind k a xs) cBlind
  start : ∀ k a l, Runs t none (X.start k a l) cBlind
  blindEval : ∀ k a r, Runs t none (S.blindEval k a r) cEval
  finalize : ∀ st r, Runs t none (S.finalize st r) cFin
  finish : ∀ st r, Runs t none (X.finish st r) cFin
  evaluate : ∀ k a x, Runs t none (S.evaluate k a x) cVal
  verify : ∀ k a x y, Runs t none (S.verify k a x y) cVal
  xfn : ∀ k d a x, Runs t none (X.fn k d a x) cVal
  fn : ∀ pk r a x, Runs t none (S.fn pk r a x) (cLoad + cVal)

variable {S : Scheme Q R Leak} {C : S.ClientSim} {cKey cLoad cBlind cEval cFin cVal : ℕ}

theorem Scheme.Paces.load (h : S.Paces C t cKey cLoad cBlind cEval cFin cVal) (lim l s) :
    Runs t none (S.clients lim (.load l) s) cLoad := by
  cases l <;> simp only [Scheme.clients]
  · exact (h.validate ..).bind (m := 0) fun _ => .pure ..
  · split_ifs
    exacts [(h.stored ..).bind (m := 0) fun _ => .pure .., .pure ..]

theorem runs_onKey {s : S.Servers} {i} {d : β} {c} (h : ∀ k pk, Runs t none (c k pk) n) :
    Runs t none (S.onKey s i d c) n := by
  unfold Scheme.onKey; split
  exacts [(h _ _).map _, .pure ..]

/-- The price of a call of the servers. -/
def srvPace (cKey cLoad cBlind cEval cFin cVal : ℕ) : Srv → ℕ
  | .key _ => cKey + 1 | .corrupt _ => 0 | .upkeep _ => cKey | .eval .. => cEval
  | .value .. | .check .. => cVal
  | .finish .. => cFin
  | _ => cLoad + cBlind + (cEval + cFin)

theorem Scheme.Paces.servers (h : S.Paces C t cKey cLoad cBlind cEval cFin cVal) (q s) :
    Runs t none (S.servers q s) (srvPace cKey cLoad cBlind cEval cFin cVal q) := by
  have rq : ∀ sk pk a xs, Runs t none (S.request sk pk a xs) (cLoad + cBlind) := fun _ _ _ _ =>
    (h.validate ..).bind fun ⟨_, o⟩ => by cases o; exacts [.pure .., (h.blind ..).map _]
  cases q <;> simp only [Scheme.servers, srvPace]
  case key src =>
    refine Runs.bind' (n := 1) (m := cKey) ?_ ?_ (by omega)
    · rcases src with _ | ⟨j, l⟩ <;> simp only [Scheme.newSeed]
      · exact (Runs.coin _).map _
      · split
        · exact .pure ..
        · exact (Runs.coin _ (n := 0)).bind' (m := 1)
            (fun _ => (h.derive _ _).bind (m := 0) fun _ => .pure ..) le_rfl
    · rintro ⟨_ | seed, s⟩
      exacts [.pure .., (h.keyGen _).bind (m := 0) fun _ => .pure ..]
  case corrupt => exact runs_onKey fun _ _ => .pure ..
  case upkeep => exact runs_onKey fun _ _ => (h.upkeep _).map _
  case eval => exact runs_onKey fun _ _ => (h.blindEval ..).map _
  case value => exact runs_onKey fun _ _ => (h.evaluate ..).map _
  case check => exact runs_onKey fun _ _ => (h.verify ..).map _
  case session i a xs b =>
    refine runs_onKey fun sk pk => Runs.map (c := S.session sk pk a xs) ?_ _
    refine (rq sk pk a xs).bind ?_
    rintro ⟨_, _ | ⟨req, st⟩⟩
    · exact .pure ..
    refine (h.blindEval ..).bind ?_
    rintro ⟨_, _ | resp⟩
    exacts [.pure .., (h.finalize ..).bind (m := 0) fun _ => .pure ..]
  case start => exact ((runs_onKey fun _ _ => rq ..).bind (m := 0) fun _ => .pure ..).mono (by omega)
  case finish => split; exacts [(h.finalize ..).map _, .pure ..]

namespace Uc

/-- The calls of an environment at the given prices. -/
theorem Bound.pays {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF h} (b : Bound Z qH u qU qE qV qL qS qF)
    (r : Reads t Z h) (k up e v l s f : ℕ) : Pays t (fun
      | .key _ => k | .upkeep _ => up | .eval .. => e | .value .. | .check .. => v
      | .cli (.load _) => l | .cli (.start ..) => s | .cli (.finish ..) => f | _ => 0) Z
      (h + (k * u + up * qU + e * qE + v * qV + l * qL + s * qS + f * qF)) := by
  refine .of r (Cost.mono_weight ?_ (((((((b.key.smul k).add (b.upkeep.smul up)).add (b.eval.smul e)).add
    (b.value.smul v)).add (b.load.smul l)).add (b.start.smul s)).add (b.finish.smul f)))
  rintro (q | ⟨_, h⟩ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) <;> simp [Cli.wLoad, Cli.wStart, Cli.wFinish]

theorem Bound.reads {Z : Env M (fun _ => False) Leak α} {qH u qU qE qV qL qS qF} (b : Bound Z qH u qU qE qV qL qS qF)
    (ht : ∀ q, t.w q ≤ 1) : Reads t Z qH :=
  .of_cost (b.hash.mono_weight (by rintro ((_ | _) | _) <;> simp [Model.tariff, ht]))

theorem reads_absorb {h : ∀ q, σ → Comp Q R (RG q × σ)} {w : G → ℕ} (hw : ∀ q s, Runs t none (h q s) (w q))
    {A : M.Adv (G ⊕ G') (SumR RG RG') α} (a : Pays t (Sum.elim w fun _ => 0) A n) (s : σ) :
    Reads t (absorb h A s) n :=
  Pays.wrap (by rintro (q | q) s; exacts [.hon (hw q s), (Pays.call _ le_rfl).map _]) a s

/-! ### The wrapper for keys of the adversary -/
section Inside
variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {N : Reg Q} {I : Inside S} {cL cS cF : ℕ}

structure Inside.Paces (I : Inside S) (t : Tariff Q K) (cL cS cF : ℕ) : Prop where
  validate : ∀ pk r, Runs t none (S.validate pk r) cL
  stored : ∀ sh r, Runs t none (S.stored sh r) cL
  start : ∀ k a xs, Runs t none (I.start k a xs) cS
  finish : ∀ st r, Runs t none (I.finish st r) cF

theorem Inside.run_pays {free} {c : Comp Q R β} (h : Runs t none c n) (made s) :
    Reads t (I.run (M := N) (free := free) made c s) n := by
  have l : ∀ (p : ∀ {γ}, Comp Q R γ → Prop) q T, (∀ {γ} (a : γ), p (pure a)) → (∀ {γ} (d : PMF γ), p (coin d)) →
      p ((·, T) <$> ask q) → p (I.look made s.patch q T) := fun p q T a b c => by
    unfold Inside.look; split
    · exact a _
    · split_ifs; exacts [b _, c]
  refine (Pays.hon (Runs.sim (g := id) (s := none) le_rfl (fun q T e => ?_) (fun q k T e => ?_)
    (fun q T => ?_) h _)).map _
  · exact l (Comp.Within t none) q T .pure .coin (.map (.ask (.inl e)) _)
  · exact l (Comp.Within t (some k)) q T .pure .coin (.map (.ask (.inr ⟨Option.some_ne_none k, e⟩)) _)
  · exact l (Runs t none · (t.w q)) q T (fun _ => .pure ..) .coin (.map (.ask _ le_rfl) _)

theorem Inside.run_within {free} {q : Q} {z} (h : t.idle q ∨ (z ≠ none ∧ t.cls q = z)) (made s) :
    Comp.Within ((qrom R N).tariff t fun _ : Call free => 0) z (I.run (M := N) (free := free) made (ask q) s) := by
  refine Within.map ?_ _
  simp only [Model.alone, Model.hon, ask, sim_query, Inside.look]
  split
  · exact .pure _
  · split_ifs
    exacts [.sample _ _ fun _ => .pure _, .query _ _ h fun _ => .pure _]

theorem Inside.env_reads' (h : I.Paces t cL cS cF) (lim u')
    {Z : Env (qrom R N) (fun _ => False) Leak α} {qH u qU qE qV qL qS qF r₀} (b : Bound Z qH u qU qE qV qL qS qF)
    (hr : Reads t Z r₀) : Reads t (I.env u' lim Z) (r₀ + (qL * cL + qS * cS + qF * cF)) := by
  have o : ∀ (q : Call fun _ : Q => False) n, Reads t (Inside.out (M := N) (R := R) (Leak := Leak) q) n :=
    fun q n => Pays.call _ (Nat.zero_le _)
  refine Runs.bind' (n := 0) (m := r₀ + (cL * qL + cS * qS + cF * qF)) (.of_cost ?_) (fun made => Runs.sim
    (t := (qrom R N).tariff t _) (t' := (qrom R N).tariff t _) (g := id) (s := none) (Nat.le_refl t.e) ?_ ?_ ?_
    (Pays.of hr (((b.load.smul cL).add (b.start.smul cS)).add (b.finish.smul cF))) _) (by ring_nf; rfl)
  · induction u' with
    | zero => exact .pure _ _
    | succ u ih => exact ih.bind (m := 0) fun _ => (Cost.ask _).map _
  · rintro ((e | q) | q) s x <;> try exact x.elim
    exact Inside.run_within (t := t) (I := I) (.inl x) made s
  · rintro ((e | q) | q) k s x <;> try cases x
    exact Inside.run_within (t := t) (I := I) (z := some k) (.inr ⟨nofun, x⟩) made s
  rintro (((J | q) | q) | q) s
  · exact .map (.ask _ (Nat.zero_le _)) _
  · exact (Runs.coin _ (n := 0)).bind' (fun _ => .map (.ask _ le_rfl) _) (Nat.le_refl 1)
  · exact Inside.run_pays (.ask _ le_rfl) made s
  have live : ∀ i (q : Call fun _ : Q => False) d n, Reads t (I.onLive (M := N) s i q d) n := fun i q d n => by
    unfold Inside.onLive; split_ifs
    exacts [(o ..).map _, .pure ..]
  rcases q with ⟨_, e⟩ | _ | _ | _ | _ | _ | _ | (⟨pk, r⟩ | ⟨sh, r⟩) | ⟨k, a, xs⟩ | ⟨j, r⟩
  · exact e.elim
  · exact .pure ..
  all_goals simp only [Inside.step, Inside.answer]
  iterate 5 exact live ..
  · refine (Inside.run_pays (h.validate pk r) made s).bind' (m := 0) (fun x => ?_) (by simp [Model.tariff, Cli.wLoad, Cli.wStart, Cli.wFinish])
    simp only [Inside.sort]; split
    · exact .pure ..
    · split_ifs
      exacts [(o ..).map _, .pure .., .pure ..]
  · split_ifs
    · exact (o ..).map _
    · exact (Inside.run_pays (h.stored sh r) made s).bind' (m := 0) (fun x => .pure ..) (by simp [Model.tariff, Cli.wLoad, Cli.wStart, Cli.wFinish])
    · exact .pure ..
  · split
    exacts [.pure .., (o ..).map _,
      ((Inside.run_pays (h.start ..) made s).mono (by simp [Model.tariff, Cli.wLoad, Cli.wStart, Cli.wFinish])).map _]
  · split
    · exact .pure ..
    split_ifs
    · exact .pure ..
    refine Runs.map ?_ _
    split
    exacts [(o ..).map _, ((Inside.run_pays (h.finish ..) made s).mono (by simp [Model.tariff, Cli.wLoad, Cli.wStart, Cli.wFinish])).map _]

theorem Inside.env_reads (h : I.Paces t cL cS cF) (ht : ∀ q, t.w q ≤ 1) (lim u')
    {Z : Env (qrom R N) (fun _ => False) Leak α} {qH u qU qE qV qL qS qF} (b : Bound Z qH u qU qE qV qL qS qF) :
    Reads t (I.env u' lim Z) (qH + (qL * cL + qS * cS + qF * cF)) :=
  Inside.env_reads' h lim u' b (b.reads ht)

end Inside

end Uc
end Final
end Sylvanite
