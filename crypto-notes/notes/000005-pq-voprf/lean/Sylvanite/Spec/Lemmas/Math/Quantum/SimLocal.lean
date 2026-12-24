import Sylvanite.Spec.Final.ThinStep
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.ThinStep
/-! The thin simulator respects the adversary's private register. -/
noncomputable section
namespace Sylvanite.Final.QPrf.TS
open Quantum Suite Suite.QPrf Seeding Bridge Function
open Sylvanite.Comp hiding pure
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {u : ℕ}
  (E : (C.suite N).cl.Thin) {M : Reg Bytes} {α : Type}

variable (K : Keys (C.suite N) u) (G : Syms (C.suite N) u) (s : Kept (N := N) u)

variable (ρ : ∀ q : (C.seeding N).Q, Comp Bytes (RB Bytes Block) ((C.seeding N).R q))
  (Pt : Points (R1 (C.suite N) u) (Grp (C.suite N) u) (C.suite N).P.F) (hT : Tags T)
  (ctx : ClSt (C.suite N).H → (C.suite N).P.FullKey) (d : (C.suite N).ServerKey)
  {K₁ : Type} [LinearOrder K₁] (κ : (M.on (inD T u E M)).D ↪ K₁) (n : ℕ)

section Local
variable {A : Matrix M.W M.W ℂ}
open MProg.Commutes
abbrev Loc (A : Matrix M.W M.W ℂ) (c : SimM T u E M α) : Prop := MProg.Commutes (M := M.on (inD T u E M)) A c

theorem strs_local (c : Comp Bytes (RB Bytes Block) α) : Loc T E A (strs T E (u := u) c) :=
  MProg.Commutes.subst (h := fun b => callM T E (.inl b)) (fun _ => .query _ _ trivial fun _ => .pure _) c

theorem hashM_local (q y) : Loc T E A (hashM T E K G s ρ q y) := by
  unfold hashM; split
  · exact .pure _
  · exact (MProg.Commutes.ask (by trivial)).map _
  · refine (MProg.Commutes.ask (by trivial)).bind fun _ => ?_
    split_ifs
    · exact (strs_local ..).bind fun _ => (MProg.Commutes.ask (by trivial)).bind fun _ => .pure _
    · exact .pure _

theorem tryRead_local (q) : Loc T E A (E.tryRead
    (fun q => strs T E (ρ (.inl (.inr (.inl q))))) (peekT T E (u := u)) q) := by
  unfold ProofSys.Thin.tryRead; cases E.src q
  exacts [(strs_local ..).map _, (MProg.Commutes.ask (by trivial)).map _]

theorem commutes_simE {X σ} {RX : X → Type} {h : ∀ x, σ → SimM T u E M (Option (RX x × σ))}
    {w : X → ℕ} (hh : ∀ x s, w x = 0 → Loc T E A (h x s)) {c : Comp X RX α} (hc : c.Cost w 0) (s) :
    Loc T E A (c.simE h s) := by
  induction c generalizing s with
  | pure => exact .pure _
  | sample p k ih => exact .sample _ _ fun b => ih b (hc.of_sample b) s
  | query x k ih =>
    have := hc.of_query
    refine (hh x s (by omega)).bind ?_
    rintro (_ | o); exacts [.pure _, ih _ (by simpa using this.2 _) _]

theorem stepM_local (x s) (h : ∀ o, x ≠ .inl (.inl o)) :
    Loc T E A (stepM T E K G ρ Pt hT ctx x s) := by
  rcases x with (o | b | (q | q | q) | q) | v | y
  · exact (h o rfl).elim
  · refine map ((strs_local ..).bind fun a => ?_) _
    split
    · exact (hashM_local ..).map _
    · cases (carve T.β E).src b; exacts [.pure _, (MProg.Commutes.ask (by trivial)).map _]
  · exact map (map ((strs_local ..).bind fun _ => hashM_local ..) _) _
  · exact map (tryRead_local ..) _
  · exact map (map (strs_local ..) _) _
  · exact map (map (strs_local ..) _) _
  · refine map ((commutes_simE T E (fun _ _ _ => (tryRead_local ..).map _) (Cost.zero _) _).bind ?_) _
    rintro (_ | ⟨_ | _, _⟩)
    exacts [.pure _, .pure _, (MProg.Commutes.subst (fun _ => strs_local ..) _).bind fun _ => ((MProg.Commutes.ask (by trivial)).map _).map _]
  · refine map (MProg.Commutes.sim (fun q s => ?_) _ _) _
    cases q
    case reveal =>
      refine (MProg.Commutes.ask (by trivial)).bind fun _ => ?_
      split; exacts [(MProg.Commutes.ask (by trivial)).bind fun _ => .pure _, .pure _]
    case hide => exact .sample _ _ fun _ => .pure _
    all_goals first | exact .pure _ | exact (strs_local ..).map _ | exact (MProg.Commutes.ask (by trivial)).map _

theorem route_localS {B} {c : Quantum.Prog (OutR N u) (regO T E κ n) (Out C N u) (OutR N u) α}
    (h : c.Commutes B) : Prog.Commutes (M := regL T E κ n) B (c.subst (routeS T E κ n)) := by
  induction h with
  | pure => exact .pure _
  | sample p k _ ih => exact .sample _ _ ih
  | call y k _ ih => cases y; exacts [(Prog.Commutes.askCall _).bind ih,
      ((Prog.Commutes.askCall _).map _).bind ih]
  | op o k h _ ih =>
    cases o
    exacts [.op _ _ h ih, .op _ _ ⟨fun _ => h.1 _, fun v w e => congrArg (Option.map _) (h.2 v w e)⟩ ih]

theorem Thinned.local_of (s : Thinned u E) (a : α) {c : FProg C N u M α}
    (h : ∀ t, Loc T E A (runM T E ρ Pt hT d s.ks c t)) :
    (s.run T E ρ Pt hT d κ n a c).Commutes (onLeft (eL T E κ n) A) := by
  unfold Thinned.run; cases s.live
  exacts [.pure _, (route_localS T E κ n (onList_commutes κ n (h _) _)).map _]

theorem Thinned.run_local (s : Thinned u E) (a : α) {c : FProg C N u M α}
    (h : c.Cost (fun | .inl (.inl _) => 1 | _ => 0) 0) :
    (s.run T E ρ Pt hT d κ n a c).Commutes (onLeft (eL T E κ n) A) :=
  s.local_of T E ρ Pt hT d κ n a fun t => commutes_simE T E
    (fun x s e => stepM_local T E _ _ ρ Pt hT _ x s (by rintro _ rfl; cases e)) h t

theorem Thinned.query_local (s : Thinned u E) {q : Query (TR C N) (regS C N M)}
    (h : Op.Commutes (M := regS C N M) A (.query q)) : (s.run T E ρ Pt hT d κ n ()
      (fcall (.inl (.inl (.query q.down))))).Commutes (onLeft (eL T E κ n) A) := by
  have h' : (Op.query q.down).Commutes A :=
    ⟨fun _ => h.1 _, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩
  refine s.local_of T E ρ Pt hT d κ n _ fun t => MProg.Commutes.bind (MProg.Commutes.bind (MProg.Commutes.ask ?_) fun _ =>
    (MProg.Commutes.ask ?_).bind fun _ => MProg.Commutes.bind (MProg.Commutes.ask ?_) fun _ => .pure _) (by rintro (_ | _) <;> exact .pure _) <;>
    exact Overlay.multi_commutes _ _ h'

theorem toF_quiet {β} (c : Comp (VQ C N u) (VR C N u _) β) : (c.subst (toF (M := M))).Cost
    (fun | .inl (.inl _) => 1 | _ => 0) 0 := Cost.subst (w := fun _ => 0) (by
  rintro ((_ | _ | _ | _) | _) <;> exact Cost.ask _) (Cost.zero _)

theorem callL_local (mk q s) : (callL T E ρ Pt hT d κ n mk q s).Commutes (onLeft (eL T E κ n) A) := by
  have l : ∀ {β} (c : Comp _ _ β), (strsL T E κ n c).Commutes (onLeft (eL T E κ n) A) := fun c => by
    induction c with
    | pure => exact .pure _
    | sample p k ih => exact .sample _ _ ih
    | query x k ih => exact (Prog.Commutes.askCall _).bind ih
  cases q with
  | key => exact (l _).map _
  | corrupt => exact (s.run_local T E ρ Pt hT d κ n _ (toF_quiet _)).map _
  | upkeep => exact s.run_local T E ρ Pt hT d κ n _ (toF_quiet _)
  | accept => exact (s.run_local T E ρ Pt hT d κ n _ (toF_quiet _)).map _
  | respond =>
    simp only [callL]; cases s.acc
    exacts [.pure _, (s.run_local T E ρ Pt hT d κ n _ (Cost.ask _)).map _]
  | permit i t len =>
    simp only [callL]
    cases pos u s.ks i; · exact .pure _
    cases partialInv T.W.tag t; · exact .pure _
    dsimp only [Option.elim]; split_ifs; exacts [.pure _, (l _).map _]
  | _ => exact .pure _
end Local

end Sylvanite.Final.QPrf.TS
