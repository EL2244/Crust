import Gyre.Async.Proof.Digests.Inst
import Gyre.Async.Proof.Digests.NamedSend
import Gyre.Async.Quantum.Proof.Hashed.Loc
open Gyre.Async.Digests Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Near
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Rename Classical Filter
open Gyre.Async.Base.Cover (Loc)
variable {L : Type} [Field L] [Algebra Fq L] {T : Type} {l : Filter T} {t₀ : T}

section Maps
variable {g : T → Leaf ℕ (V L) → Leaf ℕ (V L)} (hg : ∀ lf, Loc l t₀ fun t => g t lf)
include hg
theorem onHd_loc (H) : Loc l t₀ fun t => onHd (g t) H :=
  (Loc.map (L := H.roots) fun r => Loc.map (L := r) hg).comp fun r => { H with roots := r }
theorem onStmt_loc (st) : Loc l t₀ fun t => onStmt (g t) st :=
  (Loc.map (L := st.about) fun y => Loc.omap (.const y) fun z => (onHd_loc hg z.hd).comp fun H => ({ z with hd := H } : Say ℕ (V L))).comp
    fun r => { st with about := r }
theorem onSts_loc (D) : Loc l t₀ fun t => onSts (g t) D := Loc.map (L := D) fun y => (onStmt_loc hg y.2).comp (y.1, ·)
theorem onDigest_loc (d) : Loc l t₀ fun t => onDigest (g t) d := (onSts_loc hg d.deal).comp fun D => { d with deal := D }
theorem onProof_loc (pf) : Loc l t₀ fun t => onProof (g t) pf :=
  (Loc.omap (.const pf.dg) (onDigest_loc hg)).comp fun d => { pf with dg := d }
theorem onEntry_loc (e) : Loc l t₀ fun t => onEntry (g t) e := by
  cases e
  case deal s b D => exact (onSts_loc hg D).comp (Entry.deal s b)
  all_goals exact .const _
theorem onPay_loc (y) : Loc l t₀ fun t => onPay (g t) y := by
  cases y
  case deal H k it => exact (onHd_loc hg H).comp (Pay.deal · k it)
  case stmt st => exact (onStmt_loc hg st).comp Pay.stmt
  case ask H hs => exact (onHd_loc hg H).comp (Pay.ask · hs)
  case answer b D lvs => exact (onSts_loc hg D).comp (Pay.answer b · lvs)
  case forward i H lf => exact (onHd_loc hg H).comp (Pay.forward i · lf)
  case echo e => exact (onEntry_loc hg e).comp Pay.echo
  case digest d => exact (onDigest_loc hg d).comp Pay.digest
  case check st pf => exact (onProof_loc hg pf).comp (Pay.check st)
  case proof st pf => exact (onProof_loc hg pf).comp (Pay.proof st)
  case proofEcho st run j pf => exact (onProof_loc hg pf).comp (Pay.proofEcho st run j)
  all_goals exact .const _
theorem onMsg_loc (y) : Loc l t₀ fun t => onMsg (g t) y := by
  cases y with
  | frame fr => exact (onPay_loc hg fr.pay).comp fun z => Msg.frame { fr with pay := z }
  | give => exact .const _
  | obj q b =>
    cases b
    case stmt st => exact (onStmt_loc hg st).comp fun z => Msg.obj q (.stmt z)
    all_goals exact .of_all fun _ => rfl
end Maps

structure MvLoc (l : Filter T) (t₀ : T) (m : T → Mv Fq (V L) ℕ) : Prop where
  names : ∀ t s i j, (m t).At s i j = (m t₀).At s i j
  lag : ∀ t, (m t).lag = (m t₀).lag
  d : ∀ s b i j, Loc l t₀ fun t => (m t).d s b i j
namespace MvLoc
variable {m : T → Mv Fq (V L) ℕ} (M : MvLoc l t₀ m)
include M
theorem leaf (lf) : Loc l t₀ fun t => (m t).leaf lf := by
  filter_upwards [(M.d lf.sid lf.b lf.i lf.l).ev] with t e
  simp only [Mv.leaf, M.names t, M.lag t, e]
theorem key (s b i j k) : Loc l t₀ fun t => (m t).key s b i j k := by
  filter_upwards [(M.d s b i j).ev] with t e
  simp only [Mv.key, M.names t, M.lag t, e]
theorem k0 (s b i j k) : Loc l t₀ fun t => (m t).k0 s b i j k := by
  filter_upwards [(M.d s b i j).ev] with t e
  simp only [Mv.k0, M.names t, M.lag t, e]
theorem whole (ex lf) : Loc l t₀ fun t => (m t).whole ex lf := Loc.cond (.const ex) (M.leaf lf) (.const _)
theorem pay (ex s a b y) : Loc l t₀ fun t => (m t).pay ex s a b y := by
  have k := onPay_loc M.leaf y
  cases y
  case deal H κ it => exact Loc.comp₂ (Pay.deal · · it) (onHd_loc M.leaf H) (M.key ..)
  case answer n D ls => exact Loc.comp₂ (Pay.answer n) (onSts_loc M.leaf D) (Loc.map (M.whole ex))
  case forward j H lf => exact Loc.comp₂ (Pay.forward j) (onHd_loc M.leaf H) (M.whole ex lf)
  case complaint j n ls => exact (Loc.map (M.whole ex)).comp (Pay.complaint j n)
  case help j n κ lf => exact Loc.comp₂ (Pay.help j n) (M.k0 ..) (M.whole ex lf)
  all_goals exact k
theorem act (σ a) (ha : ∀ pid s b ks N, a ≠ .loc pid (.deal (.deal s b ks N))) : Loc l t₀ fun t => (m t).act σ a := by
  cases a
  case loc pid b =>
    simp only [Mv.act]
    cases σ.running pid with
    | none => exact .of_all fun _ => rfl
    | some x =>
      refine Loc.comp (Act.loc pid) ?_
      rcases b with b | _ | _ | _ | _ | _ | _ | ⟨s, j, y⟩
      · cases b
        case deal => exact (ha _ _ _ _ _ rfl).elim
        case good s i H => exact (onHd_loc M.leaf H).comp fun H => Local.deal (.good s i H)
        all_goals exact .const _
      case send => exact (M.pay ..).comp (Local.send s j)
      all_goals exact .const _
  case inject pid q y => exact (onMsg_loc M.leaf y).comp (Act.inject pid q)
  case read pid w e => exact (onEntry_loc M.leaf e).comp (Act.read pid w)
  all_goals exact .const _
end MvLoc

variable {h : T → In (V L) → Ans L} {τ : T → Place (V L) → V L} {ς : T → SaltName (V L) → ℕ} {π : T → PadName L → V L}
  (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (ls : List (Act ℕ (V L) × Way (V L)))
  (hh : ∀ x, Loc l t₀ fun t => h t x) (hτ : ∀ x, Loc l t₀ fun t => τ t x) (hς : ∀ x, Loc l t₀ fun t => ς t x)
  (hπ : ∀ x, Loc l t₀ fun t => π t x)
abbrev fam (h : T → In (V L) → Ans L) (τ : T → Place (V L) → V L) (ς : T → SaltName (V L) → ℕ) (π : T → PadName L → V L) (t : T) :
    Scene L := ⟨p, u, H, h t, τ t, ς t, π t, ls⟩
include hh hτ hς hπ
omit hh hτ hς hπ in
theorem foldl_loc {β γ : Type} {f : T → γ → β → γ} (hf : ∀ z y, Loc l t₀ fun t => f t z y) :
    ∀ (ys : List β) z, Loc l t₀ fun t => ys.foldl (f t) z
  | [], _ => .const _
  | y :: ys, z => Loc.app (fun t z' => ys.foldl (f t) z') (hf z y) (foldl_loc hf ys _)
theorem at_loc (k) : Loc l t₀ fun t => (fam p u H ls h τ ς π t).at' k :=
  foldl_loc (f := fun t z (y : Act ℕ (V L) × Way (V L)) =>
    ((look p u H (τ t) (ς t) (π t) fun _ _ _ => True).kept oracle (h t) (.act y.1 y.2) z).2)
    (fun z y => (kept_loc p u hh hτ hς hπ _ (.act y.1 y.2) z).comp Prod.snd) (ls.take k) (.init, [])
theorem D_loc : Loc l t₀ fun t => (fam p u H ls h τ ς π t).D := by
  refine Loc.app (fun t (U : List (In (V L))) => Link.graph (h t) U) ((at_loc p u H ls hh hτ hς hπ ls.length).comp Prod.snd) ?_
  unfold Link.graph
  exact Loc.comp _ (Loc.map fun y => (hh y).comp (y, ·))
omit hh hτ hς hπ in
theorem mv_eq (S : Scene L) : mv S.q S.t = ⟨first S.q S.t, Moves S.p, S.p.lag,
    fun s b i j => -diag (inField sidOf S.τ (.offset s b i j) 0)⟩ := by
  simp only [mv, mover, Scene.t, inField, calls]
  rfl
omit hh hς hπ in
theorem mv_loc : MvLoc l t₀ fun t => mv (fam p u H ls h τ ς π t).q (fam p u H ls h τ ς π t).t := by
  simp only [mv_eq]
  refine ⟨fun t s i j => ?_, fun _ => rfl, fun s b i j => (field_loc sidOf hτ (.offset s b i j)).comp fun v => -diag (v 0)⟩
  simp only [Mv.At, Ctx.honest, first_cor, Scene.q]
theorem lift_loc (σ a) : Loc l t₀ fun t => (fam p u H ls h τ ς π t).lift σ a := by
  have M := mv_loc p u H ls (h := h) (ς := ς) (π := π) hτ
  have hD := D_loc p u H ls hh hτ hς hπ
  have other (a) (ha : ∀ t, ∀ a' ∈ named p (τ t) (ς t) σ a, ∀ (O : Opn ℕ (V L)) pid s b ks N,
      O.act σ a' ≠ .loc pid (.deal (.deal s b ks N))) : Loc l t₀ fun t =>
      let S := fam p u H ls h τ ς π t
      (named S.p S.τ S.ς σ a).map fun a => (match (mv S.q S.t).act (S.O.state σ) (S.O.act σ a) with
        | .inject pid q (.frame fr) => .inject pid q (.frame { fr with pay := S.p.veilPay fr.sid fr.src False fr.pay })
        | a => a : Act ℕ (V L)) := by
    refine Loc.app (fun t (r : Option (Act ℕ (V L))) => let S := fam p u H ls h τ ς π t
      r.map fun a => (match (mv S.q S.t).act (S.O.state σ) (S.O.act σ a) with
        | .inject pid q (.frame fr) => .inject pid q (.frame { fr with pay := p.veilPay fr.sid fr.src False fr.pay })
        | a => a : Act ℕ (V L))) (named_loc p hτ hς σ a) ?_
    cases e : named p (τ t₀) (ς t₀) σ a with
    | none => exact .const _
    | some a' =>
      exact (Loc.app (fun t D => (mv (fam p u H ls h τ ς π t).q (fam p u H ls h τ ς π t).t).act ((opn D).state σ)
        ((opn D).act σ a')) hD (M.act _ _ (ha t₀ a' e _))).comp fun z => some (match z with
          | .inject pid q (.frame fr) => .inject pid q (.frame { fr with pay := p.veilPay fr.sid fr.src False fr.pay })
          | a => a : Act ℕ (V L))
  unfold Scene.lift
  split
  · rename_i pid s j y
    simp only [named_send, Digests.held, hide_procs, Mv.state, List.getElem?_map]
    refine Loc.app (fun t D => (((((opn D).state σ).procs[pid]?).map
      (mv (fam p u H ls h τ ς π t).q (fam p u H ls h τ ς π t).t).proc).map (hideProc p)).bind fun x =>
        (x.mem.findSome? (sel s j y.name)).map fun y' => Act.loc pid (.send s j y')) hD ?_
    cases ((opn (fam p u H ls h τ ς π t₀).D).state σ).procs[pid]? with
    | none => exact .const _
    | some x =>
      simp only [Option.map_some, Option.bind_some, sel_hide, sel_proc, positionOf_proc, Option.map_map]
      exact Loc.omap (.const _) fun z => (M.pay ..).comp fun w => Act.loc pid (.send s j (p.veilPay s _ _ w))
  · refine other _ fun t a' e O pid s b ks N => ?_
    cases e
    simp only [Opn.act]
    cases σ.running _ <;> exact nofun
  · refine other _ fun t a' e O pid s b ks N => ?_
    rename_i m
    rcases m with _ | _ | _ <;> cases e <;> exact nofun
  · refine other _ fun t a' e O pid s b ks N => ?_
    cases e
    exact nofun
  · exact .const _
theorem passes_loc (σ y) : Loc l t₀ fun t => (fam p u H ls h τ ς π t).Passes σ y := by
  refine Loc.app (fun t (r : Option (Act ℕ (V L))) => ∀ pid b x, r = some (.loc pid b) → σ.running pid = some x → Changed b →
    guard (game p u H (h t) (τ t) (π t)) x y.2 (digs p (h t) (h t)) b) (named_loc p hτ hς σ y.1) ?_
  by_cases e : ∃ pid b x, named p (τ t₀) (ς t₀) σ y.1 = some (.loc pid b) ∧ σ.running pid = some x
  · obtain ⟨pid, b, x, e, ex⟩ := e
    have k := (digs_loc p hh hh).guard (c := quiet p u (p.circuit u H)) (game_reads (H := H) p u hh hτ hπ) x y.2 b
    simp only [← game_orc] at k
    filter_upwards [k.ev] with t k
    rw [e]
    refine propext (forall₃_congr fun pid' b' x' => forall₂_congr fun e1 e2 => ?_)
    cases e1
    rw [ex] at e2
    cases e2
    rw [k]
  · exact .of_all fun t => propext ⟨fun _ pid b x e1 e2 => (e ⟨pid, b, x, e1, e2⟩).elim, fun _ pid b x e1 e2 => (e ⟨pid, b, x, e1, e2⟩).elim⟩
theorem acts_loc (k) : Loc l t₀ fun t => (fam p u H ls h τ ς π t).acts k := by
  have one (y : (Act ℕ (V L) × Way (V L)) × ℕ) : Loc l t₀ fun t => let S := fam p u H ls h τ ς π t
      if S.Passes (S.at' y.2).1 y.1 then S.lift (S.at' y.2).1 y.1.1 else none :=
    Loc.app (fun t (z : State ℕ (V L) × List (In (V L))) => let S := fam p u H ls h τ ς π t
        if S.Passes z.1 y.1 then S.lift z.1 y.1.1 else none) (at_loc p u H ls hh hτ hς hπ y.2)
      (Loc.comp₂ (fun (g : Prop) r => if g then r else none) (passes_loc p u H ls hh hτ hς hπ _ _) (lift_loc p u H ls hh hτ hς hπ _ _))
  filter_upwards [Loc.list (L := (ls.take k).zipIdx) fun y _ => one y] with t e
  exact List.filterMap_congr e
end Gyre.Async.Hashed.Near
