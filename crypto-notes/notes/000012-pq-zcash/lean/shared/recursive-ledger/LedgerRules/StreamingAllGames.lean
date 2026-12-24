import LedgerRules.StreamingDelegPrune
import LedgerRules.StreamingRefee
import LedgerRules.BuiltFilePrivacy
/-! The node without asks: 25 games on any slot with its duties. -/
namespace LedgerRules.ChainCircuits.QuietNodeDuties
open Safe List
variable [Stream] {P : Par} {Hs : Hist} {em : Bool} {cap : Option Nat} {W : Type} [DecidableEq W] {o : Ops W}
def kind (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) : X.Kind P Hs := X.Kind.prof (fun _ _ o => X.extN o P em Hs (fun _ => 0) (arch o P _)) cap
theorem like : X.Like (kind P Hs em cap W o) := (X.likeN (X.arch_faithful o P _)).prof cap
theorem wire (h : Wire (node P Hs em cap W o)) : Wire (nodeN P Hs em cap W o) := h
theorem duty {E : Env W} {Q} (k : Knows o E Q) (pl : PubLaw o P Hs) (vp : VirtPub o P) (hP : P.Ok) (law : Sound o P Hs) : Duty (nodeN P Hs em cap W o) E Q :=
  Variants.PoolPackProfiles.duty_prof (c := coreN o P em Hs _ _) (X.dutyN0 (X.dutyV (k.good.num _) (Variants.dutyS k pl vp hP law))) fun _ h => forall_mem_map.2 fun y m =>
    k.good.m (dq_body.1 (dq_pack.1 (Variants.packS_K h) y m).1).1
/-- what a slot owes, on free terms -/
structure Owed (P : Par) (Hs : Hist) : Prop where
  ok : P.Ok
  live : P.Live
  op : ∀ lt p, Key.Open (symOps lt) P Hs (Key.Pub p)
  nf : ∀ lt mk j, ∃ t xs, (t = DomainTagNumber.nf ∨ 64 ≤ t) ∧ Hs.Nf (val (symOps lt)) mk j = .h t xs
  law : ∀ lt, StrictTotal lt → ∃ law : Law (symOps lt) P Hs, (∀ ok, Decl law ok) ∧ DeclP law ∧ PubLaw (symOps lt) P Hs
omit [Stream] in
theorem owed1 {two R} (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) : Owed P (hGap P two R) :=
  ⟨hP, pv, fun lt p => Key.open_hGap lt p (by rw [pv.vt]; rfl) two R, fun _ _ _ => ⟨_, _, .inl rfl, rfl⟩, fun lt t =>
    have d := fun ok => duties_hGap (R := R) (ok := ok) hP pv hl (ord_of t) (numInj_sym lt); ⟨_, fun ok => (d ok).decl, (d fun _ _ => True).prune, hGap_pub ..⟩⟩
omit [Stream] in
theorem owedE {two d m R} (h : P.QuadOk two false d m R) : Owed P (hQuad P two false d m R).ended :=
  ⟨h.ok, h.live, fun lt p => have k := Key.open_hGap lt p (by rw [h.live.vt]; rfl) two 0; ⟨k.H, k.co, k.al, k.num, k.nf, k.vt⟩, fun _ _ _ => ⟨_, _, .inl rfl, rfl⟩, fun _ => Nd.duties_end h⟩
theorem games [Flo P Hs] (h : Owed P Hs) (mde) (g) (hg : g ∉ [.delegAll, .agg, .order, .syncList, .sync])
    (f : g = .refee → mde = .fresh ∨ cap = none) : LedgerRules.Solo (nodeN P Hs em cap) mde g := by
  have nv : P.vt.on = false := by rw [h.live.vt]; rfl
  by_cases k : g = .key
  · exact k ▸ X.key_X (Y := kind P Hs em cap) h.op (fun _ _ _ h D => X.dutyP (X.dutyN0 (X.dutyV h.z (X.dutyS h D))) (fun _ => h.hash) _) mde
  intro lt a b ms w t r
  obtain ⟨law, dl, dp, pl⟩ := h.law lt t
  have ev : EnvOk _ (symEnv a b lt) := envOk_sym t
  have i := run_inv r; have vp : VirtPub (symOps lt) P := virtPub_empty h.live.vt
  rcases Nd.cases30 g with u | u | rfl | rfl | u
  · exact X.no_win (X := kind P _ em cap _ _) (N := .plain law.toSound nv) like ⟨nc_sym lt _, ev.num, h.ok⟩ (Subset.refl _) i ev mde g u
  · rcases mem_append.1 u with u | u
    · exact Variants.live_like (N := .plain law.toSound nv) (Variants.lvN.prof cap) law (dl _) h.live.n h.live.win ev idxInj_sym ⟨nc_sym lt _, ev.num, h.ok⟩ r u
        (fun _ => Variants.tmp_sym _ h.ok i) (Subset.refl _)
    simp only [mem_cons, not_mem_nil, or_false] at u
    rcases u with rfl | rfl | rfl | rfl
    · exact Variants.QuietNodeProfiles.run_prune (Variants.lvN.prof cap) h.ok law dp pl vp knows_sym r
    · exact Variants.QuietNodeProfiles.no_canon ev i
    · exact Variants.QuietNodeProfiles.no_deleg knows_sym pl vp h.ok law.toSound i (Variants.QuietNodeProfiles.run_wf knows_sym pl vp h.ok law.toSound r)
    · exact absurd (by decide) hg
  · exact absurd rfl k
  · exact X.AsklessNode.refee_PS (X.arch_faithful _ P _) (f rfl) h.ok nv (h.nf lt) (fun _ c ch a => (archOk h.ok law.toSound ch).storeQ c pl (archQ a).1 (archQ a).2) r
  · exact absurd (by revert u; cases g <;> decide) hg
def sGap (P two R) : BuiltFileCheck.Lists P (hGap P two R) := fun _ _ o => hGapsc o P two R
omit [Stream] in
theorem owesGap {two R} (hP : P.Ok) (pv : P.Live) (hl : two = true → P.lag = 0) : BuiltFileCheck.Owes (sGap P two R) := fun _ _ o n t =>
  ⟨⟨.plain (hGap_sound o two hP R (ord_of t) n hl) (by rw [pv.vt]; rfl), rfl⟩, _, hGap_prune hP (ord_of t) n hl, hGap_pub ..⟩
theorem class_one {S : BuiltFileCheck.Lists P Hs} (hP : P.Ok) (nv : P.vt = .empty) (ow : BuiltFileCheck.Owes S) (mde) (g : Game) (h : g.classI = true) :
    MeetsAll (nodeN P Hs em cap) mde g 0 (2 ^ 256) 1 (BuiltFileCheck.calls (kind P Hs em cap) S) :=
  BuiltFileCheck.cls hP ow (fun _ _ _ => Variants.lvN.prof cap) (fun _ _ _ _ _ _ _ law dp pl ev kn r =>
    ⟨Variants.QuietNodeProfiles.run_prune (Variants.lvN.prof cap) hP law dp pl (virtPub_empty nv) kn r, Variants.QuietNodeProfiles.no_canon ev (run_inv r)⟩) g h
end LedgerRules.ChainCircuits.QuietNodeDuties
#print axioms LedgerRules.ChainCircuits.QuietNodeDuties.games
#print axioms LedgerRules.ChainCircuits.QuietNodeDuties.class_one
