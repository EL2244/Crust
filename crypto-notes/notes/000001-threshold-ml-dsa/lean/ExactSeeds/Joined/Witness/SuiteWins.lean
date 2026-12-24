import ExactSeeds.Joined.Witness.SuiteSteps
import ExactSeeds.Joined.Witness.SuiteStream
import ExactSeeds.Joined.Witness.Suite
/-! # The game with many keys can be won -/
noncomputable section
namespace ExactSeeds.Joined.Witness
open Classical Finset Function Common Suite
open Shares (Engine)
open SeedEngine.Setting (Call Hash Real Plan Program inTurn)
open SeedEngine.Proof.Honest (rh rh_eq inTurn_support)
open Prep.Key.Design (program)

namespace Keygen
section Plan
variable {E : SeedEngine.Setting} [E.Chosen] (X : E.Profile) (p : E.Plan)
/-- The batch of a plan up to the replies to Verdict. The mark says that they were given. -/
def upTo : Prog E.Call (Call.Ans E) (E.Dg × E.Replies × Bool) := do
  let P := p.prog
  let _ ← call (Call.fix fun _ => p.known)
  let _ ← inTurn fun l : (s : E.S) × E.Las s => ((p.lasting l.1 l.2).map fun y => call (Call.store l.1 l.2 y.1 y.2)).getD (pure ())
  let d ← p.ask none fun j => call (Call.draw j)
  let ν (j : E.H) := (d j).getD (p.salt j)
  let rid : E.Dg ← call (Call.hash (.name (p.name ν)))
  let b ← p.ask none fun j => call (Call.start j (p.name ν) (p.priv j))
  let mac (j v : E.H) := ((b j).map (·.2 v)).getD (p.known.join rid j v)
  let o ← p.sends X ν ⟨rid, []⟩ (fun v => call (Call.join v 1 (∑ j ∈ P.targets.erase v, mac j v) (p.first v)))
    fun j => p.first j (P.early j (Program.held j (p.known.src rid)))
  let y ← p.rounds X ν P.last ⟨rid, []⟩ o 0
  match y.2 with
  | none => pure (rid, y.1, false)
  | some z => do
    let _ ← p.ask (fun _ => ()) fun w => inTurn fun x => if p.prog.target x = some w then call (Call.aside w 1 x (y.1 x)) else pure ()
    let _ ← p.ask () fun w => call (Call.verdict w 1 (∑ j, (z.2 j).toward w))
    pure (rid, y.1, true)
theorem run_eq : p.run X = upTo X p >>= fun z =>
    if z.2.2 then (z.1, z.2.1, ·) <$> p.ask none fun w => call (Call.result w 1) else pure (z.1, z.2.1, fun _ => none) := by
  simp only [Plan.run, upTo, bind_assoc]
  iterate 7 refine congrArg (_ >>= ·) (funext fun _ => ?_)
  split <;> simp [Plan.close, *]
end Plan

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (H : Bytes → Out) (p : S.E.Plan)
theorem upTo_calls (none₁ : ∀ s l, p.lasting s l = none) (none₂ : ∀ x, p.prog.target x = none) :
    (upTo S.X p).Calls apartFrom 0 := by
  have turn {ι γ : Type} [Fintype ι] {f : ι → Prog S.E.Call (Call.Ans S.E) γ} (h : ∀ i, (f i).Calls apartFrom 0) :
      (inTurn f).Calls apartFrom 0 := .map (.each (a := 0) fun _ => h _)
  have ask {γ : Type} {z : γ} {f} (h : ∀ i, (f i).Calls apartFrom 0) : (p.ask z f).Calls apartFrom 0 := turn fun _ => .ite (h _) trivial
  have hash {γ : Type} (q : Prog S.E.Hash (Hash.Ans S.E) γ) : (SeedEngine.Setting.hashing q).Calls apartFrom 0 :=
    (Prog.Calls.via (o := fun _ => false) (o' := apartFrom) (k := 0) (m := 0) (g := fun z => call (Call.hash z))
      (fun _ => .call_zero rfl _) (.none q 0)).mono le_rfl
  have sends {ν v f y} (h : ∀ i, (f i).Calls apartFrom 0) : (p.sends S.X ν v f y).Calls apartFrom 0 :=
    turn fun _ => .ite (h _) (.ite (hash _).map trivial)
  have rounds (ν n v o a) : (p.rounds S.X ν n v o a).Calls apartFrom 0 := by
    induction n generalizing v o a with
    | zero => trivial
    | succ n ih =>
      refine (hash _).bind (b := 0) fun y => ?_
      cases y
      exacts [trivial, (sends fun _ => .call_zero rfl _).bind (b := 0) fun _ => ih ..]
  have seq {α β : Type} {q : Prog S.E.Call (Call.Ans S.E) α} {f : α → Prog S.E.Call (Call.Ans S.E) β} (h : q.Calls apartFrom 0)
      (k : ∀ x, (f x).Calls apartFrom 0) : (q >>= f).Calls apartFrom 0 := h.bind k
  have one (c : S.E.Call) (h : apartFrom c = false) : (call (R := Call.Ans S.E) c).Calls apartFrom 0 := .call_zero h _
  unfold upTo
  refine seq (one _ rfl) fun _ => seq (turn fun l => by rw [none₁]; trivial) fun _ => ?_
  refine seq (ask fun j => one (.draw j) rfl) fun d => seq (one _ rfl) fun rid => ?_
  refine seq (ask fun j => one (.start j _ _) rfl) fun b => ?_
  refine seq (sends fun j => one (.join j _ _ _) rfl) fun o => seq (rounds ..) fun y => ?_
  split
  · trivial
  · exact seq (ask fun _ => turn fun x => by rw [none₂]; trivial) fun _ => seq (ask fun j => one (.verdict j _ _) rfl) fun _ => trivial
/-- The forger that runs key generation as an honest coordinator, finds a short key for its result, and signs on the nonce 0. -/
def maker : S.Forger := (fun y =>
  let kid : S.Kid := (y.2.name p.lead 1, (S.K.decode y.1.2.1).rho, (S.K.decode y.1.2.1).t.getD 0)
  (kid, [], ExactSeeds.Witness.zeroSig H kid.pk.1 (ExactSeeds.Witness.someKey kid.pk) [])) <$>
    (upTo S.X p).serve mirror ⟨0, 0, fun _ _ => none, fun _ _ => Classical.arbitrary _⟩

variable {p} in
theorem maker_wins {C : Finset G.H} (few : #C < Γ.approvers) {y : S.K.Order} (ok : S.K.Ok) (e : p.prog = program y)
    (get : S.π.get (program y) ≠ none) (sh : (program y).Shape S.X) (flat : (program y).span = (program y).depth)
    (sep : (program y).Separates) (fits : p.Fits S.X)
    (node : (program y).nodeChance < 1) (sizes : S.K.c = 6308 ∧ S.K.g = 630) (lasting : ∀ s l, p.lasting s l = none)
    (lead : p.Honest p.lead ∧ S.holder.symm p.lead ∉ C) (cap : ℕ) (strong : Bool) : 0 < S.game H C cap strong (maker H p) := by
  have full : ∃ x : KeyBatch.Run S.K.c S.K.g, x.expandA = S.K.expandA ∧ (∀ F, x.True F) ∧ x.key ≠ none := by
    rw [sizes.1, sizes.2]; exact exists_full _
  choose a good using fun rid => exists_good ok S.π get e sh flat full (p.known.src rid)
  let hid : S.E.Table := { p.known with src := fun rid _ => a rid }
  have pass := SeedEngine.Proof.Honest.passes S.E ok.setting S.X y.matching p (e ▸ Prep.keyMatched _ ok _ y sh sep) fits hid
  obtain ⟨r, hr, h⟩ : ∃ r ∈ (lawWith (rh S.X) (p.run S.X) (Real.first hid, fun _ => none)).support,
      p.Passed ((hid.mix p.known).src r.1.1) r.1.1 r.1.2.1 r.1.2.2 := by
    by_contra c
    refine (lt_of_lt_of_le (e ▸ node) (le_trans (le_mean _ fun r hr => ?_) pass)).false
    exact (ind_pos fun k => k.elim (fun k => c ⟨r, hr, k⟩) ((good r.1.1 _).1)).ge
  obtain ⟨follows, -, g, pts, -, out⟩ := h
  obtain ⟨u, short, image'⟩ := (good r.1.1 _).2 (flat ▸ e ▸ follows)
  rw [run_eq] at hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  have res : r.1.2.1 = z.1.2.1 ∧ r.1.2.2 p.lead = (z.2.1.runs p.lead 1).result := by
    split_ifs at hr
    · obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 hr
      refine ⟨rfl, (inTurn_support _ (· = z.2) (fun _ _ => True) (fun j b _ => p.Honest j → b = (z.2.1.runs j 1).result)
        (fun j s hs _ r hr => ?_) rfl (fun _ => trivial) x hx).2 _ lead.1⟩
      subst hs
      split_ifs at hr with c
      · rw [lawWith_call, rh_eq] at hr
        simp only [SeedEngine.Setting.engine, lawWith_pure, PMF.pure_map, PMF.mem_support_pure_iff] at hr
        subst hr
        exact ⟨rfl, fun _ => rfl, fun _ _ => ⟨id, fun _ => id⟩⟩
      · obtain rfl := mem_lawWith_pure.1 hr
        exact ⟨rfl, fun k => absurd k c, fun _ _ => ⟨id, fun _ => id⟩⟩
    · obtain rfl := mem_lawWith_pure.1 hr
      cases out _ lead.1
  obtain ⟨μ, m, path', sync⟩ := path (H := H) (C := C) (w := fun _ => none) (μ := ⟨0, 0, fun _ _ => none, fun _ _ => Classical.arbitrary _⟩)
    (m := ⟨0, fun _ => [], fun _ _ => none⟩) (s := Real.first hid) (upTo S.X p) (upTo_calls p lasting (e ▸ no_target y))
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩ hz
  have stored := sync.tracks p.lead 1
  have passed := (out _ lead.1).symm.trans res.2
  cases c : z.2.1.runs p.lead 1 <;> rw [c] at passed stored <;> try cases passed
  have shown : S.K.decode (p.prog.showing p.lead (p.prog.run (p.hand ((hid.mix p.known).src r.1.1)) p.priv (p.prog.inView r.1.2.1)
      p.prog.span) fun x => some (r.1.2.1 x)) = S.K.decode z.1.2.1 := by
    rw [SeedEngine.Proof.Honest.run_span (e ▸ sh) follows, e, inView_eq, res.1]
    rfl
  replace stored := stored.2
  simp only [shown] at stored
  rw [res.1] at image'
  let kid : S.Kid := (μ.name p.lead 1, (S.K.decode z.1.2.1).rho, (S.K.decode z.1.2.1).t.getD 0)
  refine ENNReal.toReal_pos (fun zero => ?_) (PMF.apply_ne_top _ _)
  refine (PMF.mem_support_iff _ _).1 ?_ zero
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(Real.first hid, fun _ => none), (PMF.mem_support_bind_iff _ _ _).2
    ⟨hid, PMF.mem_support_uniformOfFintype _, (PMF.mem_support_map_iff _ _ _).2 ⟨fun _ => none, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩⟩,
    (PMF.mem_support_map_iff _ _ _).2 ⟨(True, z.2), mem_lawWith_seq.2 ⟨(((kid, [],
      ExactSeeds.Witness.zeroSig H kid.pk.1 (ExactSeeds.Witness.someKey kid.pk) []), m, fun _ => none), z.2), ?_, ?_⟩, rfl⟩⟩
  · have back {B : S.Forger} {u v r} (h : r ∈ (lawWith (parties H C) B (u, v)).support) :
        ((r.1, r.2.1), r.2.2) ∈ (lawWith (rh S.X) (B.serve (host call C (apart H C)) u) v).support := by
      rw [lawWith_serve, PMF.mem_support_map_iff]
      exact ⟨r, h, rfl⟩
    exact back (mem_lawWith_map.2 ⟨_, path', rfl⟩)
  · refine mem_lawWith_pure.2 (Prod.ext (eq_true ?_).symm rfl)
    have h : ∃ s' : Pair, (size s'.1 ≤ 4 ∧ size s'.2 ≤ 4) ∧ image kid.pk.1.2 s' = kid.pk.2 := ⟨u, short, image'⟩
    refine ⟨⟨_, lead.2, stored⟩, ?_, (start_attempts C _).trans_le (Nat.zero_le _), ?_⟩
    · have := ExactSeeds.Witness.zeroSig_accepts H kid.pk.1 [] h.choose_spec.1.1 h.choose_spec.1.2
      rwa [h.choose_spec.2, ← show ExactSeeds.Witness.someKey kid.pk = h.choose from dif_pos h] at this
    · split_ifs
      · rintro ⟨_, -, _, k, -⟩
        exact List.not_mem_nil k
      · exact start_unsigned C _ few _
end Keygen

section Nine
variable (κ : Prep.Witness.Key) (expandA : Rho → Mat) (lead : Fin 9)
/-- The plan of the honest coordinator. -/
def keyPlan : (Keygen.design κ expandA).setting.Plan where
  prog := program (Keygen.order κ expandA)
  known := Classical.arbitrary _
  lasting := fun _ _ => none
  priv := fun _ => ()
  salt := Classical.arbitrary _
  name := id
  source := fun _ c => c.elim
  first := fun _ _ => ()
  entry := fun _ _ _ => ()
  rule := fun _ _ _ => 0
  write := fun _ m => (Fintype.equivFin (Keygen.design κ expandA).setting.Msg m : ℕ)
  lead := lead
theorem keyPlan_fits : (keyPlan κ expandA lead).Fits (Keygen.profile κ expandA) where
  parse _ _ := rfl
  fresh _ c := c.elim
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read _ m _ _ _ := by
    have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
        some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
    dsimp only [Keygen.profile, keyPlan]
    exact key m
  back x b k := nomatch (show (none : Option _) = some b from k)
end Nine

/-- **Control: the game with many keys can be won.** Among nine holders with up to four corrupt, under all premises, a forger that
runs key generation as an honest coordinator and then finds a short key wins the ordinary and the strong game with a positive
chance. So an honest party can store a key. -/
theorem maker_wins (b : Bool) (C : Finset (Fin 9)) (few : #C ≤ 4) (H : Bytes → Out) (expandA : Rho → Mat) (cap : ℕ) (strong : Bool) :
    ∃ (G : Engine (nine b)) (S : Suite (nine b) G) (B : S.Forger), G.Fits C (q ^ 11) ∧ S.Fits expandA C (q ^ 11) ∧
      (∀ A, (S.J A).Fits A C (q ^ 11)) ∧ 0 < S.game H C cap strong B := by
  obtain ⟨U, sub, card⟩ := exists_superset_card_eq (s := C) (n := 4) few (by decide : 4 ≤ Fintype.card (Fin 9))
  obtain ⟨lead, -, out⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (few.trans_lt (by decide))
  have node := (key_node_le C ⟨U, card⟩ sub expandA).trans_lt (ENNReal.ofReal_lt_one.2 (by norm_num))
  refine ⟨_, suite b C ⟨U, card⟩ sub expandA, _, runs_fits .., suite_fits .., setup_fits b C _ sub, Keygen.maker_wins
    (S := suite b C ⟨U, card⟩ sub expandA) H (p := keyPlan (key C ⟨U, card⟩ sub 0) expandA lead)
    (y := Keygen.order (key C ⟨U, card⟩ sub 0) expandA) (few.trans_lt (by decide : 4 < 5)) (Keygen.design_ok _ _) rfl
    ((Keygen.picker_get _ _).trans_ne (Option.some_ne_none _)) (Keygen.shape _ _)
    (Keygen.flat _ _) (Keygen.separates _ _) (keyPlan_fits _ _ _) node
    ⟨rfl, rfl⟩ (fun _ _ => rfl) ⟨⟨mem_univ _, out⟩, out⟩ cap strong⟩
end ExactSeeds.Joined.Witness
