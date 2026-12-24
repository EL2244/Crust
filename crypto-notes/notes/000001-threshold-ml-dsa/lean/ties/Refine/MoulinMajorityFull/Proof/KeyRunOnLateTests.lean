import Refine.MoulinMajorityFull.Proof.KeyRunOnLateEleven
import Refine.MoulinMajorityFull.Proof.KeyRunOnRounds
open Common Moulin MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
variable {G : Setup}

theorem ShowsAt.adds {t : MoulinMajority.Task G} {i : Party G} {o : PartyState G} {β γ : Type} {R : β → γ → Prop} {a : Affine → Fp}
    {plain kept : _root_.Array Fp} {Q : Ys → Program Fp γ} {e : PreCommit G (β × List OpenedRelation × ℕ)} {m m' : Prog} {n k : ℕ}
    {pts : Bool → ℕ → Fp} (h : ShowsAt t i o R a plain kept Q e m k) (hf : m.Fine pts) (ha : Adds pts m m' n) :
    ShowsAt t i o R a plain kept Q e m' k := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hv := ha.grows.same.2.2.2.2
  have hl := ha.grows.same.2.2.2.1
  have hcl := ha.quiet.1
  have htk := ha.quiet.2
  have hpath : m'.path = m.path := path_of_values hv
  have hseen : ∀ ys, m'.seen ys = m.seen ys := by
    intro ys
    simp only [Prog.seen, hcl, hv]
    apply List.map_congr_left
    intro z hz
    have hc := hf.claims z.1 (List.of_mem_zip hz).1
    have hold := fun w (hw : w < m.wires) => (ha.grows.old w hw).2 ys
    simp only [Prog.added]
    congr 2
    · apply List.map_congr_left
      intro q hq
      rw [hold _ (hc.1 q hq).1, hold _ (hc.1 q hq).2]
    · split
      · rfl
      · next w hw => rw [hold w (hc.2 w hw)]
  refine ⟨h1, ?_, ?_, fun v => ?_⟩
  · simp only [Prog.count, hcl, hv]; exact h2
  · simp only [Prog.count, hcl, hl]; exact h3
  · obtain ⟨s', a1, b1⟩ := h4 v
    exact ⟨s', by rw [hpath, htk]; exact a1, by rw [hpath, hseen]; exact b1⟩

def testStage (r : Row) (kept : ℕ → Fp) (o : Ys → ℕ → Fp) (z : Ys → (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp))
    (k : ℕ) (K : Ys → List (List (Fp × Fp))) (ys : Ys) : Program Fp (Outputs Fp) :=
  testsAt (k - 1) (fun n => (K ys).getD n []) >>= capStage r (o ys) >>= makingEnd kept (z ys)

theorem map_getD_range {α β : Type} (l : List α) (f : α → β) (d : α) : l.map f = (List.range l.length).map fun n => f (l.getD n d) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simpa using h1)]

theorem times_sends (n : ℕ) (x y : ℕ → Fp) : (mulShared n x y : Program Fp (ℕ → Fp)).Flies := by
  show ((fun r i => (r i).2) <$> openRelations (some false) n [(x, y)] 0).Flies
  rw [Program.flies_map]; trivial

theorem round_live : ∀ l : List (Fp × Fp), (mergeRound l).Live
  | x :: y :: l => by
    simp only [mergeRound]
    rw [Program.live_map]
    exact Program.live_par (times_sends _ _ _).live (round_live l)
  | [] => trivial
  | [_] => trivial

theorem rounds_sends {j : ℕ} {l : List (Fp × Fp)} (h : 2 ≤ l.length) : (mergeRounds (j + 1) l).Flies := by
  match l, h with
  | x :: y :: l', _ =>
    show (mergeRound (x :: y :: l') >>= mergeRounds j).Flies
    refine (Program.Flies.bind ?_ _).1
    simp only [mergeRound]
    rw [Program.flies_map]
    exact Program.flies_par (times_sends _ _ _).live (round_live l') (.inl (times_sends _ _ _))

variable [X : MoulinMajority.Rust.Ext] {Self S : Type}

theorem tests_meets (I : prep.Running Self) (line : Self → Line) (p : Role G S) (Rel : Self → S → Prop)
    (ridOf : S → Bytes) (taskOf : S → MoulinMajority.Task G) (member : Bool)
    (Flight : alloc.vec.Vec wire.Field → alloc.vec.Vec (alloc.vec.Vec U8) → S → Message G → Finset (Party G) → Bool → Bool →
      Step → Prop)
    (Out : alloc.vec.Vec wire.Field → link.received.Received → S → Landing G → Prop) (Shown : program.Program → S → Bytes → Prop)
    (hI : RunningIs X.toTables I line p Rel ridOf taskOf member Flight Out Shown) (nOf : S → ℕ)
    {t : MoulinMajority.Task G} {i : Party G} (hL : ShowLaws p Rel nOf t i Flight Out Shown)
    (hfl : ∀ j, j < 4 → t.rounds.getD (12 + j - 1) [] =
      [.sum t.dealers [(false, ((halved^[j] [22, 22, 22, 22]).map joinCount).sum)]])
    {o : PartyState G}
    {x : Self} {s : S} (hx : Rel x s) (hn : nOf s = 12) (ho : p.own s = o)
    {c : program.Program} {m : Prog} (hc : Prog.Is c m) (hfolm : i ∈ t.dealers → m.follows = false) (hf : m.Fine (ptsG t i o))
    {tests : circuit.Comparisons} {K : Ys → List (List (Fp × Fp))} (hK : ∀ ys, m.SegsAt ys (segsOf tests) (K ys))
    (hfree : m.SegsFree (segsOf tests)) (hlen : (segsOf tests).map (·.length) = [22, 22, 22, 22])
    (ht : m.PreTake false (roundsSize 4 [22, 22, 22, 22])) (hfit : m.Fits (roundsRoom 4 [22, 22, 22, 22]))
    (hsp : m.Spare (roundsSize 4 [22, 22, 22, 22]))
    {ow : alloc.vec.Vec field.Fp} {fourth : key.Fourth} {tied half : program.Masked} {cls : params.Params} {oF : Ys → ℕ → Fp}
    {z : Ys → (ℕ → Fp) × ((ℕ → Fp) × Fp) × (ℕ → (ℕ → Fp) × Fp)} {e12 : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)}
    (hA : ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
      (keptTw t i o).p (testStage t.row (ptsG t i o true) oF z 5 K) e12 m 12)
    {Rf : core.result.Result key.Outputs End → Self × program.Program → Last (Outputs Affine × List OpenedRelation × ℕ) × S → Prop}
    (hok : ∀ x' s' c' m' tests1 K' e', Rel x' s' → nOf s' = 16 → p.own s' = o → Prog.Is c' m' → Ext c c' →
      m'.Fine (ptsG t i o) → (∀ w, m'.wait w = false) → roundsLeft (segsOf tests1) = 1 →
      (∀ ys, m'.SegsAt ys (segsOf tests1) (K' ys)) → m'.SegsFree (segsOf tests1) →
      m'.taken false = m.taken false + roundsSize 4 [22, 22, 22, 22] → m'.taken true = m.taken true →
      m'.count = m.count + roundsSize 4 [22, 22, 22, 22] → m'.products = m.products + roundsSize 4 [22, 22, 22, 22] →
      m.wires ≤ m'.wires → m'.wires ≤ m.wires + roundsRoom 4 [22, 22, 22, 22] →
      m'.lists.length ≤ m.lists.length + roundsRoom 4 [22, 22, 22, 22] →
      m.lists <+: m'.lists → m.values <+: m'.values → (segsOf tests1).map (·.length) = [2, 2, 2, 2] →
      (∀ w < m.wires, ∀ ys, m'.val ys w = m.val ys w) → m.kept <+: m'.kept → m'.dealt = m.dealt → m'.follows = m.follows →
      ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (plainTw t i o).p
        (keptTw t i o).p (testStage t.row (ptsG t i o true) oF z 1 K') e' m' 16 →
      Meets X.toTables (fun z : Self × program.Program => line z.1) endKind (afterEleven I x' c' tests1 ow fourth tied half cls)
        ((earlyP p e').run s') (line x') Rf) :
    Meets X.toTables (fun z : Self × program.Program => line z.1) endKind
      (testsRest I x c tests ow fourth tied half cls) ((earlyP p e12).run s) (line x) Rf := by
  have hp : ptsG t i o false = rd' (plainTw t i o).p := rfl
  have hk : ptsG t i o true = rd' (keptTw t i o).p := rfl
  have hc22 : Nat.clog 2 22 = 5 := by decide
  have hrl : roundsLeft (segsOf tests) = 5 := by
    rw [roundsLeft, show (segsOf tests).map (fun l => Nat.clog 2 l.length) = ((segsOf tests).map (·.length)).map (Nat.clog 2)
      by rw [List.map_map]; rfl, hlen]
    simp [hc22]
  have hN : (segsOf tests).length = 4 := by simpa using congrArg List.length hlen
  have hEq : ∀ l ∈ segsOf tests, ∀ l' ∈ segsOf tests, l.length = l'.length := by
    intro l hl l' hl'
    have a : l.length ∈ (segsOf tests).map (·.length) := List.mem_map_of_mem hl
    have b : l'.length ∈ (segsOf tests).map (·.length) := List.mem_map_of_mem hl'
    rw [hlen] at a b
    simp at a b
    rw [a, b]
  unfold testsRest
  let Kc : core.result.Result Unit End → Self × program.Program × circuit.Comparisons →
      Result (core.result.Result key.Outputs End × Self × program.Program) := fun r z => do
    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf8 with
    | core.ops.control_flow.ControlFlow.Continue _ => afterEleven I z.1 z.2.1 z.2.2 ow fourth tied half cls
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r9 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
      ok (r9, z.1, z.2.1)
  show Meets _ _ _ (key.levels I x c tests 1#usize false >>= fun z => Kc z.1 z.2) _ _ _
  refine rounds_meets hI hL.toShowParty hp hk (testStage t.row (ptsG t i o true) oF z) 1#usize false 4 ?_ ?_ hx ho hn hc hf
    (fun h => absurd (hrl.symm.trans h) (by decide)) hK hfree hN hEq
    (fun j hj => by rw [hlen]; exact hfl j (by rw [hrl] at hj; have h1 : (1#usize).val = 1 := rfl; omega))
    hfolm (by rw [hrl]; have h1 : (1#usize).val = 1 := rfl; omega) (by rw [hrl]; decide) (by rw [hrl, hlen]; exact ht)
    (by rw [hrl, hlen]; exact hfit) (by rw [hrl, hlen]; exact hsp) (by rw [hrl]; exact hA)
    (fun y σ hyn hσ hσ' hσo => hL.quiet y σ hyn (by omega) (by rw [hrl] at hσ'; omega)) ?_ ?_
  ·
    intro k K1 K2 ys m1 m2 hk1 hl1 hl2 hmax htwo hst
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have h1 : (1#usize).val = 1 := rfl; omega⟩
    have h := hst j
    rw [map_getD_range (K1 ys) _ [], map_getD_range (K2 ys) _ [], hl1, hl2] at h
    show Steps _ ys m1 m2 [testsAt (j + 1) _ >>= _ >>= _] [testsAt j _ >>= _ >>= _]
    exact stepTest t.row (oF ys) (ptsG t i o true) (z ys) _ _ h fun n hn =>
      rounds_sends (htwo _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
  ·
    intro k K1 ys hk1 hl1 hmax htwo
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have h1 : (1#usize).val = 1 := rfl; omega⟩
    have ha : (testsAt (j + 1) fun n => (K1 ys).getD n []).Flies :=
      all_sends (fun n hn => (map_sends _ _).2 (rounds_sends (htwo _
        (by show (K1 ys).getD n [] ∈ K1 ys; rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)))) (by norm_num)
    exact (Program.Flies.bind (Program.Flies.bind ha _).1 _).1
  · intro x' s' c' m' cmp' K' e' hR hn' ho' his hext hfine hw' hleft hK' hfree' htf htt hcnt hprod hwl hwr hls hpre hvp hlen' hval hkp hdl hfl hA'
    simp only [Kc, prep_branch_ok, bind_tc_ok]
    rw [hrl, hlen] at *
    have h4 : (5 - (1#usize).val) = 4 := rfl
    rw [h4] at *
    refine hok x' s' c' m' cmp' K' e' hR (by rw [hn']; rfl) ho' his hext hfine hw' hleft hK' hfree' htf htt hcnt hprod hwl hwr hls hpre
      hvp (by rw [hlen']; decide) hval hkp hdl hfl hA'
  · intro err z'
    exact ⟨(z'.1, z'.2.1), by simp [Kc], rfl⟩

end Refine.MoulinMajorityFull.Key
