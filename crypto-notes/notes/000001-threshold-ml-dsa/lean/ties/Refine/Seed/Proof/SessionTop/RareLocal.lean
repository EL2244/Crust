import Refine.Seed.Proof.SessionTop.RareLocalA

/-! # A call of the machine's game reads few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList KCall)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}

/-- A round marks the calls that read more. -/
def isRound : CCall st G → Bool := (· matches .round ..)
def isBig (D : ℕ) : CCall st G → Bool
  | .round _ b => decide (D < ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length) | _ => false

section Calls
variable [Fintype Pr] (vk : Pr ⊕ Party → Vk) (z : Z st G) {x : Secrets (frame st G)} (real : Bool)
  (sd : Pr ⊕ Party → Key) (g : Ghost x)

theorem one (a : Cell st G) : Dec Set.univ 1 fun h : Cell st G → Dig => h a := Dec.cell fun _ _ _ _ => rfl
theorem family : Family fun h : Cell st G → Dig => qz (zOf z h) x where
  same _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  run s J := one (.inl (.run (s, J)))
  part y := one (.inl (.part y))
  id y := one (.inl (.id y.1 y.2.1 y.2.2))
  counted y := one (.inl (.counted y.1 y.2))
  fileId y := one (.inl (.fileId y.1 y.2.1 y.2.2))
  echoed y := (one (.inl (.echoed y.1 y.2))).of fun h _ h' _ w => by
    simp only [qz, _root_.Seed.Session.Real.plan]
    split_ifs
    · rfl
    · exact w
  slice y := one (.inl (.slice y))
  root y := one (.inl (.root y))

/-- The one digest that a call of Seed.Statement.SessionKem may read. -/
def kemCell : KCall (frame st G) Dig → In (frame st G) Dig
  | .game (.hash a) => a | .game (.vote r ..) => .run r | .game (.testSeed r _) => .run r | _ => .part none
theorem play_kem (h : Cell st G → Dig) (k : KCall (frame st G) Dig) : play vk (zOf z h) (tOf h) g real sd (.kem k) =
    play vk (zOf z fun _ => h (.inl (kemCell k))) (fun _ => 0) g real sd (.kem k) := by
  rcases k with c | _ | _ | _ | _
  · cases c
    case hash a => cases a <;> rfl
    case round =>
      simp only [play, answer, moved, if_pos (show KCall.Bare (KCall.game (w := frame st G) (Dg := Dig) (.round ..)) from trivial)]
    case fix =>
      simp only [play, answer, moved, if_pos (show KCall.Bare (KCall.game (w := frame st G) (Dg := Dig) (.fix ..)) from trivial)]
    all_goals rfl
  all_goals rfl

theorem tab_same {h h' : Cell st G → Dig} {c j u} (e : ∀ a ∈ (tabCell (st := st) (G := G) c j u).toList, h' a = h a) :
    tabled (tOf h') c j u = tabled (tOf h) c j u := by
  unfold tabled
  split
  · exact e _ (by rw [tabCell, dif_pos ‹_›]; exact List.mem_cons_self)
  · rfl
theorem dec_tab (c j u) : Dec Set.univ 1 fun h : Cell st G → Dig => withVals h (tabCell (st := st) (G := G) c j u).toList :=
  Dec.cells (fun _ _ _ _ => rfl) fun _ _ => by cases tabCell (st := st) (G := G) c j u <;> simp

variable (π : Pr) (b : List ℕ)
/-- The machine's round on an inbox. -/
def roundOn (o : Option (Inbox (model st) (τ st G))) (h : Cell st G → Dig) :=
  o.map fun i => _root_.Seed.Session.round (qz (zOf z h) x) (ez z x π
    (if (g.σ.mem π).last = some .join then joinList (w := frame st G) () i else (g.σ.mem π).joins)) (g.σ.mem π) i
def inboxAt (h : Cell st G → Dig) : Option (Inbox (model st) (τ st G)) :=
  (messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b).map
    (inboxUp vk (zOf z h) (tOf h) (g.σ.mem π) π)
def namesOn (o : Outcome st G) (h : Cell st G → Dig) := match o with
  | .post m _ => some (names (qz (zOf z h) x) (ez z x π m.joins) m) | _ => none
def madeCells (h : Cell st G → Dig) : Outcome st G → List (Cell st G)
  | .post m y => partCells y.2.2.1 ++ ctxCells (zOf z h) x π m ++
      (partsOf vk (zOf z h) (tOf h) m π y).map fun u => .inl (partIn m u)
  | _ => []
def signCells (h : Cell st G → Dig) : Outcome st G → List (Cell st G)
  | .post m y => (postCell vk (zOf z h) m (digestOf G y.1) (G.point π).val (headOf vk (zOf z h) (tOf h) m π y)).toList
  | _ => []

variable {vk z g π b}
theorem local_outcome {z : Z st G} {T m y} (e : outcome vk z T π g b = .post m y) :
    ∃ ms, messages vk z T (g.σ.mem π) π (contextAt z π g) b = some ms ∧ _root_.Seed.Session.round (qz z x) (ez z x π
      (if (g.σ.mem π).last = some .join then joinList (w := frame st G) () (inboxUp vk z T (g.σ.mem π) π ms)
        else (g.σ.mem π).joins)) (g.σ.mem π) (inboxUp vk z T (g.σ.mem π) π ms) = some (m, y) := by
  unfold outcome at e
  dsimp only at e
  split_ifs at e
  all_goals
    split at e
    · cases e
    refine ⟨_, ‹_›, ?_⟩
    split at e
    · cases e
    cases e
    simp only [*, if_true, if_false]
theorem ctxCells_same {h h' : Cell st G → Dig} {m} (e : names (qz (zOf z h') x) (ez z x π m.joins) m =
    names (qz (zOf z h) x) (ez z x π m.joins) m) : ctxCells (zOf z h') x π m = ctxCells (zOf z h) x π m :=
  congrArg (fun n : Dig × (F → Option Dig) × Dig × (F → Option Dig) × Dig => ([.inl (.run ((), m.joins)),
    .inl (.counted n.1 n.2.1), .inl (.echoed n.2.2.1 n.2.2.2.1)] : List (Cell st G))) e
theorem contextAt_same {h h' : Cell st G → Dig} (e : names (qz (zOf z h') x) (ez z x π (g.σ.mem π).joins) (g.σ.mem π) =
    names (qz (zOf z h) x) (ez z x π (g.σ.mem π).joins) (g.σ.mem π)) :
    contextAt (zOf z h') π g = contextAt (zOf z h) π g := congrArg (digestOf G) (context_of_names e)
theorem outcome_same {h h' : Cell st G → Dig} (f : ∀ a ∈ fixedCells st G, h' a = h a)
    (e : messages vk (zOf z h') (tOf h') (g.σ.mem π) π (contextAt (zOf z h') π g) b =
      messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b)
    (r : roundOn z g π (inboxAt vk z g π b h') h' = roundOn z g π (inboxAt vk z g π b h) h) :
    outcome vk (zOf z h') (tOf h') π g b = outcome vk (zOf z h) (tOf h) π g b := by
  unfold outcome
  unfold roundOn inboxAt at r
  dsimp only
  rw [e] at r ⊢
  rcases hm : messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b with _ | ms
  · rfl
  rw [hm, inboxUp_eq f] at r
  have r' : _root_.Seed.Session.round (qz (zOf z h') x) (ez (zOf z h') x π (if (g.σ.mem π).last = some .join then
      joinList (w := frame st G) () (inboxUp vk (zOf z h) (tOf h) (g.σ.mem π) π ms) else (g.σ.mem π).joins)) (g.σ.mem π)
      (inboxUp vk (zOf z h) (tOf h) (g.σ.mem π) π ms) = _root_.Seed.Session.round (qz (zOf z h) x) (ez (zOf z h) x π
      (if (g.σ.mem π).last = some .join then joinList (w := frame st G) () (inboxUp vk (zOf z h) (tOf h) (g.σ.mem π) π ms)
      else (g.σ.mem π).joins)) (g.σ.mem π) (inboxUp vk (zOf z h) (tOf h) (g.σ.mem π) π ms) := Option.some.inj r
  dsimp only
  rw [inboxUp_eq f, refused_eq f, r']
theorem inCells_length (m) (i : Inbox (model st) (τ st G)) : (inCells m i).length ≤ st.n.val + st.n.val * st.n.val := by
  rw [inCells, List.length_append]
  refine add_le_add (partCells_length _) ((flat_le (m := st.n.val) fun j => ?_).trans (by simp [parties]))
  split
  · exact partCells_length _
  · exact Nat.zero_le _

theorem dec_roundCall (hs : SetupOk st) (D : ℕ) (π : Pr) (s : Slice U8) (hg : Inv g)
    (hD : ((Log.entriesFrom (Rust.nats s.val) 0).getD []).length ≤ D) :
    Dec Set.univ (2 * (st.n.val * st.n.val) + 10 * st.n.val + 21 + 2 * D) fun h =>
      (play vk (zOf z h) (tOf h) g real sd (.round π s), withVals h (cells vk (zOf z h) (tOf h) g (.round π s))) := by
  have hm := (hg π).within
  have pl : (parties st).length = st.n.val := by simp [parties]
  have hl : ∀ j ∈ (model st).committee (), j ∈ parties st := fun j c =>
    (Session.Proof.Params.mem_parties hs).2 ((Session.Proof.Params.mem_committee hs).1 c)
  generalize hb : Rust.nats s.val = b at hD
  have d1 : Dec Set.univ 4 fun h : Cell st G → Dig => withVals h (fixedCells st G) :=
    Dec.cells (fun _ _ _ _ => rfl) fun _ _ => le_rfl
  have d2 := d1.pair (dec_names (family z (x := x)) (e := ez z x π (g.σ.mem π).joins) hm.counted hm.files)
  have d3 := d2.read (m := 3) (fun h => ctxCells (zOf z h) x π (g.σ.mem π))
    (fun h h' w => ctxCells_same (Prod.mk.inj w).2) fun _ => le_rfl
  have d4 := d3.read (m := 2 * D) (fun h => entryCells vk (zOf z h) (g.σ.mem π) (contextAt (zOf z h) π g) b)
    (fun h h' w => by
      have w := Prod.mk.inj (Prod.mk.inj w).1
      simp only [entryCells, headCells_eq (withVals_agree w.1), contextAt_same w.2]) fun h => by
      have := List.length_filterMap_le (fun e : Log.Entry => postCell vk (zOf z h) (g.σ.mem π) (contextAt (zOf z h) π g)
        (e.sender % 256) (Log.within b e.head)) ((Log.entriesFrom b 0).getD [])
      rw [entryCells, List.length_append, List.length_map, headCells]
      omega
  have d4' := d4.of (g := fun h => (withVals h (fixedCells st G), withVals h (ctxCells (zOf z h) x π (g.σ.mem π)),
      withVals h (headCells vk (zOf z h) (g.σ.mem π) (contextAt (zOf z h) π g) b),
      messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b)) fun h _ h' _ w => by
    obtain ⟨w, w4⟩ := Prod.mk.inj w
    obtain ⟨w, w3⟩ := Prod.mk.inj w
    obtain ⟨w1, w2⟩ := Prod.mk.inj w
    have f := withVals_agree w1
    simp only [entryCells, headCells_eq f, contextAt_same w2] at w4
    have a := withVals_agree w4
    rw [w1, w3, headCells_eq f, contextAt_same w2, messages_same f a,
      withVals_eq fun u v => a u (List.mem_append_left _ v)]
  have ib {h h' : Cell st G → Dig} (f : ∀ a ∈ fixedCells st G, h' a = h a)
      (e : messages vk (zOf z h') (tOf h') (g.σ.mem π) π (contextAt (zOf z h') π g) b =
        messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b) :
      inboxAt vk z g π b h' = inboxAt vk z g π b h := by
    unfold inboxAt; rw [e, inboxUp_eq f]
  have d5 := d4'.read (m := st.n.val + st.n.val * st.n.val)
    (fun h => ((inboxAt vk z g π b h).map (inCells (g.σ.mem π))).getD [])
    (fun h h' w => by
      simp only [Prod.mk.injEq] at w
      rw [ib (withVals_agree w.1) w.2.2.2]) fun h => by
      cases inboxAt vk z g π b h
      · exact Nat.zero_le _
      · exact inCells_length ..
  have d6 := d5.next (m := (parties st).length * (parties st).length + 3 * (parties st).length + 4)
    (inboxAt vk z g π b) (roundOn z g π) (fun h h' w => by
      simp only [Prod.mk.injEq] at w
      exact ib (withVals_agree w.1.1) w.1.2.2.2) fun h => by
      unfold inboxAt
      rcases e : messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b with _ | ms
      · exact .const fun _ _ _ _ => rfl
      · exact (dec_round (family z) hm hl fun j c => inboxUp_out hs e c).of fun _ _ _ _ w => congrArg some w
  have d6' := d6.of (g := fun h => (withVals h (fixedCells st G), withVals h (ctxCells (zOf z h) x π (g.σ.mem π)),
      withVals h (headCells vk (zOf z h) (g.σ.mem π) (contextAt (zOf z h) π g) b),
      withVals h (((inboxAt vk z g π b h).map (inCells (g.σ.mem π))).getD []),
      outcome vk (zOf z h) (tOf h) π g b)) fun h _ h' _ w => by
    simp only [Prod.mk.injEq] at w ⊢
    exact ⟨w.1.1.1, w.1.1.2.1, w.1.1.2.2.1, w.1.2, outcome_same (withVals_agree w.1.1.1) w.1.1.2.2.2 w.2⟩
  have d7 := d6'.next (m := 2 * (parties st).length + 3) (fun h => outcome vk (zOf z h) (tOf h) π g b)
    (namesOn z (x := x) π) (fun h h' w => by simp only [Prod.mk.injEq] at w; exact w.2.2.2.2) fun h => by
      rcases e : outcome vk (zOf z h) (tOf h) π g b with _ | _ | ⟨m, y⟩
      · exact .const fun _ _ _ _ => rfl
      · exact .const fun _ _ _ _ => rfl
      obtain ⟨ms, e1, e2⟩ := local_outcome e
      have k := local_within hm (fun j c => inboxUp_out hs e1 c) e2
      exact (dec_names (family z) k.1 k.2).of fun _ _ _ _ w => congrArg some w
  have d8 := d7.read (m := st.n.val + 3 + st.n.val)
    (fun h => madeCells vk z (x := x) π h (outcome vk (zOf z h) (tOf h) π g b)) (fun h h' w => by
      simp only [Prod.mk.injEq] at w
      have w2 := w.2
      rw [w.1.2.2.2.2] at w2 ⊢
      generalize outcome vk (zOf z h) (tOf h) π g b = o at w2
      rcases o with _ | _ | ⟨m, y⟩
      · rfl
      · rfl
      simp only [madeCells, ctxCells_same (Option.some.inj w2), partsOf_eq (withVals_agree w.1.1)]) fun h => by
      rcases outcome vk (zOf z h) (tOf h) π g b with _ | _ | ⟨m, y⟩
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      rw [madeCells, List.length_append, List.length_append, List.length_map]
      exact add_le_add (add_le_add (partCells_length _) le_rfl) partsOf_length
  have made {h h' : Cell st G → Dig} (f : ∀ a ∈ fixedCells st G, h' a = h a) {m y}
      (w2 : namesOn z (x := x) π (.post m y) h' = namesOn z (x := x) π (.post m y) h)
      (w3 : withVals h' (madeCells vk z (x := x) π h' (.post m y)) = withVals h (madeCells vk z (x := x) π h (.post m y))) :
      (∀ a ∈ partCells y.2.2.1 ++ ctxCells (zOf z h) x π m, h' a = h a) ∧
        headOf vk (zOf z h') (tOf h') m π y = headOf vk (zOf z h) (tOf h) m π y := by
    simp only [madeCells, ctxCells_same (Option.some.inj w2), partsOf_eq f] at w3
    have a := withVals_agree w3
    exact ⟨fun u v => a u (List.mem_append_left _ v),
      headOf_same f fun u v => a _ (List.mem_append_right _ (List.mem_map.2 ⟨u, v, rfl⟩))⟩
  have d9 := d8.read (m := 1) (fun h => signCells vk z π h (outcome vk (zOf z h) (tOf h) π g b)) (fun h h' w => by
      simp only [Prod.mk.injEq] at w
      obtain ⟨⟨w1, w2⟩, w3⟩ := w
      rw [w1.2.2.2.2] at w2 w3 ⊢
      generalize outcome vk (zOf z h) (tOf h) π g b = o at w2 w3
      rcases o with _ | _ | ⟨m, y⟩
      · rfl
      · rfl
      simp only [signCells, postCell_eq (withVals_agree w1.1), (made (withVals_agree w1.1) w2 w3).2]) fun h => by
      rcases outcome vk (zOf z h) (tOf h) π g b with _ | _ | ⟨m, y⟩
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      rw [signCells]
      generalize postCell _ _ _ _ _ _ = o
      cases o <;> simp
  refine (d9.of fun h _ h' _ w => ?_).le (by rw [pl]; omega)
  simp only [Prod.mk.injEq] at w
  obtain ⟨⟨⟨⟨w1, w2, w3, w4, w5⟩, w6⟩, w7⟩, w8⟩ := w
  have f := withVals_agree w1
  have mk : withVals h' (marks (st := st) (G := G)) = withVals h marks :=
    withVals_eq fun a v => f a (show a ∈ marks ++ ([.inl (.slice none)] : List (Cell st G)) from List.mem_append_left _ v)
  have ap (h : Cell st G → Dig) (L M) : withVals h (L ++ M) = withVals h L ++ withVals h M := List.map_append
  have inb (h : Cell st G → Dig) : ((messages vk (zOf z h) (tOf h) (g.σ.mem π) π (contextAt (zOf z h) π g) b).map
      fun ms => inCells (g.σ.mem π) (inboxUp vk (zOf z h) (tOf h) (g.σ.mem π) π ms)) =
      (inboxAt vk z g π b h).map (inCells (g.σ.mem π)) := by
    rw [inboxAt, Option.map_map]; rfl
  simp only [play, answer, asked, moved, cells, hb, ap, inb, mk, w2, w3, w4]
  rw [w5] at w6 w7 w8 ⊢
  generalize outcome vk (zOf z h) (tOf h) π g b = o at w6 w7 w8
  rcases o with _ | _ | ⟨m, y⟩
  · rfl
  · rfl
  obtain ⟨a, hd⟩ := made f w6 w7
  simp only [signCells, postCell_eq f, hd] at w8
  have a8 := withVals_agree w8
  have ts : toSign vk (zOf z h') (tOf h') m π y = toSign vk (zOf z h) (tOf h) m π y := by
    simp only [toSign, hd, post_same f fun u v => a8 u (Option.mem_toList.2 v)]
  have nm : h' (.inl (.run ((), m.joins))) = h (.inl (.run ((), m.joins))) :=
    a _ (List.mem_append_right _ List.mem_cons_self)
  have nm' : _root_.Seed.Session.Real.name (w := secured x) ((zOf z h').to _) g.σ ((), m.joins) =
      _root_.Seed.Session.Real.name (w := secured x) ((zOf z h).to _) g.σ ((), m.joins) :=
    congrArg (fun v => _root_.Seed.Session.Real.name (w := secured x) ((zOf z fun _ => v).to _) g.σ ((), m.joins)) nm
  simp only [outCells, ap, ts, sealed, hd, partsOf_eq f, nm', ctxCells_same (Option.some.inj w6), postCell_eq f, w8,
    withVals_eq fun u v => a u (List.mem_append_left _ v), withVals_eq fun u v => a u (List.mem_append_right _ v)]
  rfl
end Calls

theorem dec_play [Fintype Pr] (hs : SetupOk st) (vk : Pr ⊕ Party → Vk) (z : Z st G) {x : Secrets (frame st G)}
    (real : Bool) (sd : Pr ⊕ Party → Key) (D : ℕ) (g : Ghost x) (c : CCall st G) (hg : Inv g) (hc : isBig D c = false) :
    Dec Set.univ ((st.n.val + 2) + if isRound c then 9 * (st.n.val + 1) ^ 2 + 2 * D + 1 else 0) fun h =>
      (play vk (zOf z h) (tOf h) g real sd c, (cells vk (zOf z h) (tOf h) g c).map fun a => (a, h a)) := by
  have h4 := hs.1
  cases c with
  | kem k =>
    exact ((one (.inl (kemCell k))).of fun h _ h' _ w => by
      rw [play_kem vk z real sd g h, play_kem vk z real sd g h', w]; rfl).le (by omega)
  | round π s =>
    refine (dec_roundCall real sd hs D π s hg (by simpa [isBig] using hc)).le ?_
    rw [if_pos (show isRound (CCall.round π s) = true from rfl)]
    nlinarith
  | fix t s =>
    refine (((one (.inl (.root t))).read (m := st.n.val) (fun h => cells vk (zOf z h) (tOf h) g (.fix t s))
      (fun h h' w => congrArg (fun v : Dig => (parties st).filterMap fun j : F =>
        tabCell (st := st) (G := G) (dig st.sid) j.val ([10, 0] ++ Log.bytesOf v)) w)
      fun h => (List.length_filterMap_le ..).trans (by simp [parties])).of fun h _ h' _ w => ?_).le (by omega)
    refine Prod.ext ?_ (Prod.mk.inj w).2
    simp only [play, answer, moved, if_false]
    rfl
  | post c j u =>
    refine ((dec_tab c j u).of fun h _ h' _ w => Prod.ext ?_ rfl).le (by omega)
    exact Prod.ext (tab_same (withVals_agree w)) rfl
  | verifyKey a => exact .const fun _ _ _ _ => rfl
  | signSeed a => exact .const fun _ _ _ _ => rfl
  | sign a u r => exact .const fun _ _ _ _ => rfl
  | signPost a c j u r =>
    refine ((dec_tab c j u).of fun h _ h' _ w => Prod.ext ?_ w).le (by omega)
    simp only [play, answer, asked, moved, outside, tab_same (withVals_agree w)]

end Refine.Seed.SessionTop.Proof.Cells
