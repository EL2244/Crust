import Refine.Seed.Proof.BatchTop.RareLocalB

/-! # A call of the machine's game reads few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Refine.Seed.SessionTop.Proof.Cells (flat_le withVals_eq withVals_agree)
open _root_.Seed.Phase (round)
open _root_.Seed.Phase.Real (DCall)

/-- A round marks the calls that read more. -/
def isRound : CCall G → Bool := (· matches .round ..)
def isBig (D : ℕ) : CCall G → Bool
  | .round _ b => decide (D < ((Log.entriesFrom (Rust.nats b.val) 0).getD []).length) | _ => false

section Round
variable (vk : Holder → Vk) (y : Y G) (g : Ghost G) (j : F) (b : List ℕ)
abbrev firstAt (h : Cell G → Dig) := first (tOf h) (nOf h) vk (yOf y h) g.known (g.σ.mem j) (g.trail j) j b
abbrev secondAt (h : Cell G → Dig) := second (tOf h) (nOf h) vk (yOf y h) g.known (g.σ.mem j) (g.trail j) j b
abbrev contextsAt (h : Cell G → Dig) := contexts (tOf h) (nOf h) vk g.known (g.σ.mem j) (g.trail j) j b (yOf y h)
abbrev inboxIn (h : Cell G → Dig) := inboxOf (tOf h) (nOf h) vk j b (yOf y h) g
abbrev outcomeAt (h : Cell G → Dig) := outcome (tOf h) (nOf h) vk j b (yOf y h) g

/-- The two tables give one reading of the delivery. -/
structure Reads (h h' : Cell G → Dig) : Prop where
  marks : ∀ a ∈ markCells G, h' a = h a
  own : Contexts y (g.σ.mem j) h h'
  first : firstAt vk y g j b h' = firstAt vk y g j b h
  ctx : Contexts y (firstAt vk y g j b h) h h'
  second : secondAt vk y g j b h' = secondAt vk y g j b h
  recs : Kept (fun u => recCells (yOf y u) (secondAt vk y g j b h)) h h'
  contexts : contextsAt vk y g j b h' = contextsAt vk y g j b h
  reading : Reading vk g.known (g.σ.mem j) (g.trail j) j b (contextsAt vk y g j b h) h h'

variable {vk y g j b} {h h' : Cell G → Dig}
theorem contexts_eq (s) : contextsAt vk y g j b h s = if (g.σ.mem j).last ≠ some .reveal then context (qOf y h) (g.σ.mem j) s
    else if s = .spread ∨ s = .gather then .counted (recorded (qOf y h) (secondAt vk y g j b h))
    else context (qOf y h) (firstAt vk y g j b h) s := rfl
theorem contexts_named : Named (g.σ.mem j) (contextsAt vk y g j b h) := by
  intro s n e
  rw [contexts_eq] at e
  split_ifs at e
  · exact named_context rfl rfl s n e
  · exact named_context (caught _).1 (caught _).2.1 s n e
theorem Reads.inbox (r : Reads vk y g j b h h') : inboxIn vk y g j b h' = inboxIn vk y g j b h := by
  show inboxAt _ _ _ _ _ _ _ _ _ (contextsAt vk y g j b h') = _
  rw [r.contexts]
  exact r.reading.inbox

theorem knows_reads {D : ℕ} (hm : ∀ i ∉ parties st, (g.σ.mem j).held i = none)
    (hD : ((Log.entriesFrom b 0).getD []).length ≤ D) : Knows (10 * st.n.val + 29 + 36 * D) (Reads vk y g j b) := by
  have k1 := (Knows.cells (markCells G) le_rfl).and (knows_contexts (y := y) hm)
  have k2 := k1.pass (vk := vk) (known := g.known) (t := g.trail j) (j := j) hD (fun h => context (qOf y h) (g.σ.mem j))
    (fun _ => named_context rfl rfl) fun h h' w => ⟨marks_of w.1, w.2.named, w.2.context⟩
  have k3 := (k2.next (fun h => inboxAt (hOf h) (tOf h) (nOf h) vk g.known (g.σ.mem j) (g.trail j) j b
      (context (qOf y h) (g.σ.mem j))) (fun h h' w => by rw [w.1.2.context]; exact w.2.inbox)
    (fun x h => catchUp (qOf y h) (g.σ.mem j) x) fun _ => dec_catchUp (family y) (in_parties y) _).mono
    (Q := fun h h' => ((∀ a ∈ markCells G, h' a = h a) ∧ Contexts y (g.σ.mem j) h h') ∧
      firstAt vk y g j b h' = firstAt vk y g j b h) fun h h' w => ⟨w.1.1, w.2⟩
  have k4 := k3.bind (firstAt vk y g j b) (fun _ _ w => w.2) (Q := fun n => Contexts y n) fun h =>
    knows_contexts fun i k => (congrFun (caught _).2.2 i).trans (hm i k)
  have e4 {h h' : Cell G → Dig} (e : firstAt vk y g j b h' = firstAt vk y g j b h) (c : Contexts y (firstAt vk y g j b h) h h') :
      context (qOf y h') (firstAt vk y g j b h') = context (qOf y h) (firstAt vk y g j b h) := by rw [e]; exact c.context
  have k5 := k4.pass (vk := vk) (known := g.known) (t := g.trail j) (j := j) hD
    (fun h => context (qOf y h) (firstAt vk y g j b h)) (fun _ => named_context (caught _).1 (caught _).2.1)
    fun h h' w => ⟨marks_of w.1.1.1, w.1.1.2.named, e4 w.1.2 w.2⟩
  have k6 := (k5.next (fun h => inboxAt (hOf h) (tOf h) (nOf h) vk g.known (g.σ.mem j) (g.trail j) j b
      (context (qOf y h) (firstAt vk y g j b h))) (fun h h' w => by rw [e4 w.1.1.2 w.1.2]; exact w.2.inbox)
    (fun x h => catchUp (qOf y h) (g.σ.mem j) x) fun _ => dec_catchUp (family y) (in_parties y) _).mono
    (Q := fun h h' => ((((∀ a ∈ markCells G, h' a = h a) ∧ Contexts y (g.σ.mem j) h h') ∧
      firstAt vk y g j b h' = firstAt vk y g j b h) ∧ Contexts y (firstAt vk y g j b h) h h') ∧
      secondAt vk y g j b h' = secondAt vk y g j b h) fun h h' w => ⟨w.1.1, w.2⟩
  have k7 := (k6.bind (secondAt vk y g j b) (fun _ _ w => w.2) (Q := fun n h h' =>
    recorded (qOf y h') n = recorded (qOf y h) n ∧ Kept (fun h => recCells (yOf y h) n) h h') fun h => knows_recorded).mono
    (Q := fun h h' => (((((∀ a ∈ markCells G, h' a = h a) ∧ Contexts y (g.σ.mem j) h h') ∧
      firstAt vk y g j b h' = firstAt vk y g j b h) ∧ Contexts y (firstAt vk y g j b h) h h') ∧
      secondAt vk y g j b h' = secondAt vk y g j b h) ∧ Kept (fun u => recCells (yOf y u) (secondAt vk y g j b h)) h h' ∧
      contextsAt vk y g j b h' = contextsAt vk y g j b h) fun h h' w => ⟨w.1, w.2.2, funext fun s => by
        rw [contexts_eq, contexts_eq, w.1.1.1.1.2.context, w.1.2, w.2.1, e4 w.1.1.1.2 w.1.1.2]⟩
  refine ((k7.pass (vk := vk) (known := g.known) (t := g.trail j) (j := j) hD (contextsAt vk y g j b)
    (fun _ => contexts_named) fun h h' w => ⟨marks_of w.1.1.1.1.1, w.1.1.1.1.2.named, w.2.2⟩).mono fun h h' w =>
    ⟨w.1.1.1.1.1.1, w.1.1.1.1.1.2, w.1.1.1.1.2, w.1.1.1.2, w.1.1.2, w.1.2.1, w.1.2.2, w.2⟩).le ?_
  rw [parties_len, show (markCells G).length = 4 from rfl]
  omega

theorem Kept.append {L M} (k : Kept L h h') (l : Kept M h h') : Kept (fun u => L u ++ M u) h h' :=
  ⟨by dsimp only; rw [k.1, l.1], fun a x => (List.mem_append.1 x).elim (k.2 a) (l.2 a)⟩

variable (vk y g j b) in
abbrev filteredAt (h : Cell G → Dig) := (host (yOf y h)).filtered (unfiltered g.σ) (inboxIn vk y g j b h)
variable (vk y g j b) in
abbrev roundAt (h : Cell G → Dig) := round (qOf y h) ((host (yOf y h)).tablesOf ((unfiltered g.σ).mem j)
  (filteredAt vk y g j b h)) ((host (yOf y h)).env j) ((unfiltered g.σ).mem j) (filteredAt vk y g j b h)
theorem outcome_same (w : roundAt vk y g j b h' = roundAt vk y g j b h) : outcomeAt vk y g j b h' = outcomeAt vk y g j b h := by
  unfold outcomeAt outcome Host.out
  dsimp only
  rw [show round _ _ _ _ _ = round _ _ _ _ _ from w]
  rfl

theorem Knows.outcome {n : ℕ} {P} (kn : Knows n P) (e : ∀ h h', P h h' → Reads vk y g j b h h')
    (hm : ∀ i ∉ parties st, (g.σ.mem j).held i = none) :
    Knows (n + 9 * (st.n.val + 2) ^ 2) fun h h' => P h h' ∧ outcomeAt vk y g j b h' = outcomeAt vk y g j b h := by
  have fl {h h'} (w : P h h') : filteredAt vk y g j b h' = filteredAt vk y g j b h := by
    unfold filteredAt
    rw [(e h h' w).inbox, filtered_same (marks_of (e h h' w).marks)]
  refine (((kn.next (filteredAt vk y g j b) (fun _ _ => fl) (fun x h => catchUp (qOf y h) (g.σ.mem j) x)
    fun _ => dec_catchUp (family y) (in_parties y) _).next
    (fun h => ((host (yOf y h)).tablesOf (g.σ.mem j) (filteredAt vk y g j b h), filteredAt vk y g j b h))
    (fun h h' w => ?_) (fun a h => round (qOf y h) a.1 ((host y).env j) (g.σ.mem j) a.2)
    fun _ => dec_round (family y) (in_parties y) hm _ _ _).mono fun h h' w => ⟨w.1.1, outcome_same w.2⟩).le
    (by rw [parties_len]; nlinarith)
  have u := w.2
  rw [fl w.1] at u ⊢
  rw [tables_same (e h h' w.1).own.context u]

theorem family_same {m : Member F (τ G)}
    (e : ∀ l ∈ parties st, countedOf (qOf y h') (g.σ.mem l) = countedOf (qOf y h) (g.σ.mem l))
    (e' : countedOf (qOf y h') m = countedOf (qOf y h) m) :
    (host (yOf y h')).family g.σ m = (host (yOf y h)).family g.σ m := by
  unfold Host.family
  exact congrArg (_root_.Seed.through · _) (@Finset.filter_congr _ _ _ (_) (_) _ fun l c => by rw [e l (in_parties y h' l c), e'])

variable (g j) in
/-- The cells of the parts that a post makes. -/
def madeCells : Outcome G → List (Cell G)
  | .moves m' (some o) => (partsOf m' o).map fun u => .inl (partIn (made o ++ g.known) (g.σ.mem j) u)
  | _ => []
theorem head_same {m' o} (e : ∀ a ∈ madeCells g j (.moves m' (some o)), h' a = h a) :
    headOf (hOf h') (tOf h') g.known (g.σ.mem j) j m' o = headOf (hOf h) (tOf h) g.known (g.σ.mem j) j m' o := by
  unfold headOf Log.headOf
  rw [List.flatMap_congr
    (f := fun u => Log.bytesOf ((reading (hOf h') (tOf h') (made o ++ g.known) (g.σ.mem j)).S.toCalls.part u))
    (g := fun u => Log.bytesOf ((reading (hOf h) (tOf h) (made o ++ g.known) (g.σ.mem j)).S.toCalls.part u))
    fun u x => congrArg Log.bytesOf (e _ (List.mem_map.2 ⟨u, x, rfl⟩))]
theorem partsOf_length (m' : Member F (τ G)) (o) : (partsOf m' o).length ≤ st.n.val := by
  unfold partsOf partsBytes
  split <;> simp [parties]
variable (y) in
/-- The contexts of the state that a round reaches. -/
def After : Outcome G → (Cell G → Dig) → (Cell G → Dig) → Prop
  | .moves m' _, h, h' => Contexts y m' h h'
  | _, _, _ => True

theorem strip_round {T Nm} {y : Y G} {s : Slice U8} {cert m' o} (e : outcome T Nm vk j (Rust.nats s.val) y g = .moves m' o) :
    strip (moved T Nm vk y g cert (.round j s)) = strip { g with
      signed := ((asked T Nm vk y g (.round j s)).map fun r => (r.1, r.2.1)).toList ++ g.signed
      known := (o.map made).getD [] ++ g.known
      trail := Function.update g.trail j (trailTo T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats s.val) y m')
      σ := { g.σ with
        mem := @Function.update F _ (fun a b => propDecidable (a = b)) g.σ.mem j m'
        log := (o.map fun o => (j, o.1, o.2.1)).toList ++ g.σ.log
        secret := if m'.went ∧ g.σ.secret = none then some (if st.f.val < (m'.out ∪ g.σ.exposed).card then none
          else some ((host y).family g.σ m' 0)) else g.σ.secret } } := by
  simp only [moved, e, strip, Host.step, out_of_moves e]
  rfl

theorem dec_roundCall (hs : SetupOk st) (sd : Holder → Key) {D : ℕ} (s : Slice U8) (hg : Inv g)
    (hD : ((Log.entriesFrom (Rust.nats s.val) 0).getD []).length ≤ D) :
    Dec Set.univ (30 * (st.n.val + 2) ^ 2 + 36 * D) fun h => (play (tOf h) (nOf h) vk (yOf y h) g sd (.round j s),
      withVals h (cells (tOf h) (nOf h) vk (yOf y h) g (.round j s))) := by
  have out {m : Member F (τ G)} (hm : Sound m) : ∀ i ∉ parties st, m.held i = none := fun i k =>
    hm.held i fun a => k (List.mem_toFinset.1 (Finset.mem_sdiff.1 a).1)
  have hm := out (hg.1 j)
  have hb := Log.Proof.nats_lt s.val
  generalize eb : Rust.nats s.val = b at hD hb
  have k1 := (knows_reads (vk := vk) (y := y) hm hD).read (m := 11 * st.n.val) (fun h => inCells (inboxIn vk y g j b h))
    (fun h h' w => by rw [w.inbox]) fun h => flat_le fun _ => (List.length_filterMap_le ..).trans parties_len.le
  have k2 := (k1.next (inboxIn vk y g j b) (fun _ _ w => w.1.inbox) (fun x h => catchUp (qOf y h) (g.σ.mem j) x)
    fun _ => dec_catchUp (family y) (in_parties y) _).replay (inboxIn vk y g j b) fun h h' w =>
      ⟨marks_of w.1.1.marks, w.1.1.own, w.1.1.inbox, by have := w.2; rwa [w.1.1.inbox] at this⟩
  have k3 := (k2.outcome (fun _ _ w => w.1.1.1) hm).bind (m := 2 * st.n.val + 7) (outcomeAt vk y g j b) (fun _ _ w => w.2)
    (Q := After y) fun h => by
      rcases e : outcomeAt vk y g j b h with _ | _ | _ | ⟨m', o⟩
      iterate 3 exact .free fun _ _ => trivial
      exact knows_contexts (out (sound_moves hs hb (hg.1 j) e))
  have k4 := k3.read (m := st.n.val) (fun h => madeCells g j (outcomeAt vk y g j b h)) (fun h h' w => by rw [w.1.2])
    fun h => by
      rcases outcomeAt vk y g j b h with _ | _ | _ | ⟨m', _ | o⟩
      iterate 4 exact Nat.zero_le _
      exact (List.length_map ..).trans_le (partsOf_length ..)
  have k5 := k4.read (m := st.n.val + 5)
    (fun h => outCells (tOf h) (nOf h) (yOf y h) g.known (g.σ.mem j) j (outcomeAt vk y g j b h)) (fun h h' w => by
      obtain ⟨⟨⟨w1, w2⟩, w3⟩, -, w4⟩ := w
      rw [w2]
      rcases e : outcomeAt vk y g j b h with _ | _ | _ | ⟨m', _ | o⟩ <;> rw [e] at w3 w4
      iterate 4 rfl
      simp only [outCells]
      rw [show ctxCells (yOf y h') m' = _ from w3.ctx.1, ctxDig_same w1.1.1.1.own.named (post_named e),
        show postCell (yOf y h').2.2.1 = postCell (yOf y h).2.2.1 from postCell_eq (marks_of w1.1.1.1.marks),
        show headOf (yOf y h').2.2.1 _ _ _ _ _ _ = headOf (yOf y h).2.2.1 _ _ _ _ _ _ from head_same w4]) fun h => by
      rcases outcomeAt vk y g j b h with _ | _ | _ | ⟨m', _ | o⟩
      iterate 4 exact Nat.zero_le _
      simp only [outCells, List.length_append, List.length_map, parties_len]
      exact (add_le_add (add_le_add (le_refl 4) le_rfl) (Option.length_toList_le)).trans (by omega)
  have k6 := k5.and (Knows.of (Dec.list (f := fun l h => names (qOf y h) (g.σ.mem l)) (parties st)
    fun l _ => dec_names (family y) (out (hg.1 l))))
  refine (k6.dec fun h h' w => ?_).le (by rw [parties_len]; nlinarith)
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨r, c1⟩, -⟩, c2⟩, eo⟩, af⟩, -, md⟩, c3⟩, nm⟩ := w
  have mk := marks_of r.marks
  refine Prod.ext ?_ ?_
  swap
  · have k := ((((((((show Kept (fun _ => markCells G) h h' from ⟨rfl, r.marks⟩).append r.own.ctx).append
      (show Kept (fun u => ctxCells (yOf y u) (firstAt vk y g j b u)) h h' from ⟨by dsimp only; rw [r.first]; exact r.ctx.ctx.1, r.ctx.ctx.2⟩)).append
      (show Kept (fun u => recCells (yOf y u) (secondAt vk y g j b u)) h h' from ⟨by dsimp only; rw [r.second]; exact r.recs.1, r.recs.2⟩)).append
      (show Kept (fun u => headCells (hOf u) (nOf u) (g.σ.mem j) b (contextsAt vk y g j b u)) h h' from
        ⟨by dsimp only; rw [r.contexts]; exact headCells_same mk r.own.named contexts_named, r.reading.heads⟩)).append
      (show Kept (fun u => inCells (inboxIn vk y g j b u)) h h' from c1)).append r.own.held).append c2).append
      (show Kept (fun u => outCells (tOf u) (nOf u) (yOf y u) g.known (g.σ.mem j) j (outcomeAt vk y g j b u)) h h' from c3)
    subst eb
    exact k.vals
  subst eb
  rcases e : outcomeAt vk y g j (Rust.nats s.val) h with _ | _ | _ | ⟨m', o⟩ <;> rw [e] at eo af md c3
  iterate 3 simp only [play, answer, moved, asked, e, eo, strip]
  have ak : asked (tOf h') (nOf h') vk (yOf y h') g (.round j s) = asked (tOf h) (nOf h) vk (yOf y h) g (.round j s) := by
    simp only [asked, e, eo]
    rcases o with _ | o
    · rfl
    simp only [toSign, ctxDig_eq]
    rw [ctxDig_same r.own.named (post_named e),
      show headOf (yOf y h').2.2.1 _ _ _ _ _ _ = headOf (yOf y h).2.2.1 _ _ _ _ _ _ from head_same md,
      show (reading (yOf y h').2.2.1 _ _ _).S.post _ _ _ = (reading (yOf y h).2.2.1 _ _ _).S.post _ _ _ from
        post_same mk fun a x => c3.2 a (List.mem_append_right _ (Option.mem_toList.2 x))]
  have tr : trailTo (tOf h') (nOf h') vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats s.val) (yOf y h') m' =
      trailTo (tOf h) (nOf h) vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats s.val) (yOf y h) m' := by
    have := r.reading.posts
    unfold trailTo
    rw [show contexts _ _ _ _ _ _ _ _ (yOf y h') = _ from r.contexts]
    simp only [show ∀ s' i, postAt (yOf y h').2.2.1 _ _ _ _ _ _ _ _ s' i = postAt (yOf y h).2.2.1 _ _ _ _ _ _ _ _ s' i from this]
  have fm := family_same (y := y) (m := m') (fun l c => congrArg (·.2.1) (List.map_inj_left.1 nm l c)) af.counted
  unfold play
  rw [strip_round eo, strip_round e, ak, tr, fm]
  refine Prod.ext ?_ rfl
  simp only [answer, e, eo]
  rcases o with _ | o
  · simp only [silent]
    rw [show inboxOf _ _ _ _ _ (yOf y h') _ = _ from r.inbox, view_same r.own.context]
    rfl
  · simp only [sealed]
    rw [show headOf (yOf y h').2.2.1 _ _ _ _ _ _ = headOf (yOf y h).2.2.1 _ _ _ _ _ _ from head_same md]
end Round

/-- The one digest that a call of Seed.Statement.PhaseDigests may read. -/
def gameCell : DCall (frame G).toCore Dig → In (frame G).toCore Dig | .hash a => a | _ => .part none
theorem play_game (vk y sd) (g : Ghost G) (h : Cell G → Dig) (k) : play (tOf h) (nOf h) vk (yOf y h) g sd (.game k) =
    play 0 0 vk (yOf y fun _ => h (.inl (gameCell k))) g sd (.game k) := by
  rcases k with (_ | _ | _ | _) | _ | _ | _ | _
  case act.round => simp only [play, answer, moved, asked, outside, if_pos (show Bare (G := G) (.act (.round ..)) from trivial)]
  case act.fix => simp only [play, answer, moved, asked, outside, if_pos (show Bare (G := G) (.act (.fix ..)) from trivial)]
  all_goals rfl

theorem dec_play (hs : SetupOk st) (vk : Holder → Vk) (y : Y G) (sd : Holder → Key) (D : ℕ) (g : Ghost G) (c : CCall G)
    (hg : Inv g) (hc : isBig D c = false) :
    Dec Set.univ ((st.n.val + 2) + if isRound c then 200 * (st.n.val + 2) ^ 2 + 50 * D else 0) fun h =>
      (play (tOf h) (nOf h) vk (yOf y h) g sd c, (cells (tOf h) (nOf h) vk (yOf y h) g c).map fun a => (a, h a)) := by
  have tab (c j u) : Dec Set.univ 1 fun h : Cell G → Dig => withVals h (tabCell G c j u).toList :=
    Dec.cells (fun _ _ _ _ => rfl) fun _ _ => Option.length_toList_le
  cases c with
  | game k =>
    exact ((one (.inl (gameCell k))).of fun h _ h' _ w => by
      rw [play_game vk y sd g h, play_game vk y sd g h', w]; rfl).le (by omega)
  | round j s =>
    refine (dec_roundCall hs sd s hg (by simpa [isBig] using hc)).le ?_
    rw [if_pos (show isRound (CCall.round j s) = true from rfl)]
    omega
  | fix k s =>
    refine ((Dec.cells (n := st.n.val) (L := fun _ => cells 0 0 vk y g (.fix k s)) (fun _ _ _ _ => rfl)
      fun _ _ => (List.length_filterMap_le ..).trans parties_len.le).of fun h _ h' _ w => Prod.ext ?_ w).le (by omega)
    simp only [play, answer, moved, if_false]
    rfl
  | post c j u =>
    refine ((tab c j u).of fun h _ h' _ w => Prod.ext ?_ rfl).le (by omega)
    exact Prod.ext (tab_same (withVals_agree w)) rfl
  | «name» n => exact ((one (.inr (.inr n))).of fun h _ h' _ w => Prod.ext (Prod.ext w rfl) rfl).le (by omega)
  | verifyKey a => exact .const fun _ _ _ _ => rfl
  | signSeed a => exact .const fun _ _ _ _ => rfl
  | sign a u r => exact .const fun _ _ _ _ => rfl
  | signPost a c j u r =>
    refine ((tab c j u).of fun h _ h' _ w => Prod.ext ?_ w).le (by omega)
    simp only [play, answer, asked, moved, outside, tab_same (withVals_agree w)]

end Refine.Seed.BatchTop.Proof.Cells
