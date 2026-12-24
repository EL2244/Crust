import Refine.Seed.Proof.SessionTop.RareTree
import Seed.Statement.Member

/-! # A round of the machine reads few digests -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells
open Classical Finset _root_.Seed _root_.Seed.Session
variable {F S U V P I D β X : Type} [Field F] {p : Setup F S U V P} {τ : Types}

/-- Two plans that differ in their digests alone. -/
structure Same (q q' : Plan p τ) : Prop where
  kem : q'.kem = q.kem
  longKey : q'.longKey = q.longKey
  check : q'.check = q.check
  streamed : q'.streamed = q.streamed
  low : q'.low = q.low
  decCoin : q'.decCoin = q.decCoin
  decShown : q'.decShown = q.decShown
  decCol : q'.decCol = q.decCol
  flat : q'.flat = q.flat
  unflat : q'.unflat = q.unflat

section Congr
variable {q q' : Plan p τ} (s : Same q q') {e : Env p τ} {m : Member p τ}
include s
theorem Same.nodes : nodes q' e m = nodes q e m := by funext i; simp only [Session.nodes, s.streamed]
theorem Same.column : column q' e m = column q e m := by funext i; simp only [Session.column, s.low]
theorem Same.entries : entries q' e m = entries q e m := by funext g v j; simp only [Session.entries, s.column]
theorem Same.slices : slices q' e m = slices q e m := by funext g j; simp only [Session.slices, s.entries, s.flat]
theorem Same.shownOf : shownOf q' e m = shownOf q e m := by funext g j; simp only [Session.shownOf, s.column]
variable (r : runOf q' e m = runOf q e m)
include r
theorem Same.pairs : pairs q' e m = pairs q e m := by funext j h κ v; simp only [Session.pairs, r]
theorem Same.capsule : capsule q' e m = capsule q e m := by funext j; simp only [Session.capsule, r, s.kem]
theorem Same.streamTo : streamTo q' e m = streamTo q e m := by
  funext j; simp only [Session.streamTo, r, s.capsule r]
theorem Same.sharing : sharing q' e m = sharing q e m := by
  funext j; simp only [Session.sharing, r, s.nodes, s.pairs r, s.streamTo r]
theorem Same.parts : parts q' e m = parts q e m := by
  funext j; simp only [Session.parts, s.nodes, s.capsule r, s.sharing r, s.streamTo r]
theorem Same.checked : checked q' e m = checked q e m := by
  funext i j d κ y; simp only [Session.checked, r, s.nodes, s.check]
theorem Same.fileOf : fileOf q' e m = fileOf q e m := by
  funext j; simp only [Session.fileOf, r, s.kem, s.longKey, s.column, s.pairs r]
end Congr

/-- A plan whose digests each read one cell at most. -/
structure Family (q : (I → D) → Plan p τ) : Prop where
  same : ∀ h h', Same (q h) (q h')
  run : ∀ s x, Dec Set.univ 1 fun h => (q h).run s x
  part : ∀ x, Dec Set.univ 1 fun h => (q h).part x
  id : ∀ x : τ.Run × F × Dealing (F := F) τ, Dec Set.univ 1 fun h => (q h).id x.1 x.2.1 x.2.2
  counted : ∀ x : τ.Run × (F → Option τ.Id), Dec Set.univ 1 fun h => (q h).counted x.1 x.2
  fileId : ∀ x : τ.Counted × F × File p τ, Dec Set.univ 1 fun h => (q h).fileId x.1 x.2.1 x.2.2
  echoed : ∀ x : τ.Counted × (F → Option τ.FileId), Dec Set.univ 1 fun h => (q h).echoed x.1 x.2
  slice : ∀ x, Dec Set.univ 1 fun h => (q h).slice x
  root : ∀ x, Dec Set.univ 1 fun h => (q h).root x

/-- An argument that is the same for all tables of A. -/
theorem Dec.at {A : Set (I → D)} {n : ℕ} {g : X → (I → D) → β} {a : (I → D) → X}
    (d : ∀ h ∈ A, Dec Set.univ n (g (a h))) (e : ∀ h ∈ A, ∀ h' ∈ A, a h' = a h) : Dec A n fun h => g (a h) h := by
  by_cases hA : A.Nonempty
  · obtain ⟨h₀, x⟩ := hA
    exact ((d h₀ x).sub (Set.subset_univ _)).of fun h y h' y' w => by rw [e h₀ x h y, e h₀ x h' y', w]
  · exact .const fun h x => absurd ⟨h, x⟩ hA
/-- One cell at most for a value that may be absent. -/
theorem Dec.opt {A : Set (I → D)} {g : X → (I → D) → β} (d : ∀ x, Dec A 1 (g x)) :
    ∀ o : Option X, Dec A 1 fun h => o.map (g · h)
  | none => .const fun _ _ _ _ => rfl
  | some x => (d x).of fun _ _ _ _ w => congrArg some w

/-- The state has values at the places of l alone. -/
structure Within (l : List F) (m : Member p τ) : Prop where
  joins : ∀ j ∉ l, m.joins j = none
  held : ∀ j ∉ l, m.held j = none
  counted : ∀ j ∉ l, m.counted j = none
  files : ∀ j ∉ l, m.files j = none

variable {q : (I → D) → Plan p τ} (fam : Family q) {e : Env p τ} {m : Member p τ} {l : List F}
/-- The digests that name a member's contexts, with their inputs. -/
def names (q : Plan p τ) (e : Env p τ) (m : Member p τ) :=
  (runOf q e m, fun i => (m.counted i).map (q.id (runOf q e m) i), countedCtx q e m,
    fun h => (m.files h).map (q.fileId (countedCtx q e m) h), echoCtx q e m)
def tallied (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : Member p τ := { m with
  tally := fun i => match m.held i with
    | some d => (#(said q e m x i d.1 true), (said q e m x i d.1 false).erase i) | none => (0, ∅) }
def answered (q : Plan p τ) (e : Env p τ) (m : Member p τ) : Out p τ :=
  if ∀ i, (m.tally i).2 = ∅ then settle q e m else
  plain { m with last := some .answer } (.run (runOf q e m)) (.answer fun j =>
    if j ∈ (m.tally e.me).2 ∧ #(m.tally e.me).2 ≤ p.f e.s then
      (parts q e m j).map fun y => (e.dealCoins (runOf q e m) j, y.2) else none)
theorem answer_eq (q : Plan p τ) (x : Inbox p τ) : answer q e m x = answered q e (tallied q e m x) := rfl
def coinOf (q : Plan p τ) (e : Env p τ) (x : Inbox p τ) : Option (F → p.Coin) :=
  q.decCoin e.s fun h => match x h with | some (.coin y, _) => y | _ => none
def colOf (q : Plan p τ) (e : Env p τ) (m : Member p τ) (x : Inbox p τ) : Option (F → Slice (F := F) τ) :=
  q.decCol e.s (dealers e m) fun h => match x h with | some (.gather y, _) => y | _ => none
include fam
theorem dec_names (h1 : ∀ j ∉ l, m.counted j = none) (h2 : ∀ j ∉ l, m.files j = none) :
    Dec Set.univ (2 * l.length + 3) fun h => names (q h) e m := by
  refine ((fam.run e.s m.joins).bind fun h₀ _ => (Dec.pi (m := 1) l
    (f := fun i h => (m.counted i).map ((q h).id ((q h₀).run e.s m.joins) i))
    (fun i _ => Dec.opt (fun d => (fam.id (_, i, d)).sub (Set.subset_univ _)) _) fun j c _ _ _ _ => by
      rw [h1 j c]; rfl).bind fun h₁ x₁ => ((fam.counted ((q h₀).run e.s m.joins,
        fun i => (m.counted i).map ((q h₁).id ((q h₀).run e.s m.joins) i))).sub (Set.subset_univ _)).bind
      fun h₂ x₂ => ?_).le (show 1 + (l.length * 1 + (1 + (l.length * 1 + 1))) ≤ _ by omega)
  generalize hc : (q h₂).counted ((q h₀).run e.s m.joins)
    (fun i => (m.counted i).map ((q h₁).id ((q h₀).run e.s m.joins) i)) = c
  refine (Dec.pi (m := 1) l (f := fun i h => (m.files i).map ((q h).fileId c i))
    (fun i _ => Dec.opt (fun d => (fam.fileId (_, i, d)).sub (Set.subset_univ _)) _) fun j c _ _ _ _ => by
      rw [h2 j c]; rfl).bind fun h₃ x₃ => ((fam.echoed (c, fun i => (m.files i).map ((q h₃).fileId c i))).sub
        (Set.subset_univ _)).of fun h x h' x' w => ?_
  have k {h} (x : h ∈ {h ∈ {h ∈ {h ∈ {h ∈ Set.univ | (q h).run e.s m.joins = (q h₀).run e.s m.joins} |
      (fun i => (m.counted i).map ((q h).id ((q h₀).run e.s m.joins) i)) =
        fun i => (m.counted i).map ((q h₁).id ((q h₀).run e.s m.joins) i)} | (q h).counted ((q h₀).run e.s m.joins)
          (fun i => (m.counted i).map ((q h₁).id ((q h₀).run e.s m.joins) i)) = c} |
      (fun i => (m.files i).map ((q h).fileId c i)) = fun i => (m.files i).map ((q h₃).fileId c i)}) :
      names (q h) e m = ((q h₀).run e.s m.joins, fun i => (m.counted i).map ((q h₁).id ((q h₀).run e.s m.joins) i), c,
        fun i => (m.files i).map ((q h₃).fileId c i),
        (q h).echoed c fun i => (m.files i).map ((q h₃).fileId c i)) := by
    obtain ⟨⟨⟨⟨-, a1⟩, a2⟩, a3⟩, a4⟩ := x
    simp only [names, echoCtx, countedCtx, runOf, a1, a2, a3, a4]
  rw [k x, k x']
  dsimp only at w
  rw [w]

theorem dec_settle (h1 : ∀ j ∉ l, m.held j = none) (h2 : ∀ j ∉ l, m.files j = none) :
    Dec Set.univ (2 * l.length + 3) fun h => settle (q h) e m := by
  refine (dec_names fam (e := e) (l := l) (m := { m with
      counted := fun i => ((m.held i).map (·.1)).filter fun _ => p.T e.s ≤ (m.tally i).1 ∧ (m.tally i).2 = ∅ })
    (fun j c => by dsimp only; rw [h1 j c]; rfl) h2).of fun h _ h' _ w => ?_
  simp only [names, Prod.mk.injEq] at w
  simp only [settle, w.2.2.1, w.2.2.2.2, (fam.same h h').fileOf w.1]

theorem dec_round (hm : Within l m) (hl : ∀ j ∈ p.committee e.s, j ∈ l) {x : Inbox p τ} (hx : ∀ j ∉ l, x j = none) :
    Dec Set.univ (l.length * l.length + 3 * l.length + 4) fun h => Session.round (q h) e m x := by
  have run (m : Member p τ) : Dec Set.univ 1 fun h => runOf (q h) e m := fam.run _ _
  have out {m : Member p τ} {j : F} (c : j ∉ l) : j ∉ members e m := fun k => c (hl j (mem_filter.1 k).1)
  unfold Session.round
  rcases m.last with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> dsimp only
  · exact .const fun h _ h' _ => by simp only [join, (fam.same h h').kem]
  · unfold deal
    generalize ({ m with last := some .deal, joins := _ } : Member p τ) = m
    refine (((run m).pair (fam.part none)).bind fun h₀ _ => (Dec.pi (m := 1) l
      (f := fun j h => (q h).part (parts (q h₀) e m j)) (fun j _ => (fam.part _).sub (Set.subset_univ _))
      fun j c h x h' x' => ?_).of fun h x h' x' w => ?_).le (by nlinarith)
    · rw [show parts (q h₀) e m j = none from if_neg fun k => out c (mem_erase.1 k).2,
        (Prod.mk.inj x.2).2, (Prod.mk.inj x'.2).2]
    · have r := (Prod.mk.inj x.2).1
      have r' := (Prod.mk.inj x'.2).1
      have s := fam.same h h'
      simp only [dealing, (fam.same h₀ h).parts r, (fam.same h₀ h').parts r', r, r', w, funext_iff.1 w, s.kem, s.nodes,
        s.sharing (r'.trans r.symm), s.check]
  · refine ((run m).bind fun h₀ _ => ((Dec.pi (m := 1) l
      (f := fun j h => ((x j).bind (·.2.1)).map fun y => (q h).part (some y))
      (fun j _ => Dec.opt (fun _ => (fam.part _).sub (Set.subset_univ _)) _) fun j c _ _ _ _ => by
        rw [hx j c]; rfl).pair (Dec.pi (m := 1) l (f := fun j h => ((x j).bind fun y => match y.1 with
        | .deal d => some d | _ => none).map fun d => (q h).id (runOf (q h₀) e m) j d)
      (fun j _ => Dec.opt (fun d => (fam.id (_, j, d)).sub (Set.subset_univ _)) _) fun j c _ _ _ _ => by
        rw [hx j c]; rfl)).of fun h y h' y' w => ?_).le (by nlinarith)
    have r := y'.2.trans y.2.symm
    have s := fam.same h h'
    obtain ⟨w1, w2⟩ := Prod.mk.inj w
    have k (i : F) : receive (q h') e m x i = receive (q h) e m x i ∧ ∀ o ∈ receive (q h) e m x i,
        (q h').id (runOf (q h) e m) i o.1.1 = (q h).id (runOf (q h) e m) i o.1.1 := by
      have a1 := congrFun w1 i
      have a2 := congrFun w2 i
      unfold receive
      rcases hi : x i with _ | ⟨b, o, c⟩
      · exact ⟨rfl, nofun⟩
      rw [hi] at a1 a2
      cases b
      case deal d =>
        have a3 : (q h').id (runOf (q h) e m) i d = (q h).id (runOf (q h) e m) i d := by
          rw [y.2]; exact Option.some.inj a2
        have a4 : o.filter (fun y => (q h').part (some y) = d.1 e.me) =
            o.filter fun y => (q h).part (some y) = d.1 e.me := by
          rcases o with _ | o
          · rfl
          · simp only [Option.filter_some, show (q h').part (some o) = (q h).part (some o) from Option.some.inj a1]
        dsimp only
        rw [a4, s.sharing r, s.checked r, s.kem]
        refine ⟨rfl, fun o ho => ?_⟩
        suffices o.1.1 = d by rw [this]; exact a3
        rw [Option.mem_def] at ho
        split_ifs at ho
        · cases ho; rfl
        · split at ho <;> cases ho <;> rfl
      all_goals exact ⟨rfl, nofun⟩
    simp only [Session.state, r, (k _).1]
    congr 3
    funext i
    rcases hi : receive (q h) e m x i with _ | o
    · rfl
    · simp only [Option.bind_some, (k i).2 o hi]
  · refine ((run m).bind fun h₀ _ => (Dec.pi (m := 1) l
      (f := fun j h => (m.held j).map fun d => (q h).id (runOf (q h₀) e m) j d.1)
      (fun j _ => Dec.opt (fun d : Dealing (F := F) τ × Option p.Row => (fam.id (_, j, d.1)).sub (Set.subset_univ _)) _)
      fun j c _ _ _ _ => by rw [hm.held j c]; rfl).bind fun h₁ y₁ => ?_).le (show 1 + (l.length * 1 + (2 * l.length + 3)) ≤ _ by nlinarith)
    have k {h} (y : h ∈ {h ∈ {h ∈ Set.univ | runOf (q h) e m = runOf (q h₀) e m} |
        (fun j => (m.held j).map fun d => (q h).id (runOf (q h₀) e m) j d.1) =
          fun j => (m.held j).map fun d => (q h₁).id (runOf (q h₀) e m) j d.1}) :
        tallied (q h) e m x = tallied (q h₁) e m x := by
      unfold tallied
      congr 1
      funext i
      have a := congrFun y.2 i
      rcases hi : m.held i with _ | d
      · rfl
      rw [hi] at a
      simp only [said, y.1.2, y₁.2, show (q h).id (runOf (q h₀) e m) i d.1 = _ from Option.some.inj a]
    refine ((dec_settle fam (e := e) (l := l) (m := tallied (q h₁) e m x)
      hm.held hm.files).sub (Set.subset_univ _)).of fun h y h' y' w => ?_
    have r : runOf (q h') e (tallied (q h₁) e m x) = runOf (q h) e (tallied (q h₁) e m x) := y'.1.2.trans y.1.2.symm
    simp only [answer_eq, k y, k y', answered, w, r, (fam.same h h').parts r]
  · refine ((run m).bind fun h₀ _ => (Dec.pi (m := l.length * 1) l
      (f := fun i h j => (((x i).bind fun y => match y.1 with | .answer a => a j | _ => none).bind fun r =>
        (m.joins j).map fun k => (((q h₀).kem.encaps k.1 r.1).1, r.2)).map fun y => (q h).part (some y))
      (fun i _ => Dec.pi l (fun j _ => Dec.opt (fun _ => (fam.part _).sub (Set.subset_univ _)) _)
        fun j c _ _ _ _ => by simp [hm.joins j c]) fun i c _ _ _ _ => by rw [hx i c]; rfl).bind
      fun h₁ y₁ => ?_).le (show 1 + (l.length * (l.length * 1) + (2 * l.length + 3)) ≤ _ by nlinarith)
    refine Dec.at (g := fun m h => settle (q h) e m) (fun h _ => dec_settle fam hm.held hm.files)
      fun h y h' y' => ?_
    have r := y'.1.2.trans y.1.2.symm
    have w := y'.2.trans y.2.symm
    have s := fam.same h h'
    congr 1
    funext i
    congr 1
    refine filter_congr fun j _ => not_congr (exists_congr fun d => and_congr_right fun _ => ?_)
    refine exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun u =>
      exists_congr fun k => and_congr_right fun a1 => and_congr_right fun a2 => and_congr_right fun a3 => ?_
    have := congrFun (congrFun w i) j
    simp only [a1, a2, a3, Option.bind_some, Option.map_some, Option.some.injEq] at this
    rw [s.checked r, s.kem, (fam.same h₀ h).kem, this]
  · unfold echo
    refine (Dec.at (g := fun m h => names (q h) e m) (a := fun h => { m with
      last := some .echo
      files := fun j => if j ∈ (q h).low (2 * p.f e.s + 1) (dom (p := p) e.s fun j => match x j with
          | some (.file y, _) => if j ∈ members e m ∧ dom (p := p) e.s y = missing e m then some y else none
          | _ => none) then match x j with
          | some (.file y, _) => if j ∈ members e m ∧ dom (p := p) e.s y = missing e m then some y else none
          | _ => none
        else none }) (fun h _ => dec_names fam hm.counted fun j c => by simp [hx j c])
      (fun h _ h' _ => by rw [(fam.same h h').low])).of (fun h _ h' _ w => ?_) |>.le (by nlinarith)
    simp only [names, Prod.mk.injEq] at w
    have := w.2.2.2.2
    rw [(fam.same h h').low] at this ⊢
    dsimp only
    split_ifs
    · rfl
    · exact congrArg (fun c => plain _ (.echoed c) .echo) this
  · refine ((dec_names fam (e := e) hm.counted hm.files).of fun h _ h' _ w => ?_).le (by nlinarith)
    simp only [names, Prod.mk.injEq] at w
    simp only [coin, w.2.2.2.2]
  · unfold spread
    refine (((dec_names fam (e := e) hm.counted hm.files).pair (fam.slice none)).bind fun h₀ _ => (Dec.pi (m := 1) l
      (f := fun j h => (coinOf (q h₀) e x).map fun W => (q h).slice (slices (q h₀) e m (W 0) j))
      (fun j _ => Dec.opt (fun _ => (fam.slice _).sub (Set.subset_univ _)) _)
      fun j c h y h' y' => ?_).of fun h y h' y' w => ?_).le (by nlinarith)
    · simp only [show ∀ g, slices (q h₀) e m g j = none from fun g => if_neg (out c),
        (Prod.mk.inj y.2).2, (Prod.mk.inj y'.2).2]
    · have a := (Prod.mk.inj (y'.2.trans y.2.symm)).1
      simp only [names, Prod.mk.injEq] at a
      rw [(fam.same h₀ h).decCoin, (fam.same h₀ h').decCoin]
      refine Option.map_congr fun W hW => ?_
      simp only [show coinOf (q h₀) e x = some W from hW, Option.map_some, funext_iff, Option.some.injEq] at w
      simp only [a.2.2.2.2, (fam.same h₀ h).slices, (fam.same h₀ h').slices, (fam.same h₀ h).shownOf,
        (fam.same h₀ h').shownOf, w]
  · refine (((dec_names fam (e := e) hm.counted hm.files).pair (Dec.pi (m := 1) l
      (f := fun j h => ((x j).bind (·.2.2)).map fun y => (q h).slice (some y))
      (fun j _ => Dec.opt (fun _ => fam.slice _) _) fun j c _ _ _ _ => by rw [hx j c]; rfl)).of
      fun h _ h' _ w => ?_).le (by nlinarith)
    obtain ⟨a, w⟩ := Prod.mk.inj w
    simp only [names, Prod.mk.injEq] at a
    have s := fam.same h h'
    simp only [gather, s.decShown, s.decCol, a.2.2.2.2]
    refine Option.bind_congr fun W _ => congrArg (fun c => plain _ _ (.gather (Option.map _ ((q h).decCol _ _ c))))
      (funext fun j => ?_)
    have := congrFun w j
    rcases hj : x j with _ | ⟨b, o, c⟩
    · rfl
    rw [hj] at this
    split
    · rename_i y _ c' he
      cases he
      rcases c with _ | c
      · rfl
      · simp only [Option.filter_some, show (q h').slice (some c) = (q h).slice (some c) from Option.some.inj this]
    · rfl
  · refine ((run m).bind fun h₀ _ => (Dec.opt (fun t => (fam.root t).sub (Set.subset_univ _))
      ((colOf (q h₀) e m x).bind fun W =>
        m.coin.map fun g => tableOf (q h₀) e m g ((q h₀).unflat e.s (dealers e m) fun l => W (-((l.val : F) + 1))))).of
      fun h y h' y' w => ?_).le (by nlinarith)
    unfold «show»
    rw [(fam.same h₀ h).decCol, (fam.same h₀ h').decCol, (fam.same h₀ h).unflat, (fam.same h₀ h').unflat]
    refine Option.bind_congr fun W hW => Option.bind_congr fun g hg => ?_
    simp only [show colOf (q h₀) e m x = some W from hW, hg, Option.bind_some, Option.map_some, Option.some.injEq] at w
    simp only [tableOf, y.2, y'.2] at w ⊢
    rw [w]
  · exact .const fun _ _ _ _ => rfl

end Refine.Seed.SessionTop.Proof.Cells
