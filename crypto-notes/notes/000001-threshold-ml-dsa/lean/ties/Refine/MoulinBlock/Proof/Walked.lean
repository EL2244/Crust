import Refine.MoulinBlock.Statement.Walked
import Refine.MoulinBlock.Proof.Engine.Path
import Refine.MoulinBlock.Proof.Program.Model
import Block.Joined.Proof.Names.Run
import Block.Joined.Proof.Placing.Ok
/-! # The rounds of the program lie on the path of the model's party -/
noncomputable section
namespace Refine.MoulinBlock.Met
open Classical Common _root_.Moulin
open _root_.Block.Joined.Layout (placing steps View Placing)
open _root_.MoulinBlock.Engine (Setup Scene Party Got Sent Form Var Results Heard)
open _root_.Block.Joined.Names (inside form_inside within_mono within_steps card_lab)
open _root_.Block.Joined.Placing (placingOk)
variable {G : Setup}
set_option maxRecDepth 4000

/-- Rounds that open no toss, list nothing and read the opened values alone. -/
def Plain : _root_.MoulinBlock.Engine.Rounds G (Option Results) → Prop
  | .done _ => True
  | .step toss say _ k => toss = false ∧ say = false ∧ (∀ h : Heard G, k h = k ⟨0, 0, h.v⟩) ∧ ∀ h, Plain (k h)
theorem plain_steps (P : Placing) : ∀ f n (V : View), Plain (steps (G := G) P none f n V)
  | 0, _, _ => trivial
  | f + 1, n, V => by
    rw [steps]
    refine ⟨rfl, by simp, fun h => if_congr (by simp) rfl rfl, fun h => ?_⟩
    dsimp only
    split_ifs
    exacts [plain_steps P f _ _, trivial]
theorem walk_path {β ω : Type} {read : List (Form × Fp) → ω} {D : Scene G} {j σ given least} {keep : Results → β} (hl : least = true ↔ ∀ i ∈ D.t.old, j ≤ i) {s₀}
    (F : _root_.MoulinBlock.Engine.Rounds G (Option Results)) : Plain F → ∀ {ok n}, F.Within ok n → ∀ s₁ heard tr out,
    Goes (Runs.walk read (.party σ least) keep F (s₀ ++ s₁)) tr out → ∀ rs : List (Got G), rs.map (·.body.vals) = tr.map (·.2) →
    ∃ o h seen, ∃ ms : List (Sent G), out = (keep o, read (s₀ ++ seen)) ∧ ms.map (·.body.vals) = tr.map (·.1) ∧ seen.length ≤ s₁.length + n ∧
      Engine.Path (D.shows j σ given F heard s₁).run (ms.zip rs) (some (some o, h, seen)) := by
  induction F with
  | done b =>
    intro _ ok n _ s₁ heard tr out go rs _
    rcases b with _ | o <;> rw [Runs.walk] at go <;> cases go
    exact ⟨o, heard, s₁, [], rfl, rfl, by omega, .ret _⟩
  | step toss say v k ih =>
    rintro ⟨rfl, rfl, same, plain⟩ ok n ⟨few, -, within⟩ s₁ heard tr out go rs hrs
    rw [Runs.walk] at go
    cases go with
    | @round _ _ y t _ len go =>
      obtain ⟨r, rs, rfl, rfl, hr⟩ : ∃ r l, rs = r :: l ∧ r.body.vals = y ∧ l.map (·.body.vals) = t.map (·.2) := by
        rcases rs with _ | ⟨r, l⟩
        · cases hrs
        · exact ⟨r, l, rfl, (List.cons.inj hrs).1, (List.cons.inj hrs).2⟩
      dsimp only at go
      rw [List.append_assoc] at go
      obtain ⟨o, h, seen, ms, e, hm, le, path⟩ := ih _ (plain _) (within _) _ ⟨heard.g, heard.y, r.body.vals⟩ _ _ go rs hr
      have shares : v.map (D.share j σ) = v.map (Holder.party σ least).share :=
        List.map_congr_left fun f _ => congrArg (f.on σ + ·) (if_congr hl.symm rfl rfl)
      refine ⟨o, h, seen, { body := { vals := v.map (D.share j σ), y := Pi.single j 0 } } :: ms, e, by simp [hm, shares],
        by rw [List.length_append, List.length_zip] at le; omega, ?_⟩
      rw [Scene.shows]
      simp only [Bool.false_eq_true, false_and, if_false]
      refine Engine.Path.step (t := [_]) (.send r (.ret _)) (Engine.pass ⟨by simpa using len.ge, False.elim⟩ ?_)
      rw [same]
      exact path
theorem least_iff {D : Scene G} {j σ} (S : Sits D j σ) : decide (σ.place = 0) = true ↔ ∀ i ∈ D.t.old, j ≤ i := by
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 S.place
  have up : (Engine.signers D).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have mem {i} : i ∈ D.t.old ↔ i ∈ Engine.signers D := (Finset.mem_sort _).symm
  rw [decide_eq_true_iff]
  refine ⟨fun z i hi => ?_, fun h => by_contra fun z => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem (mem.1 hi)
    rcases Nat.eq_zero_or_pos n with rfl | p
    · exact (e.symm.trans (by simp [z])).le
    · exact e ▸ (List.pairwise_iff_getElem.1 up _ _ lt hn (by omega)).le
  · exact absurd (e ▸ List.pairwise_iff_getElem.1 up 0 _ (by omega) lt (by omega)) (h _ (mem.2 (List.getElem_mem _))).not_gt
theorem mem_listed {ι α : Type} {i : Fintype ι} {g : ι → α} {f} (h : f ∈ @_root_.MoulinUnaided.Layout.listed ι α i g) : ∃ x, g x = f := by
  obtain ⟨x, e⟩ := List.mem_ofFn.1 h
  exact ⟨_, e⟩
attribute [local irreducible] _root_.MoulinUnaided.Layout.listed in
theorem held_outs (P : Placing) (V : View) : (V.outs P).held = _root_.MoulinUnaided.Layout.listed (P.form V.k ∘ V.held) := rfl
/-- Rounds whose forms and outputs read the slots of the session alone. -/
def Inner (P : Placing) : _root_.MoulinBlock.Engine.Rounds G (Option Results) → Prop
  | .done o => ∀ x ∈ o, ∀ f ∈ x.held, f ∈ inside P
  | .step _ _ v k => (∀ f ∈ v, f ∈ inside P) ∧ ∀ h, Inner P (k h)
theorem inner_steps {P : Placing} {k} (hP : P.Ok k) : ∀ f n (V : View), V.k = k → Inner P (steps (G := G) P none f n V)
  | 0, _, V, hk => fun _ e f hf => by
    obtain rfl := Option.some.inj e
    rw [held_outs] at hf
    obtain ⟨i, rfl⟩ := mem_listed hf
    exact hk ▸ form_inside hP _
  | f + 1, n, V, hk => by
    rw [steps]
    refine ⟨fun y hy => ?_, fun h => ?_⟩
    · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact hk ▸ form_inside hP _
    · dsimp only
      split_ifs
      exacts [inner_steps hP f _ _ hk, nofun]
theorem share_eq {k} {σ τ : Var → Fp} (h : ∀ v, Inside k v → τ v = σ v) (least) {f : Form} (hf : f ∈ inside (placing k)) :
    (Holder.party σ least).share f = (Holder.party τ least).share f := by
  have each (v) : f.1 v * σ v = f.1 v * τ v := by
    by_cases z : f.1 v = 0
    · rw [z, zero_mul, zero_mul]
    · rw [h v (by have := hf v z; rcases v with v | v; exacts [this, this.trans_eq (List.length_map _)])]
  simp only [Holder.share, _root_.MoulinBlock.Engine.Form.on, each]
attribute [local irreducible] kept told in
theorem blockOf_eq [Grade] {h h' : Holder} {o : Results} (l : h.least = h'.least) (e : o.held.map h.share = o.held.map h'.share) :
    Runs.blockOf h o = Runs.blockOf h' o := by
  have e : kept h o = kept h' o := by unfold kept; rw [e]
  unfold Runs.blockOf Runs.masksOf Runs.keyRows Runs.attemptOf rowsOf
  rw [l, e]
theorem walk_eq {β ω P} {read : List (Form × Fp) → ω} {h h' : Holder} {keep keep' : Results → β} (e : ∀ f ∈ inside P, h.share f = h'.share f)
    (ek : ∀ o, o.held.map h.share = o.held.map h'.share → keep o = keep' o) (F : _root_.MoulinBlock.Engine.Rounds G (Option Results)) :
    Inner P F → ∀ seen, Runs.walk read h keep F seen = Runs.walk read h' keep' F seen := by
  induction F with
  | done b =>
    intro i seen
    rcases b with _ | o
    · rfl
    · rw [Runs.walk, Runs.walk, ek o (List.map_congr_left fun f hf => e f (i o rfl f hf))]
  | step toss say v k ih =>
    intro i seen
    rw [Runs.walk, Runs.walk]
    exact congrArg₂ _ (List.map_congr_left fun f hf => e f (i.1 f hf)) (funext fun y => ih _ (i.2 _) _)
theorem run_facts (k r x g y) : let F := ((placing k).layout (G := G) k r none).run x g y
    Plain F ∧ Inner (placing k) F ∧ F.Within (· ∈ inside (placing k)) 8388608 := by
  show Plain (if _ then _ else _) ∧ Inner _ (if _ then _ else _) ∧ _root_.MoulinBlock.Engine.Rounds.Within _ (if _ then _ else _) _
  split_ifs
  · exact ⟨plain_steps _ _ _ _, inner_steps (placingOk k) _ _ _ rfl, within_mono (within_steps (placingOk k) _ _ _ _ rfl)
      ((Finset.card_le_univ _).trans (card_lab.trans_le (by norm_num)))⟩
  · exact ⟨trivial, nofun, trivial⟩
theorem walked : Walked := fun G D j σ O t a b x τ given g ω read tr out S L signs same => by
  intro least go rs hrs
  have e : D.L.run (Runs.cells x) g D.c1.2 = rounds G (_root_.MoulinUnaided.Joined.rowOf Grade.size) (Runs.cells x) (signsIn O t) := by
    rw [L, signs]
    exact if_congr Iff.rfl (Runs.steps_toss _ _ _ _ (Prog.view₀ .block _ (Runs.cells x) (signsIn O t)) rfl) rfl
  rw [e]
  obtain ⟨p, i, w⟩ := run_facts (G := G) .block (_root_.MoulinUnaided.Joined.rowOf Grade.size) (Runs.cells x) 0 (signsIn O t)
  have walk := walk_eq (read := read) (h := Runs.holder (some (a, b, least))) (h' := .party τ least) (keep := (Runs.blockOf (Runs.holder (some (a, b, least))) ·))
    (keep' := (Runs.blockOf (.party τ least) ·)) (fun f hf => share_eq same least hf)
    (fun o e => blockOf_eq (by rw [Runs.holder]; rfl) e) _ i (first .block (Runs.cells x))
  unfold Runs.blockRun at go
  dsimp only at go
  rw [walk] at go
  obtain ⟨o, h, seen, ms, e1, e2, e3, e4⟩ := walk_path (given := given) (s₀ := first .block (Runs.cells x)) (least_iff S) _ p w [] ⟨g, 0, []⟩ tr out
    (by rw [List.append_nil]; exact go) rs hrs
  exact ⟨o, h, seen, ms, e1, e2, e3.trans_eq (Nat.zero_add _), e4⟩
end Refine.MoulinBlock.Met
