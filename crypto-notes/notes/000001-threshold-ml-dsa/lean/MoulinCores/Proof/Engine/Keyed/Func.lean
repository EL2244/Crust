import SeedEngine.Statement.Ideal
import Common.Tools.OracleTable

/-! # Names, runs and last digests at the functionality, as one who sees its calls can follow them -/
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinCores.Run.Follow
open Common Finset Function Classical SeedEngine SeedEngine.Setting
variable {G : Setting} [G.Chosen] (X : G.Profile) (M : G.Program → G.Matching)

/-- The request `x` has passed with the last digest `g`. -/
def Dug (f : G.Func) (x : G.Name) (g : G.Dg) : Prop := ∃ rid B y, f.records rid = some B ∧ B.x = x ∧ B.first = some (g, y)
/-- A run that waits for its verdict, under the name `rid`. -/
def Runs (s : G.Stand) (rid : G.Dg) : Prop := s = .joined rid ∨ ∃ r, s = .going rid r
variable (G) in
/-- The runs that wait, the digests of first verdicts, the requests of starts, and the number of salts. -/
structure Seen where
  «open» : Set (G.H × ℕ)
  judged : G.H → ℕ → Option G.Dg
  began : G.H → ℕ → Option G.Name
  salts : G.H → ℕ
def Seen.see (t : Seen G) : (c : G.Both) → Both.Ans G c → Seen G
  | .inl (.draw j), some _ => { t with salts := update t.salts j (t.salts j + 1) }
  | .inl (.start j x _), some y => { t with «open» := insert (j, y.2) t.open, began := put t.began j y.2 (some x) }
  | .inr (.judge j m o), _ => if (j, m) ∈ t.open then { t with «open» := t.open \ {(j, m)}, judged := put t.judged j m (o.map (·.1)) } else t
  | _, _ => t
structure Sound (u : G.Func × G.oracle.σ) (t : Seen G) : Prop where
  name : ∀ rid B, u.1.records rid = some B → u.2 (.name B.x) = some rid
  made : ∀ rid B g y, u.1.records rid = some B → B.first = some (g, y) → u.1.made g ≠ none
  one : ∀ rid rid' B B' g y y', u.1.records rid = some B → u.1.records rid' = some B' → B.first = some (g, y) → B'.first = some (g, y') → rid = rid'
  runs : ∀ j m rid, Runs (u.1.stand j m) rid → (j, m) ∈ t.open ∧ ∃ B, u.1.records rid = some B ∧ t.began j m = some B.x
  «open» : ∀ j m, (j, m) ∈ t.open → ∃ rid, Runs (u.1.stand j m) rid
  passed : ∀ j m o, u.1.stand j m = .passed o → t.judged j m = some o.digest ∧ ∃ x, t.began j m = some x ∧ Dug u.1 x o.digest
  fresh : ∀ j m, t.began j m ≠ none → m < u.1.count j ∨ m = u.1.count j ∧ u.1.salt j = none
  salts : t.salts = u.1.count

variable {X M} {u u' : G.Func × G.oracle.σ} {t : Seen G}
theorem put_apply {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  by_cases e : j = i <;> simp [put, e, update_apply]
/-- **A request has one last digest, and a last digest one request.** -/
theorem Sound.same (h : Sound u t) {x g g'} (a : Dug u.1 x g) (b : Dug u.1 x g') : g = g' := by
  obtain ⟨rid, B, y, e, rfl, f⟩ := a
  obtain ⟨rid', B', y', e', z, f'⟩ := b
  obtain rfl : rid = rid' := Option.some.inj ((h.name _ _ e).symm.trans (z ▸ h.name _ _ e'))
  cases e.symm.trans e'
  exact (Prod.mk.inj (Option.some.inj (f.symm.trans f'))).1
theorem Sound.apart (h : Sound u t) {x x' g} (a : Dug u.1 x g) (b : Dug u.1 x' g) : x = x' := by
  obtain ⟨rid, B, y, e, rfl, f⟩ := a
  obtain ⟨rid', B', y', e', rfl, f'⟩ := b
  obtain rfl := h.one _ _ _ _ _ _ _ e e' f f'
  cases e.symm.trans e'
  rfl

/-- A step that keeps requests, first passes, salts and the names of runs. -/
structure Small (u u' : G.Func × G.oracle.σ) : Prop where
  table : ∀ z v, u.2 z = some v → u'.2 z = some v
  records : ∀ rid, (u'.1.records rid).map (fun B => (B.x, B.first)) = (u.1.records rid).map fun B => (B.x, B.first)
  made : u'.1.made = u.1.made
  count : u'.1.count = u.1.count
  salt : ∀ j, u.1.salt j = none → u'.1.salt j = none
  stand : ∀ j m, u'.1.stand j m = u.1.stand j m ∨ ∃ rid, Runs (u.1.stand j m) rid ∧ Runs (u'.1.stand j m) rid
theorem Runs.eq {s : G.Stand} {a b} (h : Runs s a) (h' : Runs s b) : a = b := by
  rcases h with rfl | ⟨_, rfl⟩ <;> rcases h' with h | ⟨_, h⟩ <;> cases h <;> rfl
theorem Small.back (k : Small u u') {rid B} (e : u'.1.records rid = some B) : ∃ B₀, u.1.records rid = some B₀ ∧ B₀.x = B.x ∧ B₀.first = B.first := by
  have := k.records rid
  rw [e] at this
  obtain ⟨B₀, a, b⟩ := Option.map_eq_some_iff.1 this.symm
  exact ⟨B₀, a, (Prod.mk.inj b).1, (Prod.mk.inj b).2⟩
theorem Small.forth (k : Small u u') {rid B} (e : u.1.records rid = some B) : ∃ B', u'.1.records rid = some B' ∧ B'.x = B.x ∧ B'.first = B.first := by
  have := k.records rid
  rw [e] at this
  obtain ⟨B₀, a, b⟩ := Option.map_eq_some_iff.1 this
  exact ⟨B₀, a, (Prod.mk.inj b).1, (Prod.mk.inj b).2⟩
theorem Small.dug (k : Small u u') {x g} : Dug u.1 x g → Dug u'.1 x g := fun ⟨rid, _, y, e, a, b⟩ =>
  let ⟨B', e', a', b'⟩ := k.forth e; ⟨rid, B', y, e', a'.trans a, b'.trans b⟩
theorem Sound.small (h : Sound u t) (k : Small u u') : Sound u' t where
  name rid B e := let ⟨_, e₀, a, _⟩ := k.back e; k.table _ _ (a ▸ h.name _ _ e₀)
  made rid B g y e f := let ⟨_, e₀, _, b⟩ := k.back e; k.made ▸ h.made _ _ _ _ e₀ (b.trans f)
  one rid rid' B B' g y y' e e' f f' :=
    let ⟨_, e₀, _, b⟩ := k.back e; let ⟨_, e₁, _, b'⟩ := k.back e'; h.one _ _ _ _ _ _ _ e₀ e₁ (b.trans f) (b'.trans f')
  runs j m rid r := by
    have : Runs (u.1.stand j m) rid := (k.stand j m).elim (· ▸ r) fun ⟨_, a, b⟩ => b.eq r ▸ a
    obtain ⟨a, B, e, b⟩ := h.runs j m rid this
    obtain ⟨B', e', x, -⟩ := k.forth e
    exact ⟨a, B', e', x ▸ b⟩
  «open» j m o := let ⟨rid, r⟩ := h.open j m o; (k.stand j m).elim (fun e => ⟨rid, e ▸ r⟩) fun ⟨rid, _, b⟩ => ⟨rid, b⟩
  passed j m o e := by
    have : u.1.stand j m = .passed o := (k.stand j m).elim (·.symm.trans e) fun ⟨_, _, b⟩ => by rw [e] at b; rcases b with b | ⟨_, b⟩ <;> cases b
    obtain ⟨a, x, b, c⟩ := h.passed j m o this
    exact ⟨a, x, b, k.dug c⟩
  fresh j m e := k.count ▸ (h.fresh j m e).imp_right (And.imp_right (k.salt j))
  salts := h.salts.trans k.count.symm
theorem Small.refl (u : G.Func × G.oracle.σ) : Small u u := ⟨fun _ _ h => h, fun _ => rfl, rfl, rfl, fun _ h => h, fun _ _ => .inl rfl⟩
/-- A new record with the request and the first pass of the old one. -/
theorem note_records {f : G.Func} {rid B B'} (e : f.records rid = some B) (a : B'.x = B.x) (b : B'.first = B.first) (r) :
    ((f.note rid B').records r).map (fun B => (B.x, B.first)) = (f.records r).map fun B => (B.x, B.first) := by
  by_cases z : r = rid
  · subst z; simp [Func.note, e, a, b]
  · simp [Func.note, z]
theorem ro_keeps {z T r} (hr : r ∈ (G.oracle.answer z T).support) (z' v) (e : T z' = some v) : r.2 z' = some v := by
  obtain ⟨a, b⟩ := mem_ro _ hr
  rw [a]
  by_cases w : z' = z
  · subst w; exact (update_self ..).trans (congrArg some (b v e))
  · exact (update_of_ne w ..).trans e

/-- What a step gives: the invariant, passes that stay, and the facts on starts and results. -/
structure Stepped (u : G.Func × G.oracle.σ) (t : Seen G) (c : G.Both) (r : Both.Ans G c × G.Func × G.oracle.σ) : Prop where
  sound : Sound r.2 (t.see c r.1)
  dug : ∀ x g, Dug u.1 x g → Dug r.2.1 x g
theorem mem_answer {c r} (hr : r ∈ ((func X M).answer c u).support) : ((r.1, r.2.1), r.2.2) ∈
    (lawWith G.oracle.answer ((fun | .inl c => user X c | .inr c => adversary M c : (c : G.Both) → G.Func → Prog G.Hash (Hash.Ans G) (Both.Ans G c × G.Func)) c u.1) u.2).support := by
  obtain ⟨x, a, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact a
theorem result_eq {j m r} (hr : r ∈ ((func X M).answer (.inl (.result j m)) u).support) :
    r.2 = u ∧ ∀ o, r.1 = some o → u.1.stand j m = .passed o := by
  have := mem_lawWith_pure.1 (mem_answer hr)
  obtain ⟨a, b⟩ := Prod.mk.inj this
  obtain ⟨a, c⟩ := Prod.mk.inj a
  refine ⟨Prod.ext c b, fun o e => ?_⟩
  rw [e] at a
  split at a
  · next h => cases a; exact h
  · cases a
/-- A start that is taken runs under the number of the newest salt, on which nothing has started. -/
theorem start_eq (h : Sound u t) {j x v r} (hr : r ∈ ((func X M).answer (.inl (.start j x v)) u).support) {y} (e : r.1 = some y) :
    y.2 = t.salts j ∧ t.began j y.2 = none := by
  have hr := mem_answer hr
  simp only [user] at hr
  split at hr
  · cases e.symm.trans (Prod.mk.inj (Prod.mk.inj (mem_lawWith_pure.1 hr)).1).1
  split_ifs at hr with f
  · obtain ⟨a, -, hr⟩ := mem_lawWith_seq.1 hr
    have := (Prod.mk.inj (mem_lawWith_pure.1 hr)).1
    split_ifs at this
    · obtain rfl : y = (a.1, u.1.count j) := Option.some.inj (e.symm.trans (Prod.mk.inj this).1)
      refine ⟨(congrFun h.salts j).symm, by_contra fun z => ?_⟩
      rcases h.fresh j _ z with z | z
      exacts [lt_irrefl _ z, by have := f.2.1; rw [z.2] at this; cases this]
    · cases e.symm.trans (Prod.mk.inj this).1
  · cases e.symm.trans (Prod.mk.inj (Prod.mk.inj (mem_lawWith_pure.1 hr)).1).1

theorem step_draw (h : Sound u t) {j r} (hr : r ∈ ((func X M).answer (.inl (.draw j)) u).support) : Stepped u t (.inl (.draw j)) r := by
  have hr := mem_answer hr
  simp only [user] at hr
  obtain ⟨a, f, T⟩ := r
  split_ifs at hr
  · obtain ⟨⟨b, T'⟩, hb, e⟩ := mem_lawWith_map.1 hr
    obtain rfl : T' = u.2 := (mem_lawWith_sample.1 hb).2
    cases e
    refine ⟨⟨h.name, h.made, h.one, h.runs, h.open, h.passed, fun l m e => ?_, ?_⟩, fun _ _ z => z⟩
    · have := h.fresh l m e
      by_cases w : l = j
      · subst w; exact .inl (by simp only [update_self]; omega)
      · simpa only [update_of_ne w] using this
    · show update t.salts j (t.salts j + 1) = _
      rw [h.salts]
  · cases mem_lawWith_pure.1 hr
    exact ⟨h, fun _ _ z => z⟩
theorem step_start (h : Sound u t) {j x v r} (hr : r ∈ ((func X M).answer (.inl (.start j x v)) u).support) : Stepped u t (.inl (.start j x v)) r := by
  have new := @start_eq _ _ X M u t h j x v r hr
  have hr := mem_answer hr
  simp only [user] at hr
  obtain ⟨a, f, T⟩ := r
  split at hr
  · cases mem_lawWith_pure.1 hr; exact ⟨h, fun _ _ z => z⟩
  rename_i y _
  split_ifs at hr with fits
  swap
  · cases mem_lawWith_pure.1 hr; exact ⟨h, fun _ _ z => z⟩
  obtain ⟨⟨rid, T'⟩, hT, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at hT
  have keeps := ro_keeps hT
  have named : T' (.name x) = some rid := (congrFun (mem_ro _ hT).1 _).trans (update_self ..)
  obtain ⟨e, rfl⟩ := Prod.mk.inj (mem_lawWith_pure.1 hr)
  dsimp only at e keeps
  have less (l) (z : u.1.salt l = none) : update u.1.salt j none l = none := by by_cases w : l = j <;> simp [w, update_apply, z]
  split_ifs at e with ok
  swap
  · cases e
    have k : Small u ({ u.1 with salt := update u.1.salt j none }, T) := ⟨keeps, fun _ => rfl, rfl, rfl, less, fun _ _ => .inl rfl⟩
    exact ⟨h.small k, fun _ _ => k.dug⟩
  generalize hB : (u.1.records rid).getD _ = B at e ok
  cases e
  obtain ⟨-, none⟩ := new rfl
  dsimp only at none
  have old (r B₀) (e : u.1.records r = some B₀) : ∃ B', update u.1.records rid (some { B with priv := update B.priv j (some v) }) r = some B' ∧
      B'.x = B₀.x ∧ B'.first = B₀.first := by
    by_cases w : r = rid
    · subst w; rw [e] at hB; cases hB; exact ⟨_, update_self .., rfl, rfl⟩
    · exact ⟨B₀, (update_of_ne w ..).trans e, rfl, rfl⟩
  have back (r B') (e : update u.1.records rid (some { B with priv := update B.priv j (some v) }) r = some B') :
      (∃ B₀, u.1.records r = some B₀ ∧ B'.x = B₀.x ∧ B'.first = B₀.first) ∨ r = rid ∧ B'.x = x ∧ B'.first = .none := by
    by_cases w : r = rid
    · subst w
      cases (update_self ..).symm.trans e
      rcases z : u.1.records r with _ | B₀ <;> rw [z] at hB <;> cases hB
      exacts [.inr ⟨rfl, rfl, rfl⟩, .inl ⟨_, rfl, rfl, rfl⟩]
    · exact .inl ⟨B', (update_of_ne w ..).symm.trans e, rfl, rfl⟩
  have dug (x g) : Dug u.1 x g → Dug _ x g := fun ⟨r, B₀, y, e, a, b⟩ => let ⟨B', e', a', b'⟩ := old r B₀ e
    (⟨r, B', y, e', a'.trans a, b'.trans b⟩ : Dug { ({ u.1 with salt := update u.1.salt j .none } : G.Func).note rid { B with priv := update B.priv j (some v) } with
      stand := put u.1.stand j (u.1.count j) (.joined rid) } x g)
  refine ⟨⟨fun r B' e => ?_, fun r B' g y e f => ?_, fun r r' B₁ B₂ g y y' e e' f f' => ?_, fun l m r z => ?_, fun l m z => ?_, fun l m o z => ?_,
    fun l m z => ?_, h.salts⟩, dug⟩
  · rcases back r B' e with ⟨_, e₀, a, -⟩ | ⟨rfl, a, -⟩
    exacts [keeps _ _ (a ▸ h.name _ _ e₀), a ▸ named]
  · rcases back r B' e with ⟨_, e₀, -, a⟩ | ⟨-, -, a⟩
    exacts [h.made _ _ _ _ e₀ (a.symm.trans f), by cases a.symm.trans f]
  · rcases back r B₁ e with ⟨_, e₀, -, a⟩ | ⟨-, -, a⟩
    swap
    · cases a.symm.trans f
    rcases back r' B₂ e' with ⟨_, e₁, -, b⟩ | ⟨-, -, b⟩
    exacts [h.one _ _ _ _ _ _ _ e₀ e₁ (a.symm.trans f) (b.symm.trans f'), by cases b.symm.trans f']
  all_goals simp only [Seen.see, put_apply] at z ⊢
  all_goals by_cases w : l = j ∧ m = u.1.count j
  · rw [if_pos w] at z ⊢
    obtain rfl : r = rid := z.eq (.inl rfl)
    exact ⟨.inl (Prod.ext w.1 w.2), { B with priv := update B.priv j (some v) }, by simp only [Func.note, update_self], congrArg some ok.1.symm⟩
  · rw [if_neg w] at z ⊢
    obtain ⟨a, B₀, e, b⟩ := h.runs l m r z
    obtain ⟨B', e', c, -⟩ := old r B₀ e
    exact ⟨.inr a, B', e', c ▸ b⟩
  · rw [if_pos w]; exact ⟨rid, .inl rfl⟩
  · rw [if_neg w]; exact h.open l m (z.resolve_left fun y => w (Prod.mk.inj y))
  · rw [if_pos w] at z; cases z
  · rw [if_neg w] at z ⊢
    obtain ⟨a, x', b, c⟩ := h.passed l m o z
    exact ⟨a, x', b, dug _ _ c⟩
  · exact .inr ⟨w.1 ▸ w.2, by rw [w.1]; exact update_self ..⟩
  · rw [if_neg w] at z
    exact (h.fresh l m z).imp_right (And.imp_right (less l))
/-- A verdict on a run that waits ends the wait. -/
theorem Sound.close (h : Sound u t) {j m o} {f : G.Func} {s} (e : f.stand = put u.1.stand j m s) (count : f.count = u.1.count) (salt : f.salt = u.1.salt)
    (ext : ∀ r B, u.1.records r = some B → ∃ B', f.records r = some B' ∧ B'.x = B.x ∧ (B.first ≠ none → B'.first = B.first))
    (name : ∀ r B, f.records r = some B → u.2 (.name B.x) = some r) (made : ∀ r B g y, f.records r = some B → B.first = some (g, y) → f.made g ≠ none)
    (one : ∀ r r' B B' g y y', f.records r = some B → f.records r' = some B' → B.first = some (g, y) → B'.first = some (g, y') → r = r')
    (hs : s = .over ∨ ∃ out x, s = .passed out ∧ o = some out.digest ∧ t.began j m = some x ∧ Dug f x out.digest) :
    Sound (f, u.2) { t with «open» := t.open \ {(j, m)}, judged := put t.judged j m o } ∧ ∀ x g, Dug u.1 x g → Dug f x g := by
  have dug (x g) : Dug u.1 x g → Dug f x g := fun ⟨r, B₀, y, e, a, b⟩ => let ⟨B', e', a', b'⟩ := ext r B₀ e
    ⟨r, B', y, e', a'.trans a, (b' (by simp [b])).trans b⟩
  refine ⟨⟨name, made, one, fun l n r z => ?_, fun l n z => ?_, fun l n out z => ?_, fun l n z => count ▸ salt ▸ h.fresh l n z, h.salts.trans count.symm⟩, dug⟩
  all_goals simp only [e, put_apply] at z ⊢
  · split_ifs at z with w
    · rcases hs with rfl | ⟨_, _, rfl, -⟩ <;> rcases z with z | ⟨_, z⟩ <;> cases z
    · obtain ⟨a, B₀, e, b⟩ := h.runs l n r z
      obtain ⟨B', e', c, -⟩ := ext r B₀ e
      exact ⟨⟨a, fun y => w (Prod.mk.inj y)⟩, B', e', c ▸ b⟩
  · rw [if_neg fun w => z.2 (Prod.ext w.1 w.2)]; exact h.open l n z.1
  · split_ifs at z ⊢ with w
    · obtain ⟨rfl, rfl⟩ := w
      rcases hs with rfl | ⟨_, x, rfl, a, b, c⟩ <;> cases z
      exact ⟨a, x, b, c⟩
    · obtain ⟨a, x', b, c⟩ := h.passed l n out z
      exact ⟨a, x', b, dug _ _ c⟩
theorem step_judge (h : Sound u t) {j m o r} (hr : r ∈ ((func X M).answer (.inr (.judge j m o)) u).support) : Stepped u t (.inr (.judge j m o)) r := by
  have hr := mem_lawWith_pure.1 (mem_answer hr)
  obtain ⟨a, f, T⟩ := r
  obtain ⟨e, rfl⟩ := Prod.mk.inj hr
  replace e := (Prod.mk.inj e).2
  dsimp only at e
  have fail {rid} (z : Runs (u.1.stand j m) rid) (e : f = { u.1 with stand := put u.1.stand j m .over }) : Stepped u t (.inr (.judge j m o)) (a, f, u.2) := by
    subst e
    have := h.close (o := o.map (·.1)) (f := { u.1 with stand := put u.1.stand j m .over }) rfl rfl rfl (fun _ B e => ⟨B, e, rfl, fun _ => rfl⟩)
      h.name h.made h.one (.inl rfl)
    exact ⟨by simp only [Seen.see, if_pos (h.runs _ _ _ z).1]; exact this.1, this.2⟩
  have idle (z : ∀ rid, ¬ Runs (u.1.stand j m) rid) (e : f = u.1) : Stepped u t (.inr (.judge j m o)) (a, f, u.2) := by
    subst e
    exact ⟨by simp only [Seen.see, if_neg fun y => let ⟨rid, y⟩ := h.open j m y; z rid y]; exact h, fun _ _ z => z⟩
  rcases hs : u.1.stand j m with _ | rid | ⟨rid, n⟩ | _ | _ <;> rw [hs] at e
  · exact idle (by rw [hs]; rintro _ (z | ⟨_, z⟩) <;> cases z) (by rcases o with _ | ⟨_, _, _, _⟩ <;> exact e)
  · exact fail (rid := rid) (.inl hs) (by rcases o with _ | ⟨_, _, _, _⟩ <;> exact e)
  rotate_left
  · exact idle (by rw [hs]; rintro _ (z | ⟨_, z⟩) <;> cases z) (by rcases o with _ | ⟨_, _, _, _⟩ <;> exact e)
  · exact idle (by rw [hs]; rintro _ (z | ⟨_, z⟩) <;> cases z) (by rcases o with _ | ⟨_, _, _, _⟩ <;> exact e)
  have z : Runs (u.1.stand j m) rid := .inr ⟨n, hs⟩
  rcases o with _ | ⟨g, v, got, y⟩
  · exact fail z e
  obtain ⟨op, B, hB, began⟩ := h.runs _ _ _ z
  simp only [hB] at e
  split at e
  swap
  · exact fail z e
  split_ifs at e with ok
  swap
  · exact fail z e
  have first : (B.first = none ∧ u.1.made g = none) ∨ B.first = some (g, (B.first.map (·.2)).getD y) := by
    rcases w : B.first with _ | ⟨g', y'⟩ <;> have := ok.2 <;> rw [w] at this
    exacts [.inl ⟨rfl, this⟩, .inr (by cases this; rfl)]
  generalize (B.first.map (·.2)).getD y = y' at e first
  have recs : f.records = update u.1.records rid (some { B with first := some (g, y') }) := by rw [e]; rfl
  have back (r B') (e : f.records r = some B') : r ≠ rid ∧ u.1.records r = some B' ∨ r = rid ∧ B'.x = B.x ∧ B'.first = some (g, y') := by
    rw [recs] at e
    by_cases w : r = rid
    · subst w; cases (update_self ..).symm.trans e; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨w, (update_of_ne w ..).symm.trans e⟩
  have lone {r B' y₁} (e : u.1.records r = some B') (f : B'.first = some (g, y₁)) : r = rid :=
    first.elim (fun z => absurd z.2 (h.made _ _ _ _ e f)) fun z => h.one _ _ _ _ _ _ _ e hB f z
  have := h.close (j := j) (m := m) (o := some g) (f := f) (by rw [e]) (by rw [e]; rfl) (by rw [e]; rfl) (fun r B₀ e₀ => ?_) (fun r B' e' => ?_)
    (fun r B' g' y₁ e' f' => ?_) (fun r r' B₁ B₂ g' y₁ y₂ e₁ e₂ f₁ f₂ => ?_)
    (.inr ⟨_, B.x, rfl, rfl, began, rid, { B with first := some (g, y') }, y', recs ▸ update_self .., rfl, rfl⟩)
  · exact ⟨by simp only [Seen.see, if_pos op]; exact this.1, this.2⟩
  · rw [recs]
    by_cases w : r = rid
    · subst w
      cases hB.symm.trans e₀
      exact ⟨_, update_self .., rfl, fun z => (first.resolve_left fun a => z a.1).symm⟩
    · exact ⟨B₀, (update_of_ne w ..).trans e₀, rfl, fun _ => rfl⟩
  · rcases back r B' e' with ⟨-, a⟩ | ⟨rfl, a, -⟩
    exacts [h.name _ _ a, a ▸ h.name _ _ hB]
  · have : f.made = update u.1.made g (f.made g) ∧ f.made g ≠ none := by rw [e]; simp
    rcases back r B' e' with ⟨-, a⟩ | ⟨-, -, a⟩
    · by_cases w : g' = g
      exacts [w ▸ this.2, by rw [this.1, update_of_ne w]; exact h.made _ _ _ _ a f']
    · cases a.symm.trans f'; exact this.2
  · rcases back r B₁ e₁ with ⟨-, a⟩ | ⟨rfl, -, a⟩ <;> rcases back r' B₂ e₂ with ⟨-, b⟩ | ⟨rfl, -, b⟩
    · exact h.one _ _ _ _ _ _ _ a b f₁ f₂
    · cases b.symm.trans f₂; exact lone a f₁
    · cases a.symm.trans f₁; exact (lone b f₂).symm
    · rfl
theorem small_note {f : G.Func} {T rid B B'} (e : f.records rid = some B) (a : B'.x = B.x) (b : B'.first = B.first) : Small (f, T) (f.note rid B', T) :=
  ⟨fun _ _ h => h, note_records e a b, rfl, rfl, fun _ h => h, fun _ _ => .inl rfl⟩
theorem small_stand {f f' : G.Func} {T} {j m rid s} (k : Small (f, T) (f', T)) (a : Runs (f.stand j m) rid) (b : Runs s rid)
    {f'' : G.Func} (e₁ : f''.records = f'.records) (e₂ : f''.made = f'.made) (e₃ : f''.count = f'.count) (e₄ : f''.salt = f'.salt)
    (e₅ : f''.stand = put f.stand j m s) : Small (f, T) (f'', T) := by
  refine ⟨k.table, e₁ ▸ k.records, e₂.trans k.made, e₃.trans k.count, e₄ ▸ k.salt, fun l n => ?_⟩
  show f''.stand l n = _ ∨ ∃ rid, _ ∧ Runs (f''.stand l n) rid
  rw [e₅, put_apply]
  split_ifs with w
  exacts [.inr ⟨rid, w.1 ▸ w.2 ▸ a, b⟩, .inl rfl]
/-- All calls but draws, starts and verdicts. -/
def Other : G.Both → Prop | .inl (.draw _) | .inl (.start ..) | .inr (.judge ..) => False | _ => True
theorem step_small {c r} (hr : r ∈ ((func X M).answer c u).support) (hc : Other c) : Small u r.2 := by
  have hr := mem_answer hr
  obtain ⟨a, f, T⟩ := r
  obtain ⟨f₀, T₀⟩ := u
  have same {f : G.Func} (e₁ : f.records = f₀.records) (e₂ : f.made = f₀.made) (e₃ : f.count = f₀.count) (e₄ : f.salt = f₀.salt) (e₅ : f.stand = f₀.stand) :
      Small (f₀, T₀) (f, T₀) := ⟨fun _ _ h => h, fun _ => by simp only [e₁], e₂, e₃, fun _ => by simp only [e₄]; exact id, fun _ _ => .inl (by simp only [e₅])⟩
  rcases c with (_ | _ | _ | _ | _ | _) | (z | _ | _ | ⟨i, n⟩ | ⟨rid, e⟩ | _ | ⟨i, n, e, o⟩ | rid | _) <;> try exact hc.elim
  all_goals simp only [user, adversary] at hr
  any_goals (cases mem_lawWith_pure.1 hr; exact same rfl rfl rfl rfl rfl)
  · obtain ⟨⟨b, T'⟩, hb, e⟩ := mem_lawWith_map.1 hr
    cases e
    rw [lawWith_call] at hb
    exact ⟨ro_keeps hb, fun _ => rfl, rfl, rfl, fun _ h => h, fun _ _ => .inl rfl⟩
  · cases mem_lawWith_pure.1 hr
    dsimp only
    split
    · next rid hs =>
      split
      · split_ifs
        exacts [small_stand (.refl _) (.inl hs) (.inr ⟨1, rfl⟩) rfl rfl rfl rfl rfl, .refl _]
      · exact .refl _
    · exact .refl _
  · cases mem_lawWith_pure.1 hr
    dsimp only
    split
    · next B hB => split_ifs; exacts [small_note hB rfl rfl, .refl _]
    · exact .refl _
  · repeat' split at hr
    any_goals (cases mem_lawWith_pure.1 hr; exact .refl _)
    rename_i rid n' _ hs _ _ B hB _ _ _ _
    obtain ⟨⟨b, T'⟩, hb, e⟩ := mem_lawWith_map.1 hr
    obtain rfl : T' = T₀ := (mem_lawWith_sample.1 hb).2
    cases e
    refine small_stand (small_note (B' := ?_) hB ?_ ?_) (.inr ⟨_, hs⟩) (.inr ⟨_, rfl⟩) ?_ rfl rfl rfl rfl
    rotate_right
    all_goals rfl
  · obtain ⟨e, rfl⟩ := Prod.mk.inj (mem_lawWith_pure.1 hr)
    split at e
    · next B hB => split_ifs at e <;> cases e; exacts [small_note hB rfl rfl, .refl _]
    · cases e; exact .refl _
/-- **Each call keeps the invariant.** -/
theorem Sound.step (h : Sound u t) {c r} (hr : r ∈ ((func X M).answer c u).support) : Stepped u t c r := by
  by_cases hc : Other c
  · have k := step_small hr hc
    have : t.see c r.1 = t := by
      rcases c with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact hc.elim
    exact ⟨this.symm ▸ h.small k, fun _ _ => k.dug⟩
  · rcases c with (_ | _ | _ | _ | _ | _) | (_ | _ | _ | _ | _ | _ | _ | _ | _) <;>
      first | exact absurd trivial hc | exact step_draw h hr | exact step_start h hr | exact step_judge h hr
theorem sound_start {u} (hu : u ∈ (func X M).start.support) : Sound u ⟨∅, fun _ _ => none, fun _ _ => none, 0⟩ := by
  obtain ⟨g, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact ⟨nofun, nofun, nofun, (by rintro _ _ _ (z | ⟨_, z⟩) <;> cases z), nofun, nofun, fun _ _ h => absurd rfl h, rfl⟩

end MoulinCores.Run.Follow
