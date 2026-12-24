import MoulinCores.Proof.Engine.SimEngineSound
import MoulinCores.Proof.Engine.Basic
import MoulinCores.Proof.Engine.Unread

/-! # When a pass is allowed, and what it keeps -/
noncomputable section
namespace MoulinCores.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}
variable {s₁ : Vec 5 ℤ} {f : (F.setting C C').Func} {T : Tab (ZV F C C')} {rid : F.Dg} {B : (F.setting C C').Record} {o : F.Order}

theorem pub_before {G : Setting} (P : G.Program) (r e) : P.pub (P.before r e) = P.before r (P.pub e) := funext fun y => by
  simp only [Program.pub, Program.before]; split <;> simp
theorem truth_priv (L : F.Layout C C') (h x x' e y) : (o.program' L).truth h x e y = (o.program' L).truth h x' e y := by
  unfold Program.truth
  split
  · rename_i j value hr
    have h' : o.role L y = .input j value := hr
    cases y <;> simp only [Order.role] at h' <;> split_ifs at h'
    obtain ⟨-, rfl⟩ := Role.input.inj h'; rfl
  all_goals rfl
theorem run_priv (L : F.Layout C C') (h x x' named) : ∀ r, (o.program' L).run h x named r = (o.program' L).run h x' named r
  | 0 => rfl
  | r + 1 => by funext y; simp only [Program.run, run_priv L h x x' named r, truth_priv L h x x']
theorem record_run (q : B.req = o.request (X.layout o)) (t x x') : B.run t x = B.run t x' := by
  unfold Record.run; rw [q]; exact run_priv ..

/-- The public values of a run. -/
def pubOf (P : (F.setting C C').Program) (sh named : F.Values) (r : ℕ) : F.Values := fun y =>
  if P.round y ≤ r then (if ∃ how, P.Opens y how then sh y else P.pub named y) else 0
/-- `Allows`, in public values. -/
def Lets (B : (F.setting C C').Record) (sh : F.Values) (ties : Prop) (e : F.Values) : Prop :=
  let P := B.req.prog; let v := pubOf P sh B.named B.stage
  P.span ≤ B.stage ∧ P.pub e = v ∧
  (∀ j ∈ P.preparers, j ∉ C → ∀ r, 1 ≤ r → r ≤ P.depth + 1 → ∃ e', B.given j r = some e' ∧ P.pub (P.before r e') = P.before r v) ∧
  (∀ y z, B.own y = some z → (if 1 ≤ P.round y ∧ P.round y ≤ B.stage then B.named y else 0) = z) ∧ ties ∧
  ∀ r, 1 ≤ r → r ≤ P.depth → P.test r (P.before (r + 1) v)
theorem pub_run (vs : ValuesShown) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B) (hx : B.x = .inl o) (t x) :
    B.req.prog.pub (B.run t x) = pubOf B.req.prog (shown o t s₁) B.named B.stage := by
  obtain ⟨o', a, b, q, -, -, fair, -⟩ := S.request rid B e
  obtain rfl := Sum.inl.inj (hx.symm.trans a)
  have fair := fair t
  unfold Record.run
  generalize hh : B.hand t = h at fair
  have ht : h.t = t := hh ▸ rfl
  rw [q] at fair ⊢
  exact funext (ht ▸ (vs p F C C' X o s₁ h (B.privs x) B.named B.stage G b fair).2.2.1)
theorem allows_iff (vs : ValuesShown) (vt : ValuesTerms) (G : Given X) (S : Sound X s₁ f T) (e : f.records rid = some B)
    (hx : B.x = .inl o) (t x v) : B.Allows t x v ↔ Lets B (shown o t s₁) (Ties C' o t B.named) v := by
  have pr := pub_run vs G S e hx t x
  have own := S.own rid B e
  obtain ⟨o', a, b, q, sp, -, fair, -⟩ := S.request rid B e
  obtain rfl := Sum.inl.inj (hx.symm.trans a)
  have fair := fair t
  unfold Record.Allows Lets
  simp only [pub_before _ _ (B.run t x), pr, sp, not_false_eq_true, true_and]
  refine and_congr_right fun d => and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold Record.run
  generalize hh : B.hand t = h at fair
  have ht : h.t = t := hh ▸ rfl
  rw [q] at fair own d ⊢
  have h1 := (vs p F C C' X o s₁ h (B.privs x) B.named B.stage G b fair).2.2.2
  have h2 := (vt p F C C' X o s₁ h (B.privs x) B.named G b fair).1 B.stage (le_trans (Program.depth_le_span _) d)
  rw [← and_assoc (b := _ → _ = _), ← ht]
  exact and_congr (forall₂_congr fun y z => imp_congr_right fun u => (congrArg (· = z) (h1 y (own y (by simp [u])))).to_iff)
    (and_congr_left' h2)

theorem exists_signer (G : Given X) (c : p.Crew) : ∃ l ∈ p.signers c, l ∉ C := by
  by_contra h
  push Not at h
  have a := card_le_card (show p.signers c ⊆ C'.1 from fun l u => G.setting.within (h l u))
  have := G.profile.sizes.2.2 c; have := G.profile.sizes.1; have := C'.2
  omega
theorem done_of_lets (G : Given X) (q : B.req = o.request (X.layout o)) (J : B.Joined) {t sh v}
    (h : Lets B sh (Ties C' o t B.named) v) : Done t B o := by
  obtain ⟨d, -, g, -, ties, tests⟩ := h
  have g' : ∀ j ∈ F.preparers o.crew, j ∉ C → ∀ r, 1 ≤ r → Enterable B o r → (B.given j r).isSome := fun j a b r c e =>
    let ⟨_, u, _⟩ := g j (by rw [q]; exact a) b r c (e.le q); by simp [u]
  rw [q] at d tests
  have d' : o.depth ≤ B.stage := (Depth.span_eq _).symm.trans_le d
  refine ⟨⟨J, fun a u => ?_⟩, d', g', ties, fun a i u => ?_⟩
  · obtain ⟨l, x, y⟩ := exists_signer G o.crew
    have := g' l ((G.frame.roles _).1 x) y o.sends Unread.sends_pos (.sends a)
    simp [u l x] at this
  · have dp := Unread.sends_le u.1
    have := (tests o.sends Unread.sends_pos (Depth.sends _ u.1)).2 rfl a i
    have hr : (o.program' (X.layout o)).role (.terms a) = _ := if_pos u
    have r2 := (Unread.role_sum hr).1
    have e : (o.program' (X.layout o)).before (o.sends + 1) (pubOf (o.program' (X.layout o)) sh B.named B.stage) (.terms a) = B.named (.terms a) := by
      simp only [Program.before, pubOf, r2, Program.Opens, Program.pub, hr]
      rw [if_pos (by omega), if_pos (by omega), if_neg nofun]
    unfold Order.reply at this ⊢
    exact e ▸ this

/-! ## The state after a pass -/
def passed (f : (F.setting C C').Func) (rid : F.Dg) (B : (F.setting C C').Record) (i : p.Party) (n : ℕ) (x : F.Index → Vec 6 Fq)
    (g : F.Dg) (got : (z : F.Spot) → Option (F.kind z.sort).V) (y : (F.setting C C').Outs) : (F.setting C C').Func :=
  { f.note rid { B with first := some (g, y) } with
    stand := put f.stand i n (.passed (B.result (fit (f.streams B.req.prog rid) B rid) x rid i g got y))
    made := update f.made g (some (B.outputs (fit (f.streams B.req.prog rid) B rid) x rid))
    holds := fun j g' => f.holds j g' ∨ (j = i ∧ g' = g) }
variable {i : p.Party} {n r : ℕ} {g : F.Dg} {y : (F.setting C C').Outs} {x : F.Index → Vec 6 Fq} {got : (z : F.Spot) → Option (F.kind z.sort).V}
/-- The digest is new, or that of the first pass with its points. -/
def Fresh (f : (F.setting C C').Func) (B : (F.setting C C').Record) (g : F.Dg) (y : (F.setting C C').Outs) : Prop :=
  (B.first = none ∧ f.made g = none) ∨ B.first = some (g, y)
theorem passed_stand (j m) : (passed f rid B i n x g got y).stand j m =
    if j = i ∧ m = n then .passed (B.result (fit (f.streams B.req.prog rid) B rid) x rid i g got y) else f.stand j m := put_apply (G := F.setting C C') ..
theorem passed_records (rid') : (passed f rid B i n x g got y).records rid' =
    if rid' = rid then some { B with first := some (g, y) } else f.records rid' := note_records ..
theorem passed_made (g') : (passed f rid B i n x g got y).made g' =
    if g' = g then some (B.outputs (fit (f.streams B.req.prog rid) B rid) x rid) else f.made g' := by simp only [passed, update_apply]
theorem keep_passed (h : Fresh f B g y) : Keep B { B with first := some (g, y) } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun d => by
    rcases h with ⟨a, -⟩ | a
    · simp [a] at d
    · rw [← a], fun _ _ _ => rfl⟩
/-- No other name has this digest. -/
theorem only_name (S : Sound X s₁ f T) (e : f.records rid = some B) (h : Fresh f B g y) {rid' D y'} (u : f.records rid' = some D)
    (v : D.first = some (g, y')) : rid' = rid := by
  obtain ⟨o', a, -⟩ := S.request rid' D u
  obtain ⟨-, m, k⟩ := S.first rid' D o' g y' u a v
  rcases h with ⟨-, b⟩ | b
  · cases b.symm.trans (m 0)
  · exact (k rid B y e b).symm
theorem move_passed (S : Sound X s₁ f T) (st : f.stand i n = .going rid r) (e : f.records rid = some B) (h : Fresh f B g y) :
    Move f (passed f rid B i n x g got y) := by
  have at' := passed_stand (f := f) (rid := rid) (B := B) (i := i) (n := n) (g := g) (y := y) (x := x) (got := got)
  have rc := passed_records (f := f) (rid := rid) (B := B) (i := i) (n := n) (g := g) (y := y) (x := x) (got := got)
  refine ⟨rfl, rfl, rfl, fun rid' => ?_, fun _ _ _ => rfl, fun j m => ?_, fun j m rid' u => ?_, fun j m rid' u => ?_, fun j m out u => ?_⟩
  · rw [rc]; split_ifs with c
    · rw [c, e]; exact .some (keep_passed h)
    · exact keep_all f rid'
  · rw [at']; split_ifs with c
    · obtain ⟨rfl, rfl⟩ := c; simp [st]
    · rfl
  · unfold RunsOn at u ⊢
    rw [at', rc] at u
    by_cases c : j = i ∧ m = n
    · rw [if_pos c] at u
      obtain ⟨rfl, rfl⟩ := c
      rcases u with u | ⟨_, u⟩ | ⟨out, D, y', u, v, w⟩ <;> cases u
      split_ifs at v with c
      · exact .inr (.inl ⟨r, c ▸ st⟩)
      · exact absurd (only_name S e h v w) c
    · rw [if_neg c] at u
      refine u.imp_right (Or.imp_right ?_)
      rintro ⟨out, D, y', k, v, w⟩
      split_ifs at v with c
      · subst c
        obtain rfl := Option.some.inj v
        obtain ⟨r', D', y'', _, a, b, -⟩ := S.passed j m out k
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj w)
        obtain rfl := only_name S e h a b
        exact ⟨out, D', y'', k, a, b⟩
      · exact ⟨out, D, y', k, v, w⟩
  · unfold RunsOn at u ⊢
    rw [at', rc]
    by_cases c : j = i ∧ m = n
    · rw [if_pos c]
      obtain ⟨rfl, rfl⟩ := c
      rw [st] at u
      rcases u with u | u | ⟨_, u⟩ | ⟨_, _, _, u, -⟩ <;> cases u
      exact .inr (.inr (.inr ⟨_, _, y, rfl, if_pos rfl, rfl⟩))
    · rw [if_neg c]
      refine u.imp_right (Or.imp_right (Or.imp_right ?_))
      rintro ⟨out, D, y', u, v, w⟩
      refine ⟨out, D, y', u, ?_, w⟩
      split_ifs with c
      · subst c
        obtain rfl := Option.some.inj (e.symm.trans v)
        rw [(keep_passed h).done (by simp [w])]
      · exact v
  · rw [at', if_neg, u]
    rintro ⟨rfl, rfl⟩; cases st.symm.trans u
theorem sound_passed (S : Sound X s₁ f T) (st : f.stand i n = .going rid r) (e : f.records rid = some B) (hx : B.x = .inl o)
    (h : Fresh f B g y) (d : Done (f.streams B.req.prog rid) B o) : Sound X s₁ (passed f rid B i n x g got y) T := by
  have M := move_passed (x := x) (got := got) S st e h
  have at' := passed_stand (f := f) (rid := rid) (B := B) (i := i) (n := n) (g := g) (y := y) (x := x) (got := got)
  have rc := passed_records (f := f) (rid := rid) (B := B) (i := i) (n := n) (g := g) (y := y) (x := x) (got := got)
  have q : B.req = o.request (X.layout o) := by
    obtain ⟨o', a, -, q, -⟩ := S.request rid B e
    rwa [Sum.inl.inj (hx.symm.trans a)]
  have cases' {rid' D} (u : (passed f rid B i n x g got y).records rid' = some D) :
      (rid' = rid ∧ D = { B with first := some (g, y) }) ∨ (rid' ≠ rid ∧ f.records rid' = some D) := by
    rw [rc] at u; split_ifs at u with c
    exacts [.inl ⟨c, (Option.some.inj u).symm⟩, .inr ⟨c, u⟩]
  have up {rid' D} (u : f.records rid' = some D) : ∃ z, (passed f rid B i n x g got y).records rid' = some { D with first := z } := by
    rw [rc]; split_ifs with c
    · subst c; obtain rfl := Option.some.inj (e.symm.trans u); exact ⟨_, rfl⟩
    · exact ⟨_, u⟩
  have same {rid' D} (u : f.records rid' = some D) (d : D.first.isSome) : (passed f rid B i n x g got y).records rid' = some D :=
    let ⟨_, a, k⟩ := M.up u; k.done d ▸ a
  have here : (passed f rid B i n x g got y).records rid = some { B with first := some (g, y) } := (rc rid).trans (if_pos rfl)
  have md := passed_made (f := f) (rid := rid) (B := B) (i := i) (n := n) (g := g) (y := y) (x := x) (got := got)
  exact { S with
    known := fun _ _ _ => S.known rid B e
    salt := fun j e => let ⟨a, b, c, d⟩ := S.salt j e; ⟨a, b, (M.idle ..).2 c, d⟩
    later := fun j m e => (M.idle ..).2 (S.later j m e)
    request := fun rid' D u => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      exacts [S.request _ B e, S.request rid' D u]
    joined := fun j m rid' u => by
      rw [at'] at u; split_ifs at u
      obtain ⟨D, a, b⟩ := S.joined j m rid' u
      obtain ⟨z, a'⟩ := up a
      exact ⟨_, a', b⟩
    going := fun j m rid' r u => by
      rw [at'] at u; split_ifs at u
      obtain ⟨k, D, a, b⟩ := S.going j m rid' r u
      obtain ⟨z, a'⟩ := up a
      exact ⟨k, _, a', b⟩
    once := fun j m m' rid' a b => S.once j m m' rid' (M.back _ _ _ a) (M.back _ _ _ b)
    own := fun rid' D u => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      exacts [S.own _ B e, S.own rid' D u]
    las := fun rid' D u => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      exacts [S.las _ B e, S.las rid' D u]
    given := fun rid' D o' u a => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      exacts [S.given _ B o' e a, S.given rid' D o' u a]
    first := fun rid' D o' g' y' u a w => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨c, u⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj w)
        obtain rfl := Sum.inl.inj (hx.symm.trans a)
        refine ⟨⟨d.born, d.stage, d.given, d.ties, d.grid⟩, fun x' => (md _).trans ((if_pos rfl).trans (congrArg some ?_)), fun r' D' y' u' w' => ?_⟩
        · show B.outputs _ x _ = B.outputs (fit (f.streams B.req.prog rid') B rid') x' _
          unfold Record.outputs; rw [record_run q _ x x']
        · rcases cases' u' with ⟨c, -⟩ | ⟨-, u'⟩
          exacts [c, only_name S e h u' w']
      · have ne : g' ≠ g := fun z => c (only_name S e h u (z ▸ w))
        obtain ⟨a', b, k⟩ := S.first rid' D o' g' y' u a w
        refine ⟨a', fun x' => (md _).trans ((if_neg ne).trans (b x')), fun r' D' y' u' w' => ?_⟩
        rcases cases' u' with ⟨-, rfl⟩ | ⟨-, u'⟩
        · exact absurd (Prod.mk.inj (Option.some.inj w')).1.symm ne
        · exact k _ _ _ u' w'
    made := fun g' u => by
      by_cases c : g' = g
      · exact ⟨rid, _, y, here, c ▸ rfl⟩
      · obtain ⟨r', D, y', a, b⟩ := S.made g' (by rwa [md, if_neg c] at u)
        exact ⟨r', D, y', same a (by simp [b]), b⟩
    holds := fun j g' u => by
      by_cases c : g' = g
      · rw [md, if_pos c]; rfl
      · rw [md, if_neg c]
        exact S.holds j g' (u.resolve_right fun z => c z.2)
    passed := fun j m out u => by
      rw [at'] at u; split_ifs at u with c
      · obtain ⟨rfl, rfl⟩ := c
        obtain rfl := Stand.passed.inj u
        obtain ⟨-, D, a, b, -⟩ := S.going j m rid r st
        obtain rfl := Option.some.inj (e.symm.trans a)
        refine ⟨rid, _, y, got, here, rfl, b, fun x' => ?_⟩
        show B.result _ x _ _ _ _ _ = B.result (fit (f.streams B.req.prog rid) B rid) x' rid j g got y
        unfold Record.result; rw [record_run q _ x x']
      · obtain ⟨r', D, y', got', a, b, k⟩ := S.passed j m out u
        exact ⟨r', D, y', got', same a (by simp [b]), b, k⟩ }

end MoulinCores.Run.Over.Quiet
