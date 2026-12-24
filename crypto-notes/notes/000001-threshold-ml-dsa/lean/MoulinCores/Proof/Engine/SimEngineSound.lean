import MoulinCores.Proof.Engine.SimEngineFrame

/-! # The adversary's calls beside the entries keep the invariant of the functionality -/
noncomputable section
namespace MoulinCores.Run.Over.Quiet
variable [Draws]
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}
variable {s₁ : Vec 5 ℤ} {f : (F.setting C C').Func} {T T' : Tab (ZV F C C')}

theorem put_apply {G : Setting} {β : Type} (s : G.H → ℕ → β) (i n b j m) : put s i n b j m = if j = i ∧ m = n then b else s j m := by
  by_cases e : j = i
  · subst e; simp [Setting.put, update_apply]
  · simp [Setting.put, e]
theorem keep_all (f : (F.setting C C').Func) (rid) : Option.Rel Keep (f.records rid) (f.records rid) := by
  cases f.records rid with
  | none => exact .none
  | some B => exact .some (.refl B)

/-! ## The known streams -/
def fixed (f : (F.setting C C').Func) (k : (F.setting C C').Program → F.Dg → Sets p.Party p.f → F.Sources × F.Values) :
    (F.setting C C').Func :=
  { f with known := some (f.known.getD k) }
theorem fix_streams (S : Sound X s₁ f T) (k) {rid B} (e : f.records rid = some B) {P} : (fixed f k).streams P rid = f.streams P rid := by
  obtain ⟨k', hk⟩ := Option.isSome_iff_exists.1 (S.known rid B e)
  simp only [Func.streams, fixed, hk, Option.getD_some]
theorem sound_fix (S : Sound X s₁ f T) (k) : Sound X s₁ (fixed f k) T :=
  { S with
    known := fun _ _ _ => rfl
    salt := fun j h => let ⟨a, _, b⟩ := S.salt j h; ⟨a, rfl, b⟩
    first := fun rid D o g y e x u => by rw [fix_streams S k e]; exact S.first rid D o g y e x u
    passed := fun j m out e => by
      obtain ⟨rid, D, y, got, a, b⟩ := S.passed j m out e
      exact ⟨rid, D, y, got, a, by rw [fix_streams S k a]; exact b⟩ }
theorem move_fix (S : Sound X s₁ f T) (k) : Move f (fixed f k) :=
  ⟨rfl, rfl, rfl, keep_all f, fun _ _ e _ => fix_streams S k e, fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ _ h => h⟩

/-! ## A run goes on, or fails -/
def restand (f : (F.setting C C').Func) (i : p.Party) (n : ℕ) (st : (F.setting C C').Stand)
    (w : p.Party → ℕ → Option ((F.setting C C').Program × F.Dg)) : (F.setting C C').Func := { f with stand := put f.stand i n st, went := w }
/-- The run was under way, and it ends or goes on to round 1. -/
def Turns (f : (F.setting C C').Func) (i : p.Party) (n : ℕ) (st : (F.setting C C').Stand) : Prop :=
  (st = .over ∧ ∃ rid, f.stand i n = .joined rid ∨ ∃ r, f.stand i n = .going rid r) ∨
    ∃ rid B, f.stand i n = .joined rid ∧ f.records rid = some B ∧ B.Joined ∧ st = .going rid 1
variable {i : p.Party} {n : ℕ} {st : (F.setting C C').Stand}
theorem restand_stand (w j m) : (restand f i n st w).stand j m = if j = i ∧ m = n then st else f.stand j m :=
  put_apply (G := F.setting C C') ..
theorem move_stand (h : Turns f i n st) (w) : Move f (restand f i n st w) := by
  have at' (j m) := restand_stand (f := f) (i := i) (n := n) (st := st) w j m
  refine ⟨rfl, rfl, rfl, keep_all f, fun _ _ _ => rfl, fun j m => ?_, fun j m rid r => ?_, fun j m rid r => ?_, fun j m out r => ?_⟩
  · rw [at']; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases h with ⟨rfl, _, a | ⟨_, a⟩⟩ | ⟨_, _, a, _, _, rfl⟩ <;> simp [a]
    · rfl
  · unfold RunsOn at r ⊢
    rw [at'] at r; split_ifs at r with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases h with ⟨rfl, -⟩ | ⟨_, _, a, _, _, rfl⟩
      · simp at r
      · rcases r with r | ⟨_, r⟩ | ⟨_, _, _, r, -⟩ <;> cases r
        exact .inl a
    · exact r
  · unfold RunsOn at r ⊢
    rw [at']; split_ifs with e
    · obtain ⟨rfl, rfl⟩ := e
      rcases h with ⟨rfl, -⟩ | ⟨_, _, a, _, _, rfl⟩
      · exact .inl rfl
      · rw [a] at r
        rcases r with r | r | ⟨_, r⟩ | ⟨_, _, _, r, -⟩ <;> cases r
        exact .inr (.inr (.inl ⟨1, rfl⟩))
    · exact r
  · rw [at', if_neg, r]
    rintro ⟨rfl, rfl⟩
    rcases h with ⟨-, _, a | ⟨_, a⟩⟩ | ⟨_, _, a, -⟩ <;> cases a.symm.trans r
theorem sound_stand (S : Sound X s₁ f T) (h : Turns f i n st) (w) : Sound X s₁ (restand f i n st w) T := by
  have M := move_stand h w
  have at' (j m) := restand_stand (f := f) (i := i) (n := n) (st := st) w j m
  exact { S with
    salt := fun j e => let ⟨a, b, c, d⟩ := S.salt j e; ⟨a, b, (M.idle ..).2 c, d⟩
    later := fun j m e => (M.idle ..).2 (S.later j m e)
    joined := fun j m rid e => by
      rw [at'] at e; split_ifs at e with u
      · rcases h with ⟨rfl, -⟩ | ⟨_, _, _, _, _, rfl⟩ <;> cases e
      · exact S.joined j m rid e
    going := fun j m rid r e => by
      rw [at'] at e; split_ifs at e with u
      · obtain ⟨rfl, rfl⟩ := u
        rcases h with ⟨rfl, -⟩ | ⟨_, D, a, b, c, rfl⟩ <;> cases e
        obtain ⟨D', b', x, y⟩ := S.joined j m rid a
        obtain rfl := Option.some.inj (b.symm.trans b')
        exact ⟨le_rfl, D, b, x, c, by omega, fun r' => by rw [y]; simp; omega⟩
      · exact S.going j m rid r e
    once := fun j m m' rid a b => S.once j m m' rid (M.back _ _ _ a) (M.back _ _ _ b)
    passed := fun j m out e => by
      rw [at'] at e; split_ifs at e with u
      · rcases h with ⟨rfl, -⟩ | ⟨_, _, _, _, _, rfl⟩ <;> cases e
      · exact S.passed j m out e }

/-! ## A round is named -/
variable {rid : F.Dg} {B : (F.setting C C').Record}
theorem note_records (B₁ rid') : (f.note rid B₁).records rid' = if rid' = rid then some B₁ else f.records rid' := by
  simp only [Func.note, update_apply]
def named (B : (F.setting C C').Record) (e : F.Values) : (F.setting C C').Record := { B with
  named := fun y => if B.req.prog.round y = B.stage + 1 ∧ B.req.prog.target y = none then e y else B.named y, stage := B.stage + 1 }
theorem round_input (o : F.Order) (L : F.Layout C C') (c i) : (o.program' L).round (.input c i) ≤ 1 := by
  simp only [Order.program']
  split <;> simp [Order.round]
theorem not_first (S : Sound X s₁ f T) (e : f.records rid = some B) (h : B.stage < B.req.prog.span) : B.first = none := by
  obtain ⟨o, x, -, q, -⟩ := S.request rid B e
  rcases u : B.first with _ | ⟨g, y⟩
  · rfl
  · have := (S.first rid B o g y e x u).1.stage
    rw [q] at h; exact absurd h (not_lt.2 ((Depth.span_eq _).trans_le this))
theorem keep_named (S : Sound X s₁ f T) (e : f.records rid = some B) (h : B.stage < B.req.prog.span) (v) : Keep B (named B v) := by
  obtain ⟨o, -, -, q, -⟩ := S.request rid B e
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun d => by simp [not_first S e h] at d, fun a c i => if_neg fun u => ?_⟩
  have := round_input o (X.layout o) c i
  have b : B.req.prog.round (.input c i) = (o.program' (X.layout o)).round (.input c i) := by rw [q]; rfl
  omega
/-- A record with no first pass is replaced. -/
theorem runsOn_note (e : f.records rid = some B) {B₁} (a : B.first = none) (b : B₁.first = none) {j m rid'} :
    RunsOn (f.note rid B₁) j m rid' ↔ RunsOn f j m rid' := by
  refine or_congr_right (or_congr_right (exists_congr fun out => ?_))
  rw [note_records]; split_ifs with u
  · subst u
    refine ⟨fun ⟨_, _, _, x, y⟩ => ?_, fun ⟨_, _, _, x, y⟩ => ?_⟩
    · obtain rfl := Option.some.inj x; cases b.symm.trans y
    · obtain rfl := Option.some.inj (e.symm.trans x); cases a.symm.trans y
  · rfl
theorem move_name (S : Sound X s₁ f T) (e : f.records rid = some B) (h : B.stage < B.req.prog.span) (v) : Move f (f.note rid (named B v)) := by
  have r {j m rid'} := runsOn_note (B₁ := named B v) (j := j) (m := m) (rid' := rid') e (not_first S e h) (show B.first = none from not_first S e h)
  refine ⟨rfl, rfl, rfl, fun rid' => ?_, fun _ _ _ => rfl, fun _ _ => Iff.rfl, fun _ _ _ u => r.1 u, fun _ _ _ u => u.imp_right r.2, fun _ _ _ u => u⟩
  rw [note_records]; split_ifs with u
  · rw [u, e]; exact .some (keep_named S e h v)
  · exact keep_all f rid'
theorem sound_name (S : Sound X s₁ f T) (e : f.records rid = some B) (h : B.stage < B.req.prog.span) (v) :
    Sound X s₁ (f.note rid (named B v)) T := by
  have M := move_name S e h v
  have nf := not_first S e h
  have cases' {rid' D} (u : (f.note rid (named B v)).records rid' = some D) : (rid' = rid ∧ D = named B v) ∨ (rid' ≠ rid ∧ f.records rid' = some D) := by
    rw [note_records] at u; split_ifs at u with c
    exacts [.inl ⟨c, (Option.some.inj u).symm⟩, .inr ⟨c, u⟩]
  have up {rid' D} (u : f.records rid' = some D) : ∃ D₁, (f.note rid (named B v)).records rid' = some D₁ ∧ Keep D D₁ ∧ D.stage ≤ D₁.stage := by
    rw [note_records]; split_ifs with c
    · subst c; obtain rfl := Option.some.inj (e.symm.trans u); exact ⟨_, rfl, keep_named S e h v, Nat.le_succ _⟩
    · exact ⟨D, u, .refl D, le_rfl⟩
  have same {rid' D} (u : f.records rid' = some D) (d : D.first.isSome) : (f.note rid (named B v)).records rid' = some D :=
    let ⟨_, a, k, _⟩ := up u; k.done d ▸ a
  exact { S with
    known := fun _ _ _ => S.known rid B e
    request := fun rid' D u => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      · obtain ⟨o, a, b, c, d, t, g, -, k⟩ := S.request _ B e
        exact ⟨o, a, b, c, d, t, g, by rw [c] at h; exact h.trans_eq (Depth.span_eq _), k⟩
      · exact S.request rid' D u
    joined := fun j m rid' u => by
      obtain ⟨D, a, b, c⟩ := S.joined j m rid' u
      obtain ⟨D₁, a', k, -⟩ := up a
      exact ⟨D₁, a', k.priv ▸ b, k.given ▸ c⟩
    going := fun j m rid' r u => by
      obtain ⟨z, D, a, b, c, d, g⟩ := S.going j m rid' r u
      obtain ⟨D₁, a', k, l⟩ := up a
      exact ⟨z, D₁, a', k.priv ▸ b, k.joined.2 c, by omega, k.given ▸ g⟩
    once := fun j m m' rid' a b => S.once j m m' rid' (M.back _ _ _ a) (M.back _ _ _ b)
    given := fun rid' D o u x j => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      · obtain ⟨a, b⟩ := S.given _ B o e x j
        exact ⟨fun r c => let ⟨d, g, l⟩ := a r c; ⟨d, g, l.trans (Nat.le_succ _)⟩, b⟩
      · exact S.given rid' D o u x j
    first := fun rid' D o g y u x w => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      · cases nf.symm.trans w
      · obtain ⟨a, b, c⟩ := S.first rid' D o g y u x w
        refine ⟨a, b, fun r' D' y' u' w' => ?_⟩
        rcases cases' u' with ⟨rfl, rfl⟩ | ⟨-, u'⟩
        · cases nf.symm.trans w'
        · exact c _ _ y' u' w'
    made := fun g u => let ⟨r', D, y, a, b⟩ := S.made g u; ⟨r', D, y, same a (by simp [b]), b⟩
    passed := fun j m out u => let ⟨r', D, y, got, a, b, c⟩ := S.passed j m out u; ⟨r', D, y, got, same a (by simp [b]), b, c⟩
    own := fun rid' D u => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      exacts [S.own _ B e, S.own rid' D u]
    las := fun rid' D u => by
      rcases cases' u with ⟨rfl, rfl⟩ | ⟨-, u⟩
      exacts [S.las _ B e, S.las rid' D u] }

end MoulinCores.Run.Over.Quiet
