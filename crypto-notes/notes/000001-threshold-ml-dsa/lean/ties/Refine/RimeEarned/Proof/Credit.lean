import Refine.RimeEarned.Statement.Credit
import Refine.RimeEarned.Proof.Process
import Refine.RimeEarned.Proof.Session.Early
import Refine.RimeEarned.Proof.Session.Late
import RimeEarned.Proof.Until
/-! # The calls keep the machine of credits -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned Function Relation
open Fips204 (Bytes)
open _root_.RimeEarned (Price Credit.World Credit.Step)
namespace Earned

/-! ## The machine under one key -/
section
variable {V : Type} [DecidableEq V] {K : ℕ} {pr : Price} {c c' : Unit × V → ℕ} {a r : ℕ}
/-- The credits c with a attempts, r responses and no copy. -/
def books (c : Unit × V → ℕ) (a r : ℕ) : Credit.World Unit V := ⟨c, fun _ => a, fun _ => r, 0⟩
theorem earns (u : V) (h : ∀ x, c' x = if x.2 = u then min pr.C (c ((), u) + K) else c x) :
    Credit.Step K pr (books c a r) (books c' (a + K) r) := by
  convert RimeEarned.Credit.Step.open (books c a r) () u using 1
  simp only [books, RimeEarned.Credit.World.mk.injEq, and_true]
  exact ⟨funext fun ⟨_, v⟩ => by by_cases e : v = u <;> simp [h, e], funext fun k => by simp [update_apply]⟩
theorem pays (u : V) (n : ℕ) (hn : n * pr.D ≤ c ((), u)) (h : ∀ x, c' x = if x.2 = u then c ((), u) - n * pr.D else c x) :
    Credit.Step K pr (books c a r) (books c' a (r + n)) := by
  convert RimeEarned.Credit.Step.respond (books c a r) () u n hn using 1
  simp only [books, RimeEarned.Credit.World.mk.injEq, and_true, true_and]
  exact ⟨funext fun ⟨_, v⟩ => by by_cases e : v = u <;> simp [h, e], funext fun k => by simp [update_apply]⟩
end
/-- A process that ends loses the credits of its accounts one by one. -/
theorem loses {U A : Type} {K : ℕ} {pr : Price} {a r : ℕ} (u : U) (l : List A) {c c' : Unit × U × A → ℕ}
    (hl : ∀ b ∉ l, c ((), u, b) = 0) (h : ∀ x, c' x = if x.2.1 = u then 0 else c x) :
    ReflTransGen (Credit.Step K pr) (books c a r) (books c' a r) := by
  induction l generalizing c with
  | nil =>
    have : c' = c := funext fun ⟨_, v, b⟩ => by
      rw [h]; split_ifs with e
      · cases e; exact (hl b (by simp)).symm
      · rfl
    rw [this]
  | cons b l ih =>
    refine .head (.lose (books c a r) () (u, b)) (ih (fun d hd => ?_) fun x => ?_)
    · by_cases e : d = b
      · simp [e]
      · simpa [update_apply, e, books] using hl d (by simp [e, hd])
    · rw [h]; split_ifs with e
      · rfl
      · obtain ⟨_, v, d⟩ := x; simp [books, show ¬ v = u from e]

/-! ## What the steps of the specification do to the process -/
variable {φ : Fns} {p : Process} {account b : Bytes}
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem must_ok {α : Type} {w} {o : Option α} {a} (h : must w o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some x => cases h; rfl
theorem key_some {gid k} (h : p.key gid = some k) : k ∈ p.keys ∧ k.a.g.gid = gid :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
theorem fits_ok {n : Name} {k a} (h : n.fits p k b = .ok a) : ∃ x, p.key n.gid = some x ∧ x.a = a := by
  obtain ⟨x, hx, h⟩ := bind_ok h
  iterate 3 obtain ⟨_, -, h⟩ := bind_ok h
  exact ⟨x, must_ok hx, by cases h; rfl⟩
/-- The step refuses, and the process stays. -/
def Stays {α : Type} (p : Process) (s : Step α × Process) : Prop := s.2 = p ∧ ∀ x r, s.1 ≠ .next x r
theorem runs_cases {α : Type} (n : Name) (p account) (r : Except Why (α × Bytes × Process)) : Stays p (n.runs p account r) ∨
    ∃ x b p', account = n.account ∧ r = .ok (x, b, p') ∧ n.runs p account r = (.next x b, p') := by
  unfold Name.runs
  split_ifs with e
  · exact .inl ⟨rfl, fun _ _ => nofun⟩
  · rcases r with w | ⟨x, b, p'⟩
    · exact .inl ⟨rfl, fun _ _ => nofun⟩
    · exact .inr ⟨x, b, p', not_not.1 e, rfl, rfl⟩
variable (φ p account b)
theorem commit_keeps (fresh) : (commit φ p account fresh b).2.keys = p.keys ∧ (commit φ p account fresh b).2.credit = p.credit := by
  unfold commit; split <;> exact ⟨rfl, rfl⟩
theorem open_cases (d : Committed) (F set) : let s := d.open φ p account F set b; Stays p s ∨
    ∃ o r, ∃ x ∈ p.key d.owner.gid, s = (.next o r,
      p.set d.owner.gid account (min x.a.g.ρ.C (p.credit d.owner.gid account + x.a.g.ρ.K))) := by
  unfold Committed.open
  refine (runs_cases _ _ _ _).imp_right fun ⟨o, r, p', _, h, e⟩ => ?_
  rw [e]
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨x, hx, rfl⟩ := fits_ok ha
  iterate 6 obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact ⟨_, _, x, hx, rfl⟩
theorem respond_cases (f : Flagged) : let s := f.respond φ p account b; let n := (b.length - 73) / 2; Stays p s ∨
    ∃ f' r, ∃ x ∈ p.key f.owner.gid, n * x.a.g.ρ.D ≤ p.credit f.owner.gid account ∧
      s = (.next f' r, p.set f.owner.gid account (p.credit f.owner.gid account - n * x.a.g.ρ.D)) := by
  unfold Flagged.respond
  dsimp only
  split_ifs with c
  · exact .inl ⟨rfl, fun _ _ => nofun⟩
  refine (runs_cases _ _ _ _).imp_right fun ⟨o, r, p', own, h, e⟩ => ?_
  rw [e]
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨x, hx, rfl⟩ := fits_ok ha
  obtain ⟨l, hl, h⟩ := bind_ok h
  iterate 2 obtain ⟨_, -, h⟩ := bind_ok h
  have len : l.length = (b.length - 73) / 2 := by
    have := congrArg List.length (of_decode (must_ok hl)).2
    simp only [List.length_flatMap, le_length, List.map_const', List.sum_replicate, smul_eq_mul, List.length_drop] at this
    omega
  cases h
  exact ⟨_, _, x, hx, not_not.1 (fun n => c ⟨own, n⟩) x hx, by rw [← len]⟩
variable {φ p account b}

/-! ## The calls -/
variable [rime_earned.Ext] {U : Type} {rowOf : Bytes → Row} {n : Bytes} {w : World U} {P : U → Process}
omit [rime_earned.Ext] in
theorem post {α : Type} {m : Result α} {Q : α → Prop} {y} (h : spec m Q) (e : m = ok y) : Q y := (spec_ok y).1 (e ▸ h)
theorem outside {y c} (h : IsProcess y p) (hc : c ∉ p.accounts) : p.credit n c = 0 := by
  cases e : p.key n with
  | none => exact h.none n e c
  | some k =>
    obtain ⟨m, rfl⟩ := key_some e
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
    exact (h.keys.1.get (h.keys.1.length_eq ▸ hi) hi).credits.2.1 c hc
/-- The credits of all processes under the name n. -/
def shown (P : U → Process) (n : Bytes) : Unit × U × Bytes → ℕ := fun x => (P x.2.1).credit n x.2.2
def Rows (rowOf : Bytes → Row) (p : Process) : Prop := ∀ k ∈ p.keys, k.a.g.ρ = rowOf k.a.g.gid
abbrev Reach (ρ : Row) : Credit.World Unit (U × Bytes) → Credit.World Unit (U × Bytes) → Prop :=
  ReflTransGen (Credit.Step ρ.K ⟨ρ.D, ρ.C, 4⟩)
/-- Each process stands for one of the specification, whose credits the world carries and the machine has reached. -/
structure Ties (rowOf : Bytes → Row) (n : Bytes) (w : World U) (P : U → Process) : Prop where
  (proc : ∀ u, IsProcess (w.proc u) (P u)) (rows : ∀ u, Rows rowOf (P u)) (cred : ∀ u c, w.credit n (u, c) = (P u).credit n c)
  (run : Reach (rowOf n) ⟨0, 0, 0, 0⟩ (books (shown P n) (w.att n) (w.res n)))
/-- The world w' is tied too, and the machine runs from the books of w to those of w'. -/
def Moves (rowOf : Bytes → Row) (n : Bytes) (w : World U) (P : U → Process) (w' : World U) : Prop := ∃ P', Ties rowOf n w' P' ∧
  Reach (rowOf n) (books (shown P n) (w.att n) (w.res n)) (books (shown P' n) (w'.att n) (w'.res n))
theorem Ties.read (h : Ties rowOf n w P) : w.books n = books (shown P n) (w.att n) (w.res n) :=
  congrArg (Earned.books · _ _) (funext fun x => h.cred x.2.1 x.2.2)
omit [rime_earned.Ext] in section
theorem Rows.row (h : Rows rowOf p) {gid x} (hx : p.key gid = some x) : x.a.g.ρ = rowOf gid := by
  obtain ⟨m, rfl⟩ := key_some hx; exact h x m
theorem shown_put (u) (q : Process) (x) : shown (update P u q) n x = if x.2.1 = u then q.credit n x.2.2 else shown P n x := by
  unfold shown; rw [update_apply]; split_ifs <;> rfl
theorem shown_same {u} {q : Process} (h : q.credit n = (P u).credit n) : shown (update P u q) n = shown P n := funext fun x => by
  rw [shown_put, h]; split_ifs with e
  · rw [← e]; rfl
  · rfl
theorem shown_set (u c v) (x : Unit × U × Bytes) :
    shown (update P u ((P u).set n c v)) n x = if x.2 = (u, c) then v else shown P n x := by
  obtain ⟨_, u', c'⟩ := x
  rw [shown_put]
  by_cases e : u' = u <;> simp [e, Process.set, shown]
theorem set_other {gid c v} (e : gid ≠ n) : (p.set gid c v).credit n = p.credit n := funext fun _ => if_neg fun h => e h.1.symm
end
namespace Ties
variable (h : Ties rowOf n w P) {u : U} {y : process.Process} {q : Process} {v : World U}
include h
theorem put (hy : IsProcess y q) (hr : Rows rowOf q) (hp : v.proc = w.proc)
    (cred : ∀ x : Unit × U × Bytes, v.credit n x.2 = shown (update P u q) n x)
    (run : Reach (rowOf n) (books (shown P n) (w.att n) (w.res n)) (books (shown (update P u q) n) (v.att n) (v.res n))) :
    Ties rowOf n (v.put u y) (update P u q) where
  proc u' := by
    by_cases e : u' = u
    · subst e; simpa [World.put] using hy
    · simpa [World.put, hp, update_of_ne e] using h.proc u'
  rows u' := by
    by_cases e : u' = u
    · subst e; simpa using hr
    · simpa [update_of_ne e] using h.rows u'
  cred u' c := cred ((), u', c)
  run := h.run.trans run
theorem moves (hy : IsProcess y q) (hr : Rows rowOf q) (hp : v.proc = w.proc)
    (cred : ∀ x : Unit × U × Bytes, v.credit n x.2 = shown (update P u q) n x)
    (run : Reach (rowOf n) (books (shown P n) (w.att n) (w.res n)) (books (shown (update P u q) n) (v.att n) (v.res n))) :
    Moves rowOf n w P (v.put u y) := ⟨_, h.put hy hr hp cred run, run⟩
/-- A call that changes no credit and no count under n. -/
theorem same (hy : IsProcess y q) (hr : Rows rowOf q) (e : q.credit n = (P u).credit n) (hp : v.proc = w.proc)
    (hc : v.credit n = w.credit n) (ha : v.att n = w.att n) (hs : v.res n = w.res n) : Moves rowOf n w P (v.put u y) :=
  h.moves hy hr hp (fun x => by rw [shown_same e, hc]; exact h.cred x.2.1 x.2.2) (by rw [shown_same e, ha, hs])
theorem sets (u c k) (x : Unit × U × Bytes) :
    update w.credit n (update (w.credit n) (u, c) k) n x.2 = shown (update P u ((P u).set n c k)) n x := by
  rw [update_self, shown_set, update_apply]
  split_ifs
  · rfl
  · exact h.cred x.2.1 x.2.2
theorem fit (u) {o : Name} (e : o.ρ = rowOf o.gid) : Fit (P u) o := fun _ hx _ => ((h.rows u).row hx).trans e.symm
end Ties
omit [rime_earned.Ext] in
theorem passed_of {σ α β γ : Type} {R : α → β → Prop} {s : σ} {r z} (h : Ends R s r z) (a a' : γ) :
    ((∀ x b, z ≠ .next x b) → passed r a a' = a') ∧ ∀ x b, z = .next x b → passed r a a' = a := by
  rcases r with x | e
  · cases z <;> first | exact ⟨fun f => (f _ _ rfl).elim, fun _ _ _ => rfl⟩ | exact h.elim
  · exact ⟨fun _ => rfl, fun _ _ f => by subst f; cases e <;> exact h.elim⟩
omit [rime_earned.Ext] in
theorem returns {α β : Type} {x : Result α} {f : α → Result β} {z} (h : x >>= f = ok z) : ∃ a, f a = ok z := by
  cases x with
  | ret a => exact ⟨a, by simpa using h⟩
  | _ => simp at h
open Late in
/-- On a request of any length, Respond ends as the step says, or it refuses and the process stays. -/
theorem respond_any (C : Laws φ) {y s d r y'} (hy : IsProcess y p) {account} {b : Slice U8} (hs : IsFlagged s d) (hf : Fit p d.owner)
    (e : session.Flagged.respond s y account b = ok (r, y')) : ((∃ x, r = .Err x) ∧ y' = y) ∨
      let z := d.respond φ p (bytes account.val) (bytes b.val); Ends IsFlagged s r z.1 ∧ IsProcess y' z.2 := by
  unfold session.Flagged.respond at e
  rw [array_ne, bind_tc_ok] at e
  split at e
  · cases (Result.ok.injEq ..).mp e; exact .inl ⟨⟨_, rfl⟩, rfl⟩
  next h =>
  have own : bytes account.val = d.owner.account :=
    not_not.1 fun c => h (decide_eq_true ((stranger_iff hs.owner account).2 c))
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (asked_spec b)
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (covers_spec hy s.name.gid s.name.account k)
  rw [ek, bind_tc_ok, ec, bind_tc_ok] at e
  rw [hs.owner.2.2.1, hs.owner.2.2.2.1, hk] at hc
  split at e
  · next t =>
    obtain ⟨⟨v, q⟩, ev, h1, h2⟩ := spec_imp_exists (respond_step_spec C hy b hs hf (hc.1 t))
    obtain ⟨v', ev', h3⟩ := spec_imp_exists (ended_spec (p := p) s d.owner h1)
    rw [ev, bind_tc_ok] at e
    change (session.ended _ v >>= _) = _ at e
    rw [ev', bind_tc_ok] at e
    cases (Result.ok.injEq ..).mp e
    rw [respond_eq, own, if_neg fun l => l.2 (hc.1 t)]
    exact .inr ⟨h3, h2⟩
  · iterate 3 obtain ⟨_, e⟩ := returns e
    cases (Result.ok.injEq ..).mp e; exact .inl ⟨⟨_, rfl⟩, rfl⟩
theorem Ties.step (C : Laws φ) (h : Ties rowOf n w P) {w'} (s : Call states rowOf w w') : Moves rowOf n w P w' := by
  cases s with
  | new u machine label y e =>
    have hy := post (process_claims.new machine label) e
    refine h.moves hy (fun _ m => nomatch m) rfl (fun x => ?_) ?_
    · rw [shown_put]
      show (if x.2.1 = u then 0 else w.credit n x.2) = _
      split_ifs
      · rfl
      · exact h.cred x.2.1 x.2.2
    · exact loses u (P u).accounts (fun _ hb => outside (h.proc u) hb) fun x => shown_put u _ x
  | «admit» u account y room e =>
    have l := congrArg List.length (h.proc u).accounts.1
    have hy := post (process_claims.admit _ _ account (h.proc u) (by simp at l; scalar_tac)) e
    refine h.same hy ?_ ?_ rfl rfl rfl rfl <;>
      unfold Process.admit <;> split_ifs <;> first | exact h.rows u | rfl
  | takeUp u x a date b y hx row room e =>
    have l := (h.proc u).keys.1.length_eq
    refine h.same (post (process_claims.takeUp _ _ x a date (h.proc u) hx (by scalar_tac)) e).2 ?_ ?_ rfl rfl rfl rfl <;>
      unfold Process.takeUp <;> split_ifs <;> first | exact h.rows u | rfl | skip
    intro k m
    rcases List.mem_append.1 m with m | m
    · exact h.rows u k m
    · rw [List.mem_singleton.1 m]; exact row
  | commit u account fresh b r y e =>
    obtain ⟨k, c⟩ := commit_keeps φ (P u) (bytes account.val) (bytes b.val) (bytes fresh.val)
    exact h.same (post (commit_spec C (h.proc u) account fresh b) e).2 (fun x m => h.rows u x (k ▸ m)) (by rw [c]) rfl rfl rfl rfl
  | «open» u s d account f F set b r y hs row hF e =>
    obtain ⟨he, hy⟩ := post (open_spec C (h.proc u) account set b hs hF (h.fit u row)) e
    rcases open_cases φ (P u) (bytes account.val) (bytes b.val) d F set.val with ⟨k, no⟩ | ⟨o, z, x, hx, k⟩
    · rw [(passed_of he _ _).1 no]
      exact h.same (k ▸ hy) (h.rows u) rfl rfl rfl rfl rfl
    rw [k] at he hy
    rw [(passed_of he _ _).2 _ _ rfl]
    by_cases g : d.owner.gid = n
    · subst g
      rw [(h.rows u).row hx] at hy
      refine h.moves hy (h.rows u) rfl (fun x => ?_) (.single ?_)
      · rw [← h.sets, ← h.cred, ← row]; rfl
      · dsimp only [World.earn]
        rw [update_self, row]
        exact earns (u, bytes account.val) (shown_set u _ _)
    · exact h.same hy (h.rows u) (set_other g) rfl (update_of_ne (Ne.symm g) ..) (update_of_ne (Ne.symm g) ..) rfl
  | respond u s d account b r y hs row e =>
    rcases respond_any C (h.proc u) hs (h.fit u row) e with ⟨⟨x, rfl⟩, rfl⟩ | ⟨he, hy⟩
    · exact h.same (v := w) (h.proc u) (h.rows u) rfl rfl rfl rfl rfl
    rcases respond_cases φ (P u) (bytes account.val) (bytes b.val) d with ⟨k, no⟩ | ⟨o, z, x, hx, le, k⟩
    · rw [(passed_of he _ _).1 no]
      exact h.same (k ▸ hy) (h.rows u) rfl rfl rfl rfl rfl
    rw [k] at he hy
    rw [(passed_of he _ _).2 _ _ rfl]
    by_cases g : d.owner.gid = n
    · subst g
      rw [(h.rows u).row hx, bytes_length] at hy le
      refine h.moves hy (h.rows u) rfl (fun x => ?_) (.single ?_)
      · rw [← h.sets, ← h.cred, ← row]; rfl
      · dsimp only [World.pay]
        rw [update_self]
        exact pays (u, bytes account.val) _ le (shown_set u _ _)
    · exact h.same hy (h.rows u) (set_other g) rfl (update_of_ne (Ne.symm g) ..) rfl (update_of_ne (Ne.symm g) ..)
end Earned
theorem credit_claim [rime_earned.Ext] {φ : Fns} (C : Laws φ) : CreditClaim states := by
  intro U rowOf start w hs hw gid
  obtain ⟨P, h⟩ : ∃ P, Earned.Ties rowOf (bytes gid.val) w P := by
    induction hw with
    | refl =>
      choose machine label e using hs
      exact ⟨fun u => .new (bytes (machine u).val) (bytes (label u).val), fun u => (Earned.post (process_claims.new _ _) (e u) :),
        fun _ _ m => (nomatch m), fun _ _ => rfl, .refl⟩
    | tail _ s ih => exact ih.elim fun _ h => (h.step C s).imp fun _ k => k.1
  refine ⟨fun u account => ?_, ?_, by simpa [Earned.books] using (RimeEarned.counting _ _ _ _ _ h.run ()).1, fun w' s => ?_⟩
  · rw [h.cred]; exact (process_claims.shows _ _ gid (h.proc u)).2.2 account
  · rw [h.read]; exact h.run
  · obtain ⟨P', h', run⟩ := h.step C s
    rw [h.read, h'.read]; exact run
end Refine.RimeEarned
