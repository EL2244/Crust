import LargeTables.Proof.Honest.Passes
import Common.KeyOnly.Statement

/-! # A batch passes beside corrupt holders

The adversary runs the code of the holders in C itself, on a state of its own, and hands all other calls on. -/
noncomputable section
namespace LargeTables.Witness.Honest
open Finset Function Classical Common Common.Prog SeedEngine LargeTables.Setting
open Common.KeyOnly (Only)
variable {G : Setting} (C C' : Finset G.H) (X : G.Profile)

/-- The holder that a call addresses. -/
def target : G.Call → Option G.H | .draw i | .start i .. | .reply i .. | .result i _ => some i | _ => none
/-- The host between an environment for honest holders and the engine with the corrupt holders C. -/
def beside (c : G.Call) (own : G.Real) : Prog G.Call (Call.Ans G) (Call.Ans G c × G.Real) :=
  if ∃ i ∈ target c, i ∈ C then (engine ∅ C' X c own).via fun z => call (R := Call.Ans G) (.hash z)
  else (·, match c with | .fix k => { own with parties := own.parties.fix k } | .store ρ l y => { own with store := own.store.put ρ l y } | _ => own) <$> call c

variable {C C' X} {t : G.Table}
/-- The state b with the part of holder i from a. -/
def graft (i : G.H) (a b : G.Real) : G.Real := { b with
  parties := { b.parties with runs := update b.parties.runs i (a.parties.runs i) }
  salts := ⟨update b.salts.count i (a.salts.count i), update b.salts.newest i (a.salts.newest i)⟩
  memory := update b.memory i (a.memory i) }
/-- The tables have the same pads and MACs. -/
def Level (u t : G.Table) : Prop := u.mac = t.mac ∧ u.list = t.list ∧ u.pad = t.pad ∧ u.level = t.level ∧ u.blind = t.blind
/-- Both states have the hidden streams t, name the same streams, with the pads and MACs of t, and have one store. -/
def Alike (t : G.Table) (a b : G.Real) : Prop := (a.parties.hid = t ∧ b.parties.hid = t) ∧ b.parties.known = a.parties.known ∧
  (∀ k ∈ a.parties.known, ∀ P, Level (k P) t) ∧ b.store = a.store
def SameAt (i : G.H) (a b : G.Real) : Prop := b.parties.runs i = a.parties.runs i ∧ b.salts.count i = a.salts.count i ∧ b.salts.newest i = a.salts.newest i ∧
  b.memory i = a.memory i
theorem table_eq {s : G.Parties} {κ} (h : s.hid = t) (e : s.known = κ) (k : ∀ k ∈ κ, ∀ P, Level (k P) t) (D : Finset G.H) (P : G.Program) :
    s.table D C' P = Table.mix ∅ C' t (κ.getD (fun _ => t) P) := by
  have : Level (κ.getD (fun _ => t) P) t := by cases κ; exacts [⟨rfl, rfl, rfl, rfl, rfl⟩, k _ rfl P]
  rw [Parties.table, h, e]; simp only [Table.mix, this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2, ite_self]
theorem graft_self {i : G.H} {a b : G.Real} (h : SameAt i a b) : graft i a b = b := by simp only [graft, ← h.1, ← h.2.1, ← h.2.2.1, ← h.2.2.2, update_eq_self]
/-- A call reads and writes the part of its holder alone. -/
theorem engine_local {D : Finset G.H} {c : G.Call} {i : G.H} (hc : target c = some i) (hi : i ∉ D) {a b : G.Real} (h : Alike t a b) (e : SameAt i a b) :
    engine D C' X c b = (fun r => (r.1, graft i r.2 b)) <$> engine ∅ C' X c a := by
  have ta (s : G.Parties) (x : s.hid = a.parties.hid) (y : s.known = a.parties.known) (D P) := table_eq (C' := C') (x.trans h.1.1) y h.2.2.1 D P
  have tb (s : G.Parties) (x : s.hid = b.parties.hid) (y : s.known = b.parties.known) (D P) := table_eq (C' := C') (x.trans h.1.2) (y.trans h.2.1) h.2.2.1 D P
  obtain ⟨e₁, e₂, e₃, e₄⟩ := id e
  cases c <;> cases hc
  · simp only [engine, hi, notMem_empty, not_false_eq_true, true_and, h.2.1]
    split_ifs
    · simp only [Functor.map_map, graft, Salts.draw, update_self, ← e₁, ← e₂, ← e₄, update_eq_self]
    · simp only [map_pure, graft_self e]
  · simp only [engine]
    split
    · simp only [map_pure, graft_self e]
    · simp only [h.2.2.2, e₃, e₄]
      split_ifs
      · simp only [Functor.map_map, Parties.begin, ta _ rfl rfl, tb _ rfl rfl, graft, Salts.spend, put, update_self, ← e₁, ← e₂, ← e₄, update_eq_self, h.2.2.2]
      · simp only [map_pure, graft_self e]
  · rename_i n r
    simp only [engine, Parties.reply, congrFun e₁ n]
    cases a.parties.runs i n
    case live L =>
      simp only [Functor.map_map, ta _ rfl rfl, tb _ rfl rfl]
      congr 1; funext o
      simp only [Parties.result, put, update_self, graft, ← e₁, ← e₂, ← e₃, update_eq_self]
      cases o.2
      case passed L' =>
        have x (R) := ta { a.parties with runs := R } rfl rfl ∅ L'.prog
        have y (R) := tb { b.parties with runs := R } rfl rfl D L'.prog
        simp only [x, y, update_self, e₄]
      all_goals simp only [← e₄, update_eq_self]
    all_goals simp only [map_pure]; exact congrArg (fun s => pure (_, s)) (graft_self e).symm
  · rename_i n
    simp only [engine, map_pure, graft_self e, Parties.result, congrFun e₁ n, ta _ rfl rfl, tb _ rfl rfl]
/-- The state s of the engine with no corrupt holder is split into the own state and the state r of the engine with C. -/
def Shared (C : Finset G.H) (t : G.Table) (s own r : G.Real) : Prop := Alike t s own ∧ Alike t s r ∧ ∀ j, SameAt j s (if j ∈ C then own else r)
theorem law_hashes {α : Type} (m : G.Code α) (r : G.Real) (T) : lawWith (under (ro (Hash.law G)) (engine C C' X)) (m.via fun z => call (R := Call.Ans G) (.hash z)) (r, T) =
    (lawWith (ro (Hash.law G)) m T).map fun v => (v.1, r, v.2) := by
  induction m generalizing T with
  | ret a => exact (PMF.pure_map (fun v : α × Tab (Hash.Ans G) => (v.1, r, v.2)) (a, T)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b T)).trans (PMF.map_bind ..).symm
  | ask z k ih =>
    rw [show (ask z k).via (fun z => call (R := Call.Ans G) (.hash z)) = call (R := Call.Ans G) (.hash z) >>= fun a => (k a).via fun z => call (R := Call.Ans G) (.hash z) from rfl,
      lawWith_seq, lawWith_call]
    simp only [under, engine, lawWith_map, lawWith_call, PMF.map_comp, PMF.bind_map, lawWith, PMF.map_bind, comp_def, ih]
theorem Shared.graft {s own r s' : G.Real} {i : G.H} (h : Shared C t s own r) : Shared C t (graft i s' s) (if i ∈ C then graft i s' own else own) (if i ∈ C then r else graft i s' r) := by
  refine ⟨by split_ifs <;> exact h.1, by split_ifs <;> exact h.2.1, fun j => ?_⟩
  have := h.2.2 j
  by_cases e : j = i
  · subst e; by_cases c : j ∈ C <;> simp [SameAt, Honest.graft, c]
  · by_cases c : j ∈ C <;> by_cases d : i ∈ C <;> simpa [SameAt, Honest.graft, c, d, e] using this
theorem step_lifts {c : G.Call} (hc : ∀ k, c = .fix k → ∀ P, Level (k P) t) {s own r : G.Real} (h : Shared C t s own r) {T} : ∀ y ∈ (host C' X c (s, T)).support,
    ∃ own' r', ((y.1, own'), r', y.2.2) ∈ (lawWith (under (ro (Hash.law G)) (engine C C' X)) (beside C C' X c own) (r, T)).support ∧ Shared C t y.2.1 own' r' := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  cases e : target c with
  | some i =>
    have self : v.1.2 = graft i v.1.2 s := by
      rw [engine_local (t := t) e (notMem_empty i) ⟨⟨h.1.1.1, h.1.1.1⟩, rfl, h.1.2.2.1, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩] at hv
      obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hv
      simp only [graft, update_self]
    have next := h.graft (i := i) (s' := v.1.2)
    rw [← self] at next
    refine ⟨_, _, ?_, next⟩
    have at' := h.2.2 i
    by_cases d : i ∈ C
    · simp only [if_pos d] at at' ⊢
      rw [beside, if_pos ⟨i, e, d⟩, law_hashes, engine_local e (notMem_empty i) h.1 at']
      exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_map.2 ⟨v, hv, rfl⟩, rfl⟩
    · simp only [if_neg d] at at' ⊢
      rw [beside, if_neg fun ⟨j, a, b⟩ => d (Option.some.inj (e.symm.trans a) ▸ b)]
      refine mem_lawWith_map.2 ⟨(v.1.1, graft i v.1.2 r, v.2), ?_, by cases c <;> first | rfl | cases e⟩
      rw [lawWith_call, under, engine_local e d h.2.1 at']
      exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_map.2 ⟨v, hv, rfl⟩, rfl⟩
  | none =>
    rw [beside, if_neg (by simp [e])]
    cases c <;> try cases e
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
      exact ⟨own, r, mem_lawWith_map.2 ⟨(w.1, r, w.2), by rw [lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_map.2 ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, h⟩
    · rename_i k
      obtain rfl := mem_lawWith_pure.1 hv
      refine ⟨_, _, mem_lawWith_map.2 ⟨((), { r with parties := r.parties.fix k }, T),
        by rw [lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩, rfl⟩, ?_⟩
      have k' : ∀ x ∈ (s.parties.fix k).known, ∀ P, Level (x P) t := fun x hx => by
        cases hx; cases z : s.parties.known; exacts [hc k rfl, h.1.2.2.1 _ z]
      exact ⟨⟨h.1.1, by simp only [Parties.fix, h.1.2.1], k', h.1.2.2.2⟩, ⟨h.2.1.1, by simp only [Parties.fix, h.2.1.2.1], k', h.2.1.2.2.2⟩,
        fun j => by have := h.2.2 j; split_ifs at this ⊢ <;> exact this⟩
    · rename_i ρ l y
      obtain rfl := mem_lawWith_pure.1 hv
      refine ⟨_, _, mem_lawWith_map.2 ⟨((), { r with store := r.store.put ρ l y }, T),
        by rw [lawWith_call]; exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩, rfl⟩, ?_⟩
      exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp only [h.1.2.2.2]⟩, ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, by simp only [h.2.1.2.2.2]⟩,
        fun j => by have := h.2.2 j; split_ifs at this ⊢ <;> exact this⟩
theorem path_lifts {α : Type} {m : Prog G.Call (Call.Ans G) α} (hm : Only (fun c => ∀ k, c = .fix k → ∀ P, Level (k P) t) m) {s own r : G.Real} (h : Shared C t s own r) {T} :
    ∀ z ∈ (lawWith (host C' X) m (s, T)).support, ∃ own' u, ((z.1, own'), u) ∈ (lawWith (under (ro (Hash.law G)) (engine C C' X)) (m.serve (beside C C' X) own) (r, T)).support := by
  induction m generalizing s own r T with
  | ret a => intro z hz; obtain rfl := mem_lawWith_pure.1 hz; exact ⟨own, _, mem_lawWith_pure.2 rfl⟩
  | draw l k ih =>
    intro z hz
    obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨o, u, p⟩ := ih b (hm b hb) h z hz
    exact ⟨o, u, (PMF.mem_support_bind_iff ..).2 ⟨b, hb, p⟩⟩
  | ask c k ih =>
    intro z hz
    obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    obtain ⟨o₁, r₁, p₁, h₁⟩ := step_lifts hm.1 h y hy
    obtain ⟨o, u, p⟩ := ih y.1 (hm.2 _) h₁ z hz
    exact ⟨o, u, mem_lawWith_seq.2 ⟨_, p₁, p⟩⟩
/-- The honest holders have the same parts in both states. -/
def Twinned (C : Finset G.H) (t : G.Table) (s r : G.Real) : Prop := Alike t s r ∧ ∀ j ∉ C, SameAt j s r
theorem pair_step {o : (z : G.Hash) → Unit → PMF (Hash.Ans G z × Unit)} {c : G.Call} (hc : ∀ k, c = .fix k → ∀ P, Level (k P) t) {s r : G.Real} (h : Twinned C t s r) :
    ∀ y ∈ (under o (engine ∅ C' X) c (s, ())).support, (∃ i ∈ target c, i ∈ C) ∧ Twinned C t y.2.1 r ∨
      ¬ (∃ i ∈ target c, i ∈ C) ∧ ∃ r', (y.1, r', ()) ∈ (under o (engine C C' X) c (r, ())).support ∧ Twinned C t y.2.1 r' := by
  intro y hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  cases e : target c with
  | some i =>
    have self : v.1.2 = graft i v.1.2 s := by
      rw [engine_local (t := t) e (notMem_empty i) ⟨⟨h.1.1.1, h.1.1.1⟩, rfl, h.1.2.2.1, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩] at hv
      obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hv
      simp only [graft, update_self]
    by_cases d : i ∈ C
    · refine .inl ⟨⟨i, rfl, d⟩, ?_⟩
      dsimp only; rw [self]
      exact ⟨h.1, fun j hj => by simpa [SameAt, graft, show j ≠ i by rintro rfl; exact hj d] using h.2 j hj⟩
    · refine .inr ⟨by simpa using d, graft i v.1.2 r, ?_, ?_⟩
      · rw [under, engine_local e d h.1 (h.2 i d)]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_map.2 ⟨v, hv, rfl⟩, rfl⟩
      · dsimp only; rw [self]
        refine ⟨h.1, fun j hj => ?_⟩
        by_cases u : j = i
        · subst u; simp [SameAt, graft]
        · simpa [SameAt, graft, u] using h.2 j hj
  | none =>
    refine .inr ⟨by simp, ?_⟩
    cases c <;> try cases e
    · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hv
      exact ⟨r, (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_map.2 ⟨w, hw, rfl⟩, rfl⟩, h⟩
    · rename_i k
      obtain rfl := mem_lawWith_pure.1 hv
      refine ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩, ⟨h.1.1, by simp only [Parties.fix, h.1.2.1], fun x hx => ?_, h.1.2.2.2⟩, h.2⟩
      cases hx; cases z : s.parties.known; exacts [hc k rfl, h.1.2.2.1 _ z]
    · obtain rfl := mem_lawWith_pure.1 hv
      exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨_, mem_lawWith_pure.2 rfl, rfl⟩, ⟨h.1.1, h.1.2.1, h.1.2.2.1, by simp only [h.1.2.2.2]⟩, h.2⟩

section Only
variable {Q α β : Type} {R : Q → Type} {E : Q → Prop}
theorem only_seq {x : Prog Q R α} {f : α → Prog Q R β} (a : Only E x) (b : ∀ y, Only E (f y)) : Only E (x >>= f) := by
  induction x with
  | ret y => exact b y
  | draw l k ih => exact fun y hy => ih y (a y hy)
  | ask c k ih => exact ⟨a.1, fun y => ih y (a.2 y)⟩
end Only
theorem only_all {β : Type} [Inhabited β] {E : G.Call → Prop} {f : G.H → Prog G.Call (Call.Ans G) β} (h : ∀ j, Only E (f j)) : Only E (all f) := by
  unfold all
  generalize (default : G.H → β) = y
  induction (univ : Finset G.H).toList generalizing y with
  | nil => trivial
  | cons j l ih => rw [List.foldlM_cons, map_eq_pure_bind]; exact only_seq (only_seq (h j) fun _ => trivial) ih
/-- **A batch passes beside any set of corrupt holders** that run the code of the engine, under the premises of Passes, with positive chance: at the point where
the hidden streams are the named ones. -/
theorem passes_beside (G : Setting) (C C' B : Finset G.H) (X : G.Profile) (P : G.Program) (fix) (ask : (G.H → G.Dg) → G.Name) (priv) (t : G.Table)
    (stores : List ((ρ : G.Rg) × G.Stored ρ × (G.H → G.P ρ))) (ok : G.Ok) (g : P.Good) (hc : P.Corrects fix) (hB : #B = G.f) (hX : ∀ s, X (ask s) = some ⟨P, s⟩)
    (hg : ∀ j ρ x, (P.given j (stores.foldl (fun t z => t.put z.1 z.2.1 z.2.2) fun _ _ => none) (fun _ _ _ => none) ρ x).isSome) (small : 15 * G.top * P.load < 1) :
    0 < (real C C' X).Pr (Prod.fst <$> (do
      call (Call.fix fun _ => t); stores.forM fun z => call (Call.store z.1 z.2.1 z.2.2)
      let r ← batch P B fix ask priv 1
      pure (∀ j, r j ≠ none) : Prog G.Call (Call.Ans G) Prop).serve (beside C C' X) { parties := { hid := t } }) := by
  set m : Prog G.Call (Call.Ans G) Prop := (do
      call (Call.fix fun _ => t); stores.forM fun z => call (Call.store z.1 z.2.1 z.2.2)
      let r ← batch P B fix ask priv 1
      pure (∀ j, r j ≠ none)) with hm
  have load : 0 ≤ P.load := sum_nonneg fun _ _ => by positivity
  have low : mean (lawWith (host C' X) m (({ parties := { hid := t } }, fun _ => none) : G.State)) (fun r => ind (¬ r.1)) < 1 := by
    rw [hm, mean_lawWith_call_seq]
    simp only [under, engine, lawWith_pure, PMF.pure_map, mean_pure]
    rw [mean_lawWith_seq]
    refine lt_of_le_of_lt (mean_le _ fun r hr => ?_) (ENNReal.ofReal_lt_one.2 small)
    rw [stores_support (C' := C') (X := X) stores _ r hr, mean_lawWith_seq]
    simp only [mean_lawWith_pure]
    refine (batch_le (C' := C') ok g hc hB hX rfl (fun _ => rfl) rfl rfl (store_fits _ fun _ _ _ e => by simp at e) hg).trans ?_
    rw [show 15 * (G.top : ℝ) * P.load = G.top * (15 * P.load) by ring, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    gcongr; exact g.height_le
  obtain ⟨z, hz, yes⟩ : ∃ z ∈ (lawWith (host C' X) m (({ parties := { hid := t } }, fun _ => none) : G.State)).support, z.1 := by
    by_contra! no
    rw [mean_congr _ (g' := fun _ => 1) fun z hz => ind_pos (no z hz), mean_const] at low
    exact low.false
  have rounds' (c n i w) : Only (fun c : G.Call => ∀ k, c = .fix k → ∀ P, Level (k P) t) (rounds P B c n i w) := by
    induction i generalizing w with
    | zero => trivial
    | succ i ih => exact only_seq (only_all fun _ => ⟨nofun, fun _ => trivial⟩) ih
  have one (c : G.Call) (h : ∀ k, c ≠ .fix k) : Only (fun c : G.Call => ∀ k, c = .fix k → ∀ P, Level (k P) t) (call (R := Call.Ans G) c) :=
    ⟨fun k e => (h k e).elim, fun _ => trivial⟩
  have put (l : List ((ρ : G.Rg) × G.Stored ρ × (G.H → G.P ρ))) : Only (fun c : G.Call => ∀ k, c = .fix k → ∀ P, Level (k P) t)
      (l.forM fun z => call (R := Call.Ans G) (Call.store z.1 z.2.1 z.2.2)) := by
    induction l with
    | nil => trivial
    | cons a l ih => exact ⟨nofun, fun _ => ih⟩
  have run : Only (fun c : G.Call => ∀ k, c = .fix k → ∀ P, Level (k P) t) (batch P B fix ask priv 1) :=
    only_seq (only_all fun j => one (.draw j) nofun) fun _ => only_seq (only_all fun j => one (.start j _ _) nofun) fun _ =>
      only_seq (rounds' ..) fun _ => only_all fun j => one (.result j 1) nofun
  have only : Only (fun c : G.Call => ∀ k, c = .fix k → ∀ P, Level (k P) t) m :=
    only_seq (x := call (Call.fix fun _ => t)) ⟨fun k e _ => Call.fix.inj e ▸ ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ => trivial⟩ fun _ => only_seq (put stores) fun _ => only_seq run fun _ => trivial
  obtain ⟨o, u, p⟩ := path_lifts (C := C) only (own := { parties := { hid := t } }) (r := { parties := { hid := t } })
    ⟨⟨⟨rfl, rfl⟩, rfl, nofun, rfl⟩, ⟨⟨rfl, rfl⟩, rfl, nofun, rfl⟩, fun j => by split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩ z hz
  refine ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ?_) (PMF.apply_ne_top _ _)
  exact (PMF.mem_support_bind_iff ..).2 ⟨({ parties := { hid := t } }, fun _ => none), (PMF.mem_support_bind_iff ..).2 ⟨t, PMF.mem_support_uniformOfFintype _,
    (PMF.mem_support_map_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, rfl⟩⟩,
    (PMF.mem_support_map_iff ..).2 ⟨(z.1, u), mem_lawWith_map.2 ⟨_, p, rfl⟩, eq_true yes⟩⟩

end LargeTables.Witness.Honest
