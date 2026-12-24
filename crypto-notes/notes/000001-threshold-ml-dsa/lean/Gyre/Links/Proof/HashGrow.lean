import Gyre.Links.Proof.HashDefs
/-! # The record under fixed tables: growth, and what a hashed input means -/
noncomputable section
namespace Gyre.Links.Hashed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators ENNReal
set_option linter.unusedSectionVars false
variable {p : Setup} {π : Primitives} [Inhabited π.kem.CT]

structure Grows (c c' : Core p π) : Prop where
  get : ∀ d, ∀ m ∈ c.get d, c'.get d = some m
  entry : ∀ sid i d, i ∈ p.C → ∀ w ∈ c.wires sid i d, c'.wires sid i d = some w
namespace Grows
variable {c c' c'' : Core p π}
theorem refl (c : Core p π) : Grows c c := ⟨fun _ _ h => h, fun _ _ _ _ _ h => h⟩
theorem trans (a : Grows c c') (b : Grows c' c'') : Grows c c'' :=
  ⟨fun d m h => b.get d m (a.get d m h), fun s i d hi w h => b.entry s i d hi w (a.entry s i d hi w h)⟩
variable (h : Grows c c')
include h
theorem pick {α : Type} (f : Meaning p π → Option α) {d a} (e : (c.get d).bind f = some a) : (c'.get d).bind f = some a := by
  obtain ⟨m, hm, e⟩ := Option.bind_eq_some_iff.1 e
  rw [h.get d m hm]; exact e
theorem wire {d a} (e : c.wire d = some a) : c'.wire d = some a := h.pick _ e
theorem batch {d a} (e : c.batch d = some a) : c'.batch d = some a := h.pick _ e
theorem script {d a} (e : c.script d = some a) : c'.script d = some a := h.pick _ e
theorem label {d a} (e : c.label d = some a) : c'.label d = some a := h.pick _ e
theorem body {d a} (e : c.body d = some a) : c'.body d = some a := h.pick _ e
theorem job {a b} (e : c.job a = some b) : c'.job a = some b := by
  cases a with
  | keygen => exact e
  | sign d w B =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [Core.job, h.label hl]
theorem within {b d a} (e : c.within b d = some a) : c'.within b d = some a := by
  simp only [Core.within, Option.map_eq_some_iff, Option.filter_eq_some_iff] at e ⊢
  obtain ⟨y, ⟨hy, hb⟩, e⟩ := e
  exact ⟨y, ⟨h.script hy, hb⟩, e⟩
theorem claim {b y a} (e : c.claim b y = some a) : c'.claim b y = some a := by
  cases y with
  | vouch V =>
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [Core.claim, h.within hl]
  | shares V d =>
    simp only [Core.claim, Option.bind_eq_bind, Option.bind_eq_some_iff] at e ⊢
    obtain ⟨W, hW, v, hv, e⟩ := e
    exact ⟨W, h.within hW, v, h.body hv, e⟩
  | vote => exact e
theorem wires {sid i d w} (e : c.wires sid i d = some w) : c'.wires sid i d = some w := by
  by_cases hi : i ∈ p.C
  · exact h.entry _ _ _ hi _ e
  · simp only [Core.wires, hi, if_false] at e ⊢
    split_ifs at e with ha
    · have hb : ∀ l, ∀ a ∈ d l, c'.wire a = c.wire a := fun l a hl => by
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (ha l a hl)
        rw [hu, h.wire hu]
      rw [if_pos fun l a hl => by rw [hb l a hl]; exact ha l a hl, ← e]
      congr 1; funext l
      cases hd : d l with
      | none => rfl
      | some a => exact hb l a hd
end Grows
theorem within_eq {c : Core p π} {d b W} (e : c.script d = some (b, W)) : c.within b d = some W := by simp [Core.within, e]
theorem script_of_within {c : Core p π} {d b W} (e : c.within b d = some W) : c.script d = some (b, W) := by
  simp only [Core.within, Option.map_eq_some_iff, Option.filter_eq_some_iff, decide_eq_true_eq] at e
  obtain ⟨⟨b', W'⟩, ⟨hy, rfl⟩, rfl⟩ := e
  exact hy

variable (g : Tables p π)
/-- The record is well formed, and its log is that of the tables. -/
structure Good (r : Rec p π) : Prop where
  wf : Wf r.1 r.2
  table : ∀ x d k, (x, d, k) ∈ r.2.log → x.digest (g.2 x) = some d
  gam : ∀ d b W, r.1.script d = some (b, W) → ∀ i, ∀ k ∈ W.heads i, k.gamma = g.1 (.deal b i k.wires)
variable {g}
theorem val_hash (c : Core p π) (x : Node p π) : val g c (.hash x) = g.2 (.hash x) := rfl
theorem next_grows (hK : Keeps) (r : Rec p π) (x : In p π) : Grows r.1 (r.next g x).1 :=
  ⟨(hK p π r.1 r.2 x _ _).1.1, (hK p π r.1 r.2 x _ _).1.2.1⟩
theorem next_bad (hK : Keeps) (r : Rec p π) (x : In p π) (h : r.2.bad) : (r.next g x).2.bad := (hK p π r.1 r.2 x 0 _).1.2.2.2.2 h
theorem next_log (hK : Keeps) (r : Rec p π) (x : In p π) : ∀ y ∈ r.2.log, y ∈ (r.next g x).2.log := (hK p π r.1 r.2 x 0 _).1.2.2.2.1
theorem after_seen (c : Core p π) (x : In p π) γ v : ∀ y ∈ c.seen, y ∈ (c.after x γ v).seen := by
  have hb : (c.before x).seen = c.seen := by
    have hs : ∀ (c : Core p π) s i d, (c.sight s i d).seen = c.seen := fun c s i d => by unfold Core.sight; split_ifs <;> rfl
    unfold Core.before
    split
    · exact hs ..
    · rename_i sid _ h
      induction (List.finRange p.N) generalizing c with
      | nil => rfl
      | cons a l ih => rw [List.foldl_cons, ih]; cases h a <;> simp [hs]
    · rfl
  intro y hy
  unfold Core.after
  dsimp only
  split
  · split_ifs
    · rwa [hb]
    · exact List.mem_cons_of_mem _ (by rwa [hb])
  · rwa [hb]
/-- A quiet input leaves a good record as it is. -/
theorem next_quiet {r : Rec p π} (h : r.1.entries.length < 2 ^ 300) {x : In p π} (q : x.loud = false) : r.next g x = r := by
  obtain ⟨c, S, l, b⟩ := r
  have hb : (b ∨ 2 ^ 300 ≤ c.entries.length) = b := propext ⟨fun x => x.elim id fun y => absurd y (not_le.2 h), Or.inl⟩
  cases x <;> simp_all [In.loud, Rec.next, Core.after, Core.before, In.digest, Ghost.step]
theorem before_means (c : Core p π) (x : In p π) : (c.before x).means = c.means ∧ (c.before x).seen = c.seen := by
  have hs : ∀ (c : Core p π) s i d, (c.sight s i d).means = c.means ∧ (c.sight s i d).seen = c.seen := fun c s i d => by
    unfold Core.sight; split_ifs <;> exact ⟨rfl, rfl⟩
  unfold Core.before
  split
  · exact hs ..
  · rename_i sid _ h
    induction (List.finRange p.N) generalizing c with
    | nil => exact ⟨rfl, rfl⟩
    | cons a l ih => rw [List.foldl_cons, (ih _).1, (ih _).2]; cases h a <;> simp [hs]
  · exact ⟨rfl, rfl⟩
theorem before_get (c : Core p π) (x : In p π) (d) : (c.before x).get d = c.get d := by simp only [Core.get, (before_means c x).1]
theorem get_after {c : Core p π} {x : In p π} {γ v d m} (e : (c.after x γ v).get d = some m) :
    c.get d = some m ∨ (x.digest v = some d ∧ (c.before x).meaning γ x = some m) := by
  unfold Core.after at e
  dsimp only at e
  split at e
  · rename_i d' hd
    split_ifs at e
    · exact .inl (by rwa [before_get] at e)
    · simp only [Core.get, List.find?_append, (before_means c x).1] at e ⊢
      cases hf : c.means.find? (·.1 = d) with
      | some y => left; simpa [hf] using e
      | none =>
        right
        cases hm : (c.before x).meaning γ x with
        | none => simp [hf, hm] at e
        | some m' =>
          simp only [hf, hm, Option.map_some, Option.toList_some, Option.none_or, List.find?_singleton] at e
          split_ifs at e with h
          · simp only [decide_eq_true_eq] at h
            simp only [Option.map_some, Option.some.injEq] at e
            exact ⟨h ▸ hd, e ▸ rfl⟩
          · simp at e
  · exact .inl (by rwa [before_get] at e)
theorem val_deal {c : Core p π} {sid i d b w} (hb : c.batch sid = some b) (hw : c.wires sid i d = some w) :
    val g c (.deal sid i d) = g.1 (.deal b i w) := by simp [val, Core.route, hb, hw]
theorem script_get {c : Core p π} {d b W} : c.script d = some (b, W) ↔ c.get d = some (.script b W) := by
  unfold Core.script; cases c.get d with
  | none => simp
  | some m => cases m <;> simp
theorem log_next {r : Rec p π} {x : In p π} {y} (h : y ∈ (r.next g x).2.log) :
    y ∈ r.2.log ∨ (y.1 = x ∧ x.digest (val g (r.1.before x) x) = some y.2.1) := by
  simp only [Rec.next, Ghost.step] at h
  split at h
  · rename_i d hd
    split_ifs at h
    all_goals first | exact .inl h | (rcases List.mem_cons.1 h with rfl | h; exact .inr ⟨rfl, hd⟩; exact .inl h)
  · exact .inl h
theorem next_good (hK : Keeps) {r : Rec p π} (h : Good g r) (x : In p π) (nb : ¬ (r.next g x).2.bad) : Good g (r.next g x) := by
  refine ⟨((hK p π r.1 r.2 x _ _).2.1 h.wf nb).1, fun y d k hy => ?_, fun d b W e i k hk => ?_⟩
  · rcases log_next hy with hy | ⟨rfl, hy⟩
    · exact h.table _ _ _ hy
    · cases y <;> first | exact hy | simp [In.digest] at hy
  · rcases get_after (script_get.1 e) with e | ⟨-, e⟩
    · exact h.gam d b W (script_get.2 e) i k hk
    · rcases x with _ | _ | _ | _ | _ | _ | _ | _ | x | _ <;> try simp [Core.meaning] at e
      rcases x with _ | _ | ⟨sid, D, hd⟩ | ⟨V, ev⟩ | _ | _ <;> simp only [Core.meaning, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.map_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false, exists_false] at e
      · obtain ⟨b', hb, e⟩ := e
        split_ifs at e
        simp only [Option.some.injEq, Meaning.script.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨a, ha, hk⟩ := Option.bind_eq_some_iff.1 hk
        obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hk
        simp only [gammas, ha, Option.elim_some]
        exact val_deal hb hw
      · obtain ⟨⟨b', W'⟩, hy, e⟩ := e
        simp only [Meaning.script.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact h.gam V _ W' (script_get.2 (by rw [← before_get _ (.hash (.next V ev))]; exact script_get.1 hy)) i k hk
      · obtain ⟨_, _, e⟩ := e
        split_ifs at e <;> simp [Option.bind_eq_some_iff] at e
/-- After a call of the hash, the input is in the log with its digest. -/
theorem logged {r : Rec p π} (h : Good g r) (x : Node p π) : ∃ k, (.hash x, g.2 (.hash x), k) ∈ (r.next g (.hash x)).2.log := by
  by_cases hx : In.hash x ∈ r.1.seen
  · obtain ⟨d, k, hd⟩ := (h.wf.seen _).1 hx
    have := h.table _ _ _ hd
    simp only [In.digest, Option.some.injEq] at this
    exact ⟨k, by simpa [Rec.next, Ghost.step, In.digest, hx, this] using hd⟩
  · exact ⟨r.1.seen.length, by simp [Rec.next, Ghost.step, In.digest, hx, val_hash]⟩
/-- A logged input has its meaning in the present record. -/
theorem means_now {r : Rec p π} (h : Good g r) {x : Node p π} {d k} (hx : (In.hash x, d, k) ∈ r.2.log) :
    ∃ γ, r.1.get d = (r.1.sized k).meaning γ (.hash x) :=
  (h.wf.spec _ _ _ hx).elim id fun ⟨_, _, _, _, e, _⟩ => by simp at e
end Gyre.Links.Hashed
