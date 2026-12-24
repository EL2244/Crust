import ExactSeeds.Robust.Proof.ProgressActsTake
/-! Progress: what the parts of an act of one party keep. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress
open Classical Finset Function Common Engine Setup Relation
open Shares (Rg)
open Setup.Taking
open RobustTools (Committing)
variable {Y : Scene} {m m' : Y.X.Mem} {st st' : Y.X.St} {tl tl' : Y.G.tallies.State} {u v : Y.G.Sight} {e : Y.G.Msg}
  {y : Y.G.Dg × Y.G.Coins} {j : Y.G.H} {n : ℕ} {z : Y.G.Answer Y.ρ} {root : Option Y.G.Dg} {E : Y.G.H → Y.G.Shown} {r : Request Y.Γ}
  {o : List (List Name)}
variable {s s' s'' : Real Y.X}
/-- The state `s'` differs from `s` in the part of `j` and in given pairs only. -/
structure Keep (j : Y.G.H) (s s' : Real Y.X) : Prop where
  level : Acc.Level s.1 s'.1
  batches : s'.2.1.batches = s.2.1.batches
  count : s'.2.1.count = s.2.1.count
  values : s'.2.1.values = s.2.1.values
  others : ∀ l ≠ j, ∀ o, ownOf s'.1 s'.2.1 s'.2.2 o l = ownOf s.1 s.2.1 s.2.2 o l
  runs : ∀ x ∈ (s.2.1.party j).runs, ∃ x' ∈ (s'.2.1.party j).runs, x'.req = x.req
  given : s.2.1.given ⊆ s'.2.1.given
  joined : (s'.2.1.party j).joined = (s.2.1.party j).joined
theorem Keep.refl : Keep j s s := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun _ _ _ => rfl, fun x h => ⟨x, h, rfl⟩, fun _ => id, rfl⟩
theorem Keep.trans (h : Keep j s s') (k : Keep j s' s'') : Keep j s s'' := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := h.level
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := k.level
  exact ⟨⟨b₁.trans a₁, b₂.trans a₂, b₃.trans a₃, b₄.trans a₄, b₅.trans a₅, b₆.trans a₆, b₇.trans a₇⟩, k.batches.trans h.batches,
    k.count.trans h.count, k.values.trans h.values, fun l n o => (k.others l n o).trans (h.others l n o),
    fun x hx => let ⟨y, hy, e⟩ := h.runs x hx; let ⟨z, hz, e'⟩ := k.runs y hy; ⟨z, hz, e'.trans e⟩, fun _ a => k.given (h.given a),
    k.joined.trans h.joined⟩
theorem keep_mem {a b c} (ha : ∀ au, ∀ l ≠ j, a au l = m.tasks au l) (hb : ∀ l ≠ j, b l = m.ended l) (hc : ∀ l ≠ j, c l = m.trail l) :
    Keep j (m, st, tl) ({ m with tasks := a, ended := b, trail := c }, st, tl) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun l n o => by simp only [ownOf, ha _ l n, hb l n, hc l n], fun x h => ⟨x, h, rfl⟩,
    fun _ => id, rfl⟩
theorem tasks_off {au x} (au') (l) (n : l ≠ j) : update m.tasks au (update (m.tasks au) j x) au' l = m.tasks au' l := by
  by_cases q : au' = au
  · subst q; simp [n]
  · simp [q]
theorem keep_put {au x} : Keep j (m, st, tl) (m.put au j n x, st, tl) := keep_mem tasks_off (fun _ _ => rfl) fun _ _ => rfl
theorem keep_add {au} : Keep j (m, st, tl) (m.add au j, st, tl) := keep_mem tasks_off (fun _ _ => rfl) fun _ _ => rfl
theorem keep_note {au x l} : Keep j (m, st, tl) ({ m.put au j n x with trail := update m.trail j l }, st, tl) :=
  keep_mem tasks_off (fun _ _ => rfl) fun _ h => update_of_ne h ..
theorem keep_ended {l} : Keep j (m, st, tl) ({ m with ended := update m.ended j l }, st, tl) :=
  keep_mem (fun _ _ _ => rfl) (fun _ h => update_of_ne h ..) fun _ _ => rfl
theorem keep_seat {g x} : Keep j (m, st, tl) (m, st, tl.put g j x) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, fun l n o => by
    have : (fun g' => (tl.put g j x).seat g' l) = fun g' => tl.seat g' l := funext fun g' => by
      by_cases q : g' = g
      · subst q; simp [Committing.State.put, n]
      · simp [Committing.State.put, q]
    simp only [ownOf, this], fun x h => ⟨x, h, rfl⟩, fun _ => id, rfl⟩
theorem keep_party {q : Local Y.Γ} (b : st'.batches = st.batches) (c : st'.count = st.count) (v : st'.values = st.values)
    (p : st'.party = update st.party j q) (r : ∀ x ∈ (st.party j).runs, ∃ x' ∈ q.runs, x'.req = x.req) (g : st.given ⊆ st'.given)
    (o : q.joined = (st.party j).joined) : Keep j (m, st, tl) (m, st', tl) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, b, c, v, fun l n o => by simp only [ownOf, p, update_of_ne n], by simpa only [p, update_self] using r, g,
    by simpa only [p, update_self] using o⟩
theorem set_req {l : List (Run Y.Γ)} {x x'} (h : l[n]? = some x) (e : x'.req = x.req) : ∀ y ∈ l, ∃ y' ∈ l.set n x', y'.req = y.req := by
  intro y hy
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hy
  by_cases q : n = i
  · subst q
    cases h.symm.trans hi
    exact ⟨x', List.mem_set (List.getElem?_eq_some_iff.1 h).1 _, e⟩
  · exact ⟨y, List.mem_of_getElem? ((List.getElem?_set_ne q).trans hi), rfl⟩

/-- The asks of `j` to the rules on runs and audits. -/
def Ruled (j : Y.G.H) : Robust.Ask Y.Γ Y.ρ → Prop
  | .start i _ | .audit i _ | .reply i .. | .closeRun i _ => i = j
  | _ => False
theorem keep_rules {q b x} (k : Ruled j q) (h : Path Y.T ((side Y).rules q (st, tl)) (b, x)) : Keep j (m, st, tl) (m, x) := by
  cases q <;> first | exact k.elim | cases k
  case reply n c =>
    by_cases run : ∃ r l, (st.party j).runs[n]? = some ⟨r, l, true⟩
    · obtain ⟨r, l, run⟩ := run
      rw [rule_reply run] at h
      cases path_pure.1 h
      obtain ⟨live, -, ru⟩ := act_live (n := n) (r := r) (w := l ++ [c]) (st.party j) (stepOf r (l ++ [c]))
      refine keep_party rfl rfl rfl rfl (fun x hx => ?_) ?_ (act_joined ..)
      · exact (congrArg (∃ x' ∈ ·, x'.req = x.req) ru).mpr (set_req (x' := ⟨r, l ++ [c], live⟩) run rfl x hx)
      · dsimp only
        unfold givenAt
        split_ifs
        · split
          exacts [List.subset_cons_self .., fun _ => id]
        · exact fun _ => id
    · obtain ⟨p, hp, e⟩ := path_map.1 h
      cases e
      simp only [memory] at hp
      split at hp
      · exact (run ⟨_, _, ‹_›⟩).elim
      · cases path_pure.1 hp
        exact .refl
  all_goals
    obtain ⟨p, hp, e⟩ := path_map.1 h
    cases e
  case start r =>
    by_cases c : j ∉ Y.X.C ∧ MayStart st j r
    · rw [Start.memory_start c] at hp
      cases path_pure.1 hp
      exact keep_party rfl rfl rfl rfl (fun x hx => ⟨x, List.mem_append_left _ hx, rfl⟩) (fun _ => id) rfl
    · rw [Start.memory_start_no c] at hp
      cases path_pure.1 hp
      exact .refl
  case audit l =>
    by_cases c : j ∉ Y.X.C ∧ (st.party j).MayAudit l
    · rw [Start.memory_audit c] at hp
      cases path_pure.1 hp
      exact keep_party rfl rfl rfl rfl (fun x hx => ⟨x, hx, rfl⟩) (fun _ => id) rfl
    · rw [Start.memory_audit_no c] at hp
      cases path_pure.1 hp
      exact .refl
  case closeRun n =>
    simp only [memory, host] at hp
    split at hp
    · rename_i x hx
      split_ifs at hp <;> cases path_pure.1 hp
      · exact keep_party rfl rfl rfl rfl (set_req hx rfl) (fun _ => id) rfl
      · exact .refl
    · cases path_pure.1 hp
      exact .refl
theorem keep_closes {au x} (h : Path Y.T (closes (side Y) m j au n x) (z, s')) : Keep j (m, x) s' := by
  obtain ⟨x', hx, e⟩ := path_map.1 h
  cases e
  split_ifs at hx
  · cases path_pure.1 hx
    exact keep_put
  obtain ⟨p, hp, rfl⟩ := path_map.1 hx
  exact (keep_rules (q := .closeRun j n) rfl hp).trans keep_put
theorem keep_speaks {last ρ x} (h : Path Y.T (speaks Y.X.pk (side Y) m j n u last ρ x) (z, s')) : Keep j (m, x) s' := by
  obtain ⟨st, tl⟩ := x
  obtain ⟨⟨k, x⟩, hk, h⟩ := path_bind.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (path_pure.1 hk)
  dsimp only at h
  by_cases q : u.Reveals Y.X.t
  · rw [if_pos q] at h
    obtain ⟨⟨c, x⟩, hc, h'⟩ := path_bind.1 h
    have k : Keep j (m, st, tl) (m, x) := by
      obtain ⟨-, rfl⟩ := Prod.mk.inj (path_pure.1 hc)
      unfold Committing.State.reveal
      split
      · split_ifs
        exacts [keep_seat, .refl]
      · exact .refl
    rcases c with _ | c
    · exact k.trans (keep_closes h')
    · cases path_pure.1 h'
      exact k.trans keep_note
  · rw [if_neg q] at h
    obtain ⟨⟨d, x⟩, hd, h'⟩ := path_bind.1 h
    cases path_pure.1 h'
    refine Keep.trans ?_ keep_note
    rcases c : u.check Y.X.t with _ | x₀ <;> rw [c] at hd
    · cases path_pure.1 hd
      exact .refl
    by_cases op : tl.Open u.g j (u.frame x₀)
    · obtain ⟨p, hp, e⟩ := path_map.1 ((congrArg (Path Y.T · _) (if_pos op)).mp hd)
      obtain ⟨salt, -, hp⟩ := path_bind.1 (path_code.1 hp)
      obtain ⟨g, -, hp⟩ := path_bind.1 hp
      cases path_pure.1 hp
      cases e
      exact keep_seat
    · cases path_pure.1 ((congrArg (Path Y.T · _) (if_neg op)).mp hd)
      exact .refl
theorem keep_fold {l : List Reply} {a b} (h : Path Y.T (l.foldlM (fun s z => (side Y).rules (.reply j n z) s.2) a) b) :
    Keep j (m, a.2) (m, b.2) := by
  induction l generalizing a with
  | nil => cases path_pure.1 h; exact .refl
  | cons c l ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨p, hp, h⟩ := path_bind.1 h
    exact (keep_rules (q := .reply j n c) rfl hp).trans (ih h)
theorem keep_takes {x} (h : Path Y.T (taking m j n u e root x) (z, s')) : Keep j (m, x) s' := by
  obtain ⟨y, -, h⟩ := path_bind.1 h
  split_ifs at h
  · exact keep_closes h
  split at h
  · dsimp only at h
    split_ifs at h
    exacts [keep_closes h, keep_speaks h]
  · obtain ⟨ch, -, h⟩ := path_bind.1 h
    dsimp only at h
    split_ifs at h
    · exact keep_closes h
    · obtain ⟨p, hp, h'⟩ := path_bind.1 h
      cases path_pure.1 h'
      exact (keep_fold hp).trans (keep_ended.trans keep_put)
    · obtain ⟨p, hp, h'⟩ := path_bind.1 h
      exact (keep_fold hp).trans (keep_ended.trans (keep_speaks h'))
theorem keep_test {g ok x x'} (h : Path Y.T ((side Y).passes j g E x) (ok, x')) : Keep j (m, x) (m, x') := by
  obtain ⟨p, hp, e⟩ := path_map.1 h
  cases e
  replace hp := path_code.1 hp
  unfold Committing.State.test at hp
  split at hp
  · split at hp
    · split_ifs at hp
      · obtain ⟨b, -, rfl⟩ := path_map.1 hp
        exact keep_seat
      · cases path_pure.1 hp; exact .refl
    · cases path_pure.1 hp; exact .refl
  · cases path_pure.1 hp; exact .refl
theorem keep_front {x} (q : Mine j x) (h : Path Y.T (real Y.X Y.μ (.inr x) s) (z, s')) : Keep j s s' := by
  obtain ⟨m, st, tl⟩ := s
  cases x <;> first | exact q.elim | skip
  case plain x =>
    cases x <;> first | exact q.elim | cases q
    obtain ⟨p, hp, e⟩ := path_map.1 h
    cases e
    exact (keep_rules (q := .closeRun j _) rfl hp).trans keep_put
  all_goals
    cases q
    simp only [real, front] at h
  case start r l =>
    split_ifs at h
    · obtain ⟨p, hp, h'⟩ := path_bind.1 h
      refine (keep_rules (q := .start j r) rfl hp).trans ?_
      split at h'
      · obtain ⟨g, -, h'⟩ := path_bind.1 h'
        exact keep_add.trans (keep_speaks h')
      · cases path_pure.1 h'; exact .refl
    · cases path_pure.1 h; exact .refl
  case audit l =>
    split at h
    · obtain ⟨p, hp, h'⟩ := path_bind.1 h
      refine (keep_rules (q := .audit j _) rfl hp).trans ?_
      split at h'
      · obtain ⟨g, -, h'⟩ := path_bind.1 h'
        exact keep_add.trans (keep_speaks h')
      · cases path_pure.1 h'; exact .refl
    · cases path_pure.1 h; exact .refl
  case reply au n e root list =>
    split at h
    · rename_i u _
      by_cases q : u.Reveals Y.X.t
      · obtain ⟨⟨ok, x⟩, hp, h'⟩ := path_bind.1 ((congrArg (Path Y.T · _) (if_pos q)).mp h)
        have k : Keep j (m, st, tl) (m, x) := by
          cases list
          · cases path_pure.1 hp; exact .refl
          · exact keep_test hp
        refine k.trans ?_
        dsimp only at h'
        split_ifs at h'
        · exact keep_closes h'
        · cases path_pure.1 h'; exact keep_put
        · exact keep_takes h'
      · exact keep_takes ((congrArg (Path Y.T · _) (if_neg q)).mp h)
    · cases path_pure.1 h; exact .refl
end ExactSeeds.Robust.Proof.Progress
