import Bridge.Proof.Keeps
/-! A step of a party keeps the relation. -/
noncomputable section
namespace Bridge
open Threshold Threshold.Moulin Skel Function Classical
open Common.Threshold (Command Note Log Config Event)
variable {Ξ σ : Type} {m₀ : Machine XQ σ} {m : Ξ → Machine XQ σ} {W : Moulin.Num → Com} {verify : Bytes → Bytes → Bytes → Orc (Option Bool)}
variable {g : Config (scheme m₀ m W verify)} {t t' : Track m₀ m W verify} {u' w w' : World σ} {i : Id} {run : ℕ} {x : Input Ξ} {a : Ans}

theorem Good.refused (h : Good g t w) (new : x.isLeft → ∀ c, ¬ g.log.Started i run c) :
    Good ⟨g.log.add (.step i run x a []), update g.state i (g.state i), g.shared⟩ { t with log := t.log.add (.step i run x a []) } w := by
  rw [update_eq_self]
  refine { h with log := by rw [h.log], bad := fun j => corrupt_add.trans (h.bad j), who := fun j n p e => ?_, once := fun j n c c' k k' => ?_
                  noted := fun j n k e => ?_, coins := fun p e => ?_, begun := fun y e k => ?_ }
  · exact ⟨(h.who j n p e).1, (h.who j n p e).2.imp fun _ k => started_add.2 (.inr k)⟩
  · rcases started_add.1 k with ⟨rfl, rfl, rfl⟩ | z <;> rcases started_add.1 k' with ⟨e1, e2, e3⟩ | z'
    · exact Sum.inl.inj e3
    · exact absurd z' (new rfl _)
    · subst e1 e2 e3; exact absurd z (new rfl _)
    · exact h.once _ _ _ _ z z'
  · rcases noted_add.1 e with ⟨-, -, e⟩ | e
    · cases e
    · exact (h.noted j n k e).imp_right fun ⟨r, k⟩ => ⟨r, started_add.2 (.inr k)⟩
  · obtain ⟨n, c, o, k, k'⟩ := h.coins p e; exact ⟨n, c, o, started_add.2 (.inr k), k'⟩
  · exact (h.begun y e k).imp_right fun ⟨n, r, k, k'⟩ => ⟨n, r, started_add.2 (.inr k), k'⟩

/-- The process of the run n stays, begins or goes on. -/
def Moved (g : Config (scheme m₀ m W verify)) (t t' : Track m₀ m W verify) (w w' : World σ) (i : Id) (run n : ℕ) (x : Input Ξ)
    (o : Option (Proc σ)) : Prop :=
  (w'.procs = w.procs ∧ o = (g.state i).procs n ∧ t'.procs = t.procs ∧ t'.count = t.count) ∨
  ∃ p k, o = some p ∧ t'.procs = update t.procs i (update (t.procs i) n (some (k, p.task.e, m₀.view p.store))) ∧
    ((∃ c co, x = .inl c ∧ n = run ∧ coins (move x).1 = some co ∧ p.task.coins = co.nat ∧ k = t.count ∧ t'.count = t.count + 1 ∧
      w'.procs = w.procs ++ [p] ∧ p.who = i ∧ p.said = []) ∨
    ∃ y q, t.procs i n = some y ∧ k = y.1 ∧ (g.state i).procs n = some q ∧ t'.count = t.count ∧ w'.procs = w.procs.set k p ∧
      p.who = q.who ∧ p.task = q.task ∧ (q.said <+: q.calls → p.said <+: p.calls))

theorem Good.stepped (h : Good g t w) (f : Fits (plain W) i run x) (al : (model m₀ m W verify).allows g.log i run x)
    (new : x.isLeft → ∀ c, ¬ g.log.Started i run c)
    (files : ∃ n : List (Bytes × Bytes), u'.files = n.map (i, ·) ++ ((g.state i).world i g.shared (handle run (move x).1)).files ∧
      w'.files = n.map (i, ·) ++ w.files)
    (begun : w'.begun = u'.begun ++ w.begun)
    (only : ∀ y ∈ u'.begun, y.1 = i ∧ (i.2 ∈ y.2.1 → ∃ h a b, (move x).1 = .call h .begin a b ∧ y.2.2.2 = b.nat))
    (ek : u'.ek = w'.ek) (eks : ∀ j ≠ i, w'.ek j = w.ek j) (keys : t'.keys = w'.ek)
    (secret : u'.secret i = w'.secret i) (others : ∀ j ≠ i, w'.secret j = w.secret j)
    (moved : Moved g t t' w w' i run (handle run (move x).1) x u'.procs.getLast?) :
    (t'.procs i (handle run (move x).1)).map (·.2) = u'.procs.getLast?.map (fun p => (p.task.e, m₀.view p.store)) ∧
    Good (after g i run x a u') { t' with log := (after g i run x a u').log } w' := by
  obtain ⟨nf, f1, f2⟩ := files
  have own : u'.files.filter (·.1 = i) = w'.files.filter (·.1 = i) := by
    rw [f1, f2, Party.world, h.files]
    simp only [List.filter_append, List.filter_filter, Bool.and_self]
    rw [List.filter_eq_nil_iff (l := List.map _ (List.filter _ _)) |>.2 (by simp; aesop), List.append_nil]
  have old := h.refused (a := a) new
  have st {j n c} (k : g.log.Started j n c) : (after g i run x a u').log.Started j n c := started_add.2 (.inr k)
  generalize hn : handle run (move x).1 = n at *
  have at_ (j k) : ((after g i run x a u').state j).procs k = if j = i ∧ k = n then u'.procs.getLast? else (g.state j).procs k := by
    by_cases e : j = i
    · subst e; simp [after, hn, update_apply]
    · simp [after, e]
  have bound (j k y) (e : t.procs j k = some y) : y.1 < w.procs.length ∧ ∃ q, (g.state j).procs k = some q := by
    have s := h.shown j k; have p := h.place j k y e
    rw [e] at s
    cases e' : (g.state j).procs k with
    | none => simp [e'] at s
    | some q => rw [e'] at p; exact ⟨(List.getElem?_eq_some_iff.1 p).1, q, rfl⟩
  have tat {v} (e : t'.procs = update t.procs i (update (t.procs i) n (some v))) (j k') :
      t'.procs j k' = if j = i ∧ k' = n then some v else t.procs j k' := by
    by_cases e' : j = i
    · subst e'; simp [e, update_apply]
    · simp [e, e']
  have shown : (t'.procs i n).map (·.2) = u'.procs.getLast?.map fun p => (p.task.e, m₀.view p.store) := by
    rcases moved with ⟨-, e, e', -⟩ | ⟨p, k, e, e', -⟩
    · rw [e, e', h.shown]
    · simp [e, e']
  refine ⟨shown, rfl, fun j => corrupt_add.trans (h.bad j), ?_, keys, fun j => ?_, fun j => ?_, fun p s => ?_, ?_, fun j k => ?_,
    fun j k y e => ?_, fun j k p e => ?_, fun j k y j' k' y' e e' q => ?_, fun j k c c' q q' => ?_, fun j k key e => ?_, fun p e => ?_, ?_,
    fun p e => ?_, fun y e k => ?_⟩
  · funext j; by_cases e : j = i
    · subst e; simp [after, ek]
    · simp [after, e, eks j e, h.keys]
  · by_cases e : j = i
    · subst e; simp [after, secret]
    · simp [after, e, others j e, h.secret]
  · by_cases e : j = i
    · subst e; simp [after, own]
    · simp only [after, update_of_ne e, h.files, f2, List.filter_append]
      rw [List.filter_eq_nil_iff (l := List.map _ nf) |>.2 (by simp; aesop), List.nil_append]
  · simp only [after, own, List.mem_append, h.written, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨_, ⟨⟨p', n', s'⟩, ⟨y, rfl⟩, rfl⟩, e⟩ | ⟨s', y⟩)
      · cases e; exact ⟨s', y⟩
      · exact ⟨s', f2 ▸ List.mem_append_right _ y⟩
    · rintro ⟨s', y⟩
      by_cases e : p = i
      · subst e; exact .inl ⟨s, ⟨_, ⟨y, rfl⟩, rfl⟩, rfl⟩
      · rw [f2] at y
        rcases List.mem_append.1 y with y | y
        · obtain ⟨_, -, y⟩ := List.mem_map.1 y; cases y; exact absurd rfl e
        · exact .inr ⟨s', y⟩
  · rcases moved with ⟨e, -, -, e'⟩ | ⟨p, k, -, -, ⟨c, co, -, -, -, -, -, e', e, -⟩ | ⟨y, q, -, -, -, e', e, -⟩⟩ <;> simp [e, e', h.count]
  · rw [at_]; split
    · rename_i e; rw [e.1, e.2]; exact shown
    · rename_i e
      rcases moved with ⟨-, -, e', -⟩ | ⟨p, k, -, e', -⟩
      · rw [← h.shown, ← e']
      · rw [← h.shown]; exact congrArg _ ((tat e' j _).trans (if_neg e))
  · rw [at_]
    rcases moved with ⟨e1, e2, e3, -⟩ | ⟨p, k', e1, e2, mv⟩
    · dsimp only at e
      rw [e1, h.place j k y (e3 ▸ e)]; split
      · rename_i q; rw [q.1, q.2, e2]
      · rfl
    · replace e := (tat e2 j k).symm.trans e
      split at e
      · rename_i q
        cases e
        rw [if_pos q, e1]
        rcases mv with ⟨c, co, -, -, -, -, rfl, -, e, -⟩ | ⟨y, q, e', rfl, -, -, e, -⟩
        · simp [e, h.count]
        · simp [e, (bound _ _ _ e').1]
      · rename_i q
        rw [if_neg q, ← h.place j k y e]
        rcases mv with ⟨c, co, -, -, -, -, rfl, -, e', -⟩ | ⟨y', q', e'', rfl, -, -, e', -⟩
        · rw [e', List.getElem?_append_left (bound _ _ _ e).1]
        · rw [e', List.getElem?_set_ne fun z => q ((h.apart _ _ _ _ _ _ e'' e z).imp Eq.symm Eq.symm)]
  · rw [at_] at e
    have keep (e : (g.state j).procs k = some p) := And.intro (h.who j k p e).1 ((h.who j k p e).2.imp fun _ => st)
    split at e
    · rename_i q; obtain ⟨rfl, rfl⟩ := q
      rcases moved with ⟨-, e2, -⟩ | ⟨p', k', e1, -, ⟨c, co, rfl, rfl, -, -, -, -, -, z, -⟩ | ⟨y', q', -, -, e', -, -, z, -⟩⟩
      · exact keep (e2 ▸ e)
      · cases e1.symm.trans e; exact ⟨z, c, started_add.2 (.inl ⟨rfl, rfl, rfl⟩)⟩
      · cases e1.symm.trans e; exact ⟨z.trans (h.who _ _ _ e').1, (h.who _ _ _ e').2.imp fun _ => st⟩
    · exact keep e
  · rcases moved with ⟨-, -, e3, -⟩ | ⟨p, k₀, -, e2, mv⟩
    · exact h.apart _ _ _ _ _ _ (e3 ▸ e) (e3 ▸ e') q
    · replace e := (tat e2 j k).symm.trans e
      replace e' := (tat e2 j' k').symm.trans e'
      have one (j k y) (o : t.procs j k = some y) (q : y.1 = k₀) : j = i ∧ k = n := by
        clear e e'
        rcases mv with ⟨c, co, -, -, -, -, rfl, -⟩ | ⟨y', q', e'', rfl, -⟩
        · have := (bound _ _ _ o).1; rw [← h.count] at this; omega
        · exact h.apart _ _ _ _ _ _ o e'' q
      split at e <;> split at e' <;> rename_i z z'
      · exact ⟨z.1.trans z'.1.symm, z.2.trans z'.2.symm⟩
      · cases e; exact absurd (one _ _ _ e' q.symm) z'
      · cases e'; exact absurd (one _ _ _ e q) z
      · exact h.apart _ _ _ _ _ _ e e' q
  · exact old.once j k c c' (started_add.2 (started_add.1 q)) (started_add.2 (started_add.1 q'))
  · rcases noted_add.1 e with ⟨rfl, rfl, o⟩ | o
    · obtain ⟨p, _, e1, e2, e3⟩ := mem_notes o
      cases e2
      rcases fits_call f with ⟨-, -, z⟩ | ⟨n', _, _, _, -, z, ⟨z', -⟩ | ⟨r, rfl, -⟩⟩
      · exact .inl ⟨p, by rw [at_, if_pos ⟨rfl, z.symm.trans hn⟩, e1], e3⟩
      · exact .inl ⟨p, by rw [at_, if_pos ⟨rfl, z'.symm.trans (z.symm.trans hn)⟩, e1], e3⟩
      · exact .inr ⟨r, started_add.2 (.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine (h.noted j k key o).imp (fun ⟨p, z, z'⟩ => ⟨p, ?_, z'⟩) fun ⟨r, z⟩ => ⟨r, st z⟩
      rw [at_, if_neg, z]
      rintro ⟨rfl, rfl⟩
      exact al.1 key (hn ▸ o)
  · have keep (q) (e : q ∈ w.procs) (z : p.who = q.who) (z' : p.task = q.task) : ∃ n c o, (after g i run x a u').log.Started p.who n c ∧
        Bridge.coins (move (.inl c)).1 = some o ∧ p.task.coins = o.nat := by
      obtain ⟨n, c, o, k, k'⟩ := h.coins q e; exact ⟨n, c, o, z ▸ st k, z' ▸ k'⟩
    rcases moved with ⟨e1, -⟩ | ⟨p', k', -, -, ⟨c, co, rfl, rfl, z1, z2, -, -, e1, z, -⟩ | ⟨y', q', e'', rfl, e', -, e1, z, z', -⟩⟩
    · exact keep p (e1 ▸ e) rfl rfl
    · rcases List.mem_append.1 (e1 ▸ e) with e | e
      · exact keep p e rfl rfl
      · cases List.mem_singleton.1 e; exact ⟨_, c, co, started_add.2 (.inl ⟨z, rfl, rfl⟩), z1, z2⟩
    · rcases List.mem_or_eq_of_mem_set (e1 ▸ e) with e | rfl
      · exact keep p e rfl rfl
      · exact keep q' (List.mem_of_getElem? ((h.place _ _ _ e'').trans e')) z z'
  · rcases moved with ⟨e1, -⟩ | ⟨p', k', -, -, ⟨c, co, rfl, rfl, z1, z2, -, -, e1, z, -⟩ | ⟨y', q', e'', rfl, e', -, e1, z, z', -⟩⟩
    · exact e1 ▸ h.fresh
    · rw [e1, List.map_append, List.map_singleton]
      refine List.nodup_append.2 ⟨h.fresh, List.nodup_singleton _, fun y e _ e' q => ?_⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 e
      cases List.mem_singleton.1 e'
      obtain ⟨n, c', o, k1, k2, k3⟩ := h.coins p hp
      obtain ⟨q1, q2⟩ := Prod.mk.inj q
      have : o = co := List.map_injective_iff.2 Fin.val_injective (k3.symm.trans (q2.trans z2))
      exact al.2 co z1 n c' (z ▸ q1 ▸ k1) (this ▸ k2)
    · have := (h.place _ _ _ e'').trans e'
      obtain ⟨l, this⟩ := List.getElem?_eq_some_iff.1 this
      rw [e1, List.map_set, z, z', ← this, ← List.getElem_map (f := fun p : Proc σ => (p.who, p.task.coins)) (h := by simpa), List.set_getElem_self]
      exact h.fresh
  · rcases moved with ⟨e1, -⟩ | ⟨p', k', -, -, ⟨c, co, -, -, -, -, -, -, e1, -, z⟩ | ⟨y', q', e'', rfl, e', -, e1, -, -, z⟩⟩
    · exact h.said p (e1 ▸ e)
    · rcases List.mem_append.1 (e1 ▸ e) with e | e
      · exact h.said p e
      · cases List.mem_singleton.1 e; rw [z]; exact List.nil_prefix
    · rcases List.mem_or_eq_of_mem_set (e1 ▸ e) with e | rfl
      · exact h.said p e
      · exact z (h.said q' (List.mem_of_getElem? ((h.place _ _ _ e'').trans e')))
  · rcases List.mem_append.1 (begun ▸ e) with e | e
    · obtain ⟨z, z'⟩ := only y e
      obtain ⟨n₁, a₁, b₁, z1, z2⟩ := z' (z ▸ k)
      rcases fits_call f with ⟨q, -⟩ | ⟨n', _, _, _, q, -, ⟨-, q', -⟩ | ⟨r, rfl, q1, q2⟩⟩
      · rw [z1] at q; exact absurd trivial q
      · cases q.symm.trans z1; exact absurd rfl q'
      · cases q.symm.trans z1
        by_cases q3 : y.2.2.1 = Octets.nat r.share.key
        · exact .inr ⟨run, r, started_add.2 (.inl ⟨z, rfl, rfl⟩), by rw [z, show com (plain W) i.1 = r.share.com from q1.symm], q3.symm, by rw [z2, q2]⟩
        · exact .inl (by rw [z]; simp only [after, update_self]; exact .inr ⟨r, rfl, y, e, q3⟩)
    · refine (h.begun y e k).imp (fun q => ?_) fun ⟨n, r, q, q'⟩ => ⟨n, r, st q, q'⟩
      by_cases z : y.1 = i
      · rw [z] at q ⊢; simp only [after, update_self]; exact .inl q
      · simpa only [after, update_of_ne z] using q

end Bridge
