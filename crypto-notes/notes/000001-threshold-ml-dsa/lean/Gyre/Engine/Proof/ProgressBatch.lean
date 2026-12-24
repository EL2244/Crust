import Gyre.Engine.Proof.ProgressLead
/-! # One batch under the coordinator -/
noncomputable section
namespace Gyre.Engine.Progress
open Common Gyre.Circuit Classical Finset Polynomial Witness
variable {p : Setup} {α : Type} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {g : Oracle p} {s : State p}

theorem returns_val {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (c : Prog Z V α) : Returns c (val g c) := by
  induction c with
  | ret a => exact returns_pure.2 rfl
  | draw l k ih => exact fun h => ih _ (h _)
  | ask z k ih => exact fun h => ih _ (h _)
theorem go_later (c : Lead p α) (s : State p) : Later gyre H E ω s (go H E ω g c s).2 := by
  induction c generalizing s with
  | ret a => exact .refl
  | draw l k ih => exact ih _ s
  | ask x k ih =>
    show Later gyre H E ω s (go H E ω g (call (R := fun _ => List Fq) x >>= k) s).2
    rw [go_bind]
    refine .head ?_ (ih _ _)
    rw [go_call]; exact ⟨x, _, returns_val g _⟩
variable (ω g) in
/-- The batch that the coordinator starts. -/
def batOf (J : Finset (Party p)) (base : ℕ) (task : Task p) : Bat p where
  task := task
  M := listing J base
  D := J
  h j := if j ∈ J then some (header (rowsOf (task, listing J base)) (ω.of ((listing J base j).getD 0))
    (hashVal g ((task, listing J base), .inl (j, none)))) else none
  own j := some (header (rowsOf (task, listing J base)) (ω.of ((listing J base j).getD 0))
    (hashVal g ((task, listing J base), .inl (j, none))))
  plain _ hi := ⟨_, if_pos hi, .inl rfl⟩
theorem rank_step (J : Finset (Party p)) (i : Party p) :
    #{j ∈ J | j.val < i.val + 1} = #{j ∈ J | j.val < i.val} + if i ∈ J then 1 else 0 := by
  split
  · rename_i hi
    rw [← card_insert_of_notMem (a := i) (by simp)]
    congr 1; ext j; simp only [mem_filter, mem_insert, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
    exact ⟨fun ⟨a, b⟩ => b.elim (fun b => .inr ⟨a, b⟩) .inl, fun h => h.elim (fun h => ⟨h ▸ hi, .inr h⟩) fun h => ⟨h.1, .inl h.2⟩⟩
  · rename_i hi
    congr 1; ext j; simp only [mem_filter, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
    exact ⟨fun ⟨a, b⟩ => ⟨a, b.resolve_right fun e => hi (e ▸ a)⟩, fun h => ⟨h.1, .inl h.2⟩⟩
theorem all_start {J : Finset (Party p)} (hJ : Disjoint J p.C) (task : Task p) (hl : s.procs.length + #J ≤ p.procs)
    (hs : ∀ name w B, task = .sign name w B → ∀ i ∈ J, (s.stored i name).isSome) :
    let s' := (go H E ω g (each p.N fun j => if j ∈ J then call (.start j task) else pure []) s).2
    s' = { s with procs := s'.procs } ∧ s'.procs.length = s.procs.length + #J ∧ s.procs <+: s'.procs ∧
      At (listing J s.procs.length) s' J (fresh task) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, -⟩ := each_inv (H := H) (E := E) (ω := ω) (g := g) (fun j : Party p => if j ∈ J then call (.start j task) else pure [])
    (fun k s' => s' = { s with procs := s'.procs } ∧ s'.procs.length = s.procs.length + #{j ∈ J | j.val < k} ∧ s.procs <+: s'.procs ∧
      ∀ j ∈ J, j.val < k → s'.procs[s.procs.length + #{i ∈ J | i < j}]? = some (fresh task j)) (fun _ _ => True)
    (fun i s' ⟨a, b, c, d⟩ => by
      refine ⟨?_, trivial⟩
      have st := rank_step J i
      have le := card_le_card (filter_subset (fun j : Party p => j.val < i.val + 1) J)
      split
      · rename_i hi
        rw [if_pos hi] at st
        have : host H E ω (.start i task) (s', ()) = pure ([], { s' with procs := s'.procs ++ [fresh task i] }, ()) := by
          simp only [host, answer]
          rw [if_pos ⟨disjoint_left.1 hJ hi, by omega, by cases task; trivial; rw [a]; exact hs _ _ _ rfl i hi⟩]; rfl
        rw [go_of this]
        refine ⟨by rw [a], by rw [List.length_append, List.length_singleton]; omega, c.trans (List.prefix_append _ _), fun j hj hl => ?_⟩
        by_cases e : j = i
        · subst e
          rw [show s.procs.length + #{i ∈ J | i < j} = s'.procs.length from b.symm]; simp
        · have := d j hj (by have := Fin.val_ne_of_ne e; omega)
          rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 this).1]; exact this
      · rename_i hi
        rw [if_neg hi] at st
        exact ⟨a, b.trans (by omega), c, fun j hj hl => d j hj (lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) fun y => hi (Fin.ext y ▸ hj))⟩)
    s ⟨rfl, by simp, List.prefix_refl _, by simp⟩
  rw [filter_true_of_mem fun j _ => j.isLt] at h2
  exact ⟨h1, h2, h3, fun j hj => ⟨_, if_pos hj, h4 j hj j.isLt, rfl⟩⟩
theorem read_header (l : List (Party p)) (f : Party p → Rows p Fq) (σ : Fin (p.f + 1) → Ext Fq) (k : Fin (p.f + 1)) :
    Ext.read ((l.flatMap (fun i => List.ofFn (f i)) ++ (List.ofFn σ).flatMap List.ofFn).getD · 0) (l.length * (p.rows + 16) + 16 * k) = σ k := by
  funext c
  have h1 : (l.flatMap fun i => List.ofFn (f i)).length = l.length * (p.rows + 16) := by simp [List.length_flatMap]
  have h2 : (List.ofFn σ).flatMap List.ofFn = (List.range (p.f + 1)).flatMap fun u => List.ofFn (nth σ u) := by
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.ext_getElem (by simp only [List.length_map, List.length_ofFn, List.length_range]) fun i a b => ?_
    rw [List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_range, nth, dif_pos]
  simp only [Ext.read]
  rw [List.getD_append_right _ _ _ _ (by omega), h1, show l.length * (p.rows + 16) + 16 * k + c - l.length * (p.rows + 16) = 16 * k + c by omega,
    h2, getD_blocks _ _ k.isLt]
  rw [nth, dif_pos k.isLt]
/-- From the start to the end of the program. -/
theorem batch_spec (hp : p.Ok) {J : Finset (Party p)} (hJ : Disjoint J p.C) (hT : p.T ≤ #J) (hT' : #J ≤ p.T + p.f) (task : Task p)
    (m : Bytes) (n : ℕ) (hr : Reached gyre H E ω s) (hl : s.procs.length + #J ≤ p.procs) (k : Keyed gyre H E ω task J s) :
    let b := batOf ω g J s.procs.length task
    let y := go H E ω g (batchOf H E J s.procs.length task m n) s
    let z := trail (coinAt g b) m n (inClear H E ω b []) []
    y.1 = (b.h, z) ∧ Mono gyre H E ω s y.2 ∧ y.2.procs.length = s.procs.length + #J ∧ s.procs <+: y.2.procs ∧
      (∃ U', z.1 <+: U' ∧ At b.M y.2 J (b.proc U')) ∧ opened y.2 = opened s + notesBefore (inClear H E ω b []) z.1 ∧
      ∀ W o rho t s1, z.1 = W ++ [.shown o] → (shared H E ω b W).1.pre (.shown o : Event p) = .store rho t s1 →
        ∀ j ∈ J, ∃ x, (j, (⟨b.M, .dealt J b.h :: z.1, rho, t⟩ : Name p), x) ∈ y.2.disk := by
  intro b y z
  set M := listing J s.procs.length with hM
  have hh {i} (hi : i ∈ J) : i ∉ p.C := disjoint_left.1 hJ hi
  have cnt : ({i | (M i).isSome} : Finset (Party p)) = J := by ext i; by_cases hi : i ∈ J <;> simp [M, listing, hi]
  obtain ⟨e₀, l₀, p₀, a₀⟩ := all_start (H := H) (E := E) (ω := ω) (g := g) hJ task hl fun _ _ _ e i hi => by rw [(k _ _ _ e).2 i hi]; rfl
  set s₀ := (go H E ω g (each p.N fun j => if j ∈ J then call (.start j task) else pure []) s).2 with hs₀
  have m₀ : Mono gyre H E ω s s₀ := by rw [e₀]; exact mono_of (fun _ h => h) rfl (fun _ h => h) rfl
  obtain ⟨m₁, x₁, f₁, t₁, -, r₁⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (M := M) (Q := fun _ _ => True)
    (X := fun s' => s'.first = s.first) (b := fun j => ⟨j, task, some M, [], false, b.own j⟩)
    (Rp := fun j r => ∀ k ∈ b.own j, (fun e : Fin (p.f + 1) => Ext.read (r.getD · 0) (#p.C * (p.rows + 16) + 16 * e)) = k.sigma)
    (.deal · M) (fun _ => rfl) (fun _ _ _ _ _ => trivial) (fun s' j hj n _ x mid e hn => by
      have h5 : ∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s'.procs[m]?, y.party = i ∧ y.task = task := fun i _ m hm => by
        obtain ⟨m', e', y, hy, h⟩ := mid i (by rw [← cnt]; simp [Option.mem_def.1 hm])
        obtain rfl : m' = m := Option.some.inj ((Option.mem_def.1 e').symm.trans hm)
        exact ⟨y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
      rw [go_call]
      simp only [host, answer, Move.proc, hn, fresh]
      rw [if_pos ⟨trivial, e, cnt ▸ hT, cnt ▸ hT', h5⟩, val_bind, val_pure, val_hash]
      refine ⟨mono_of (fun _ h => h) rfl (fun _ h => h) rfl, x, trivial, by simp only [b, batOf, ← hM, e, Option.getD_some], ?_⟩
      rintro _ ⟨⟩
      funext c
      rw [← Finset.length_toList, ← hM, e]
      exact read_header _ _ _ c) a₀ (by rw [e₀])
  set y₁ := go H E ω g (every J M (.deal · M)) s₀ with hy₁
  obtain ⟨e₂, r₂⟩ := each_inv (H := H) (E := E) (ω := ω) (g := g)
    (fun j : Party p => call (R := fun _ => List Fq) (.hash ((task, M), .inl (j, none)))) (fun _ s' => s' = y₁.2)
    (fun j r => r = List.ofFn (hashVal g ((task, M), .inl (j, none)))) (fun i s' h => ⟨h, rfl⟩) y₁.2 rfl
  set y₂ := go H E ω g (each p.N fun j : Party p => call (R := fun _ => List Fq) (.hash ((task, M), .inl (j, none)))) y₁.2 with hy₂
  have eh : (fun j => if j ∈ J then some (⟨none, fun k => Ext.read ((y₁.1 j).getD · 0) (#p.C * (p.rows + 16) + 16 * k),
      .read ((y₂.1 j).getD · 0) 0, rowsOf (task, M)⟩ : Header p) else none) = b.h := funext fun j => by
    simp only [b, batOf, ← hM]
    split
    · rename_i hj; rw [r₁ j hj _ rfl, r₂ j, read_ofFn]; rfl
    · rfl
  obtain ⟨m₃, x₃, f₃, t₃, -⟩ := every_spec (H := H) (E := E) (ω := ω) (g := g) (M := M) (Q := fun _ _ => True) (Rp := fun _ _ => True)
    (X := fun s' => s'.first = s.first) (b := b.proc []) (.test · J b.h) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    (fun s' j hj n _ x mid e hn => by
      rw [go_call, host_step ⟨hn, rfl⟩ _ rfl trivial]
      simp only [step, Bool.false_eq_true, ne_eq, not_true, or_self, if_false, val_bind, val_pure]
      rw [if_pos]
      · exact ⟨mono_of (fun _ h => h) rfl (fun _ h => h) rfl, x, trivial, rfl, trivial⟩
      refine ⟨hj, hT, fun i => ?_⟩
      split
      · rename_i hi
        obtain ⟨m, e', y, hy, h⟩ := mid i hi
        refine ⟨by rw [Option.mem_def.1 e']; rfl, _, if_pos hi, ?_, ?_⟩
        · rw [if_neg (hh hi)]
          exact ⟨m, e', y, hy, by rcases h with rfl | rfl <;> exact ⟨rfl, rfl⟩⟩
        · simp only [pointsOf, b, batOf, if_pos hi, header, Option.bind_some, Option.elim_some]
          exact total_at ..
      · rename_i hi; exact if_neg hi) t₁ x₁
  set s₃ := (go H E ω g (every J M (.test · J b.h)) y₁.2).2 with hs₃
  have fr : Fresh b s₃ [] := fun V k hV => by
    obtain ⟨-, -, j, v, hj⟩ := ((reaches p gyre gyreGood H E ω hp).2 s hr).first.2 _ _ _ (x₃ ▸ hV)
    obtain ⟨x, hx, -⟩ := ((reaches p gyre gyreGood H E ω hp).2 s hr).said _ _ _ hj
    obtain ⟨n, h1, h2, -⟩ := member_iff.1 hx
    have := (List.getElem?_eq_some_iff.1 h2).1
    simp only [b, batOf, listing] at h1
    split at h1
    · cases h1; omega
    · cases h1
  have mm := m₀.trans (m₁.trans m₃)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lead_spec (g := g) b hp hT m n (k.mono mm) t₃ fr
  have ey : y = ((b.h, (go H E ω g (lead H E b.sid b.D b.h m n []) s₃).1), (go H E ω g (lead H E b.sid b.D b.h m n []) s₃).2) := by
    simp only [y, batchOf, go_bind, go_map, ← hM, ← hs₀, ← hy₁, ← hy₂, eh, e₂]; rfl
  have ff := Frame.trans' f₁ (Frame.trans' f₃ h3)
  rw [ey]
  refine ⟨by rw [h1], mm.trans h2, ff.1.trans l₀, ?_, h4, by rw [h5, opened, x₃]; rfl, fun W o rho t s1 a => h6 W o rho t s1 a (List.nil_prefix)⟩
  refine List.prefix_iff_getElem?.2 fun i hi => ?_
  rw [ff.2 i fun j hj e => by simp only [M, listing, if_pos hj] at e; cases e; omega]
  exact List.prefix_iff_getElem?.1 p₀ i hi
end Gyre.Engine.Progress
