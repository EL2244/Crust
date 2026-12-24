import Refine.FrazilRobust.Proof.Party.Marks
import Refine.FrazilRobust.Proof.List.Keeps
/-! # The memory fits as far as open lists go -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.stock (Held Ready Mark)
variable {M N : Memory} {m m' : Shelf}

/-! ## Lists of lists -/
theorem mem_set_cases {α : Type} {l : List α} {i x a} (h : a ∈ l.set i x) : a = x ∨ ∃ j ≠ i, l[j]? = some a := by
  obtain ⟨j, e⟩ := List.getElem?_of_mem h
  by_cases c : i = j
  · subst c; rw [List.getElem?_set_self'] at e
    obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e
    exact .inl e.symm
  · exact .inr ⟨j, Ne.symm c, by rwa [List.getElem?_set_ne c] at e⟩
theorem disjoint_symm {a b : Opened} (h : Disjoint' a b) : Disjoint' b a :=
  h.elim (.inr ∘ .inl) fun h => h.elim .inl fun h => .inr (.inr fun x hx y hy => ⟨(h y hy x hx).1.symm, (h y hy x hx).2.symm⟩)
theorem apart_at {l : List Opened} (h : l.Pairwise Disjoint') {i j : ℕ} {a b} (ea : l[i]? = some a) (eb : l[j]? = some b) (n : j ≠ i) : Disjoint' a b := by
  obtain ⟨li, rfl⟩ := List.getElem?_eq_some_iff.1 ea
  obtain ⟨lj, rfl⟩ := List.getElem?_eq_some_iff.1 eb
  rcases Nat.lt_or_gt_of_ne n with c | c
  exacts [disjoint_symm (List.pairwise_iff_getElem.1 h _ _ lj li c), List.pairwise_iff_getElem.1 h _ _ li lj c]
theorem apart_set {l : List Opened} (h : l.Pairwise Disjoint') {i o o'} (e : l[i]? = some o) (c : ∀ b, Disjoint' o b → Disjoint' o' b) :
    (l.set i o').Pairwise Disjoint' := by
  refine List.pairwise_iff_getElem.2 fun a b ha hb lt => ?_
  rw [List.length_set] at ha hb
  simp only [List.getElem_set]
  split <;> split
  · omega
  · exact c _ (apart_at h e (List.getElem?_eq_getElem hb) (by omega))
  · exact disjoint_symm (c _ (apart_at h e (List.getElem?_eq_getElem ha) (by omega)))
  · exact List.pairwise_iff_getElem.1 h _ _ ha hb lt

/-- FitMemory, with FitList asked of open lists only. -/
structure Loose (M : Memory) : Prop where
  holder : FitHolder M.holder ∧ FitShelf M.holder.share.group M.shelf
  work : ∀ A ∈ M.work, FitBench ⟨A, M.holder, M.shelf⟩
  lists : M.lists.length ≤ 64 ∧ ∀ o ∈ M.lists, (o.coin.1.length = 64 ∧ Full o.positions) ∧
    (¬ o.held → FitList M.holder.share.group M.holder.keys.me.val o ∧ Owns M.shelf o)
  apart : M.lists.Pairwise Disjoint'
def AllFit (M : Memory) : Prop := ∀ o ∈ M.lists, FitList M.holder.share.group M.holder.keys.me.val o
theorem fit_iff : FitMemory M ↔ Loose M ∧ AllFit M :=
  ⟨fun h => ⟨⟨h.holder, h.work, ⟨h.lists.1, fun o ho => have q := h.lists.2 o ho; ⟨⟨q.2.1, q.2.2.1⟩, fun c => ⟨q.1, q.2.2.2 c⟩⟩⟩, h.apart⟩,
    fun o ho => (h.lists.2 o ho).1⟩,
   fun ⟨h, a⟩ => ⟨h.holder, h.work, ⟨h.lists.1, fun o ho => have q := h.lists.2 o ho; ⟨a o ho, q.1.1, q.1.2, fun c => (q.2 c).2⟩⟩, h.apart⟩⟩
theorem Loose.nodup (h : Loose M) : (names M.shelf).Nodup := h.holder.2.2.2.1
/-- The memory thins and no open list loses a mark. -/
theorem Loose.shelf (h : Loose M) (t : Thins M.shelf m) (s : ∀ o ∈ M.lists, ¬ o.held → Owns m o) : Loose { M with shelf := m } :=
  ⟨⟨h.holder.1, t.shelf h.holder.2⟩, fun A e => t.bench (h.work A e), ⟨h.lists.1, fun o ho =>
    ⟨(h.lists.2 o ho).1, fun c => ⟨((h.lists.2 o ho).2 c).1, s o ho c⟩⟩⟩, h.apart⟩
theorem Loose.owns (h : Loose M) {A K} (s : Stays A K M.shelf m) {o} (ho : o ∈ M.lists) (c : ¬ o.held) (q : ∀ x ∈ o.positions, A x.1 ∧ K x.2) : Owns m o :=
  Owns.stays ((h.lists.2 o ho).2 c).2 (h.lists.2 o ho).1.2 s q
theorem Loose.still (h : Loose M) (s : Still M.shelf m) : Loose { M with shelf := m } :=
  h.shelf s.1 fun _ ho c => h.owns s.2.2 ho c fun _ _ => ⟨trivial, trivial⟩
theorem Loose.sub (h : Loose M) {L} (s : L.Sublist M.lists) : Loose { M with lists := L } :=
  ⟨h.holder, h.work, ⟨s.length_le.trans h.lists.1, fun o ho => h.lists.2 o (s.subset ho)⟩, h.apart.sublist s⟩
/-- List i changes, and the memory at its items. -/
theorem Loose.set (h : Loose M) {i o o'} (e : M.lists[i]? = some o) (same : o'.coin = o.coin ∧ o'.positions = o.positions ∧ (o.held → o'.held))
    (t : Thins M.shelf m) (s : Stays (o.held ∨ · ∉ o.positions.map (·.1)) (o.held ∨ · ∉ o.positions.map (·.2)) M.shelf m)
    (f : ¬ o'.held → FitList M.holder.share.group M.holder.keys.me.val o' ∧ Owns m o') : Loose { M with lists := M.lists.set i o', shelf := m } := by
  refine ⟨⟨h.holder.1, t.shelf h.holder.2⟩, fun A e => t.bench (h.work A e), ⟨by simpa using h.lists.1, fun a ha => ?_⟩, apart_set h.apart e fun b d => ?_⟩
  · rcases mem_set_cases ha with rfl | ⟨j, n, q⟩
    · exact ⟨same.1 ▸ same.2.1 ▸ (h.lists.2 o (List.mem_of_getElem? e)).1, f⟩
    · have ha := List.mem_of_getElem? q
      refine ⟨(h.lists.2 a ha).1, fun c => ⟨((h.lists.2 a ha).2 c).1, h.owns s ha c fun x hx => ?_⟩⟩
      rcases apart_at h.apart e q n with d | d | d
      · exact ⟨.inl d, .inl d⟩
      · exact absurd d c
      · exact ⟨.inr fun z => have ⟨y, hy, z⟩ := List.mem_map.1 z; (d y hy x hx).1 z, .inr fun z => have ⟨y, hy, z⟩ := List.mem_map.1 z; (d y hy x hx).2 z⟩
  · exact d.elim (.inl ∘ same.2.2) fun d => .inr (same.2.1 ▸ d)
theorem bench_holder {A h m} (f : FitBench ⟨A, h, m⟩) (s c) : FitBench ⟨A, { h with signer := s, crew := c }, m⟩ :=
  ⟨f.shelf, f.source, f.nonces, f.kits, f.audited, f.stage⟩
theorem Loose.signer (h : Loose M) (s c) : Loose { M with holder := { M.holder with signer := s, crew := c } } :=
  ⟨⟨⟨h.holder.1.holds, h.holder.1.layer, h.holder.1.table⟩, h.holder.2⟩, fun A e => bench_holder (h.work A e) s c, h.lists, h.apart⟩

/-! ## Closing -/
theorem left_facts {o : Opened} (f : Full o.positions) (h : Owns m o) (keep : Option ℕ) : let m' := Memory.left o keep m
    Thins m m' ∧ Stays (· ∉ o.positions.map (·.1)) (· ∉ o.positions.map (·.2)) m m' ∧ Fades m m' := by
  have := marks_fold (·.1) (fun x : (Ident × Ident) × ℕ => if ∃ a ∈ keep, a ≤ x.2 then some .Free else none)
    (fun m x => if m.kitMark x.1.2 = some .Masked then none else if ∃ a ∈ keep, a ≤ x.2 then some .Free else none)
    (fun _ => by split <;> simp) o.positions.zipIdx (by simpa using f) m fun x hx => by simp [(h.2.2 x hx).1]
  rw [List.zipIdx_map_fst] at this
  exact ⟨this.1, this.2.1, fun y hy => have q := this.2.2 y hy
    ⟨⟨q.1.1, q.2.2.2 fun _ _ c => if_pos c, q.2.1⟩, q.2.2.1⟩⟩
theorem left_spent {o : Opened} (f : Full o.positions) (keep : Option ℕ) {x} (hx : x ∈ o.positions.zipIdx) (c : ¬ ∃ a ∈ keep, a ≤ x.2) (m : Shelf) :
    (Memory.left o keep m).attemptMark x.1.1 = none ∧ (Memory.left o keep m).kitMark x.1.2 = none := by
  have f' : ∀ y ∈ o.positions.zipIdx, y.1.1.1.length = 64 ∧ y.1.2.1.length = 64 := fun y hy => f _ (List.fst_mem_of_mem_zipIdx hy)
  have fx := f' x hx
  suffices h : ∀ L : List ((Ident × Ident) × ℕ), (∀ y ∈ L, y.1.1.1.length = 64 ∧ y.1.2.1.length = 64) → ∀ m : Shelf,
      x ∈ L ∨ m.attemptMark x.1.1 = none ∧ m.kitMark x.1.2 = none → let m' := L.foldl (fun m x => (m.markAttempt x.1.1 (if ∃ a ∈ keep, a ≤ x.2 then some .Free else none)).markKit x.1.2
        (if m.kitMark x.1.2 = some .Masked then none else if ∃ a ∈ keep, a ≤ x.2 then some .Free else none)) m
      m'.attemptMark x.1.1 = none ∧ m'.kitMark x.1.2 = none from h _ f' m (.inl hx)
  intro L
  induction L with
  | nil => exact fun _ _ q => q.resolve_left nofun
  | cons y L ih =>
    intro g m q
    refine ih (fun z hz => g z (List.mem_cons_of_mem _ hz)) _ ?_
    obtain ⟨g1, g2⟩ := g y (by simp)
    dsimp only
    rw [(markKit_seen g2 fx.1 _).1, (markAttempt_seen g1 fx.1 _).1, (markKit_seen g2 fx.2 _).2.1, (markAttempt_seen g1 fx.2 _).2.1]
    rcases q with q | q
    · rcases List.mem_cons.1 q with rfl | q
      · exact .inr (by simp only [if_neg c]; simp)
      · exact .inl q
    · exact .inr (by simp [q.1, q.2])
theorem close_eq {i o} (e : M.lists[i]? = some o) (keep) : M.close i keep =
    { M with lists := M.lists.set i o.shut, shelf := (if o.held then M.shelf else Memory.left o keep M.shelf).sweep } := by rw [Memory.close, e]; rfl
theorem close_none {i} (e : M.lists[i]? = none) (keep) : M.close i keep = M := by rw [Memory.close, e]; rfl
theorem close_facts (h : Loose M) {i o} (e : M.lists[i]? = some o) (keep) : let m := (M.close i keep).shelf
    Thins M.shelf m ∧ Stays (o.held ∨ · ∉ o.positions.map (·.1)) (o.held ∨ · ∉ o.positions.map (·.2)) M.shelf m ∧ Fades M.shelf m := by
  rw [close_eq e]
  have q := h.lists.2 o (List.mem_of_getElem? e)
  dsimp only
  split <;> rename_i c
  · have s := still_sweep h.nodup
    exact ⟨s.1, s.2.2.mono (fun _ _ => trivial) fun _ _ => trivial, s.2.1⟩
  · obtain ⟨a, b, d⟩ := left_facts q.1.2 (q.2 c).2 keep
    have s := still_sweep (a.nodup h.nodup)
    exact ⟨a.trans s.1, (b.mono (fun _ z => z.resolve_left c) fun _ z => z.resolve_left c).trans (s.2.2.mono (fun _ _ => trivial) fun _ _ => trivial),
      d.trans s.2.1⟩
theorem Loose.close (h : Loose M) (i keep) : Loose (M.close i keep) := by
  cases e : M.lists[i]? with
  | none => rwa [close_none e]
  | some o =>
    have := close_facts h e keep
    rw [close_eq e] at this ⊢
    exact h.set e ⟨rfl, rfl, fun _ => rfl⟩ this.1 this.2.1 fun c => absurd rfl c
theorem AllFit.close (h : AllFit M) (i keep) : AllFit (M.close i keep) := by
  cases e : M.lists[i]? with
  | none => rwa [close_none e]
  | some o =>
    rw [close_eq e]
    exact fun a ha => (List.mem_or_eq_of_mem_set ha).elim (h a) fun q => q ▸ Lists.fit_shut (h o (List.mem_of_getElem? e))
/-- A pass over all lists that closes those with c. -/
theorem closes (c : Opened → Prop) [∀ o, Decidable (c o)] (g : Memory → Memory) (hg : ∀ N, (g N).lists = N.lists) (I : Memory → Prop)
    (hI : ∀ N i, I N → I ((g N).close i none)) (h : I M) : let N := M.lists.zipIdx.foldl (fun N o => if c o.1 then (g N).close o.2 none else N) M
    I N ∧ N.lists = M.lists.map fun o => if c o then o.shut else o := by
  suffices q : ∀ (B A : List Opened) (N : Memory), I N → N.lists = A ++ B → let N' := (B.zipIdx A.length).foldl (fun N o => if c o.1 then (g N).close o.2 none else N) N
      I N' ∧ N'.lists = A ++ B.map fun o => if c o then o.shut else o from q M.lists [] M h rfl
  intro B
  induction B with
  | nil => exact fun A N a b => ⟨a, b⟩
  | cons o B ih =>
    intro A N a b
    have := ih (A ++ [if c o then o.shut else o]) (if c o then (g N).close A.length none else N) (by split; exacts [hI _ _ a, a]) (by
      split
      · rw [close_eq (o := o) (by simp [hg, b])]; simp [hg, b]
      · simp [b])
    simpa using this

/-! ## Spend, Abandon and the timers -/
theorem spend_last {short : Ident} {kind} (h : Loose N) (hk : kind < 4) (n : ∀ o ∈ N.lists, ¬ o.held → ∀ x ∈ o.positions,
    ¬ Hits short (kind = 3) (kind = 0) x.1 ∧ ¬ Hits short (kind = 3) (kind = 1) x.2) :
    let m := ((N.shelf.batch short.1).elim N.shelf (N.shelf.spend · kind short.2)).sweep
    Loose { N with shelf := m } ∧ Thins N.shelf m ∧ Fades N.shelf m := by
  cases e : N.shelf.batch short.1 with
  | none => have s := still_sweep h.nodup; exact ⟨h.still s, s.1, s.2.1⟩
  | some b =>
    obtain ⟨a, c, -⟩ := fades_spend h.nodup e kind short.2
    have t := thins_spend N.shelf b kind short.2
    have s := still_sweep (t.nodup h.nodup)
    exact ⟨(h.shelf t fun o ho q => h.owns c ho q fun x hx => ⟨⟨(n o ho q x hx).1, hk⟩, (n o ho q x hx).2, hk⟩).still s, t.trans s.1, a.trans s.2.1⟩
/-- Spend is a run of closes and a last step on the memory. -/
theorem spend_ind {short : Ident} {kind} (hk : kind < 4) (I : Memory → Prop) (hL : ∀ N, I N → Loose N) (hI : ∀ N i, I N → I (N.close i none))
    (hS : ∀ N m, I N → Loose { N with shelf := m } → Thins N.shelf m → Fades N.shelf m → I { N with shelf := m }) (h : I M) : I (M.spend short kind) := by
  obtain ⟨a, b⟩ := closes (fun o => Hits short (kind = 3) (kind = 2) o.coin ∨
    ∃ x ∈ o.positions, Hits short (kind = 3) (kind = 0) x.1 ∨ Hits short (kind = 3) (kind = 1) x.2) id (fun _ => rfl) I hI h
  obtain ⟨c, d, e⟩ := spend_last (short := short) (hL _ a) hk fun o ho q x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (b ▸ ho)
    split at q
    · exact absurd rfl q
    · rename_i n
      rw [if_neg n] at hx
      exact ⟨fun c => n (.inr ⟨x, hx, .inl c⟩), fun c => n (.inr ⟨x, hx, .inr c⟩)⟩
  exact hS _ _ a c d e
theorem abandon_still (h : Loose M) : Still M.shelf M.abandon.shelf := by
  have : Still M.shelf (M.work.elim M.shelf fun A => (Bench.ended ⟨A, M.holder, M.shelf⟩).shelf) := by
    cases M.work
    exacts [.refl _, still_ended ⟨_, _, _⟩ h.nodup]
  have := this.trans (still_unsent _)
  exact this.trans (still_sweep (this.1.nodup h.nodup))
theorem Loose.idle (h : Loose M) : Loose { M with work := none } := ⟨h.holder, fun _ e => (nomatch e), h.lists, h.apart⟩
theorem Loose.abandon (h : Loose M) : Loose M.abandon := (h.still (abandon_still h)).idle
theorem Loose.discard (h : Loose M) : Loose M.discard := ⟨⟨h.holder.1, by simp [FitShelf, Memory.discard]⟩, fun _ e => (nomatch e),
  ⟨by simp [Memory.discard], fun _ e => (nomatch e)⟩, .nil⟩
theorem withdraw_ind (n : ℕ) (I : Memory → Prop) (hI : ∀ N i, I N → I (N.close i none)) (hl : ∀ N l, I N → I { N with last := l }) (h : I M) :
    I (M.withdraw n) ∧ ∀ o ∈ (M.withdraw n).lists, o.born ≤ n → o.held := by
  unfold Memory.withdraw
  have h : I (if ∃ k ∈ M.last.2.2.2, k ≤ n then M.unsaid else M) := by split; exacts [hl M _ h, h]
  generalize (if ∃ k ∈ M.last.2.2.2, k ≤ n then M.unsaid else M) = M at h ⊢
  obtain ⟨a, b⟩ := closes (fun o => o.born ≤ n ∧ ¬ o.held) Memory.unsaid (fun _ => rfl) I (fun N i q => hI _ i (hl N _ q)) h
  refine ⟨a, fun o ho q => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 ((show (M.closeUpTo n).lists = _ from b) ▸ ho)
  split <;> rename_i c
  · rfl
  · rw [if_neg c] at q; exact by_contra fun d => c ⟨q, d⟩

/-! ## A Step -/
theorem marked_facts (L : List (Ident × Ident)) (f : Full L) (m : Shelf) : let m' := L.foldl (fun m x => m.markKit x.2 (some .Masked)) m
    Thins m m' ∧ Stays (fun _ => True) (· ∉ L.map (·.2)) m m' ∧ Fades m m' ∧ ∀ x ∈ L, (m.kitMark x.2).isSome → m'.kitMark x.2 = some .Masked := by
  induction L generalizing m with
  | nil => exact ⟨.refl m, .refl m, .refl m, nofun⟩
  | cons x L ih =>
    obtain ⟨a, b, c, d⟩ := ih (fun y hy => f y (List.mem_cons_of_mem _ hy)) (m.markKit x.2 (some .Masked))
    obtain ⟨u, v⟩ := fades_kit (m := m) (f x (by simp)).2 (k := some .Masked) fun _ => .inr rfl
    refine ⟨(thins_kit ..).trans a, (v.mono (fun _ => id) fun y n q => n (by simp [q])).trans (b.mono (fun _ => id) fun y n q => n (List.mem_cons_of_mem _ q)),
      u.trans c, fun y hy q => ?_⟩
    have s := (markKit_seen (m := m) (f x (by simp)).2 (f y hy).2 (some .Masked)).2.1
    obtain ⟨k, ek⟩ := Option.isSome_iff_exists.1 q
    by_cases z : y.2 ∈ L.map (·.2)
    · obtain ⟨w, hw, e⟩ := List.mem_map.1 z
      exact e ▸ d w hw (by rw [e, s, ek]; split <;> rfl)
    · have : y = x := (List.mem_cons.1 hy).resolve_right fun q => z (List.mem_map_of_mem q)
      exact (b _ (f y hy).2).2 z _ (by rw [s, ek, if_pos (this ▸ rfl)]; rfl)
theorem owns_marked {o o' : Opened} (h : Owns m o) (f : Full o.positions) {c} (e : o'.positions = o.positions) (l : o'.picks.length = o.picks.length + c) :
    Owns (o.marked m o.picks.length c) o' := by
  have sub : ((o.positions.drop o.picks.length).take c).Sublist o.positions := (List.take_sublist ..).trans (List.drop_sublist ..)
  obtain ⟨-, a, -, d⟩ := marked_facts _ (fun x hx => f x (sub.subset hx)) m
  refine ⟨e ▸ h.1, e ▸ h.2.1, fun x hx => ?_⟩
  rw [e] at hx
  have p := List.fst_mem_of_mem_zipIdx hx
  have g := List.mk_mem_zipIdx_iff_getElem?.1 hx
  obtain ⟨u, v⟩ := h.2.2 x hx
  refine ⟨(a _ (f _ p).1).1 trivial u, ?_⟩
  by_cases q : o.picks.length ≤ x.2 ∧ x.2 < o.picks.length + c
  · rw [if_pos (by omega)]
    exact d _ (List.mem_iff_getElem?.2 ⟨x.2 - o.picks.length, by rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' q.1, g]⟩)
      (by rw [v]; rfl)
  · rw [show (if x.2 < o'.picks.length then Mark.Masked else .Listed) = if x.2 < o.picks.length then .Masked else .Listed from if_congr (by omega) rfl rfl]
    refine (a _ (f _ p).2).2 (fun z => q ?_) _ v
    obtain ⟨w, hw, ew⟩ := List.mem_map.1 z
    obtain ⟨j, ej⟩ := List.mem_iff_getElem?.1 hw
    rw [List.getElem?_take] at ej
    split at ej
    · rw [List.getElem?_drop] at ej
      have : o.picks.length + j = x.2 := (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 ej).1) h.2.1).1 (by simp [ej, g, ew])
      omega
    · cases ej

end Refine.FrazilRobust.Proof.Fits
