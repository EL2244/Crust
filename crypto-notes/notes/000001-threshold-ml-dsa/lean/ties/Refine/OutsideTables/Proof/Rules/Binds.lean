import Refine.OutsideTables.Proof.Rules
/-! # Steps bind to their list, and salts to names -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
variable {s : Lasting} {m m' : Memory} {seen : List Bytes} {log : List Event}

def OnMessage (s : Lasting) (o : Opened) : Prop := ∀ i, ∀ x ∈ o.places[i]?,
  ∀ c ∈ x.pick, ∃ seeds ∈ o.seeds, pickAt s.record.group o.mu seeds o.first i (fun k => (nats x.took.w.val)[k.val]!) = some (some c)
def Shows (log : List Event) (o : Opened) : Prop := ∀ i b, .shown o.coin i b ∈ log → ∃ x ∈ o.places[i]?, x.shown ≠ none
def Bound (s : Lasting) (before : List Event) (e : Event) : Prop := let Open (n : Item) := ∀ j, Event.shown n j 1 ∉ before
  match e with
  | .listed .. => True
  | .seeded n | .opened n _ => Open n
  | .masked n i k => Open n ∧ (∃ S μ l, .listed n S μ l ∈ before ∧ l[2 * i + 1]? = some k) ∧ ∀ k', .masked n i k' ∉ before
  | .answered n i a => ∃ S μ l, .listed n S μ l ∈ before ∧ l[2 * i]? = some a
  | .responded a c => ∃ n i S μ l, Open n ∧ .listed n S μ l ∈ before ∧ .answered n i a ∈ before ∧
      ∀ x ∈ c, ∃ seeds first w, pickAt s.record.group μ seeds first i w = some (some x)
  | .shown n i _ => Open n ∧ ∀ b, .shown n i b ∉ before
def evs (y : Except Abort (ℕ × Bytes)) (m m' : Memory) (b : Bytes) : List Event := match y with | .ok _ => event m m' b | .error _ => []
structure More (s : Lasting) (m : Memory) (log : List Event) : Prop where
  lists : ∀ o ∈ m.lists, OnMessage s o ∧ Shows log o
  order : ∀ before e after, log = before ++ e :: after → Bound s before e
theorem same_of_nodup {α β : Type} {f : α → Option β} {l : List α} (h : (l.filterMap f).Nodup) {x y a} (hx : x ∈ l) (hy : y ∈ l) (ex : f x = some a)
    (ey : f y = some a) : x = y := by
  induction l with
  | nil => cases hx
  | cons z l ih =>
    have inn {u} (hu : u ∈ l) (eu : f u = some a) : a ∈ l.filterMap f := List.mem_filterMap.2 ⟨u, hu, eu⟩
    rcases List.mem_cons.1 hx with u | u <;> rcases List.mem_cons.1 hy with e | e
    · exact u.trans e.symm
    · rw [List.filterMap_cons_some (u ▸ ex)] at h; exact absurd (inn e ey) (List.nodup_cons.1 h).1
    · rw [List.filterMap_cons_some (e ▸ ey)] at h; exact absurd (inn u ex) (List.nodup_cons.1 h).1
    · exact ih (h.sublist ((List.sublist_cons_self ..).filterMap f)) u e
theorem items_at {l : List Place} {i x} (e : l[i]? = some x) : (l.flatMap fun x => [x.attempt, x.kit])[2 * i]? = some x.attempt ∧
    (l.flatMap fun x => [x.attempt, x.kit])[2 * i + 1]? = some x.kit := by
  induction l generalizing i with
  | nil => cases e
  | cons y l ih =>
    rcases i with _ | i
    · cases e; exact ⟨rfl, rfl⟩
    · exact ih (i := i) e
theorem put_at {o : Opened} {i j x x' y} (e : o.places[i]? = some x) (h : (o.put i x').places[j]? = some y) : j = i ∧ y = x' ∨ j ≠ i ∧ o.places[j]? = some y := by
  by_cases c : i = j
  · subst c; rw [Opened.put, List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at h; exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  · rw [Opened.put, List.getElem?_set_ne c] at h; exact .inr ⟨Ne.symm c, h⟩
theorem onMessage_put {o : Opened} {i x x'} (h : OnMessage s o) (e : o.places[i]? = some x) (a : x'.pick = x.pick) (t : x'.took = x.took) : OnMessage s (o.put i x') :=
  fun j y hy => (put_at e hy).elim (fun ⟨u, v⟩ => by subst u v; rw [a, t]; exact h _ x e) fun ⟨_, v⟩ => h j y v
theorem shows_put {o : Opened} {i x x' ev} (h : Shows log o) (e : o.places[i]? = some x) (a : x.shown ≠ none → x'.shown ≠ none)
    (n : ∀ j b, ev = .shown o.coin j b → j = i ∧ x'.shown ≠ none) : Shows (log ++ [ev]) (o.put i x') := fun j b q => by
  have at' : (o.put i x').places[i]? = some x' := List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1
  rcases List.mem_append.1 q with q | q
  · obtain ⟨y, ey, sy⟩ := h j b q
    by_cases c : i = j
    · subst c; cases e.symm.trans ey; exact ⟨x', at', a sy⟩
    · exact ⟨y, by rwa [Option.mem_def, Opened.put, List.getElem?_set_ne c], sy⟩
  · obtain ⟨rfl, v⟩ := n j b (List.mem_singleton.1 q).symm; exact ⟨x', at', v⟩
theorem shows_other {o : Opened} {t} (h : Shows log o) (n : ∀ j b, .shown o.coin j b ∉ t) : Shows (log ++ t) o :=
  fun j b q => h j b ((List.mem_append.1 q).resolve_right (n j b))
theorem More.add (M : More s m log) {e} (d : Bound s log e) : ∀ before x after, log ++ [e] = before ++ x :: after → Bound s before x := fun _ _ _ h =>
  (split_last h).elim (fun ⟨a, b, _⟩ => a ▸ b ▸ d) fun ⟨_, a, _⟩ => M.order _ _ _ a
theorem event_at {b : Bytes} {o x} (k : b.getD 0 0 ≠ 0) (e : m.lists.find? (·.coin.short = piece b 1 10) = some o) (ex : o.places[(b.getD 11 0).val]? = some x) (p m') :
    event m m' b = eventAt o (b.getD 11 0).val x ((piece b 12 (toldBytes p (b.getD 0 0).val)).getD 0 0).val (b.getD 0 0).val := by
  have told (c : (b.getD 0 0).val = 6) : (piece b 12 (toldBytes p (b.getD 0 0).val)).getD 0 0 = b.getD 12 0 := by
    rw [c]; simp [piece, toldBytes, List.getD_eq_getElem?_getD]
  simp only [event, if_neg (show (b.getD 0 0).val ≠ 0 from fun q => k (Fin.ext q)), e, ex, Option.toList_some, List.flatMap_singleton, eventAt]
  split <;> rename_i c <;> first | (rw [told c]; simp only [c]) | simp only [c]
theorem stepped_lists {l o' k i b y} (h : y ∈ (stepped m l o' k i b).lists) : y ∈ m.lists.set l o' := by
  unfold stepped at h
  dsimp only at h
  split_ifs at h
  exacts [List.mem_of_mem_eraseIdx h, List.mem_of_mem_eraseIdx h, h]
theorem fresh_coin (I : Inv s.record.profile m seen log) {A o} (st : Started s m A o m') {e} (he : e ∈ log) : coinOf e ≠ some o.coin := fun q =>
  let ⟨_, _, _, c⟩ := I.named e he _ q; (I.listed _ _ _ _ c).2.1 (st.items.2 _ (by simp)).1
theorem idle_event {b : Bytes} (k : b.getD 0 0 ≠ 0) (c : (b.getD 0 0).val = 8 ∨ m.lists.find? (·.coin.short = piece b 1 10) = none) : event m m' b = [] := by
  have k : (b.getD 0 0).val ≠ 0 := fun q => k (Fin.ext q)
  unfold event; rcases c with c | c <;> simp only [c, k] <;> simp

theorem mask_pick {o : Opened} {i x y} (h : (o.mask s i x).run = some (.ok y)) : ∃ seeds ∈ o.seeds, ∃ c d,
    pickAt s.record.group o.mu seeds o.first i (fun k => (nats x.took.w.val)[k.val]!) = some (some c) ∧
      o.put i { x with step := .Masked, pick := some c, view := d } = y.1 := by
  simp only [Opened.mask, run_must, run_need, run_drawn, run_pure] at h
  obtain ⟨v, ev, h⟩ := elim_ok h
  obtain ⟨-, h⟩ := ite_ok h
  obtain ⟨_, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c, ec, h⟩ := elim_ok h
  simp only [Option.bind_eq_some_iff, Option.some.injEq, Except.ok.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := h
  exact ⟨v, ev, c, _, ec ▸ hc, rfl⟩
theorem More.entry (I : Inv s.record.profile m seen log) (M : More s m log) {A b y} (h : m.entry s A b = some (y, m')) :
    More s m' (log ++ evs y m m' b) := by
  obtain ⟨d, -⟩ := entry_did I.fit h
  cases d with
  | refused e _ c => rw [evs, List.append_nil]; exact ⟨fun o ho => M.lists o (c.lists.subset ho), M.order⟩
  | idle y _ k c d => simp only [evs, idle_event k c, List.append_nil]; exact ⟨fun o ho => M.lists o (d.lists.subset ho), M.order⟩
  | listed y o _ k st =>
    rw [evs, show event m m' b = [.listed o.coin o.S o.mu o.items] by simp only [event, k, st.lists.1]; simp]
    refine ⟨fun u hu => ?_, M.add trivial⟩
    rcases List.mem_append.1 (st.lists.1 ▸ hu) with hu | hu
    · exact ⟨(M.lists u hu).1, shows_other (M.lists u hu).2 (by simp)⟩
    · cases List.mem_singleton.1 hu
      exact ⟨fun i x hx c hc => (by rw [(st.good.2.2 x (List.mem_of_getElem? hx)).2.2.1] at hc; cases hc),
        fun i v q => absurd rfl (fresh_coin I st (e := .shown o.coin i v) (by simpa using q))⟩
  | step y l o x o' k e el ex a lt len run =>
    rw [evs, event_at k e ex s.record.profile]
    clear h len lt
    generalize (b.getD 11 0).val = i at *
    generalize ((piece b 12 (toldBytes s.record.profile (b.getD 0 0).val)).getD 0 0).val = v at a ⊢
    generalize (b.getD 0 0).val = kind at *
    have ho := List.mem_of_getElem? el
    obtain ⟨pk, sh⟩ := M.lists o ho
    have t := I.state o ho
    have ls := I.opens o ho
    suffices q : (OnMessage s o' ∧ Shows (log ++ eventAt o i x v kind) o') ∧ (∀ e ∈ eventAt o i x v kind, ∀ n j u, e = .shown n j u → n = o.coin) ∧
        ∀ before e after, log ++ eventAt o i x v kind = before ++ e :: after → Bound s before e from
      ⟨fun u hu => (mem_set (stepped_lists hu)).elim (· ▸ q.1) fun hu => have w := M.lists u (List.mem_of_mem_eraseIdx hu)
        ⟨w.1, shows_other w.2 fun j b c => I.apart el hu (q.2.1 _ c _ _ _ rfl)⟩, q.2.2⟩
    cases a with
    | seeds u _ w => exact ⟨⟨fun j z hz c hc => (by obtain ⟨_, q, -⟩ := pk j z hz c hc; rw [w] at q; cases q), shows_other sh (by simp [eventAt])⟩,
        by simp [eventAt], M.add t.one⟩
    | mask c d u w _ =>
      refine ⟨⟨fun j z hz => (put_at ex hz).elim ?_ fun ⟨_, q⟩ => pk j z q, shows_put sh ex id nofun⟩, by simp [eventAt],
        M.add ⟨t.one, ⟨_, _, _, ls, (items_at ex).2⟩, fun k' q => ?_⟩⟩
      · rintro ⟨rfl, rfl⟩ _ ⟨⟩
        obtain ⟨_, _, run⟩ := run
        simp only [Memory.onList, ex, run_must, Option.elim_some] at run
        obtain ⟨seeds, es, c', d', hc, e⟩ := mask_pick run
        have : c' = c := by
          simpa [Opened.put, (List.getElem?_eq_some_iff.1 ex).1] using congrArg (fun o : Opened => o.places[j]?.bind (·.pick)) e
        exact ⟨seeds, es, this ▸ hc⟩
      · obtain ⟨u1, u2, eq⟩ := List.append_of_mem q
        obtain ⟨-, ⟨S, μ, l', a1, a2⟩, -⟩ := M.order _ _ _ eq
        cases same_of_nodup I.once.1 (eq ▸ List.mem_append_left _ a1) ls rfl rfl
        cases a2.symm.trans (items_at ex).2
        exact (I.masked _ _ _ q).2.2.2 o ho x (List.mem_of_getElem? ex) rfl w
    | opens d _ => exact ⟨⟨onMessage_put pk ex rfl rfl, shows_put sh ex id nofun⟩, by simp [eventAt], M.add t.one⟩
    | answer _ _ => exact ⟨⟨onMessage_put pk ex rfl rfl, shows_put sh ex id nofun⟩, by simp [eventAt], M.add ⟨_, _, _, ls, (items_at ex).1⟩⟩
    | respond u _ => exact ⟨⟨pk, shows_other sh (by simp [eventAt])⟩, by simp [eventAt], M.add ⟨_, i, _, _, _, t.one, ls, (t.places i x ex).2.2.1 u,
        fun c hc => let ⟨seeds, _, q⟩ := pk i x ex c hc; ⟨seeds, _, _, q⟩⟩⟩
    | shows _ u _ =>
      refine ⟨⟨onMessage_put pk ex rfl rfl, shows_put sh ex (fun _ => nofun) fun _ _ q => by cases q; exact ⟨rfl, nofun⟩⟩, by simp +contextual [eventAt],
        M.add ⟨t.one, fun b q => ?_⟩⟩
      obtain ⟨z, ez, c⟩ := sh i b q
      cases ex.symm.trans ez
      exact c u
    | close k u =>
      rw [show eventAt o i x v kind = [] by unfold eventAt; split <;> first | omega | rfl, List.append_nil]
      exact ⟨⟨pk, sh⟩, nofun, M.order⟩
/-- A list that has ended stays so over one entry. -/
theorem ended_entry (I : Inv s.record.profile m seen log) {log₀ n S μ l} (sub : ∀ e ∈ log₀, e ∈ log) (hl : .listed n S μ l ∈ log₀) (h0 : ∀ o ∈ m.lists, o.coin ≠ n)
    {A b y} (h : m.entry s A b = some (y, m')) : (∀ o ∈ m'.lists, o.coin ≠ n) ∧ ∀ e ∈ evs y m m' b, ¬ e.On log₀ n := by
  obtain ⟨d, -⟩ := entry_did I.fit h
  cases d with
  | refused e _ c => exact ⟨fun o ho => h0 o (c.lists.subset ho), nofun⟩
  | idle y _ k c d => simp only [evs, idle_event k c]; exact ⟨fun o ho => h0 o (d.lists.subset ho), nofun⟩
  | listed y o _ k st =>
    have ne : o.coin ≠ n := fun q => fresh_coin I st (sub _ hl) (congrArg some q.symm)
    rw [evs, show event m m' b = [.listed o.coin o.S o.mu o.items] by simp only [event, k, st.lists.1]; simp]
    exact ⟨st.lists.1 ▸ List.forall_mem_append.2 ⟨h0, List.forall_mem_singleton.2 ne⟩, List.forall_mem_singleton.2 ne⟩
  | step y l o x o' k e el ex a lt len run =>
    have ho := List.mem_of_getElem? el
    have ne := h0 o ho
    refine ⟨fun u hu => (mem_set (stepped_lists hu)).elim (fun q => q ▸ (a.keeps (p := s.record.profile) ex).1 ▸ ne) fun q => h0 u (List.mem_of_mem_eraseIdx q), ?_⟩
    rw [evs, event_at k e ex s.record.profile]
    generalize ((piece b 12 (toldBytes s.record.profile (b.getD 0 0).val)).getD 0 0).val = v at a ⊢
    generalize (b.getD 0 0).val = kind at a ⊢
    cases a with
    | respond u _ =>
      refine List.forall_mem_singleton.2 fun ⟨j, q⟩ => ne ?_
      cases same_of_nodup I.once.2.2 (sub _ q) (((I.state o ho).places _ x ex).2.2.1 u) rfl rfl
      rfl
    | close k u => rw [show eventAt o _ x _ kind = [] by unfold eventAt; split <;> first | omega | rfl]; nofun
    | _ => exact List.forall_mem_singleton.2 ne
theorem ended_rest {log₀ n S μ l} (hl : .listed n S μ l ∈ log₀) : ∀ k (x : Pass) b log, Inv s.record.profile x.memory seen log → (∀ e ∈ log₀, e ∈ log) →
    (∀ o ∈ x.memory.lists, o.coin ≠ n) → ∀ e ∈ events s k x b, ¬ e.On log₀ n := fun k => by
  induction k with
  | zero => intro x b log _ _ _; cases b <;> simp [events]
  | succ k ih =>
    intro x b log I sub h0
    cases b with
    | nil => simp [events]
    | cons a b =>
      rw [events]
      swap
      · simp
      split
      · rename_i y m e
        have w := ended_entry I sub hl h0 e
        refine List.forall_mem_append.2 ⟨w.2, ih _ _ (log ++ event x.memory m (a :: b)) ?_ (fun e q => List.mem_append_left _ (sub e q)) ?_⟩
        · rw [after_memory]; exact I.entry e
        · rw [after_memory]; exact w.1
      · simp
theorem Inv.inside (I : Inv s.record.profile m seen log) {A b k x r t} (h : Inside s m A b k x r t) : Inv s.record.profile x.memory seen (log ++ t) := by
  induction h with
  | start => simpa using I
  | next y m' _ e J => rw [after_memory, ← List.append_assoc]; exact J.entry e
theorem ended_after {log₀ : List Event} {n S μ l} (hl : .listed n S μ l ∈ log₀) : ∀ k (x : Pass) b log e x', Inv s.record.profile x.memory seen log → (∀ e ∈ log₀, e ∈ log) →
    (∀ o ∈ x.memory.lists, o.coin ≠ n) → entries s k x b = some (e, x') → ∀ o ∈ x'.memory.lists, o.coin ≠ n := fun k => by
  induction k with
  | zero => intro x b log e x' _ _ q h; cases b <;> cases h <;> exact q
  | succ k ih =>
    intro x b log e x' I sub q h
    cases b with
    | nil => cases h; exact q
    | cons a b =>
      rw [entries_cons _ _ (by simp)] at h
      obtain ⟨⟨y, m⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      have J := I.entry e
      have w := ended_entry I sub hl q e
      cases y with
      | error _ => cases h; exact w.1
      | ok y => exact ih _ _ _ _ _ (by rwa [after_memory]) (fun e q => List.mem_append_left _ (sub e q)) (by rw [after_memory]; exact w.1) h
theorem inside_entries (I : Inv s.record.profile m seen log) {A b k x r t} (h : Inside s m A b k x r t) : entries s k x r = entries s 256 ⟨[], m, A, none⟩ b := by
  induction h with
  | start => rfl
  | @next k x r t y m' d e ih =>
    have ne : r ≠ [] := by
      rintro rfl
      have := (entry_did (I.inside d).fit e).2.2 y rfl
      simp at this; omega
    rw [← ih, entries_cons _ _ ne, e]; rfl
theorem More.inside (I : Inv s.record.profile m seen log) (M : More s m log) {A b k x r t} (h : Inside s m A b k x r t) : More s x.memory (log ++ t) := by
  induction h with
  | start => simpa using M
  | next y m' d e J => rw [after_memory, ← List.append_assoc]; exact J.entry (I.inside d) e
/-- What each entry keeps and fewer lists keep, a message keeps. -/
theorem sign_keeps (Q : Memory → List Event → Prop) (one : ∀ m log A b y m', Inv s.record.profile m seen log → Q m log → m.entry s A b = some (y, m') →
    Q m' (log ++ evs y m m' b)) (less : ∀ m m' log, m'.lists.Sublist m.lists → Q m log → Q m' log)
    (I : Inv s.record.profile m seen log) (q : Q m log) {A b y} (h : m.sign s A b = some y) : Q y.2 (log ++ events s 256 ⟨[], m, A, none⟩ b) := by
  have all : ∀ n (x : Pass) b log e x', Inv s.record.profile x.memory seen log → Q x.memory log → entries s n x b = some (e, x') →
      Q x'.memory (log ++ events s n x b) := fun n => by
    induction n with
    | zero => intro x b log e x' _ q h; cases b <;> cases h <;> simpa [events] using q
    | succ n ih =>
      intro x b log e x' I q h
      cases b with
      | nil => cases h; simpa [events] using q
      | cons a b =>
        rw [entries_cons _ _ (by simp)] at h
        obtain ⟨⟨y, m⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
        have J := I.entry e
        have r := one _ _ _ _ _ _ I q e
        rw [events, e]
        swap
        · simp
        cases y with
        | error _ => cases h; exact r
        | ok y => exact List.append_assoc .. ▸ ih _ _ _ _ _ (by rwa [after_memory]) (by rwa [after_memory]) h
  obtain ⟨⟨e, x⟩, u, rfl⟩ := Option.map_eq_some_iff.1 h
  have r := all _ ⟨[], m, A, none⟩ _ _ _ _ I q u
  cases e with
  | none => exact less x.memory _ _ (.refl _) r
  | some e =>
    refine less x.memory _ _ ?_ r
    show (Memory.lists (if _ then _ else _)).Sublist _
    split
    exacts [List.eraseIdx_sublist .., .refl _]
theorem More.less (M : More s m log) (h : m'.lists.Sublist m.lists) : More s m' log := ⟨fun o ho => M.lists o (h.subset ho), M.order⟩
theorem kept_more (h : Lived s m seen log) : More s m log := by
  induction h with
  | new => exact ⟨nofun, by simp⟩
  | sign A b y h e M => exact sign_keeps (More s) (fun _ _ _ _ _ _ I M => M.entry I) (fun _ _ _ h M => M.less h) (lived h) M e
  | withdraw keep _ M => exact M.less List.filter_sublist
  | discard _ M => exact M.less (List.nil_sublist _)
  | salt _ _ _ M | join _ _ _ _ M | drop _ M | take _ _ _ _ _ _ _ _ _ M | sweep _ M => exact M.less (.refl _)
theorem joined {b y} (h : m.joins s b = .ok y) : ∃ e : ∃ r, SeedEngine.Formed r ∧ requestBytes r = b,
    orderOf s.record.profile (bytes e.choose.body.val) = .ok y.2 ∧ y.1 = digest "seed-engine/name" (le 4 b.length ++ b ++ []) ∧
    m.salt = some (piece (bytes e.choose.body.val) (16 + 64 * (numbers s.record.profile y.2.signers.val).idxOf s.me.val) 64) := by
  rw [joins_eq] at h
  cases e : m.salt <;> rw [e] at h
  · cases h
  rw [Option.elim_some] at h
  split at h
  swap
  · cases h
  rename_i ex
  generalize eo : orderOf _ _ = o at h
  rcases o with _ | o
  · cases h
  rw [Except.bind] at h
  split at h <;> cases h
  rename_i j
  exact ⟨ex, eo, by rw [rid, nameInput, ex.choose_spec.2], by rw [j.2.2.2.2.2.1]⟩

end Refine.OutsideTables.Proof.Sign
namespace Refine.OutsideTables.Proof
open Sign

theorem binds_holds : Binds := fun s m seen log h => by
  refine ⟨fun A b k z r t c => ?_, fun b e a q => by have := (kept_more h).order b e a q; cases e <;> exact this, (h.discard.drop).salt none _⟩
  have I := (lived h).inside c
  have M := (kept_more h).inside (lived h) c
  refine ⟨fun o ho => ⟨I.opens o ho, fun i x hx => ⟨fun e => by_contra fun c => ?_, (M.lists o ho).1 i x hx⟩⟩,
    fun n i x c y hy e f => c.elim (fun q => (I.answered n i x q).2.2.1 ⟨y, hy, e, f⟩) fun q => (I.masked n i x q).2.2.1 ⟨y, hy, e, f⟩,
    fun n S μ l hl h0 => ⟨ended_rest hl k z r _ I (fun _ => id) h0, fun y e => ?_⟩⟩
  · obtain ⟨k, hk⟩ := ((I.state o ho).places i x hx).1 c
    obtain ⟨a, b, q⟩ := List.append_of_mem hk
    exact (I.state o ho).seeds.2 (q ▸ List.mem_append_left _ (I.order a _ b q).1) e
  · obtain ⟨⟨u, x'⟩, v, rfl⟩ := Option.map_eq_some_iff.1 e
    have w := ended_after hl k z _ _ u x' I (fun _ => id) h0 ((inside_entries (lived h) c).trans v)
    cases u with
    | none => exact w
    | some u =>
      intro o ho
      simp only [Memory.sweep] at ho
      split at ho
      exacts [w o (List.mem_of_mem_eraseIdx ho), w o ho]
theorem names_holds : Names := fun s m m' b b' _ _ _ h h' => by
  obtain ⟨x, o, r, t⟩ := Sign.joined h
  obtain ⟨x', o', r', t'⟩ := Sign.joined h'
  by_cases c : b = b'
  · subst c
    exact .inl ⟨rfl, by rw [t, t', Except.ok.inj (o.symm.trans o')]⟩
  · refine .inr ⟨fun q => c ?_, by simpa using r.symm.trans r'⟩
    simpa [List.drop_left' (Rust.le_length 4 _)] using congrArg (List.drop 4) q

end Refine.OutsideTables.Proof
