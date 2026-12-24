import MoulinHelped.Approvals.Proof.Ends
import MoulinHelped.Approvals.Proof.Noted
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinMajority
variable {G : Setup} {β : Type} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' d₀ : Hosts G} {z : St G} {L : List (Call G)}

def cohortIn (data : Bytes) : Bytes := encode [label "cohort", data]
variable (h) in
/-- The call of the operators made the approval g. -/
def From (seen : List Bytes) (g : Grant G) : OperatorCall G → Prop
  | .key hh data => g.host = hh ∧ g.r.name = [] ∧ g.new = hashOf h "cohort" [data] ∧ cohortIn data ∈ seen
  | .reshare hh joins f old new _ => g.host = hh ∧ g.joins = joins ∧ g.r.name = f.1.name ∧ f.1.name.length = 64 ∧
      g.r.committee = hashOf h "cohort" [old] ∧ g.new = hashOf h "cohort" [new] ∧ cohortIn old ∈ seen ∧ cohortIn new ∈ seen ∧
      (g.apart → labelOf old ≠ labelOf new) ∧ (joins → g.r = f.1)
  | _ => False
variable (h L) in
def Source (seen : List Bytes) (g : Grant G) (u : ℕ × ℕ) : Prop := ∃ w, L[u.1]? = some (.inl w) ∧ u.2 < units w ∧ From h seen g w
theorem get_ext {q : ℕ} {x} (e : List (Call G)) (u : L[q]? = some x) : (L ++ e)[q]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 u).1, u]
theorem Source.mono {l l' g u} (a : Source h L l g u) (e) (s : l ⊆ l') : Source h (L ++ e) l' g u := by
  obtain ⟨w, a, b, c⟩ := a
  refine ⟨w, get_ext e a, b, ?_⟩
  cases w <;> first | exact c | skip
  exacts [⟨c.1, c.2.1, c.2.2.1, s c.2.2.2⟩, let ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := c; ⟨a₁, a₂, a₃, a₄, a₅, a₆, s a₇, s a₈, a₉⟩]
theorem Source.lt {l g u} (a : Source h L l g u) : u.1 < L.length := let ⟨_, a, _⟩ := a; (List.getElem?_eq_some_iff.1 a).1
variable (k h L d) in
/-- Each open approval and each spent one has a unit of its own, and each spent one a start. -/
structure Ledger (gs : List (Grant G × ℕ × ℕ)) (us : List ((Party G × Grant G) × (ℕ × ℕ) × ℕ)) : Prop where
  (grants : gs.map (·.1) = d.grants) (spent : us.map (·.1) = d.spent)
  (apart : (gs.map (·.2) ++ us.map (·.2.1)).Nodup) (starts : (us.map (·.2.2)).Nodup)
  own : ∀ x ∈ gs, Source h L d.seen x.1 x.2 ∧ ∀ q, x.2.1 < q → L[q]? ≠ some (.inl (.restart x.1.host))
  used : ∀ x ∈ us, Source h L d.seen x.1.2 x.2.1 ∧ x.1.2.host = k.host x.1.1 ∧ x.1.2.apart ∧ x.2.1.1 < x.2.2 ∧
    (∃ data, L[x.2.2]? = some (.inr (.start x.1.1 data)) ∧ KeyStart data x.1.2.r.name) ∧ ∀ q, x.2.1.1 < q → q < x.2.2 → L[q]? ≠ some (.inl (.restart x.1.2.host))
  rosters : ∀ y ∈ d.committees, ∃ data, .inr (.committee y.1 data) ∈ L ∧ y.2 = hashOf h "cohort" [data] ∧ cohortIn data ∈ d.seen
variable (k h L d) in
def Books : Prop := ∃ gs us, Ledger k h d L gs us
theorem Ledger.old {gs us} (b : Ledger k h d L gs us) (e) (s : d.seen ⊆ d'.seen) : ∀ x ∈ us, Source h (L ++ e) d'.seen x.1.2 x.2.1 ∧
    x.1.2.host = k.host x.1.1 ∧ x.1.2.apart ∧ x.2.1.1 < x.2.2 ∧ (∃ data, (L ++ e)[x.2.2]? = some (.inr (.start x.1.1 data)) ∧ KeyStart data x.1.2.r.name) ∧
    ∀ q, x.2.1.1 < q → q < x.2.2 → (L ++ e)[q]? ≠ some (.inl (.restart x.1.2.host)) := fun x m => by
  obtain ⟨a₁, a₂, a₃, a₄, ⟨data, a₅, ft⟩, a₆⟩ := b.used x m
  refine ⟨a₁.mono e s, a₂, a₃, a₄, ⟨data, get_ext e a₅, ft⟩, fun q u v => ?_⟩
  rw [List.getElem?_append_left (v.trans (List.getElem?_eq_some_iff.1 a₅).1)]; exact a₆ q u v
theorem Ledger.kept {gs us} (b : Ledger k h d L gs us) (e) (s : d.seen ⊆ d'.seen) (x) (m : x ∈ gs) (r : .inl (.restart x.1.host) ∉ e) :
    Source h (L ++ e) d'.seen x.1 x.2 ∧ ∀ q, x.2.1 < q → (L ++ e)[q]? ≠ some (.inl (.restart x.1.host)) := by
  refine ⟨(b.own x m).1.mono e s, fun q u v => ?_⟩
  rw [List.getElem?_append] at v
  split_ifs at v
  exacts [(b.own x m).2 q u v, r (List.mem_of_getElem? v)]
theorem Ledger.listed {gs us} (b : Ledger k h d L gs us) (e) (s : d.seen ⊆ d'.seen) (y) (m : y ∈ d.committees) :
    ∃ data, .inr (.committee y.1 data) ∈ L ++ e ∧ y.2 = hashOf h "cohort" [data] ∧ cohortIn data ∈ d'.seen :=
  (b.rosters y m).imp fun _ u => ⟨List.mem_append_left _ u.1, u.2.1, s u.2.2⟩
/-- A step that spends nothing: the call x may add the approvals N and may drop approvals. -/
theorem Books.give (b : Books k h d L) (x : Call G) (p : Grant G → Bool) (N : List (Grant G)) (hg : d'.grants = N ++ d.grants.filter p)
    (sp : d'.spent = d.spent) (s : d.seen ⊆ d'.seen) (new : ∀ g ∈ N, ∃ w, x = .inl w ∧ N.length = units w ∧ From h d'.seen g w)
    (r : ∀ g ∈ d.grants, p g → x ≠ .inl (.restart g.host)) (c : ∀ y ∈ d'.committees, y ∈ d.committees ∨
      ∃ data, x = .inr (.committee y.1 data) ∧ y.2 = hashOf h "cohort" [data] ∧ cohortIn data ∈ d'.seen) : Books k h d' (L ++ [x]) := by
  obtain ⟨gs, us, b⟩ := b
  refine ⟨N.zipIdx.map (fun u => (u.1, L.length, u.2)) ++ gs.filter (p ·.1), us, ?_, sp ▸ b.spent, ?_, b.starts, fun y m => ?_, b.old _ s, fun y m => ?_⟩
  · rw [hg, ← b.grants, List.filter_map]; simp [comp_def]
  · rw [List.map_append, List.append_assoc]
    refine List.Nodup.append ?_ (b.apart.sublist (((List.filter_sublist ..).map _).append_right _)) fun y u v => ?_
    · rw [List.map_map]
      refine List.Nodup.of_map (·.2) ?_
      simpa [List.map_map, comp_def] using List.nodup_range' (s := 0) (n := N.length)
    · have e : y.1 = L.length := by simp only [List.map_map, List.mem_map] at u; obtain ⟨_, -, rfl⟩ := u; rfl
      rcases List.mem_append.1 v with v | v <;> obtain ⟨t, m, rfl⟩ := List.mem_map.1 v
      exacts [(b.own t (List.mem_filter.1 m).1).1.lt.ne e, (b.used t m).1.lt.ne e]
  · rcases List.mem_append.1 m with m | m
    · obtain ⟨u, mu, rfl⟩ := List.mem_map.1 m
      obtain ⟨lt, e⟩ := List.mem_zipIdx' (x := u.1) (i := u.2) mu
      obtain ⟨w, rfl, n, f⟩ := new u.1 (e ▸ List.getElem_mem lt)
      exact ⟨⟨w, by simp, n ▸ lt, f⟩, fun q v => by rw [List.getElem?_eq_none (by simpa using v)]; nofun⟩
    · obtain ⟨m, v⟩ := List.mem_filter.1 m
      exact b.kept _ s y m fun u => r y.1 (b.grants ▸ List.mem_map_of_mem m) v (List.mem_singleton.1 u).symm
  · exact (c y m).elim (b.listed _ s y) fun ⟨data, u⟩ => ⟨data, by simp [u.1], u.2⟩
def Same (d d' : Hosts G) : Prop := d'.grants = d.grants ∧ d'.spent = d.spent ∧ d'.committees = d.committees ∧ d.seen ⊆ d'.seen
theorem Books.same (b : Books k h d L) (u : Same d d') : Books k h d' L := by
  obtain ⟨gs, us, b⟩ := b
  have e := L.append_nil
  exact ⟨gs, us, u.1 ▸ b.grants, u.2.1 ▸ b.spent, b.apart, b.starts, fun x m => e ▸ b.kept [] u.2.2.2 x m nofun, e ▸ b.old [] u.2.2.2,
    fun y m => e ▸ b.listed [] u.2.2.2 y (u.2.2.1 ▸ m)⟩
theorem Books.saw (b : Books k h d L) (l) : Books k h (d.saw l) L := b.same ⟨rfl, rfl, rfl, List.subset_append_right ..⟩
theorem Books.note (b : Books k h d L) (x) (u : Same d d') (r : ∀ hh, x ≠ .inl (.restart hh)) : Books k h d' (L ++ [x]) :=
  b.give x (fun _ => true) [] (by simp [u.1]) u.2.1 u.2.2.2 nofun (fun _ _ _ => r _) fun y m => .inl (u.2.2.1 ▸ m)
theorem Books.spend (b : Books k h d L) {j data g} (m : g ∈ d.grants) (hh : g.host = k.host j) (ap : g.apart) (ft : KeyStart data g.r.name) (hg : d'.grants = d.grants.erase g)
    (sp : d'.spent = (j, g) :: d.spent) (c : d'.committees = d.committees) (s : d.seen ⊆ d'.seen) : Books k h d' (L ++ [.inr (.start j data)]) := by
  obtain ⟨gs, us, b⟩ := b
  obtain ⟨l₁, l₂, -, e₁, e₂⟩ := List.exists_erase_eq m
  obtain ⟨g₁, g', rfl, rfl, e₃⟩ := List.map_eq_append_iff.1 (b.grants.trans e₁)
  obtain ⟨x, g₂, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 e₃
  have mx : x ∈ g₁ ++ x :: g₂ := by simp
  refine ⟨g₁ ++ g₂, ((j, x.1), x.2, L.length) :: us, by rw [hg, e₂, List.map_append], by rw [sp, List.map_cons, b.spent], ?_, ?_,
    fun y u => b.kept _ s y (by simp at u ⊢; tauto) (by simp), fun y u => ?_, fun y u => b.listed _ s y (c ▸ u)⟩
  · refine b.apart.perm ?_
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    exact (List.perm_middle.symm).append_left _
  · refine List.nodup_cons.2 ⟨fun u => ?_, b.starts⟩
    obtain ⟨t, mt, e⟩ := List.mem_map.1 u
    obtain ⟨-, -, -, -, ⟨_, a, -⟩, -⟩ := b.used t mt
    exact (List.getElem?_eq_some_iff.1 a).1.ne e
  · rcases List.mem_cons.1 u with rfl | u
    swap; · exact b.old _ s y u
    exact ⟨(b.own x mx).1.mono _ s, hh, ap, (b.own x mx).1.lt, ⟨data, by simp, ft⟩, fun q v _ => (b.kept [.inr (.start j data)] s x mx (by simp)).2 q v⟩

variable (k o h d₀) in
def Sm (p : D G β) : Prop := ∀ d z, Same d₀ d → Wp k o h p d z fun _ d' _ => Same d₀ d'
theorem Same.saw (u : Same d₀ d) (l) : Same d₀ (d.saw l) := ⟨u.1, u.2.1, u.2.2.1, fun _ m => List.mem_append_right _ (u.2.2.2 m)⟩
theorem sm_bind {α} {p : D G α} {f : α → D G β} (u : Sm k o h d₀ p) (v : ∀ a, Sm k o h d₀ (f a)) : Sm k o h d₀ (p >>= f) := fun d z s =>
  (wp_bind ..).2 fun r d₁ z₁ w => by have := u d z s r d₁ z₁ w; cases r; exacts [this, v _ _ _ this]
theorem sm_get {f : Hosts G → D G β} (v : ∀ s, Same d₀ s → Sm k o h d₀ (f s)) : Sm k o h d₀ (get >>= f) := fun d z s =>
  (wp_bind ..).2 (wp_get.2 (v d s d z s))
theorem sm_pure {a : β} : Sm k o h d₀ (pure a) := fun _ _ s => (wp_pure _).2 s
theorem sm_fail : Sm k o h d₀ (failure : D G β) := fun _ _ s => wp_failure.2 s
theorem sm_pass {x} {f : ByteMove.Reply x → Option β} : Sm k o h d₀ (pass x f) := fun _ _ s => (wp_pass ..).2 fun _ _ _ => s
theorem sm_hashed {w p} : Sm k o h d₀ (hashed w p) := fun _ _ s => (wp_hashed ..).2 (s.saw _)
theorem sm_keyHash {r : Report} : Sm k o h d₀ r.keyHash := fun _ _ s => (wp_keyHash _).2 (s.saw _)
theorem sm_need {c} : Sm k o h d₀ (need c) := fun _ _ s => (wp_need _).2 ⟨fun _ => s, fun _ => s⟩
theorem sm_set {s} (u : Same d₀ s) : Sm k o h d₀ (set s) := fun _ _ _ => (wp_set _).2 u
theorem sm_modify {f} (u : ∀ s, Same d₀ s → Same d₀ (f s)) : Sm k o h d₀ (modify f) := fun _ _ s => (wp_modify _).2 (u _ s)
theorem sm_reply (c a b) : Sm k o h d₀ (act k (.reply c a b)) := by
  simp only [act, respond]
  repeat' first
    | with_reducible exact sm_fail | with_reducible exact sm_pure | with_reducible exact sm_pass | with_reducible exact sm_hashed
    | with_reducible exact sm_keyHash | with_reducible exact sm_need
    | with_reducible refine sm_get fun _ _ => ?_
    | with_reducible refine sm_bind ?_ fun _ => ?_ | split | exact sm_set ‹Same _ _› | exact sm_modify fun _ u => u | dsimp only
theorem sm_stop (c) : Sm k o h d₀ (act k (.abort c)) := by
  simp only [act]
  repeat' first
    | with_reducible exact sm_fail | with_reducible exact sm_pure | with_reducible exact sm_pass | with_reducible exact sm_hashed
    | with_reducible exact sm_keyHash | with_reducible exact sm_need
    | with_reducible refine sm_get fun _ _ => ?_
    | with_reducible refine sm_bind ?_ fun _ => ?_ | split | exact sm_set ‹Same _ _› | exact sm_modify fun _ u => u | dsimp only
theorem sm_wave (c a) : Sm k o h d₀ (act k (.sign c a)) := by
  simp only [act]
  repeat' first
    | with_reducible exact sm_fail | with_reducible exact sm_pure | with_reducible exact sm_pass | with_reducible exact sm_hashed
    | with_reducible exact sm_keyHash | with_reducible exact sm_need
    | with_reducible refine sm_get fun _ _ => ?_
    | with_reducible refine sm_bind ?_ fun _ => ?_ | split | exact sm_set ‹Same _ _› | exact sm_modify fun _ u => u | dsimp only

def after (L : List (Call G)) (x : Call G) (y : Reply x) : List (Call G) := if taken x y then L ++ [x] else L
theorem word_books (b : Books k h d L) (w : OperatorCall G) : Wp k o h (w.answer k) d z fun y d' _ => Books k h d' (after L (.inl w) y) := by
  have same : Same d d := ⟨rfl, rfl, rfl, fun _ => id⟩
  cases w with
  | key hh roster =>
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_get, wp_need, wp_modify]
    exact ⟨fun _ => b.give _ _ [_] rfl rfl (List.subset_append_right ..) (fun _ m => by rw [List.mem_singleton.1 m]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, List.mem_cons_self⟩) (fun _ _ _ => nofun)
      fun _ => .inl, fun _ => b.saw _⟩
  | approve hh x y =>
    simp only [OperatorCall.answer, wp_bind, wp_certified, wp_need, wp_modify]
    exact ⟨fun u => wp_own (fun l => (b.saw _).saw _) fun e l _ _ => b.note _ ((same.saw _).saw _) nofun, fun _ => b.saw _⟩
  | vouch hh r =>
    simp only [OperatorCall.answer, wp_bind, wp_holding, wp_modify]
    exact wp_own (fun l => b.saw _) fun e l _ _ => b.note _ ((same.saw _).saw _) nofun
  | withdraw hh y =>
    simp only [OperatorCall.answer, wp_modify]
    exact b.note _ same nofun
  | reshare hh joins x old new runs =>
    have fin (l : List Bytes) (r : Report) (a : r.name = x.1.name) (n : x.1.name.length = 64) (c : r.committee = hashOf h "cohort" [old])
        (m : cohortIn old ∈ l ∧ cohortIn new ∈ l) (jn : joins → r = x.1) : Books k h { d.saw l with
          grants := .replicate runs ⟨hh, joins, r, hashOf h "cohort" [new], labelOf old ≠ labelOf new⟩ ++ d.grants } (L ++ [.inl (.reshare hh joins x old new runs)]) :=
      b.give _ (fun _ => true) (.replicate runs ⟨hh, joins, r, hashOf h "cohort" [new], labelOf old ≠ labelOf new⟩) (by simp) rfl (List.subset_append_right ..) (fun _ u => by
        rw [List.eq_of_mem_replicate u]
        exact ⟨_, rfl, List.length_replicate, rfl, rfl, a, n, c, rfl, List.mem_append_left _ m.1, List.mem_append_left _ m.2, id, jn⟩) (fun _ _ _ => nofun) fun _ => .inl
    simp only [OperatorCall.answer, wp_bind, wp_hashed, wp_certified, wp_need, saw_saw]
    refine ⟨fun u => ?_, fun _ => b.saw _⟩
    cases joins
    · simp only [Bool.false_eq_true, if_false, wp_bind, wp_map, wp_modify]
      refine wp_own (fun l => ?_) fun e l v _ => ?_ <;> simp only [saw_saw]
      exacts [b.saw _, fin _ _ v.2.2.1 v.2.1.2.1 ((read_some v.1).2.2.trans u.2.1) (by simp [cohortIn]) nofun]
    · have n : x.1.name.length = 64 := (of_decide_eq_true (by simpa using u.1) : Takes' o h x).1.2.1
      simp only [if_true, wp_bind, wp_get, wp_need]
      refine ⟨fun _ => ?_, fun _ => b.saw _⟩
      split
      · simp only [wp_bind, wp_keyHash, wp_need, wp_pure, wp_modify, saw_saw]
        exact ⟨fun _ => fin _ _ rfl n u.2.1 (by simp [cohortIn]) fun _ => rfl, fun _ => b.saw _⟩
      · simp only [wp_bind, wp_pure, wp_modify]
        exact fin _ _ rfl n u.2.1 (by simp [cohortIn]) fun _ => rfl
  | restart hh =>
    simp only [OperatorCall.answer, wp_modify]
    exact b.give _ _ [] rfl rfl (fun _ => id) nofun
      (fun g _ u e => by cases e; simp at u) fun _ => .inl
theorem roster_books (b : Books k h d L) (ρ data) :
    Wp k o h (act k (.committee ρ data)) d z fun y d' _ => Books k h d' (after L (.inr (.committee ρ data)) y) := by
  simp only [act, wp_bind, wp_pass, wp_hashed, wp_modify, wp_pure, id]
  rintro (_ | y) z' -
  · exact b
  exact b.give _ (fun _ => true) [] (by simp [Hosts.saw]) rfl (List.subset_append_right ..) nofun (fun _ _ _ => nofun) fun y m =>
    (List.mem_cons.1 m).symm.imp_right fun e => ⟨data, by rw [e], by rw [e], List.mem_cons_self⟩
theorem start_books (b : Books k h d L) (j data) :
    Wp k o h (act k (.start j data)) d z fun y d' _ => Books k h d' (after L (.inr (.start j data)) y) := by
  simp only [act, starting, wp_bind, wp_get]
  split
  swap; · exact wp_failure.2 b
  rename_i v kind K roster seats name more e
  simp only [wp_bind, wp_need]
  refine ⟨fun gr => ?_, fun _ => b⟩
  split
  swap; · exact wp_failure.2 b
  rename_i r er
  generalize (if kind = 3 then more.headD [] else roster) = new at *
  generalize decide (¬ (kind = 2 ∨ kind = 4) ∧ (G.committee j, new) ∈ d.committees) = joins at *
  generalize eg : (if kind = 2 ∨ kind = 4 then none else d.grants.find? _) = g at *
  have fin (l : List Bytes) (T) : Books k h { d.saw l with
      grants := g.elim d.grants d.grants.erase, spent := g.toList.map (j, ·) ++ d.spent, traces := T } (L ++ [.inr (.start j data)]) := by
    cases g with
    | none => exact b.note _ ⟨rfl, rfl, rfl, List.subset_append_right ..⟩ nofun
    | some x =>
      split_ifs at eg with k2
      obtain ⟨_, ⟨⟩, ap⟩ := gr.resolve_left k2
      have p := List.find?_some eg
      simp only [decide_eq_true_eq] at p
      exact b.spend (List.mem_of_find?_eq_some eg) p.1 ap ⟨v, kind, K, roster, seats, more, p.2.2.1 ▸ e, k2⟩ rfl rfl rfl (List.subset_append_right ..)
  simp only [wp_ite, wp_bind, wp_keyHash, wp_need, wp_pass, wp_modify, wp_pure, id]
  refine ⟨fun _ => ⟨fun _ y _ _ => ?_, fun _ => b.saw _⟩, fun _ y _ _ => ?_⟩ <;> cases y
  exacts [b.saw _, fin _ _, b, fin [] _]
theorem takes_books {x z y z'} (t : Takes k o h x z y z') (b : Books k h z.1 L) : Books k h z'.1 (after L x y) := by
  have same : Same z.1 z.1 := ⟨rfl, rfl, rfl, fun _ => id⟩
  have pass {x : ByteMove G} {y : x.Reply} (t : Path (Makes k o h) ((·, z.1) <$> call x) z.2 (y, z'.1) z'.2) : Books k h z'.1 L := by
    obtain ⟨_, _, -, e, -⟩ := t; rw [(Prod.mk.inj e).2]; exact b
  rcases x with x | x
  · exact word_books b x _ _ _ t
  cases x with
  | committee => exact roster_books b _ _ _ _ _ t
  | start => exact start_books b _ _ _ _ _ t
  | reply => exact b.same (sm_reply _ _ _ _ _ same _ _ _ t)
  | abort => exact b.same (sm_stop _ _ _ same _ _ _ t)
  | sign => exact b.same (sm_wave _ _ _ _ same _ _ _ t)
  | _ => exact pass t
theorem path_books {p : Prog (Call G) Reply Unit} {z L' z'} (u : Path (Takes k o h) (noted p L) z L' z') (b : Books k h z.1 L) : Books k h z'.1 L' := by
  induction p generalizing z L with
  | ret a => rw [u.1, u.2]; exact b
  | draw q f ih => obtain ⟨a, u⟩ := u; exact ih a u b
  | ask x f ih => obtain ⟨y, z₁, t, u⟩ := u; exact ih y u (takes_books t b)
theorem own_units (n : ¬ Clash h d.seen) {s : State G} (len : ∀ e ∈ d.disk, e.2.name.length = 64) (b : Books k h d L) (u : OwnApprovals d s) :
    OwnUnits k L d s := by
  obtain ⟨gs, us, b⟩ := b; obtain ⟨entry, name, u⟩ := u
  have get {i : ℕ} {y : Party G × Grant G} (a : d.spent.reverse[i]? = some y) : ∃ x, us.reverse[i]? = some x ∧ x.1 = y := by
    rw [← b.spent, ← List.map_reverse, List.getElem?_map] at a; exact Option.map_eq_some_iff.1 a
  have roster {ρ y data} (m : (ρ, y) ∈ d.committees) (e : y = hashOf h "cohort" [data]) (sn : cohortIn data ∈ d.seen) : .inr (.committee ρ data) ∈ L := by
    obtain ⟨data', a, c, sn'⟩ := b.rosters _ m
    rwa [encode_one (encode_head label_short label_short (same_input n sn sn' (e.symm.trans c))).2]
  refine ⟨fun x j => (us.reverse[entry x j]?).elim 0 (·.2.1), fun x j => (us.reverse[entry x j]?).elim 0 (·.2.2), name, fun a ma => ?_⟩
  intro x j hj
  obtain ⟨⟨g, a₁, a₂, a₃⟩, inj⟩ := u a ma j hj
  obtain ⟨⟨_, un, p⟩, e, rfl⟩ := get a₁
  obtain ⟨⟨w, c₁, c₂, c₃⟩, c₄, c₅, c₆, c₇, c₈⟩ := b.used _ (List.mem_reverse.1 (List.mem_of_getElem? e))
  dsimp only [x] at *
  refine ⟨?_, fun a' ma' i hi v => ?_⟩
  · rw [e]
    refine ⟨⟨w, c₁, c₂, ?_⟩, c₆, a₂ ▸ c₇, c₄ ▸ c₈⟩
    generalize (session a).1 = t at a₃
    cases t with
    | keygen ρ =>
      cases w <;> first | exact c₃.elim | skip
      · exact ⟨c₃.1.symm.trans c₄, roster a₃.2 c₃.2.2.1 c₃.2.2.2, a₂.symm.trans a₃.1⟩
      · have := c₃.2.2.2.1; rw [← c₃.2.2.1, a₃.1] at this; cases this
    | batch => exact a₃.elim
    | reshare S key ρ =>
      cases w <;> first | exact c₃.elim | skip
      · obtain ⟨y, my, v, -⟩ := a₃.1; have := len y my; rw [v, c₃.2.1] at this; cases this
      · obtain ⟨f₁, f₂, f₃, -, f₅, f₆, f₇, f₈, f₉, fj⟩ := c₃
        exact ⟨f₁.symm.trans c₄, f₂ ▸ a₃.2.1, f₃.symm.trans a₂, a₂ ▸ a₃.1, roster a₃.2.2.2.1 f₅ f₇, roster a₃.2.2.1 f₆ f₈, f₉ c₅, fun jn => fj jn ▸ a₃.2.2.2.2⟩
  · obtain ⟨⟨g', b₁, -⟩, -⟩ := u a' ma' i hi
    obtain ⟨y, e', e₂⟩ := get b₁
    rw [e, e'] at v
    have one {γ : Type} (f : (Party G × Grant G) × (ℕ × ℕ) × ℕ → γ) (nd : (us.map f).Nodup) (v : f y = f ((j, g), un, p)) :
        entry (session a') i = entry (session a) j := by
      obtain ⟨l₁, r₁⟩ := List.getElem?_eq_some_iff.1 e'; obtain ⟨l₂, r₂⟩ := List.getElem?_eq_some_iff.1 e
      have nd' : (us.reverse.map f).Nodup := by rw [List.map_reverse]; exact List.nodup_reverse.2 nd
      exact (List.Nodup.getElem_inj_iff nd' (hi := by simpa using l₁) (hj := by simpa using l₂)).1 (by rw [List.getElem_map, List.getElem_map, r₁, r₂]; exact v)
    have ee := v.elim (one (·.2.1) b.apart.of_append_right) (one (·.2.2) b.starts)
    rw [ee, a₁] at b₁
    obtain rfl : j = i := (Prod.mk.inj (Option.some.inj b₁)).1
    exact ⟨inj a' ma' hi ee, rfl⟩
theorem given : Given := fun G k ok => rare_noted k ok (fun _ _ _ => rfl) fun A o h pk L z u r z' p => by
  have re := Join.reach_path (.first pk) u
  have b := path_books u ⟨[], [], rfl, rfl, .nil, .nil, nofun, nofun, nofun⟩
  have e : z'.1 = z.1 := (Prod.mk.inj p.1).2
  have e' : z'.2 = z.2 := p.2
  intro _ t
  refine .inl (by_contra fun n => event_true t ?_)
  have own : Ends k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => ¬ OwnApprovals o.2.2 s) False :=
    ends_sharp ok fun _ _ _ _ _ w L => (wp_pure _).2 ⟨rfl, [], rfl, fun n g _ m t => (event_true t (own_approvals w L n g m)).elim⟩
  have nm : Ends k (fun _ : Unit => pure (true, .shareModQ 0 0)) (event fun o s => ¬ TrueNames o.2.2 s) False :=
    ends_sharp ok fun _ _ _ _ _ w _ => (wp_pure _).2 ⟨rfl, [], rfl, fun _ g _ m t => (event_true t (true_names ok.1 w g m)).elim⟩
  show TrueNames z'.1 z'.2.2.2 ∧ OwnUnits k L z'.1 z'.2.2.2
  rw [e] at n ⊢; rw [e']
  refine ⟨by_contra fun c => (nm o h z re () _ z ⟨rfl, rfl⟩ (by simp [event, fixed, c])).elim n (·.1),
    own_units n (fun x m => ?_) b (by_contra fun c => ?_)⟩
  · obtain ⟨_, -, r⟩ := (((reached (wired cored) ok re).2 n).filed x m).name; exact r.length
  · exact (own o h z re () _ z ⟨rfl, rfl⟩ (by simp [event, fixed, c])).elim n (·.1)
theorem card_units (f : Call G → ℕ) (L : List (Call G)) :
    #((range L.length).sigma fun i => range (L[i]?.elim 0 f)) = (L.map f).sum := by
  rw [card_sigma]; simp only [card_range]
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L x ih =>
    rw [List.length_append, List.length_singleton, sum_range_succ, List.map_append, List.sum_append, ← ih]
    simp only [List.getElem?_concat_length, Option.elim_some, List.map_singleton, List.sum_singleton]
    exact congrArg (· + _) (sum_congr rfl fun i m => by rw [List.getElem?_append_left (mem_range.1 m)])
theorem givenCounts : GivenCounts := fun G k L d s hh ⟨unit, _, _, u⟩ => by
  rw [approvedAt, ← card_units]
  refine card_le_card_of_injOn (fun x => ⟨(unit x.1 x.2).1, (unit x.1 x.2).2⟩) (fun x m => ?_) fun x m y m' e => ?_
  all_goals simp only [coe_filter, mem_product, List.mem_toFinset, List.mem_map, Set.mem_setOf_eq, mem_univ, and_true] at m
  · obtain ⟨⟨a, ma, ea⟩, hj, hk⟩ := m
    obtain ⟨⟨w, a₁, a₂, a₃⟩, -⟩ := (u a ma x.2 (by rwa [ea])).1
    rw [ea] at a₁ a₂
    simp only [coe_sigma, Set.mem_sigma_iff, coe_range, Set.mem_Iio, a₁, Option.elim_some]
    refine ⟨(List.getElem?_eq_some_iff.1 a₁).1, ?_⟩
    generalize (session a).1 = t at a₃
    cases w <;> cases t <;> first | exact a₃.elim | (dsimp only; rw [if_pos (a₃.1.trans hk)]; exact a₂)
  · simp only [coe_filter, mem_product, List.mem_toFinset, List.mem_map, Set.mem_setOf_eq, mem_univ, and_true] at m'
    obtain ⟨⟨a, ma, ea⟩, hj, -⟩ := m; obtain ⟨⟨b, mb, eb⟩, hb, -⟩ := m'
    obtain ⟨e₁, e₂⟩ := Sigma.mk.inj e
    have := (u b mb y.2 (by rwa [eb])).2 a ma x.2 (by rwa [ea]) (.inl (by rw [ea, eb]; exact Prod.ext e₁ (eq_of_heq e₂)))
    exact Prod.ext (ea.symm.trans (this.1.trans eb)) this.2
theorem fires : Fires := fun G k L d s a ma j hj => by
  refine ⟨fun b mb hb ne one u => ne ?_, fun r ⟨unit, start, _, u⟩ => ?_⟩
  · have mem {c} (mc : c ∈ s.runs) (hc : j ∈ keying c.transcript.task) :
        (session c, j) ∈ ({x ∈ (s.runs.map session).toFinset ×ˢ univ | x.2 ∈ keying x.1.1 ∧ k.host x.2 = k.host j} : Finset _) :=
      mem_filter.2 ⟨mem_product.2 ⟨List.mem_toFinset.2 (List.mem_map_of_mem mc), mem_univ _⟩, hc, rfl⟩
    exact congrArg Prod.fst (card_le_one.1 ((givenCounts G k L d s _ u).trans one) _ (mem mb hb) _ (mem ma hj))
  · obtain ⟨⟨w, a₁, a₂, -⟩, a₃, ⟨data, a₄, -⟩, a₅⟩ := (u a ma j hj).1
    have v := r _ w a₁ (by omega)
    refine a₅ _ (Nat.lt_succ_self _) (lt_of_le_of_ne a₃ fun e => ?_) v
    rw [show _ + 1 = _ from e, a₄] at v; cases v
theorem reads : Reads := fun G k L d s => by
  refine ⟨fun j h joins f old new runs name S key ρ e g => ?_, fun _ _ _ _ _ e g => e g.2.2, fun data name v kind K c l n more e b ⟨_, _, _, _, _, _, e', nb⟩ => ?_⟩
  · obtain ⟨-, g₂, g₃, -, -, -, g₇, g₈⟩ := g
    rcases e with ⟨j, e | e⟩ | e | e | e
    exacts [e (g₈ j).1, e (g₈ j).2, iff_not_self (e.symm.trans g₂), e g₃, g₇ e]
  · rw [e] at e'; simp only [Option.some.injEq, List.cons.injEq] at e'
    exact nb (e'.2.1.1 ▸ b)
end MoulinHelped.Approvals.Exact
