import Resets.Proof.Middle
/-! # The bound for the keyed form -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold Finset Keyed
open scoped ENNReal
set_option linter.unusedSectionVars false
variable {τ : Types} {O α β σ : Type} {RO : O → Type} {P : Sessions τ O RO} {U : Headers τ} {K T : Type}
  [Fintype τ.Id] [Fintype K] [Inhabited K] [Fintype T] [Nonempty T] (C : Finset τ.Id)

theorem upd_irrel {A : Type} {B : A → Type} (d d' : DecidableEq A) (f : (a : A) → B a) (a : A) (v : B a) :
    @update A B d f a v = @update A B d' f a v := by rw [Subsingleton.elim d d']
theorem rd_none {z} {t : Table K (P.Node U) (P.Val T)} (e : t z = none) :
    rd (P.val T) z t = (P.val T z.1).map fun v => (v, update t z (some v)) :=
  (ro_none _ e).trans (congrArg (PMF.map · _) (funext fun _ => congrArg _ (upd_irrel ..)))
theorem rd_pair {z} {t t' : Table K (P.Node U) (P.Val T)} (e : t z = t' z) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = update t z (some r.1) ∧ r'.2 = update t' z (some r.1)) 1 0
      (rd (P.val T) z t) (rd (P.val T) z t') := by
  rcases c : t' z with _ | v
  · rw [rd_none (e.trans c), rd_none c]; exact coupled_maps _ _ _ fun _ _ => ⟨rfl, rfl, rfl⟩
  · rw [rd, rd, ro_some _ (e.trans c), ro_some _ c]
    exact Coupled.pure ⟨rfl, by rw [← e.trans c, update_eq_self], by rw [← c, update_eq_self]⟩
theorem law_look {Q σ' : Type} {R : Q → Type} (H : (x : Q) → σ' → PMF (R x × σ')) (b : Tags P U K T) (z) (u : σ') :
    lawWith H (b.look z) u = (rd (P.val T) z b.table).map fun r => ((r.1, { b with table := r.2 }), u) := by
  rcases c : b.table z with _ | v
  · simp only [Tags.look, c, rd_none c, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [Tags.look, c, rd, ro_some _ c, lawWith_pure, PMF.pure_map]

structure Joined (u : (Log (P.keyed U K T) × (τ.Id → P.Core U)) × Table K (P.Node U) (P.Val T) × σ)
    (v : Tags P U K T × Config (P.guarded U) × σ) : Prop where
  env : v.2.2 = u.2.2
  pub : v.2.1.log.pub = u.1.1.pub
  cor : ∀ i, u.1.1.Corrupt i ↔ i ∈ C
  cor' : ∀ i, v.2.1.log.Corrupt i ↔ i ∈ C
  core : ∀ i ∉ C, u.1.2 i = ⟨(v.2.1.state i).store, (v.2.1.state i).desk, (v.2.1.state i).mem,
    {n | (i, n) ∈ v.1.posted}, v.1.heard i⟩ ∧ v.1.desk i = (v.2.1.state i).desk
  coins : ∀ i ∉ C, ∀ n, u.2.1 ((i, none), none, n) = (v.2.1.state i).table n
  table : ∀ z, z.1.2 ≠ none ∨ z.2.1 ≠ none → u.2.1 z = v.1.table z
  begun : ∀ i r, (i, r) ∈ v.1.begun ↔ ∃ t, u.1.1.Started i r t
  posted : v.1.posted ⊆ v.2.1.shared
  heard : ∀ i, v.1.heard i ⊆ v.2.1.shared
  given : ∀ j i n, v.1.table ((j, some i), none, n) ≠ none → (j, n) ∈ v.2.1.shared
  sub : ∀ e ∈ v.2.1.log.events, e ∈ (untagged u.1.1).events
  sup : ∀ i r x o n, .step i r x o n ∈ u.1.1.events → x.isLeft ∨ n ≠ [] →
    ∃ x' o', .step i r x' o' n ∈ v.2.1.log.events ∧ ∀ t, x = .inl t → x' = .inl t

theorem mem_untagged {w : Log (P.keyed U K T)} {i r x o n} (a : .step i r x o n ∈ (untagged w).events) :
    .step i r (x.map id .inl) (.inl o) n ∈ w.events := by
  obtain ⟨e, h1, h2⟩ := List.mem_filterMap.1 a
  split at h2 <;> cases h2 <;> exact h1
theorem untagged_add (w : Log (P.keyed U K T)) (e) : ∀ y ∈ (untagged w).events, y ∈ (untagged (w.add e)).events :=
  fun _ hy => let ⟨a, h1, h2⟩ := List.mem_filterMap.1 hy; List.mem_filterMap.2 ⟨a, List.mem_cons_of_mem _ h1, h2⟩

namespace Joined
variable {C} {w : Log (P.keyed U K T)} {c : τ.Id → P.Core U} {t : Table K (P.Node U) (P.Val T)} {e e₀ : σ}
  {b : Tags P U K T} {g : Config (P.guarded U)} (J : Joined C ((w, c), t, e) (b, g, e₀))
include J
theorem started {i r y} : g.log.Started i r y ↔ w.Started i r y :=
  ⟨fun ⟨_, _, a⟩ => ⟨_, _, mem_untagged (J.sub _ a)⟩, fun ⟨_, n, a⟩ =>
    let ⟨_, o', a1, a2⟩ := J.sup _ _ _ _ _ a (.inl rfl); ⟨o', n, a2 y rfl ▸ a1⟩⟩
theorem noted {i r y} : g.log.Noted i r y ↔ w.Noted i r y :=
  ⟨fun ⟨_, _, n, a, hy⟩ => ⟨_, _, n, mem_untagged (J.sub _ a), hy⟩, fun ⟨_, _, n, a, hy⟩ =>
    let ⟨x', o', a1, _⟩ := J.sup _ _ _ _ _ a (.inr (List.ne_nil_of_mem hy)); ⟨x', o', n, a1, hy⟩⟩
theorem logs : Match w g.log where
  card i := by rw [show g.log.pub = w.pub from J.pub]
  given k x := by rw [show g.log.pub = w.pub from J.pub]; exact x
  echo := rfl
  corrupt i := (J.cor' i).trans (J.cor i).symm
  started i r y a := ⟨r, J.started.1 a⟩
  both i y z := by simp only [J.started, J.noted]
  noted i y := by simp only [J.noted]
/-- A step that the game with ideal echoes does not see. -/
theorem aside {i run x o} {t' : Table K (P.Node U) (P.Val T)} {tb hd z} (hi : i ∉ C) (hz : g.shared ⊆ z) (h1 : hd ⊆ z)
    (h2 : ∀ j ∉ C, ∀ n, t' ((j, none), none, n) = t ((j, none), none, n))
    (h3 : ∀ y, y.1.2 ≠ none ∨ y.2.1 ≠ none → t' y = tb y) (h4 : ∀ j k n, tb ((j, some k), none, n) ≠ none → (j, n) ∈ z) :
    Joined C ((w.add (.step i run (.inr x) o []), update c i { c i with heard := hd }), t', e)
      ({ b with heard := update b.heard i hd, table := tb }, { g with shared := z }, e₀) where
  env := J.env
  pub := J.pub
  cor j := (corrupt_add ..).trans (J.cor j)
  cor' := J.cor'
  core j hj := by
    refine ⟨?_, (J.core j hj).2⟩
    by_cases d : j = i
    · subst d; simp only [update_self]; rw [show c j = _ from (J.core j hj).1]
    · simp only [update_of_ne d]; exact (J.core j hj).1
  coins j hj n := (h2 j hj n).trans (J.coins j hj n)
  table := h3
  begun j r := (J.begun j r).trans (by simp [Log.Started, Log.add])
  posted := J.posted.trans hz
  heard j := by
    by_cases d : j = i
    · subst d; simp only [update_self]; exact h1
    · simp only [update_of_ne d]; exact (J.heard j).trans hz
  given := h4
  sub y hy := untagged_add _ _ y (J.sub y hy)
  sup j r x' o' n a k := by
    rcases List.mem_cons.1 a with a | a
    · cases a; simp at k
    · exact J.sup j r x' o' n a k
/-- A step that both games take. -/
theorem along {i run} {y : Command τ ⊕ P.Order U} {a ns} {s : P.Machine U} {t' : Table K (P.Node U) (P.Val T)} {ps z} {e' : σ}
    (hi : i ∉ C) (hz : g.shared ⊆ z) (h1 : ps ⊆ z) (h1' : ∀ j ≠ i, ∀ n, (j, n) ∈ ps ↔ (j, n) ∈ b.posted)
    (h2 : ∀ n, t' ((i, none), none, n) = s.table n) (h3 : ∀ y, y.1 ≠ (i, none) ∨ y.2.1 ≠ none → t' y = t y) :
    Joined C ((w.add (.step i run (y.map id .inl) (.inl a) ns),
        update c i ⟨s.store, s.desk, s.mem, {n | (i, n) ∈ ps}, b.heard i⟩), t', e')
      (⟨update b.desk i s.desk, if y.isLeft then (i, run) :: b.begun else b.begun, ps, b.heard, b.table⟩,
        ⟨g.log.add (.step i run y a ns), update g.state i s, z⟩, e') where
  env := rfl
  pub := J.pub
  cor j := (corrupt_add ..).trans (J.cor j)
  cor' j := (corrupt_add ..).trans (J.cor' j)
  core j hj := by
    by_cases d : j = i
    · subst d; simp only [update_self, and_self]
    · simp only [update_of_ne d, h1' j d]; exact J.core j hj
  coins j hj n := by
    by_cases d : j = i
    · subst d; simp only [update_self]; exact h2 n
    · simp only [update_of_ne d]; exact (h3 _ (.inl fun y => d (Prod.mk.inj y).1)).trans (J.coins j hj n)
  table y k := (h3 y (k.imp_left fun k d => k (by rw [d]))).trans (J.table y k)
  begun j r := by
    have := J.begun j r
    rcases y with y | y <;> simp [Log.Started, Log.add, exists_or] at this ⊢ <;> simp [this]
  posted := h1
  heard j := (J.heard j).trans hz
  given j k n y := hz (J.given j k n y)
  sub x hx := by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_filterMap.2 ⟨_, List.mem_cons_self, by cases y <;> rfl⟩
    · exact untagged_add _ _ x (J.sub x hx)
  sup j r x' o' n h k := by
    rcases List.mem_cons.1 h with h | h
    · cases h; exact ⟨y, a, List.mem_cons_self, fun t e => by cases y <;> cases e; rfl⟩
    · obtain ⟨x'', o'', a1, a2⟩ := J.sup j r x' o' n h k
      exact ⟨x'', o'', List.mem_cons_of_mem _ a1, a2⟩
end Joined

variable (key : Slot τ → K) (f : Committee τ → ℕ) {h : (x : O) → σ → PMF (RO x × σ)}
theorem via_onOracles (i) (p : Prog O RO α) :
    (onOracles (Ask := P.Use U T) (Ans := Sessions.Use.Ans) p).via (use C key i) = lifted C p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask _) (funext ih)

theorem ideal_agree (x : Move (P.keyed U K T)) (u) (v) (J : Joined C u v) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Joined C r.2 r'.2) 1 0
      (under (host h (fun _ => none) true) (mid C key) x u)
      (under (under h (Model.static f : Model (P.guarded U)).answer) (tagger C key) x v) := by
  obtain ⟨⟨w, c⟩, t, e⟩ := u
  obtain ⟨b, g, e₀⟩ := v
  obtain rfl : e₀ = e := J.env
  rcases x with (o | ⟨⟨sl, k⟩, n⟩) | ⟨i, run, x⟩ | i | ⟨_, x⟩
  · simp only [under, mid, tagger, Model.answer, lawWith_map, Mid.call, lawWith_call, PMF.map_comp, host]
    exact coupled_maps _ _ _ fun _ _ => ⟨rfl, { J with env := rfl }⟩
  · simp only [under, mid, tagger, law_look, lawWith_map, Mid.call, lawWith_call, PMF.map_comp, host]
    refine Coupled.map ((rd_pair (J.table (sl, some k, n) (.inr (by simp)))).mono (fun r r' ⟨y1, y2, y3⟩ => ?_) le_rfl le_rfl)
    refine ⟨y1, { J with coins := fun j hj m => ?_, table := fun z hz => ?_, given := fun j i m y => ?_ }⟩
    · exact (congrFun y2 _).trans ((update_of_ne (by simp) ..).trans (J.coins j hj m))
    · change r.2 z = r'.2 z
      rw [y2, y3]; by_cases d : z = (sl, some k, n)
      · subst d; simp
      · rw [update_of_ne d, update_of_ne d]; exact J.table z hz
    · exact J.given j i m fun a => y ((congrFun y3 _).trans ((update_of_ne (by simp) ..).trans a))
  rotate_left
  · rw [under_ret (a := (none, w, c)) rfl, under_ret (a := (none, b)) rfl]; exact Coupled.pure ⟨rfl, J⟩
  · exact x.elim
  have iff : (i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun) ↔ ¬ (¬ w.Corrupt i ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)) := by
    rw [show w.Corrupt i ↔ _ from J.cor i, show (i, run) ∈ b.begun ↔ _ from J.begun i run]
    by_cases a : i ∈ C <;> simp [a]
  by_cases d : i ∈ C ∨ x.isLeft ∧ (i, run) ∈ b.begun
  · rw [under_ret (a := (none, w, c)) (by simp only [mid]; rw [if_neg (iff.1 d)]; rfl),
      under_ret (a := (none, b)) (by simp only [tagger]; rw [if_pos d]; rfl)]
    exact Coupled.pure ⟨rfl, J⟩
  have hi : i ∉ C := fun a => d (.inl a)
  have d' := not_not.1 (mt iff.2 d)
  obtain ⟨hc, hd⟩ : c i = ⟨(g.state i).store, (g.state i).desk, (g.state i).mem, {n | (i, n) ∈ b.posted}, b.heard i⟩ ∧
    b.desk i = (g.state i).desk := J.core i hi
  have left : under (host h (fun _ => none) true) (mid C key) (.step i run x) ((w, c), t, e₀) =
      (lawWith (host h (fun _ => none) true) (((c i).act i run x).via (use C key i)) (t, e₀)).map fun r =>
        (some r.1.1, (w.add (.step i run x r.1.1.1 r.1.1.2), update c i r.1.2), r.2) := by
    simp only [under, mid]; rw [if_pos d', lawWith_map, PMF.map_comp]; rfl
  rw [left]
  have idle : ∀ {y}, x = .inr y → Joined C ((w.add (.step i run x (.inl .refused) []), update c i (c i)), t, e₀) (b, g, e₀) := by
    rintro y rfl
    have := J.aside (run := run) (x := y) (o := .inl .refused) (t' := t) (tb := b.table) (hd := b.heard i) hi subset_rfl
      (J.heard i) (fun _ _ _ => rfl) J.table J.given
    rw [update_eq_self] at this
    convert this using 3
    rw [hc]
  -- the orders of the desk
  have desk : ∀ y : Command τ ⊕ P.Order U, x = y.map id .inl → ∀ {d₁ a deed},
      (g.state i).desk.take i run y = (d₁, a, deed) → ∀ (m : ℕ → P.Mem) ps z,
      (c i).act i run x = .ret ((.inl a, []), ⟨(g.state i).store, d₁, m, {n | (i, n) ∈ ps}, b.heard i⟩) →
      (∀ k, ((P.guarded U).step i run y k (g.state i)).serve ((P.guarded U).link g.log.Corrupt i) g.shared =
        .ret (((a, []), ⟨(g.state i).store, d₁, m, (g.state i).table⟩), z)) →
      tagger C key (.step i run x) b = (fun r => (r.map fun a => (.inl a.1, a.2), ⟨update b.desk i d₁,
        if y.isLeft then (i, run) :: b.begun else b.begun, ps, b.heard, b.table⟩)) <$>
        call (R := Move.Reply) (Move.step (S := P.guarded U) i run y) →
      g.shared ⊆ z → ps ⊆ z → (∀ j ≠ i, ∀ n, (j, n) ∈ ps ↔ (j, n) ∈ b.posted) →
      Coupled (fun r r' => r.1 = r'.1 ∧ Joined C r.2 r'.2) 1 0
        ((lawWith (host h (fun _ => none) true) (((c i).act i run x).via (use C key i)) (t, e₀)).map fun r =>
          ((some r.1.1 : (Move.step (S := P.keyed U K T) i run x).Reply),
            (w.add (.step i run x r.1.1.1 r.1.1.2), update c i r.1.2), r.2))
        (under (under h (Model.static f : Model (P.guarded U)).answer) (tagger C key) (.step i run x) (b, g, e₀)) := by
    rintro y rfl d₁ a deed - m ps z e1 e2 e3 h1 h2 h3
    have go := answer_step f (g := g) (i := i) (run := run) (x := y) ⟨fun a => hi ((J.cor' i).1 a),
      fun l t a => d'.2 (by cases y <;> exact l) t (J.started.1 a)⟩
    replace go := go.trans (congrArg _ (funext fun k => congrArg (Prog.bind · _) (e2 k)))
    rw [e1, under, e3, lawWith_map, lawWith_call, under_draw go]
    simp only [Prog.via, lawWith, PMF.pure_map]
    exact Coupled.pure ⟨rfl, J.along (s := ⟨(g.state i).store, d₁, m, (g.state i).table⟩) hi h1 h2 h3 (J.coins i hi)
      fun _ _ => rfl⟩
  have orders : ∀ y : Command τ ⊕ P.Order U, x = y.map id .inl → Coupled (fun r r' => r.1 = r'.1 ∧ Joined C r.2 r'.2) 1 0
      ((lawWith (host h (fun _ => none) true) (((c i).act i run x).via (use C key i)) (t, e₀)).map fun r =>
        ((some r.1.1 : (Move.step (S := P.keyed U K T) i run x).Reply),
          (w.add (.step i run x r.1.1.1 r.1.1.2), update c i r.1.2), r.2))
      (under (under h (Model.static f : Model (P.guarded U)).answer) (tagger C key) (.step i run x) (b, g, e₀)) := by
    intro y hy
    rcases take_cases i run (g.state i).desk y with ⟨t₁, rfl, k⟩ | ⟨o, rfl, k | ⟨p, H, -, k⟩ | ⟨p, p', v, -, -, k⟩ |
      ⟨p, H, past, X, -, -, k⟩ | ⟨p, H, past, X, rfl, -, rfl, k⟩⟩ <;> subst hy
    · exact desk _ rfl k (g.state i).mem b.posted g.shared (by rw [hc]; rfl) (fun _ => rfl)
        (by simp only [tagger]; rw [if_neg d, hd]; rfl) subset_rfl J.posted fun _ _ _ => .rfl
    · exact desk _ rfl k (g.state i).mem b.posted g.shared (by rw [hc]; simp only [Sum.map_inr, Sessions.Core.act, k]; rfl)
        (fun _ => by simp only [k]; rfl) (by simp only [tagger]; rw [if_neg d, hd]; simp only [Sum.map_inr, k]; rfl)
        subset_rfl J.posted fun _ _ _ => .rfl
    · exact desk _ rfl k _ b.posted g.shared (by rw [hc]; simp only [Sum.map_inr, Sessions.Core.act, k]; rfl)
        (fun _ => by simp only [k]; rfl) (by simp only [tagger]; rw [if_neg d, hd]; simp only [Sum.map_inr, k]; rfl)
        subset_rfl J.posted fun _ _ _ => .rfl
    · exact desk _ rfl k _ b.posted g.shared (by rw [hc]; simp only [Sum.map_inr, Sessions.Core.act, k]; rfl)
        (fun _ => by simp only [k]; rfl) (by simp only [tagger]; rw [if_neg d, hd]; simp only [Sum.map_inr, k]; rfl)
        subset_rfl J.posted fun _ _ _ => .rfl
    · refine desk _ rfl k (g.state i).mem (insert (i, H, X :: past) b.posted) (insert (i, H, X :: past) g.shared) ?_
        (fun _ => by simp only [k]; rfl) (by simp only [tagger]; rw [if_neg d, hd]; simp only [Sum.map_inr, k]; rfl)
        (Set.subset_insert _ _) (Set.insert_subset_insert J.posted) fun j a n => by simp [a]
      rw [hc]; simp only [Sum.map_inr, Sessions.Core.act, k]
      have : {n | (i, n) ∈ insert (i, H, X :: past) b.posted} = insert (H, X :: past) {n | (i, n) ∈ b.posted} := by
        ext n; simp
      rw [this]; rfl
    by_cases q : U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ b.heard i}
    swap
    · rw [under_ret (a := (some (.inl .refused, []), b))
        (by simp only [tagger]; rw [if_neg d, hd]; simp only [Sum.map_inr, k]; rw [if_neg q]; rfl),
        show (c i).act i (X i).1 (Sum.map id .inl (.inr (.go p))) = .ret ((.inl .refused, []), c i) by
          rw [hc]; simp only [Sum.map_inr, Sessions.Core.act, k]; rw [if_neg q]; rfl]
      simp only [Prog.via, lawWith, PMF.pure_map]
      exact Coupled.pure ⟨rfl, idle rfl⟩
    have q' : U.quorum H ≤ #{j ∈ U.signers H | (j, H, X :: past) ∈ g.shared} := q.trans (card_le_card fun j hj => by
      rw [mem_filter] at hj ⊢; exact ⟨hj.1, J.heard i hj.2⟩)
    have go := answer_go f (g := g) (i := i) ⟨fun a => hi ((J.cor' i).1 a), fun l => by cases l⟩ k q'
    have hid : Hid C (i, none) := ⟨hi, fun _ a => by cases a⟩
    have e1 : ((c i).act i (X i).1 (Sum.map id .inl (.inr (.go p)))).via (use (T := T) C key i) =
        (Mid.call C (.inr (.priv (i, none) hid (H, X :: past)))).bind fun k =>
          (lifted C (P.next i (g.state i).store ((g.state i).mem p) (U.number H) (X i) k)).bind fun r => .ret ((.inl (.ran H r.1.1), r.1.2),
            ⟨(g.state i).store, { (g.state i).desk with procs := update (g.state i).desk.procs p (some ⟨H, X :: past, none⟩) },
              update (g.state i).mem p r.2, {n | (i, n) ∈ b.posted}, b.heard i⟩) := by
      rw [hc]; simp only [Sum.map_inr, Sessions.Core.act, k]; rw [if_pos q]
      simp only [via_bind, via_onOracles, via_call, use, read, dif_pos hid]; rfl
    have e3 : tagger C key (.step i (X i).1 (Sum.map id .inl (.inr (.go p)))) b = (fun r => (r.map fun a => (.inl a.1, a.2),
        ⟨update b.desk i { (g.state i).desk with procs := update (g.state i).desk.procs p (some ⟨H, X :: past, none⟩) },
          b.begun, b.posted, b.heard, b.table⟩)) <$>
        call (R := Move.Reply) (Move.step (S := P.guarded U) i (X i).1 (.inr (.go p))) := by
      simp only [tagger]; rw [if_neg d, hd]; simp only [Sum.map_inr, k]; rw [if_pos q]; rfl
    rw [e1, under, e3, lawWith_map, lawWith_call, under, go]
    simp only [lawWith, lawWith_bind, Mid.call, lawWith_call, host, law_lifted, PMF.map_bind, PMF.bind_map, PMF.pure_map,
      comp_def]
    have first : Coupled (fun (r : P.Coins × Table K (P.Node U) (P.Val T)) k =>
        r.1 = ((g.state i).table (H, X :: past)).getD k ∧ r.2 = update t ((i, none), none, H, X :: past) (some r.1)) 1 0
        (rd (P.val T) ((i, none), none, H, X :: past) t) P.coins := by
      have e := J.coins i hi (H, X :: past)
      rcases a : (g.state i).table (H, X :: past) with _ | k
      · rw [rd_none (e.trans a), ← PMF.map_id P.coins]
        exact coupled_maps (P.coins) _ id fun _ _ => ⟨rfl, rfl⟩
      · rw [rd, ro_some _ (e.trans a)]
        exact coupled_of_support _ fun r hr _ => by
          rw [(PMF.mem_support_pure_iff _ _).1 hr]; exact ⟨rfl, by rw [← e.trans a, update_eq_self]⟩
    refine (first.bind (k₂ := 1) (ε₂ := 0) fun r k ⟨y1, y2⟩ => ?_).mono (fun _ _ y => y) (by simp) (by simp)
    rw [← y1]
    refine coupled_maps _ _ _ fun a _ => ⟨rfl, ?_⟩
    refine (J.along (run := (X i).1) (y := .inr (.go p)) (a := .ran H a.1.1.1) (ns := a.1.1.2)
      (s := ⟨(g.state i).store, { (g.state i).desk with
        procs := update (g.state i).desk.procs p (some ⟨H, X :: past, none⟩) }, update (g.state i).mem p a.1.2, _⟩) (t' := r.2) (ps := b.posted) (z := g.shared) (e' := a.2)
      hi subset_rfl J.posted (fun _ _ _ => .rfl) (fun n => ?_) fun y hy => ?_)
    · rw [y2]; by_cases a : n = (H, X :: past)
      · subst a; simp
      · rw [update_of_ne fun y => a (by cases y; rfl)]
        exact (J.coins i hi n).trans (@update_of_ne _ _ (_) _ _ a _ _).symm
    · rw [y2, update_of_ne]; rintro rfl; simp at hy
  rcases x with y | o | ⟨j, n, _ | a⟩
  · exact orders (.inl y) rfl
  · exact orders (.inr o) rfl
  · -- the tag for a party
    by_cases q : (i, n) ∈ b.posted
    swap
    · rw [under_ret (a := (some (.inl .refused, []), b)) (by simp only [tagger]; rw [if_neg d, if_neg q]; rfl),
        show (c i).act i run (.inr (.inr (j, n, none))) = .ret ((.inl .refused, []), c i) by
          simp only [Sessions.Core.act]; rw [if_neg (by rw [hc]; exact q)]; rfl]
      simp only [Prog.via, lawWith, PMF.pure_map]
      exact Coupled.pure ⟨rfl, idle rfl⟩
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Option K, (if j ∈ C then some (key (i, some j)) else none) = k ∧
        lawWith (host h (fun _ => none) true) (read C key (i, some j) n) (t, e₀) =
          (rd (P.val T) ((i, some j), k, n) t).map fun r => (r.1, r.2, e₀) := by
      unfold read
      by_cases a : j ∈ C
      · exact ⟨_, if_pos a, by rw [dif_neg fun y : Hid C (i, some j) => y.2 j rfl a, Mid.call, lawWith_call]; rfl⟩
      · exact ⟨_, if_neg a, by
          rw [dif_pos (show Hid C (i, some j) from ⟨hi, fun _ y => by cases y; exact a⟩), Mid.call, lawWith_call]; rfl⟩
    simp only [under, tagger, Sessions.Core.act]
    rw [if_neg d, if_pos q, if_pos (by rw [hc]; exact q), hk1]
    simp only [via_map, via_call, use, lawWith_map, hk2, PMF.map_comp]
    rw [law_look (H := under h _) b ((i, some j), k, n), PMF.map_comp]
    refine Coupled.map ((rd_pair (J.table ((i, some j), k, n) (.inl (by simp)))).mono (fun r r' ⟨y1, y2, y3⟩ => ?_) le_rfl le_rfl)
    have := J.aside (run := run) (x := .inr (j, n, none)) (o := .inr r.1) (t' := r.2) (tb := r'.2) (hd := b.heard i) hi
      subset_rfl (J.heard i) (fun _ _ _ => by rw [y2, update_of_ne (by simp)]) (fun z hz => by
        rw [y2, y3]; by_cases d : z = ((i, some j), k, n)
        · subst d; simp
        · rw [update_of_ne d, update_of_ne d]; exact J.table z hz) fun j' i' m y => by
        by_cases d : ((j', some i'), none, m) = ((i, some j), k, n)
        · cases d; exact J.posted q
        · rw [y3, update_of_ne d] at y; exact J.given j' i' m y
    rw [update_eq_self, show { c i with heard := b.heard i } = c i by rw [hc]] at this
    exact ⟨by simp only [comp, y1], this⟩
  · -- a tag is shown
    have hh : (c i).heard = b.heard i := by rw [hc]
    by_cases a₁ : j ∈ C
    · have nh : ¬ Hid C (j, some i) := fun y => y.1 a₁
      simp only [under, tagger, Sessions.Core.act]
      rw [if_neg d, if_pos a₁]
      simp only [via_bind, via_call, use, dif_neg nh, lawWith_seq, lawWith_map, Mid.call, lawWith_call, host,
        PMF.map_bind, PMF.bind_map, comp_def]
      rw [law_look (H := under h _) b ((j, some i), some (key (j, some i)), n), PMF.bind_map]
      refine ((rd_pair (J.table ((j, some i), some (key (j, some i)), n) (.inl (by simp)))).bind (k₂ := 1) (ε₂ := 0)
        fun r r' ⟨y1, y2, y3⟩ => ?_).mono (fun _ _ y => y) (by simp) (by simp)
      have put : ∀ {o hd z}, g.shared ⊆ z → hd ⊆ z → Joined C ((w.add (.step i run (.inr (.inr (j, n, some a))) o []),
          update c i { c i with heard := hd }), r.2, e₀)
          ({ b with heard := update b.heard i hd, table := r'.2 }, { g with shared := z }, e₀) := fun h1 h2 =>
        J.aside hi h1 h2 (fun _ _ _ => by rw [y2, update_of_ne (by simp)]) (fun z hz => by
          rw [y2, y3]; by_cases d : z = ((j, some i), some (key (j, some i)), n)
          · subst d; simp
          · rw [update_of_ne d, update_of_ne d]; exact J.table z hz) fun j' i' m y => by
          rw [y3, update_of_ne (by simp)] at y; exact h1 (J.given j' i' m y)
      simp only [comp, ← y1]
      by_cases v : r.1 = a
      · have post : under h (Model.static f : Model (P.guarded U)).answer (.ideal (some j) (.post n)) (g, e₀) =
            .pure (some (), { g with shared := insert (j, n) g.shared }, e₀) :=
          under_ret (k := (Model.static f : Model (P.guarded U)).answer) (x := .ideal (some j) (.post n)) (s := g)
            (a := (some (), { g with shared := insert (j, n) g.shared })) (by
            simp only [Model.answer]; rw [if_pos fun _ y => by cases y; exact (J.cor' j).2 a₁]; rfl)
        simp only [if_pos v, lawWith_seq, lawWith_call, post, PMF.pure_bind, lawWith_pure, PMF.pure_map, via_pure, hh]
        exact Coupled.pure ⟨rfl, put (Set.subset_insert _ _) (Set.insert_subset_insert (J.heard i))⟩
      · simp only [if_neg v, lawWith_pure, PMF.pure_map, via_pure]
        have := put (o := .inl .refused) subset_rfl (J.heard i)
        rw [update_eq_self, ← hh] at this
        exact Coupled.pure ⟨rfl, this⟩
    · have yh : Hid C (j, some i) := ⟨a₁, fun _ y => by cases y; exact hi⟩
      have e := J.table ((j, some i), none, n) (.inl (by simp))
      simp only [under, tagger, Sessions.Core.act]
      rw [if_neg d, if_neg a₁]
      simp only [via_bind, via_call, use, dif_pos yh, lawWith_seq, Mid.call, lawWith_call, host, cond_true, PMF.pure_bind,
        show t _ = b.table _ from e]
      by_cases v : b.table ((j, some i), none, n) = some a
      · simp only [if_pos v, lawWith_pure, PMF.pure_map, via_pure, hh]
        exact Coupled.pure ⟨rfl, J.aside hi subset_rfl
          (Set.insert_subset (J.given j i n (by rw [v]; simp)) (J.heard i)) (fun _ _ _ => rfl) J.table J.given⟩
      · simp only [if_neg v, lawWith_pure, PMF.pure_map, via_pure]
        exact Coupled.pure ⟨rfl, idle rfl⟩

theorem keyed_keeps (i run x c) (s : (P.keyed U K T).State) :
    Leaves (fun r => r.2.1.store = s.1.store) ((P.keyed U K T).step i run x c s) := by
  refine leaves_via _ (Leaves.map _ (leaves_via _ ?_))
  rcases x with t | o | ⟨j, n, _ | a⟩ <;> simp only [Sessions.Core.act]
  all_goals repeat' split
  all_goals first | exact rfl | exact fun _ => rfl | (refine leaves_after _ fun _ => leaves_after _ fun _ => ?_; exact rfl) |
    (refine leaves_after _ fun _ => ?_; split <;> exact rfl)
theorem guarded_keeps (i run x c) (s : P.Machine U) :
    Leaves (fun r => r.2.store = s.store) ((P.guarded U).step i run x c s) := by
  simp only []
  repeat' split
  all_goals first | exact rfl | exact fun _ => rfl |
    (refine leaves_after _ fun _ => ?_; split; exacts [leaves_after _ fun _ => by exact rfl, rfl])

variable {E : Env O RO} (A : Adversary (P.keyed U K T) α) (V : α → τ.Pub → Prog O RO Prop)
theorem real_le (Φ : α → Log (P.keyed U K T) → Prop) (win : Goal (P.keyed U K T) α) (r : τ.Pub × (τ.Id → P.Store))
    (hw : ∀ a g, (fun i => (g.state i).1.store) = r.2 → win a g = (· ∧ Φ a g.log) <$> onOracles (V a g.log.pub)) (s : σ) :
    mean (lawWith (both P U K T h) (((A (r.1, fun i => if i ∈ C then some (P.first U (r.2 i), holds K key i) else none)).serve
      (Model.static f : Model (P.keyed U K T)).answer
        ⟨⟨r.1, C.toList.map .corrupt⟩, fun i => (P.first U (r.2 i), holds K key i), ()⟩) >>= fun x => win x.1 x.2)
      (fun _ => none, s)) (fun x => ind x.1) ≤
    mean (lawWith (host h (fun t => some (key t)) false) (whole C key A V Φ r) (fun _ => none, s)) fun x => ind x.1 := by
  rw [kept (S := P.keyed U K T) _ (fun s => s.1.store) keyed_keeps _ _ fun x => hw x.1 x.2]
  simp only [whole, mean_lawWith_seq, mean_lawWith_serve]
  refine (Coupled.exact (real_agree C key f) _ ⟨rfl, fun _ => rfl, rfl, fun _ _ _ => rfl⟩ _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _)
    ?_).trans (by rw [one_mul, add_zero])
  rintro ⟨a, g, t, s⟩ ⟨a', ⟨w, c⟩, t', s'⟩ ⟨rfl, rfl, -, rfl, -⟩
  simp only [mean_lawWith_map, law_both, law_lifted, mean_map, le_refl]
theorem ideal_le (Φ : α → Log (P.keyed U K T) → Prop) (win : Goal (P.guarded U) α) (Ψ : α → Log (P.guarded U) → Prop)
    (r : τ.Pub × (τ.Id → P.Store))
    (hw : ∀ a g, (fun i => (g.state i).store) = r.2 → win a g = (· ∧ Ψ a g.log) <$> V a g.log.pub)
    (hΦ : ∀ a w w', Match w w' → (∀ e ∈ w'.events, e ∈ (untagged w).events) → Φ a w → Ψ a w') (s : σ) :
    mean (lawWith (host h (fun _ => none) true) (whole C key A V Φ r) (fun _ => none, s)) (fun x => ind x.1) ≤
    mean (lawWith h ((((A (r.1, fun i => if i ∈ C then some (P.first U (r.2 i), holds K key i) else none)).serve
      (tagger C key) ⟨fun _ => ⟨[], fun _ => none⟩, [], ∅, fun _ => ∅, fun _ => none⟩).serve
      (Model.static f : Model (P.guarded U)).answer ⟨⟨r.1, C.toList.map .corrupt⟩,
        fun i => ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩, ∅⟩) >>= fun x => win x.1.1 x.2) s)
      fun x => ind x.1 := by
  rw [kept (S := P.guarded U) _ Sessions.Machine.store guarded_keeps _ _ fun x => hw x.1.1 x.2]
  simp only [whole, mean_lawWith_seq, mean_lawWith_serve]
  refine (Coupled.exact (Inv := Joined C) (ideal_agree C key f) _ ?_ _ _ (fun _ => mean_le_one _ fun _ => ind_le_one _)
    ?_).trans (by rw [one_mul, add_zero])
  · exact ⟨rfl, rfl, by simp [Log.Corrupt], by simp [Log.Corrupt], fun _ _ => ⟨by simp [Sessions.first], rfl⟩,
      fun _ _ _ => rfl, fun _ _ => rfl, by simp [Log.Started], subset_rfl, fun _ => subset_rfl, by simp,
      by simp [untagged, List.filterMap_map], by simp⟩
  rintro ⟨a, ⟨w, c⟩, t, s⟩ ⟨a', b, g, s'⟩ ⟨rfl, J⟩
  obtain rfl : s' = s := J.env
  simp only [mean_lawWith_map, law_lifted, mean_map, show g.log.pub = w.pub from J.pub]
  exact mean_mono _ fun _ _ => ind_mono fun y => ⟨y.1, hΦ _ _ _ J.logs J.sub y.2⟩

theorem keyed_le {q Q : ℕ} (L : Limited A q Q) (W : α → Log (P.keyed U K T) → (τ.Id → P.Store) → Prop)
    (W' : α → Log (P.guarded U) → (τ.Id → P.Store) → Prop) {win win'}
    (hw : ∀ a g, win a g = (· ∧ W a g.log fun i => (g.state i).1.store) <$> onOracles (V a g.log.pub))
    (hw' : ∀ a g, win' a g = (· ∧ W' a g.log fun i => (g.state i).store) <$> V a g.log.pub)
    (hW : ∀ a w w' s, Match w w' → W a w s → W' a w' s) :
    keyedAdv C (.static f) E (withinTags win) A ≤
      (Model.static f).adv E C (within win') (unkey C A) + (q / Fintype.card K + Q / Fintype.card T) := by
  have hK : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hT : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  unfold keyedAdv Model.adv
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => mean_le_one _ fun _ => ind_le_one _) (by positivity) ?_
  rw [← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  rw [aside, mean_lawWith_map, mean_lawWith_serve]
  change mean (lawWith (both P U K T E.answer) _ _) (fun r => ind r.1) ≤ _
  simp only [Model.game, Model.play, bind_assoc, pure_bind, bind_map_left]
  rw [mean_lawWith_seq, law_both, mean_map, mean_lawWith_seq, ← mean_add_const]
  refine mean_mono _ fun ⟨r, s⟩ _ => ?_
  let Φ (a : α) (w : Log (P.keyed U K T)) : Prop := W a w r.2 ∧ Budget (untagged w)
  let Ψ (a : α) (w : Log (P.guarded U)) : Prop := W' a w r.2 ∧ Budget w
  have e1 : ∀ key : Slot τ → K, (fun i => Option.map (fun s : P.Machine U => (P.first U s.store, holds K key i))
      (if i ∈ C then some ⟨r.2 i, ⟨[], fun _ => none⟩, fun _ => P.fresh, fun _ => none⟩ else none)) =
      fun i => if i ∈ C then some (P.first U (r.2 i), holds K key i) else none := fun key =>
    funext fun i => by split_ifs <;> rfl
  simp only [unkey, serve_seq, serve_sample, serve_map, e1, bind_assoc, bind_map_left, mean_lawWith_sample_seq]
  calc _ ≤ mean (unif (Slot τ → K)) fun key => mean (lawWith (host E.answer (fun _ => none) false) (whole C key A V Φ r)
          (fun _ => none, s)) (fun x => ind x.1) + mean (lawWith (host E.answer (fun _ => none) false) (whole C key A V Φ r)
          (fun _ => none, s)) fun x => ind (Met (Hid C) key x.2.1) := mean_mono _ fun key _ =>
        ((real_le C key f A V Φ _ r (fun a g e => by
          simp only [withinTags, hw, e, bind_assoc, pure_bind, map_eq_pure_bind, Φ, and_assoc]) s).trans
          (hidden_le _ key _ s)).trans (mean_add ..).le
    _ ≤ mean (unif (Slot τ → K)) (fun key => mean (lawWith (host E.answer (fun _ => none) true) (whole C key A V Φ r)
          (fun _ => none, s)) (fun x => ind x.1) + Q * (Fintype.card T : ℝ≥0∞)⁻¹) + q / Fintype.card K := by
        rw [mean_add]
        refine add_le_add (mean_mono _ fun key _ => peek_le _ (whole_calls C key A V Φ r L).2 _) ?_
        rw [mean_mix (hid := Hid C)]
        refine mean_le _ fun key _ => le_trans (le_of_eq (mean_congr _ fun key' _ => ?_))
          (met_le E.answer (whole_calls C key A V Φ r L).1 s)
        rw [whole_congr C A V Φ r (key' := key) fun t y => if_neg y]
        exact mean_congr _ fun x _ => ind_congr (exists₂_congr fun t n => and_congr_right fun y => by simp only []; rw [if_pos y])
    _ ≤ _ := by
        rw [mean_add_const, add_assoc, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos hK,
          ENNReal.ofReal_div_of_pos hT]
        simp only [ENNReal.ofReal_natCast, div_eq_mul_inv]
        rw [add_comm (_ * _) (_ * _)]
        refine add_le_add (mean_mono _ fun key _ => ideal_le C key f A V Φ _ Ψ r (fun a g e => by
          simp only [within, hw', e, bind_assoc, pure_bind, map_eq_pure_bind, Ψ, and_assoc])
          (fun a w w' m sub y => ⟨hW _ _ _ _ m y.1, Budget.mono sub y.2⟩) s) le_rfl

theorem tagger_calls (x : Move (P.keyed U K T)) (b : Tags P U K T) :
    (tagger C key x b).Calls isStep (1 * (isStep x).toNat) ∧ (tagger C key x b).Calls Move.isOracle (1 * x.isOracle.toNat) := by
  have look : ∀ o z n, (b.look (Q := Move (P.guarded U)) (R := Move.Reply) z).Calls o n := fun o z n => by
    unfold Tags.look; split
    exacts [trivial, fun _ => trivial]
  rcases x with (o | z) | ⟨i, run, x⟩ | _ | ⟨_, x⟩
  · exact ⟨⟨le_rfl, fun _ => trivial⟩, le_rfl, fun _ => trivial⟩
  · exact ⟨look .., look ..⟩
  · simp only [tagger]
    constructor <;> repeat' split
    all_goals first | trivial | exact ⟨le_rfl, fun _ => trivial⟩ | exact (look ..).map |
      exact (Prog.Calls.bind (a := 0) (b := 0) (look ..) fun _ => by
        split; exacts [⟨le_rfl, fun _ => trivial⟩, trivial]).mono (Nat.zero_le _)
  · exact ⟨trivial, trivial⟩
  · exact x.elim

theorem keyed_holds : Keyed := by
  intro τ O RO P U K T _ _ _ _ _ f E C q Q R
  obtain ⟨g1, g2, g3⟩ := guarded_holds τ O RO P U f E C R
  refine ⟨fun A l L => ?_, fun β secret A L => le_trans (keyed_le C f A (fun _ _ => pure True) L
    (fun a w s => (Model.static f).Protects w false a.1 ∧ secret s a.1 a.2)
    (fun a w s => (Model.static f).Protects w false a.1 ∧ secret s a.1 a.2) (fun a g => ?_) (fun a g => ?_)
    fun a w w' s m y => ⟨m.protects f y.1, y.2⟩) (add_le_add (g2 β secret (unkey C A)) le_rfl), fun α A n =>
    ⟨fun h => (g3 _ _ n).1 fun x key => Prog.Calls.map
        (by simpa using Prog.Calls.serve (fun x b => (tagger_calls C key x b).1) (h _) _),
      fun h => (g3 _ _ n).2 fun x key => Prog.Calls.map
        (by simpa using Prog.Calls.serve (fun x b => (tagger_calls C key x b).2) (h _) _)⟩⟩
  · have key : ∀ (W : Log (P.keyed U K T) → Forgery τ → Prop) (W' : Log (P.guarded U) → Forgery τ → Prop),
        (∀ w w' a, Match w w' → W w a → W' w' a) →
        keyedAdv C (.static f) E (withinTags ((Model.static f).forged l W)) A ≤
          (Model.static f).adv E C (within ((Model.static f).forged l W')) (unkey C A) +
            (q / Fintype.card K + Q / Fintype.card T) := fun W W' hW =>
      keyed_le C f A (fun a pub => P.verify pub a.origin.key a.msg a.sig) L
        (fun a w _ => (Model.static f).Protects w (strictAt l) a.origin ∧ W w a)
        (fun a w _ => (Model.static f).Protects w (strictAt l) a.origin ∧ W' w a)
        (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        (fun a g => by simp only [Model.forged, Model.valid, bind_assoc, pure_bind, map_eq_pure_bind, and_assoc])
        fun a w w' _ m y => ⟨m.protects f y.1, hW _ _ _ m y.2⟩
    obtain ⟨h1, h2, h3⟩ := g1 (unkey C A) l
    refine ⟨le_trans (key _ (fun w => (Model.static f).New w w.Approved false l) ?_) (add_le_add h1 le_rfl),
      le_trans (key _ (fun w => (Model.static f).New w w.Answered true l) ?_) (add_le_add h2 le_rfl),
      le_trans (key _ (fun w a => ∀ y, (Model.static f).New w (w.Released y) true l a) ?_) (add_le_add h3 le_rfl)⟩
    exacts [fun w w' a m => m.new f fun _ _ => m.approved, fun w w' a m => m.new f fun c r => (m.answered c r).1,
      fun w w' a m x y => m.new f (fun c r => (m.released y c r).1) (x y)]
  all_goals exact congrArg Prog.ret (true_and _).symm
end Resets
