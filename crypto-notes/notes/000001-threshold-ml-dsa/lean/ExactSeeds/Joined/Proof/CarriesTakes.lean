import ExactSeeds.Joined.Proof.CarriesTakesHost
import ExactSeeds.Joined.Proof.Tidy
import ExactSeeds.Joined.Proof.UsableGrows
import ExactSeeds.Prep.Proof.ComputedWires
import SeedEngine.Proof.HonestTools
/-! # All preparers take the second batch -/
noncomputable section
namespace ExactSeeds.Joined.Proof.Carry
namespace Taking
open Classical Finset Function Common Setup
open Shares (Engine)
open SeedEngine.Setting (Call Hash)
open SeedEngine.Proof.Honest (each_support)
open Prep.Design (program)
open LowerBounds.Exact (law)
open scoped ENNReal

section One
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} {h : J.D.Sound} {x : J.Session} {z : J.Second} {C : Finset G.H} {l : ℕ}
  {e : ℝ≥0∞} {rid g : J.E.Dg}
/-- A coefficient of a new kept part is an output, at its address. -/
theorem out_kept (y : J.D.Order) (i : Fin J.D.n) (made : i.val < y.r.kept) (t : Fin 768) : ∃ u, (program y).out .large (.part false i t) = some u ∧
    u.tag = some (.part false i t) ∧ u.wire.slot = J.D.base.base ∧ u.knows = ∅ :=
  ⟨_, congrArg (Option.map _) (if_pos made), rfl, Prep.Proof.slot_part y .kept i t, rfl⟩
/-- The wires that the second program carries. -/
theorem reads_second (Z : z.Fits x l e) {s c b} (r : (program (z.y rid)).reads s c = some b) : ∃ (_ : s = .large) (c' : Fin J.D.n × Fin 1280)
    (t : Fin 768), HEq c c' ∧ c'.1.val = 0 ∧ t.val = c'.2.val ∧ b = ⟨rid, .part false c'.1 t, J.D.base.base, ∅⟩ := by
  obtain ⟨u, ne, att, -, src⟩ := Z.attempts
  simp only [program] at r
  split_ifs at r with k
  obtain ⟨rfl, lt, k⟩ := k
  rw [(Z.order rid).1, att] at lt k
  have c0 : c.1.val = 0 := by simpa using lt
  have c1 : c.2.val < 768 := by
    by_contra n
    simp [c0, n] at k
  refine ⟨rfl, c, ⟨c.2, c1⟩, .rfl, c0, rfl, ?_⟩
  simp only [Prep.Design.address, (Z.order rid).1, att, c0, c1, List.getD_cons_zero, if_true] at r
  split_ifs at r
  cases r
  simp only [src, SeedEngine.Setting.Address.mk.injEq, true_and, and_true]
  congr 1
  · simp [c1]
  · exact Fin.ext c0.symm
  · exact Fin.ext (Nat.mod_eq_of_lt c1)
/-- The first batch as the world with true values holds it. -/
structure Made (x : J.Session) (rid g : J.E.Dg) (d : J.Desk h) : Prop where
  named : ∃ n, J.order n = some x.y ∧ d.table (.name n) = some rid
  first : ∃ y, Label.First d.state.1 rid (g, y)
  holds : ∀ j ∈ J.preparers x.y, d.state.1.holds (J.holder j) g
  known : d.state.1.known ≠ none
theorem Made.more {d d' : J.Desk h} (m : Made x rid g d) (k : More d d') (k' : Label.Grows d.state.1 d'.state.1) : Made x rid g d' :=
  ⟨m.named.imp fun _ c => ⟨c.1, k.table _ _ c.2⟩, m.first.imp fun _ => k'.first _ _, fun j c => k.keeps.holds _ _ (m.holds j c),
    k.keeps.known m.known⟩
/-- The request of the second batch passes the tests of the engine, and the holder may join under its name. -/
theorem taken {A k} (f : J.Fits A C k) (X : x.Fits C 1) (Z : z.Fits x l e) {w : J.Inner h} {φ} (t : Tidy w φ) (m : Made x rid g w.desk)
    {ν j} (hj : j ∈ J.preparers x.y) (salt : w.desk.state.1.salt (J.holder j) = some (ν (J.holder j))) :
    ∃ y, Start.Taken w (J.holder j) (z.name rid g ν) y ∧ ∀ r, w.desk.table (.name (z.name rid g ν)) = some r →
      Start.Free w.desk.state.1 (J.holder j) (z.name rid g ν) y r := by
  obtain ⟨y, parse, same, get, -, src⟩ := Z.parse rid g ν
  have prog : program (z.y rid) = y.prog := (J.π.ok _ _ get).2
  have target : J.holder j ∈ y.prog.targets := by
    rw [(f.programs _ _ parse).2.2.2.2.2, ← prog]
    exact (mem_filter.1 (show j ∈ J.preparers (z.y rid) from (Z.order rid).2.2.1 ▸ hj)).2
  rw [← same _ target] at salt
  refine ⟨y, ⟨parse, target, salt, prog ▸ trivial, fun _ c => c.elim, fun s c b r => ?_, fun s c c' r r' eq => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨rfl, c, t', rfl, c0, ct, rfl⟩ := reads_second Z (prog ▸ r)
    obtain ⟨n, order, table⟩ := m.named
    obtain ⟨pts, R, hR, first⟩ := m.first
    obtain ⟨went, made⟩ := (t.first _ _ hR).2 _ _ first
    obtain ⟨out, made⟩ := Option.ne_none_iff_exists'.1 made
    obtain ⟨rid', R', held, gives, pts', hR', -, first', eq⟩ := t.made _ _ made
    obtain ⟨o, ho, e₁⟩ := (t.went rid).2 g went
    obtain ⟨o', ho', e₂⟩ := (t.went rid').2 g ((t.first _ _ hR').2 _ _ first').1
    obtain rfl : rid' = rid := by rw [← e₁, ← e₂, Option.mem_unique ho ho']
    obtain ⟨table', parse', -⟩ := t.named _ _ hR'
    obtain rfl := t.names _ _ _ table table'
    rw [Setup.order, parse', Option.bind_some] at order
    obtain ⟨u, hu, u₁, u₂, u₃⟩ := out_kept x.y c.1 (by have := X.attempts.2.1; omega) t'
    rw [(J.π.ok _ _ order).2] at hu
    rw [src c c0 t' ct]
    simp only [if_pos (m.holds j hj), made, Option.bind_some, eq, hu, Option.map_some, u₁, u₂, u₃]
  · obtain ⟨b, r⟩ := Option.isSome_iff_exists.1 r
    obtain ⟨b', r'⟩ := Option.isSome_iff_exists.1 r'
    obtain ⟨rfl, c, t₁, rfl, c0, ct, -⟩ := reads_second Z (prog ▸ r)
    obtain ⟨-, c', t₂, rfl, c0', ct', -⟩ := reads_second Z (prog ▸ r')
    rw [src c c0 t₁ ct, src c' c0' t₂ ct'] at eq
    injection (Prod.mk.inj eq).2 with _ e₁ e₂
    exact Prod.ext e₁ (Fin.ext (ct.symm.trans (e₂ ▸ ct')))
  · unfold Start.Free Start.recordAt
    cases c : w.desk.state.1.records r with
    | none => exact ⟨rfl, rfl⟩
    | some R =>
      obtain ⟨table, parse', -⟩ := t.named _ _ c
      have ex := t.names _ _ _ table hr
      refine ⟨ex, by_contra fun n => ((t.salts _).2 _ _ c n).2.2.2 ?_⟩
      rw [ex, parse] at parse'
      rw [← Option.some.inj parse']
      exact salt

variable {H : Bytes → Out} {a : Rho × Mat} {s : Pair} {streams : J.State → G.H → G.Streams} {st : J.State}
variable (x rid g) in
/-- The party has passed the first batch, and has not joined a second one. -/
def Single (p : J.Party) : Prop :=
  (∃ B, p.books = [B] ∧ B.rid = rid ∧ B.req = batchOf x ∧ ∃ o ∈ B.out, o.digest = g) ∧ p.mind.joined 1 = none
theorem host_close {j} (p : Single x rid g (st.party j)) (ready : (st.party j).mind.ready (0, 0) = true) :
    host H C a s streams (.inr (.closeAttempt j (J.digest g, 0))) st =
      pure (.done, st.put j { st.party j with mind := (st.party j).mind.close Γ [(0, 0)] }) := by
  obtain ⟨⟨B, books, -, -, o, ho, d⟩, -⟩ := p
  have : item (st.party j).books (J.digest g, 0) = some (0, 0) := by
    simp [item, byDigest, books, Option.mem_def.1 ho, d, List.findIdx?_cons]
  simp [host, this, acts, Engine.front, side, rules_close, ready, Answer.of, Party.mem]
theorem host_second (X : x.Fits C 1) (Z : z.Fits x l e) {j} (hj : j ∈ J.preparers x.y) (ν)
    (p : Single x rid g (st.party j)) (free : (st.party j).mind.hold .kept (0, 0) = .free) :
    ∃ K, host H C a s streams (.inr (.start j (z.name rid g ν))) st = engine (.start (J.holder j) (z.name rid g ν) ()) >>= K ∧
      K none = pure (.refused, st) ∧ ∀ y, ∃ b q, K (some y) = pure (b, st.put j q) ∧ q.books.length = 2 := by
  obtain ⟨⟨B, books, hr, hq, o, ho, -⟩, joined⟩ := p
  obtain ⟨y, parse, -, get, online, -⟩ := Z.parse rid g ν
  obtain ⟨u, ne, att, fresh, src⟩ := Z.attempts
  have req : J.request (z.name rid g ν) (st.party j).books.length (byName (st.party j).books) = some (secondOf x z) := by
    simp [request, Setup.order, parse, get, (Z.order rid).1, att, ne, src, byName, books, hr, Option.mem_def.1 ho,
      List.findIdx?_cons, online, secondOf, (Z.order rid).2.2.1]
  have len : (st.party j).mem.reqs.length = (st.party j).books.length := List.length_map _
  have may : j ∉ C ∧ Protocol.MayJoin Γ (alone ((st.party j).mem.reqs ++ [secondOf x z]) (st.party j).mind) j
      (st.party j).mem.reqs.length (secondOf x z) := by
    rw [len, books]
    refine ⟨disjoint_left.1 X.honest hj, hj, X.sets.1, joined, ?_, fun i => ?_⟩
    · unfold secondOf
      split_ifs
      exacts [⟨x.O, rfl, X.sets.2.1, X.sets.2.2.1⟩, rfl]
    · cases i <;> simp [Protocol.partsOf, Protocol.newOf, secondOf, alone, free, Protocol.State.From, Party.mem, books, hq, batchOf]
      omega
  simp only [host, req, Option.elim_some]
  rw [← len, rules_join, if_pos may, pure_bind]
  exact ⟨_, rfl, rfl, fun ⟨r, m⟩ => ⟨_, _, rfl, by simp [books]⟩⟩
theorem Moved.length {st' : J.State} (m : Moved H C a s st st') (j) : (st.party j).books.length ≤ (st'.party j).books.length := by
  cases m with
  | same | fix => exact le_rfl
  | _ => exact put_rel (P := fun p q => p.books.length ≤ q.books.length) (fun _ => le_rfl) (by simp) j
/-- A mark is set. -/
def Mark (w : J.Inner h × Flags J) : Prop := w.2.clash ∨ w.2.missed
variable (x rid g) in
/-- The first batch stands, and the facts on the world hold unless a mark is set. -/
def Stands (w : J.Inner h × Flags J) : Prop := Made x rid g w.1.desk ∧ (Mark w ∨ Tidy w.1 w.2)
variable {A : Mat} {k : ℕ} (f : J.Fits A C k)
include f
theorem mark_stays (c : J.E.Call) (w : J.Inner h × Flags J) (m : Mark w) : ∀ r ∈ (law (watch c w)).support, Mark r.2 := fun r hr =>
  m.imp (tidyStays _ _ _ _ _ _ _ f c w r hr).1 (tidyStays _ _ _ _ _ _ _ f c w r hr).2.1
theorem stands_stays (c : J.E.Call) (w : J.Inner h × Flags J) (m : Stands x rid g w) : ∀ r ∈ (law (watch c w)).support, Stands x rid g r.2 := fun r hr =>
  ⟨m.1.more (Label.leaves_closed (watch_more w c) r hr) (Label.leaves_closed (Label.watch_grows w c) r hr),
    m.2.elim (fun c' => .inl (mark_stays f c w c' r hr)) fun t =>
      ((tidyStays _ _ _ _ _ _ _ f c w r hr).2.2 t).elim (.inl ∘ .inl) fun t => t.elim (.inl ∘ .inr) (.inr ·.1)⟩
end One

variable {Γ : Profile} {G : Engine Γ} {J : Mat → Setup Γ G} {h : ∀ A, (J A).D.Sound} {H : Bytes → Out} {C : Finset G.H}
  {a : Rho × Mat} {s : Pair} {hid : G.Streams} {x : (J a.2).Session} {rid g : (J a.2).E.Dg} {k : ℕ}
theorem toAll_support {P : Finset G.H} {y : G.H → (J a.2).Ask} (I : Left J h a → Prop) (A : G.H → Left J h a → Prop)
    (B : G.H → (J a.2).Answer → Left J h a → Prop)
    (step : ∀ j ∈ P, ∀ u, I u → A j u → ∀ r ∈ (lawWith (eng (J a.2) (h a.2)) (host H C a s (moved C hid) (.inr (y j)) u.1) u.2).support,
      I (r.1.2, r.2) ∧ B j r.1.1 (r.1.2, r.2) ∧ ∀ j' ≠ j, (A j' u → A j' (r.1.2, r.2)) ∧ ∀ b, B j' b u → B j' b (r.1.2, r.2))
    {u : Left J h a} (hI : I u) (hA : ∀ j ∈ P, A j u) :
    ∀ r ∈ (lawWith (left J h H C a s hid) (toAll P y) u).support, I r.2 ∧ ∀ j ∈ P, B j (r.1 j) r.2 :=
  each_support _ I (fun j u => j ∈ P → A j u) (fun j b u => j ∈ P → B j b u) (fun j u hu ha r hr => by
    split_ifs at hr with c
    · rw [lawWith_call] at hr
      obtain ⟨w, hw, rfl⟩ := mem_step hr
      obtain ⟨i, b, o⟩ := step j c u hu (ha c) w hw
      exact ⟨i, fun _ => b, fun j' ne => ⟨fun k c' => (o j' ne).1 (k c'), fun _ k c' => (o j' ne).2 _ (k c')⟩⟩
    · obtain rfl := mem_lawWith_pure.1 hr
      exact ⟨hu, fun n => absurd n c, fun _ _ => ⟨id, fun _ => id⟩⟩) hI hA
end Taking

open Taking Common Setup Function Finset in
theorem takes : Takes := by
  intro Γ G J h H E C _ a s hid k' S x z l e X Z carry rid g w u v B _ r hr
  have f := S.batches
  have put_ne {st : (J a.2).State} {i j p} (ne : j ≠ i) : (st.put i p).party j = st.party j := update_of_ne ne ..
  have put_self {st : (J a.2).State} {i p} : (st.put i p).party i = p := update_self ..
  have single j (hj : j ∈ (J a.2).preparers x.y) : Single x rid g (u.1.party j) := by
    obtain ⟨b, hb, out⟩ := B.one.2.1 j hj
    obtain ⟨_, -, all⟩ := B.one.1
    exact ⟨⟨b, hb, B.one.2.2 j b (by simp [hb]), ((all j).2 b (by simp [hb])).2, out⟩, (B.frees j hj).1⟩
  have stands : Stands x rid g u.2.2 := by
    obtain ⟨j, hj⟩ : x.O.Nonempty := card_pos.1 (by have := S.runs.profile.online; have := X.sets.2.2.1; omega)
    obtain ⟨b, hb, o, ho, d⟩ := B.one.2.1 j (X.sets.2.1 hj)
    obtain ⟨n, order, all⟩ := B.one.1
    obtain ⟨-, ⟨R, hR, ex, -⟩, -, -, pass, -⟩ := (B.rel.party j).record 0 b (by rw [hb]; rfl)
    obtain ⟨R', _, y, hR', -, first, -⟩ := pass o ho
    rw [B.one.2.2 j b (by simp [hb])] at hR hR'
    obtain ⟨table, -, known, -⟩ := B.rel.tidy.named _ _ hR
    exact ⟨⟨⟨n, order, by rw [← ((all j).2 b (by simp [hb])).1, ← ex]; exact table⟩, ⟨y, R', hR', d ▸ first⟩, B.holding, known⟩,
      .inr B.rel.tidy⟩
  obtain ⟨r₀, h₀, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨⟨e₀, s₀, o₀⟩, c₀⟩ := toAll_support (h := h) (hid := hid) (fun u' => u'.2 = u.2 ∧
      (∀ j ∈ (J a.2).preparers x.y, Single x rid g (u'.1.party j)) ∧ ∀ j ∈ x.O, (u'.1.party j).mind.hold .kept (0, 0) = .free)
    (fun j u' => (u'.1.party j).mind.ready (0, 0) = true ∧ (u'.1.party j).mind.hold .kept (0, 0) = .bound (0, 0))
    (fun j _ u' => (u'.1.party j).mind.hold .kept (0, 0) = .free) (fun j hj u' ⟨e₁, e₂, e₃⟩ ⟨c₁, c₂⟩ r hr => by
      rw [host_close (e₂ j (mem_sdiff.1 hj).1) c₁] at hr
      obtain rfl := mem_lawWith_pure.1 hr
      refine ⟨⟨e₁, fun i hi => ?_, fun i hi => ?_⟩, ?_, fun i ne => by simp only [put_ne ne, imp_self, implies_true, and_self]⟩
      · exact put_rel (P := fun p q => Single x rid g p → Single x rid g q) (fun _ => id) (by exact id) i (e₂ i hi)
      · have ne : i ≠ j := fun c => (mem_sdiff.1 hj).2 (c ▸ hi)
        simpa only [put_ne ne] using e₃ i hi
      · simp [put_self, Protocol.Local.close, c₂, carry])
    ⟨rfl, single, fun j hj => by simpa [hj] using (B.frees j (X.sets.2.1 hj)).2.2⟩
    (fun j hj => by simpa [(mem_sdiff.1 hj).2] using (B.frees j (mem_sdiff.1 hj).1).2.2) r₀ h₀
  let Set (st : (J a.2).State) j := Single x rid g (st.party j) ∧ (st.party j).mind.hold .kept (0, 0) = .free
  have set₀ j (hj : j ∈ (J a.2).preparers x.y) : Set r₀.2.1 j :=
    ⟨s₀ j hj, if c : j ∈ x.O then o₀ j c else c₀ j (mem_sdiff.2 ⟨hj, c⟩)⟩
  obtain ⟨r, hr', rfl⟩ := mem_lawWith_map.1 hr
  clear hr
  unfold Session.batchAt at hr'
  simp only [Session.later, (Z.order rid).2.2.1] at hr'
  obtain ⟨r₁, h₁, hr⟩ := mem_lawWith_seq.1 hr'
  obtain ⟨⟨t₁, s₁⟩, c₁⟩ := toAll_support (h := h) (hid := hid)
    (fun u' => Stands x rid g u'.2.2 ∧ ∀ j ∈ (J a.2).preparers x.y, Set u'.1 j) (fun _ _ => True)
    (fun j b u' => ∃ d, b = .salt d ∧ u'.2.2.1.desk.state.1.salt ((J a.2).holder j) = some d) (fun j hj u' ⟨e₁, e₂⟩ _ r hr => by
      simp only [host] at hr
      obtain ⟨y, hy, hr⟩ := mem_engine hr
      obtain ⟨d, e₃, e₄⟩ := Label.leaves_closed (watch_salt u'.2.2 ((J a.2).holder j)
        (by rw [f.sets.2.1]; simpa using disjoint_left.1 X.honest hj) e₁.1.known) y hy
      rw [e₃] at hr
      obtain rfl := mem_lawWith_pure.1 hr
      refine ⟨⟨stands_stays f _ _ e₁ y hy, fun i hi => ?_⟩, ⟨d, rfl, (congrFun e₄ _).trans (update_self ..)⟩,
        fun i ne => ⟨id, fun _ ⟨d', c, c'⟩ => ⟨d', c, (congrFun e₄ _).trans ((update_of_ne ((J a.2).holder.injective.ne ne) ..).trans c')⟩⟩⟩
      exact put_rel (P := fun p q => Single x rid g p ∧ p.mind.hold .kept (0, 0) = .free →
        Single x rid g q ∧ q.mind.hold .kept (0, 0) = .free) (fun _ => id) (by exact id) i (e₂ i hi))
    ⟨e₀ ▸ stands, set₀⟩ (fun _ _ => trivial) r₁ h₁
  obtain ⟨ν, K, hν, hr⟩ : ∃ (ν : (J a.2).E.H → (J a.2).E.Dg) (K : (J a.2).E.Dg → _ → (J a.2).Caller _),
      (∀ j d, r₁.1 j = .salt d → ν ((J a.2).holder j) = d) ∧ r ∈ (lawWith (left J h H C a s hid)
        (call (R := (J a.2).Answers) (.inl (.inl (.name (z.name rid g ν)))) >>= fun n =>
          toAll ((J a.2).preparers x.y) (.start · (z.name rid g ν)) >>= K n) r₁.2).support :=
    ⟨_, _, fun j d c => by simp only [Equiv.symm_apply_apply, c], hr⟩
  obtain ⟨r₂, h₂, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨e₂, t₂, d₂⟩ := left_hash h₂
  have all {α : Type} (p : (J a.2).Caller α) {I : (J a.2).Inner (h a.2) × Flags (J a.2) → Prop} (keep : ∀ c w, I w → ∀ r ∈ (LowerBounds.Exact.law (watch c w)).support, I r.2)
      {u : Left J h a} (hu : I u.2.2) : ∀ r ∈ (lawWith (left J h H C a s hid) p u).support, I r.2.2.2 :=
    lawWith_inv (Inv := fun v : Left J h a => I v.2.2) (fun c v hv r hr => by
      obtain ⟨y, hy, rfl⟩ := mem_step hr
      exact eng_inv keep _ hv y hy) p hu
  obtain ⟨r₃, h₃, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨-, c₃⟩ := toAll_support (h := h) (hid := hid)
    (fun u' => Stands x rid g u'.2.2 ∧ u'.2.2.1.desk.table (.name (z.name rid g ν)) = some r₂.1)
    (fun j u' => Set u'.1 j ∧ u'.2.2.1.desk.state.1.salt ((J a.2).holder j) = some (ν ((J a.2).holder j)))
    (fun j _ u' => Mark u'.2.2 ∨ 1 < (u'.1.party j).books.length) (fun j hj u' ⟨e₁, e₂⟩ ⟨⟨p₁, p₂⟩, p₃⟩ r hr => by
      obtain ⟨K, eq, none', some'⟩ := host_second (H := H) (a := a) (s := s) (streams := moved C hid) X Z hj ν p₁ p₂
      rw [eq] at hr
      obtain ⟨⟨o, y⟩, hy, hr⟩ := mem_engine hr
      obtain ⟨-, salts, took⟩ := watch_takes _ _ _ _ hy
      have i₁ : Stands x rid g y ∧ y.1.desk.table (.name (z.name rid g ν)) = some r₂.1 :=
        ⟨stands_stays f _ _ e₁ _ hy, (Label.leaves_closed (watch_more _ _) _ hy).table _ _ e₂⟩
      have mark := fun m => mark_stays f _ _ m _ hy
      rcases o with _ | o
      · rw [none'] at hr
        obtain rfl := mem_lawWith_pure.1 hr
        refine ⟨i₁, .inl (mark (e₁.2.resolve_right fun t => ?_)), fun i ne => ⟨fun c => ⟨c.1,
          (salts _ ((J a.2).holder.injective.ne ne)).trans c.2⟩, fun _ => Or.imp_left mark⟩⟩
        obtain ⟨q, tk, fr⟩ := taken f X Z t e₁.1 hj p₃
        exact took q _ tk e₂ (fr _ e₂) rfl
      · obtain ⟨b, q, eq', len⟩ := some' o
        rw [eq'] at hr
        obtain rfl := mem_lawWith_pure.1 hr
        refine ⟨i₁, .inr (by simp only [put_self, len]; decide), fun i ne => ?_⟩
        simp only [Set, put_ne ne]
        exact ⟨fun c => ⟨c.1, (salts _ ((J a.2).holder.injective.ne ne)).trans c.2⟩, fun _ => Or.imp_left mark⟩)
    ⟨all _ (stands_stays f) t₁ r₂ h₂, t₂⟩ (fun j hj => ⟨e₂ ▸ s₁ j hj, by
      obtain ⟨d, c, c'⟩ := c₁ j hj
      rw [d₂, c', hν j d c]⟩) r₃ h₃
  have fin := lawWith_inv (h := left J h H C a s hid) (Inv := fun v : Left J h a => Mark v.2.2 ∨ StartedAt x 1 v.1)
    (fun c v hv r hr => by
      obtain ⟨y, hy, rfl⟩ := mem_step hr
      exact hv.imp (fun m => eng_inv (mark_stays f) _ m y hy) fun p j hj =>
        (p j hj).trans_le (Moved.length (lawWith_leaves (host_moved c v.1) _ y hy) j)) _
    (by by_contra n; exact n (.inr fun j hj => (c₃ j hj).resolve_left fun m => n (.inl m))) r hr
  exact fin.imp_left fun m => m.imp_right .inl
end ExactSeeds.Joined.Proof.Carry
