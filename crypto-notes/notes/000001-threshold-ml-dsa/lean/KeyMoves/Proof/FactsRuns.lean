import KeyMoves.Proof.FactsLeaves
import KeyMoves.Proof.Algebra

/-! # Facts on symbols that hold along each course: coins, tag keys and tags -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st s s' : State T} {tr : List (State T)} {p q n m : ℕ} {r r' : Run T} {x : Act T}

/-- Each shown key was first shown at a step of the course. -/
theorem Trace.shown_first (h : Trace D C k tr) (hs : s ∈ tr) {key} (e : key ∈ s.logs.shown) :
    ∃ x s₀ s₁ pre, StepIn D C k tr s₀ x s₁ pre ∧ Before s₁ s ∧ key ∉ s₀.logs.shown ∧ Shows D s₀ s₁ x key := by
  obtain ⟨x, s₀, s₁, pre, i, a, b, c⟩ := h.first (P := fun s => key ∈ s.logs.shown) (by simp) hs e
  exact ⟨x, s₀, s₁, pre, i, c, a, (i.did.shown b).resolve_left a⟩
/-- The forms of a key that an act shows. -/
theorem Shows.forms {s₀ s₁ pre key} (i : StepIn D C k tr s₀ x s₁ pre) (f : Shows D s₀ s₁ x key) : Tame D s₀ key ∨ (∃ p n, key = .seed p n) ∨
    ∃ p n r l a, (s₀.place p).runs n = some r ∧ r.out l = some a ∧
      ((key = a.ct.secret ∧ s₀.Signed D (r.invite.side l.new) l.index (.dispute r.invite (p, n) a)) ∨
        (s₁.place p).runs n = none ∧ (key = a.half ∨ key = a.tagKey)) := by
  cases f with
  | coins live _ out signed => exact .inr (.inr ⟨_, _, _, _, _, live.run, out, .inl ⟨rfl, signed⟩⟩)
  | early _ _ _ _ mem =>
    unfold Run.early at mem
    split at mem
    · cases mem
    · split at mem
      · obtain ⟨u, -, rfl⟩ := List.mem_map.1 mem; exact .inl (.inr ⟨_, _, .inr ⟨_, _, rfl⟩⟩)
      · exact .inr (.inl ⟨_, _, List.mem_singleton.1 mem⟩)
  | half _ run _ _ _ out gone => exact .inr (.inr ⟨_, _, _, _, _, run, out, .inr ⟨gone, .inl rfl⟩⟩)
  | tagKey live out _ _ _ gone => exact .inr (.inr ⟨_, _, _, _, _, live.run, out, .inr ⟨gone, .inr rfl⟩⟩)
  | unwrap sent _ mem => exact .inl (i.trace.wrap_tame (by simp) sent mem)
  | seed admits => exact .inl (i.trace.tail.setup_tame admits.setup _)

/-! ## What stays unknown -/
theorem Trace.kept_hidden (hH : Injective D.H) (h : Trace D C k (st :: tr)) {K : Com T} {j c} (hp : D.named p = false) (hj : j ∈ K.all \ K.bad D) :
    ¬ st.Knows D (.kept p K j c) := by
  have shown {s : State T} (e : s.Knows D (.kept p K j c)) : .kept p K j c ∈ s.logs.shown := by
    simp only [State.Knows, knows, decide_eq_true_eq, hp] at e
    rcases e with e | e | ⟨y, hy, e⟩
    · exact e
    · cases e
    · rw [(Com.good_line hy (mem_sdiff.1 hj).2).2] at e; cases e
  intro e
  obtain ⟨x, s₀, s₁, pre, i, -, a, f⟩ := h.shown_first (.head _) (shown e)
  obtain (f | ⟨_, _, ⟨_, f | f⟩ | ⟨_, _, f⟩⟩) | ⟨_, _, f⟩ | ⟨q, n, r, l, b, run, out, f⟩ := f.forms i
  · exact a (shown f)
  iterate 4 cases f
  obtain ⟨b1, b2, b3, ⟨y, hy, b4⟩, ⟨c', b5⟩, b6⟩ := (h.fine ⟨s₀, i.old, run⟩).out l b out
  rcases f with ⟨f, signed⟩ | ⟨-, f | f⟩
  · obtain ⟨-, rfl, rfl, -⟩ := Key.kept.inj (f.trans b5)
    obtain ⟨q', d1, -, d2⟩ := signed.good (mem_sdiff.1 hj).2
    obtain ⟨x, s₂, s₃, pre', -, -, g⟩ := h.sig_origin hH i.old d2
    generalize e1 : r.invite = v at g; generalize e2 : (q, n) = nc at g; generalize e3 : b = b' at g
    cases g with | @dispute _ list leaf r₀ _ z _ next _ fails =>
    obtain ⟨z1, z2⟩ := List.mem_filter.1 fails
    replace z1 := List.mem_filter.1 z1
    cases next with | hear _ _ _ _ leaves =>
    obtain ⟨c1, c2, -⟩ := leaves z z1.1 (by simpa using z1.2)
    cases d1.symm.trans hy
    rw [← e3] at c1 c2 z2
    simp only [decide_eq_true_eq, Ct.open, b4, if_true, ← e1, ← e2, ← c1, ← c2, b1, b2] at z2
    exact z2 b6
  · cases f.trans (congrArg Prod.fst b6)
  · cases f.trans (congrArg Prod.snd b6)
/-- While a run is alive, the tag key that it made for a line outside `C` is not known. -/
theorem Trace.tagKey_hidden (hH : Injective D.H) (h : Trace D C k (st :: tr)) (e : (st.place p).runs n = some r) {l a} (o : r.out l = some a)
    (g : r.Good D l) : ¬ st.Knows D a.tagKey := by
  have f := h.fine (.head e)
  obtain ⟨-, -, -, -, ⟨c, a5⟩, a6⟩ := f.out l a o
  have form : a.tagKey = .prf a.ct.secret (D.H (.tagKey r.invite (p, n) r.me l a.ct)) := congrArg Prod.snd a6
  have shown {s : State T} (hs : s ∈ st :: tr) (e : s.Knows D a.tagKey) : a.tagKey ∈ s.logs.shown := by
    rw [form] at e ⊢
    simp only [State.Knows, knows, decide_eq_true_eq] at e
    exact e.resolve_right fun e => h.kept_hidden hH f.named (mem_sdiff.2 ⟨f.mem_all o, g⟩) (a5 ▸ (h.before hs).knows e)
  intro kn
  obtain ⟨x, s₀, s₁, pre, i, -, b, d⟩ := h.shown_first (.head _) (shown (.head _) kn)
  obtain (d | ⟨_, _, ⟨_, d | d⟩ | ⟨_, _, d⟩⟩) | ⟨_, _, d⟩ | ⟨q, m, r', l', a', run, out, d⟩ := d.forms i
  · exact b (shown i.old d)
  iterate 3 cases hH (Key.prf.inj (form.symm.trans d)).2
  · cases form.symm.trans d
  obtain ⟨-, -, -, -, ⟨c', b5⟩, b6⟩ := (h.fine ⟨s₀, i.old, run⟩).out l' a' out
  rcases d with ⟨d, -⟩ | ⟨gone, d | d⟩
  · cases form.symm.trans (d.trans b5)
  · cases hH (Key.prf.inj (form.symm.trans (d.trans (congrArg Prod.fst b6)))).2
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Word.tagKey.inj (hH (Key.prf.inj (form.symm.trans (d.trans (congrArg Prod.snd b6)))).2)).2.1
    cases e.symm.trans (i.ended h run gone)

theorem Run.Sent.step {i l y} (h : r.Sent D p i l y) : 3 ≤ r.step := by
  rcases h with h | ⟨_, _, -, h | h | h | h | h⟩ <;> omega
/-- Lemma 10 (c). A run that is alive and hears a valid tag from a line outside `C` hears the run of that line, on the same transcript and run key. -/
theorem Trace.hears (hH : Injective D.H) (h : Trace D C k (st :: tr)) (a : (st.place p).runs n = some r) (h2 : 2 ≤ r.step) {l s x} (hl : r.Good D l)
    (e : r.Hears D st s l x) : ∃ q m r', Was (st :: tr) q m r' ∧ r'.me = l ∧ r'.rid = r.rid ∧ r'.th = r.th ∧ r'.Sent D q s r.me x ∧
      r'.key D r.me = r.key D l := by
  obtain ⟨b, hb, c, hc, e⟩ := e
  obtain ⟨y, s₀, s₁, pre, i, -, f⟩ := h.tag_origin hH (.head _) (e.resolve_left (h.tagKey_hidden hH a hb hl))
  generalize e1 : b.tagKey = key at f; generalize e2 : Word.tag s l r.me r.th c.ct x = w at f
  cases f with
  | answer => cases e2
  | @run q m r' _ _ _ _ _ was sent out got =>
    obtain ⟨rfl, rfl, rfl, e3, -, rfl⟩ := Word.tag.inj e2
    have w : Was (st :: tr) q m r' := was.elim (fun e => ⟨_, i.new, e⟩) fun e => ⟨_, i.old, e⟩
    have h2' : 2 ≤ r'.step := by have := sent.step; omega
    have rid := (h.same_th hH (.head a) w h2 h2' e3).1
    exact ⟨q, m, r', w, rfl, rid.symm, e3.symm, sent, h.key_agree hH (.head a) w h2 h2' rid (((h.fine (.head a)).outs _).1 (by rw [hb]; rfl))⟩

end KeyMoves
