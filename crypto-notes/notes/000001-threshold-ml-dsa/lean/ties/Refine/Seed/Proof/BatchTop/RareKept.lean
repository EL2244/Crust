import Refine.Seed.Proof.BatchTop.RareRoot
import Refine.Seed.Proof.BatchTop.Machine.Good

/-! # Where signed messages and noted posts come from -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}
open _root_.Refine.Seed.Batch.Proof (Formed)
open _root_.Refine.Seed.BatchTop.Proof.Machine (Good Setting bodyA)

variable {h : In (frame G).toCore Dig → Dig} {T : Posts} {Nm : Names st} {L M : List (Cell G)} {vk : Holder → Vk}
  {y : Y G} {g g' : Ghost G} {j : F} {b : List ℕ}

variable (h T Nm L) in
/-- Party j made a post of the step s in the batch β with the digest δ, and each reader of this batch reads its body. -/
def Honest (log : List (F × Ctx (τ G) × Body F (τ G))) (j : F) (β : Fin (st.f.val + 2)) (s : Step) (δ : Dig) : Prop :=
  ∃ (w : Member F (τ G)) (k : Ctx (τ G)) (u : Body F (τ G)) (x : Log.Message), w.batch = β ∧ w.out.card ≤ st.f.val ∧
    j ∈ committee st \ w.out ∧ (j, k, u) ∈ log ∧ Rooted h L (β, w.out) (w.squares.getD 0) s k ∧
    HeadOf h T Nm L s w (ctxDig Nm k) j x ∧ x.id = δ ∧ ∀ (r : Member F (τ G)) (x' : Log.Message),
      (s = .deal ∨ s = .state → r.out = w.out) → (s = .gatherKeys → r.squares.getD 0 = w.squares.getD 0) →
      x'.parts = x.parts → x'.body = x.body → bodyAt h r s j x' = u
variable (h T Nm L) in
/-- A lasting key signed a head that is no root of the phase. -/
def Outside (r : Holder × Msg) : Prop := r.1.2 = true ∧ ∃ c l u, (∀ v ∈ u, v < 256) ∧
  ¬ (c = dig st.sid ∧ u.getD 0 0 = 27) ∧ ∃ a ∈ tabCell G c l u, a ∈ L ∧ r.2.2 = Log.bytesOf (valOf h T Nm a)
variable (h T Nm L g) in
/-- P names the one post of each party, batch and step. -/
structure Made (P : F → ℕ → Step → Option Dig) : Prop where
  before : ∀ j β s, (P j β s).isSome →
    β < (g.σ.mem j).batch.val ∨ β = (g.σ.mem j).batch.val ∧ s.rank ≤ (g.σ.mem j).rank
  signed : ∀ r ∈ g.signed, r.2.1 = Log.context → Outside h T Nm L r ∨ ∃ β s δ, (r.1.2 = true ↔ s = .show) ∧
    r.2.2 = Log.bytesOf δ ∧ P r.1.1 β.val s = some δ ∧ Honest h T Nm L g.σ.log r.1.1 β s δ
variable (h T Nm L g) in
structure Known : Prop where
  made : ∃ P, Made h T Nm L g P
  spread : ∀ j ∈ parties st, ∀ k u, (j, k, .spread u) ∈ g.σ.log → ∃ o, .inl (.slice o) ∈ L ∧ u j = h (.slice o)
  noted : ∀ j s i, ∀ x ∈ (g.trail j).first s i, s.noted ∧ i ∈ committee st \ (g.σ.mem j).out ∧
    (i ∉ g.σ.exposed → ((i, false), (Log.context, Log.bytesOf x.id)) ∈ g.signed) ∧ ∃ k,
      (g.σ.mem j).seen s i = some (k, bodyAt h (g.σ.mem j) s i x) ∧
      Rooted h L ((g.σ.mem j).batch, (g.σ.mem j).out) 0 s k ∧ HeadOf h T Nm L s (g.σ.mem j) (ctxDig Nm k) i x

theorem Honest.mono {log log' j β s δ} (a : Honest h T Nm L log j β s δ) (e : ∀ a ∈ L, a ∈ M)
    (e' : ∀ a ∈ log, a ∈ log') : Honest h T Nm M log' j β s δ :=
  let ⟨w, k, u, x, a1, a2, a3, a4, a5, a6, a7⟩ := a; ⟨w, k, u, x, a1, a2, a3, e' _ a4, a5.mono e, a6.mono e rfl, a7⟩
theorem Outside.mono {r} (a : Outside h T Nm L r) (e : ∀ a ∈ L, a ∈ M) : Outside h T Nm M r :=
  let ⟨a0, c, l, u, a1, a2, v, a3, a4, a5⟩ := a; ⟨a0, c, l, u, a1, a2, v, a3, e v a4, a5⟩
theorem Known.same (k : Known h T Nm L g) (e : ∀ a ∈ L, a ∈ M) (h1 : g'.σ.mem = g.σ.mem) (h2 : g'.trail = g.trail)
    (h3 : g'.σ.log = g.σ.log) (h4 : g.σ.exposed ⊆ g'.σ.exposed) (h5 : ∀ r ∈ g.signed, r ∈ g'.signed)
    (h6 : ∀ r ∈ g'.signed, r ∈ g.signed ∨ (r.2.1 = Log.context → Outside h T Nm M r)) : Known h T Nm M g' := by
  obtain ⟨⟨P, p1, p2⟩, k2, k3⟩ := k
  refine ⟨⟨P, h1 ▸ p1, fun r hr c => (h6 r hr).elim (fun a => (p2 r a c).imp (·.mono e)
    fun ⟨β, s, δ, a1, a2, a3, a4⟩ => ⟨β, s, δ, a1, a2, a3, a4.mono e fun _ => h3 ▸ id⟩) fun a => .inl (a c)⟩,
    fun j hj k u a => ?_, fun j s i x hx => ?_⟩
  · obtain ⟨o, a1, a2⟩ := k2 j hj k u (h3 ▸ a)
    exact ⟨o, e _ a1, a2⟩
  · rw [h2] at hx
    rw [h1]
    obtain ⟨a1, a2, a3, k, a4, a5, a6⟩ := k3 j s i x hx
    exact ⟨a1, a2, fun c => h5 _ (a3 fun d => c (h4 d)), k, a4, a5.mono e, a6.mono e rfl⟩

theorem outcome_out {m' o} (e : outcome T Nm vk j b y g = .moves m' o) : ¬ Closed vk j g.σ ∧
    (host y).out (unfiltered g.σ) j (inboxOf T Nm vk j b y g) = some (m', o) ∧
    _root_.Seed.Phase.round (host y).plan ((host y).tablesOf (g.σ.mem j) (inboxOf T Nm vk j b y g)) ((host y).env j)
      (g.σ.mem j) (inboxOf T Nm vk j b y g) = some (m', o) := by
  unfold outcome at e
  split_ifs at e with c1 c2
  split at e
  · cases e
  rename_i w
  cases e
  refine ⟨c1, w, ?_⟩
  have f : (host y).filtered (unfiltered g.σ) (inboxOf T Nm vk j b y g) = inboxOf T Nm vk j b y g :=
    Twins.filtered_inbox _
  obtain ⟨-, w⟩ := Option.ite_none_right_eq_some.1 w
  rwa [f] at w

theorem bodyA_eq (m : Member F (τ G)) (s l x) : bodyUp y.2.2.1 x.id l (bodyA T y m j s l x) = bodyAt y.2.2.1 m s l x :=
  congrArg _ (bodyOf_plain (Twins.part_nil ..) rfl (fun _ => rfl) (fun _ => rfl) ..)
theorem inbox_fst {m : Member F (τ G)} {known t s i k a} (e : (inbox T Nm vk known m t j b y).1 s i = some (k, a)) :
    k = contexts T Nm vk known m t j b y s ∧ ∃ x, postAt y.2.2.1 T Nm vk known m j b k s i = some x ∧
      a = gotUp y.2.2.1 T known m j s i x := by
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
  cases e
  exact ⟨rfl, x, hx, rfl⟩
theorem postAt_head (hb : ∀ v ∈ b, v < 256) (hl : b.length < 2 ^ 64) {m : Member F (τ G)} {known K s i x}
    (hc : ∀ a ∈ headCells h Nm m b K, a ∈ L) (e : postAt h T Nm vk known m j b (K s) s i = some x) :
    i ∈ committee st \ m.out ∧ HeadOf h T Nm L s m (ctxDig Nm (K s)) i x :=
  headOf_post (known := known) hb hl hc rfl (ctxDig_eq ..) (Option.ite_none_right_eq_some.1 e).2

/-- The parts of a round's cells. -/
theorem round_cells {c : Slice U8} (e : ∀ a ∈ cells T Nm vk y g (.round j c), a ∈ L) :
    let b := Rust.nats c.val; let m := g.σ.mem j; let t := g.trail j; let i := inboxOf T Nm vk j b y g
    (∀ a ∈ markCells G, a ∈ L) ∧ (∀ a ∈ ctxCells y m, a ∈ L) ∧
    (∀ a ∈ headCells y.2.2.1 Nm m b (contexts T Nm vk g.known m t j b y), a ∈ L) ∧ (∀ a ∈ inCells i, a ∈ L) ∧
    (∀ a ∈ heldCells y m, a ∈ L) ∧ (∀ a ∈ replayCells Nm y m i, a ∈ L) ∧
    (∀ a ∈ outCells T Nm y g.known m j (outcome T Nm vk j b y g), a ∈ L) ∧
    ∀ s, Rooted y.2.2.1 L (m.batch, m.out) (m.squares.getD 0) s (contexts T Nm vk g.known m t j b y s) := by
  simp only [cells, List.forall_mem_append] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩ := e
  exact ⟨e1, e2, e5, e6, e7, e8, e9, rooted_contexts e2 e3 e4⟩
theorem short (c : Slice U8) : (Rust.nats c.val).length < 2 ^ 64 := by
  have h2 : c.val.length ≤ Usize.max := c.property
  rw [Rust.nats, List.length_map]
  rcases Usize.bounds_eq with h | h <;> rw [h] at h2 <;> simp [U32.max_eq, U64.max_eq] at h2 <;> omega

/-- What a state of the round has noted: the trail's posts, or posts of the delivery. -/
theorem noted_grows {c : Slice U8} (k : Known y.2.2.1 T Nm L g) (gd : Good T Nm y j (g.σ.mem j) (g.trail j))
    (e : ∀ a ∈ L, a ∈ M) (hc : ∀ a ∈ cells T Nm vk y g (.round j c), a ∈ M) {n : Member F (τ G)}
    (gr : Grows (host y).plan (inboxOf T Nm vk j (Rust.nats c.val) y g) (g.σ.mem j) n) {s i x}
    (hx : ((g.trail j).first s i <|> if (n.seen s i).isSome then postAt y.2.2.1 T Nm vk g.known (g.σ.mem j) j
      (Rust.nats c.val) (contexts T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y s) s i else none) = some x) :
    s.noted ∧ i ∈ committee st \ n.out ∧ (i ∉ g.σ.exposed → ((i, false), (Log.context, Log.bytesOf x.id)) ∈ g.signed ∨
      ∃ v, ((i, false), (Log.context, Log.bytesOf x.id), v) ∈
        passed T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y) ∧ ∃ k,
      n.seen s i = some (k, bodyAt y.2.2.1 n s i x) ∧ Rooted y.2.2.1 M (n.batch, n.out) 0 s k ∧
        HeadOf y.2.2.1 T Nm M s n (ctxDig Nm k) i x := by
  obtain ⟨-, -, c3, -, -, -, -, c8⟩ := round_cells hc
  rw [gr.batch, gr.out]
  rcases w : (g.trail j).first s i with _ | x₀ <;> rw [w] at hx
  · obtain ⟨v, hx⟩ := Option.ite_none_right_eq_some.1 hx
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 v
    obtain ⟨-, a2, -, a, a4, a5⟩ := (gr.new s i v hv).resolve_left (by rw [gd.unseen s i w]; nofun)
    obtain ⟨b1, x', b2, rfl⟩ := inbox_fst a4
    rw [b1] at b2
    obtain rfl : x' = x := Option.some.inj (b2.symm.trans hx)
    have hb := SessionTop.Proof.Cells.nats_byte c.val
    obtain ⟨d1, d2⟩ := postAt_head hb (short c) c3 b2
    refine ⟨a2, d1, fun _ => .inr (passed_of hb (short c) c3 b2).1, _, ?_, (c8 s).noted a2, d2.mono (fun _ => id) gr.out.symm⟩
    rw [hv, ← b1, bodyAt_out gr.out a2, ← gotUp_fst (T := T) g.known j, ← a5]
  · cases hx
    obtain ⟨a1, a2, a3, k, a4, a5, a6⟩ := k.noted j s i x w
    exact ⟨a1, a2, fun c => .inl (a3 c), k, by rw [gr.old s i _ a4, bodyAt_out gr.out a1], a5.mono e,
      a6.mono e gr.out.symm⟩

theorem kept_round (ok : Ok G) {c : Slice U8} (k : Known y.2.2.1 T Nm L g) (hg : Inv g)
    (gd : Good T Nm y j (g.σ.mem j) (g.trail j)) {m' o} (eo : outcome T Nm vk j (Rust.nats c.val) y g = .moves m' o)
    (hm : ¬ Meets T Nm vk j (Rust.nats c.val) y g)
    (hf : ∀ u ∈ passed T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y, u.1.1 ∉ g.σ.exposed →
      (u.1, u.2.1) ∈ g.signed) (e : ∀ a ∈ L, a ∈ M) (hc : ∀ a ∈ cells T Nm vk y g (.round j c), a ∈ M)
    (h1 : g'.σ.mem = Function.update g.σ.mem j m')
    (h2 : g'.trail = Function.update g.trail j (trailTo T Nm vk g.known (g.σ.mem j) (g.trail j) j (Rust.nats c.val) y m'))
    (h3 : g'.σ.log = (o.map fun u => (j, u.1, u.2.1)).toList ++ g.σ.log) (h4 : g'.σ.exposed = g.σ.exposed)
    (h5 : g'.signed = (o.map fun u => let r := toSign y.2.2.1 T Nm g.known (g.σ.mem j) j m' u; (r.1, r.2.1)).toList ++
      g.signed) : Known y.2.2.1 T Nm M g' := by
  have hb := SessionTop.Proof.Cells.nats_byte c.val
  obtain ⟨-, -, er⟩ := outcome_out eo
  have rg := round_grows (hg.1 j).ranks er
  obtain ⟨-, -, -, -, -, -, c7, -⟩ := round_cells hc
  rw [eo] at c7
  have lg : ∀ a ∈ g.σ.log, a ∈ g'.σ.log := fun a w => h3 ▸ List.mem_append_right _ w
  have sg : ∀ a ∈ g.signed, a ∈ g'.signed := fun a w => h5 ▸ List.mem_append_right _ w
  have mj : g'.σ.mem j = m' := by rw [h1, Function.update_self]
  have mo : ∀ l ≠ j, g'.σ.mem l = g.σ.mem l := fun l w => by rw [h1, Function.update_of_ne w]
  obtain ⟨P, p1, p2⟩ := k.made
  have later : ∀ β s, (P j β s).isSome → β < m'.batch.val ∨ β = m'.batch.val ∧ s.rank ≤ m'.rank := fun β s w => by
    rcases rg with ⟨-, -, r, -⟩ | ⟨-, r, r', -⟩
    · have := p1 j β s w; omega
    · rw [r.batch]; exact (p1 j β s w).imp_right fun a => ⟨a.1, a.2.trans r'⟩
  refine ⟨?_, fun l hl k' u a => ?_, fun l s i x hx => ?_⟩
  · rcases o with _ | o
    · refine ⟨P, fun l β s w => ?_, fun r hr w => (p2 r (by rwa [h5] at hr) w).imp (·.mono e)
        fun ⟨β, s, δ, a1, a2, a3, a4⟩ => ⟨β, s, δ, a1, a2, a3, a4.mono e lg⟩⟩
      by_cases a : l = j
      · rw [a, mj]; exact later β s (a ▸ w)
      · rw [mo l a]; exact p1 l β s w
    obtain ⟨nl, gr, -, r⟩ := rg.resolve_left fun a => by cases a.2.1
    obtain ⟨r1, s, r2, r3, r4, -, -⟩ := r o rfl
    obtain ⟨s', b0, b1, b2, b3, b4, b5, b6⟩ := back ok hb (hg.1 j) eo hm
    obtain rfl : s = s' := Option.some.inj (r2.symm.trans b0)
    simp only [outCells, List.forall_mem_append] at c7
    generalize hd : headOf y.2.2.1 T g.known (g.σ.mem j) j m' o = u at b1 b2 b3 b4 b5 b6 c7
    obtain ⟨a, ha⟩ := postCell_some (h := y.2.2.1) (m := g.σ.mem j) (ctxDig Nm o.1) j.val b2
    have rk : m'.rank = s.rank := by rw [Member.rank, r2]; rfl
    have so := sound_moves ok.2.1 hb (hg.1 j) eo
    have act := so.ranks.act (by rw [rk]; cases s <;> decide)
    have mine : j ∈ committee st \ m'.out := by
      rw [gr.out]
      by_cases w : (g.σ.mem j).last = none
      · have := joined_first er w nl
        rwa [Machine.q_active] at this
      · exact (gd.joined w).2.2
    refine ⟨fun l β t => if l = j ∧ β = m'.batch.val ∧ t = s then some (valOf y.2.2.1 T Nm a) else P l β t,
      fun l β t w => ?_, fun r hr w => ?_⟩
    · split_ifs at w with a
      · rw [a.1, mj, a.2.1, a.2.2, rk]; exact .inr ⟨rfl, le_rfl⟩
      by_cases a : l = j
      · rw [a, mj]; exact later β t (a ▸ w)
      · rw [mo l a]; exact p1 l β t w
    rw [h5] at hr
    rcases List.mem_cons.1 hr with rfl | hr
    · refine .inr ⟨m'.batch, s, valOf y.2.2.1 T Nm a, ?_, ?_, if_pos ⟨rfl, rfl, rfl⟩, m', o.1, o.2.1,
        ⟨valOf y.2.2.1 T Nm a, Log.digestsIn u (u.getD 1 0), u.drop (2 + 48 * u.getD 1 0), [], none, false⟩, rfl, act.2,
        mine, by rw [h3]; exact List.mem_cons_self, r3 ▸ rooted_context c7.1.1 s, ⟨u, ⟨b1, b3, a, ?_,
          c7.2 a (Option.mem_toList.2 ha), rfl⟩, (if_pos b4).symm, (if_pos ⟨b4, b5⟩).symm⟩, rfl, b6⟩
      · show (o.1 matches .sid) = true ↔ _
        rw [r3]
        cases s <;> simp [context]
      · show Log.bytesOf _ = _
        rw [ctxDig_eq, post_eq y.2.2.1 T Nm, hd, ha]; rfl
      · rw [postCell_out gr.out]; exact ha
    · refine (p2 r hr w).imp (·.mono e) fun ⟨β, t, δ, a1, a2, a3, a4⟩ => ⟨β, t, δ, a1, a2, ?_, a4.mono e lg⟩
      refine (if_neg fun ⟨d1, d2, d3⟩ => ?_).trans a3
      have := p1 _ _ _ (by rw [a3]; rfl)
      rw [d1, d2, d3, gr.batch] at this
      omega
  · rw [h3] at a
    rcases List.mem_append.1 a with a | a
    · obtain ⟨o, rfl, a'⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 a)
      obtain ⟨rfl, a2⟩ := Prod.mk.inj a'
      replace a := (Prod.mk.inj a2).2
      obtain ⟨-, -, -, r⟩ := rg.resolve_left fun a => by cases a.2.1
      obtain ⟨-, s, -, -, -, -, r⟩ := r o rfl
      simp only [outCells, List.forall_mem_append] at c7
      exact ⟨_, c7.1.2 _ (List.mem_map.2 ⟨j, hl, rfl⟩), by rw [r u a]; rfl⟩
    · obtain ⟨o, a1, a2⟩ := k.spread l hl k' u a
      exact ⟨o, e _ a1, a2⟩
  · rw [h4]
    by_cases a : l = j
    swap
    · rw [h2, Function.update_of_ne a] at hx
      rw [mo l a]
      obtain ⟨a1, a2, a3, k, a4, a5, a6⟩ := k.noted l s i x hx
      exact ⟨a1, a2, fun c => sg _ (a3 c), k, a4, a5.mono e, a6.mono e rfl⟩
    subst a
    rw [h2, Function.update_self, trailTo] at hx
    rw [mj]
    split at hx
    · cases hx
    rename_i nl
    obtain ⟨-, gr, -⟩ := rg.resolve_left fun a => nl a.1
    obtain ⟨a1, a2, a3, a4⟩ := noted_grows k gd e hc gr hx
    exact ⟨a1, a2, fun c => sg _ ((a3 c).elim id fun ⟨v, w⟩ => hf _ w c), a4⟩

theorem kept_moved (ok : Ok G) (k : Known y.2.2.1 T Nm L g) (hg : Inv g)
    (gd : ∀ j, Good T Nm y j (g.σ.mem j) (g.trail j)) {cert c} (hm : ¬ (moved T Nm vk y g cert c).met)
    (hf : ¬ (moved T Nm vk y g cert c).forged) :
    Known y.2.2.1 T Nm (cells T Nm vk y g c ++ L) (moved T Nm vk y g cert c) := by
  have e : ∀ a ∈ L, a ∈ cells T Nm vk y g c ++ L := fun _ => List.mem_append_right _
  have plain {g' : Ghost G} (h1 : g'.σ.mem = g.σ.mem) (h2 : g'.trail = g.trail) (h3 : g'.σ.log = g.σ.log)
      (h4 : g.σ.exposed ⊆ g'.σ.exposed) (h5 : g'.signed = g.signed) : Known y.2.2.1 T Nm (cells T Nm vk y g c ++ L) g' :=
    k.same e h1 h2 h3 h4 (fun _ => h5 ▸ id) fun _ a => .inl (h5 ▸ a)
  cases c with
  | game d =>
    simp only [moved]
    split_ifs with hc
    · exact plain rfl rfl rfl subset_rfl rfl
    cases d with
    | act a =>
      cases a with
      | round => exact absurd trivial hc
      | fix => exact absurd trivial hc
      | corrupt l =>
        obtain ⟨a1, a2, a3, -⟩ := corrupt_keeps (host y) g.σ l
        exact plain a1 rfl a2 a3 rfl
      | erase => exact plain rfl rfl rfl subset_rfl rfl
    | _ => exact plain rfl rfl rfl subset_rfl rfl
  | round j c =>
    simp only [moved] at hm hf ⊢
    split
    · exact plain rfl rfl rfl subset_rfl rfl
    · exact plain rfl rfl rfl subset_rfl rfl
    · exact plain rfl rfl rfl subset_rfl rfl
    rename_i m' o eo
    rw [eo] at hm hf
    have f : ¬ g.forged := fun a => hf (.inl a)
    obtain ⟨s1, s2, -⟩ := round_state (host y) (unfiltered g.σ) (outcome_out eo).2.1
    refine kept_round ok k hg (gd j) eo (fun a => hm (.inr ⟨f, a⟩)) (fun u a b => by_contra fun d => hf (.inr ⟨u, a, b, d⟩))
      e (fun _ => List.mem_append_left _) (s1.trans ?_) rfl s2 rfl ?_
    · exact congrArg (fun d => @Function.update _ _ d g.σ.mem j m') (Subsingleton.elim _ _)
    · simp only [asked, eo]
      cases o <;> rfl
  | fix d b =>
    simp only [moved]
    split_ifs <;> exact plain rfl rfl rfl subset_rfl rfl
  | sign l u r =>
    refine k.same e rfl rfl rfl subset_rfl (fun _ => List.mem_append_right _) fun a ha => ?_
    refine (List.mem_append.1 ha).symm.imp_right fun ha w => ?_
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 ha)
    obtain ⟨d, hv⟩ := Option.ite_none_right_eq_some.1 hv
    cases hv
    exact absurd w d.1
  | signPost l d i u r =>
    refine k.same e rfl rfl rfl subset_rfl (fun _ => List.mem_append_right _) fun a ha => ?_
    refine (List.mem_append.1 ha).symm.imp_right fun ha w => ?_
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 ha)
    obtain ⟨d', hv⟩ := Option.ite_none_right_eq_some.1 hv
    cases hv
    have t : tabCell G d i u = some _ := dif_pos d'.1
    refine ⟨rfl, d, i, u, d'.2.1, d'.2.2, _, t, List.mem_append_left _ (Option.mem_toList.2 t), ?_⟩
    dsimp only
    rw [tabled_eq y.2.2.1 T Nm, t]; rfl
  | _ => exact plain rfl rfl rfl subset_rfl rfl

end Refine.Seed.BatchTop.Proof.Cells
