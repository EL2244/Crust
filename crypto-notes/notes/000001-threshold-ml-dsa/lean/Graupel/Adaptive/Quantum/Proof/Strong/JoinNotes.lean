import Graupel.Adaptive.Quantum.Proof.Strong.JoinPick
/-! # The strong forms, the join: the notes above against the record below -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene
open Graupel.Adaptive.Strong (Note Taken Freed)
open Graupel.Falls.Wide.Steady (eagerExtra serve_message Cache)
open Graupel.Falls.Wide.Steady.Join (Bare noted code extra)
open Graupel.Release.Marks (Points)
variable {E : Evaluator} {G : Scene E} {m m' : Memory E} {s s' : Store E} {w w' : Scene.Left E} {t t' : Low} {p p' : Points}
  {n : List (Note E)}

variable (G) in
/-- Each listed attempt is freed in the memory, the noted point of an attempt is that of its streams, and each pick but that of
V has a note with this point. -/
structure Ghost (V : Party → Fixed E → Attempt → Seeds → Prop) (m : Memory E) (s : Store E) (p : Points) (n : List (Note E)) : Prop where
  freed : ∀ τ ∈ p.freed, ∃ (W : Content E), ∃ o v' a ct hs, τ = G.name W.toFixed a ∧ Closed m (.lock W o v' a ct hs) ∧
    ∀ k ∈ W.t.signers \ m.book.marked, ∃ y ∈ m.live k W.toFixed a, frees G.P G.κ y ((v' a).getD 0)
  point : ∀ {B a H}, m.settled B a = some H → ∃ (W : Content E) (e : Party → Rounded), (∀ k ∈ H, (m.tries k B a).asked.map (·.1) = some W) ∧
    (∀ k ∈ H, ∀ u, m.at' k B a = some u → ∃ v, s.stream u.2.1 = some v ∧ v.2 = e k) ∧
    (∀ k ∈ B.t.signers \ H, k ∈ m.book.marked ∧ ∃ v, Stays G.gs s.seals (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) v ∧ v.2 = e k) ∧
    p.point (G.name B a) = pointV G W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k)
  notes : ∀ k B a o c, (m.tries k B a).steered = some (o, some c) → V k B a o ∨ ∃ z, (k, B, a, o, z) ∈ n ∧ p.point (G.name B a) = some z
/-- A step keeps these facts, if the points of attempts with a fixed w stay, streams stay, and new entries come from locks. -/
theorem Ghost.step {V} (h : Ghost G (fun _ _ _ _ => False) m s p n) (z : G.Inv m w s t) (z' : G.Inv m' w' s' t') (st : Step G.P m m')
    (keep : Commit.Keeps s.seals s'.seals) (stream : ∀ k B a u, (m.settled B a).isSome → m.at' k B a = some u → s'.stream u.2.1 = s.stream u.2.1)
    (point : ∀ B a, (m.settled B a).isSome → p'.point (G.name B a) = p.point (G.name B a))
    (freed : ∀ τ ∈ p'.freed, τ ∈ p.freed ∨ ∃ l', Shut G.P m'.book τ l' ∧ Opens G t' τ l')
    (fresh : ∀ {B a H}, m'.settled B a = some H → m.settled B a = some H ∨ ∃ (W : Content E) (e : Party → Rounded),
      (∀ k ∈ H, (m'.tries k B a).asked.map (·.1) = some W) ∧ (∀ k ∈ H, ∀ u, m'.at' k B a = some u → ∃ v, s'.stream u.2.1 = some v ∧ v.2 = e k) ∧
      (∀ k ∈ B.t.signers \ H, k ∈ m'.book.marked ∧ ∃ v, Stays G.gs s'.seals (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) v ∧ v.2 = e k) ∧
      p'.point (G.name B a) = pointV G W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, e k))
    (picks : ∀ k B a o c, (m'.tries k B a).steered = some (o, some c) → V k B a o ∨ (m.tries k B a).steered = some (o, some c)) :
    Ghost G V m' s' p' n := by
  have r := z.good.grows st
  refine ⟨fun τ q => (freed τ q).elim (fun q => ?_) ?_, fun {B a H} q => (fresh q).elim (fun q => ?_) id, fun k B a o c q => ?_⟩
  · obtain ⟨W, o, v', a, ct, hs, e, cl, all⟩ := h.freed τ q
    exact ⟨W, o, v', a, ct, hs, e, cl.grows r, fun k u => let ⟨y, d, f⟩ := all k (sdiff_subset_sdiff Subset.rfl r.book.marked u); ⟨y, r.live d, f⟩⟩
  · rintro ⟨_, ⟨W, o, v', a, ct, hs, rfl, rfl, cl⟩, kp, e, all⟩
    refine ⟨W, o, v', a, ct, hs, rfl, cl, fun k u => ?_⟩
    obtain ⟨-, y, d⟩ := sent_live z'.good (cl.2 (sdiff_subset_sdiff Subset.rfl ((z'.good.pads.out _).trans inter_subset_left) u)) nofun
    obtain ⟨_, kp', -, -, e', -, c, S, τ, -, b, -⟩ := z'.live d
    cases e.symm.trans e'
    obtain ⟨d1, -, d3, -⟩ := z'.good.chain.live d
    refine ⟨y, d, ?_⟩
    have := all k (by rw [S, z'.flags.fallen]; exact u)
    rw [τ] at this
    rwa [frees, d1, d3, ← c, ← b]
  · obtain ⟨W, e, a1, a2, a3, a4⟩ := h.point q
    have st' := Option.isSome_of_mem q
    refine ⟨W, e, fun k l => ?_, fun k l u d => ?_, fun k l => ?_, (point B a st').trans a4⟩
    · obtain ⟨v, d, rfl⟩ := Option.map_eq_some_iff.1 (a1 k l); rw [(r.tries ..).asked v d]; rfl
    · obtain ⟨u', d', -⟩ := asked_at z.good (a1 k l)
      cases (r.at' d').symm.trans d
      rw [stream k B a u st' d']; exact a2 k l u d'
    · obtain ⟨i, v, b1, b2⟩ := a3 k l
      exact ⟨r.book.marked i, v, z'.tied.seals ▸ stays_on G.P z.sealed z'.sealed st z.good (z.tied.seals ▸ z'.tied.seals ▸ keep) i
        (z.tied.seals ▸ b1), b2⟩
  · refine (picks k B a o c q).imp_right fun q => ?_
    obtain ⟨y, d, e⟩ := (h.notes k B a o c q).resolve_left id
    refine ⟨y, d, (point B a ?_).trans e⟩
    have := z.picks.steered (Option.isSome_of_mem q)
    revert this; cases m.settled B a <;> simp
/-- A point that the record counts as spent is noted at the least honest signer of a freed attempt. -/
theorem Ghost.spent (h : Ghost G (fun _ _ _ _ => False) m s p n) (g : Good G.P m) {z} (q : p.Spent z) : ∃ k B a o, (k, B, a, o, z) ∈ n ∧
    Freed G.P G.κ m B a o ∧ IsLeast {j | j ∈ B.t.signers ∧ j ∉ m.book.marked} k := by
  obtain ⟨τ, l, e⟩ := q
  obtain ⟨W, o, v', a, ct, hs, rfl, cl, all⟩ := h.freed τ l
  have sent {k} (u : k ∈ W.t.signers \ m.book.marked) := cl.2 (sdiff_subset_sdiff Subset.rfl ((g.pads.out _).trans inter_subset_left) u)
  have ne : (W.t.signers \ m.book.marked).Nonempty := sdiff_nonempty.2 fun c =>
    let ⟨_, u⟩ := g.pads.used _ cl.1; let ⟨_, _, d⟩ := sent_live g u nofun
    ((g.slots.signer (g.chain.live d).2.2.2.2.1).2.trans (card_le_card c)).not_gt g.pads.few
  have k := min'_mem _ ne
  have i := (sent_live g (sent k) nofun).1
  simp only [Memory.input, Input.batch, Input.attempt, Input.masked, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at i
  obtain ⟨y, d, v, c, q⟩ := i
  obtain ⟨-, rfl, rfl, -⟩ := Input.lock.inj q
  obtain ⟨u, x, o, c', -, -, e3, rfl⟩ := Memory.live_eq.1 d
  obtain ⟨z', n', e'⟩ := (h.notes _ _ _ _ _ e3).resolve_left id
  cases e.symm.trans e'
  refine ⟨_, _, a, o, n', ⟨W, v.1, ct, hs, v.2, rfl, cl.1, (g.chain.closed c).2, fun j l => ⟨sent l, ?_⟩⟩, mem_sdiff.1 k,
    fun j l => min'_le _ j (mem_sdiff.2 l)⟩
  simpa only [(g.chain.closed c).2, Option.getD_some] using all j l
/-- The point that the layer noting computes, on the commitments c. -/
def noteV (G : Scene E) (c : Seals') (B : Fixed E) (a : Attempt) (o : Seeds) (x : Bodies) (μ : Bytes) : Option Bytes :=
  let y (k : Party) := readV G c (.w (B.rid G.P) a k) ((o a k).getD 0)
  if ∀ k ∈ B.t.signers, some (y k).1 = (x a).2 k then pointV G μ ((x a).1 - ∑ k ∈ B.t.signers, (y k).2.2) else none
/-- At a pick, this point is the one in the record. -/
theorem Ghost.picked {V} (h : Ghost G V m s p n) (z : G.Inv m w s t) {j B a o u W msg c} {v : Party → Stream} {c' : Seals'}
    (e : m.at' j B a = some u) (e' : (m.tries j B a).asked = some (W, msg)) (f : m.Free j)
    (pick : some c = steerV G.top G.P.T.A W.μ ((W.x a).1 - ∑ k ∈ B.t.signers, (v k).2))
    (all : ∀ k ∈ B.t.signers, Stays G.gs w.seals (.w (B.rid G.P) a k) (((W.x a).2 k).getD 0) (v k) ∧
      readV G c' (.w (B.rid G.P) a k) ((o a k).getD 0) = (((W.x a).2 k).getD 0, v k)) :
    (m.settled B a).isSome ∧ ∃ y, noteV G c' B a o W.x W.μ = some y ∧ p.point (G.name B a) = some y := by
  obtain ⟨-, l, -⟩ := z.streams e e' f fun k i => (all k i).1
  obtain ⟨H, st⟩ : ∃ H, m.settled B a = some H := by revert l; cases m.settled B a <;> simp
  rw [st] at l
  obtain ⟨W', d, a1, a2, a3, a4⟩ := h.point st
  obtain rfl : W' = W := Option.some.inj ((a1 j l).symm.trans (by rw [e']; rfl))
  have sum : ∑ k ∈ B.t.signers, (v k).2 = ∑ k ∈ B.t.signers, d k := sum_congr rfl fun k i => by
    by_cases c : k ∈ H
    · obtain ⟨y, b, q⟩ := asked_at z.good (a1 k c)
      obtain ⟨r, r1, r2⟩ := (if_pos (z.sealed.own b (by simpa only [q, Option.getD_some] using (all k i).1.1))).mp (z.sealed.w b).2
      obtain ⟨r', p1, p2⟩ := a2 k c y b
      have := (all k i).1.2
      rw [q, Option.getD_some, back_opened z.sealed.apart r1] at this
      rw [← this, ← r2 r' (z.tied.stream ▸ p1), p2]
    · obtain ⟨-, r, p1, p2⟩ := a3 k (mem_sdiff.2 ⟨i, c⟩)
      rw [← (all k i).1.2, ← z.tied.seals, p1.2, p2]
  refine ⟨Option.isSome_of_mem st, ?_⟩
  rw [a4, ← sum, noteV, if_pos fun k i => ?_, sum_congr rfl fun k i => congrArg (·.2.2) (all k i).2]
  · rw [steerV] at pick
    obtain ⟨i, q, -⟩ := Option.map_eq_some_iff.1 pick.symm
    exact ⟨_, congrArg (Option.map _) q, congrArg (Option.map _) q⟩
  · obtain ⟨x, q⟩ := Option.isSome_iff_exists.1 (((z.good.chain.asked e').2.2.1 k).2 i)
    exact (congrArg (some ·.1) (all k i).2).trans ((congrArg (fun o => some (o.getD 0)) q).trans q.symm)
/-- What a request shows of views and picks. -/
def Shows (G : Scene E) (m m' : Memory E) (s' : Store E) (p' : Points) : (x : Wide.Call E) → x.Reply → Prop :=
  let seen (m : Memory E) : Taken E := fun k B a => (m.tries k B a).asked.map fun w => (w.1.x, w.1.μ)
  fun
  | .ask j B x I _, r => seen m' = r.elim (seen m) fun μ k B' a => if k = j ∧ B' = B ∧ a ∈ I then some (x, μ) else seen m k B' a
  | .steer j B a o, r => seen m' = seen m ∧ ∀ c, r = some (some c) → ∃ y z, seen m j B a = some y ∧ noteV G s'.seals B a o y.1 y.2 = some z ∧
      p'.point (G.name B a) = some z
  | _, _ => seen m' = seen m
/-- The pick that a request adds. -/
def Adds : (x : Wide.Call E) → x.Reply → Party → Fixed E → Attempt → Seeds → Prop
  | .steer j B a o, r, k, B', a', o' => k = j ∧ B' = B ∧ a' = a ∧ o' = o ∧ ∃ c, r = some (some c)
  | _, _, _, _, _, _ => False
theorem sim_record {α β γ : Type} {Rel : α → β → Prop} {d : PMF α} {q : PMF γ} (f : γ → β) (h : Sim Rel d (q.map f)) :
    Sim (fun a c => a ∈ d.support ∧ c ∈ q.support ∧ Rel a (f c)) d q := fun F F' l => by
  refine (h.supp F (fun b => ⨅ c, ⨅ _ : c ∈ q.support ∧ f c = b, F' c) fun a b r => le_iInf₂ fun c v => l a c ⟨r.1, v.1, v.2 ▸ r.2⟩).trans ?_
  rw [avg_map]; exact avg_le_avg fun c v => iInf₂_le c ⟨v, rfl⟩
variable {w : Bare E} {l : List Bytes}
set_option maxRecDepth 4000 in
/-- One request, with the record below. -/
theorem step (x : Wide.Call E) (z : G.Inv m (noted w) s t) (d : ¬ Steady.Join.Dead m w) (h : Ghost G (fun _ _ _ _ => False) m s p n) (v : Cache) :
    Sim (fun a b => Steady.Join.Dead a.2.1 a.2.2.1 ∨ a.1 = b.1.1 ∧ (∃ f, b.1.2.1 = { a.2.1 with freed := f }) ∧ a.2.2.2 = b.1.2.2.2 ∧
        G.Inv a.2.1 (noted a.2.2.1) b.1.2.2.1 b.2.1 ∧ Ghost G (Adds x a.1) a.2.1 b.1.2.2.1 b.2.2 n ∧ Shows G m a.2.1 b.1.2.2.1 b.2.2 x a.1)
      (fixed G.left (Steady.serve G.P (code G) (extra G) x (m, w, v)))
      (lawWith (under G) (Steady.serve G.P G.codeR (eagerExtra G.P) x ({ m with freed := l }, s, v)) (t, p)) := by
  refine (sim_record _ (Sim.congr (Steady.Join.step (l := l) (Steady.Join.goals G) x z d v) rfl (forget G _ (t, p)).symm)).mono ?_
  rintro ⟨y, m', w', v'⟩ ⟨⟨_, _, s', _⟩, t', p'⟩ ⟨ua, ub, c | ⟨rfl, ⟨f, rfl⟩, rfl, z'⟩⟩
  · exact .inl c
  by_cases bad : m'.book.bad; · exact .inl (.inr (.inl bad))
  refine .inr ⟨rfl, ⟨f, rfl⟩, rfl, z', ?_⟩
  dsimp only at z' ⊢
  by_cases hx : x.isOra
  · cases x <;> try cases hx
    obtain ⟨e, k⟩ := (Only.map (free_oracle (N := fun _ _ => False) G.P _ s v _) (M := fun r => r.2 = ({ m with freed := l }, s, v))
      fun _ _ => rfl).noted _ _ ub
    obtain ⟨-, rfl, -⟩ : _ ∧ s' = s ∧ _ := by simpa only [Prod.mk.injEq] using e
    obtain rfl : m' = m := fixed_leaves (q := fun r : _ × Memory E × Bare E × Cache => r.2.1 = m) (leaves_map _ fun _ => rfl) _ ua
    exact ⟨h.step z z' .same (.refl _) (fun _ _ _ _ _ _ => rfl) (fun _ _ _ => congrFun k.point _)
      (fun τ q => (k.freed τ q).imp_right fun ⟨_, a, _⟩ => a.elim) .inl fun _ _ _ _ _ => .inr, rfl⟩
  rw [serve_message _ _ _ hx] at ua ub
  have left {q : x.Reply × Memory E → Prop} (k : Leaves (fun r => q (r.1, r.2.1)) ((code G).serve G.P x (m, w))) : q (y, m') :=
    fixed_leaves (q := fun r : x.Reply × Memory E × Bare E × Cache => q (r.1, r.2.1)) (leaves_bind (p := (code G).serve G.P x (m, w)) k
      fun r u => leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => u) _ ua
  have st : Step G.P m m' := left (q := fun r => Step G.P m r.2) (serve_step ..)
  replace ub := (congrArg (_ ∈ PMF.support ·) (lawWith_seq (under G) (G.codeR.serve G.P x ({ m with freed := l }, s)) _ (t, p))).mp ub
  obtain ⟨⟨⟨y', M, s₁⟩, w₁⟩, u₁, u₃⟩ := (PMF.mem_support_bind_iff ..).1 ub
  clear ub
  obtain ⟨⟨rfl, rfl, same, seals⟩, k₂⟩ := (rest_only (N := fun _ _ => False) G.P x (y', M, s₁) v).noted _ _ u₃
  dsimp only at same seals k₂
  have asked (n : ∀ j B x' I msg, x ≠ .ask j B x' I msg) := left (q := fun r => (fun k B a => (r.2.tries k B a).asked.map
    fun w => (w.1.x, w.1.μ)) = _) (tries_step G.P _ x hx m w (fun y => y.asked.map fun w => (w.1.x, w.1.μ)) (.inr n) (.inl fun _ _ => rfl)
      fun _ _ _ _ _ => rfl)
  have steered (n : ∀ j B a o, x ≠ .steer j B a o) k B a : (m'.tries k B a).steered = (m.tries k B a).steered :=
    congrFun₃ (left (q := fun r => (fun k B a => (r.2.tries k B a).steered) = _)
      (tries_step G.P _ x hx m w (·.steered) (.inl fun _ _ => rfl) (.inr n) fun _ _ _ _ _ => rfl)) k B a
  have calm (nx : ∀ W a, x ≠ .settle W a) {V} (picks : ∀ k B a o c, (m'.tries k B a).steered = some (o, some c) →
      V k B a o ∨ (m.tries k B a).steered = some (o, some c)) : p'.point = p.point ∧ Ghost G V m' s' p' n := by
    obtain ⟨N, o⟩ := serve_only s { m with freed := l } G x hx nx
    obtain ⟨⟨same', shut⟩, k₁⟩ := o.noted _ _ u₁
    have q := k₂.point.trans k₁.point
    refine ⟨q, h.step z z' st (same'.trans same).1 (fun _ _ _ _ _ _ => congrFun (same'.trans same).2 _) (fun _ _ _ => congrFun q _)
      (fun τ u => ((k₂.freed τ u).resolve_right fun ⟨_, a, _⟩ => a) |> fun u => (k₁.freed τ u).imp_right fun ⟨l', a, kp, b, c⟩ =>
        ⟨l', shut τ l' a, kp, k₂.kept ▸ b, fun j i => c j (sdiff_subset_sdiff Subset.rfl k₂.fallen i)⟩)
      (fun q => .inl (left (q := fun r => r.2.settled = m.settled) (settled_step G.P _ x hx m w nx) ▸ q)) picks⟩
  cases x
  case ora => exact absurd rfl hx
  case ask j B x I msg => exact ⟨(calm nofun fun k B a o c q => .inr (steered nofun k B a ▸ q)).2, funext₃ (left (q := fun r => ∀ k B' a,
      (r.2.tries k B' a).asked.map (fun w => (w.1.x, w.1.μ)) = (Option.elim r.1 (fun k B a => (m.tries k B a).asked.map fun w => (w.1.x, w.1.μ))
        fun μ k B' a => if k = j ∧ B' = B ∧ a ∈ I then some (x, μ) else (m.tries k B' a).asked.map fun w => (w.1.x, w.1.μ)) k B' a)
      (ask_leaves G.P _ m w j B x I msg))⟩
  case steer j B a o =>
    obtain ⟨q, g⟩ := calm nofun (V := Adds (.steer j B a o) y) fun k B' a' o' c u => (left (q := fun r => ∀ k B' a' v, (r.2.tries k B' a').steered =
      some v → (m.tries k B' a').steered = some v ∨ k = j ∧ B' = B ∧ a' = a ∧ v.1 = o ∧ r.1 = some v.2) (steer_leaves G.P _ m w j B a o) k B' a' _ u).symm.imp_left
        fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, _, e⟩
    refine ⟨g, asked nofun, ?_⟩
    rintro c rfl
    obtain ⟨u, W, msg, r, e, e', fr, pick, all⟩ := steer_out z j B a o (_, w₁.1)
      (forget G _ (t, p) ▸ (PMF.mem_support_map_iff ..).2 ⟨_, u₁, rfl⟩) _ rfl
    obtain ⟨-, y, b, b'⟩ := h.picked z e e' fr pick all
    exact ⟨(W.x, W.μ), y, congrArg (Option.map _) e', seals ▸ b, q ▸ b'⟩
  case settle W a =>
    refine ⟨?_, asked nofun⟩
    have picks k B a' o c (q : (m'.tries k B a').steered = some (o, some c)) := Or.inr (a := Adds (.settle W a) y k B a' o) (steered nofun k B a' ▸ q)
    have fr {τ} (q : τ ∈ p'.freed) : τ ∈ w₁.2.freed := (k₂.freed τ q).resolve_right fun ⟨_, a, _⟩ => a
    simp only [Code.serve] at u₁
    split_ifs at u₁ with g
    swap
    · obtain ⟨⟨-, e, rfl⟩, rfl⟩ : (_ ∧ ({ m' with freed := f } : Memory E) = _ ∧ s₁ = s) ∧ w₁ = (t, p) := by
        simpa only [Prod.mk.injEq] using (PMF.mem_support_pure_iff ..).1 u₁
      exact h.step z z' st same.1 (fun _ _ _ _ _ _ => congrFun same.2 _) (fun _ _ _ => congrFun k₂.point _) (fun τ q => .inl (fr q))
        (fun q => .inl (congrFun₂ (congrArg Memory.settled e) _ _ ▸ q)) picks
    rw [lawWith_map] at u₁
    obtain ⟨⟨s₂, w₂⟩, u₂, e₀⟩ := (PMF.mem_support_map_iff ..).1 u₁
    have e := congrArg (·.1.2.1) e₀
    obtain rfl : s₂ = s₁ := congrArg (·.1.2.2) e₀
    obtain rfl : w₂ = w₁ := congrArg (·.2) e₀
    obtain ⟨y₀, d₀, ea⟩ := Option.map_eq_some_iff.1 (g.2.2.2.1 _ (lead_mem g.2.2.1))
    obtain ⟨o1, o2, o3, val, e', o4, o5, o6, o7⟩ := settle_out (m := { m with freed := l }) (msg := y₀.2) rfl g.2.2.1 (d₀.trans (ea ▸ rfl)) _ _ u₂
    dsimp only at o1 o2 o3 o4 o7
    have r := z.good.grows st
    have new : m'.settled = update m.settled W.toFixed (update (m.settled W.toFixed) a (some (W.t.signers \ m.book.marked))) :=
      by have := congrArg Memory.settled e; exact this.symm
    have tries : m'.tries = m.tries := by have := congrArg Memory.tries e; exact this.symm
    have at' : m'.at' = m.at' := by have := congrArg Memory.at' e; exact this.symm
    have here : m'.settled W.toFixed a = some (W.t.signers \ m.book.marked) := by simp [new]
    have other {B a'} (q : (m.settled B a').isSome) : ¬ (B = W.toFixed ∧ a' = a) := by rintro ⟨rfl, rfl⟩; simp [show m.settled _ _ = _ from g.2.1] at q
    refine h.step z z' st (o1 ▸ same.1) (fun k B a' u q d => ?_) (fun B a' q => (congrFun k₂.point _).trans (o3 _ fun c => ?_))
      (fun τ q => .inl (o2 ▸ fr q)) (fun {B a' H} q => ?_) picks
    · rw [same.2, o4]; exact (restream_at z.good d).trans (if_neg fun c => other q ⟨c.1, c.2.1⟩)
    · obtain ⟨c', rfl⟩ := Prod.mk.inj c
      obtain ⟨_, q'⟩ := Option.isSome_iff_exists.1 q
      exact other q ⟨batch_eq z'.good bad (Option.isSome_of_mem (r.settled _ _ _ q')) (Option.isSome_of_mem here) c', rfl⟩
    by_cases c : B = W.toFixed ∧ a' = a
    swap
    · refine .inl ?_
      by_cases c' : B = W.toFixed
      · subst c'; simpa [new, update_of_ne fun d => c ⟨rfl, d⟩] using q
      · simpa [new, update_of_ne c'] using q
    obtain ⟨rfl, rfl⟩ := c
    cases here.symm.trans q
    obtain ⟨W', _, _, _, fx⟩ := z'.picks.fix q
    obtain rfl : W' = W := Option.some.inj ((fx.view _ (lead_mem g.2.2.1)).symm.trans (tries ▸ g.2.2.2.1 _ (lead_mem g.2.2.1)))
    refine .inr ⟨W', e', fx.view, fun k i u d => ⟨_, ?_, o5 k i u (at' ▸ d)⟩, fun k i => ?_, ?_⟩
    · rw [same.2, o4]; exact (restream_at z.good (at' ▸ d)).trans (if_pos ⟨rfl, rfl, i⟩)
    · obtain ⟨b, _, b', -⟩ := fx.other k i
      exact ⟨b, _, ⟨z'.tied.seals ▸ b'.1, rfl⟩, by rw [o6 k i, seals, o1]⟩
    · rw [k₂.point, z.picks.mu (d₀.trans (ea ▸ rfl) : _ = some (W', y₀.2))]
      refine o7.resolve_left fun c => ?_
      have c₁ := z.flags.count; have c₂ := z'.flags.count
      have c₃ : m'.count = m.count + 1 := by have := congrArg Memory.count e; exact this.symm
      simp only [eagerExtra, pure_bind, reduceCtorEq, if_false, map_pure] at u₃
      cases (Prod.mk.inj ((PMF.mem_support_pure_iff ..).1 u₃)).2
      rw [c] at c₂; omega
  all_goals exact ⟨(calm nofun fun k B a o c q => .inr (steered nofun k B a ▸ q)).2, asked nofun⟩
end Graupel.Falls.Wide.Pointed
