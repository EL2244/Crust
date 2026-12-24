import MoulinUnaided.Proof.EngineWire.RelayMoves
import Moulin.Proof.Engine.BaseFlow
/-! # Paths through the moves of a key generation -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Common.Channels Moulin.Engine Classical Finset Function
open MoulinUnaided.Engine.Witness.Enter (Hops Stop landed tagged sentOf crew exists_hops)
variable {G : Setup} {Γ : Suite G} {ρ : Rules G} {s : Crs G} {L : Limits} {h : Parties G} {z : Tosses.State Γ.plan} {D : Desk G}
  {P : Echo → Coins G × Coin → Prop}
attribute [local irreducible] ZMod

abbrev made (L : Limits) (G : Setup) : Task G := ⟨.make L.first⟩
theorem sender (e : Echo) {j} (hj : j ∈ (made L G).old) : j ∈ e.senders (made L G) ∧ (e ≠ .final → j ∈ e.pieces (made L G)) := by
  cases e <;> exact ⟨by first | exact hj | exact mem_union_left _ hj, fun _ => hj⟩
theorem senders_eq (e : Echo) : e.senders (made L G) = (made L G).old := by cases e <;> first | rfl | exact union_self _
theorem tagged_head {a : Run G} (r) (ha : ∀ e : Echo, a.party ∈ e.senders a.dg.1) : (tagged a r).head?.map (·.echo) = echoOf r ∧
    ∀ j, echoOf r = some .one → (tagged a r).head?.elim 0 (·.dealing j) = (sentOf r).dealing j := by
  rcases r with o | ⟨m, k⟩
  · exact ⟨rfl, nofun⟩
  · rcases e : m.echo with _ | e' <;> simp [tagged, echoOf, e, Option.filter, ha, sentOf]
theorem mids_run {c i} {p : World G → Mid (Fc G) (Seen G × World G)} {y l τ} (g : Mids ρ (p ⟨h.runs, [], [], []⟩) (some y, ⟨l, τ, [], []⟩)) :
    Mids ρ (h.run c i p) (some ⟨y.1, τ.head?.map (·.echo), fun j => τ.head?.elim 0 (·.dealing (some j))⟩,
      ⟨l, h.passed, update h.own c (τ.head?.elim 0 (·.dealing (some i)))⟩) := g.bind (.pure _)
theorem play_start {j r} (ht : (made L G).Ok) (hj : j ∈ (made L G).old \ G.C) (hc : h.runs.length < ρ.nb)
    (hR : (honest (made L G).old).head? = some j → h.runs = []) (h0 : 0 < G.R) (hL : 0 < L.tries)
    (hr : Hops (crew (scene ρ s (made L G)) j) r) (hne : r ≠ .inl none) : ∃ x own,
    Go ρ s (wire (Γ := Γ) L s.W (.start j (made L G)) D) h z (true, { D with first := update D.first h.runs.length (sentOf r).body })
      ⟨h.runs ++ [landed ⟨j, (made L G, []), x, 0, none, 0, none, none⟩ r], h.passed, own⟩ z := by
  have ho := (mem_sdiff.1 hj).1
  rw [crew, if_pos (show j ∈ (scene ρ s (made L G)).t.old from ho), liftM_eq, run_lift_bind] at hr
  obtain ⟨x, hx, hp⟩ := hr.quiet_bind (Quiet.drawn j)
  obtain ⟨y, hy, hm⟩ := mids_settle (ρ := ρ) (s := s) (l := h.runs ++ [⟨j, (made L G, []), x, 0, none, 0, none, none⟩]) (c := h.runs.length)
    (a := ⟨j, (made L G, []), x, 0, none, 0, none, none⟩) hp hne
  refine ⟨x, update h.own h.runs.length ((tagged ⟨j, (made L G, []), x, 0, none, 0, none, none⟩ r).head?.elim 0 (·.dealing (some j))),
    Go.bind (p := op .look) go_look ?_⟩
  rw [show D.matrices L s.W (made L G) = some s.W from if_pos rfl]
  dsimp only
  rw [if_pos fun c => by rw [view', hR c.1]; exact hL]
  have : Mids ρ (answer ρ s (real ρ s) (.start j (made L G)) ⟨h.runs, [], [], []⟩) (some y, ⟨h.runs ++
      [landed ⟨j, (made L G, []), x, 0, none, 0, none, none⟩ r], tagged ⟨j, (made L G, []), x, 0, none, 0, none, none⟩ r, [], []⟩) := by
    rw [answer, if_pos ⟨ht, mem_sdiff.2 ⟨mem_union_left _ ho, (mem_sdiff.1 hj).2⟩, hc, fun c => by rw [hR c.1]; exact h0⟩]
    refine Mids.bind (a := .inl x) ?_ (by simpa [real, ho] using hm)
    rw [show (real (F := Fc G) ρ s).exact h.runs.length = false from rfl, Bool.and_false]; exact mids_advance hx
  refine Go.bind (go_op (mids_run this)) ?_
  simp only [view', List.length_map, hy]
  exact .pure _
theorem Go.mapM' {ι β : Type} {f : ι → Code (Fc G) Γ β} {v : ι → β} : ∀ (l : List ι) z, Flat z P →
    (∀ x ∈ l, ∀ z, Flat z P → ∃ z', Go ρ s (f x) h z (v x) h z' ∧ Flat z' P) → ∃ z', Go ρ s (l.mapM f) h z (l.map v) h z' ∧ Flat z' P
  | [], z, hz, _ => ⟨z, .pure _, hz⟩
  | x :: l, z, hz, g => by
    obtain ⟨z₁, g1, h1⟩ := g x (by simp) z hz
    obtain ⟨z₂, g2, h2⟩ := Go.mapM' l z₁ h1 fun y m => g y (by simp [m])
    exact ⟨z₂, by rw [List.mapM_cons]; exact g1.bind (g2.bind (.pure _)), h2⟩
theorem play_begin {c a ns} (hz : Flat z P) (ha : h.runs[c]? = some a) (dg : a.dg = (made L G, []))
    (hn : D.nonces c = none ∧ ns a.party = .inl c ∧ ∀ j k, ns j = .inl k → k < h.runs.length) : ∃ z', Flat z' P ∧
    Go ρ s (wire (Γ := Γ) L s.W (.begin c ns) D) h z (some ⟨D.first c, List.replicate 8 0, [], []⟩,
      { D with nonces := update D.nonces c (some ns), listed := update D.listed c (List.replicate 8 0) }) h z' := by
  obtain ⟨z', g, hz'⟩ := Go.mapM' (ρ := ρ) (s := s) (h := h) (v := fun _ => [0, 0]) (f := fun e : Echo => if a.party ∈ e.pieces (made L G) then
      (fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm y.2).val]) <$> prim (.toss (.commit ((made L G, ns), e) a.party)) else pure [0, 0])
      [Echo.one, .two, .three, .four] z hz fun e _ z hz => by
    split_ifs
    · obtain ⟨z', m, hz'⟩ := hz.commit ((made L G, ns), e) a.party
      exact ⟨z', by simpa using (go_toss (ρ := ρ) (s := s) (h := h) m).map fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm y.2).val], hz'⟩
    · exact ⟨z, .pure _, hz⟩
  refine ⟨z', hz', Go.bind (p := op .look) go_look ?_⟩
  simp only [view', List.getElem?_map, ha, Option.map_some, dg, List.length_map]
  rw [if_pos hn]
  exact (g.map List.flatten).bind (.pure _)
theorem play_reply {c a cs e k ns} {r : Common G} {held sum tags} (hz : Flat z P) (hC : Disjoint (made L G).old G.C) (hS : #(made L G).old ≤ 256)
    (ha : h.runs[c]? = some a) (hw : a.wait = some (e, k)) (dg : a.dg = (made L G, cs)) (ho : a.party ∈ (made L G).old)
    (hn : D.nonces c = some ns) (h1 : r.nonces = ns) (h2 : r.handle = 0) (h3 : r.aux a.party = D.listed c) (m : Party G → Dealt) (v)
    (ht : ∀ e' ∈ e, ∀ j ∈ (made L G).old.erase a.party, tags j = (flatStream Γ (.inl (e', j, a.party, between j a.party a.dg, r.aux j))).1)
    (hs : e = some .one → sum = ∑ j ∈ (made L G).old.erase a.party, (m j + (flatStream Γ (.inr (nameOf a.dg, j, a.party))).2))
    (hl : ∀ e', ∀ j ∈ (made L G).old, (Γ.plan.list (nameOf a.dg, e') (view e' a.dg) j).1 = 0) (hv : ∀ e' ∈ e, (∀ v', P e' v' → v' = v) ∧ P e' v) {r'} {giv}
    (hg : giv = if e = some .one then ∑ j ∈ (made L G).old.erase a.party, m j + h.own c else a.given)
    (hk : Hops (k ⟨r.body, held, giv, if e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0),
      if e = some .four then v.2 else 0, none⟩).run r') (hne : r' ≠ .inl none) :
    ∃ x D' y z', (echoOf r' = some .final → x = []) ∧ D'.nonces = D.nonces ∧ D'.listed = update D.listed c x ∧ Flat z' P ∧
      (echoOf r' = some .one → y = (sentOf r').dealing a.party) ∧
      Go ρ s (wire (Γ := Γ) L s.W (.reply c r held sum tags) D) h z (some (expected Γ (made L G, r :: cs) a.party r' x), D')
        ⟨h.runs.set c (landed { a with dg := (made L G, r :: cs), given := giv } r'), h.passed, update h.own c y⟩ z' := by
  have hC' : ∀ j ∈ (made L G).old ∪ (made L G).new, j ∉ G.C := fun j hj => disjoint_left.1 hC ((mem_union.1 hj).elim id id)
  obtain ⟨i, d, x₀, f₀, rest, g₀, wait, kept⟩ := a
  dsimp only at *
  subst hw dg
  obtain ⟨v', y, z', hv', hy, hz', g1⟩ := go_hear (ρ := ρ) (s := s) (h := h) (d := (made L G, cs)) (r := r) (tags := tags) (sum := sum)
    hz hC' ho ho m v (fun e' he j hj => ht e' he j (senders_eq e' ▸ hj)) hs (fun e' j hj => hl e' j ((mem_union.1 hj).elim id id)) hv
  let a' : Run G := ⟨i, (made L G, r :: cs), x₀, f₀, rest, giv, some (e, k), kept⟩
  obtain ⟨w, hw, hm⟩ := mids_settle (ρ := ρ) (s := s) (l := h.runs) (c := c) (a := a') hk hne
  have th := tagged_head (a := a') r' fun e => (sender e ho).1
  obtain ⟨x, hx, g2⟩ := go_emit (ρ := ρ) (s := s) (h := ⟨h.runs.set c (landed a' r'), h.passed,
    update h.own c ((tagged a' r').head?.elim 0 (·.dealing (some i)))⟩) (d := (made L G, r :: cs)) hz' hC' ho (r := r') fun j => th.2 (some j)
  have ex : (expected Γ (made L G, r :: cs) i r' x).listed = x := by unfold expected; split <;> rfl
  let D₁ : Desk G := if e = some .two ∧ (honest (made L G).old).head? = some i then (made L G).to.elim D fun ρ =>
    { D with seeded := update D.seeded (ρ, earlier ((view' h).take c) + 1) (some v'.2) } else D
  have e1 : D₁.nonces = D.nonces ∧ D₁.listed = D.listed := by simp only [D₁]; split_ifs <;> exact ⟨rfl, rfl⟩
  refine ⟨x, { D₁ with listed := update D₁.listed c x }, _, z', hx, e1.1, by rw [e1.2], hz', th.2 _, Go.bind (p := op .look) go_look ?_⟩
  have fix : Γ.fill (made L G) (bare { r with nonces := if cs = [] then ns else r.nonces }) = r := by
    rw [← h1, ite_self]; obtain ⟨_, _, _, _⟩ := r; cases h2; rfl
  simp only [view', List.getElem?_map, ha, Option.map_some, hn, if_pos ho, fix, Option.bind_some]
  rw [if_pos ⟨h3, by rwa [show (made L G).new = (made L G).old from rfl, union_self]⟩]
  refine Go.bind g1 (Go.bind (a := some ⟨w.1, (tagged a' r').head?.map (·.echo), fun j => (tagged a' r').head?.elim 0 (·.dealing (some j))⟩)
    (h' := ⟨h.runs.set c (landed a' r'), h.passed, update h.own c ((tagged a' r').head?.elim 0 (·.dealing (some i)))⟩) (go_op ?_) ?_)
  · simp only [parties, ha, fix, if_pos ho]
    have e2 : (if e = some .one then if i ∈ (made L G).new then y + h.own c else 0 else g₀) = giv := by
      rw [hg, if_pos (show i ∈ (made L G).new from ho)]; split_ifs with q
      exacts [by rw [hy q], rfl]
    have e3 : (if i ∈ (made L G).old ∧ e ∈ [some .one, some .two, some .three] then v'.1.1 else (0, 0, 1, 0)) =
        if e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0) := by
      simp only [ho, true_and]; split_ifs with q
      exacts [by rw [hv' (by rintro rfl; simp at q)], rfl]
    have e4 : (if e = some .four then v'.1.2 else 0) = if e = some .four then v.2 else 0 := by
      split_ifs with q
      exacts [by rw [hv' (by simp [q])], rfl]
    rw [e2, e3, e4]
    exact mids_run hm
  · rw [hw, th.1]
    exact g2.bind (by rw [ex]; exact .pure _)
theorem play_pass {c a tags kept out} (hC : Disjoint (made L G).old G.C) (hS : #(made L G).old ≤ 256) (ha : h.runs[c]? = some a)
    (dg : a.dg.1 = made L G) (hl : a.Leads) (hk : a.kept = some kept) (ho : kept.out = some out) (hp : c ∉ h.passed)
    (ht : ∀ j ∈ (made L G).old.erase a.party, tags j = (flatStream Γ (.inl (.final, j, a.party, between j a.party a.dg, []))).1) :
    ∃ h', Go ρ s (wire (Γ := Γ) L s.W (.pass c () tags) D) h z (some (), D) h' z := by
  refine ⟨{ h with passed := c :: h.passed }, Go.bind (p := op .look) go_look ?_⟩
  have u : a.dg.1.old ∪ a.dg.1.new = (made L G).old := by rw [dg]; exact union_self _
  simp only [view', List.getElem?_map, ha, Option.map_some]
  rw [if_pos (u ▸ hS)]
  refine Go.bind (go_tested (fun j hj => disjoint_left.1 hC (u ▸ hj)) fun j hj => ht j (u ▸ hj)) ?_
  rw [if_pos trivial]
  refine Go.map _ (go_op ?_)
  simp only [parties, ha]
  rw [if_pos ⟨hl, by simp [hk], hp⟩]
  refine Mids.bind (a := some ()) ?_ (.pure _)
  simp only [real, World.entry, hk, ho, Option.bind_eq_bind, Option.bind_some]
  rintro ⟨⟨⟩, c⟩
  have e (o) : (takes G).handOver () o ((), c) = pure (some (), (), c) := if_pos trivial
  exact Path.bind (a := (some (), (), c)) (by erw [show (later ρ.lay).around (.enter () _) ((), c) = _ from e _]; exact .ret _) (.ret _)
end MoulinUnaided.EngineWire.Witness
