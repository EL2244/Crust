import Block.Active.Proof.Played.EngineMoves
/-! # Paths through the moves of a session -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.EngineWire.Played
open MoulinUnaided.EngineWire
open Moulin.Engine (distM)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function MoulinUnaided.Played
open MoulinBlock.Engine.Witness.Enter (Hops landed tagged sentOf crew exists_hops)
open Witness (view')
variable {G : Setup} {F : Face G} {Γ : Suite G} {W : Way F Γ} {h : Parties G} {u : Tab Γ} {D : Desk G} {t : Task G}
  {P : Name G × Echo → Coins G × Coin → Prop}
attribute [local irreducible] ZMod

theorem tagged_head {a : Run G} (r) : (tagged a r).head?.map (·.echo) = outEcho a.dg.1 a.party r ∧
    ∀ j, outEcho a.dg.1 a.party r = some .one → (tagged a r).head?.elim 0 (·.dealing j) = (sentOf r).dealing j := by
  rcases r with o | ⟨m, k⟩
  · exact ⟨rfl, nofun⟩
  · simp only [tagged, outEcho, sentOf, Sum.elim_inr]
    cases m.echo.filter (a.party ∈ ·.senders a.dg.1); exacts [⟨rfl, nofun⟩, ⟨rfl, fun _ _ => rfl⟩]
theorem mids_run {c i} {p : World G → Mid F (Seen G × World G)} {y l τ} (g : Mids W (p ⟨h.runs, [], [], []⟩) (some y, ⟨l, τ, [], []⟩)) :
    Mids W (h.run c i p) (some ⟨y.1, τ.head?.map (·.echo), fun j => τ.head?.elim 0 (·.dealing (some j))⟩,
      ⟨l, h.passed, update h.own c (τ.head?.elim 0 (·.dealing (some i)))⟩) := g.bind (.pure _)
theorem earlier_eq (h : Parties G) : earlier (view' h) = h.runs.countP fun a => a.Leads ∧ a.dg.1.to.isSome := by
  rw [earlier, view', List.countP_map]
  exact List.countP_congr fun a _ => by rw [comp_apply, decide_eq_true_iff, decide_eq_true_iff]; rfl
theorem play_start {j r} (ht : t.Ok) (hj : j ∈ (t.old ∪ t.new) \ G.C) (hc : h.runs.length < W.ρ.nb) (hm : D.matrices W.L W.s.W t = some W.s.W)
    (hR : (honest t.old).head? = some j ∧ t.to.isSome → earlier (view' h) < G.R ∧ earlier (view' h) < W.L.tries)
    (hr : Hops (crew (scene W.ρ W.s t) j) r) (hne : r ≠ .inl none) : ∃ x own,
    Go W (wire (Γ := Γ) W.L W.s.W (.start j t) D) h u (true, { D with first := update D.first h.runs.length (sentOf r).body })
      ⟨h.runs ++ [landed ⟨j, (t, []), x, 0, none, 0, none, none⟩ r], h.passed, own⟩ u := by
  obtain ⟨x, hx, hp⟩ : ∃ x, Hops (drawn j (W.ρ.lay t).block) (.inl x) ∧
      Hops (if j ∈ t.old then (scene W.ρ W.s t).party j x else newcomer j (t.to.getD 0) : Steps G _).run r := by
    by_cases ho : j ∈ t.old
    · rw [crew, if_pos (show j ∈ (scene W.ρ W.s t).t.old from ho), liftM_eq, run_lift_bind] at hr
      simp only [if_pos ho]; exact hr.quiet_bind (Quiet.drawn j)
    · rw [crew, if_neg (show j ∉ (scene W.ρ W.s t).t.old from ho)] at hr
      exact (exists_hops (Quiet.drawn j)).imp fun x hx => ⟨hx, by rwa [if_neg ho]⟩
  obtain ⟨y, hy, hs⟩ := mids_settle (W := W) (s := W.s) (l := h.runs ++ [⟨j, (t, []), x, 0, none, 0, none, none⟩]) (c := h.runs.length)
    (a := ⟨j, (t, []), x, 0, none, 0, none, none⟩) hp hne
  refine ⟨x, update h.own h.runs.length ((tagged ⟨j, (t, []), x, 0, none, 0, none, none⟩ r).head?.elim 0 (·.dealing (some j))),
    Go.bind (p := op .look) go_look ?_⟩
  rw [hm]
  dsimp only
  rw [if_pos fun c => (hR c).2]
  have : Mids W (answer W.ρ W.s (real W.ρ W.s) (.start j t) ⟨h.runs, [], [], []⟩) (some y, ⟨h.runs ++
      [landed ⟨j, (t, []), x, 0, none, 0, none, none⟩ r], tagged ⟨j, (t, []), x, 0, none, 0, none, none⟩ r, [], []⟩) := by
    rw [answer, if_pos ⟨ht, hj, hc, fun c => earlier_eq h ▸ (hR c).1⟩]
    refine Mids.bind (a := .inl x) ?_ (by
      by_cases q : (honest t.old).head? = some j
      · simpa [real, q, (mem_sdiff.1 ((mem_sort _).1 (List.mem_of_mem_head? q))).1] using hs
      · simpa [q] using hs)
    rw [show (real (F := F) W.ρ W.s).exact h.runs.length = false from rfl, Bool.and_false]; exact mids_advance hx
  refine Go.bind (go_op (mids_run this)) ?_
  simp only [view', List.length_map, hy]
  exact .pure _
theorem Go.mapM' {ι β : Type} {f : ι → Code F Γ β} {v : ι → β} : ∀ (l : List ι) u, Flat u P →
    (∀ x ∈ l, ∀ u, Flat u P → ∃ u', Go W (f x) h u (v x) h u' ∧ Flat u' P) → ∃ u', Go W (l.mapM f) h u (l.map v) h u' ∧ Flat u' P
  | [], u, hz, _ => ⟨u, .pure _, hz⟩
  | x :: l, u, hz, g => by
    obtain ⟨z₁, g1, h1⟩ := g x (by simp) u hz
    obtain ⟨z₂, g2, h2⟩ := Go.mapM' l z₁ h1 fun y m => g y (by simp [m])
    exact ⟨z₂, by rw [List.mapM_cons]; exact g1.bind (g2.bind (.pure _)), h2⟩
theorem play_begin {c a ns} (hz : Flat u P) (ha : h.runs[c]? = some a) (dg : a.dg = (t, []))
    (hn : D.nonces c = none ∧ ns a.party = .inl c ∧ ∀ j k, ns j = .inl k → k < h.runs.length) : ∃ u', Flat u' P ∧
    Go W (wire (Γ := Γ) W.L W.s.W (.begin c ns) D) h u (some ⟨D.first c, List.replicate 8 0, [], []⟩,
      { D with nonces := update D.nonces c (some ns), listed := update D.listed c (List.replicate 8 0) }) h u' := by
  obtain ⟨u', g, hz'⟩ := Go.mapM' (W := W) (h := h) (v := fun _ => [0, 0]) (f := fun e : Echo => if a.party ∈ e.pieces t then
      (fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm y.2).val]) <$> prim (.toss (.commit ((t, ns), e) a.party)) else pure [0, 0])
      [Echo.one, .two, .three, .four] u hz fun e _ u hz => by
    split_ifs
    · obtain ⟨u', m, hz'⟩ := hz.commit ((t, ns), e) a.party
      exact ⟨u', by simpa using (go_toss (W := W) (h := h) m).map fun y : Piece × Γ.W => [y.1.val, (Γ.enc.symm y.2).val], hz'⟩
    · exact ⟨u, .pure _, hz⟩
  refine ⟨u', hz', Go.bind (p := op .look) go_look ?_⟩
  simp only [view', List.getElem?_map, ha, Option.map_some, dg, List.length_map]
  rw [if_pos hn]
  exact (g.map List.flatten).bind (.pure _)
theorem play_reply {c a cs e k ns} {r : Common G} {held sum tags} (hz : Flat u P) (hS : #(t.old ∪ t.new) ≤ 256)
    (ha : h.runs[c]? = some a) (hw : a.wait = some (e, k)) (dg : a.dg = (t, cs)) (ho : a.party ∈ (t.old ∪ t.new) \ G.C)
    (f : e ≠ none → Fine W (t, cs)) (f' : Fine W (t, r :: cs))
    (hn : D.nonces c = some ns) (h1 : r.nonces = ns) (h2 : Γ.fill t (bare r) = r) (h3 : r.aux a.party = D.listed c) (m : Party G → Dealt) (v)
    (ht : ∀ e' ∈ e, ∀ j ∈ (e'.senders t).erase a.party, tags j = (fl W (.inl (e', j, a.party, between j a.party (t, cs), r.aux j))).1)
    (hs : e = some .one → a.party ∈ t.new → sum = ∑ j ∈ t.old.erase a.party, (m j + (fl W (.inr (nameOf (t, cs), j, a.party))).2))
    (hl : Zero (t, cs)) (hv : ∀ e' ∈ e, (∀ v', P (nameOf (t, cs), e') v' → v' = v) ∧ P (nameOf (t, cs), e') v) {r'} {giv}
    (hg : giv = if e = some .one then if a.party ∈ t.new then ∑ j ∈ t.old.erase a.party, m j + (if a.party ∈ t.old then h.own c else 0) else 0
      else a.given) (hk : Hops (k ⟨r.body, held, giv, if a.party ∈ t.old ∧ e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0),
      if e = some .four then v.2 else 0, none⟩).run r') (hne : r' ≠ .inl none) :
    ∃ x D' y u', (outEcho t a.party r' = some .final → x = []) ∧ D'.nonces = D.nonces ∧ D'.listed = update D.listed c x ∧ Flat u' P ∧
      (outEcho t a.party r' = some .one → y = (sentOf r').dealing a.party) ∧ (∀ p, D.seeded p = some 0 → D'.seeded p = some 0) ∧
      (e = some .two → (honest t.old).head? = some a.party → ∀ ρ ∈ t.to, D'.seeded (ρ, earlier ((view' h).take c) + 1) = some 0) ∧
      Go W (wire (Γ := Γ) W.L W.s.W (.reply c r held sum tags) D) h u (some (expected W (t, r :: cs) a.party r' x), D')
        ⟨h.runs.set c (landed { a with dg := (t, r :: cs), given := giv } r'), h.passed, update h.own c y⟩ u' := by
  obtain ⟨i, d, x₀, f₀, rest, g₀, wait, kept⟩ := a
  dsimp only at *
  subst hw dg
  obtain ⟨v', y, u', hv', h0, hy, hz', g1⟩ : ∃ v' y u', (e ≠ none → e = some .four ∨ i ∈ t.old → v'.1 = v) ∧ (e = some .two → t.to.isSome → v'.2 = 0) ∧
      (e = some .one → i ∈ t.new → y = ∑ j ∈ t.old.erase i, m j) ∧ Flat u' P ∧ Go W (hear i (t, cs) r sum tags e) h u (some (v', y)) h u' := by
    rcases e with _ | e
    · exact ⟨_, _, u, fun c => absurd rfl c, nofun, nofun, hz, .pure _⟩
    · exact go_hear (d := (t, cs)) hz (f nofun) ho m v ht hs hl hv
  let a' : Run G := ⟨i, (t, r :: cs), x₀, f₀, rest, giv, some (e, k), kept⟩
  obtain ⟨w, hw, hm⟩ := mids_settle (W := W) (s := W.s) (l := h.runs) (c := c) (a := a') hk hne
  have th := tagged_head (a := a') r'
  obtain ⟨x, hx, g2⟩ := go_emit (W := W) (h := ⟨h.runs.set c (landed a' r'), h.passed,
    update h.own c ((tagged a' r').head?.elim 0 (·.dealing (some i)))⟩) (d := (t, r :: cs)) hz' f' ho (r := r') fun j => th.2 (some j)
  have ex : (expected W (t, r :: cs) i r' x).listed = x := by unfold expected; split <;> rfl
  let D₁ : Desk G := if e = some .two ∧ (honest t.old).head? = some i then t.to.elim D fun ρ =>
    { D with seeded := update D.seeded (ρ, earlier ((view' h).take c) + 1) (some v'.2) } else D
  have e1 : D₁.nonces = D.nonces ∧ D₁.listed = D.listed ∧ (∀ p, D.seeded p = some 0 → D₁.seeded p = some 0) ∧
      (e = some .two → (honest t.old).head? = some i → ∀ ρ ∈ t.to, D₁.seeded (ρ, earlier ((view' h).take c) + 1) = some 0) := by
    simp only [D₁]; split_ifs with q
    · rcases e' : t.to with _ | ρ
      · exact ⟨rfl, rfl, fun _ => id, fun _ _ => nofun⟩
      · rw [h0 q.1 (by rw [e']; rfl)]
        refine ⟨rfl, rfl, fun p s => ?_, fun _ _ _ c => by cases c; exact update_self ..⟩
        show update _ _ _ p = _
        rw [update_apply]; split_ifs; exacts [rfl, s]
    · exact ⟨rfl, rfl, fun _ => id, fun a b => (q ⟨a, b⟩).elim⟩
  refine ⟨x, { D₁ with listed := update D₁.listed c x }, _, u', hx, e1.1, by rw [e1.2.1], hz', th.2 _, e1.2.2.1, e1.2.2.2,
    Go.bind (p := op .look) go_look ?_⟩
  have fix : (if i ∈ t.old then Γ.fill t (bare { r with nonces := if cs = [] then ns else r.nonces })
      else { r with nonces := if cs = [] then ns else r.nonces }) = r := by
    rw [← h1, ite_self]; split_ifs; exacts [h2, rfl]
  simp only [view', List.getElem?_map, ha, Option.map_some, hn, fix, Option.bind_some]
  rw [if_pos ⟨h3, hS⟩]
  refine Go.bind g1 (Go.bind (a := some ⟨w.1, (tagged a' r').head?.map (·.echo), fun j => (tagged a' r').head?.elim 0 (·.dealing (some j))⟩)
    (h' := ⟨h.runs.set c (landed a' r'), h.passed, update h.own c ((tagged a' r').head?.elim 0 (·.dealing (some i)))⟩) (go_op ?_) ?_)
  · simp only [parties, ha, fix]
    have e2 : (if e = some .one then if i ∈ t.new then y + (if i ∈ t.old then h.own c else 0) else 0 else g₀) = giv := by
      rw [hg]; exact ite_congr rfl (fun q => ite_congr rfl (fun q' => by rw [hy q q']) fun _ => rfl) fun _ => rfl
    have e3 : (if i ∈ t.old ∧ e ∈ [some .one, some .two, some .three] then v'.1.1 else (0, 0, 1, 0)) =
        if i ∈ t.old ∧ e ∈ [some .one, some .two, some .three] then v.1 else (0, 0, 1, 0) := by
      split_ifs with q
      exacts [by rw [hv' (by rintro rfl; simp at q) (.inr q.1)], rfl]
    have e4 : (if e = some .four then v'.1.2 else 0) = if e = some .four then v.2 else 0 := by
      split_ifs with q
      exacts [by rw [hv' (by simp [q]) (.inl q)], rfl]
    rw [e2, e3, e4]
    exact mids_run hm
  · rw [hw, th.1]
    exact g2.bind (by rw [ex]; exact .pure _)
theorem play_pass {c a tags e} (hS : #(a.dg.1.old ∪ a.dg.1.new) ≤ 256) (ha : h.runs[c]? = some a) (f : Fine W a.dg)
    (ho : a.party ∈ (a.dg.1.old ∪ a.dg.1.new) \ G.C) (hl : a.Leads) (hk : a.kept.isSome) (hp : c ∉ h.passed) (he : World.entry W.ρ W.s ⟨h.runs, [], [], []⟩ a = some e)
    (ht : ∀ j ∈ (a.dg.1.old ∪ a.dg.1.new).erase a.party, tags j = (fl W (.inl (.final, j, a.party, between j a.party a.dg, []))).1) (v y log) :
    Walk (top W.g W.ok y) (((wire (F := F) (Γ := Γ) W.L W.s.W (.pass c v tags) D).via fun y => .ask (.inl y) .ret).serve (ground W.ρ W.s)
      (h, (N₀, u.1), u.2)) log ((some y, D), { h with passed := c :: h.passed }, (N₀, u.1), u.2) ((v, e) :: log) := by
  rw [wire, via_bind, serve_seq]
  refine Walk.bind (go_look (W := W) y log) ?_
  simp only [view', List.getElem?_map, ha, Option.map_some]
  rw [if_pos hS, via_bind, serve_seq]
  refine Walk.bind (go_tested (W := W) (e := .final) (x := fun _ => []) f ho ht y log) ?_
  dsimp only
  rw [if_pos trivial]
  refine Walk.bind (p := ground W.ρ W.s (.inl (.inl (.pass c v))) _) (a := (some y, { h with passed := c :: h.passed }, (N₀, u.1), u.2)) ?_ (.ret _ _)
  refine Walk.map (fun r : Option F.T × Parties G => (r.1, r.2, (N₀ (Γ := Γ), u.1), u.2)) (a := (some y, { h with passed := c :: h.passed })) ?_
  simp only [parties, ha]
  rw [if_pos ⟨hl, hk, hp⟩]
  simp only [real, he, Option.elim_some]
  exact .ask (some y) _ ⟨rfl, rfl⟩ (.ret _ _)
end MoulinBlock.EngineWire.Played
