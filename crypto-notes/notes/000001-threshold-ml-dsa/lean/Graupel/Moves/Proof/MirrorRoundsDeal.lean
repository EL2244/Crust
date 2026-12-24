import Graupel.Moves.Proof.MirrorRoundsTurn
/-! # Across resharing: an old signer deals its share of the key -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type}

/-- Two loops under two hosts, place by place. -/
theorem loops_lock {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → R x × σ} {h' : (x : Q') → τ → R' x × τ}
    (I : σ → τ → Prop) {Top : σ → Prop} (back : ∀ x s, Top (h x s).2 → Top s) : ∀ {n} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q' R' β}
    (T : Fin n → α → β → Prop), (∀ k s t, I s t → Top (go h (f k) s).2 →
      T k (go h (f k) s).1 (go h' (f' k) t).1 ∧ I (go h (f k) s).2 (go h' (f' k) t).2) → ∀ s t, I s t → Top (go h (each n f) s).2 →
    (∀ k, T k ((go h (each n f) s).1 k) ((go h' (each n f') t).1 k)) ∧ I (go h (each n f) s).2 (go h' (each n f') t).2
  | 0, _, _, _, _, _, _, a, _ => ⟨fun k => k.elim0, a⟩
  | n + 1, f, f', T, step, s, t, a, top => by
    simp only [each, go_bind, go_pure] at top ⊢
    obtain ⟨b, c⟩ := step 0 s t a (go_back back _ _ top)
    obtain ⟨d, e⟩ := loops_lock I back (fun k => T k.succ) (fun k => step k.succ) _ _ c top
    exact ⟨Fin.cases b d, e⟩
theorem oldNo_party {k : Number} (h : k.val < 128) : oldNo k.party = k := Fin.ext (by simp only [oldNo, Number.party, Fin.val_castAdd, Fin.val_ofNat]; omega)
theorem party_of_new (k : Party) : (newNo k).party = k :=
  Fin.ext (by have := k.2; simp only [newNo, Number.party, Fin.val_natAdd, Fin.val_ofNat]; omega)
theorem lt_new {me : Number} (h : me.val < 128) (k : Party) : me < newNo k := by
  rw [Fin.lt_def]; simp only [newNo, Fin.val_natAdd]; omega
theorem seat_of_new (q : Request L) (k : Party) : q.seat (newNo k) = (q.new, k) := by
  rw [Request.seat, party_of_new, if_neg (by simp [newNo])]
theorem points_eq {N T : ℕ} (v : Point) (u a : ByParty Point) (cell : Party → Point)
    (h : ∀ k : Party, if k.val < N then ∃ p, u k = some p ∧ (a k).getD (cell k) = p else u k = none) :
    let p (k : Party) : Point := if k.val < N then (a k).getD (cell k) else 0
    (fun k => if k ∈ low T ∨ N ≤ k.val then none else some (through T v p k + p k)) =
      fun i => if i ∈ low T then none else (u i).map (through T v (fun j => (u j).getD 0) i + ·) := by
  intro p
  have e : p = fun k => (u k).getD 0 := funext fun k => by
    have := h k
    simp only [p]; split_ifs at this ⊢
    exacts [by obtain ⟨_, c, rfl⟩ := this; rw [c]; rfl, by rw [this]; rfl]
  rw [e]; funext k
  have := h k
  by_cases n : k.val < N
  · rw [if_pos n] at this; obtain ⟨_, c, -⟩ := this
    simp only [not_le.2 n, or_false, c]; rfl
  · rw [if_neg n] at this; simp only [not_lt.1 n, or_true, if_true, this, Option.map_none, ite_self]

namespace Scene
variable {G : World E L kem} {X : Scene G} {s : Lane E L kem} {v' : Vault L kem} {m : Memory E L} {b : Base L}
/-- Code that reads no stream leaves the marks. -/
theorem go_marks {p : Reshare.Steps E L kem.CT α} (e : Every (fun x => ∀ r me k d a, x ≠ .key (.point r me k d a)) p) (s : Lane E L kem) :
    (go X.ask p s).2.2.1.inner = s.2.1.inner :=
  go_keeps (h := X.ask) (I := fun u => u.2.1.inner = s.2.1.inner) (fun x u q a => by
    cases x with
    | key y =>
      rw [ask_key]; split_ifs
      · refine (X.key_log ..).2.2.trans ?_
        cases y <;> first | exact a | exact (q _ _ _ _ _ rfl).elim
      · exact a
    | _ => exact a) e s rfl
/-- The record of runs changes, and it names the streams that waited. -/
theorem Lock.dealt {wait} (h : ({ X with wait := wait } : Scene G).Lock s (v', m, b)) {r : Deal.Record L} (fallen : r.fallen = b.r.fallen)
    (old : ∀ d, ∀ y ∈ b.r.runs d, ∃ y' ∈ r.runs d, y'.q = y.q ∧ y.shut ⊆ y'.shut)
    (new : ∀ g d lo hi, wait g d lo hi → s.2.1.Hidden g → X.wait g d lo hi ∨ ∃ y ∈ r.runs d, (lo.party, hi.party) ∈ y.shut ∧
      g.ends = ((y.q.old, lo.party), (y.q.new, hi.party)) ∧ X.Cov y.q.old ∧ X.Cov y.q.new) : X.Lock s (v', m, { b with r := r }) := by
  refine ⟨h.logs, { h.hold with
    tie := { h.hold.tie with point := fun g k d lo hi p e => (h.hold.tie.point g k d lo hi p e).imp_right ?_ }
    low := { h.hold.low with fallen := fun c => (congrFun fallen c).trans (h.hold.low.fallen c) } }⟩
  rintro (⟨a, c⟩ | ⟨y, a1, a2, a3, a4⟩)
  · exact (new g d lo hi a (h.hold.same.hidden ▸ c)).imp_left fun u => ⟨u, c⟩
  · obtain ⟨y', c1, c2, c3⟩ := old d y a1
    exact .inr ⟨y', c1, c3 a2, c2 ▸ a3, c2 ▸ a4⟩
/-- The blinds of a dealer lie in the table of blinds. Their tag was noted with the nonce. -/
theorem Lock.blinds (c : X.Set) (h : X.Lock s (v', m, b)) {fresh d tid} (inner : s.2.1.Inner (org s.2.1 X.i))
    (claim : v'.Claims (.coin X.i (org s.2.1 X.i)) ((s.2.1.ring X.i).held X.i.2) (.draw (oldNo X.i.2) fresh .nonce tid))
    (top : X.Top (X.ask (.key (.draw (oldNo X.i.2) fresh .blinds d)) s).2) :
    let y := X.ask (.key (.draw (oldNo X.i.2) fresh .blinds d)) s
    y.1 = G.D.tab (.deal (.inr (X.i, d, fresh))) ∧ X.Lock y.2 (v', m, b) := by
  have logs := h.logs_key (.draw (oldNo X.i.2) fresh .blinds d)
  have o : s.2.1.Hidden (.coin X.i (org s.2.1 X.i)) := ⟨h.hold.honest, h.hold.honest⟩
  have key : X.key (.draw (oldNo X.i.2) fresh .blinds d) s.2.1 = (G.D.tab (.deal (.inr (X.i, d, fresh))), s.2.1.note
      (.used (.coin X.i (org s.2.1 X.i)) ((s.2.1.ring X.i).held X.i.2) (.draw (oldNo X.i.2) fresh .blinds d) true)) := by
    have lt : (oldNo X.i.2).val < 128 := X.i.2.2
    simp only [Scene.key, store, if_pos lt, go_map, go_call, need, supply, Vault.read, Vault.label, if_true, if_pos o, eval_map, tabled,
      means, secret, inner, and_self, Vault.after, Vault.note, Bool.false_eq_true, if_false, update_eq_self]
    rfl
  intro y
  simp only [y]
  rw [top.key c]
  simp only [Mirror.ahead, key] at logs ⊢
  refine ⟨trivial, logs, { h.hold with same := ⟨(Vault.twin_note _ (by nofun)).symm.trans h.hold.same.toTwin, fun g k x u => ?_,
    fun g k x u => List.mem_cons_of_mem _ (h.hold.same.back g k x u)⟩ }⟩
  rcases List.mem_cons.1 u with u | u
  · cases u; exact claim.tag rfl
  · exact h.hold.same.covers g k x u
/-- The streams of a dealer toward the new parties. -/
theorem Lock.outward (c : X.Set) (h : X.Lock s (v', m, b)) (r) {me : Number} (lt : me.val < 128) (d N) (pad : Party → Bool)
    (inner : (s.2.1.inner d).getD (X.mark ∧ me.val < 128) = true)
    (wait : ∀ k : Party, k.val < N → ∀ g ∈ s.2.1.link X.i r (newNo k), X.wait g d me (newNo k))
    (top : X.Top (go X.ask (whenever (·.val < N) fun k => keys (.point r me (newNo k) d (pad k))) s).2) :
    let y := go X.ask (whenever (·.val < N) fun k => keys (.point r me (newNo k) d (pad k))) s
    ∃ a w γ, go (G.chore X.i X.ek X.mark) (each 128 fun k => if k.val < N then Common.call (Chore.known r me (newNo k) d (pad k))
        else pure none) (v', m, b) = (a, w, m, { b with gate := γ }) ∧ X.Lock y.2 (w, m, { b with gate := γ }) ∧
      ∀ k : Party, if k.val < N then ∃ p, y.1 k = some p ∧ (if ∃ g ∈ s.2.1.link X.i r (newNo k), s.2.1.Hidden g then
        a k = none ∧ p = G.D.tab (.deal (.inl (d, me.party, k))) else a k = some p) else y.1 k = none ∧ a k = none := by
  obtain ⟨a, ⟨γ, e1, e2⟩, -⟩ := loops_lock (h := X.ask) (h' := G.chore X.i X.ek X.mark) (Top := X.Top)
    (fun u t => (∃ γ, t.2 = (m, { b with gate := γ }) ∧ X.Lock u (t.1, m, { b with gate := γ })) ∧ u.2.1.link = s.2.1.link ∧
      u.2.1.fallen = s.2.1.fallen ∧ (u.2.1.inner d).getD (X.mark ∧ me.val < 128) = true) (fun x u q => q.back (X.ask_up x u))
    (f := fun k : Party => @ite _ (k.val < N) (propDecidable _) (some <$> keys (.point r me (newNo k) d (pad k))) (pure none))
    (f' := fun k => if k.val < N then Common.call (Chore.known r me (newNo k) d (pad k)) else pure none)
    (fun k y a => if k.val < N then ∃ p, y = some p ∧ (if ∃ g ∈ s.2.1.link X.i r (newNo k), s.2.1.Hidden g then
        a = none ∧ p = G.D.tab (.deal (.inl (d, me.party, k))) else a = some p) else y = none ∧ a = none)
    (fun k u ⟨t, _⟩ ⟨⟨γ, e1, e2⟩, e3, e4, e5⟩ q => by
      cases e1
      by_cases n : k.val < N
      swap; · simp only [if_neg n]; exact ⟨⟨rfl, rfl⟩, ⟨γ, rfl, e2⟩, e3, e4, e5⟩
      simp only [if_pos n, go_map, keys, go_call] at q ⊢
      have mn := min_eq_left (lt_new lt k).le; have mx := max_eq_right (lt_new lt k).le
      obtain ⟨w, γ', a, a1, a2, a3, a4⟩ := e2.known c r me (newNo k) d (pad k) e5 (by rw [mn, mx, e3]; exact wait k n) q
      have hid : u.2.1.Hidden = s.2.1.Hidden := funext fun _ => by simp only [Vault.Hidden, e4]
      rw [mn, mx, e3, hid, party_of_new] at a4
      rw [a1]
      exact ⟨⟨_, rfl, a4⟩, ⟨γ', rfl, a2⟩,
        (X.go_link (p := keys (.point r me (newNo k) d (pad k))) (every_call nofun) u).trans e3,
        (X.go_rest (keys (.point r me (newNo k) d (pad k))) u).1.trans e4, by rw [a3]; rfl⟩)
    s (v', m, b) ⟨⟨b.gate, rfl, h⟩, rfl, rfl, inner⟩ top
  exact ⟨_, _, γ, Prod.ext rfl (Prod.ext rfl e1), e2, a⟩
end Scene

namespace World
variable {G : World E L kem} {m : Memory E L} {b : Base L}
theorem deal_join (d q) : G.deal m b (.join d q) = ((), m, { b with r := if b.r.runs d = none ∧ q.Admits then
    { b.r with runs := update b.r.runs d (some ⟨q, fun _ => none, ∅, ∅, none⟩), names := d :: b.r.names } else b.r }) := rfl
theorem deal_deal {d j fresh known y} (e : b.r.runs d = some y) (ok : j ∈ y.q.signers \ b.r.fallen y.q.old ∧ b.r.held (y.q.old, j) ∧
    y.dealt j = none ∧ On (fun i => i.val < L.n y.q.new ∧ i ∈ b.r.fallen y.q.new) known) (moved : b.s.moved = 0) :
    G.deal m b (.deal d j fresh known) =
      let p (k : Party) : Point := if k.val < L.n y.q.new then (known k).getD (G.D.tab (.deal (.inl (d, j, k)))) else 0
      let v : Point := (lagrange y.q.signers j • b.s.share (y.q.old, j), Deal.worth (G.D.tab (.deal (.inr ((y.q.old, j), d, fresh)))))
      (some fun k => if k ∈ low (L.t y.q.new) ∨ L.n y.q.new ≤ k.val then none else some (through (L.t y.q.new) v p k + p k), m,
        { b with r := { b.r with runs := update b.r.runs d (some { y with
          dealt := update y.dealt j (some fresh)
          shut := y.shut ∪ {z : Party × Party | z.1 = j ∧ z.2.val < L.n y.q.new ∧ known z.2 = none} }) } }) := by
  have st (k) : eval G.D.ground (b.s.stream (fun z => (Wide.table (.deal z) : Low' L _)) d j k (known k)) =
      (known k).getD (G.D.tab (.deal (.inl (d, j, k)))) := by
    unfold Deal.Stock.stream; cases known k
    · simp only [Option.elim, eval_map, moved, Pi.zero_apply, add_zero]; rfl
    · rfl
  simp only [deal, Deal.serve, e, if_pos ok, Option.isSome_none, Bool.false_eq_true, if_false, eval_bind, eval_map, eval_each, eval_ite,
    eval_pure, st]
  rfl
end World
namespace Scene
variable {G : World E L kem} {X : Scene G} {s : Lane E L kem} {v' : Vault L kem} {m : Memory E L} {b : Base L}
/-- The dealing on both sides, once the tags have passed. -/
theorem Lock.dealer (c : X.Set) (h : X.Lock s (v', m, b)) (r) (o : Role L) (d) (cL cR : Core E L) {tid} (me : o.me = oldNo X.i.2)
    (seat : X.i = (o.q.old, X.i.2)) (inner : s.2.1.Inner (org s.2.1 X.i))
    (claim : v'.Claims (.coin X.i (org s.2.1 X.i)) ((s.2.1.ring X.i).held X.i.2) (.draw o.me o.fresh .nonce tid))
    (mark : (s.2.1.inner d).getD (X.mark ∧ o.me.val < 128) = true) (admits : o.q.Admits)
    (runs : ∀ y ∈ b.r.runs d, y.q = o.q ∧ y.dealt X.i.2 = none) (signer : X.i.2 ∈ o.q.signers \ b.r.fallen o.q.old) (held : b.r.held X.i)
    (links : ∀ k : Party, k.val < L.n o.q.new → (∀ g ∈ s.2.1.link X.i r (newNo k), g.ends = (X.i, o.q.new, k)) ∧
      ((o.q.new, k) ∉ s.2.1.fallen → (s.2.1.link X.i r (newNo k)).isSome))
    (fallen : ∀ k, k ∈ b.r.fallen o.q.new ↔ (o.q.new, k) ∈ s.2.1.fallen) (cov : X.Cov o.q.old ∧ X.Cov o.q.new) :
    let T := L.t o.q.new
    let p : Reshare.Steps E L kem.CT (Reply kem.CT × Core E L) := do
      let a ← keys (.draw o.me o.fresh .blinds d)
      let u ← whenever (·.val < L.n o.q.new) fun i => keys (.point r o.me (newNo i) d (i ∉ low T))
      (fun k => (.points (fun i => if i ∈ low T then none else (u i).map (through T (lagrange o.q.signers o.me.party • b.s.share X.i,
        fun l => blind (a l)) (fun j => (u j).getD 0) i + ·)) k, cL)) <$> o.tags r o.q.New d .dealt d
    let p' : Chores E L kem.CT (Reply kem.CT × Core E L) := do
      hand (.join d o.q)
      let v ← each 128 fun i => if i.val < L.n o.q.new then Common.call (Chore.known r o.me (newNo i) d (i ∉ low T)) else pure none
      let y ← hand (.deal d o.me.party o.fresh v)
      (fun k => (.points (y.getD fun _ => none) k, cR)) <$> Moves.own (o.tags r o.q.New d .dealt d)
    X.Top (go X.ask p s).2 → ∃ P k w γ ρ y, (go X.ask p s).1 = (.points P k, cL) ∧
      go (G.chore X.i X.ek X.mark) p' (v', m, b) = ((.points P k, cR), w, m, { b with r := ρ, gate := γ }) ∧
      X.Lock (go X.ask p s).2 (w, m, { b with r := ρ, gate := γ }) ∧ ρ.runs = update b.r.runs d (some y) ∧ ρ.held = b.r.held ∧
      ρ.lists = b.r.lists ∧ y.q = o.q ∧ (∀ j ≠ X.i.2, (y.dealt j).isSome → ∃ y₀ ∈ b.r.runs d, (y₀.dealt j).isSome) ∧
      y.added = (b.r.runs d).elim ∅ (·.added) ∧ y.weights = (b.r.runs d).bind (·.weights) := by
  intro T p p' top
  have lt : o.me.val < 128 := me ▸ X.i.2.2
  have party : o.me.party = X.i.2 := by rw [me]; exact Fin.ext (Nat.mod_eq_of_lt X.i.2.2)
  obtain ⟨ρ, y, e, e', q, dealt, same, added, weights⟩ : ∃ ρ y, G.deal m b (.join d o.q) = ((), m, { b with r := ρ }) ∧
      ρ.runs = update b.r.runs d (some y) ∧ y.q = o.q ∧ (y.dealt = (b.r.runs d).elim (fun _ => none) (·.dealt) ∧
      ∀ y₀ ∈ b.r.runs d, y = y₀) ∧ (ρ.held = b.r.held ∧ ρ.lists = b.r.lists ∧ ρ.fallen = b.r.fallen) ∧
      y.added = (b.r.runs d).elim ∅ (·.added) ∧ y.weights = (b.r.runs d).bind (·.weights) := by
    rw [World.deal_join]
    cases z : b.r.runs d with
    | none => exact ⟨{ b.r with runs := update b.r.runs d (some ⟨o.q, fun _ => none, ∅, ∅, none⟩), names := d :: b.r.names }, _,
        by rw [if_pos ⟨rfl, admits⟩], rfl, rfl, ⟨rfl, nofun⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    | some y => exact ⟨b.r, y, by rw [if_neg (by simp)], by rw [← z, update_eq_self], (runs y z).1, ⟨rfl, fun _ u => Option.some.inj u⟩,
        ⟨rfl, rfl, rfl⟩, rfl, rfl⟩
  have now : ρ.runs d = some y := by rw [e', update_self]
  have old (ρ' : Deal.Record L) {y'} (u : ρ'.runs = update b.r.runs d (some y')) (q' : y'.q = y.q) (sub : y.shut ⊆ y'.shut) (a) :
      ∀ y₀ ∈ b.r.runs a, ∃ y₁ ∈ ρ'.runs a, y₁.q = y₀.q ∧ y₀.shut ⊆ y₁.shut := fun y₀ z => by
    by_cases n : a = d
    · subst n; cases dealt.2 y₀ z; exact ⟨y', by rw [u, update_self]; rfl, q', sub⟩
    · exact ⟨y₀, by rw [u, update_of_ne n]; exact z, rfl, Set.Subset.rfl⟩
  simp only [p, p', go_bind, go_map] at top ⊢
  erw [World.go_hand, e]
  dsimp only
  have t₂ := top.back (X.go_up ..); have t₁ := t₂.back (X.go_up ..)
  rw [me] at claim
  obtain ⟨a₁, l₁⟩ := h.blinds c inner claim (d := d) (me ▸ t₁)
  have n₁ := X.go_link (p := keys (.draw o.me o.fresh .blinds d)) (every_call nofun) s
  have m₁ := go_marks (X := X) (p := keys (.draw o.me o.fresh .blinds d)) (every_call nofun) s
  have f₁ := (X.go_rest (keys (.draw o.me o.fresh .blinds d)) s).1
  rw [← me] at a₁ l₁
  change (go X.ask (keys (.draw o.me o.fresh .blinds d)) s).1 = _ at a₁
  change X.Lock (go X.ask (keys (.draw o.me o.fresh .blinds d)) s).2 _ at l₁
  generalize go X.ask (keys (.draw o.me o.fresh .blinds d)) s = s₁ at *
  let wait (g : Label L kem.CT) (a : Digest) (lo hi : Number) : Prop := X.wait g a lo hi ∨
    a = d ∧ lo = o.me ∧ ∃ k : Party, k.val < L.n o.q.new ∧ hi = newNo k ∧ g ∈ s.2.1.link X.i r (newNo k)
  have l₂ := (Lock.dealt (wait := X.wait) l₁ (r := ρ) same.2.2 (old ρ e' rfl Set.Subset.rfl) fun _ _ _ _ u _ => .inl u).wait (wait := wait)
    fun _ _ _ _ => .inl
  obtain ⟨known, w, γ, a₂, l₃, val⟩ := Lock.outward (X := { X with wait := wait }) ⟨c.1, c.2, c.3⟩ l₂ r lt d (L.n o.q.new) (fun i => i ∉ low T) (m₁ ▸ mark)
    (fun k n g u => .inr ⟨rfl, rfl, k, n, rfl, n₁ ▸ u⟩) t₂
  have f₂ := ((X.go_rest (whenever (·.val < L.n o.q.new) fun i => keys (.point r o.me (newNo i) d (i ∉ low T))) s₁.2).1).trans f₁
  have hid : s₁.2.2.1.Hidden = s.2.1.Hidden := funext fun _ => by simp only [Vault.Hidden, f₁]
  rw [show ({ X with wait := wait } : Scene G).ask = X.ask from rfl] at val l₃
  dsimp only at val a₂
  erw [a₂]
  rw [n₁, hid] at val
  generalize go X.ask (whenever (·.val < L.n o.q.new) fun i => keys (.point r o.me (newNo i) d (i ∉ low T))) s₁.2 = s₂ at *
  have shut (k : Party) (n : k.val < L.n o.q.new) : (∃ g ∈ s.2.1.link X.i r (newNo k), s.2.1.Hidden g) ↔ (o.q.new, k) ∉ s.2.1.fallen :=
    ⟨fun ⟨g, u, z⟩ => by have := z.2; rwa [(links k n).1 g u] at this, fun u => by
      obtain ⟨g, z⟩ := Option.isSome_iff_exists.1 ((links k n).2 u)
      exact ⟨g, z, by rw [Vault.Hidden, (links k n).1 g z]; exact ⟨h.hold.honest, u⟩⟩⟩
  have a₃ := World.deal_deal (G := G) (m := m) (b := { b with r := ρ, gate := γ }) (j := X.i.2) (fresh := o.fresh) (known := known) now
    ⟨by rw [q, same.2.2]; exact signer, by rw [q, ← seat, same.1]; exact held, by
      rw [dealt.1]; cases z : b.r.runs d; exacts [rfl, (runs _ z).2], fun k => by
      have := val k
      simp only [q, same.2.2, fallen]
      by_cases n : k.val < L.n o.q.new
      · rw [if_pos n] at this; obtain ⟨_, -, this⟩ := this
        split_ifs at this with z <;> rw [shut k n] at z
        exacts [by simp [this.1, z], by simp [this, n, not_not.1 z]]
      · rw [if_neg n] at this; simp [this.2, n]⟩ h.hold.tie.stock.1
  have l₄ := Lock.dealt l₃ (r := { ρ with runs := update ρ.runs d (some { y with
      dealt := update y.dealt X.i.2 (some o.fresh)
      shut := y.shut ∪ {z : Party × Party | z.1 = X.i.2 ∧ z.2.val < L.n y.q.new ∧ known z.2 = none} }) }) rfl
    (fun a y₀ z => by
      by_cases n : a = d
      · subst n; cases now.symm.trans z; exact ⟨_, update_self .., rfl, Set.subset_union_left⟩
      · exact ⟨y₀, (update_of_ne n ..).trans z, rfl, Set.Subset.rfl⟩)
    (fun g a lo hi u z => u.imp_right fun ⟨e1, e2, k, n, e3, e4⟩ => by
      subst e1 e2 e3
      have := val k
      rw [if_pos n] at this; obtain ⟨_, -, this⟩ := this
      rw [if_pos ⟨g, e4, by simpa only [Vault.Hidden, f₂] using z⟩] at this
      refine ⟨_, update_self .., .inr ⟨party, by rw [party_of_new, q]; exact n, by rw [party_of_new]; exact this.1⟩, ?_, q ▸ cov⟩
      rw [(links k n).1 g e4, party, party_of_new, q, ← seat])
  obtain ⟨w', γ', a₄, l₅⟩ := l₄.own c (soft_tags r o o.q.New d .dealt d) top
  erw [World.go_hand, party, a₃]
  dsimp only
  erw [a₄]
  refine ⟨_, _, w', γ', _, _, rfl, ?_, l₅, (congrArg (update · d _) e').trans (update_idem ..), same.1, same.2.1, q, fun j n u => ?_, added, weights⟩
  · rw [show (y.q.old, X.i.2) = X.i by rw [q]; exact seat.symm]
    simp only [q, a₁, Option.getD_some]
    refine congrArg (fun P => ((Reply.points P _, cR), _)) (points_eq _ _ _ _ fun k => ?_)
    have := val k
    split_ifs at this ⊢ with n
    · obtain ⟨_, u, z, rfl⟩ := this; exact ⟨_, u, by rw [z, party]; rfl⟩
    · obtain ⟨_, u, z⟩ := this; exact ⟨_, u, by rw [z]; rfl⟩
    · exact this.1
  · dsimp only at u; rw [update_of_ne n, dealt.1] at u
    cases z : b.r.runs d <;> rw [z] at u
    · cases u
    · exact ⟨_, rfl, u⟩
end Scene
namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {z : Seed} {k o d}
/-- Round 3 of a run that moves a sharing of the key. -/
theorem Starts.dealing (S : G.Starts Γ s t i run (.inr (.inr (.tags k))) z) (e : (t.h.core i).runs run = .joined o d)
    (u : s.g.marks.of i o.me d = true) : G.Ends Γ s t i run (.inr (.inr (.tags k))) z := by
  let x : Input' L kem := .inr (.inr (.tags k))
  let X := G.scene s i run x z
  have c : X.Set := S.set _
  have D := S.rel.deals
  have eL : (s.g.core i).runs run = .joined o d := by rw [S.stage, e]; rfl
  have eL' : (coreL s i x).runs run = .joined o d := eL
  have eR : (coreR s t i x).runs run = .joined o d := e
  have hL : G.walk s i run x z = _ := walk_msg (.tags k)
  have hR : G.work s t i run x z = _ := S.work_lean rfl (by rw [e]; rfl) u
  have top : X.Top (go X.ask (advance (coreL s i x) run (.tags k)) (lane s x)).2 := by have := S.top (fun _ _ _ _ => False); rw [hL] at this; exact this
  have keys : (G.walk s i run x z).2.2.1.origin i = s.v.origin i ∧ ((G.walk s i run x z).2.2.1.ring i).held = (s.v.ring i).held := by
    rw [hL]
    refine X.go_held ?_ (lane s x)
    simp only [advance, show (coreL s i (.inr (.inr (.tags k)))).runs run = _ from eL']
    exact every_ite (fun _ => trivial) fun _ => every_bind (Scene.every_heard (by nofun) ..) fun _ => every_ite (fun _ =>
      every_bind (every_call nofun) fun _ => every_bind (Scene.every_whenever fun _ => every_call nofun) fun _ =>
        every_map _ (Scene.every_tags (by nofun) ..)) fun _ => trivial
  have stop {a w γ} (l : G.walk s i run x z = ((.inr .dropped, (coreL s i x).put run .idle), a))
      (r : G.work s t i run x z = ((.inr .dropped, (coreR s t i x).put run .idle, t.h.notes), w, t.m, { t.b with gate := γ }))
      (lock : X.Lock a (w, t.m, { t.b with gate := γ })) : G.Ends Γ s t i run x z :=
    S.turn (X := .idle) (X' := .idle) (w := w) (γ := γ) (by rw [r, l]; rfl) (by rw [l]; exact lock) (by rw [l]; rfl) rfl (by rw [l]; exact .stop)
      (.inl ⟨rfl, rfl⟩) keys nofun
  simp only [advance, lean] at hL hR top
  simp only [show (coreL s i (.inr (.inr (.tags k)))).runs run = _ from eL', show (coreR s t i (.inr (.inr (.tags k)))).runs run = _ from eR, eL']
    at hL hR top
  by_cases big : 128 ≤ o.me.val
  · rw [if_pos big] at hL hR; exact stop hL hR S.lock
  have lt : o.me.val < 128 := not_le.1 big
  rw [if_neg big] at hL hR top
  obtain ⟨w₁, γ₁, r₁, l₁⟩ := S.lock.own c (Scene.soft_heard run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k) top.first
  have k₁ := X.go_held (Scene.every_heard (by nofun) run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k) (lane s x)
  have n₁ := X.go_link (Scene.every_heard (by nofun) run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k) (lane s x)
  have m₁ := Scene.go_marks (X := X) (Scene.every_heard (by nofun) run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k) (lane s x)
  have f₁ := (X.go_rest (Role.heard run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k) (lane s x)).1
  have g₁ := X.chore_log (own (Role.heard run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k)) (t.h.vault, t.m, t.b)
  rw [go_bind] at hL hR top
  erw [r₁] at hR g₁
  generalize go X.ask (Role.heard run o (fun k => o.q.Old k ∨ o.q.New k) d .joined d k) (lane s x) = a₁ at *
  dsimp only at hR g₁
  by_cases ok : a₁.1
  swap; · rw [if_neg ok] at hL hR; exact stop hL hR l₁
  rw [if_pos ok] at hL hR top
  obtain ⟨tid, n, tr⟩ : Fits (Γ i run) (.joined o d) := eL ▸ S.sane.stage i run
  obtain ⟨seat, role, admits, has, -, -⟩ := S.sane.began i run _ tr
  have party : i.2 = o.me.party := congrArg (·.2) seat
  have seat' : i = (o.q.old, i.2) := Prod.ext ((congrArg (·.1) seat).trans (if_pos lt)) rfl
  have me : o.me = oldNo i.2 := by rw [party, oldNo_party lt]
  have holds : s.g.marks.holds i := by
    cases q : s.g.marks.runs d with
    | none => simp only [Marks.of, q, Option.getD_none, decide_eq_true_eq] at u; exact u.1
    | some a => exact (S.sane.marked i run _ tr d rfl (by simp only [Marks.of, q, Option.getD_some] at u; rw [q, u])).2.2 lt
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (has lt)
  have share : (coreL s i x).held.elim 0 (·.secrets.share) = t.b.s.share i := by
    have := S.heldL; rw [if_pos holds, hp] at this
    obtain ⟨p', -, q⟩ := Option.map_eq_some_iff.1 this.symm
    show (s.g.core i).held.elim 0 _ = _
    rw [hp, ← q]; rfl
  have out : ∃ P tg, (G.walk s i run x z).1 = (.inr (.points P tg), (coreL s i x).put run .idle) := by
    rw [hL]; simp only [go_bind, go_map]; exact ⟨_, _, rfl⟩
  obtain ⟨_, _, out⟩ := out
  have core : (G.walk s i run x z).1.2 = { coreL s i x with held := (s.g.core i).held, runs := update (s.g.core i).runs run .idle } := by
    rw [out]; rfl
  have mk : (G.after s i run x z).2.g.marks = { s.g.marks with runs := update s.g.marks.runs d (some true) } := by
    rw [S.marks, out]; simp only [Marks.after, eL, S.seatL, u]
  have same : G.trails Γ s i run x z i run = Γ i run := by rw [S.trail core]; simp only [Ghost.after, update_self]
  obtain ⟨c₁, c₂, -⟩ := S.sane'.marked i run _ (same.trans tr) d rfl (by rw [mk]; exact update_self ..)
  have fallen (c) : t.b.r.fallen c = (t.m.book c).marked := S.rel.low.fallen c
  obtain ⟨P, tg, w, γ, ρ, y, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := l₁.dealer c run o d ((coreL s i x).put run .idle)
    ((coreR s t i x).put run .idle) (tid := tid) me seat'
    (by have := S.sane.holds i (has lt); rw [if_pos holds] at this
        simp only [Vault.Inner, org, m₁, k₁.1]; exact this)
    (by rw [org, k₁.1, k₁.2]; exact (S.rel.same.covers _ _ _ (S.sane.drawn i run _ tr lt)).mono g₁)
    (by rw [m₁]; exact S.sane.inner ▸ u) admits
    (fun y q => by
      obtain ⟨-, j, n, a, b1, b2, b3⟩ := D.runs d y q
      refine ⟨b3.symm.trans (S.sane.one j n i run d a b1 _ tr b2 rfl).1, by_contra fun r => ?_⟩
      obtain ⟨j, n, a, b1, b2, b3, b4⟩ := D.dealt d y q i.2 (Option.isSome_iff_ne_none.2 r)
      obtain ⟨rfl, rfl⟩ := (S.sane.one j n i run d a b1 _ tr b3 rfl).2 (b2.trans me.symm)
      exact nomatch b4.symm.trans eL)
    (mem_sdiff.2 ⟨party ▸ (role.resolve_right fun r => big r.1).2, by
      have := S.free.2; rw [show i.1 = o.q.old from congrArg (·.1) seat'] at this; exact fallen _ ▸ this⟩)
    ((D.held i).trans holds)
    (fun k q => by
      have := S.sane.link i run _ tr rfl (newNo k) ⟨(lt_new lt k).ne', .inl ⟨by simp [newNo], by rwa [party_of_new]⟩⟩
      rw [if_pos (lt_new lt k), seat_of_new] at this
      rw [n₁, f₁]; exact this)
    (fun k => by rw [f₁]; exact (fallen _ ▸ S.marked c₂).trans (S.sane.fallen _).symm) ⟨c₁, c₂⟩ (share ▸ top)
  erw [← share] at a1 a3
  erw [a2] at hR
  have right : G.work s t i run x z = (((G.walk s i run x z).1.1, (coreR s t i x).put run .idle, t.h.notes), w, t.m,
      { t.b with r := ρ, gate := γ }) := by rw [hR, hL]; erw [a1]
  have old {a} (n : a ≠ d) : ρ.runs a = t.b.r.runs a := by rw [a4, update_of_ne n]
  have now : ρ.runs d = some y := by rw [a4, update_self]
  refine S.finish (X' := .idle) right (by rw [hL]; exact a3) core rfl rfl (by rw [mk]; exact S.heldL) (.refl _) rfl rfl rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => .inl rfl) (fun _ => keys) (fun _ => S.linked (.refl _) rfl rfl rfl holds _) ?_
  rw [S.beyond, right]
  have up (a) (y₀) (q : y₀ ∈ t.b.r.runs a) : ∃ y' ∈ ρ.runs a, y'.added = y₀.added ∧ y'.weights = y₀.weights := by
    by_cases n : a = d
    · subst n; exact ⟨y, now, by rw [a9, q]; rfl, by rw [a10, q]; rfl⟩
    · exact ⟨y₀, (old n).trans q, rfl, rfl⟩
  refine S.deals core (fun _ => .inl rfl) nofun (fun a y₀ q => (up a y₀ q).imp fun _ r => ⟨r.1, r.2.1.ge⟩) (fun a y' q => ?_) (fun a q => ?_)
    (D.lists.imp fun K r => ⟨r.1, r.2.1.trans a6.symm, fun a q => by
      obtain ⟨y₀, b1, b2⟩ := r.2.2 a q; obtain ⟨y', b3, -, b4⟩ := up a y₀ b1; exact ⟨y', b3, b4 ▸ b2⟩⟩)
    ⟨fun j _ => ⟨congrFun a5 j, rfl⟩, by rw [mk]; exact (congrFun a5 i).trans (D.held i), by rw [mk]; exact D.name i⟩
    (fun a q b r f => .inl ⟨a, same ▸ q, r, rfl, .inl (f.resolve_right nofun)⟩) nofun
  · by_cases n : a = d
    swap
    · have q : y' ∈ t.b.r.runs a := (old n).symm.trans q
      exact ⟨.inl ⟨y', q, rfl⟩, fun _ r => .inl ⟨y', q, r⟩, fun _ r => .inl ⟨y', q, r⟩, fun _ r => .inl ⟨y', q, r, rfl⟩⟩
    subst n
    cases now.symm.trans q
    refine ⟨.inr ⟨by rw [mk]; exact update_self .., _, same.trans tr, rfl, a7.symm⟩, fun j r => ?_, fun j r => .inl ?_, fun v r => .inl ?_⟩
    · by_cases f : j = i.2
      exacts [.inr ⟨rfl, _, same.trans tr, f ▸ me, rfl⟩, .inl (a8 j f r)]
    · rw [a9] at r; revert r; cases t.b.r.runs a; exacts [nofun, fun r => ⟨_, rfl, r⟩]
    · rw [a10] at r; obtain ⟨y₀, b1, b2⟩ := Option.bind_eq_some_iff.1 r
      obtain ⟨-, j, n, g, b3, b4, b5⟩ := D.runs a y₀ b1
      exact ⟨y₀, b1, b2, (b5.symm.trans (S.sane.one j n i run a g b3 _ tr b4 rfl).1).trans a7.symm⟩
  · by_cases n : a = d
    exacts [.inr (n ▸ Option.isSome_of_mem now), .inl (by rw [mk] at q; exact (update_of_ne n ..).symm.trans q)]
end World
end Graupel.Reshare.Moves.Mirror
