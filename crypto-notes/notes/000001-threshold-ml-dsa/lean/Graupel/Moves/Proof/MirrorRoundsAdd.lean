import Graupel.Moves.Proof.MirrorRoundsTurn
/-! # Across resharing: a new party adds its points and sends its list, in a run that moves a sharing of the key -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Falls
open Graupel.Reshare.Moves.Wide (Memory Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type}

/-! ## Loops -/
section
variable {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} {h : (x : Q) → σ → R x × σ} {h' : (x : Q') → τ → R' x × τ}
/-- Two loops pass by pass, as long as the first one stays under Top. -/
theorem go_both (I : σ → τ → Prop) {Top : σ → Prop} (back : ∀ x s, Top (h x s).2 → Top s) : ∀ {n} {f : Fin n → Prog Q R α} {g : Fin n → Prog Q' R' β}
    (T : Fin n → α → β → Prop), (∀ k s t, I s t → Top (go h (f k) s).2 → T k (go h (f k) s).1 (go h' (g k) t).1 ∧ I (go h (f k) s).2 (go h' (g k) t).2) →
    ∀ s t, I s t → Top (go h (each n f) s).2 →
      (∀ k, T k ((go h (each n f) s).1 k) ((go h' (each n g) t).1 k)) ∧ I (go h (each n f) s).2 (go h' (each n g) t).2
  | 0, _, _, _, _, _, _, a, _ => ⟨fun k => k.elim0, a⟩
  | n + 1, f, g, T, step, s, t, a, top => by
    simp only [each, go_bind, go_pure] at top ⊢
    obtain ⟨b, c⟩ := step 0 s t a (go_back back _ _ top)
    obtain ⟨d, e⟩ := go_both I back (f := fun k => f k.succ) (g := fun k => g k.succ) (fun k => T k.succ) (fun k => step k.succ) _ _ c top
    exact ⟨fun k => Fin.cases b d k, e⟩
end
theorem party_old (j : Party) : (oldNo j).party = j := Fin.ext (by have := j.2; simp only [Number.party, oldNo, Fin.val_ofNat, Fin.val_castAdd]; omega)
theorem party_new (j : Party) : (newNo j).party = j := Fin.ext (by have := j.2; simp only [Number.party, newNo, Fin.val_ofNat, Fin.val_natAdd]; omega)
theorem new_party {k : Number} (h : 128 ≤ k.val) : newNo k.party = k :=
  Fin.ext (by have := k.2; simp only [Number.party, newNo, Fin.val_ofNat, Fin.val_natAdd]; omega)
theorem seat_new (q : Request L) {k : Number} (h : 128 ≤ k.val) : q.seat k = (q.new, k.party) := by simp only [Request.seat, if_neg (not_lt.2 h)]
theorem seat_old (q : Request L) (j : Party) : q.seat (oldNo j) = (q.old, j) := by
  simp only [Request.seat, party_old, if_pos (show (oldNo j).val < 128 from j.2)]
/-- Runs that were started on a request to reshare are at most the requests. -/
theorem started_le {F : Prims E L kem.CT} (w : Log (scheme F)) {K : List (Seat L × ℕ)} (nd : K.Nodup)
    (h : ∀ p ∈ K, ∃ a b c, w.Started p.1 p.2 (.reshare a b c)) : K.length ≤ requests w := by
  let f : Threshold.Event (scheme F) → Option (Seat L × ℕ) | .step i r (.inl (.reshare ..)) .. => some (i, r) | _ => none
  refine ((List.subperm_of_subset nd (l₂ := w.events.filterMap f) fun p u => ?_).length_le).trans ?_
  · obtain ⟨a, b, c, o, n, e⟩ := h p u
    exact List.mem_filterMap.2 ⟨_, e, rfl⟩
  · unfold requests
    induction w.events with
    | nil => exact le_rfl
    | cons e l ih =>
      rcases e with ⟨_, _, (_ | _ | _ | _ | _) | _, _, _⟩ | _ <;>
        first | exact ih.trans (Nat.le_add_left ..) | exact (Nat.succ_le_succ ih).trans_eq (Nat.add_comm _ 1)
namespace Scene
variable {G : World E L kem} {X : Scene G} {s : Lane E L kem} {v v' : Vault L kem} {m : Memory E L} {b b' : Base L}
theorem back_ask (x s) (h : X.Top (X.ask x s).2) : X.Top s := h.back (X.ask_up x s)
/-- A mark that is set stays. -/
theorem go_marked (p : Reshare.Steps E L kem.CT α) {d a} (s : Lane E L kem) (h : s.2.1.inner d = some a) : (go X.ask p s).2.2.1.inner d = some a := by
  induction p generalizing s with
  | ret a => exact h
  | draw p k ih => exact ih _ _ h
  | ask x k ih =>
    refine ih _ _ ?_
    cases x with
    | key y =>
      rw [ask_key]; split_ifs
      swap; · exact h
      dsimp only; rw [(X.key_log ..).2.2]
      clear ‹Trace.Alive ..› ih
      cases y
      case point _ _ _ rid _ =>
        by_cases c : d = rid
        · subst c; simp [Mirror.ahead, Vault.join, h]
        · simpa [Mirror.ahead, Vault.join, c] using h
      all_goals exact h
    | _ => exact h
theorem linkless_heard (r o P d n w t) : Every (fun x : Ask E L kem.CT => ∀ r me k d c, x ≠ .key (.link r me k d c)) (Role.heard r o P d n w t) :=
  every_heard (by nofun) ..
/-- The streams of a party with the parties that p marks. -/
theorem Lock.streams (c : X.Set) (h : X.Lock s (v', m, b)) (p : Party → Prop) (k : Party → Number) (pad : Party → Bool) (r me rid)
    (inner : s.2.1.inner rid = some true) (wait : ∀ j, p j → ∀ g ∈ s.2.1.link X.i r (k j), X.wait g rid (min me (k j)) (max me (k j)))
    (top : X.Top (go X.ask (whenever p fun j => keys (.point r me (k j) rid (pad j))) s).2) :
    let y := go X.ask (whenever p fun j => keys (.point r me (k j) rid (pad j))) s
    ∃ w γ a, go (G.chore X.i X.ek X.mark) (each 128 fun j => if p j then Common.call (Chore.known r me (k j) rid (pad j)) else pure none) (v', m, b) =
        (a, w, m, { b with gate := γ }) ∧ X.Lock y.2 (w, m, { b with gate := γ }) ∧
      ∀ j, if p j ∧ ¬ ∃ g ∈ s.2.1.link X.i r (k j), s.2.1.Hidden g then a j = y.1 j ∧ (a j).isSome else
        a j = none ∧ (p j → y.1 j = some (G.D.tab (.deal (.inl (rid, (min me (k j)).party, (max me (k j)).party))))) := by
  obtain ⟨a, ⟨-, -, -⟩, γ, e1, e2⟩ := go_both (h := X.ask) (h' := G.chore X.i X.ek X.mark) (Top := X.Top)
    (f := fun j => if p j then some <$> keys (.point r me (k j) rid (pad j)) else pure none)
    (g := fun j => if p j then Common.call (Chore.known r me (k j) rid (pad j)) else pure none)
    (fun u t => (u.2.1.link = s.2.1.link ∧ u.2.1.fallen = s.2.1.fallen ∧ u.2.1.inner rid = some true) ∧
      ∃ γ, t.2 = (m, { b with gate := γ }) ∧ X.Lock u (t.1, m, { b with gate := γ })) back_ask
    (fun j (y a : Option Point) => if p j ∧ ¬ ∃ g ∈ s.2.1.link X.i r (k j), s.2.1.Hidden g then a = y ∧ a.isSome else
      a = none ∧ (p j → y = some (G.D.tab (.deal (.inl (rid, (min me (k j)).party, (max me (k j)).party))))))
    (fun j u ⟨t, _⟩ ⟨⟨f1, f2, f3⟩, γ, e1, e2⟩ top => by
      cases e1
      by_cases q : p j
      swap; · simp only [q, if_false, false_and, go_pure]; exact ⟨⟨trivial, nofun⟩, ⟨f1, f2, f3⟩, γ, rfl, e2⟩
      simp only [q, if_true, true_and, go_map] at top ⊢
      obtain ⟨w, γ', a, a1, a2, a3, a4⟩ := e2.known c r me (k j) rid (pad j) (by rw [f3]; rfl) (f1 ▸ wait j q) top
      have hid : u.2.1.Hidden = s.2.1.Hidden := funext fun _ => by simp only [Vault.Hidden, f2]
      rw [f1, hid] at a4
      rw [go_call, a1]
      refine ⟨?_, ⟨(X.go_link (p := keys (.point r me (k j) rid (pad j))) (every_call nofun) u).trans f1,
        (X.go_rest (keys (.point r me (k j) rid (pad j))) u).1.trans f2, a3⟩, γ', rfl, a2⟩
      split_ifs at a4 ⊢
      exacts [⟨a4.1, fun _ => congrArg some a4.2⟩, ⟨a4, by rw [a4]; rfl⟩])
    s (v', m, b) ⟨⟨rfl, rfl, inner⟩, b.gate, rfl, h⟩ top
  exact ⟨_, γ, _, Prod.ext rfl (Prod.ext rfl e1), e2, a⟩
/-- A test that passes under a hidden key of the run leaves its mark in the ledger. -/
theorem heard_passed (c : X.Set) {r o P d n w t} (top : X.Top (go X.ask (Role.heard r o P d n w t) s).2)
    (ok : (go X.ask (Role.heard r o P d n w t) s).1) {k g} (pk : P k) (key : o.q.Keyed o.me k) (e : s.2.1.link X.i r k = some g)
    (hid : s.2.1.Hidden g) : .passed g (o.tagIn d n w k k) ∈ X.led := by
  simp only [Role.heard, go_map] at top ok
  obtain ⟨a, -⟩ := go_both (h := X.ask) (h' := X.ask) (Top := X.Top) (g := fun _ : Number => pure ())
    (f := fun j => @ite _ (P j ∧ j ≠ o.me) (propDecidable _) (some <$> keys (.test (o.ref r j) (o.tagIn d n w j j) ((t j).getD 0))) (pure none))
    (fun u _ => u.2.1.link = s.2.1.link ∧ u.2.1.fallen = s.2.1.fallen) back_ask
    (fun j (y : Option Bool) _ => j = k → y ≠ some false → .passed g (o.tagIn d n w k k) ∈ X.led)
    (fun j u _ ⟨f1, f2⟩ top => by
      split_ifs at top ⊢ with q
      swap; · exact ⟨fun z => (q (z ▸ ⟨pk, key.1⟩)).elim, f1, f2⟩
      rw [go_map] at top ⊢
      refine ⟨fun z y => ?_, (X.go_link (p := keys (.test ..)) (every_call nofun) u).trans f1, (X.go_rest (keys (.test ..)) u).1.trans f2⟩
      subst z
      have a := Top.key c top
      change X.Top (X.ask _ u).2 at top
      change some (X.ask (.key (.test ..)) u).1 ≠ some false at y
      rw [a] at top y
      refine top.2.2 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
      have shut : u.2.1.shut X.i (o.ref r j) = some g := by
        have : u.2.1.Hidden g := by simpa only [Vault.Hidden, f2] using hid
        simp [Vault.shut, Role.ref, key, Vault.label, f1, e, this]
      dsimp only at y ⊢
      generalize (X.key _ _).1 = z at y
      cases z
      exacts [(y rfl).elim, by simp [noted, Mirror.ahead, shut]]) s s ⟨rfl, rfl⟩ top
  exact a k rfl (ok.2 k)
/-- The record and the values of resharing change, and the streams that waited are named. -/
theorem Lock.record {wait} (h : ({ X with wait := wait } : Scene G).Lock s (v', m, b)) {r' s'} (fallen : r'.fallen = b.r.fallen)
    (stock : s'.moved = b.s.moved ∧ s'.written = b.s.written) (up : ∀ d, ∀ y ∈ b.r.runs d, ∃ y' ∈ r'.runs d, y'.q = y.q ∧ y.shut ⊆ y'.shut)
    (named : ∀ g d lo hi, wait g d lo hi → v'.Hidden g → ∃ y ∈ r'.runs d, (lo.party, hi.party) ∈ y.shut ∧
      g.ends = ((y.q.old, lo.party), (y.q.new, hi.party)) ∧ X.Cov y.q.old ∧ X.Cov y.q.new) :
    X.Lock s (v', m, { b with r := r', s := s' }) :=
  ⟨h.logs, { h.hold with
    low := { h.hold.low with fallen := fun c => (congrFun fallen c).trans (h.hold.low.fallen c) }
    tie := { h.hold.tie with
      stock := ⟨stock.1.trans h.hold.tie.stock.1, stock.2.trans h.hold.tie.stock.2⟩
      point := fun g k d lo hi p e => (h.hold.tie.point g k d lo hi p e).imp_right fun u => .inr (u.elim (fun a => named g d lo hi a.1 a.2)
        fun ⟨y, a1, a2, a3⟩ => let ⟨y', b1, b2, b3⟩ := up d y a1; ⟨y', b1, b3 a2, b2 ▸ a3⟩) } }⟩
end Scene

namespace World
variable {G : World E L kem} {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x : Input' L kem} {z : Seed}
/-- The record of a run that moves a sharing of the key, as a new party in it finds it. -/
theorem Starts.inner (S : G.Starts Γ s t i run x z) {a d} (e : a ∈ Γ i run) (rid : d ∈ a.rid) (big : 128 ≤ a.o.me.val)
    (mark : s.g.marks.runs d = some true) : i = (a.o.q.new, a.o.me.party) ∧ a.o.me.party.val < L.n a.o.q.new ∧
    (∃ y ∈ t.b.r.runs d, y.q = a.o.q) ∧ (∀ j, j ∈ t.b.r.fallen a.o.q.old ↔ (a.o.q.old, j) ∈ s.v.fallen) ∧
    (∀ j, j ∈ t.b.r.fallen a.o.q.new ↔ (a.o.q.new, j) ∈ s.v.fallen) ∧ Covered (G.after s i run x z).2.g.log a.o.q.old ∧
    Covered (G.after s i run x z).2.g.log a.o.q.new ∧ ∀ k, a.o.q.Keyed a.o.me k → a.o.q.seat k ≠ i →
      ((∃ g ∈ s.v.link i run k, s.v.Hidden g) ↔ a.o.q.seat k ∉ s.v.fallen) := by
  obtain ⟨b1, b2, -⟩ := S.sane.began i run a e
  obtain ⟨c1, c2, -⟩ := S.sane.marked i run a e d rid mark
  obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (S.rel.deals.all d mark)
  obtain ⟨-, j, n, a', f1, f2, f3⟩ := S.rel.deals.runs d y f
  have fall {c} (u : Covered s.g.log c) (j) : j ∈ t.b.r.fallen c ↔ (c, j) ∈ s.v.fallen := by
    rw [S.rel.low.fallen, S.marked (covered_after u), S.sane.fallen]
  have own : i ∉ s.v.fallen := fun u => S.honest ((S.sane.fallen i).1 u)
  refine ⟨b1.trans (seat_new _ big), (b2.resolve_left fun u => not_lt.2 big u.1).2, ⟨y, f, f3 ▸ (S.sane.one j n i run d a' f1 a e f2 rid).1⟩,
    fall c1, fall c2, covered_after c1, covered_after c2, fun k key _ => ?_⟩
  obtain ⟨g1, g2⟩ := S.sane.link i run a e (Option.isSome_of_mem rid) k key
  refine ⟨fun ⟨g, u, v⟩ => ?_, fun u => ?_⟩
  · have := g1 g u; unfold Vault.Hidden at v; rw [this] at v; split_ifs at v; exacts [v.2, v.1]
  · obtain ⟨g, v⟩ := Option.isSome_iff_exists.1 (g2 u)
    refine ⟨g, v, ?_⟩
    unfold Vault.Hidden; rw [g1 g v]; split_ifs; exacts [⟨own, u⟩, ⟨u, own⟩]
/-- A run ends after calls that keep no share. -/
theorem Starts.stops (S : G.Starts Γ s t i run x z) {w γ} (left : (G.walk s i run x z).1 = (.inr .dropped, (coreL s i x).put run .idle))
    (right : G.work s t i run x z = ((.inr .dropped, (coreR s t i x).put run .idle, t.h.notes), w, t.m, { t.b with gate := γ }))
    (lock : (G.scene s i run x z).Lock (G.walk s i run x z).2 (w, t.m, { t.b with gate := γ }))
    (keys : (G.walk s i run x z).2.2.1.origin i = s.v.origin i ∧ ((G.walk s i run x z).2.2.1.ring i).held = (s.v.ring i).held) :
    G.Ends Γ s t i run x z :=
  S.turn (h := (s.g.core i).held) (h' := (t.h.core i).held) (X := .idle) (X' := .idle) (by rw [right, left]; rfl) lock (by rw [left]; rfl) rfl
    (by rw [left]; exact .stop) (.inl ⟨rfl, rfl⟩) keys nofun
theorem Starts.adding {y k o d} (S : G.Starts Γ s t i run (.inr (.inr (.points y k))) z) (e : (t.h.core i).runs run = .joined o d)
    (u : s.g.marks.of i o.me d = true) : G.Ends Γ s t i run (.inr (.inr (.points y k))) z := by
  have eL : (s.g.core i).runs run = .joined o d := by rw [S.stage, e]; rfl
  have work := S.work_lean rfl (by rw [e]; rfl) u
  have walk := walk_msg (G := G) (s := s) (i := i) (run := run) (z := z) (.points y k)
  have top := S.top fun _ _ _ _ => False
  have set := S.set
  generalize hx : (.inr (.inr (.points y k)) : Input' L kem) = x at *
  have eL' : (coreL s i x).runs run = .joined o d := eL
  have eR' : (coreR s t i x).runs run = .joined o d := e
  by_cases ok : 128 ≤ o.me.val ∧ On (fun j => j ∈ o.q.signers ∧ ¬ o.me.party ∈ Reshare.low (L.t o.q.new)) y
  swap
  · simp only [advance, eL', if_neg ok, go_pure] at walk
    simp only [lean, eR', if_neg ok, go_pure] at work
    exact S.stops (by rw [walk]) work (by rw [walk]; exact S.lock) (by rw [walk]; exact ⟨rfl, rfl⟩)
  have keys : (G.walk s i run x z).2.2.1.origin i = s.v.origin i ∧ ((G.walk s i run x z).2.2.1.ring i).held = (s.v.ring i).held := by
    rw [walk]
    refine (G.scene s i run x z).go_held ?_ _
    simp only [advance, eL', if_pos ok]
    exact every_bind (Scene.every_heard (by nofun) ..) fun _ => every_ite (fun _ => every_bind (Scene.every_whenever fun _ => every_call nofun)
      fun _ => every_bind (every_call nofun) fun _ => trivial) fun _ => trivial
  simp only [advance, eL', if_pos ok, go_bind] at walk
  simp only [lean, eR', if_pos ok, go_bind] at work
  let X := G.scene s i run x z
  generalize h1 : go (G.scene s i run x z).ask (o.heard run o.q.Old d .dealt d k) (lane s x) = s₁ at walk
  have top1 : X.Top s₁.2 := top.back (by rw [walk]; exact X.go_up ..)
  obtain ⟨w₁, γ₁, a1, l1⟩ := S.lock.own (set _) (Scene.soft_heard run o o.q.Old d .dealt d k) (h1 ▸ top1)
  rw [h1] at a1 l1
  erw [a1] at work
  by_cases pass : s₁.1
  swap
  · simp only [if_neg pass, go_pure] at walk work
    exact S.stops (by rw [walk]) work (by rw [walk]; exact l1) keys
  simp only [if_pos pass, go_bind, go_pure, go_map] at walk work
  obtain ⟨tid, n, tr⟩ : ∃ tid n, Γ i run = some ⟨o, tid, n, some d, none⟩ := by have := S.sane.stage i run; rwa [eL] at this
  have mark : s.g.marks.runs d = some true := by
    cases q : s.g.marks.runs d with
    | none => simp [Marks.of, q, not_lt.2 ok.1] at u
    | some a => simpa [Marks.of, q] using u
  obtain ⟨b1, b2, ⟨r, b3, b4⟩, b5, b6, b7, b8, b9⟩ := S.inner tr rfl ok.1 mark
  dsimp only at b1 b2 b4 b5 b6 b7 b8 b9
  have link : s₁.2.2.1.link = s.v.link := h1 ▸ X.go_link (Scene.linkless_heard ..) (lane s x)
  have hid : s₁.2.2.1.Hidden = s.v.Hidden := funext fun _ => by
    simp only [Vault.Hidden, show s₁.2.2.1.fallen = s.v.fallen from h1 ▸ (X.go_rest _ (lane s x)).1]
  have key (j) (q : j ∈ o.q.signers) : o.q.Keyed o.me (oldNo j) :=
    ⟨fun c => not_lt.2 ok.1 (c ▸ j.2), .inr ⟨⟨j.2, (party_old j).symm ▸ q⟩, ok.1⟩⟩
  have le (j) : oldNo j ≤ o.me := show j.val ≤ _ from j.2.le.trans ok.1
  have apart (j) : o.q.seat (oldNo j) ≠ i := fun c => (S.sane.began i run _ tr).2.2.1.2.2.ne (congrArg Prod.fst ((seat_old ..).symm.trans (c.trans b1)))
  let wait (g : Label L kem.CT) (d' : Digest) (lo hi : Number) : Prop :=
    d' = d ∧ hi = o.me ∧ ∃ j ∈ o.q.signers, lo = oldNo j ∧ g.ends = ((o.q.old, j), i)
  generalize h2 : go (G.scene s i run x z).ask (whenever (· ∈ o.q.signers) fun j => Reshare.keys (.point run o.me (oldNo j) d _)) s₁.2 = s₂ at walk
  have top2 : X.Top s₂.2 := top.back (by rw [walk]; exact X.go_up ..)
  obtain ⟨w₂, γ₂, v, a2, l2, vals⟩ := (l1.wait (wait := wait) nofun).streams (set wait) (· ∈ o.q.signers) oldNo
    (fun _ => ¬ o.me.party ∈ Reshare.low (L.t o.q.new)) run o.me d (h1 ▸ X.go_marked _ (lane s x) (S.sane.inner ▸ mark))
    (fun j q g c => ⟨rfl, max_eq_left (le j), j, q, min_eq_right (le j), by
      rw [(S.sane.link i run _ tr rfl _ (key j q)).1 g (link ▸ c), if_neg (not_lt.2 (le j)), seat_old]⟩) (h2 ▸ top2)
  erw [h2] at l2 vals
  rw [show go _ (each 128 _) _ = (v, w₂, t.m, ({ t.b with gate := γ₂ } : Base L)) from by convert a2 <;> rfl] at work
  have mn (j) : min o.me (oldNo j) = oldNo j := min_eq_right (le j)
  have mx (j) : max o.me (oldNo j) = o.me := max_eq_left (le j)
  simp only [link, hid] at vals
  have vals (j) : if j ∈ o.q.signers ∩ t.b.r.fallen o.q.old then v j = s₂.1 j ∧ (v j).isSome else
      v j = none ∧ (j ∈ o.q.signers → s₂.1 j = some (G.D.tab (.deal (.inl (d, j, o.me.party))))) := by
    have := vals j
    rw [mn, mx, party_old] at this
    refine (if_congr ?_ rfl rfl).mp this
    rw [mem_inter, b5]
    exact and_congr_right fun q => (not_congr (b9 _ (key j q) (apart j))).trans (by rw [seat_old, not_not])
  have fresh : o.me.party ∉ r.added := fun c => by
    obtain ⟨j, m, a, c1, c2, c3, c4⟩ := S.rel.deals.added d r b3 _ c
    obtain ⟨rfl, rfl⟩ := (S.sane.one j m i run d a c1 _ tr c3 rfl).2 (c2.trans (new_party ok.1))
    exact c4 o d eL
  let p : Point := ∑ j ∈ o.q.signers, if o.me.party ∈ Reshare.low (L.t o.q.new) then (s₂.1 j).getD 0 else (y j).getD 0 - (s₂.1 j).getD 0
  let r' : Deal.Run L := { r with
    added := insert o.me.party r.added, shut := r.shut ∪ {z : Party × Party | z.2 = o.me.party ∧ z.1 ∈ r.q.signers ∧ v z.1 = none} }
  let b' (γ) : Base L := { t.b with
    gate := γ, r := { t.b.r with runs := update t.b.r.runs d (some r') }
    s := { t.b.s with sum := update t.b.s.sum d (update (t.b.s.sum d) o.me.party p) } }
  have add : G.deal t.m { t.b with gate := γ₂ } (.add d o.me.party y v) = ((), t.m, b' γ₂) := by
    have rule : o.me.party.val < L.n r.q.new ∧ o.me.party ∉ t.b.r.fallen r.q.new ∧ o.me.party ∉ r.added ∧
        On (· ∈ r.q.signers ∩ t.b.r.fallen r.q.old) v := by
      rw [b4]
      refine ⟨b2, fun c => S.honest ((S.sane.fallen i).1 (b1 ▸ (b6 _).1 c)), fresh, fun j => ?_⟩
      have := vals j
      split_ifs at this with c
      exacts [iff_of_true this.2 c, iff_of_false (by simp [this.1]) c]
    simp only [deal, Deal.serve, show t.b.r.runs d = some r from b3, if_pos rule, eval_map, eval_each, eval_ite, eval_pure]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have : (∑ j ∈ r.q.signers, if o.me.party ∈ Reshare.low (L.t r.q.new) then (if j ∈ r.q.signers then
        eval G.D.ground (t.b.s.stream (fun z => (Wide.table (.deal z) : Low' L _)) d j o.me.party (v j)) else 0) else (y j).getD 0 -
        (if j ∈ r.q.signers then eval G.D.ground (t.b.s.stream (fun z => (Wide.table (.deal z) : Low' L _)) d j o.me.party (v j)) else 0)) = p := by
      rw [b4]
      refine sum_congr rfl fun j q => ?_
      have : eval G.D.ground (t.b.s.stream (fun z => (Wide.table (.deal z) : Low' L _)) d j o.me.party (v j)) = (s₂.1 j).getD 0 := by
        have := vals j
        split_ifs at this
        · obtain ⟨a, c⟩ := Option.isSome_iff_exists.1 this.2
          rw [← this.1, c]; rfl
        · rw [this.1, this.2 q]
          simp only [Deal.Stock.stream, Option.elim, eval_map, S.rel.tie.stock.1, Pi.zero_apply, add_zero]; rfl
      rw [if_pos q, this]
    rw [this]
  have l3 : X.Lock s₂.2 (w₂, t.m, b' γ₂) := Scene.Lock.record (X := X) (wait := wait) (r' := (b' γ₂).r) (s' := (b' γ₂).s) l2 rfl ⟨rfl, rfl⟩
    (fun d' a c => by
      by_cases q : d' = d
      · subst q; cases (Option.mem_def.1 b3).symm.trans c; exact ⟨r', update_self .., rfl, Set.subset_union_left⟩
      · exact ⟨a, (update_of_ne q ..).trans c, rfl, Set.Subset.rfl⟩)
    (by
      rintro g _ _ _ ⟨rfl, rfl, j, q, rfl, c⟩ a
      have fall : w₂.fallen = s.v.fallen := l2.hold.same.fallen.trans
        ((h2 ▸ (X.go_rest _ s₁.2).1 : s₂.2.2.1.fallen = _).trans (h1 ▸ (X.go_rest _ (lane s x)).1))
      have n : j ∉ o.q.signers ∩ t.b.r.fallen o.q.old := fun z => a.1 (by rw [c, fall]; exact (b5 j).1 (mem_inter.1 z).2)
      have := vals j
      rw [if_neg n] at this
      refine ⟨r', update_self .., .inr ⟨rfl, ?_, ?_⟩, ?_, b4 ▸ b7, b4 ▸ b8⟩ <;> simp only [party_old, r', b4]
      exacts [q, this.1, c.trans (congrArg _ b1)])
  erw [go_hand, add] at work
  generalize h3 : go (G.scene s i run x z).ask (Reshare.keys (.draw o.me o.fresh .bytes d)) s₂.2 = s₃ at walk
  obtain ⟨w₃, γ₃, a3, l4⟩ := l3.own (set _) (p := Reshare.keys (.draw o.me o.fresh .bytes d))
    (Scene.soft_key fun c => (not_lt.2 ok.1 c).elim) (by rw [walk] at top; exact h3 ▸ top)
  rw [h3] at a3 l4
  erw [a3] at work
  have mk : (G.after s i run x z).2.g.marks = s.g.marks := by
    rw [S.marks, walk]; simp only [Marks.after, eL, S.seatL, u, ← mark, update_eq_self]
  have core : (G.walk s i run x z).1.2 = { coreL s i x with held := (s.g.core i).held, runs := update (s.g.core i).runs run (.added o d p s₃.1) } := by
    rw [walk]; rfl
  have new : G.trails Γ s i run x z i run = some ⟨o, tid, n, some d, none⟩ := by rw [S.trail core]; simp only [Ghost.after, update_self, tr]
  have cases {d' a} (c : a ∈ (b' γ₃).r.runs d') : (d' = d ∧ a = r') ∨ a ∈ t.b.r.runs d' := by
    by_cases q : d' = d
    · subst q; exact .inl ⟨rfl, Option.some.inj ((Option.mem_def.1 c).symm.trans (update_self ..))⟩
    · exact .inr ((update_of_ne q ..).symm.trans c)
  have up (d' a) (c : a ∈ t.b.r.runs d') : ∃ a' ∈ (b' γ₃).r.runs d', a.added ⊆ a'.added ∧ a'.weights = a.weights := by
    by_cases q : d' = d
    · subst q; cases (Option.mem_def.1 b3).symm.trans c; exact ⟨r', update_self .., subset_insert .., rfl⟩
    · exact ⟨a, (update_of_ne q ..).trans c, Subset.refl _, rfl⟩
  refine S.finish (X' := .added o d 0 s₃.1) (b := b' γ₃) (h' := (t.h.core i).held) (by rw [work, walk]; rfl) (by rw [walk]; exact l4) core rfl ?_ ?_
    (.refl _) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun d' j => ?_) (fun _ => keys) (fun c => S.linked (.refl _) rfl rfl rfl (mk ▸ c) _) ?_
  · simp only [mk, fillStage, mark, if_true, b', update_self]
  · rw [mk]; exact S.heldL
  · by_cases q : d' = d ∧ j = o.me.party
    · exact .inr ⟨q.2.trans (congrArg Prod.snd b1).symm, o, ok.1, q.1 ▸ eL⟩
    · refine .inl ?_
      by_cases c : d' = d
      · subst c; simp only [b', update_self]; exact update_of_ne (fun z => q ⟨rfl, z⟩) ..
      · simp only [b', update_of_ne c]
  rw [S.beyond, work]
  obtain ⟨K, k1, k2, k3⟩ := S.rel.deals.lists
  refine S.deals core (by rw [eL]; nofun) nofun (fun d' a c => (up d' a c).imp fun _ z => ⟨z.1, z.2.1⟩) (fun d' a c => ?_)
    (fun _ c => .inl (mk ▸ c)) ⟨K, k1, k2, fun d' c => ?_⟩ ⟨fun _ _ => ⟨rfl, rfl⟩, mk ▸ S.rel.deals.held i, mk ▸ S.rel.deals.name i⟩
    (fun a c d' q _ => ?_) nofun
  · rcases cases c with ⟨rfl, rfl⟩ | c
    · refine ⟨.inl ⟨r, b3, rfl⟩, fun _ q => .inl ⟨r, b3, q⟩, fun j q => ?_, fun _ q => .inl ⟨r, b3, q, rfl⟩⟩
      rcases mem_insert.1 q with rfl | q
      exacts [.inr ⟨nofun, _, new, (new_party ok.1).symm, rfl⟩, .inl ⟨r, b3, q⟩]
    · exact ⟨.inl ⟨a, c, rfl⟩, fun _ q => .inl ⟨a, c, q⟩, fun _ q => .inl ⟨a, c, q⟩, fun _ q => .inl ⟨a, c, q, rfl⟩⟩
  · obtain ⟨a, c1, c2⟩ := k3 d' c
    obtain ⟨a', c3, -, c4⟩ := up d' a c1
    exact ⟨a', c3, c4 ▸ c2⟩
  · cases new.symm.trans c; cases q
    exact .inr (.inr ⟨r', update_self .., mem_insert_self ..⟩)
theorem Starts.listing {k o d view p w} (S : G.Starts Γ s t i run (.inr (.inr (.tags k))) z)
    (e : (t.h.core i).runs run = .weighed o d view p w) (u : s.g.marks.of i o.me d = true) : G.Ends Γ s t i run (.inr (.inr (.tags k))) z := by
  have st := S.stage
  rw [e] at st
  have mark : s.g.marks.runs d = some true := by
    obtain ⟨a, q⟩ := Option.isSome_iff_exists.1 (S.sane.added i run d (by rw [st]; rfl))
    simpa [Marks.of, q] using u
  have eL : (s.g.core i).runs run = .weighed o d view (t.b.s.sum d o.me.party) w := by rw [st]; simp only [fillStage, mark, if_true]
  have work := S.work_lean rfl (by rw [e]; rfl) u
  have walk := walk_msg (G := G) (s := s) (i := i) (run := run) (z := z) (.tags k)
  have top := S.top fun _ _ _ _ => False
  have set := S.set fun _ _ _ _ => False
  generalize hx : (.inr (.inr (.tags k)) : Input' L kem) = x at *
  have eL' : (coreL s i x).runs run = .weighed o d view (t.b.s.sum d o.me.party) w := eL
  have eR' : (coreR s t i x).runs run = .weighed o d view p w := e
  have keys : (G.walk s i run x z).2.2.1.origin i = s.v.origin i ∧ ((G.walk s i run x z).2.2.1.ring i).held = (s.v.ring i).held := by
    rw [walk]
    refine (G.scene s i run x z).go_held ?_ _
    simp only [advance, eL']
    exact every_bind (Scene.every_heard (by nofun) ..) fun _ => every_ite (fun _ => trivial) fun _ => trivial
  simp only [advance, eL', go_bind] at walk
  simp only [lean, eR', go_bind] at work
  let X := G.scene s i run x z
  generalize h1 : go (G.scene s i run x z).ask (o.heard run o.q.New d .weights view k) (lane s x) = s₁ at walk
  have top1 : X.Top s₁.2 := top.back (by rw [walk]; exact X.go_up ..)
  obtain ⟨w₁, γ₁, a1, l1⟩ := S.lock.own set (Scene.soft_heard run o o.q.New d .weights view k) (h1 ▸ top1)
  rw [h1] at a1 l1
  erw [a1] at work
  by_cases pass : s₁.1
  swap
  · simp only [if_neg pass, go_pure] at walk work
    exact S.stops (by rw [walk]) work (by rw [walk]; exact l1) keys
  have table : (coreL s i x).table = G.T := (S.sane.seat i).2.trans S.rel.alike.keys.2.2
  simp only [if_pos pass, go_pure, go_map, table] at walk work
  obtain ⟨big, tid, n, tr⟩ : 128 ≤ o.me.val ∧ ∃ tid n, Γ i run = some ⟨o, tid, n, some d, some view⟩ := by
    have := S.sane.stage i run; rwa [eL] at this
  obtain ⟨b1, b2, ⟨r, b3, b4⟩, -, b6, -, -, b9⟩ := S.inner tr rfl big mark
  dsimp only at b1 b2 b4 b6 b9
  have D := S.rel.deals
  let v := listOf G.T w (t.b.s.sum d o.me.party)
  have core : (G.walk s i run x z).1.2 = { coreL s i x with
      held := (s.g.core i).held, runs := update (s.g.core i).runs run (.listed o d view (t.b.s.sum d o.me.party).1 v) } := by rw [walk]; rfl
  have same : G.trails Γ s i run x z = Γ := by rw [S.trail core]; simp only [Ghost.after, update_eq_self]
  have added {j m a} (c : a ∈ Γ j m) (q : d ∈ a.rid) (f : a.view.isSome) : a.o.me.party ∈ r.added := by
    rcases D.adds j m a c d q (.inl f) with g | ⟨y, g, g'⟩
    exacts [(nomatch mark.symm.trans g), by cases (Option.mem_def.1 b3).symm.trans g; exact g']
  have peers (j : Party) (lt : j.val < L.n o.q.new) (f : (o.q.new, j) ∉ s.v.fallen) :
      ∃ j' m, ∃ a ∈ Γ j' m, a.o.me = newNo j ∧ d ∈ a.rid ∧ view ∈ a.view := by
    by_cases c : newNo j = o.me
    · exact ⟨i, run, _, tr, c.symm, rfl, rfl⟩
    have new : o.q.New (newNo j) := ⟨Nat.le_add_right .., (party_new j).symm ▸ lt⟩
    have seat : o.q.seat (newNo j) = (o.q.new, j) := (seat_new _ new.1).trans (by rw [party_new])
    obtain ⟨g, g1, g2⟩ := (b9 _ ⟨c, .inl new⟩ fun q => f (seat ▸ q ▸ False.elim (c (by
      rw [← new_party big, ← show j = o.me.party from congrArg Prod.snd (seat.symm.trans (q.trans b1))])))).2 (seat ▸ f)
    exact same ▸ S.sane'.told g _ _ _ _ _ (set.clean.told (Scene.heard_passed (s := lane s x) set (h1 ▸ top1) (h1 ▸ pass) new ⟨c, .inl new⟩ g1 g2))
  obtain ⟨c, c1, c2, c3⟩ := D.weighed i run _ _ _ _ _ eL
  have sub : s.g.trace.hashed ⊆ (G.after s i run x z).2.g.trace.hashed := by rw [S.after]; exact walk_up.1
  obtain ⟨K, k1, k2, k3⟩ := D.lists
  have own : (o.q.new, o.me.party) ∉ s.v.fallen := fun q => S.honest ((S.sane.fallen i).1 (b1 ▸ q))
  have out (q : r.weights = none) : d ∉ K := fun m => by
    obtain ⟨y, y1, y2⟩ := k3 d m
    cases (Option.mem_def.1 b3).symm.trans y1; simp [q] at y2
  have rule : o.me.party ∈ r.added \ t.b.r.fallen r.q.new ∧ (∀ k : Party, k.val < L.n r.q.new → k ∈ r.added ∪ t.b.r.fallen r.q.new) ∧
      r.weights.elim (t.b.r.lists < 2 ^ 32) (· = w) ∧ ∀ l k, |w l k| ≤ 128 := by
    rw [b4]
    refine ⟨mem_sdiff.2 ⟨added tr rfl rfl, mt (b6 _).1 own⟩, fun j lt => ?_, ?_, fun l k => ?_⟩
    · by_cases f : (o.q.new, j) ∈ s.v.fallen
      · exact mem_union_right _ ((b6 j).2 f)
      · obtain ⟨_, _, a, a1, a2, a3, a4⟩ := peers j lt f
        exact mem_union_left _ (party_new j ▸ a2 ▸ added a1 a3 (Option.isSome_of_mem a4))
    · cases q : r.weights with
      | none =>
        have has (a) (m : a ∈ d :: K) : ∃ y : Seat L × ℕ, ∃ u ∈ Γ y.1 y.2, a ∈ u.rid := by
          obtain ⟨y, y1⟩ : ∃ y, y ∈ t.b.r.runs a := (List.mem_cons.1 m).elim (fun f => ⟨r, f ▸ b3⟩) fun f => (k3 a f).imp fun _ g => g.1
          obtain ⟨-, j, m, u, u1, u2, -⟩ := D.runs a y y1
          exact ⟨(j, m), u, u1, u2⟩
        choose! f hf using has
        have nd : ((d :: K).map f).Nodup := (List.nodup_cons.2 ⟨out q, k1⟩).map_on fun a m a' m' g => by
          obtain ⟨y, y1, y2⟩ := hf a m; obtain ⟨y', y3, y4⟩ := hf a' m'
          rw [← g] at y3; cases (Option.mem_def.1 y1).symm.trans y3
          exact Option.some.inj ((Option.mem_def.1 y2).symm.trans y4)
        have := started_le s.g.log nd fun a m => by
          obtain ⟨a', m', rfl⟩ := List.mem_map.1 m
          obtain ⟨y, y1, -⟩ := hf a' m'
          exact ⟨_, _, _, (S.sane.began _ _ y y1).2.2.2.2.2⟩
        have cap := S.rel.alike.caps.2
        simp only [List.length_map, List.length_cons, k2] at this
        exact Nat.lt_of_succ_le (this.trans cap)
      | some w' =>
        obtain ⟨c', f1, f2, f3⟩ := D.weights d r b3 w' q
        obtain ⟨j, m, a, g1, g2, g3, g4⟩ := f3 o.me.party (b4 ▸ b2) (b4 ▸ b1 ▸ S.honest)
        obtain ⟨rfl, rfl⟩ := (S.sane.one j m i run d a g1 _ tr g3 rfl).2 (g2.trans (new_party big))
        cases (Option.mem_def.1 g1).symm.trans tr
        cases S.apart.run (sub c1) (sub f1) (c2.symm.trans (Option.some.inj g4))
        exact f2.trans c3.symm
    · rw [c3, Data.weights]
      have := (G.D.oracles (.inr (d, c)) l k).2
      exact abs_le.2 ⟨by omega, by omega⟩
  let r' : Deal.Run L := { r with weights := some w }
  let b' : Base L := { t.b with gate := γ₁, r := { t.b.r with runs := update t.b.r.runs d (some r'), lists := t.b.r.lists + r.weights.isNone.toNat } }
  have list : G.deal t.m { t.b with gate := γ₁ } (.list d o.me.party w) = (some v, t.m, b') := by
    simp only [deal, Deal.serve, show t.b.r.runs d = some r from b3, if_pos rule]; rfl
  erw [go_hand, list] at work
  have cases {d' a} (c : a ∈ b'.r.runs d') : (d' = d ∧ a = r') ∨ a ∈ t.b.r.runs d' := by
    by_cases q : d' = d
    · subst q; exact .inl ⟨rfl, Option.some.inj ((Option.mem_def.1 c).symm.trans (update_self ..))⟩
    · exact .inr ((update_of_ne q ..).symm.trans c)
  have up (d' a) (c : a ∈ t.b.r.runs d') : ∃ a' ∈ b'.r.runs d', a'.q = a.q ∧ a'.shut = a.shut ∧ a'.added = a.added ∧ (a.weights.isSome → a'.weights.isSome) := by
    by_cases q : d' = d
    · subst q; cases (Option.mem_def.1 b3).symm.trans c; exact ⟨r', update_self .., rfl, rfl, rfl, fun _ => rfl⟩
    · exact ⟨a, (update_of_ne q ..).trans c, rfl, rfl, rfl, id⟩
  have l2 : X.Lock s₁.2 (w₁, t.m, b') := Scene.Lock.record (X := X) (wait := fun _ _ _ _ => False) (r' := b'.r) (s' := t.b.s) l1 rfl ⟨rfl, rfl⟩
    (fun d' a c => (up d' a c).imp fun _ z => ⟨z.1, z.2.1, z.2.2.1.ge⟩) nofun
  have mk : (G.after s i run x z).2.g.marks = s.g.marks := by rw [S.marks, walk]; exact after_flat _ _ _ trivial
  refine S.finish (X' := .listed o d view 0 v) (b := b') (h' := (t.h.core i).held) (by rw [work, walk]; rfl) (by rw [walk]; exact l2) core rfl ?_ ?_
    (.refl _) rfl rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => .inl rfl) (fun _ => keys)
    (fun c => S.linked (.refl _) rfl rfl rfl (mk ▸ c) _) ?_
  · simp only [mk, fillStage, mark, if_true, b']
  · rw [mk]; exact S.heldL
  rw [S.beyond, work]
  refine S.deals core (by rw [eL]; nofun) nofun (fun d' a c => (up d' a c).imp fun _ z => ⟨z.1, z.2.2.2.1.ge⟩) (fun d' a c => ?_)
    (fun _ c => .inl (mk ▸ c)) ?_ ⟨fun _ _ => ⟨rfl, rfl⟩, mk ▸ D.held i, mk ▸ D.name i⟩
    (fun a c d' q _ => .inl ⟨a, same ▸ c, q, rfl, .inr (by rw [eL]; rfl)⟩) nofun
  · rcases cases c with ⟨rfl, rfl⟩ | c
    · refine ⟨.inl ⟨r, b3, rfl⟩, fun _ q => .inl ⟨r, b3, q⟩, fun _ q => .inl ⟨r, b3, q⟩, fun _ q => .inr ⟨_, c1, ?_, fun j lt f => ?_⟩⟩
      · cases q; exact c3
      · rw [same, ← c2]
        exact peers j (b4 ▸ lt) fun q => f ((S.sane.fallen _).1 (b4 ▸ q))
    · exact ⟨.inl ⟨a, c, rfl⟩, fun _ q => .inl ⟨a, c, q⟩, fun _ q => .inl ⟨a, c, q⟩, fun _ q => .inl ⟨a, c, q, rfl⟩⟩
  · show ∃ K : List Digest, K.Nodup ∧ K.length = b'.r.lists ∧ ∀ a ∈ K, ∃ y ∈ b'.r.runs a, y.weights.isSome
    have old (d') (m : d' ∈ K) : ∃ y ∈ b'.r.runs d', y.weights.isSome :=
      let ⟨a, a1, a2⟩ := k3 d' m; let ⟨a', a3, _, _, _, a4⟩ := up d' a a1; ⟨a', a3, a4 a2⟩
    cases q : r.weights with
    | none =>
      refine ⟨d :: K, List.nodup_cons.2 ⟨out q, k1⟩, by simp [b', q, k2], fun d' m => (List.mem_cons.1 m).elim (fun f => ?_) (old d')⟩
      subst f; exact ⟨r', update_self .., rfl⟩
    | some _ => exact ⟨K, k1, by simp [b', q, k2], old⟩
end World
end Graupel.Reshare.Moves.Mirror
