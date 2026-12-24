import Graupel.Moves.Proof.MirrorSignBase
/-! # Across resharing: step W3 on both sides -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror.World
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Memory At Live Content Fixed Seeds)
variable {E : Evaluator} {L : Line} {kem : Kem} {G : World E L kem} {m : Memory E L} {i : Seat L} {b : Base L} {v : Vault L kem}

theorem close_later (good : Wide.Good G.P m) {B : Fixed E L} {a v' y l' K} (c : B.t.c = i.1) (h : m.live i.2 B a = some y) (hl : v' a = some l')
    (g : m.Free B.t.c i.2 ∧ (m.tries i.2 B a).told ∧ (m.tries i.2 B a).closed = none) (u : y.j ∈ y.W.t.signers)
    (p : G.D.Pads b K y.W.t.c .response ((y.onResponse G.P v').context G.P) y.W.t.signers y.j)
    (p' : G.D.Pads b K y.W.t.c .lock ((y.onLock G.P v' l').context G.P) y.W.t.signers y.j) : let r := G.ask m b (.close i.2 B a v')
    r.1 = some (G.D.closed G.P K (b.s.share (y.B.t.c, y.j)) y v' l') ∧ Later i B (· = a) m r.2.1 ∧
      (r.2.1.tries i.2 B a).closed = some (v', l') := by
  have w := good.grows (G.ask_step m b (.close i.2 B a v'))
  have marked := m.booked_marked (c := B.t.c) (f := fun k => (k.send (Wide.Input.name G.P) Wide.Input.set (y.onResponse G.P v') i.2).send
    (Wide.Input.name G.P) Wide.Input.set (y.onLock G.P v' l') i.2) ((Book.send_marked ..).trans (Book.send_marked ..))
  revert w; rw [G.ans_close m b _ _ _ _ h hl g u p p']; dsimp only
  split_ifs
  · rw [note]
    obtain ⟨f, -, q⟩ := Wide.note_eq (flat G.P G.κ) { m.put i.2 B a { m.tries i.2 B a with closed := some (v', l') } with
      book := update m.book B.t.c (((m.book B.t.c).send (Wide.Input.name G.P) Wide.Input.set (y.onResponse G.P v') i.2).send
        (Wide.Input.name G.P) Wide.Input.set (y.onLock G.P v' l') i.2) } B a _ y.W.μ l'
    rw [q]
    exact fun w => ⟨rfl, later_put c w rfl rfl rfl rfl rfl rfl marked rfl rfl rfl, by simp [Memory.put_tries]⟩
  · exact fun w => ⟨rfl, later_put c w rfl rfl rfl rfl rfl rfl marked rfl rfl rfl, by simp [Memory.put_tries]⟩
/-- The reads of the PRF for one attempt. -/
theorem reads_response (w : Who L) (c B a k) (W : Content E L) (o q v' l' S rid) : let y : Live E L := ⟨⟨w.i.2, c, B, a, k⟩, W, o, q⟩
    let code := shareResponse (G.sec w) S rid (W.last G.P o v') a (G.held w y, l')
    let lock j := PrfInput.pad (min w.i.2 j) (max w.i.2 j) .lock ((y.onLock G.P v' l').context G.P)
    let mask j := PrfInput.pad (min w.i.2 j) (max w.i.2 j) .response ((y.onResponse G.P v').context G.P)
    (∀ j ∈ S.erase w.i.2, .prf j (lock j) ∈ asked (G.code v w.i) code ∧ .prf j (mask j) ∈ asked (G.code v w.i) code) ∧
    ∀ Q : Party → PrfInput → Prop, (∀ u x, Q w.i.2 (.coins w.i.2 c u x)) → (∀ j ∈ S.erase w.i.2, Q j (lock j) ∧ Q j (mask j)) →
      Only' (G.code v w.i) Q code := by
  refine ⟨fun j u => ⟨called_later _ (called_later _ ?_), called_later _ (called_later _ ?_)⟩, fun Q h h' =>
    only_bind (only_hash _) (only_bind (only_each fun _ => only_hash _) ?_)⟩ <;> rw [eval_each]
  · iterate 7 refine called_later _ ?_
    exact called_first _ (called_pad.2 ⟨j, u, rfl⟩)
  · iterate 8 refine called_later _ ?_
    exact called_first _ (called_pad.2 ⟨j, u, rfl⟩)
  · exact only_bind (only_hash _) (only_bind (only_hash _) (only_bind (only_each fun _ => only_oracle _) (only_bind (only_coins (h ..))
      (only_bind (only_coins (h ..)) (only_bind (only_coins (h ..)) (only_bind (only_oracle _) (only_bind (only_pad fun j u => (h' j u).1)
        (only_bind (only_pad fun j u => (h' j u).2) (only_pure _)))))))))
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right} {run : ℕ} {x₀ : Input' L kem} {z : Seed} {p : State E}
theorem Begins.closes {v' k rid view live} (S : G.Begins Γ s t i run x₀ z (.values v') p) (e : p.run run = .told k rid view live) :
    G.Ends Γ s t i run x₀ z := by
  obtain ⟨W, msg, o, fx, bd, rfl, job, rfl, ho, began, ev, all⟩ := S.link.told _ _ _ _ _ e
  obtain rfl : k = W.t.toTask := congrArg (·.toTask) job
  have hc : W.t.c = i.1 := (congrArg (·.c) job).symm
  have here : (W.t.c, i.2) = i := Prod.ext hc rfl
  simp only [who_i] at bd began ev all
  obtain rfl := input_inr S.input ⟨nofun, nofun⟩
  have fx' : t.h.notes.fixed (i.1, i.2) (W.rid G.P) = some W.toFixed := fx
  have e' : (G.fill (t.who i p) p).run run = .told W.t.toTask (W.rid G.P) (W.told G.P o) fun a => (live a).map fun k =>
      (G.kept (t.who i p) k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2) := by simp only [fill, e, fillRun]
  by_cases alive : p.Alive (W.rid G.P)
  swap
  · refine S.refuses ?_ ?_
    · simp only [thin, e, S.id, fx', Option.elim, if_pos alive]
    · simp only [stepWith, step, e', fill_alive, if_pos alive]
  by_cases form : On (fun a => (live a).isSome) v'
  swap
  · have real : stepWith (G.fill (t.who i p) p) run (.values v') z =
        pure (.dropped, G.fill (t.who i p) ((p.put run .idle).store (W.rid G.P) .dropped)) := by
      simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map, if_pos form, ← fill_store, ← fill_put]
      rfl
    refine S.later (B := W.toFixed) (K := fun _ => False) (ρ := .idle) (s' := (p.put run .idle).store (W.rid G.P) .dropped)
      (out := .dropped) ?_ (by rw [real]; rfl) rfl S.midway (by rw [real]; exact only_pure _) .refl nofun rfl (fun d => ?_) (.inl rfl)
      fun _ _ _ _ => .inl
    · simp only [thin, e, S.id, fx', Option.elim, if_neg (not_not.2 alive), if_pos form, go_pure]
    · by_cases c : d = W.rid G.P
      exacts [.inl (c ▸ update_self ..), .inr (update_of_ne c ..)]
  have code : stepWith (G.fill (t.who i p) p) run (.values v') z = hash (.values (W.told G.P o) v') >>= fun view' =>
      (fun y => (.responseShares y, (G.fill (t.who i p) p).put run .idle)) <$> forEach (fun a => do
        pure (← (live a).map fun k => (G.kept (t.who i p) k.1.string (W.rid G.P) W.t.signers a k.1.block, k.2), ← v' a))
        (shareResponse (G.sec (t.who i p)) W.t.signers (W.rid G.P) view') := by
    simp only [stepWith, step, e', fill_alive, if_neg (not_not.2 alive), Option.isSome_map, if_neg (not_not.2 form)]
    rfl
  have good := S.rel.low.good
  obtain ⟨c, bd⟩ := Option.isSome_iff_exists.1 bd
  have each (a k) (q : live a = some k) : ∃ b u l', let y : Live E L := ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩
      t.m.live i.2 W.toFixed a = some y ∧ k = (⟨c, b, 0, 0⟩, u) ∧ v' a = some l' := by
    obtain ⟨y, y1, y2, y3, y4, -⟩ := all a k q
    obtain ⟨c', b, y5⟩ := live_shape y1
    obtain ⟨l', u⟩ := Option.isSome_iff_exists.1 ((form _).2 (Option.isSome_of_mem q))
    rw [y2, y3] at y5
    obtain ⟨_, _, _, _, y6, -, -, y7⟩ := Memory.live_eq.1 y1
    obtain rfl : c = c' := Option.some.inj (bd.symm.trans ((Wide.at'_data y6).2.2.2.1.trans (congrArg (some ·.s) (y7.symm.trans y5))))
    exact ⟨b, y.pick, l', y5 ▸ y1, by rw [y4, y5], u⟩
  let val (a : Attempt) := (live a).bind fun _ => (t.m.live i.2 W.toFixed a).bind fun y =>
    (v' a).map (G.D.closed G.P (G.D.keyed s.v i) (t.b.s.share i) y v')
  let Noted (v : Vault L kem) (a : Attempt) := ∀ y ∈ t.m.live i.2 W.toFixed a, ∀ l' ∈ v' a, ∀ j ∈ W.t.signers.erase i.2,
    Done s.v v i j (.pad (min i.2 j) (max i.2 j) .lock ((y.onLock G.P v' l').context G.P)) ∧
      Done s.v v i j (.pad (min i.2 j) (max i.2 j) .response ((y.onResponse G.P v').context G.P))
  have tb : p.secrets.table = G.T := by obtain ⟨_, q⟩ := S.secrets; rw [q]
  have loop := go_each (G.host t i (.inr (.inl (.values v')))) (f := fun a => (live a).elim (pure none) fun k => do
      let x := Release.padInputs G.P.F p.secrets (G.P.F.hash (.values (W.told G.P o) v')) a k ((v' a).getD 0)
      pads i.2 W.t.signers .response x.2; pads i.2 W.t.signers .lock x.1; wide (.close i.2 W.toFixed a v')) (v := val)
    (fun k u => Midway i s t run (.inr (.inl (.values v'))) z u.1 u.2.1 u.2.2 ∧
      Later i W.toFixed (fun a => (live a).isSome ∧ a.val < k) t.m u.2.1 ∧ (∀ a : Attempt, (live a).isSome → a.val < k → Noted u.1 a) ∧
      ∀ a, ∀ v ∈ (u.2.1.tries i.2 W.toFixed a).closed, v ∈ (t.m.tries i.2 W.toFixed a).closed ∨ (live a).isSome ∧ v.1 = v')
    (s := (t.h.vault, t.m, t.b)) ⟨S.midway, .refl, nofun, fun _ _ => .inl⟩ fun a ⟨v₁, m₁, b₁⟩ ⟨h1, h2, h4, h3⟩ => by
      cases q : live a with
      | none =>
        refine ⟨by simp only [val, q]; rfl, h1, h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩, fun a' u d => h4 a' u ?_, h3⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ d) fun d => by rw [Fin.ext d, q] at u; cases u
      | some k =>
        obtain ⟨b, u, l', y1, rfl, y2⟩ := each a k q
        obtain ⟨y, y3, -, -, -, y4, y5, y6⟩ := all a _ q
        have same := h2.out W.toFixed a fun c => lt_irrefl _ c.2.2
        have y7 := h2.only.grows.live y1
        have inside {x} (d : x ∈ asked (G.code s.v i) (shareResponse (G.sec (t.who i p)) W.t.signers (W.rid G.P) (W.last G.P o v') a
            (G.held (t.who i p) ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩, l'))) :
            x ∈ asked (G.code s.v i) (stepWith (G.fill (t.who i p) p) run (.values v') z) :=
          code ▸ called_later _ (called_map _ (called_forEach.2 ⟨a, _, by simp only [q, y2]; rfl, d⟩))
        have calls := (reads_response (G := G) (v := s.v) (t.who i p) c W.toFixed a b W o u v' l' W.t.signers (W.rid G.P)).1
        have free := h2.only.free S.free
        obtain ⟨v₂, q₂, r2, h5, s2, p2, d2, -⟩ := S.noting h1 free.1 (k := .response) nofun fun j d => inside (calls j d).2
        obtain ⟨v₃, q₃, r3, h6, s3, p3, d3, o3⟩ := S.noting h5 free.1 (k := .lock) nofun fun j d => inside (calls j d).1
        obtain ⟨r1, r4, r5⟩ := close_later (b := { b₁ with pads := q₃ }) (K := G.D.keyed s.v i) h1.mid.good hc y7 y2
          ⟨hc ▸ free, same ▸ y5, same ▸ y6⟩ (good.slots.signer bd).1
          (hc ▸ fun j d => (congrArg (fun q => Wide.part .response (Option.getD q _)) (o3 (_, (.response, _), _) fun f => nomatch (Prod.mk.inj f).1)).trans (p2 j d))
          (hc ▸ p3)
        have pad : Release.padInputs G.P.F p.secrets (G.P.F.hash (.values (W.told G.P o) v')) a (⟨c, b, 0, 0⟩, u) l' =
            ((Live.onLock G.P ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩ v' l').context G.P,
              (Live.onResponse G.P ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩ v').context G.P) := by
          simp only [Release.padInputs, S.id, tb]; rfl
        simp only [Option.elim_some, y2, Option.getD_some, pad, go_bind]
        erw [r2, r3, go_wide]
        refine ⟨r1.trans (by simp only [val, q, y1, y2, here, show b₁.s = t.b.s from h1.base.2]; rfl), S.request h6 _ fun y' d l d' => ?_,
          (h2.mono fun _ c => ⟨c.1, Nat.lt_succ_of_lt c.2⟩).trans (r4.mono fun _ c => by subst c; exact ⟨Option.isSome_of_mem q, Nat.lt_succ_self _⟩),
          fun a' d n => ?_, fun a' v d => ?_⟩
        · cases y7.symm.trans d; cases y2.symm.trans d'
          have view := (S.low'.asked _ _ _ _ y4).1
          have vals := S.hashed (code ▸ hashed_first _ (hashed_hash _))
          have inner {x} (u) : .inl x ∈ G.hashed' s i run (.inr (.inl (.values v'))) z := S.hashed (code ▸ hashed_later _ (hashed_map _
            (hashed_forEach (i := a) (v := (G.held (t.who i p) ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, _⟩, l')) (by simp only [q, y2]; rfl) u)))
          obtain ⟨c1, c2, c3, c4⟩ := G.hashed_response (v := s.v) (t.who i p) ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩ rfl W.t.signers (W.rid G.P)
            (W.last G.P o v') l'
          exact ⟨⟨view, S.hashed_sub ho, vals, inner c1, fun k => inner (c2 k), inner c3⟩, view, S.hashed_sub ho, vals, inner c4⟩
        · by_cases d' : a' = a
          · subst d'; rintro _ f _ f' j g
            cases y1.symm.trans f; cases y2.symm.trans f'
            exact ⟨d3 j g, (d2 j g).mono s3⟩
          · exact fun y f l f' j g => (h4 a' d (lt_of_le_of_ne (Nat.le_of_lt_succ n) fun c => d' (Fin.ext c)) y f l f' j g).imp
              (·.mono (List.Subset.trans s2 s3)) (·.mono (List.Subset.trans s2 s3))
        · by_cases d' : a' = a
          · subst d'; cases r5.symm.trans d; exact .inr ⟨Option.isSome_of_mem q, rfl⟩
          · exact h3 a' v (r4.out _ _ (fun c => d' c.2) ▸ d)
  obtain ⟨l1, l2, l3, l5, l4⟩ := loop
  refine S.later (ρ := .idle) (s' := p.put run .idle) (out := .responseShares val) ?_ ?_ rfl l2 ?_ l3
    (fun a c => e ▸ ⟨rfl, c.1⟩) rfl (fun _ => .inr rfl) (.inl rfl) fun B a _ v u => ?_
  · simp only [thin, e]; rw [S.id]
    simp only [fx', Option.elim_some, if_neg (not_not.2 alive), if_neg (not_not.2 form), go_map, along]
    erw [l1]
  · rw [code, eval_bind, eval_map, eval_forEach, ← fill_put]
    refine congrArg (fun y => (Output.responseShares y, _)) (funext fun a => ?_)
    cases q : live a with
    | none => simp only [val, q]; rfl
    | some k =>
      obtain ⟨b, u, l', y1, rfl, y2⟩ := each a k q
      simp only [val, q, y1, y2]
      exact congrArg some (G.eval_shareResponse S.own ⟨⟨i.2, c, W.toFixed, a, b⟩, W, o, u⟩ rfl here v' l')
  · rw [code]
    refine only_bind (only_hash _) (only_map _ (only_forEach fun a y d => ?_))
    cases q : live a with
    | none => simp [q] at d
    | some k =>
      obtain ⟨b, u, l', y1, rfl, y2⟩ := each a k q
      simp only [q, y2] at d; cases d
      exact (reads_response (t.who i p) c W.toFixed a b W o u v' l' W.t.signers (W.rid G.P)).2 _ (S.bound bd hc l2.grown)
        (l5 a (Option.isSome_of_mem q) a.2 _ y1 _ y2)
  · by_cases d : B = W.toFixed
    swap; · exact .inl (l3.out _ _ (fun c => d c.1) ▸ u)
    subst d
    refine (l4 a v u).imp_right fun ⟨q, d⟩ y' u' => ?_
    obtain ⟨k, q⟩ := Option.isSome_iff_exists.1 q
    obtain ⟨b, f, l', y1, rfl, y2⟩ := each a k q
    obtain ⟨y, -, -, -, -, y4, -⟩ := all a _ q
    cases (l3.only.grows.live y1).symm.trans u'
    obtain ⟨v₁, v₂⟩ := v
    obtain rfl : v₁ = v' := d
    obtain rfl : l' = v₂ := Option.some.inj (y2.symm.trans (l2.mid.good.chain.closed u).2)
    refine ⟨msg, (l3.asked ..).trans y4, began, ev, rfl, ⟨_, rfl⟩, fun f => ?_⟩
    simp only [entries, S.left, Option.elim_some, e', List.mem_filterMap, S.rel.alike.keys.1]
    refine ⟨a, List.mem_finRange a, ?_⟩
    simp only [q, y2, Option.map_some, Option.bind_some]
    rw [if_pos (by exact f)]
    rfl
end Graupel.Reshare.Moves.Mirror.World
