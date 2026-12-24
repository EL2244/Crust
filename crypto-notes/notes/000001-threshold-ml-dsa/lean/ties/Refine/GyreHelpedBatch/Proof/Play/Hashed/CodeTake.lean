import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeTakeParts
/-! # A take -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {s s' : Rec c} {T : Tab c} {B B' : Back c} {t t' : Trace c}
  {τ : Bool} {w : Where c} {i : Fin c.N} {r : Run c.p} {z z' : Holder c} {st st' : State c}
variable {q : GyreHelped.Request}
/-- The book against the record after nonce `n` is struck, with more takes and attempts. -/
theorem take_struck' (m : Mirror D ω k t B) (cm : TakeKept D ω k k' t' ⟨s', B.T, B.C⟩) (gr : Grows t t') (hz : k.signers i r = some z)
    (rc : ∀ C, B.C.Le C → Reach (tableOf ω C) s' ∧ Extends B.s s') {b n tk more} (giv : (b, i, r, n) ∈ k.given)
    (e : s' = { B.s with nonces := B.s.nonces.set n (i, false), takes := B.s.takes ++ tk })
    (ks : k'.procs = k.procs ∧ k'.echoes = k.echoes ∧ k'.labels = k.labels ∧ k'.spoken = k.spoken ∧ k'.stored = k.stored)
    (k1 : ∀ i' r', (i', r') ≠ (i, r) → k'.signers i' r' = k.signers i' r') (k2 : k'.signers i r = some ⟨z.live.erase b, z.issued, z.held ++ more⟩)
    (new : ∀ u ∈ more, ∃ a d, HeldOk D k' s' i r u a d) (nd : ((z.held ++ more).map (·.1)).Nodup)
    (t1 : ∀ i r l lab, (i, r, l, lab) ∈ k'.taken → (i, r, l, lab) ∈ k.taken ∨
      ∃ y, Full k' y ∧ y.2 = lab ∧ l = labelAt D y ∧ r = lab.rid.run ∧ ∃ nm, (i, lab, nm) ∈ s'.takes)
    (t2 : ∀ i lab nm, (i, lab, nm) ∈ tk → ∃ l, (i, lab.rid.run, l, lab) ∈ k'.taken) : Mirror D ω k' t' ⟨s', B.T, B.C⟩ := by
  have keep {n' : ℕ} {v} (ne : n' ≠ n) (h : B.s.nonces[n']? = some v) : s'.nonces[n']? = some v := by
    rw [e]; exact (List.getElem?_set_ne ne.symm).trans h
  refine take_mirror m cm gr rc (by rw [e]) (by rw [e]; exact ⟨rfl, rfl⟩) ⟨ks.1, ks.2.1, ks.2.2.1, ks.2.2.2.1⟩ fun C le => ?_
  have G := m.good C le
  obtain ⟨hi, has, ⟨n1, lv⟩, hd, -⟩ := G.signers.ok i r z hz
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 has
  refine take_signers G.signers G.reach (rc C le).2 cm.stable k1 k2 ks.2.2.2.2 (by rw [e]) (by rw [e]; exact ⟨rfl, rfl, rfl⟩)
    (fun i' r' b' n' ne h1 h2 => keep (fun f => ne ?_) h2) ⟨hi, by rw [Links.holderKey_stable G.reach.core (rc C le).2 hy]; rfl,
      ⟨n1.erase _, fun b' hb => ?_⟩, fun u hu => (List.mem_append.1 hu).elim (fun o => ?_) (new u), nd⟩ t1
    fun j lab nm f => by rw [e] at f; exact (List.mem_append.1 f).imp_right (t2 _ _ _)
  · subst f
    obtain ⟨-, rfl, rfl⟩ := given_number m.numbered h1 giv; rfl
  · obtain ⟨h1, h2⟩ := (n1.mem_erase_iff).1 hb
    obtain ⟨n', f1, f2⟩ := lv b' h2
    exact ⟨n', cm.stable.lists.2.2.2.2.subset f1, keep (fun f => h1 (given_number m.numbered (f ▸ f1) giv).1) f2⟩
  · obtain ⟨a, d, H⟩ := hd u o
    exact ⟨a, d, H.frame cm.stable (rc C le).2.takes (by rw [e]; exact ⟨rfl, rfl, rfl⟩)⟩
theorem request_rules (h : q.Rules (c.setting r 0)) : (k.request r q).Rules := requestOf_rules h
theorem request_nonce (h : i ∈ q.S (c.setting r 0)) :
    (k.request r q).nonces i = k.signerNo r i (q.nonces.getD ((q.S (c.setting r 0)).idxOf i) []) := if_pos h

theorem req_groups {y : Spoken c} (req : y.2.req = k.request r q) {g} : g ∈ y.2.req.groups ↔ ∃ x ∈ q.groups, x.val = g := by
  rw [req]; exact List.mem_map
theorem req_senders {y : Spoken c} (req : y.2.req = k.request r q) {a} : a ∈ y.2.req.senders ↔ a ∈ q.A (c.setting r 0) := by
  rw [req]; exact List.mem_toFinset
theorem go_macOf {x : Inp} {own v} (h : Go D.u τ (macOf r (.mac x, own)) t v t') :
    v = ofFn (if own then D.u (.hid r (.mac x)) else D.g (.mac x) : Fin 32 → Fin 256) := by
  cases own <;> (obtain ⟨_, f, rfl⟩ := (go_map (p := use _)).1 h; rw [(go_use.1 f).1]; rfl)
theorem take_pub (rules : q.Rules (c.setting r 0)) {y : Spoken c} (req : y.2.req = k.request r q) {lane : Fin q.groups.length → Fin c.k → Lane}
    (pub : y.2.pub = ofFn fun p l => ((lane p l).1, (lane p l).d)) (p : Fin q.groups.length) (ln : Fin c.k) :
    Name.pub (p := c.p) (y.2, q.groups[p].val, ln) = some ((lane p ln).1, (lane p ln).d) := by
  have nd : (q.groups.map (·.val)).Nodup := rules.2.1.map (ZMod.val_injective _)
  have : (k.request r q).groups.idxOf? q.groups[p].val = some p.val := by
    rw [List.idxOf?_eq_some_iff]
    refine ⟨(List.length_map _).symm ▸ p.2, List.getElem_map _, fun j hj f => ?_⟩
    have := nd.getElem_inj_iff (i := j) (j := p) (hi := by simp; omega) (hj := by simp)
    simp only [Notes.request, requestOf, List.getElem_map] at f this
    have := this.1 f; omega
  simp only [Name.pub, req, this, pub, Option.bind_some, List.getElem?_ofFn, p.2, dif_pos, Option.map_some]
theorem take_nodup {G : List Fq} (nd : G.Nodup) (l : Dig) (S : List (Fin c.N)) (f : Fin G.length → Fin c.k → Bool) :
    (((List.finRange _).flatMap fun p => ((List.finRange c.k).filter (f p)).map fun s : Fin c.k =>
      (((l, .ofNat _ G[p].val, .ofNat _ s.val), S, .held) : GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)).map (·.1)).Nodup := by
  have val (x : Fq) : (Fin.ofNat (2 ^ 32) x.val).val = x.val := Nat.mod_eq_of_lt (value_lt _)
  have val' (s : Fin c.k) : (Fin.ofNat (2 ^ 32) s.val).val = s.val := Nat.mod_eq_of_lt (by
    have := s.2; obtain ⟨-, ⟨_, _, _, _⟩, ⟨_, _⟩, -⟩ := c.valid; omega)
  rw [List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun p _ => ?_, (List.nodup_finRange _).pairwise_of_forall_ne fun p _ p' _ ne => ?_⟩
  · rw [List.map_map]
    refine ((List.nodup_finRange _).filter _).map fun s s' h => Fin.ext ?_
    have := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).2
    rwa [val', val'] at this
  · simp only [Function.onFun, List.map_map, List.disjoint_left, List.mem_map, Function.comp]
    rintro _ ⟨s, -, rfl⟩ ⟨s', -, h⟩
    have := congrArg Fin.val (Prod.mk.inj (Prod.mk.inj h).2).1
    rw [val, val] at this
    exact ne (Fin.ext (nd.getElem_inj_iff.1 (ZMod.val_injective _ this)).symm)
/-- A take that passes: the new attempts are the model's. -/
theorem take_new (m : Mirror D ω k t B) (cm : TakeKept D ω k k' t' ⟨s', B.T, B.C⟩) (gr : Grows t t') (hz : k.signers i r = some z)
    (rules : q.Rules (c.setting r 0) ∧ i ∈ q.S (c.setting r 0)) {n} (live : B.s.nonces[n]? = some (i, true)) {y : Spoken c}
    (full : Full k y) (fm : Formed D k y (q.S (c.setting r 0))) (run : y.2.rid.run = r) (req : y.2.req = k.request r q)
    (num : (y.2.req.nonces i).val = n) {lane : Fin q.groups.length → Fin c.k → Lane}
    (pub : y.2.pub = ofFn fun p l => ((lane p l).1, (lane p l).d)) {nm}
    (hnm : ∀ g ∈ q.groups, ∀ a ∈ q.A (c.setting r 0), a ∈ c.Ch → nm g.val a = namedAt D.O D.zero i r (q.S (c.setting r 0)) (labelAt D y) g.val a)
    (e : s' = { B.s with nonces := B.s.nonces.set n (i, false), takes := B.s.takes ++ [(i, y.2, nm)] })
    (kt : k'.taken = k.taken ++ [(i, r, labelAt D y, y.2)]) :
    (∀ (p : Fin q.groups.length) (ln : Fin c.k), (lane p ln).1 = false → HeldOk D k' s' i r
      ((labelAt D y, .ofNat _ q.groups[p].val, .ofNat _ ln.val), q.S (c.setting r 0), .held) (y.2, q.groups[p].val, ln) (lane p ln).d) ∧
    (∀ u ∈ z.held, u.1.1 ≠ labelAt D y) ∧ ∀ a : Engine.Name c.p, a.1 = y.2 → B.s.took a i = none := by
  have G := m.good _ (.refl _)
  have untaken (a : Engine.Name c.p) (ha : a.1 = y.2) : B.s.took a i = none := by
    rw [Engine.State.took, Option.map_eq_none_iff, List.find?_eq_none]
    rintro ⟨i', lab, x⟩ hm f
    obtain ⟨rfl, rfl⟩ : i' = i ∧ lab = a.1 := by simpa using f
    have := (G.reach.basic.takes _ _ _ hm).2.2.2.2.1
    rw [ha, num, live] at this
    cases this
  have fresh : k.taken.find? (fun x => x.1 = i ∧ x.2.1 = r ∧ x.2.2.1 = labelAt D y) = none := List.find?_eq_none.2 fun ⟨i', r', l, lab⟩ hm f => by
    obtain ⟨rfl, rfl, rfl⟩ : i' = i ∧ r' = r ∧ l = labelAt D y := by simpa using f
    obtain ⟨y', f1, rfl, f2, -, x, f3⟩ := G.signers.taken _ _ _ _ hm
    have := m.numbered.apart.dig_inj (G.labels.formed y full.1).2 (G.labels.formed y' f1.1).2 (congrArg ofFn f2)
    obtain rfl := List.inj_on_of_nodup_map G.labels.nodup full.1 f1.1 (Prod.mk.inj this).2
    have := untaken (y.2, 0, ⟨0, c.ok.1.1⟩) rfl
    rw [Engine.State.took, Option.map_eq_none_iff, List.find?_eq_none] at this
    exact this _ f3 (by simp)
  refine ⟨fun p ln h => ?_, fun u hu f => ?_, untaken⟩
  · have un := untaken (y.2, q.groups[p].val, ln) rfl
    have h1 : (Fin.ofNat (2 ^ 32) q.groups[p].val).val = q.groups[p].val := Nat.mod_eq_of_lt (value_lt _)
    have h2 : (Fin.ofNat (2 ^ 32) ln.val).val = ln.val := Nat.mod_eq_of_lt (by
      have := ln.2; obtain ⟨-, ⟨_, _, _, _⟩, ⟨_, _⟩, -⟩ := c.valid; omega)
    have mem : q.groups[p].val ∈ y.2.req.groups := (req_groups req).2 ⟨_, List.getElem_mem _, rfl⟩
    refine ⟨⟨?_, run, y, full.mono cm.stable, fm.mono cm.stable, rfl, rfl, mem⟩, rules.2, ⟨nm, ?_, fun a ha hc =>
      hnm _ (List.getElem_mem _) a ((req_senders req).1 ha) hc⟩, ?_, by rw [e]; exact take_unsent G.reach un⟩
    · simp only [Notes.attempt, kt, List.find?_append, fresh, Option.none_or, List.find?_cons, and_self, decide_true, Option.bind_some, h1, h2,
        ln.2, dif_pos]
    · rw [Engine.State.took, Option.map_eq_none_iff] at un
      rw [e, Engine.State.took, List.find?_append, un]; simp
    · rw [take_pub rules.1 req pub, h]
  · obtain ⟨a, d, H⟩ := (G.signers.ok i r z hz).2.2.2.1 u hu
    have := H.named.1
    rw [Notes.attempt, f, fresh] at this; cases this

theorem take_step [Wide] (D : Lot c) (i : Fin c.N) (r : Run c.p) (b : Bytes) (hq) : Step D (.inl ⟨.take i r b, hq⟩) := by
  intro τ ω k B t v k' B' t' m g nb
  have cm := take_common m g nb
  have gr := take_grows g
  obtain ⟨t₁, t₂, g1, g2, gr2, -⟩ := go_step g
  have gr1 : Grows t₁ t' := (steady_grows.served _ _ _ _ _ _ _ _ g2).trans gr2
  change Go _ _ (serveT (serve ω _) (toParty k (k.signers i r) (Small b) _ _) B) _ _ _ at g2
  clear g
  unfold toParty at g2
  rcases hz : k.signers i r with _ | z <;> rw [hz] at g2 <;> dsimp only at g2
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2; cases e
    refine ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr ?_⟩
    obtain rfl := take_pure_inj e
    rw [(h.parties _ (.refl _)).noSigner i r hz]
    exact ⟨rfl, h⟩
  split_ifs at g2 with hb sm
  rotate_left
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2; cases e
    refine ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr ?_⟩
    obtain rfl := take_pure_inj e
    obtain ⟨share, pk, y, -, hy, o⟩ := take_party m h hz
    obtain ⟨-, sp, hs, -, -, -, hh⟩ := o _ (.refl _)
    rw [hy, ofParty, if_neg (not_not.2 hb), if_neg fun f => sm (by rw [GyreHelped.Small, ← hh.length_eq, ← hs.held.length_eq]; exact f)]
    exact ⟨rfl, h⟩
  · obtain ⟨e, rfl, -⟩ := serves_pure.1 g2; cases e
    refine ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr ?_⟩
    obtain rfl := take_pure_inj e
    obtain ⟨share, pk, y, -, hy, -⟩ := take_party m h hz
    rw [hy, ofParty, if_pos hb]
    exact ⟨rfl, h⟩
  have early {a} (g2 : Go D.u τ (serveT (serve ω (whereOf D.zero k (.inl ⟨.take i r b, hq⟩))) (pure (Except.error a, k)) B) t₁ ((v, k'), B') t₂)
      (no : ∀ pk (y : HolderKey (c.setting r pk)), y.me = i → accept D.O y z.live b = (.error a, z.live)) : Mirror D ω k' t' B' ∧
      (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B → host D.key D.g ω (.inl ⟨.take i r b, hq⟩) st = pure y →
        y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨e, rfl, -⟩ := serves_pure.1 g2; cases e
    exact ⟨take_idle m cm gr, fun _ _ _ st y h e => .inr (take_close (more := []) m h hz hb sm (.refl _) (.refl _) rfl ⟨rfl, rfl, rfl⟩
      (fun _ _ _ => rfl) (by rw [hz, List.append_nil]) (fun _ _ _ _ f _ _ => .inl f) (fun pk y me _ => ⟨_, no pk y me, rfl, .nil⟩) e)⟩
  unfold take at g2
  dsimp only at g2
  rcases rd : read (takeBytes c.k) b with _ | ⟨⟨q, rid, shown, given⟩, fits⟩ <;> rw [rd] at g2 <;> dsimp only at g2
  · exact early g2 fun pk y _ => by rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
  by_cases rules : q.Rules (c.setting r 0) ∧ i ∈ q.S (c.setting r 0)
  swap
  · rw [if_pos rules] at g2
    exact early g2 fun pk y me => by rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]; exact if_pos (me ▸ rules)
  rw [if_neg (not_not.2 rules)] at g2
  rcases sh : read (shownBytes (g := q.groups.length) (k := c.k)) shown with _ | lane <;> rw [sh] at g2 <;> dsimp only at g2
  · exact early g2 fun pk y me => by
      rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
      dsimp only
      rw [if_neg (not_not.2 (me ▸ rules)), show read (shownBytes (k := (c.setting r pk).k)) shown = _ from sh]
  by_cases mem : q.nonces.getD ((q.S (c.setting r 0)).idxOf i) [] ∈ z.live
  swap
  · rw [if_pos mem] at g2
    exact early g2 fun pk y me => by
      rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
      dsimp only
      rw [if_neg (not_not.2 (me ▸ rules)), show read (shownBytes (k := (c.setting r pk).k)) shown = _ from sh]
      exact if_pos (me ▸ mem)
  rw [if_neg (not_not.2 mem)] at g2
  clear early
  have G := m.good _ (.refl _)
  obtain ⟨hi, has, ⟨-, lv⟩, hd, nh⟩ := G.signers.ok i r z hz
  obtain ⟨n, giv, live⟩ := lv _ mem
  have num : ((k.request r q).nonces i).val = n := by rw [request_nonce rules.2, given_no m.numbered giv]
  have rq : (k.request r q).Rules := request_rules rules.1
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := rules.1.facts
  obtain ⟨⟨l, k₁⟩, B₁, t₃, g3, g4⟩ := serves_bind.1 g2
  obtain ⟨e1, rfl, -⟩ := go_hashed g3
  obtain ⟨el, rfl⟩ := Prod.mk.inj e1
  clear g2 g3 e1
  dsimp only at g4
  generalize hν : q.nonces.getD ((q.S (c.setting r 0)).idxOf i) [] = ν at mem giv g4
  have spec (pk) (y : HolderKey (c.setting r pk)) (me : y.me = i) : accept D.O y z.live b =
      if given ≠ xorAll ((q.A (c.setting r 0)).map fun a => GyreHelped.mac D.O (y.helper a) a i l) then (.error .Echo, z.live.erase ν)
      else (.ok ((List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
        ⟨(l, .ofNat _ q.groups[p].val, .ofNat _ s.val), q.S (c.setting r 0), (lane p s).d,
          .of (q.S (c.setting r 0)) fun x => ∑ a ∈ (requestOf r q).senders, helperWeight (requestOf r q).senders a (lanePt s) *
            GyreHelped.masks D.O (y.helper a) a i l q.groups[p] x⟩), z.live.erase ν) := by
    subst me el hν
    rw [accept, show read (takeBytes (c.setting r pk).k) b = _ from rd]
    dsimp only
    refine (if_neg (not_not.2 rules)).trans ?_
    rw [show read (shownBytes (k := (c.setting r pk).k)) shown = _ from sh]
    exact if_neg (not_not.2 mem)
  have refuse {t₄} (g : Go D.u τ (serveT (serve ω (whereOf D.zero k (.inl ⟨.take i r b, hq⟩))) (do
        let _ ← play (.accept i ⟨⟨r, 0, 0⟩, k.request r q, []⟩ 0)
        pure (Except.error Abort.Echo, Notes.put i r { k with seen := ((label "label", [ofFn (dig r), rid, q.bytes, shown]),
          D.u (.dig (label "label", [ofFn (dig r), rid, q.bytes, shown]))) :: k.seen } { z with live := z.live.erase ν })) B₁) t₄ ((v, k'), B') t₂)
      (wrong : τ = true → D.Sound → ¬ t'.twice →
        given ≠ xorAll ((q.A (c.setting r 0)).map fun a => GyreHelped.mac D.O (ofFn (D.key r (.inr i) (.inl a))) a i l)) : Mirror D ω k' t' B' ∧
      (τ = true → D.Sound → ¬ t'.twice → ∀ st y, Coded D ω k st B₁ → host D.key D.g ω (.inl ⟨.take i r b, hq⟩) st = pure y →
        y.2.void ∨ (y.1 = v ∧ Coded D ω k' y.2 B')) := by
    obtain ⟨u, B₂, t₅, g5, g6⟩ := serves_bind.1 g
    obtain ⟨-, rfl, -, rc⟩ := take_pure (mv := .accept i ⟨⟨r, 0, 0⟩, k.request r q, []⟩ 0) rfl rfl
      (out := (false, { B₁.s with nonces := B₁.s.nonces.set n (i, false) })) (fun C => by
        simp only [answer, answerWith, num, live]
        obtain ⟨a, ha, ht⟩ := take_honest rq
        rw [if_pos ⟨hi, trivial, rq, mem_signers.2 rules.2⟩, if_neg fun f => (G.labels.said a _ (f.1 a ha ht)).1 rfl]) m (go_play.1 g5)
    obtain ⟨e, rfl, -⟩ := serves_pure.1 g6
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨take_struck' (tk := []) (more := []) m cm gr hz rc giv (by simp) ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => put_off)
      (by rw [put_self, List.append_nil]) nofun (by rwa [List.append_nil]) (fun _ _ _ _ => .inl) nofun, fun h1 so h2 st y h e => .inr ?_⟩
    exact take_close (more := []) m h hz hb sm cm.stable (rc _ (.refl _)).2 rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => put_off)
      (by rw [put_self, List.append_nil]) (fun _ _ _ _ f _ _ => .inl f)
      (fun pk y me hl => ⟨_, (spec pk y me).trans (if_pos (hl ▸ wrong h1 so h2)), rfl, .nil⟩) e
  have len (a : Fin c.M) : (GyreHelped.mac D.O (ofFn (D.key r (.inr i) (.inl a))) a i l).length = 32 := by simp [GyreHelped.mac]
  split at g4
  · rename_i no
    refine refuse g4 fun h1 so h2 right => ?_
    obtain ⟨a₀, h₀⟩ : ∃ a₀, (q.A (c.setting r 0)).find? (fun a => a ∉ c.Ch ∧
        ∀ x ∈ k.labels.find? (·.1 = [ofFn (dig r), rid, q.bytes, shown]), (a, x) ∉ k.spoken) = some a₀ := by
      refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ?_)
      rcases fd : k.labels.find? (·.1 = [ofFn (dig r), rid, q.bytes, shown]) with _ | y
      · obtain ⟨a, ha, ht⟩ := take_honest rq
        exact ⟨a, mem_senders.1 ha, @decide_eq_true _ (_) ⟨ht, fun x hx => by rw [fd] at hx; cases hx⟩⟩
      · have := Option.filter_eq_none_iff.1 no y fd
        by_contra all
        exact this (@decide_eq_true _ (_) fun a ha hc => by_contra fun f => all ⟨a, ha, @decide_eq_true _ (_) ⟨hc, fun x hx => by rw [fd] at hx; cases hx; exact f⟩⟩)
    have good : a₀ ∉ c.Ch := by have := List.find?_some h₀; exact (@of_decide_eq_true _ (_) this).1
    simp only [probes, hz, rd] at g1
    rw [if_pos ⟨hb, sm, rules.1, rules.2, by rw [sh]; rfl, hν ▸ mem⟩, h₀] at g1
    obtain ⟨l', t₄, g5, g6⟩ := go_bind.1 g1
    obtain rfl : l' = l := (go_use.1 g5).1.trans el.symm
    obtain ⟨rest, t₅, g7, g8⟩ := go_bind.1 g6
    obtain rfl := go_macs (g := fun a => GyreHelped.mac D.O (ofFn (D.key r (.inr i) (.inl a))) a i l') (fun a _ x _ f => by
      rw [go_macOf f]
      by_cases bad : a ∈ c.Ch
      · rw [decide_eq_false (not_not.2 bad)]; exact (take_mac so hi a l').1 bad
      · rw [decide_eq_true bad]; exact (take_mac so hi a l').2 bad) g7
    unfold Go probe at g8
    split_ifs at g8
    · cases g8; exact h2 (gr1.twice trivial)
    · obtain ⟨x, t₆, g9, g10⟩ := go_bind.1 g8
      refine nb (gr1.bad ?_)
      rw [go_flag.1 g10, (go_use.1 g9).1, right, xor_move (List.mem_of_find?_eq_some h₀) len, ← (take_mac so hi a₀ l').2 good,
        zero_good (x := .inr i) (y := .inl a₀) hi good]
      exact .inr rfl
  rename_i y found
  obtain ⟨fd, ok'⟩ := Option.filter_eq_some_iff.1 found
  have spoke := @of_decide_eq_true _ (_) ok'
  have hy : y ∈ k.labels := List.mem_of_find?_eq_some fd
  have inp : y.1 = [ofFn (dig r), rid, q.bytes, shown] := by simpa using List.find?_some fd
  obtain ⟨⟨S, fm⟩, -⟩ := G.labels.formed y hy
  obtain ⟨q', rid', lane', fits', -, e1, eS, -, -, req, pub⟩ := id fm
  rw [inp] at e1
  simp only [List.cons.injEq, and_true] at e1
  obtain ⟨e1, -, e2, e3⟩ := e1
  have run : y.2.rid.run = r := Fin.ext (dig_inj (run_lt _) (run_lt _) e1.symm)
  obtain rfl : q = q' := (Request.bytes_inj (a := []) (b := []) fits.1 fits' (by simpa using e2)).1
  obtain rfl : lane = lane' := Hand.shownBytes_injective ((read_some sh).trans e3)
  rw [run] at req eS
  subst eS
  have full : Full k y := ⟨hy, fun a ha => spoke a ((req_senders req).1 ha)⟩
  obtain rfl : l = labelAt D y := by rw [el, labelAt, inp]; rfl
  obtain ⟨F, B₂, t₄, g5, g6⟩ := serves_bind.1 g4
  obtain ⟨hF, rfl, -⟩ := go_fetch g5
  have inL {x : Point} {o : Bool} (f : (x, o) ∈ (q.groups.flatMap fun g => ((q.A (c.setting r 0)).filter (· ∈ c.Ch)).map fun a : Fin c.M =>
      (maskAt (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y) g, false)) ++ (q.A (c.setting r 0)).map fun a : Fin c.M =>
      (macAt (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y), decide (a ∉ c.Ch))) : F x = if o then D.u (.hid r x) else D.g x := by
    rw [hF]
    refine fetched_hit f fun o' f' => ?_
    have one {o} (f : (x, o) ∈ (q.groups.flatMap fun g => ((q.A (c.setting r 0)).filter (· ∈ c.Ch)).map fun a : Fin c.M =>
        (maskAt (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y) g, false)) ++ (q.A (c.setting r 0)).map fun a : Fin c.M =>
        (macAt (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y), decide (a ∉ c.Ch))) : ((∃ z, x = .val z) ∧ o = false) ∨
        ∃ a : Fin c.M, x = macAt (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y) ∧ o = decide (a ∉ c.Ch) := by
      rcases List.mem_append.1 f with f | f
      · obtain ⟨_, -, f⟩ := List.mem_flatMap.1 f
        obtain ⟨_, -, f⟩ := List.mem_map.1 f
        exact .inl ⟨⟨_, (Prod.mk.inj f).1.symm⟩, (Prod.mk.inj f).2.symm⟩
      · obtain ⟨a, -, f⟩ := List.mem_map.1 f
        exact .inr ⟨a, (Prod.mk.inj f).1.symm, (Prod.mk.inj f).2.symm⟩
    rcases one f with ⟨⟨_, h1⟩, rfl⟩ | ⟨a, h1, rfl⟩ <;> rcases one f' with ⟨⟨_, h2⟩, rfl⟩ | ⟨a', h2, rfl⟩
    · rfl
    · cases h1.symm.trans h2
    · cases h1.symm.trans h2
    · have := h1.symm.trans h2
      simp only [macAt, Prod.mk.injEq, Point.mac.injEq, List.cons.injEq] at this
      rw [Fin.ext (le4_inj (helper_lt _) (helper_lt _) this.2.2.1)]
  have macs (so : D.Sound) : ((q.A (c.setting r 0)).map fun a => GyreHelped.mac (oraclesOf F) (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y)) =
      (q.A (c.setting r 0)).map fun a => GyreHelped.mac D.O (ofFn (D.key r (.inr i) (.inl a))) a i (labelAt D y) := by
    refine List.map_congr_left fun a ha => ?_
    show ofFn (F (macAt _ a i _)) = _
    rw [inL (List.mem_append_right _ (List.mem_map.2 ⟨a, ha, rfl⟩))]
    by_cases bad : a ∈ c.Ch
    · rw [decide_eq_false (not_not.2 bad)]; exact (take_mac so hi a _).1 bad
    · rw [decide_eq_true bad]; exact (take_mac so hi a _).2 bad
  split_ifs at g6 with tags
  · exact refuse g6 fun _ so _ => macs so ▸ tags
  obtain ⟨u, B₃, t₅, g7, g8⟩ := serves_bind.1 g6
  obtain ⟨nm, hnm⟩ : ∃ nm : ℕ → Fin c.p.M → Layer.Share lock c.p.N, (fun (g : ℕ) (a : Fin c.M) => Share.of (q.S (c.setting r 0))
    (GyreHelped.masks (oraclesOf F) (ofFn (D.zero r (.inr i) (.inl a))) a i (labelAt D y) g)) = nm := ⟨_, rfl⟩
  replace g7 : Go D.u τ (back ω _ (.accept i y.2 nm) B₂) t₄ (u, B₃) t₅ := hnm ▸ go_play.1 g7
  obtain ⟨-, rfl, -, rc⟩ := take_pure (mv := .accept i y.2 nm) rfl rfl
    (out := (true, { B₂.s with nonces := B₂.s.nonces.set n (i, false), takes := B₂.s.takes ++ [(i, y.2, nm)] })) (fun C => by
      have has' : (holderKey GyreHelped.expand slots (tableOf ω C) B₂.s i r).isSome :=
        ((keyAgree_tableOf (ω := ω) (C := C) (C' := B₂.C) r).holderKey_eq GyreHelped.expand slots B₂.s i).symm ▸ has
      simp only [answer, answerWith, req, num, live]
      rw [if_pos ⟨hi, trivial, rq, mem_signers.2 rules.2⟩, if_pos ⟨fun a ha hc => (G.labels.spoken a y (spoke a (mem_senders.1 ha) hc)).2.1,
        run ▸ _root_.GyreHelped.Links.born_of_key c.ok G.reach has, by
          rw [run, (keyAgree_tableOf (ω := ω) (C := C) (C' := B₂.C) r).holderKey_eq GyreHelped.expand slots _ i]; exact has⟩]) m g7
  obtain ⟨e, rfl, -⟩ := serves_pure.1 g8
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  clear g4 g5 g6 g7 g8 refuse
  obtain ⟨fresh, apart, untaken⟩ := take_new m cm gr hz rules live full fm run req (req ▸ num) pub (nm := nm) (fun g hg a ha bad => by
    rw [← hnm]
    unfold namedAt
    simp only [ZMod.natCast_zmod_val]
    refine congrArg (Share.of _) (funext fun x => ?_)
    exact congrArg (fun v : Stream => if h : x < 2 ^ 30 then v ⟨x, h⟩ else 0)
      (inL (List.mem_append_left _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, @decide_eq_true _ (_) bad⟩, rfl⟩⟩)))) rfl rfl
  obtain ⟨new, hnew⟩ : ∃ new, ((List.finRange _).flatMap fun p => ((List.finRange c.k).filter fun s => !(lane p s).1).map fun s : Fin c.k =>
    (((labelAt D y, .ofNat _ q.groups[p].val, .ofNat _ s.val), q.S (c.setting r 0), .held) :
      GyreHelped.Name × List (Fin c.N) × GyreHelped.Stage)) = new := ⟨_, rfl⟩
  have inNew {u} : u ∈ new ↔ ∃ (p : Fin q.groups.length) (s : Fin c.k), (lane p s).1 = false ∧
      ((labelAt D y, .ofNat _ q.groups[p].val, .ofNat _ s.val), q.S (c.setting r 0), .held) = u := by
    rw [← hnew, List.mem_flatMap]
    exact ⟨fun ⟨p, _, h⟩ => let ⟨s, hs, e⟩ := List.mem_map.1 h; ⟨p, s, by simpa using (List.mem_filter.1 hs).2, e⟩,
      fun ⟨p, s, h, e⟩ => ⟨p, List.mem_finRange _, List.mem_map.2 ⟨s, List.mem_filter.2 ⟨List.mem_finRange _, by simp [h]⟩, e⟩⟩⟩
  have nd : ((z.held ++ new.reverse).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨nh, ?_, fun a ha a' ha' f => ?_⟩
    · rw [List.map_reverse, List.nodup_reverse, ← hnew]; exact take_nodup rules.1.2.1 _ _ _
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 ha'
      obtain ⟨p, s, -, rfl⟩ := inNew.1 (List.mem_reverse.1 hu')
      exact apart u hu (congrArg (·.1) f)
  subst hnew
  refine ⟨take_struck' m cm gr hz rc giv rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ _ => put_off) put_self (fun u hu => ?_) nd (fun j r' l lab f => ?_)
    fun j lab x f => ?_, fun _ so _ st w h e => .inr (take_close m h hz hb sm cm.stable (rc _ (.refl _)).2 rfl ⟨rfl, rfl, rfl⟩ (fun _ _ => put_off)
      put_self (fun j a x d f1 f2 f3 => ?_) (fun pk x me hl => ⟨_, (spec pk x me).trans (if_neg (by rw [hl]; exact fun f => tags (macs so ▸ f))), ?_, ?_⟩) e)⟩
  · obtain ⟨p, s, h, rfl⟩ := inNew.1 (List.mem_reverse.1 hu); exact ⟨_, _, fresh p s h⟩
  · refine (List.mem_append.1 f).imp_right fun f => ?_
    cases List.mem_singleton.1 f
    exact ⟨y, full.mono cm.stable, rfl, rfl, run.symm, nm, by simp⟩
  · cases List.mem_singleton.1 f
    exact ⟨_, List.mem_append_right _ (by rw [run]; exact List.mem_singleton_self _)⟩
  · rw [Engine.State.took, List.find?_append] at f1
    rcases old : B₂.s.takes.find? (fun x => x.1 = j ∧ x.2.1 = a.1) with _ | x'
    swap
    · exact .inl (by rw [Engine.State.took, old]; rwa [old] at f1)
    obtain ⟨lab, gn, s⟩ := a
    obtain ⟨rfl, rfl⟩ : i = j ∧ y.2 = lab := by
      by_contra ne
      rw [old, Option.none_or, List.find?_cons_of_neg (by simpa using ne)] at f1; cases f1
    obtain ⟨x', hx, rfl⟩ := (req_groups req).1 f3
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    by_cases lv : (lane ⟨p, hp⟩ s).1 = false
    · exact .inr ⟨_, List.mem_reverse.2 (inNew.2 ⟨⟨p, hp⟩, s, lv, rfl⟩), (fresh ⟨p, hp⟩ s lv).named.2.2, run⟩
    · have := take_pub rules.1 req pub ⟨p, hp⟩ s
      exact absurd (congrArg Prod.fst (Option.some.inj (this.symm.trans f2))) lv
  · simp only [Except.map, List.length_flatMap, List.length_map]
  · rw [List.map_reverse]
    refine List.rel_reverse ?_
    simp only [Except.toOption, Option.getD_some, List.map_flatMap, List.map_map]
    refine List.rel_flatMap (R := fun a b => a = b) (List.forall₂_same.2 fun _ _ => rfl) fun p p' e' => ?_
    subst e'
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun s hs => ⟨rfl, rfl, rfl, fun a d H => ?_⟩
    obtain ⟨rfl, rfl⟩ := (fresh p s (by simpa using (List.mem_filter.1 hs).2)).unique H (.refl _)
    refine ⟨rfl, ?_⟩
    simp only [Function.comp, hl]
    have := (take_share' h.masks G.labels fm full run hi rules.2 (n := q.groups[p]) ((req_groups req).2 ⟨_, List.getElem_mem _, rfl⟩) s).resolve_right
      (not_not.2 so)
    rwa [req] at this
end Refine.GyreHelpedBatch.Play.Hashed
