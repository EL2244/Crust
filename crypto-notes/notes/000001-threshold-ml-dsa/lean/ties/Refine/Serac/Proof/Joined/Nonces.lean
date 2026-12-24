import Refine.Serac.Proof.Joined.Hands
import Refine.Serac.Proof.Joined.Plans
import Refine.Serac.Proof.Joined.NoncePlan
import Refine.Serac.Proof.Joined.SimWide
import Refine.Serac.Proof.Programs
import Refine.Serac.Proof.Nonces
/-! # Batches of nonces meet no halt (a read or a give out of place) -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine (run.Run keys.Keys)
open seed_engine.program (Plan Wire Public)
open Refine.SeedEngine.Batch (Party node step IsWire IsShown)
open Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores (Serves Source Disclosed)
open Refine.NunatakCores.Prep.Sound (Ok disclosed_there)
open Refine.Serac.Nonces (mask)
open Turn
variable {aes : Cipher} {r : run.Run} {x : Party} {k : ℕ} {l : nonces.Slot}

theorem latest_rounds {P : Plan} (h : Batch.Plain P) : NunatakCores.latest P ≤ Batch.rounds P := Batch.Build.most_le fun a ha => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 ha
  obtain ⟨p, hp, rfl⟩ := exists_step hs
  exact (h.steps p hp).2.2.2.2.1
theorem nonce_may (h : Ok x) {w ring c t} (g : NunatakCores.Given x.plan w ring c t 0) (d : x.done ≤ t) : x.MayGive w.val ring c :=
  ⟨g.1.1, g.2, h.until (g.1.2.1 ▸ d)⟩
theorem stores_there (h : Ok x) {u c} (s : Stores x.plan u c) (d : (Batch.shown x.plan u.val).ready.val ≤ x.done) :
    IsShown x.plan u.val .Bit c ∧ (x.mem.publics u.val).There :=
  let ⟨p, a, b, e⟩ := s
  ⟨a.1, h.at.1.publics p a.2.2.1 (a.2.2.2 ▸ d) (fun z => by rw [e] at z; cases z.2.2) u b⟩
theorem source_ring (h : Sim aes r x) {w b c n} (s : Source x.plan w (.Z b) c .All) :
    Finds (point w >>= ring (Batch.deg x.plan) n) r (·.length = c) :=
  have z := wire_small h.ok.plain s.1.1
  read_finds (point_finds h.runs s.1.1) fun _ i => ring_finds i (drawn_there h.ok s (by simp)) z.1 z.2

theorem nonce_goes (h : Sim aes r x) (s : NonceSlot x.plan k l) (d : x.done = (node x.plan l.x.val).ready.val) :
    Goes aes (Nonces.nonce (Batch.deg x.plan) (held x.plan 17) l) r x fun _ _ => True := by
  obtain ⟨t, g, t1, -, kept⟩ := s.x
  have six := s.lifted.1
  have mem (i) (hi : i < 6) : l.lifted.val[i]! ∈ l.lifted.val := bang_mem (by omega)
  rw [g.1.2.1] at d
  unfold Nonces.nonce
  obtain ⟨b, s0, -⟩ := s.lifted.2 _ (mem 0 (by omega))
  rw [← bind_assoc]
  refine .after (source_ring h s0) (fun y hy => .after (Finds.foldlM (·.length = 1280 * k) (by simp [hy]) fun a i hi ha => ?_)
    (fun y hy => (giveRing_goes h (hy ▸ nonce_may h.ok g d.le) rfl).mono fun _ _ _ _ => trivial) h) h
  obtain ⟨b, s1, s2, s3⟩ := s.lifted.2 _ (mem i (List.mem_range.1 hi))
  have p := disclosed_there h.ok s2 (by omega)
  rw [hy]
  exact (lifted_finds h.runs h.ok.plain s1.1.1 (drawn_there h.ok s1 (by simp)) p.1 p.2 fun u hu =>
    let z := kept u (List.mem_of_getElem? hu); stores_there h.ok z.1 (by omega)).bind fun z hz => .pure (by simp [plusTimes, ha, hz])

theorem inTurn_goes (h : Sim aes r x) (s : NonceSlot x.plan k l) (key : List U64) :
    Goes aes (Nonces.inTurn (Batch.deg x.plan) (held x.plan 17) l key) r x fun _ _ => True := by
  have last : ∀ {r y}, Sim aes r y → Later x y → Goes aes (do
      let P ← plan
      need (l.x.val < P.nodes.val.length)
      if x.done = (node P l.x.val).ready.val then Nonces.nonce (Batch.deg x.plan) (held x.plan 17) l) r y fun _ _ => True := by
    intro r y h e
    refine .after Finds.plan (fun P eP => ?_) h
    rw [eP, plan_eq h.runs, ← e.plan, ← e.done]
    refine .need (e.plan ▸ s.x.choose_spec.1.1.1.1) ?_
    split
    · exact nonce_goes h (e.plan ▸ s) ‹_›
    · exact .pure h trivial
  unfold Nonces.inTurn
  refine .after Finds.done (fun d ed => ?_) h
  rw [ed, done_eq h.runs]
  by_cases d0 : x.done = 0
  · rw [if_pos d0]
    refine Goes.bind (Q := fun _ _ => True) ?_ fun _ _ _ h e _ => by rw [if_neg (by omega)]; exact last h e
    unfold Nonces.joined
    rw [← bind_assoc]
    refine .after (source_ring h s.mask.1) (fun y hy => (giveRing_goes (h := held x.plan 17) h (by rw [List.length_map, hy]; exact nonce_may h.ok s.mask.2.2 d0.le) rfl).bind
      fun _ _ z h' e _ => ?_) h
    have := giveRing_goes (w := l.key) (n := 17#usize) h' (y := pointsG _ _ 1280 key)
      (by simpa [pointsG] using nonce_may h'.ok (e.plan ▸ s.key) (e.done ▸ d0.le)) rfl
    rw [e.plan] at this
    exact this.mono fun _ _ _ _ => trivial
  rw [if_neg d0]
  by_cases d1 : x.done = 1
  · rw [if_pos d1]
    refine .after (Finds.mapM (S := fun _ _ => True) fun y hy => ?_) (fun θ _ => ?_) h
    · obtain ⟨b, s1, s2, s3⟩ := s.lifted.2 y hy
      have p := disclosed_there h.ok s2 (by omega)
      have z := wire_small h.ok.plain s1.1.1
      exact read_finds (told_finds h.runs p.1) fun _ i => (numbers_finds i p.2 z.1 z.2).mono fun _ _ => trivial
    · split
      · exact .throw h _
      · exact last h (.refl x)
  · rw [if_neg d1]; exact last h (.refl x)

variable {sh : key.Share} {L : nonces.Layout}
theorem deg_served {p : profile.Profile} {P : Plan} (h : Serves P.terms p.cores) : NunatakCores.deg p.cores = Batch.deg P := by
  simp only [NunatakCores.deg, Batch.deg, degreeOf, h.1, h.2.2]
theorem nonceTurn_goes (h : Sim aes r x) (y : NonceLays sh.group.profile L x.plan) : Goes aes (Nonces.turn sh L) r x fun _ _ => True := by
  unfold Nonces.turn
  refine .after Finds.plan (fun P eP => ?_) h
  rw [eP, plan_eq h.runs, deg_served y.terms.2]
  refine (Goes.forM (fun _ _ => True) h (fun _ _ _ _ _ => trivial) fun a ha r z h e => ?_).mono fun _ _ _ _ => trivial
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem (List.of_mem_zip ha).1
  obtain ⟨k, s⟩ : ∃ k, NonceSlot x.plan k a.1 := ⟨_, by rw [← ei]; exact ((List.forall₂_iff_get.1 y.slots).2 i (y.slots.length_eq ▸ hi) hi).1⟩
  rw [← e.plan] at s ⊢
  exact inTurn_goes h s _

theorem nonceMade_finds (h : Past r x) (y : NonceLays sh.group.profile L x.plan) :
    Finds (Nonces.made sh L) r fun out => out.length = L.count.val ∧ ∀ z ∈ out, z.signers = L.sets.1.val := by
  have pl := h.good.1.1.plain
  have done := (h.extra.final (.inr h.passed)).1
  have lasts : Lasts x.plan x.me x.mem x.done := by have := h.good.2; rwa [h.passed] at this
  have stay {w} (o : Outlasts x.plan w) (b : (node x.plan w.val).ring ≠ .Bit) (t : (node x.plan w.val).ready.val ≤ x.done) :=
    h.lasting (.inr h.passed) _ o.2 (free_of o.1) b t
  unfold Nonces.made
  refine Finds.plan.bind fun P eP => ?_
  rw [eP, plan_eq h.runs]
  refine .need y.terms ((Finds.mapM (S := fun _ _ => True) fun ⟨l, i⟩ m => ?_).bind fun _ _ => .pure ⟨by simp, by simp⟩)
  obtain ⟨hi, el⟩ : ∃ hi : i < L.slots.val.length, L.slots.val[i] = l := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
  subst el
  have hf := y.slots.length_eq ▸ hi
  obtain ⟨s, o1, o2⟩ := (List.forall₂_iff_get.1 y.slots).2 i hf hi
  simp only [List.get_eq_getElem, filled, List.getElem_range] at s o1 o2
  obtain ⟨t, g, -, t2, -⟩ := s.x
  have zx := wire_small pl g.1.1
  have zm := wire_small pl s.mask.2.1.1
  obtain ⟨q, q1, q2, q3⟩ := s.shown
  have there : (x.mem.publics L.slots.val[i].shown.val).There := lasts.publics q q1.2.2.1 (done ▸ (pl.steps q q1.2.2.1).2.2.2.2.1) (fun z => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := pl.steps q q1.2.2.1
    rw [q2] at S
    simp [S.1.1] at z) _ q3
  refine Finds.bind (Q := fun a => L.sets.1.val.testBit sh.me.val → a.length = 1280 * inSlot sh.group.profile L.count.val i) ?_ fun a ha => ?_
  · split
    · exact read_finds (point_finds h.runs g.1.1) fun _ v => (ring_finds v (stay o1 (by rw [g.1.1.2.1]; simp)
        (by have := latest_rounds pl; rw [g.1.2.1]; omega)) zx.1 zx.2).mono fun _ e _ => e
    · exact .pure fun c => absurd c ‹_›
  rw [← bind_assoc]
  refine (read_finds (point_finds h.runs s.mask.2.1.1) fun _ v => primes_finds v (stay o2 (by rw [s.mask.2.1.1.2.1]; simp)
    (by rw [s.mask.2.1.2.1]; omega)) zm.1 zm.2).bind fun b hb => ?_
  rw [← bind_assoc]
  exact (read_finds (told_finds h.runs q1.1) fun _ v => numbers_finds (n := 17#usize) v there zm.1 zm.2).bind fun e he => .need ⟨ha, hb, he⟩ (.pure trivial)

variable [X : serac.Ext]
theorem plansNonces : PlansNonces := fun W _ _ _ _ _ hp ht => (nonces_plan W hp ht).imp fun _ h => ⟨h.1, fun a e => (h.2 a e).1.plain⟩
/-- What holds of a batch of nonces. -/
def NonceInv (aes : Cipher) (sh : key.Share) (k : keys.Keys) (o : order.Order) : party.Running → Prop
  | .Nonces B => FitShare sh ∧ Either k ∧ Nonces.Shaped sh.group.profile B.layout ∧ B.layout.count.val = countOf o.task ∧ B.layout.sets.1 = o.signers ∧
      ∃ x, Between aes B.run x ∧ NonceLays sh.group.profile B.layout x.plan
  | _ => False
theorem noncesKind : Kind 1 := fun W aes A L => ⟨NonceInv aes, by
  intro P b s q o places at' fresh hP e ko _
  obtain ⟨hq, -, -, all⟩ := admitted_facts e
  have hp := hP.share.group.row
  obtain ⟨S, _ | ⟨n, pool⟩ | _⟩ := o <;> cases ko
  obtain ⟨l, e1, k1⟩ := nonces_plan (S := S) (A := q.preparers) (count := n) W hp hP.keys.1.fit.valid
  obtain ⟨r, e2, k2⟩ := joins_ok (aes := aes) W P.share hP.keys.1 s q hq fun a ea => let z := k1 a ea; ⟨z.1, z.2.1, z.2.2.1⟩
  have st := noncesStarts_holds W P.limits _ S n hp hP.limits
  obtain ⟨y, e3, k3⟩ := spec_imp_exists (st.2 P.share P.keys s q l r rfl hP.keys.1.fit.valid e1 e2)
  obtain ⟨_, -, rfl, shape⟩ := spec_imp_exists (st.1 _ _ _ hP.keys.1.fit.valid e1)
  simp only [begin, e3]
  refine ⟨_, map_ok' _ _, fun a ea => ?_⟩
  cases r <;> subst k3 <;> cases ea
  obtain ⟨x, el, B⟩ := k2 _ rfl
  obtain ⟨-, -, -, z, c1, c2, -⟩ := k1 _ el
  exact ⟨hP.share, hP.keys.1, shape _ el all, congrArg _ c1, c2, x, B, z⟩, by
  rintro sh k o (_ | B | _) b h <;> try exact h.elim
  obtain ⟨hs, hk, shape, c1, c2, x, h, y⟩ := h
  obtain ⟨a, e, m⟩ := pass_ok W h b fun s z p _ e _ _ _ => nonceMade_finds p (e ▸ y)
  refine ⟨h.engaged, shape, fun wet => ⟨(round_ok W A L hk h b (Q := fun _ => True) wet fun s z S t => nonceTurn_goes S (t.1 ▸ y)).imp fun _ e => e.1,
    hands_ok W A L hk h b wet fun s z S t _ => (nonceTurn_goes S (t.1 ▸ y)).engaged⟩,
    ⟨a, e⟩, fun z ez => ?_⟩
  obtain ⟨u, eu, mu⟩ := spec_imp_exists ((noncesSteps_holds W sh B b hs shape).2.2 a e)
  cases Result.ok_injective (ez.symm.trans eu)
  cases a with
  | error _ => exact mu.elim
  | ok v =>
    obtain ⟨g, len, sg⟩ := m v rfl
    refine ⟨⟨mu.2.1.length_eq.trans (len.trans c1), fun w hw => ⟨mu.2.2 w hw, ?_⟩⟩, mu.1.trans g⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have := (List.forall₂_iff_get.1 mu.2.1).2 i hi (mu.2.1.length_eq ▸ hi)
    exact UScalar.eq_of_val_eq (this.1.trans ((sg _ (List.getElem_mem _)).trans (congrArg _ c2))), by
  rintro P o (_ | B | _) b out B' h wet e <;> try exact h.elim
  obtain ⟨hs, hk, shape, c1, c2, x, h, y⟩ := h
  obtain ⟨a, ea, m⟩ := round_ok W A L hk h b (Q := fun _ => True) wet fun s z S t => nonceTurn_goes S (t.1 ▸ y)
  obtain ⟨⟨u, b'⟩, eu, rfl, rfl⟩ := spec_imp_exists ((noncesSteps_holds W P.share B b hs shape).2.1 _ a ea)
  simp only [stepOf, eu, map_ok'] at e
  obtain ⟨e1, rfl⟩ := Prod.mk.inj (Result.ok_injective e)
  obtain ⟨z₁, z₂, z₃, t, l, -, g, h'⟩ := m out e1
  exact ⟨hs, hk, shape, c1, c2, z₃, h', (g.1.trans (l.plan.trans t.1)).symm ▸ y⟩⟩

end Refine.Serac.Proof.Joined
