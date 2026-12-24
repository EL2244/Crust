import Refine.Yedoma.Witness.Gates
import Refine.Yedoma.Proof.Coordinator
import Refine.Yedoma.Proof.Party
import Refine.SeedEngine.Witness.Keys
import Fips204.Main
import Fips204.Witness.Run.Key65
/-! # A holder and a coordinator exist, and a holder passes a batch -/
noncomputable section
namespace Refine.Yedoma.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Either Words64 Matches requestBytes)
open Fips204 (ml65 real skDecode expandA)
open Refine.Mldsa (used)
open Common (Bytes)
attribute [local instance] engine

/-- ExpandA ends on the seed of a published key. -/
theorem expands : ∃ rho : Bytes, rho.length = 32 ∧ (expandA ml65 real used rho).isSome := by
  obtain ⟨pk, sk, e, -⟩ := Fips204.Witness.KeyCase.holds (.inr (.inl rfl)) Fips204.Witness.key65_check
  have e := (Fips204.Main.monotone _ _ _ [] [] [] []).1 _ used (by simp [Fips204.Bound.Le, Fips204.Bound.least, used]) _ e
  obtain ⟨-, ls, A, hA, -⟩ := (Fips204.Main.correct ml65 (.inr (.inl rfl)) _ _ _ _).1 _ e
  have ls : sk.length = 4032 := ls.trans (by decide +kernel)
  exact ⟨(skDecode ml65 sk).rho, by simp [skDecode, Fips204.part, ls], by rw [hA]; rfl⟩

/-- Four holders, of which three prepare and one may be corrupt, in the plain or the sealed form. -/
def three (sealed : Bool) : Profile := ⟨4, 1, 3, 3, 2, 1, true, false, !sealed, if sealed then .All else .None⟩
theorem three_valid (b) : (three b).Valid := by cases b <;> exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
/-- Keys of both kinds on valid terms. Sealed ones stand at their first count. -/
theorem keys_met (b : Bool) (t) (vt : SeedEngine.Valid t) : ∃ k, Either k ∧ k.terms = t ∧ k.me = 0#usize ∧ k.«seal».isSome = b ∧
    ∀ s ∈ k.«seal», s.drawn.val = 0 := by
  obtain ⟨k, hk, et, em⟩ := SeedEngine.Witness.fits t vt 0#usize (by have := vt.2.1; simp; omega)
  cases b
  · exact ⟨k, (SeedEngine.Proof.kinds_holds k).2 hk, et, em, by simp [hk.plain], by simp [hk.plain]⟩
  have n : k.pairs.val.length ≤ Usize.max := k.pairs.property
  have pos : 0 < k.pairs.val.length := by have := hk.me; rw [hk.pairs]; omega
  have marks := vec_val (show (List.replicate k.pairs.val.length (Array.repeat 64#usize 0#u8)).length ≤ _ by simpa using n)
  refine ⟨{ k with «seal» := some ⟨Array.repeat 32#usize 0#u8, vec (.replicate k.pairs.val.length (Array.repeat 64#usize 0#u8)), tagOf [], 0#u64⟩ },
    ⟨by have := hk.plain; cases k; cases this; exact hk, ?_, fun _ => ?_⟩, et, em, rfl, by rintro _ ⟨⟩; rfl⟩
  · rintro _ ⟨⟩; simp [marks]
  · simp [SeedEngine.markOf, marks, em, pos, bytes]; rfl
/-- **A share with keys that it has admitted.** -/
theorem share_met (W : Words64) (b) : ∃ x s k, IsShare x s ∧ Either k ∧ s.Fits k ∧ s.group.profile = three b ∧ s.me = 0 ∧
    ∀ y ∈ k.«seal», y.drawn.val = 0 := by
  obtain ⟨rho, lr, er⟩ := expands
  let t : seed_engine.keys.Terms := ⟨4#usize, 1#usize, tagOf [], .Aes, 1#usize⟩
  have vt : SeedEngine.Valid t := by constructor <;> simp [t]
  obtain ⟨k, hk, et, em, kind, first⟩ := keys_met b t vt
  let s₀ : Share := ⟨⟨three b, tagOf [], tagOf [], rho, .replicate 1536 0⟩, 0, .replicate 2816 0, [.replicate 2816 0], .Run, tagOf []⟩
  let s := s₀.bind .Run (SeedEngine.Seal.delta k)
  have zero (m n) (h : 0 < m) : Residues m n (.replicate n 0) := ⟨List.length_replicate, fun x hx => List.eq_of_mem_replicate hx ▸ h⟩
  have f : s.Formed := ⟨⟨three_valid b, lr, zero _ _ (by decide), er⟩, (by decide : 0 < 4), zero _ _ (by decide), rfl,
    fun l hl => List.mem_singleton.1 hl ▸ zero _ _ (by decide)⟩
  have len : (unbytes s.bytes).length ≤ Usize.max := by
    rw [unbytes_length, Share.bytes_length f]; have := @usize_big; show 4714 + 352 * (23 + 10 * 1) ≤ _; omega
  obtain ⟨r, -, hr⟩ := spec_imp_exists ((Proof.onShares W).1 (slice (unbytes s.bytes)))
  rw [slice_val len, bytes_unbytes, (Proof.onShares W).2.1 s f] at hr
  obtain ⟨x, -, hx⟩ := PartyProof.matches_ok hr
  exact ⟨x, s, k, hx, hk, Share.bind_fits _ ⟨by rw [et]; exact ⟨vt, rfl, rfl, rfl⟩, by rw [et], by rw [em]; rfl,
    by unfold Profile.Kind; rw [kind]; cases b <;> simp [s₀, three]⟩, rfl, rfl, first⟩

/-- A fair step of the specification is a call of the code. -/
theorem reach (W : Words64) {c h} (R : Reached c h) (x : Ask) (fair : x.Fair h) {a} (e : x.move h = some a) : ∃ c', Reached c' a.2 := by
  obtain ⟨a', e', hc⟩ := (Proof.partyRuns_of Proof.batchFollows Proof.batchReturns W sight laws c h R).2.1 x fair
  obtain ⟨⟨o, c'⟩, ec, -⟩ := spec_imp_exists hc
  exact ⟨c', .call R fair ec e⟩
theorem good {c h} (R : Reached c h) : h.Good sight := (Proof.heldAsModel_of Proof.batchReturns sight laws c h R).1

/-- From any round on, the holder reaches Verdict. -/
theorem rounds_go (W : Words64) (n : ℕ) : ∀ c (h : Holder) b, Reached c h → h.work = some ⟨some b, gate⟩ → h.pool = .empty → b.run.net.run = false →
    b.run.stage ≠ .ready → b.run.stage ≠ .passed → b.run.rounds - b.run.done + (if b.run.stage = .joined then 1 else 0) = n →
    ∃ c' h' b', Reached c' h' ∧ h'.work = some ⟨some b', gate⟩ ∧ h'.pool = .empty ∧ (h'.joined, h'.p) = (h.joined, h.p) ∧
      b'.run.stage = .verdict := by
  induction n using Nat.strong_induction_on with | _ n ih => ?_
  intro c h b R w P run s1 s2 hn
  by_cases v : b.run.stage = .verdict
  · exact ⟨c, h, b, R, w, P, rfl, v⟩
  obtain ⟨-, -, b', eb, g⟩ := (good R).work _ w
  cases eb
  have s : b.run.stage = .joined ∨ b.run.stage = .sent := by cases e : b.run.stage <;> simp_all
  obtain ⟨m, b', e, e1, e2, e3, e4⟩ := step_goes (G := h.G) (k := h.keys) (reply := slice []) g run s
  obtain ⟨c', R'⟩ := reach W R (.step (slice [])) trivial (a := (.ok m, { h with work := some ⟨some b', gate⟩ }))
    (by simp [Ask.move, Holder.step, w, e, Except.isOk, Except.toBool])
  obtain ⟨x, -, -, hr, -⟩ := g
  obtain rfl : b.run = x := hr.1
  have lt := hr.2.2.2.2.1
  have more := ih _ ?_ c' _ b' R' rfl P (e1 ▸ run) (by rcases e4 with e | e <;> simp [e]) (by rcases e4 with e | e <;> simp [e]) rfl
  · exact more
  rcases s with s | s <;> rcases e4 with e | e <;> simp_all <;> omega

/-- **In the code, a holder is made, answers a salt, Join and each round of a batch, and passes with one gate**, under a plain profile and
under a sealed one. There it refuses the request, whose guards are three of four holders, until its caller has admitted this set. A
coordinator is made on the same key. Both invariants hold. -/
theorem holder_met (W : Words64) (sealed : Bool) : ∃ (_ : Engine) (E : Sight), Laws E ∧
    (∃ c h, Reached c h ∧ h.Good E ∧ (h.p.Sealed ↔ sealed) ∧ h.joined = (1, 0) ∧ h.work.isNone ∧ h.pool.gates.length = 1) ∧
    (∃ c h b l m h', Reached c h ∧ (sealed → (Ask.join b).move h = some (.error .Order, h)) ∧
      ((Ask.admits l).move h).bind ((Ask.join b).move ·.2) = some (.ok m, h')) ∧
    ∃ x d, Served 0 x d ∧ d.Good E ∧ (d.p.Sealed ↔ sealed) := by
  obtain ⟨x, s, k₀, hx, hk, fits, ep, em, first⟩ := share_met W sealed
  have valid := three_valid sealed
  have ft : (three sealed).Fits k₀.terms := ep ▸ fits.1.1
  have me : k₀.me.val = 0 := fits.1.2.2.1.trans em
  refine ⟨engine, sight, laws, and_assoc.1 ⟨?_, ?_⟩⟩
  swap
  · have e : Coordinator.new s.group k₀.terms k₀.name 7#u32 7#u32 3#u32 = .ok _ := if_pos (by
      rw [ep]; cases sealed <;> exact ⟨valid, ft, by decide, by decide, by decide, by decide, by decide, by decide⟩)
    obtain ⟨r, er, hr⟩ := spec_imp_exists ((Proof.coordinatorFollows W).1 x.group s.group k₀.terms k₀.name 7#u32 7#u32 3#u32 ⟨hx.1, hx.2.1 ▸ rfl⟩)
    rw [e] at hr
    obtain ⟨y, rfl, -⟩ := PartyProof.matches_ok hr
    exact ⟨y, _, .new ⟨hx.1, hx.2.1 ▸ rfl⟩ er e, (Proof.coordinatorReturns sight laws).1 _ _ _ _ _ _ _ e,
      by show s.group.profile.Sealed ↔ _; rw [ep]; cases sealed <;> simp [three]⟩
  have e0 : Holder.new s k₀ = .ok _ := if_pos fits
  obtain ⟨r, er, hr⟩ := spec_imp_exists ((Proof.partyFollows_of Proof.batchFollows W).1 x s k₀ hx hk)
  rw [e0] at hr
  obtain ⟨c0, rfl, -⟩ := PartyProof.matches_ok hr
  have nil : bytes (slice ([] : List U8)).val = [] := by rw [slice_val (by simp)]; rfl
  obtain ⟨σ, k, en, kid, setup⟩ : ∃ σ k, Holder.nextSalt ⟨s, k₀, rule.Limits.ALL, none, none, .empty, none, none, (0, 0), [], none⟩ (tagOf [1]) = .ok (σ, k) ∧
      σ.kid = s.group.kid ∧ σ.setup = k₀.name := by
    unfold Holder.nextSalt sealedSalt
    cases e : k₀.«seal» with
    | none => exact ⟨_, _, (if_neg (by simp)).trans (if_neg nofun), rfl, saltSetup_one k₀⟩
    | some y => exact ⟨_, _, (if_pos (by simp)).trans (by rw [Option.filter_some, if_pos (by simp [first y e])]), rfl, rfl⟩
  obtain ⟨-, -, k1, k2, k3, k4⟩ := PartyProof.nextSalt_keeps en
  have kind : (three sealed).Sealed ↔ k.«seal».isSome := by rw [k4, ← ep]; exact fits.1.2.2.2
  replace ft : (three sealed).Fits k.terms := k2 ▸ ft
  replace me : k.me.val = 0 := k1 ▸ me
  obtain ⟨c1, R1⟩ := reach W (.new hx hk er e0) (.salt (tagOf [1]) (slice [])) trivial
    (a := (.ok (bytes σ.bytes.val), ⟨s, k, rule.Limits.ALL, some σ, none, .empty, none, none, (0, 0), [], some σ.bytes⟩))
    (by simp only [Ask.move, Holder.draw, en]; simp [nil, Pool.dropAll, Holder.mend, Pool.empty])
  have big := @usize_big
  have lo : (unbytes gate.bytes).length = 9 := by simp [gate, Order.bytes, Order.batches, Order.carried, Order.named]
  let q : seed_engine.name.Request := ⟨s.group.kid, k.name, 7#u32, 0#u32, vec (unbytes gate.bytes), vec [σ.bytes, σ.bytes, σ.bytes]⟩
  have qb : q.body.val = unbytes gate.bytes := vec_val (by omega)
  have qs : q.salts.val = [σ.bytes, σ.bytes, σ.bytes] := vec_val (by simp; omega)
  have qt : SeedEngine.targets q = {0, 1, 2} := by simp only [SeedEngine.targets, q]; decide
  have qf : SeedEngine.Formed q := ⟨by rw [qb, lo]; omega, by rw [qs, qt]; rfl⟩
  have adm : SeedEngine.Admits q k σ := by
    refine ⟨⟨kid.symm, k3.trans setup.symm, rfl, by simp only [q]; decide, ?_, ?_, ?_, qf.2⟩, ?_⟩
    · rw [qt, ft.2.1]; show ∀ j ∈ _, j < 4; decide
    · rw [qt, me]; decide
    · rw [ft.2.2.1]; show 2 * 1 + 1 ≤ _; simp only [q]; decide
    · rw [qs, SeedEngine.place, qt, me]; rfl
  have lq : (unbytes (requestBytes q)).length ≤ Usize.max := by simp [requestBytes, qb, qs, lo, ← unbytes_length gate.bytes]; omega
  have rq : readRequest (requestBytes q) = .ok q := by
    have ex : ∃ r, SeedEngine.Formed r ∧ requestBytes r = requestBytes q := ⟨q, qf, rfl⟩
    rw [readRequest, dif_pos ex, ((SeedEngine.Proof.requests_holds W).2.2.2 _ q [] [] ex.choose_spec.1 qf
      (by rw [SeedEngine.nameInput, ex.choose_spec.2]; rfl)).1]
  have d : Order.decode (three sealed) 7#u32 gate.bytes = .ok gate :=
    (Proof.onOrders W).2.1 gate gate_formed _ _ (by cases sealed <;> exact ⟨by decide, by decide, by decide⟩)
  have no (z : sealed) : admit (three sealed) k [] σ .empty (requestBytes q) = .error .Order := by
    have g : ¬ Guarded (three sealed) [] (guardsOf gate.online 7#u32) := fun g => by
      subst z; exact absurd (g (by decide)) (by decide)
    simp [admit, rq, unless', show Pool.empty.size = 0 from rfl, adm, qb, show q.outsiders = 0#u32 from rfl, show q.preparers = 7#u32 from rfl, d, g, Bind.bind, Except.bind]
  have ad : admit (three sealed) k [7#u32] σ .empty (requestBytes q) = .ok (q, gate, []) := by
    have g : Guarded (three sealed) [7#u32] (guardsOf gate.online 7#u32) := fun _ => .inr (by decide)
    simp [admit, rq, unless', show Pool.empty.size = 0 from rfl, adm, qb, show q.outsiders = 0#u32 from rfl, show q.preparers = 7#u32 from rfl, d, g, Pool.admits, Pool.at, gate_fits,
      show gate.carried = [] from rfl, Bind.bind, Except.bind, pure, Except.pure]
  obtain ⟨L, n, rounds, eL, n1, n2, n3, n4, n5⟩ := gate_plan (U := 7#u32) valid ft (show card 7#u32 = 3 by decide)
  have mem : Member n k.me.val := ⟨by rw [n1, me, ft.2.1]; show 0 < 4; decide, by rw [n2, me]; decide⟩
  have gd : n.guards.isSome = k.«seal».isSome := by
    rw [n5, Profile.guarding, Bool.eq_iff_iff, ← kind]
    split
    exacts [iff_of_true rfl ‹_›, iff_of_false nofun ‹_›]
  let b : Batch := ⟨⟨n, rounds, k.me.val, .joined, 0⟩, L, k.me.val, [[], [], []], []⟩
  have st : Batch.start s.group k σ q gate [] = some (.ok (b, [])) := by
    have : Play.start k σ q [] (n, rounds) = some (.ok (b.run, [])) := by
      simp [Play.start, Engine.run_start, mem, gd, adm, n2, n3, q, outcome, lanes, Play.bytesOf, b]
    simp [Batch.start, ep, valid, show q.kid = s.group.kid from rfl, show q.outsiders = 0#u32 from rfl, show q.preparers = 7#u32 from rfl,
      show gate.carried = [] from rfl, eL, Order.held, this, Except.map, show gate.kept = [] from rfl, show gate.fresh = [] from rfl, b]
  have l7 : (slice [7#u32]).val = [7#u32] := slice_val (by simp; omega)
  obtain ⟨c1', R1'⟩ := reach W R1 (.admits (slice [7#u32])) trivial rfl
  have joins : (Ask.join (slice (unbytes (requestBytes q)))).move ⟨s, k, rule.Limits.ALL, some σ, none, .empty, none, none, (0, 0), (slice [7#u32]).val, some σ.bytes⟩ =
      some (.ok [], ⟨s, k, rule.Limits.ALL, none, some ⟨some b, gate⟩, .empty, none, none, (1, 0), [7#u32], some σ.bytes⟩) := by
    simp only [Ask.move, Holder.join, slice_val lq, bytes_unbytes, Holder.p, Holder.G, ep, l7, ad]
    simp [Pool.at, st, Points.given, Holder.mend, Pool.lock, Pool.empty, show gate.attempts = [] from rfl]
  refine ⟨?_, c1, _, _, slice [7#u32], _, _, R1, fun z => by
    simp only [Ask.move, Holder.join, slice_val lq, bytes_unbytes, Holder.p, Holder.G, ep, no z]; rfl, joins⟩
  obtain ⟨c2, R2⟩ := reach W R1' _ (by simp [Ask.Fair]) joins
  obtain ⟨c3, h, b', R3, w, P, j, v⟩ := rounds_go W _ c2 _ b R2 rfl rfl n4 nofun nofun rfl
  obtain ⟨-, -, _, eb, g⟩ := (good R3).work _ w
  cases eb
  obtain ⟨a, ea, fit⟩ := (((Proof.batchReturns sight laws h.G h.keys (good R3).fixed.2.1).2 gate b' g).2 (slice [])).2
  obtain ⟨made, rfl⟩ : ∃ made, a = .ok made := by
    have : Play.finish (slice []) b'.run = some (.ok (Array.repeat 64#usize 0#u8), { b'.run with stage := .passed }) :=
      run_map.2 ⟨.Ok _, _, by simp [answers, Engine.run_finish, v]; exact ⟨rfl, rfl⟩, by simp [outcome]⟩
    simp only [Batch.finish, this, Option.mem_def, Option.bind_eq_bind, Option.bind_some, Option.map_eq_map, Option.map_eq_some_iff] at ea
    obtain ⟨y, -, rfl⟩ := ea
    exact ⟨_, rfl⟩
  obtain ⟨⟨l1, l2, l3, l4⟩, -⟩ := fit made rfl
  obtain ⟨c4, R4⟩ := reach W R3 (.verdict (slice [])) trivial (a := (.ok [], { h with work := none, pool := h.pool.pass gate made })) (by
    have k : ¬ h.pool.Knows made.digest := by simp [P, Pool.Knows, Pool.empty]
    simp only [Ask.move, Holder.verdict, w, show b'.finish _ = some _ from ea, Option.bind_eq_bind, Option.bind_some, if_neg k]
    exact PartyProof.given_some.2 ⟨⟨gate_formed, l3.le, by simp [l1, gate, lanes], by simp [l2, gate, lanes], by simp [l4, gate, lanes],
      by simp [P, Pool.size, Pool.empty]⟩, rfl⟩)
  refine ⟨c4, _, R4, good R4, ?_, (Prod.mk.inj j).1, rfl, ?_⟩
  · rw [show Holder.p _ = three sealed from (Prod.mk.inj j).2.trans ep]; cases sealed <;> simp [three]
  obtain ⟨y, ey⟩ := List.length_eq_one_iff.1 l4
  simp [Pool.pass, P, Pool.empty, ey, Pool.named, show gate.attempts = [] from rfl]

/-- **A batch under lean seals has a plan with its guards**, here all of thirteen holders on five slots. -/
theorem lean_met : ∃ (_ : Engine) (E : Sight), Laws E ∧ ∃ (p : Profile) (t U o : _) (a : Layout × _) (n R : _), p.seals = .Lean ∧
    Layout.new p t U o [] = some (.ok a) ∧ E.Plans a.2 n R ∧ n.guards = some (U, true) := by
  let p : Profile := ⟨13, 4, 13, 13, 5, 5, true, true, false, .Lean⟩
  let t : seed_engine.keys.Terms := ⟨13#usize, 4#usize, tagOf [], .Aes, 5#usize⟩
  have vt : SeedEngine.Valid t := by constructor <;> simp [t] <;> decide
  obtain ⟨L, n, R, e, -⟩ := gate_plan (p := p) (t := t) (U := 8191#u32)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ ⟨vt, rfl, rfl, rfl⟩ (by decide)
  obtain ⟨_, e', h⟩ := Proof.layoutReturns sight laws p t 8191#u32 gate [] gate_formed nofun
  cases e.symm.trans e'
  obtain ⟨m, R', pl, ep, eo, -, st⟩ := h _ rfl
  exact ⟨engine, sight, laws, p, t, _, gate, _, m, R', rfl, e, pl, by rw [st.guards, ep, eo]; rfl⟩

end Refine.Yedoma.Witness
