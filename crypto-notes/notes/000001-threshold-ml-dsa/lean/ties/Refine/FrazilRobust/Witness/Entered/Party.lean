import Refine.FrazilRobust.Witness.Entered.Served
import Refine.FrazilRobust.Proof.Safe.Party.Runs.Batch
import Refine.FrazilRobust.Proof.Party
import Refine.Frazil.Witness.Options.Rows
/-! # A party draws its salt and joins a batch -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Entering
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngineFirm (IsSigner IsCrew)
open Refine.FrazilRobust.Proof.Served (Sure Passes set_val)
variable [X : Ext] {aes : Cipher} {M : Memory} {α σ : Type}

omit X in
theorem caught_passes {x : Acts σ α} {s Q} (h : Passes x s Q) : Passes (caught x) s fun r t => ∃ a, r = .ok a ∧ Q a t :=
  let ⟨a, t, e, q⟩ := h; ⟨.ok a, t, by show thenMap (x.run s) _ = _; rw [e]; exact bind_tc_ok .., a, rfl, q⟩
omit X in
theorem modified {g : σ → σ} {f : Unit → Acts σ α} {s Q} (h : Passes (f ()) (g s) Q) : Passes (modify g >>= f) s Q :=
  .bind (P := fun _ t => t = g s) ⟨_, _, acts_modify g s, rfl⟩ fun _ _ e => e ▸ h
omit X in
theorem tested {c : Prop} {e} (h : c) : Sure (test c e) fun _ => True := by rw [test_pos h]; exact .pure trivial
omit X in
theorem called_ok {x : Result (Res α)} {P : α → Prop} (h : x ⦃ r => ∃ a, r = .Ok a ∧ P a ⦄) : Sure (call x) P :=
  let ⟨_, e, a, q, p⟩ := spec_imp_exists h; ⟨a, by rw [e, q]; exact bind_tc_ok .., p⟩
omit X in
theorem coins_pass (W : Words64) {h : holder.Holder} {p} (hp : IsSigner h.signer p ∧ p.uses ≤ 1) :
    Passes nextCoins h fun x h' => ∃ s, h' = { h with signer := s } ∧ IsSigner s { p with uses := p.uses + 1 } ∧ bytes x.val = p.draw (p.uses + 1) := by
  obtain ⟨⟨x, s⟩, e, k⟩ := spec_imp_exists (((SeedEngineFirm.Proof.signers_holds W).2 _ p hp.1).2.2.1 (by omega))
  exact ⟨x, _, by show thenMap _ _ = _; rw [e]; exact bind_tc_ok .., s, rfl, k.2, k.1⟩
omit X in
theorem held {x : Acts holder.Holder α} {Q} (h : Passes x M.holder Q) : Passes (holderActs x) M fun a N => ∃ h', N = { M with holder := h' } ∧ Q a h' :=
  let ⟨a, t, e, q⟩ := h; ⟨a, _, by show thenMap (x.run _) _ = _; rw [e]; exact bind_tc_ok .., t, rfl, q⟩
/-- A letter with one part. -/
theorem single {n kind body} {Q : Memory → Prop} (hn : M.last.1 < n) (hk : kind < 2) (h : Passes (onPart aes kind body) M fun v N => v.length < 2 ^ 60 ∧ Q N) :
    Passes (answers aes n (le 1 kind ++ body)) M fun _ N => ∃ K l, Q K ∧ l.1 = n ∧ N = { K with last := l } := by
  have an : Answered kind := by simp [Answered]; omega
  have rd : Passes (reads aes (le 1 kind ++ body)) M fun _ N => Q N := by
    unfold reads
    rw [show openUp (le 1 kind ++ body) = _ from rereads_holds.2 [(kind, body)] (by simp) (by simp) (List.countP_le_length.trans (by simp)) (by simp; omega) (by simp)]
    refine .inside (P := (· = [(kind, body)])) ⟨_, rfl, rfl⟩ ?_
    rintro _ rfl
    refine .bind (P := fun x N => ∃ v, x = ([v], none) ∧ v.length < 2 ^ 60 ∧ Q N) (.bind (P := fun x N => ∃ v, x = ([v], none) ∧ v.length < 2 ^ 60 ∧ Q N)
      (modified ?_) fun _ _ h => .pure h) ?_
    · dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      refine (caught_passes h).bind ?_
      rintro _ N ⟨v, rfl, q⟩
      exact .pure ⟨v, if_pos an, q⟩
    · rintro _ N ⟨v, rfl, l, q⟩
      exact .inside (.demand l) fun _ _ => .pure q
  unfold answers
  refine .get ?_
  rw [if_pos hn]
  refine (caught_passes rd).bind ?_
  rintro _ N ⟨v, rfl, q⟩
  exact modified (.get (.inside (tested ⟨rfl, rfl⟩) fun _ _ => .last ⟨v, rfl, N, _, q, rfl, rfl⟩))
variable (out : Outside aes)
include out
theorem called {s n P} {Q : Memory → Prop} (R : Reached aes s n P M) (I : IsParty P none M) (F : FitMemory M)
    (room : ∀ c ∈ [M.batches, M.attempts, M.begun, M.served], c = 0) (k : U64) {b : Bytes} (hb : b.length < 2 ^ 40)
    (h : Passes (answers aes k.val b) M fun _ => Q) : ∃ P' N, Reached aes s (n + 1) P' N ∧ IsParty P' N.word N ∧ FitMemory N ∧ Q N := by
  have e : bytes (sliceOf (bytesOf b)).val = b := by rw [sliceOf_val, bytes_bytesOf (by have := size_max out.1.words; omega)]
  obtain ⟨v, N, u, q⟩ := h
  obtain ⟨y, ey, -, i, f⟩ := spec_imp_exists (answering_holds aes out.1 P none M k (sliceOf (bytesOf b)) I F
    (fun c m => by rw [room c m]; norm_num) _ (e.symm ▸ u))
  have w : M.word = none := (congrArg (·.2.2.2.2) I.same).symm
  refine ⟨_, N, R.call (x := .answer k none (sliceOf (bytesOf b))) (a := (.ok v, N)) (by rintro _ _ _ ⟨⟩; rwa [← bytes_length, e]) ey
    (by rw [Ask.move, e, ← w]; exact u), (show y.2.2 = N.word from congrArg (·.2.2.2.2) i.same) ▸ i, f, q⟩
theorem joins_pass {h : holder.Holder} {p} {salt : seed_engine.name.Salt} (fit : FitHolder h) (hp : IsSigner h.signer p ∧ p.uses ≤ 1)
    (crew : IsCrew h.keys (bytes h.share.group.kid.val) (everyone h.share.group.profile) h.crew)
    (hs : salt.kid = h.share.group.kid ∧ salt.setup = h.keys.«name») :
    ∃ b : Bytes, b.length < 2 ^ 20 ∧ Passes (joins salt (sliceOf (bytesOf b))) h fun x h' => x.2.length < 2 ^ 60 ∧ h'.share = h.share := by
  have W := out.1.words
  have hg := fit.holds.share.group
  obtain ⟨hk, sv, me, nm⟩ := fit.holds.keys
  have n := hg.row.numbers
  have big := usize_big
  generalize eg : h.share.group = g at *
  have l32 : everyone g.profile < 2 ^ 32 := (Bureau.everyone_lt _).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  let o : items.Order := ⟨1#usize, 0#usize, 0#usize, false, Array.repeat 32#usize 0#u8⟩
  let q : seed_engine.name.Request := ⟨g.kid, g.setup, Script.set (everyone g.profile), 0#u32, bytesOf (bodyOf o), vec (.replicate g.profile.n.val salt.bytes)⟩
  have eb : bytes q.body.val = bodyOf o := bytes_bytesOf (by rw [bodyOf_length]; omega)
  have lb : q.body.val.length = 39 := by rw [← bytes_length, eb, bodyOf_length]
  have es : q.salts.val = .replicate g.profile.n.val salt.bytes := toVec_val (by simp; omega)
  have em : members q.preparers.val = Finset.range g.profile.n.val := Finset.ext fun j => by
    simp only [q, set_val l32, members, Finset.mem_filter, Finset.mem_range, Bureau.testBit_everyone, decide_eq_true_eq]; omega
  have et : targets q = Finset.range g.profile.n.val := by rw [targets, em]; simp [q, members]
  have fm : Formed q := ⟨by omega, by simp [es, et]⟩
  have len : (requestBytes q).length < 2 ^ 20 := by
    simp [requestBytes, lb, es, bytes_length]; omega
  have mn : h.keys.me.val < g.profile.n.val := sv.1 ▸ hk.me
  have ad : Admits q h.keys salt := ⟨⟨hs.1.symm, (hs.2.trans nm).symm, nm.symm, by simp [q, members], by simp [et, sv.1], by simp [et, mn],
    by rw [em, sv.2.1]; simp; omega, fm.2⟩, by
      rw [es, List.getElem?_replicate, if_pos]
      exact (Finset.card_lt_card (s := (targets q).filter (· < h.keys.me.val)) ⟨Finset.filter_subset .., fun z =>
        lt_irrefl _ (Finset.mem_filter.1 (z (et ▸ Finset.mem_range.2 mn))).2⟩).trans_eq (et ▸ Finset.card_range _)⟩
  refine ⟨requestBytes q, len, ?_⟩
  unfold joins
  refine .get (.inside (called_ok (spec_mono ((SeedEngine.Proof.requests_holds W).2.2.1 q _ fm (by rw [sliceOf_val, bytes_bytesOf (by omega)]))
    fun _ e => ⟨q, e, rfl⟩)) ?_)
  rintro _ rfl
  refine .inside (P := fun _ => True) (called_ok (spec_mono (SeedEngine.Proof.admission_holds q _ salt hk.either).2 fun _ e => ⟨(), e.trans (if_pos ad), trivial⟩))
    fun _ _ => .inside (tested rfl) fun _ _ => .inside (.ask ((SeedEngineFirm.Proof.births_holds W).1 q _ (by simp [es]; omega))) fun b ⟨b1, b2, b3, b4, _⟩ =>
    .inside (.demand (by rw [b4]; omega)) fun _ _ => ?_
  have cd : card (everyone g.profile) = g.profile.n.val := by rw [card, Frazil.Proof.rising_everyone (by omega), List.length_range]
  have src : IsSource g ⟨b, o, digestOf (SeedEngineFirm.birthName b), word (card (everyone g.profile) - 2 * g.profile.f.val)⟩ :=
    ⟨⟨b1, b2⟩, ⟨by simp [InBounds, o], by rw [b4, eb]⟩, by rw [FrazilRobust.crew, b3, show q.preparers.val = _ from set_val l32]; exact ⟨Bureau.everyone_lt _, by omega⟩,
      bytes_digestOf (by simp [SeedEngineFirm.birthName, digest]), by rw [FrazilRobust.crew, b3, show q.preparers.val = _ from set_val l32]; exact word_val (by omega)⟩
  obtain ⟨L, G, u, B⟩ := laid W hg hk.valid sv src
  rw [eg, show sourceOf g b = _ from sourceOf_eq src]
  refine .inside (P := (· = _)) ⟨_, rfl, rfl⟩ ?_
  rintro _ rfl
  refine .inside (P := (· = (L, G))) ⟨_, by rw [u]; exact bind_tc_ok .., rfl⟩ ?_
  rintro _ rfl
  have ec : h.crew.preparers = q.preparers := UScalar.eq_of_val_eq (crew.names.1.trans (set_val l32).symm)
  dsimp only
  rw [if_pos ec]
  refine .bind (P := fun c t => c = h.crew ∧ t = h) (.pure ⟨rfl, rfl⟩) ?_
  rintro _ t ⟨rfl, et⟩
  rw [et]
  refine .becomes ((coins_pass W hp).bind fun coins _ ⟨_, c, _⟩ => .inside (P := fun a => a.2.val.length = 64) (called_ok ?_) fun a e =>
    .pure ⟨by simp [e], by rw [c]⟩)
  have M : SeedEngineFirm.Manned G.terms h.crew := B.ok.2.2.1 ▸ RobustRuns.manned ⟨hk.valid, by rw [sv.1, sv.2.1]; omega, by rw [sv.2.2, sv.2.1]; omega,
    sv.1 ▸ Bureau.everyone_lt _, by rw [← Batch.Proof.listed_length, sv.2.1]; exact (by omega : 2 * g.profile.f.val < card (everyone g.profile))⟩ crew
  obtain ⟨r, er, m⟩ := spec_imp_exists ((SeedEngineFirm.Proof.startsFirm_holds W _ aes out.1.cipher out.2.1 _ G coins hk.either B.ok.1).1 _ salt q
    (sliceOf (vec [])) M fm.1)
  have z := RobustRuns.start_spec W out.1.cipher out.2.1 hk.either B.ok.1 (Work.plain_of B) coins M salt fm.1 (sliceOf (vec []))
  rw [SeedEngineFirm.Member.start, if_pos ⟨ad, B.ok.2.2.2.1.trans b3, ec, crew.names.2.2.1, crew.names.2.2.2, array_inj crew.names.2.1, B.ok.2.1, B.ok.2.2.1,
    by simp [Batch.GuardedAs, B.ok.1.kind.2.1, hk.plain], rfl⟩] at m
  rw [er] at z ⊢
  rcases r with a | _
  exacts [.ret ⟨a, rfl, ((spec_ok _).1 z a rfl).1⟩, m.elim]
/-- **A party enters a batch.** -/
theorem entered {p} (hp : Robust p) {seeds : List Bytes} (hs : seeds.length = p.n.val) (h32 : ∀ s ∈ seeds, s.length = 32)
    (h : ∃ keys, seeds.mapM keyOf = some keys ∧ Apart keys) (draws : ∀ s ∈ seeds, Salted s) :
    ∃ s n P M, Reached aes s n P M ∧ M.holder.share.group.profile = p ∧ M.work.isSome ∧ M.Unclashed := by
  have W := out.1.words
  have n := hp.numbers
  have big := usize_big
  obtain ⟨keys, e, apart⟩ := h
  have lk : keys.length = p.n.val := by
    rw [← hs]
    clear apart hs h32 draws
    induction seeds generalizing keys with
    | nil => cases e; rfl
    | cons a l ih =>
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨_, -, v, e, rfl⟩ := e
      exact congrArg (· + 1) (ih v e)
  obtain ⟨seed, rest, rfl⟩ := List.exists_cons_of_length_pos (l := seeds) (by omega)
  simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, e', more, -, ek⟩ := e
  obtain ⟨⟨pk, sk⟩, e, rfl⟩ := Option.map_eq_some_iff.1 e'
  let z (n : Usize) := Array.repeat n 0#u8
  let H : holder.Holders := ⟨z _, vec (keys.map bytesOf)⟩
  have eH : H.claims.val = keys.map bytesOf := toVec_val (by simp; omega)
  have size (x) (m : x ∈ keys) : x.length = 2592 := (apart.2 x m).1.trans (by decide +kernel)
  have back (x) (m : x ∈ keys) : bytes (bytesOf x).val = x := bytes_bytesOf (by rw [size x m]; omega)
  have own : owned H.claims.val = keys := by rw [eH, owned, List.map_map, List.map_congr_left (f := _ ∘ bytesOf) (g := id) back, List.map_id]
  have few : Few H.claims.val := by
    refine (List.sum_le_card_nsmul _ 2596 (eH ▸ List.forall_mem_map.2 (List.forall_mem_map.2 fun x m => ?_))).trans_lt (by simp [eH]; omega)
    rw [← bytes_length, back x m, size x m]
  obtain ⟨k, hk, e1, e2⟩ := SeedEngine.Witness.fits _ (valid_met hp (digestOf (holdersDigest H))) 0#usize (by simp; omega)
  obtain ⟨sh, fit, -, on, rfl, -⟩ := Honest.Witness.share_met W (rows_holds.1 p |>.1 hp).1 hp.kind.2.2.2.2.1 hk.either (by rw [e1]; exact ⟨rfl, rfl, rfl⟩)
    (by simp [Guarded, hp.firm.2.1, hk.plain])
  have es : bytes (salted seed).val = seed := epsilon_spec (p := fun a : Array U8 32#usize => bytes a.val = seed)
    (have l := h32 seed (by simp); have b := bytes_bytesOf (b := seed) (by omega)
    ⟨Array.make _ (bytesOf seed).val (by rw [← bytes_length, b, l]; rfl), by simpa [Array.make] using b⟩)
  obtain ⟨fresh, ok, drawn⟩ := draws seed (by simp) sh.group k.me.val sk
  obtain ⟨_, e0, m⟩ := spec_imp_exists (((newHolders_holds aes out.1).2 sh k (salted seed) H fresh few).2 (fit.mono hp) hk
    ⟨own ▸ apart, hp, on.1, on.2.1, by simp [eH, lk], by rw [← on.2.1, e1]; exact (bytes_digestOf (by simp [holdersDigest, digest])).symm⟩)
  rw [es, e] at m
  dsimp only at m
  rw [if_pos ⟨on, by rw [own, e2, ← ek]; rfl, ok⟩] at m
  obtain ⟨h, rfl, rfl, rfl, -, fh, -, sg, cr⟩ := m
  have e3 := starting_holds.1 h.share h.keys (salted seed, H) fresh
  rw [e0] at e3
  obtain ⟨P, N, R, I, F, K, l, ⟨s, salt, rfl, sg', hs⟩, l1, rfl⟩ := called out (.new (fit.mono hp) hk few (e3.trans (bind_tc_ok ..)) rfl)
    ⟨rfl, by simp [toVec_val], rfl, rfl, bytes_digestOf (by simp [zeros]), rfl, rfl⟩ (starting_holds.2.1 h fh) (by simp) 1#u64 (b := le 1 0 ++ []) (by simp)
    (single (Q := fun K => ∃ s salt, K = ⟨{ h with signer := s }, some salt, none, [], [], 0, 0, 0, 0, (0, zeros 64, .error .Order, none), none⟩ ∧
      (∃ p, IsSigner s p ∧ p.uses ≤ 1) ∧ salt.kid = h.share.group.kid ∧ salt.setup = h.keys.«name») (by simp) (by omega) (by
      unfold onPart
      refine .get (.inside (tested rfl) fun _ _ => .inside (tested rfl) fun _ _ => (held (coins_pass W ⟨sg, Nat.zero_le _⟩)).bind ?_)
      rintro coins _ ⟨_, rfl, s, rfl, q, eb⟩
      have nz : ∃ x ∈ coins.val, x.val ≠ 0 :=
        let ⟨_, m, z⟩ := drawn; let ⟨a, ma, ea⟩ := List.mem_map.1 (show _ ∈ bytes coins.val from eb ▸ m); ⟨a, ma, by subst ea; exact z⟩
      exact .inside (.ask (SeedEngine.Proof.salts_holds.1 _ _ coins)) fun salt t =>
        modified (.pure ⟨by simp, s, salt, rfl, ⟨_, q, le_rfl⟩, t.1, (if_pos nz).mp t.2.1⟩)))
  obtain ⟨_, sg'⟩ := sg'
  obtain ⟨b, lb, jp⟩ := joins_pass out (h := { h with signer := s }) ⟨fh.holds, fh.layer, fh.table⟩ sg' cr hs
  obtain ⟨P', N, R', -, -, K, _, q, -, rfl⟩ := called out R I F (by simp) 2#u64 (b := le 1 1 ++ b) (by simp; omega)
    (single (Q := fun K => K.holder.share = h.share ∧ K.work.isSome ∧ K.shelf = []) (by simp [l1]) (by omega) (by
      unfold onPart
      refine .get (.inside (tested ⟨rfl, by simp⟩) fun _ _ => .inside (P := (· = salt)) ⟨_, rfl, rfl⟩ ?_)
      rintro _ rfl
      refine .becomes ((held jp).bind ?_)
      rintro x _ ⟨h', rfl, t⟩
      exact modified (.pure ⟨t.1, t.2, rfl, rfl⟩)))
  exact ⟨_, _, P', _, R', congrArg (·.group.profile) q.1, q.2.1, fun _ _ x m => by simp [q.2.2] at m⟩

end Refine.FrazilRobust.Proof.Entering
