import Refine.Serac.Witness.Party
import Refine.Serac.Proof.History
import Refine.Serac.Proof.Joined
import Refine.Serac.Proof.Passes
import Refine.SeedEngine.Witness.Run
import Refine.NunatakCores.Proof.Joined.Party
/-! # The laws can hold, releases have their draws, and runs reach batches in work -/
noncomputable section
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Refine.Serac.Proof Classical
open serac.profile (Profile)
open serac.party (Party)
open serac.coordinator (Coordinator)
open seed_engine (keys.Keys name.Salt name.Request run.Run)
open seed_engine.program (Plan)
open Refine.SeedEngine.Batch (Aligns RunOk preparers)
open Refine.NunatakCores (requestOf)
open Refine.NunatakCores.Witness (copies copies_val)

/-- **Outside calls with the laws on AES and alignment exist,** for each cipher. -/
theorem laws (aes : Cipher) : ∃ X : serac.Ext, Aes (X := inferInstance) aes ∧ Aligns inferInstance :=
  let ⟨Y, h⟩ := Batch.Witness.aligned aes
  ⟨{ toNunatakCores := { toExt := Y }, hash := fun _ _ => 0, g := fun _ _ _ => 0, prf := fun _ _ _ _ => 0, shake256 := fun _ _ => 0,
     shake128 := fun _ _ => 0 }, h⟩

variable [X : serac.Ext] (W : Words64) {p : Profile} (h : Row p)
include W
omit X in
/-- The request that lists the salt s at all places is admitted, and the run starts. -/
theorem asked [seed_engine.Ext] {k : keys.Keys} (hk : Either k) {s : name.Salt} (hs : s.setup = k.«name») (hp : printOf k = saltPrint s)
    {P : Plan} (R : RunOk P) (tm : P.terms = k.terms) (ga : Batch.GuardedAs P k)
    (all : P.parties.preparers.val = 2 ^ k.terms.n.val - 1) (no : P.parties.outsiders = 0#u32) (body : alloc.vec.Vec U8) (hb : body.val.length < 2 ^ 32) :
    ∃ (q : name.Request) (b : Slice U8), q.kid = s.kid ∧ q.body = body ∧ q.preparers = P.parties.preparers ∧ q.outsiders = 0#u32 ∧
      requestOf (bytes b.val) = .ok q ∧ name.Request.decode b = ok (.Ok q) ∧ SeedEngine.Admits q k s ∧ ∃ a, run.Run.start k s q nothing P = ok (.Ok a) := by
  have c := Batch.Proof.members_le P.parties.preparers.val
  let q : name.Request := ⟨s.kid, k.«name», P.parties.preparers, 0#u32, body, copies (members P.parties.preparers.val).card s.bytes (by omega)⟩
  have tg : targets q = members P.parties.preparers.val := by ext i; simp [targets, q, members]
  have n31 : k.terms.n.val ≤ 31 := hk.fit.valid.2.2.1
  have m : k.me.val ∈ members P.parties.preparers.val := by
    have : k.me.val < k.terms.n.val := hk.fit.me
    rw [all]; exact mem_members.2 ⟨by omega, by simp [this]⟩
  have A : SeedEngine.Admits q k s := by
    refine ⟨⟨rfl, hs.symm, rfl, by simp [q, members], fun i a => ?_, tg ▸ m, tm ▸ R.plain.parties.2.2.1, ?_⟩, ?_⟩
    · rw [tg, all] at a; exact below_of_mem (Nat.sub_lt (by positivity) one_pos) a
    · rw [tg]; simp [q, copies_val]
    · simp only [q, copies_val]
      rw [List.getElem?_replicate, if_pos]
      rw [SeedEngine.place, tg]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, m, lt_irrefl _⟩)
  have formed : Formed q := ⟨hb, A.1.2.2.2.2.2.2.2⟩
  obtain ⟨v, -, ev⟩ := spec_imp_exists ((requests_holds W).1 q nothing hb (by simp only [q, copies_val, List.length_replicate]; omega)).1
  replace ev : bytes v.deref.val = requestBytes q := by rw [deref_val]; exact ev
  have ex : ∃ r, Formed r ∧ requestBytes r = bytes v.deref.val := ⟨q, formed, ev.symm⟩
  obtain ⟨d, ed, rfl⟩ := spec_imp_exists ((requests_holds W).2.2.1 q v.deref formed ev)
  obtain ⟨o, eo, mo⟩ := spec_imp_exists (NunatakCores.Prep.joins W k s q nothing P hk R hb)
  rw [Batch.start, if_pos ⟨A, tm, rfl, no, hp, ga⟩] at mo
  refine ⟨q, v.deref, rfl, rfl, rfl, rfl, ?_, ed, A, ?_⟩
  · rw [requestOf, dif_pos ex, (requestBytes_inj (x := []) (x' := []) ex.choose_spec.1 formed (by rw [ex.choose_spec.2]; exact congrArg (· ++ []) ev)).1]
  · cases o with
    | Ok a => exact ⟨a, eo⟩
    | Err _ => exact mo.elim
omit X W in
theorem all_set (h : Row p) : ∃ A : U32, A.val = everyone p := by
  have := h.sizes
  exact ⟨⟨BitVec.ofNat 32 _⟩, u32_mk_val _ ((Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩
include h

/-- Each party that fits has the draws of its releases, under the laws. -/
theorem drawn {aes} (A : Aes inferInstance aes) (L : Aligns inferInstance) :
    (∃ P : Party, FitParty P ∧ P.share.group.profile = p) ∧ ∀ P : Party, FitParty P → DrawsSecrets P (secretsOf aes P) :=
  ⟨let ⟨P, a, b, _⟩ := made Serac.Proof.starts_holds W p h; ⟨P, a, b⟩, fun _ => Joined.draws_secrets W A L⟩
theorem signsBoth {aes} (A : Aes inferInstance aes) (L : Aligns inferInstance) :
    ∃ (P : Party) (a : party.Approval) (b : Slice U8), P.share.group.profile = p ∧ FitParty P ∧ Tidy P.share.me.val (memory id P.pool) none ∧
      (memory id P.pool).attempts ≠ [] ∧ Party.sign P a b ⦃ r _ => ∃ v, r = .Ok v ∧ v.val ≠ [] ⦄ :=
  replies Serac.Proof.starts_holds signsAll_holds W p h fun P f _ => ⟨_, (drawn W h A L).2 P f⟩

omit X W h in
/-- **Under each row of either kind, some outside calls, party and secrets meet DrawsSecrets, and some party replies to Start.** -/
theorem releases (W : Words64) (h : Row p) : ∃ _ : serac.Ext, (∃ (P : Party) (secrets : _), FitParty P ∧ P.share.group.profile = p ∧ DrawsSecrets P secrets) ∧
    ∃ (P : Party) (a : party.Approval) (b : Slice U8), P.share.group.profile = p ∧ FitParty P ∧ Tidy P.share.me.val (memory id P.pool) none ∧
      (memory id P.pool).attempts ≠ [] ∧ Party.sign P a b ⦃ r _ => ∃ v, r = .Ok v ∧ v.val ≠ [] ⦄ :=
  let ⟨Y, A, L⟩ := laws fun _ _ _ => 0
  let ⟨⟨P, f, e⟩, d⟩ := drawn (X := Y) W h A L
  ⟨Y, ⟨P, _, f, e, d P f⟩, signsBoth W h A L⟩

/-- The plan for one kit on one slot. -/
theorem one_kit (one : slots p = 1) {t} (ht : Valid t) (sv : NunatakCores.Serves t p.cores) {A : U32} (hA : A.val = everyone p) :
    ∃ a, Kits.program p t (firstSet p) A 1#usize = ok (.Ok a) ∧ RunOk a.2 ∧ a.2.terms = t ∧ a.2.parties.preparers = A ∧ a.2.parties.outsiders = 0#u32 ∧
      Guarded p (firstSet p).val a.2 := by
  obtain ⟨a, e⟩ := (((passes_holds W p t h ht sv).2 (firstSet p) A (first_signs h).1 hA).2 one 1#usize (by simp)).2 (by simp)
  refine ⟨a, e, ?_⟩
  unfold Kits.program at e
  split at e
  swap; · cases ok_injective e
  rename_i takes
  obtain ⟨r, e', g⟩ := Joined.planned_total W (p := p) (S := firstSet p) (Joined.KitsBuilt p (firstSet p) A 1#usize) ht sv.2.2 fun c s u _ =>
    Joined.kits_script W (M := 1024) _ A _ _ h (by simp) le_rfl (by norm_num) s (by rw [u]; exact congrArg _ takes.1.2.2)
  obtain ⟨a1, -, a3, a4, a5, a6, -⟩ := g a (ok_injective (e'.symm.trans e))
  exact ⟨a1, a3, a4, a5, a6⟩

omit X W h in
/-- A party that has given no salt gives one, on bytes that are not all zero. -/
theorem some_salt (P : Party) (z : ∀ s ∈ P.keys.«seal», s.drawn.val = 0) (l : P.last = none) (fresh) (nz : ∃ x ∈ fresh.val, x.val ≠ 0) : ∃ s k, salted P fresh = ok (.Ok s, k) ∧
    NunatakCores.Proof.Salted P.keys k ∧ s.kid = P.share.group.kid ∧ s.setup = k.«name» ∧ printOf k = saltPrint s := by
  unfold salted; split
  · exact NunatakCores.Witness.first_salt ‹_› z ..
  obtain ⟨s, es, s1, s2, -, s4⟩ := spec_imp_exists (salts_holds.1 P.keys P.share.group.kid fresh)
  exact ⟨s, _, by rw [es, map_eq_pure_bind, bind_tc_ok, l, if_neg nofun]; rfl, .inl rfl, s1, (if_pos nz).mp s2, by simp_all [printOf, saltPrint]⟩
omit X W h in
/-- A new holder that has admitted the first signers. -/
theorem admitting [serac.Ext] (W : Words64) (h : Row p) (aes) (j : Usize) (hj : j.val < N p) : ∃ P : Party, (Holder aes P ∧ ∃ past, Story aes (P :: past) {}) ∧ FitParty P ∧
    P.share.group.profile = p ∧ P.share.me = j ∧ P.work = none ∧ memory id P.pool = {} ∧ P.used.1.val = 0 ∧ (∀ s ∈ P.keys.«seal», s.drawn.val = 0) ∧
    P.last = none ∧ firstSet p ∈ P.admitted.val := by
  obtain ⟨sh, k, hs, hk, ha, rfl, rfl, dr⟩ := share p h j hj
  obtain ⟨r, e0, hr⟩ := spec_imp_exists ((Serac.Proof.starts_holds W).2.1 sh k hs hk)
  cases r with
  | Err e => exact absurd ha hr.2
  | Ok P₀ =>
  obtain ⟨fit, rfl, rfl, -, w0, m0, u0, -, -, -, l0⟩ := hr
  obtain ⟨P, ep, g, ad⟩ := spec_imp_exists ((Serac.Proof.starts_holds W).2.2.1 P₀ (copies 1 (firstSet P₀.share.group.profile) (by omega)).deref)
  refine ⟨P, ⟨.call P₀ (.admit _) P (.new _ _ _ hs hk e0) trivial ep, _, .call P₀ [] {} (.admit _) P (.new _ _ _ hs hk e0) trivial List.nodup_nil ep⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [ad, copies_val]⟩ <;> rw [g]
  exacts [{ fit with }, w0, m0, u0, dr, l0]
omit X W h in
/-- **On one slot each holder joins a batch of one kit,** from new by admit_signers, salt and join. The log of this run has one batch. -/
theorem working [serac.Ext] (W : Words64) (h : Row p) (aes) (one : slots p = 1) (j : Usize) (hj : j.val < N p) :
    ∃ P : Party, Holder aes P ∧ (∃ past l, Story aes (P :: past) l ∧ l.batches = 1) ∧ P.share.group.profile = p ∧ P.share.me = j ∧ P.work.isSome := by
  obtain ⟨P, ⟨H₀, past, S₀⟩, fit, rfl, rfl, w0, m0, u0, dr, l0, ad0⟩ := admitting W h aes j hj
  have hk := fit.keys.1
  let z := Array.repeat 64#usize 1#u8
  obtain ⟨s, k, es, sk, s1, s2, s3⟩ := some_salt P dr l0 z ⟨1#u8, by simp [z], by simp⟩
  replace hk := sk.either hk
  obtain ⟨⟨r, P₁⟩, e1, g⟩ := spec_imp_exists ((joins_holds W P fit).1 z nothing _ k es)
  dsimp only [uncurry'] at g
  rw [if_neg (by simp [w0]), if_neg (by simp [nothing])] at g
  obtain ⟨-, g1, g2, fit₁⟩ := g
  have r₁ : (Call.salt z nothing).run P = ok P₁ := by rw [Call.run, e1]; exact Joined.map_ok' ..
  have H₁ : Holder aes P₁ := .call P (.salt z nothing) P₁ H₀ trivial r₁
  have S₁ : Story aes (P₁ :: P :: past) {} := .call P past {} (.salt z nothing) P₁ S₀ trivial List.nodup_nil r₁
  have m1 : memory id P₁.pool = {} := by rw [g2, m0]; simp [nothing, NunatakCores.dropList, bytes]
  obtain ⟨A, hA⟩ := all_set h
  have ha : HasAdmitted P.share k := by have := fit₁.keys.2; rwa [g1] at this
  obtain ⟨a, ea, R, tm, pr, no, ga⟩ := one_kit W h one (t := k.terms) hk.fit.valid ha.1.1 hA
  let o : order.Order := ⟨firstSet P.share.group.profile, .Kits 1#usize⟩
  have od : Ordered P.share.group.profile o :=
    ⟨by simp [o, countOf, kindOf], by simp [o], by simp [o, named], by simp [o, carried, named], by simp [o, carried, named],
      by simp [o, batchesOf, carried, named, NunatakCores.firsts]⟩
  have lb : (body o).length = 7 := by simp [o, body, le]
  obtain ⟨q, b, q1, q2, q3, q4, rq, -, ad, x, ex⟩ := asked W hk s2 s3 R tm (ga.2 k ha.1.2.2.2.2) (by rw [pr, hA, ha.1.1.1]; rfl) no
    (.from (unbytes (body o)) (by have := @usize_big; simp [lb]; omega)) (by simp [lb])
  have oo : orderOf P.share.group.profile (body o) = .ok o := by
    have ex : ∃ o', Ordered P.share.group.profile o' ∧ body o' = body o := ⟨o, od, rfl⟩
    rw [orderOf, dif_pos ex, ((orders_holds W).2 _ h.stages.2).1 _ _ ex.choose_spec.1 od ex.choose_spec.2]
  have sh₁ : P₁.share = P.share ∧ P₁.keys = k ∧ P₁.salt = some s ∧ P₁.work = none ∧ P₁.used = P.used := by
    rw [g1]; exact ⟨rfl, rfl, rfl, w0, rfl⟩
  have adm : admitted P₁ (bytes b.val) = .ok (s, q, o, []) := by
    have c : Chosen P.share.group.profile o.signers.val ∧ q.preparers.val = everyone P.share.group.profile ∧ q.outsiders.val = 0 :=
      ⟨(first_signs h).1, by rw [q3, pr, hA], by rw [q4]; rfl⟩
    have n1 : NunatakCores.need (P₁.work.isNone = true) .Order = .ok () := if_pos (by rw [sh₁.2.2.2.1]; rfl)
    have n2 : NunatakCores.need (SeedEngine.Admits q k s) .Order = .ok () := if_pos ad
    have n3 : NunatakCores.need _ .Order = .ok () := if_pos c
    have n4 : NunatakCores.need ((memory id P₁.pool).count + room P.share.group.profile o ≤ 8192) .Order = .ok () :=
      if_pos (by rw [m1]; simp [room, o, Memory.count])
    have n5 : NunatakCores.need (P.share.group.profile.sealed → o.signers ∈ P₁.admitted.val) .Order = .ok () := if_pos fun _ => by rw [g1]; exact ad0
    have b2 : bytes q.body.val = body o := by rw [q2]; simp
    have th {α β : Type} (a : α) (f : α → Except seed_engine.Abort β) : (Except.ok a >>= f) = f a := rfl
    simp only [admitted, sh₁.1, sh₁.2.1, sh₁.2.2.1, orElse, th, n1, rq, n2, b2, oo, n3, n4, n5]
    rfl
  let fresh := Array.repeat 48#usize 0#u8
  have J := (joins_holds W P₁ fit₁).2 fresh b (by rw [sh₁.2.2.2.2, u0]; norm_num)
  rw [adm] at J
  have jn : joins P.share k s q (.Ok a) = ok (.Ok ((x.1, a.1), x.2)) := by
    rw [joins, if_neg (by simp [q1, s1, q4, ha.1.2.2.2.1]), ex, bind_tc_ok]
  obtain ⟨y, ey, rfl⟩ := spec_imp_exists ((kitsStarts_holds W _ o.signers 1#usize h).2 P.share k s q _ _ rfl hk.fit.valid (by rw [q3, pr]; exact ea) jn)
  obtain ⟨⟨r, P₂⟩, e2, -, -, -, g3, -⟩ := spec_imp_exists (J (.from [] (by simp)) (.Ok (.Kits ⟨x.1, a.1⟩, x.2)) (by simp [nats])
    (by simp only [begin, o, sh₁.1, sh₁.2.1]; rw [ey]; exact Joined.map_ok' ..))
  have wet : (Call.join fresh b).Wet aes P₁ := by show _ < _; rw [sh₁.2.2.2.2, u0]; norm_num
  have r₂ : (Call.join fresh b).run P₁ = ok P₂ := by rw [Call.run, e2]; exact Joined.map_ok' ..
  have w₂ : P₂.work ≠ none := by rw [g3]; simp
  refine ⟨P₂, .call P₁ _ P₂ H₁ wet r₂, ⟨_, _, .call P₁ _ {} _ P₂ S₁ wet List.nodup_nil r₂, by simp [Call.logs, sh₁.2.2.2.1, w₂]⟩, ?_⟩
  rw [g3]; exact ⟨by rw [← sh₁.1], by rw [← sh₁.1], rfl⟩

omit X W h in
/-- **A sealed row of the second kind seals its top.** Control: under each sealed profile a holder that has admitted no signers refuses all requests. -/
theorem unadmitted [serac.Ext] (W : Words64) : (∃ p, Row p ∧ SealsAt p 0) ∧ ∀ (P : Party) fresh b, FitParty P → P.share.group.profile.sealed →
    P.admitted.val = [] → P.used.1.val = 0 → ∃ e, Party.join P fresh b = ok (.Err e, P) := by
  refine ⟨⟨{ threeOfFour with sealed := true }, { rows.2.1 with }, rfl, rfl, Nat.zero_le _⟩, fun P fresh b fit z n u => ?_⟩
  have J := (joins_holds W P fit).2 fresh b (by rw [u]; norm_num)
  cases e : admitted P (bytes b.val) with
  | error x =>
    rw [e] at J
    obtain ⟨⟨_, _⟩, e', rfl, rfl⟩ := spec_imp_exists J
    exact ⟨x, e'⟩
  | ok x =>
    unfold admitted at e
    iterate 6 obtain ⟨_, -, e⟩ := NunatakCores.Proof.Joined.bind_except e
    simp [NunatakCores.need, z, n] at e
    cases e

omit X W h in
/-- **Under each row each holder joins a key generation,** from the start of its form by one step. -/
theorem making [serac.Ext] (W : Words64) (h : Row p) (aes) (j : Usize) (hj : j.val < N p) : ∃ k g, Keygen.Maker aes k g ∧ g.profile = p ∧ g.me = j ∧ g.run.isSome := by
  obtain ⟨sh, k, kems, -, hk, ⟨⟨sv, -, -, me, on⟩, -⟩, rfl, rfl, dr, few, run⟩ := recorded p h j hj
  obtain ⟨a, ea⟩ := (passes_holds W _ _ h hk.fit.valid sv).1
  obtain ⟨tm, R, -, L, ga⟩ := Joined.KeyRun.program_guards W hk.fit.valid ea
  let z := Array.repeat 64#usize 1#u8
  obtain ⟨k', g, y, s, sk, M, H, g1, g2, g4, g7, g8, s2, s3⟩ : ∃ k' g y s, NunatakCores.Proof.Salted k k' ∧ Keygen.Maker aes k' g ∧ Keygen.Holds g y ∧
      g.profile = sh.group.profile ∧ g.me = k.me ∧ bytes g.keys.val = Seal.delta k ∧ g.run = none ∧ g.waiting = some (s, a.2) ∧
      s.setup = k'.«name» ∧ printOf k' = saltPrint s := by
    cases c : sh.group.profile.sealed
    · have plain : k.«seal» = none := by simpa [c] using on
      obtain ⟨r, e0, g⟩ := spec_imp_exists ((keygenStarts_holds W _ k _ _ z (Array.repeat 32#usize 0#u8) hk few).2 _ run plain ea)
      cases r with
      | Err _ => simp [c] at g
      | Ok x =>
      obtain ⟨-, -, H, g1, g2, -, g4, -, -, g7, s, kid, g8, -, es, -⟩ := g
      obtain ⟨_, es', -, s2, -, s4⟩ := spec_imp_exists (drawSalt_fresh k kid z ⟨1#u8, by simp [z], by simp⟩)
      cases ok_injective (es.symm.trans es')
      exact ⟨k, _, _, s, .inl rfl, .new _ _ _ _ _ x hk few e0, H, g1, g2, g4.trans (delta_plain plain).symm, g7, g8, s2, by simp [printOf, saltPrint, plain, s4]⟩
    obtain ⟨⟨r, k'⟩, e0, kid, x, -, es, g⟩ := spec_imp_exists ((keygenBegins_holds W _ k _ z (.inl hk) few).2 _ run c ea)
    obtain ⟨s, _, es', sk, -, s2, s3⟩ := NunatakCores.Witness.first_salt (on ▸ c) dr kid kid z
    cases ok_injective (es'.symm.trans es)
    cases r with
    | Err _ => exact g.elim
    | Ok x =>
    obtain ⟨-, H, g1, g2, -, g4, -, -, g7, g8, -⟩ := g
    exact ⟨_, _, _, s, sk, .sealed _ _ _ k x hk few e0, H, g1, g2, g4, g7, g8, s2, s3⟩
  obtain ⟨u1, u2, -, u4, u5, -⟩ := sk.same
  replace hk := sk.either hk
  rw [← u1] at tm sv; rw [← u2] at g2 me; rw [← u4] at on; rw [← u5] at g4
  clear ea dr sk u1 u2 u4 u5
  rename' k' => k
  obtain ⟨q, b, -, q2, -, -, -, dq, -, y, ey⟩ := asked W hk s2 s3 R tm (ga.2 k on) (by rw [L.parties.1, sv.1]; rfl) L.parties.2 (.new U8) (by simp)
  have S := (((keygenSteps_holds W _ _ b H).2.1 k hk).2 g4.symm).1 _ _ _ g8 dq
  dsimp only at S
  rw [if_neg (by simp [q2])] at S
  obtain ⟨_, e1, rfl⟩ := spec_imp_exists (S _ ey)
  exact ⟨k, _, .step _ k b _ M ⟨hk, fun _ => g2.symm⟩ (by simp [Keygen.Wet, g7]) e1, g1, g2.trans me, rfl⟩

omit X W h in
/-- **On one slot the coordinator asks for one kit,** from new by one request. -/
theorem leading [serac.Ext] (W : Words64) (h : Row p) (one : slots p = 1) : ∃ c, Leader c ∧ c.group.profile = p ∧ c.work.isSome := by
  have s := h.sizes
  obtain ⟨sh, k, hs, hk, ⟨⟨sv, holders, -⟩, -⟩, rfl, -, -⟩ := share p h 0#usize (by show 0 < N p; omega)
  obtain ⟨r, e0, hr⟩ := spec_imp_exists (Coord.founds_holds W sh.group k.terms (firstSet sh.group.profile) hs.group)
  rw [if_pos ⟨(first_signs h).1, sv, holders⟩] at hr
  obtain ⟨c, rfl, fit, eg, et, es, -, eb, -⟩ := hr
  have room : Room (board c) := by rw [eb]; simp [Room, empty]
  have w0 : c.work = none := congrArg Board.work eb
  let salts := (copies (N sh.group.profile) (copies 64 0#u8 (by omega)) (by omega)).deref
  have A := (Coord.asking_holds W c fit room).2.2 .Kits 1#usize salts
  dsimp only at A
  rw [if_neg (by simp [w0]), if_neg (not_not.2 ⟨by simp only [strings, salts, deref_val, copies_val, eg, List.length_map, List.length_replicate], fun x hx => by
    simp only [strings, salts, deref_val, copies_val, List.map_replicate] at hx
    rw [List.eq_of_mem_replicate hx, bytes, List.length_map, List.length_replicate]⟩), if_neg (by rw [eb]; simp [Board.Full, Board.cleared, empty]), if_neg (by simp [Board.Short])] at A
  obtain ⟨task, all, st, ea, -, _, id, -, -, go⟩ := A
  obtain ⟨m, rfl⟩ : ∃ m, task = .Kits m := by cases task <;> simp_all [Board.Sets]
  obtain rfl : m = 1#usize := UScalar.eq_of_val_eq st
  obtain ⟨a, e, R, -⟩ := one_kit W h one hk.fit.valid sv (eg ▸ ea)
  obtain ⟨_, ey, rfl⟩ := spec_imp_exists ((kitsStarts_holds W _ _ 1#usize h).1 _ _ _ hk.fit.valid e).2
  obtain ⟨relay, er, -⟩ := spec_imp_exists ((Batch.Proof.relays_holds W _ R.plain).1 id)
  obtain ⟨⟨r, c'⟩, e1, -, B⟩ := spec_imp_exists (go none a.2 relay (by simp) ⟨.Ok a.2, by rw [eg, et, es]; exact ey, rfl⟩ er)
  refine ⟨c', .call c (.request .Kits 1#usize salts) c' (.new _ _ _ c hs.group e0) ⟨room, trivial⟩ (by rw [Lead.run, e1]; exact Joined.map_ok' ..),
    by rw [B.1.1, eg], ?_⟩
  have : c'.work = _ := congrArg Board.work B.2.2
  simp [this]

end Refine.Serac.Witness
