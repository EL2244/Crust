import Refine.Frazil.Proof.Joined
import Refine.Frazil.Proof.Joined.Holds
import Refine.Frazil.Witness.Coordinator
import Refine.Frazil.Witness.Joined.Shares
/-! # A batch starts and takes a reply to Join, and a holder of key generation joins -/
noncomputable section
namespace Refine.Frazil.Joined.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.Frazil Classical
open seed_engine (keys.Keys name.Salt name.Request run.Run)
open seed_engine.program (Plan)
open Refine.SeedEngine.Batch (Aligns RunOk preparers Plain Coordinates)
variable [X : frazil.Ext]

theorem asked_on (W : Words64) {k : keys.Keys} (hk : Either k) {s : name.Salt} (hs : s.setup = k.«name») {P : Plan} (R : RunOk P) (tm : P.terms = k.terms)
    (all : P.parties.preparers.val = 2 ^ k.terms.n.val - 1) (no : P.parties.outsiders.val = 0) (body : alloc.vec.Vec U8) (hb : body.val.length < 2 ^ 32)
    (held : Slice U8) (sp : printOf k = saltPrint s) (gp : Batch.GuardedAs P k) :
    ∃ q : name.Request, q.kid = s.kid ∧ q.body = body ∧ Formed q ∧ ∃ a, run.Run.start k s q held P = ok (.Ok a) := by
  have c : (members P.parties.preparers.val).card ≤ 32 := by
    simpa [members] using (Finset.card_filter_le (Finset.range 32) fun j => P.parties.preparers.val.testBit j)
  have no' : P.parties.outsiders = 0#u32 := by scalar_tac
  let q : name.Request := ⟨s.kid, k.«name», P.parties.preparers, 0#u32, body,
    .from (List.replicate (members P.parties.preparers.val).card s.bytes) (by simp; scalar_tac)⟩
  have tg : targets q = members P.parties.preparers.val := by ext i; simp [targets, q, members]
  have n31 : k.terms.n.val ≤ 31 := hk.fit.valid.2.2.1
  have m : k.me.val ∈ members P.parties.preparers.val := by
    have : k.me.val < k.terms.n.val := hk.fit.me
    rw [all]; simp [members, this]; omega
  have A : Refine.SeedEngine.Admits q k s := by
    refine ⟨⟨rfl, hs.symm, rfl, by simp [q, members], fun i a => ?_, tg ▸ m, tm ▸ R.plain.parties.2.2.1, ?_⟩, ?_⟩
    · rw [tg, all] at a; simp [members] at a; exact a.2
    · rw [tg]; simp [q, alloc.vec.Vec.from_val]
    · simp only [q, alloc.vec.Vec.from_val]
      rw [List.getElem?_replicate, if_pos]
      rw [Refine.SeedEngine.place, tg]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨_, m, lt_irrefl _⟩)
  obtain ⟨o, eo, mo⟩ := spec_imp_exists (Joined.engine.joins W k s q held P hk R hb)
  rw [Batch.start, if_pos ⟨A, tm, rfl, no', sp, gp⟩] at mo
  refine ⟨q, rfl, rfl, ⟨hb, A.1.2.2.2.2.2.2.2⟩, ?_⟩
  cases o with
  | Ok a => exact ⟨a, eo⟩
  | Err _ => exact mo.elim
theorem asked (W : Words64) {k : keys.Keys} (hk : Fit k) {s : name.Salt} (hs : s.setup = k.«name») {P : Plan} (R : RunOk P) (tm : P.terms = k.terms)
    (all : P.parties.preparers.val = 2 ^ k.terms.n.val - 1) (no : P.parties.outsiders.val = 0) (body : alloc.vec.Vec U8) (hb : body.val.length < 2 ^ 32)
    (held : Slice U8) (sp : s.print = none) (gp : P.seals = none) :
    ∃ q : name.Request, q.kid = s.kid ∧ q.body = body ∧ Formed q ∧ ∃ a, run.Run.start k s q held P = ok (.Ok a) :=
  asked_on W hk hs R tm all no body hb held (by simp [printOf, saltPrint, hk.plain, sp]) (by simp [Batch.GuardedAs, gp, hk.plain])

/-- The plans of a listed row have no guards. -/
theorem unguarded (W : Words64) {p t o w L G} (h : Listed p) (e : batch.Layout.new p t o w = .ok (.Ok (L, G))) : G.seals = none := by
  have := laysOut engine W p t o w h.eleven
  rw [e] at this
  simpa [h.bare.guarded] using ((spec_ok _).1 this L G rfl).2.2.2.seals
theorem key_unguarded (W : Words64) {p t G l} (e : Keygen.planned p t = .ok (.Ok (G, l))) : G.seals = none := by
  have := Key.planned_ok engine larger W p t
  rw [e] at this
  obtain ⟨h, -, -, -, s⟩ := (spec_ok _).1 this G l rfl
  simpa [h.bare.guarded] using s.seals


/-- The guards of a plan suit the keys of a share. -/
theorem guarded_as {p t U G} {k : keys.Keys} (r : Ruled p t U G) (e : Guarded p ↔ k.«seal».isSome) : Batch.GuardedAs G k := by
  obtain ⟨-, -, -, -, R, -, -, g⟩ := r
  unfold Batch.GuardedAs
  split <;> rename_i c <;> rw [c] at g <;> split at g <;> simp only [Option.map_none, Option.map_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at g
  · exact .inl (by simpa [e] using ‹¬ Guarded p›)
  · exact ⟨e.1 ‹_›, R.plain.whole.1, R.plain.whole.2.1, by simp [g.2]⟩

theorem started (W : Words64) {sh k o S p' body} (fit : ShareOn Eleven sh) (hk : Either k) (on : MadeOn sh k) (a : Asks sh.group.profile o S p' body)
    (ho : Refine.Frazil.Admits sh.group.profile o) : ∃ (B : batch.Batch) (G : Plan), B.order = o ∧ RunOk G ∧ G.link = none ∧
      batch.Layout.new p' k.terms o 0#u64 = .ok (.Ok (B.layout, G)) ∧ ∃ s, ∃ q : name.Request, ∃ out, q.body.val.length < 2 ^ 32 ∧
      run.Run.start k s q (alloc.vec.Vec.new U8).deref G = .ok (.Ok (B.run, out)) ∧
      batch.Batch.start sh k s (q, (alloc.vec.Vec.new U8).deref) o (0#u64, 0#u64) = .ok (.Ok (B, out)) := by
  obtain ⟨⟨L, G⟩, e⟩ := acceptsOn engine W p' k.terms a.eleven.1 a.eleven.2 (a.same.1 _ on.1) o 0#u64 (a.same.2.1 ho)
  have pl := plans engine W p' k.terms o 0#u64 a.eleven.1
  rw [e] at pl
  obtain ⟨-, -, ru, -⟩ := (spec_ok _).1 pl L G rfl
  have ga := guarded_as ru (a.same.2.2.1.trans on.2.2.2.2.2.1)
  obtain ⟨t, pr, ou, nl, R, -⟩ := ru
  have len := a.body.2.2
  let s : name.Salt := ⟨sh.group.kid, k.«name», sh.group.kid, k.«seal».map fun x => ⟨x.print⟩⟩
  obtain ⟨q, kid, eb, fq, ⟨r, out⟩, st⟩ := asked_on W hk (s := s) rfl R t (by simpa [preparers, everyone, on.1.1, a.same.2.2.2] using pr) ou
    (.from (unbytes body) (by rw [unbytes_length]; scalar_tac)) (by simp [alloc.vec.Vec.from_val]; omega) (alloc.vec.Vec.new U8).deref
    (by simp [printOf, saltPrint, s, Function.comp_def]) ga
  have h := Batch.Proof.starts_holds W sh k s q (alloc.vec.Vec.new U8).deref o (0#u64, 0#u64) fit.group.row
  rw [show bytes q.body.val = body by simp [eb, alloc.vec.Vec.from_val], a.body.1] at h
  simp only [e, bind_tc_ok] at h
  rw [if_pos ⟨kid, on.2.2.2.1, trivial⟩, st] at h
  simp only [bind_tc_ok] at h
  exact ⟨_, G, rfl, R, nl, e, s, q, out, fq.1, st, h⟩

omit X in
/-- Keys from a run that serve a row, sealed if the profile is. -/
theorem run_keys {p} (h : OnAllSets p) (id) : ∃ k, Either k ∧ Serves k.terms p ∧ k.origin = .Run ∧ (Guarded p ↔ k.«seal».isSome) ∧
    (∀ s ∈ k.«seal», s.drawn.val = 0) ∧ k.terms.holders = id := by
  have sv : Serves ⟨p.n, p.f, id, .Aes, p.slots⟩ p := ⟨rfl, rfl, rfl⟩
  have zero (n : Usize) : bytes (Array.repeat n 0#u8).val = List.replicate n.val 0 := by rw [Array.repeat_val, bytes, List.map_replicate]; rfl
  obtain ⟨k, hk, e, -⟩ := SeedEngine.Witness.fits _ (h.valid sv) 0#usize (by have := h.sizes; simp; omega)
  let s : seed_engine.sealed.Hedge := ⟨.repeat 32#usize 0#u8, .from (List.replicate k.pairs.val.length (.repeat 64#usize 0#u8)) (by simp),
    .repeat 64#usize 0#u8, 0#u64⟩
  refine ⟨{ k with origin := .Run, salt := .repeat 64#usize 0#u8, «seal» := if Guarded p then some s else none },
    ⟨{ hk with named := zero _, plain := rfl }, fun x hx => ?_, fun c => ?_⟩, e ▸ sv, rfl, by by_cases c : Guarded p <;> simp [c], fun x hx => ?_, by rw [e]⟩
  · split at hx <;> cases hx
    simp [s, alloc.vec.Vec.from_val]
  · have := hk.me; have := hk.pairs
    by_cases g : Guarded p
    · simp only [markOf, if_pos g, Option.elim_some, s, alloc.vec.Vec.from_val, List.map_replicate]
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_replicate]; exact zero _
    · simp [g] at c
  · split at hx <;> cases hx
    rfl
theorem makes_run (aes) (A : Real X aes) (p) (h : OnAllSets p) (z : namedSet p = 0) :
    ∃ k K, Either k ∧ Joined.Makes aes k K ∧ K.profile = p ∧ K.run.isSome := by
  have W := A.words
  obtain ⟨kems, id, cap, among⟩ := Keygen.Proof.list_met p.n.val (by have := h.toTabled.sizes; omega)
  obtain ⟨k₀, h₀, sv₀, run, gd₀, first, hid⟩ := run_keys h id
  replace among := among k₀ (by rw [sv₀.1]) hid
  obtain ⟨⟨G, l⟩, e⟩ := (takes engine W p k₀.terms sv₀).1 h
  have fam := ((Proof.shares_holds W).2.2.1 p k₀ h₀).2 ⟨h.all, sv₀⟩
  obtain ⟨k, K, out, s, hk, tm, gd, mk, w, su, sp⟩ : ∃ k K out s, Either k ∧ k.terms = k₀.terms ∧ (Guarded p ↔ k.«seal».isSome) ∧ Joined.Makes aes k K ∧
      Keygen.Waits p k G l s K out ∧ s.setup = k.«name» ∧ printOf k = saltPrint s := by
    by_cases g : Guarded p
    · obtain ⟨x, ex⟩ := Option.isSome_iff_exists.1 (gd₀.1 g)
      let kid : Array U8 64#usize := arr 64#usize (fix 64 (Keygen.standIn p k₀.terms))
      obtain ⟨⟨y, k⟩, es, u⟩ := spec_imp_exists (engine.sealedSalts k₀ kid kid k₀.«name»)
      rw [ex, Option.filter_some, if_pos (by simp [first x ex])] at u
      obtain ⟨s, c, rfl, rfl, -, -, -, su, sp, -⟩ := u
      obtain ⟨⟨r, k'⟩, er, t⟩ := spec_imp_exists (Keygen.Proof.startsSealed_holds W p none k₀ kems k₀.«name» kid _ _ _ cap (.inr ⟨rfl, h₀⟩) e
        ((bytes_arr ..).trans (ofFn_fix _ _ (by simp [Keygen.standIn, digest, Refine.Mldsa.read]))) es)
      simp only [uncurry'_pair] at t
      rw [if_neg (by simp [among, g, z, run, fam])] at t
      obtain ⟨rfl, K, out, rfl, w⟩ := t
      exact ⟨{ k₀ with «seal» := some { x with drawn := c } }, K, out, s, ⟨h₀.fit, fun _ q => by cases q; exact h₀.marks.1 x ex, fun _ => by simpa [markOf, ex] using h₀.marks.2 (gd₀.1 g)⟩, rfl, by simp [g],
        .sealed p k₀ kems _ K out (fun _ => h) h₀ er, w, su, by rw [sp]; simp [printOf, ex]⟩
    have plain : k₀.«seal» = none := by simpa [g] using gd₀
    have S := Keygen.Proof.startsOn_holds W
    let fresh := Array.repeat 64#usize 1#u8
    have opens {r} (o : Keygen.Opens p k₀ (bytes fresh.val) (.Ok (G, l)) r) : ∃ K out, r = .Ok (K, out) := by
      unfold Keygen.Opens at o
      dsimp only at o
      rw [if_neg (by simp [run, plain, fam])] at o
      exact let ⟨K, out, _, a, _⟩ := o; ⟨K, out, a⟩
    by_cases f : p.firm
    · obtain ⟨r, er, o⟩ := spec_imp_exists ((S.2.1 none k₀ fresh (.inr ⟨rfl, h₀⟩)).2 p _ h f sv₀.2.1.symm e)
      obtain ⟨K, out, rfl⟩ := opens o
      exact let ⟨s, w, a, b⟩ := Chained.opens_waits o; ⟨k₀, K, out, s, h₀, rfl, gd₀, .firm _ _ _ er, w, a.2 Keygen.Proof.ones_ne, by simp [printOf, saltPrint, plain, b]⟩
    · obtain ⟨r, er, o⟩ := spec_imp_exists (S.1 p none k₀ fresh _ (.inr ⟨rfl, h₀⟩) e)
      rw [if_neg (by simp [f, g])] at o
      obtain ⟨K, out, rfl⟩ := opens o
      replace er := ((Keygen.Proof.lists_holds W p k₀ kems _ cap).trans (if_pos among)).trans er
      exact let ⟨s, w, a, b⟩ := Chained.opens_waits o; ⟨k₀, K, out, s, h₀, rfl, gd₀, .new _ _ _ _ _ (fun _ => h) er, w, a.2 Keygen.Proof.ones_ne, by simp [printOf, saltPrint, plain, b]⟩
  have sv : Serves k.terms p := tm ▸ sv₀
  have pl := keyPlansOn engine W p k₀.terms fun _ => h
  rw [e] at pl
  obtain ⟨ru, -⟩ := (spec_ok _).1 pl G l rfl
  have ga := guarded_as ru gd
  obtain ⟨t, pr, ou, -, R, -⟩ := ru
  obtain ⟨pf, lf, wt, rn⟩ := Chained.waits_facts w
  obtain ⟨q, -, body, fq, ⟨r, out'⟩, st⟩ := asked_on W hk su R (t.trans tm.symm) (by simpa [preparers, everyone, sv.1] using pr) ou (.new U8) (by simp)
    (alloc.vec.Vec.new U8).deref sp ga
  obtain ⟨v, -, ev⟩ := spec_imp_exists ((Joined.engine.requests W).1 q (alloc.vec.Vec.new U8).deref fq.1 (by
    have c : (targets q).card ≤ 64 := (Finset.card_union_le _ _).trans (by
      have a (U : ℕ) : (members U).card ≤ 32 := by simpa [members] using (Finset.card_filter_le (Finset.range 32) fun j => U.testBit j)
      have := a q.preparers.val; have := a q.outsiders.val; omega)
    rw [fq.2]; omega)).1
  have ev' : bytes v.deref.val = requestBytes q := by simpa using ev
  have ex : ∃ r, Formed r ∧ requestBytes r = bytes v.deref.val := ⟨q, fq, ev'.symm⟩
  have one : ex.choose = q := ((Joined.engine.requests W).2.2.2 _ _ [] [] ex.choose_spec.1 fq (by have := ex.choose_spec.2; rw [nameInput, nameInput, this, ev'])).1
  have ro : Keygen.requestOf (bytes v.deref.val) = .ok q := by
    rw [Keygen.requestOf, dif_pos ex, one, if_pos (by simp [body])]
  have sp := ((Keygen.Proof.stepping A K k v.deref ⟨pf ▸ h.toLoose, pf ▸ lf ▸ w.1, w.2.2.2.1⟩ (on := none) (.inr ⟨rfl, hk⟩) hk.seeded').2 w.2.1 (pf ▸ sv)).1 s G wt
  rw [ro] at sp
  obtain ⟨⟨y, K'⟩, ey, -, eK⟩ := spec_imp_exists (sp (alloc.vec.Vec.new U8).deref _ (by simp) st)
  refine ⟨k, K', hk, .step K v.deref y K' mk (fun r₀ m => by simp [rn] at m) ey, ?_, ?_⟩
  · rw [eK]; exact pf
  · rw [eK]; rfl

omit X in
theorem kept_len (k : keys.Keys) (id : Common.Bytes) (me : ℕ) : ∀ (l : List ℕ) (a : Common.Bytes), a.length = 32 →
    (l.foldl (fun sum v => xorBytes sum (Batch.joinMac k id v v me)) a).length = 32
  | [], _, h => h
  | v :: l, a, h => kept_len k id me l _ (by simp [xorBytes, h, Batch.joinMac, Refine.Mldsa.read])
omit X in
theorem machine_takes (aes) {k s q held P x out} (e : Batch.start k s q held P = .ok (x, out)) (n : P.link = none) :
    x.kept.length = 32 ∧ x.plan = P ∧ ∃ x', x.take aes k x.kept = .ok (.ok (), x') := by
  unfold Batch.start at e
  split at e
  · rename_i c
    cases e
    have len := kept_len k (rid q held) k.me.val ((Batch.allTargets P).erase k.me.val) (List.replicate 32 0) (by simp)
    refine ⟨len, rfl, ?_⟩
    unfold Batch.Party.take
    rw [if_pos ⟨⟨rfl, rfl, c.2.1.symm, rfl⟩, rfl⟩]
    unfold Batch.Party.joined
    simp only [len, ne_eq, not_true_eq_false, if_false, n, Option.isSome_none, Bool.false_eq_true]
    exact ⟨_, rfl⟩
  · cases e
section
open Refine.SeedEngine.Batch
open Refine.Frazil.Batch hiding node
open seed_engine.run (Run)
open seed_engine.keys (Keys)
theorem wet_at_join (aes) (k : Keys) (B : batch.Batch) (b : Slice U8) (s : B.run.stage = .Joined) (n : B.run.plan.link = none) :
    WetReply aes k B b := by
  intro x _ R
  have st : x.stage = .Joined := R.view.2.1 ▸ s
  have ln : x.plan.link = none := R.fixed.1 ▸ n
  unfold Party.take
  split
  · unfold Party.joined
    simp only [ln, Option.isSome_none, Bool.false_eq_true, if_false]
    split
    · intro h; cases h
    · split <;> (intro h; cases h)
  · split
    · rename_i c; rw [st] at c; cases c.2
    · intro h; cases h

theorem leading_work (aes) (A : Real X aes) {sh k o S p' body L G} (fit : ShareOn Eleven sh) (on : MadeOn sh k) (z : namedSet sh.group.profile = 0)
    (a : Asks sh.group.profile o S p' body) (R' : RunOk G) (e : batch.Layout.new p' k.terms o 0#u64 = .ok (.Ok (L, G))) :
    ∃ s c₀ m out c b R, (if Naming sh.group.profile then coordinator.Coordinator.for_named sh.group k.terms s S
      else coordinator.Coordinator.new sh.group k.terms s) = .ok (.Ok c₀) ∧ coordinator.Coordinator.request c₀ o m = .ok (.Ok out, c) ∧
      Leading c b ∧ Desk.Small b ∧ c.group = c₀.group ∧ c.terms = k.terms ∧ b.work = some (R, o) ∧ R.plan = G := by
  have W := A.words
  have row := fit.group.row
  have n := row.sizes
  let s : coordinator.Schedule := ⟨1#usize, 1#usize, 1#usize, 1#usize⟩
  have suits : Desk.Suits s := by simp [Desk.Suits, s]
  obtain ⟨c₀, er0, at₀, g0, t0⟩ : ∃ c₀, (if Naming sh.group.profile then coordinator.Coordinator.for_named sh.group k.terms s S
      else coordinator.Coordinator.new sh.group k.terms s) = .ok (.Ok c₀) ∧ Desk.At c₀ (Desk.fresh s sh.group.profile.n.val) ∧
      c₀.group.profile = p' ∧ c₀.terms = k.terms := by
    have F := Desk.Proof.fields_holds aes A
    rw [a.row]
    split
    · rename_i c
      obtain ⟨c₀ | _, er, hr⟩ := spec_imp_exists (F.2.1 sh.group k.terms s S (loosened fit).group)
      · exact ⟨c₀, er, hr.1, by rw [hr.2.1], hr.2.2.1⟩
      · obtain ⟨U, eU⟩ := c
        refine absurd ⟨?_, a.quorum, on.1, suits⟩ hr.2
        rw [namedSet, eU] at z
        rw [eU, show U = 0#u32 from UScalar.eq_of_val_eq z]
    · obtain ⟨c₀ | _, er, hr⟩ := spec_imp_exists (F.1 sh.group k.terms s (loosened fit).group)
      · exact ⟨c₀, er, hr.1, by rw [hr.2.1], hr.2.2.1⟩
      · exact absurd ⟨on.1, suits, row.loosely⟩ hr.2
  have small : Desk.Small (Desk.fresh s sh.group.profile.n.val) := by simp [Desk.Small, Desk.fresh]
  let z : alloc.vec.Vec U8 := .from (List.replicate 64 0#u8) (by simp; scalar_tac)
  let v : alloc.vec.Vec (alloc.vec.Vec U8) := .from (List.replicate sh.group.profile.n.val z) (by simp; scalar_tac)
  have b := (Desk.Proof.batches_holds aes A c₀ _ at₀ small v.deref).1 o
  have sz : Desk.Sizes (owned v.deref.val) c₀.group.profile.n.val 64 := by
    rw [g0, a.same.2.2.2]
    refine ⟨by simp [v, owned, alloc.vec.Vec.from_val], fun x hx => ?_⟩
    simp [v, z, owned, alloc.vec.Vec.from_val, bytes] at hx
    simp [hx.2]
  have pe := plan_eq c₀.group.profile c₀.terms o
  rw [if_pos sz, show bodyOf c₀.group.profile (orderBytes o) = _ from g0 ▸ a.body.2.1] at b
  rw [show batch.Layout.new c₀.group.profile c₀.terms o 0#u64 = _ from g0 ▸ t0 ▸ e, bind_tc_ok] at pe
  let id : Array U8 64#usize := Rust.arr 64#usize (Rust.fix 64 (Desk.batchName (Desk.requestOn c₀.group body (owned v.deref.val)) (bytes c₀.held.val)))
  obtain ⟨R, hR, co⟩ := spec_imp_exists ((engine.relays W G R'.plain).1 id)
  obtain ⟨⟨r, c⟩, er, mt, mv⟩ := spec_imp_exists (b _ pe id R ((Rust.bytes_arr ..).trans (Rust.ofFn_fix _ _ (by simp [Desk.batchName, digest, Refine.Mldsa.read]))) hR)
  obtain out | _ := r
  swap
  · exact mt.elim
  have lead : Leading c { Desk.fresh s sh.group.profile.n.val with work := some (R, o) } := by
    refine ⟨⟨mv.1, mv.2.1 ▸ g0 ▸ a.eleven.1⟩, fun w hw => ?_⟩
    cases hw
    exact ⟨G, _, by rw [mv.2.1, mv.2.2.1]; exact pe, R'.plain, co⟩
  exact ⟨s, c₀, _, out, c, _, R, er0, er, lead, by simp [Desk.Small, Desk.fresh], mv.2.1, mv.2.2.1.trans t0, rfl, co.plan⟩

omit X in
theorem no_publics {r : Run} {y : Party} (R : Runs r y) (h : y.mem.publics = fun _ => .none) (i : Usize) : numbers r.store.publics i = [] := by
  unfold numbers
  rcases hi : r.store.publics.val[i.val]? with _ | d
  · rfl
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hi
  have := R.store.publics.2 i.val lt
  rw [h] at this
  unfold IsPublic at this
  revert this
  cases r.store.publics.val[i.val] <;> simp [IsVec]

theorem round_zero (aes) (A : Real X aes) (Al : Aligns X.toSeedEngine) {k s} {q : name.Request} {G out} {B : batch.Batch} (hk : Either k) (R : RunOk G)
    (nl : G.link = none) (hq : q.body.val.length < 2 ^ 32) (e : Run.start k s q (alloc.vec.Vec.new U8).deref G = .ok (.Ok (B.run, out))) : B.run.plan = G ∧
      ∃ (b : Slice U8) (r : Run), WetReply aes k B b ∧ Run.take B.run k b = .ok (.Ok (), r) ∧ r.done.val = 0 ∧ ¬ Refuses B.layout r := by
  have W := A.words
  have mz := Joined.engine.joins W k s q (alloc.vec.Vec.new U8).deref G hk R hq
  rw [e, spec_ok] at mz
  rcases hs : Batch.start k s q (bytes (alloc.vec.Vec.new U8).deref.val) G with er | ⟨x, m⟩
  · rw [hs] at mz; exact mz.elim
  rw [hs] at mz
  obtain ⟨len, pG, x', tk⟩ := machine_takes aes hs nl
  obtain ⟨-, -, sj, d0⟩ := start_ok hs
  have pub : x'.mem.publics = (fun _ => .none) ∧ x'.done = 0 := by
    have px : x.mem.publics = fun _ => .none := by
      unfold Batch.start at hs
      split at hs
      · cases hs; rfl
      · cases hs
    obtain ⟨⟨a, y⟩, e1, e2⟩ := ends_ok (f := fun a => (a.1, { a.2 with stage := .Ready })) tk
    cases e2
    split at e1
    · unfold Party.joined at e1
      simp only [len, ne_eq, not_true_eq_false, if_false, pG, nl, Option.isSome_none, Bool.false_eq_true] at e1
      cases e1
      exact ⟨px, d0⟩
    · split at e1
      · rename_i c; rw [sj] at c; cases c.2
      · cases e1
  let v : alloc.vec.Vec U8 := .from (unbytes x.kept) (by simp [len]; scalar_tac)
  have ev : bytes v.deref.val = x.kept := by simp [v, alloc.vec.Vec.from_val]
  obtain ⟨⟨a, r'⟩, ea, ma, R'⟩ := spec_imp_exists (Joined.engine.takes W _ aes A.cipher Al B.run x k v.deref _ _ (pG ▸ R) mz.1 hk (ev ▸ tk))
  rcases a with _ | er
  swap
  · exact ma.elim
  have d : r'.done.val = 0 := R'.view.2.2.1.trans pub.2
  have none (l : List batch.Lift) : ¬ OddIn r' l := by
    rintro ⟨_, -, s, -, θ, hθ, -⟩
    rw [no_publics R' pub.1] at hθ
    simp [nats] at hθ
  refine ⟨mz.1.fixed.1.trans pG, v.deref, r', wet_at_join aes k _ _ (mz.1.view.2.1.trans sj) (by rw [mz.1.fixed.1, pG]; exact nl), ea, d, ?_⟩
  rintro (⟨-, c⟩ | ⟨_, -, c⟩ | ⟨_, -, c⟩) <;> exact none _ c

end

theorem entered_holds : Entered := fun aes A Al p => by
  refine ⟨fun h z o ho => ?_, fun h z => ⟨makes_run aes A p h z, ?_⟩⟩
  · obtain ⟨sh, k, fit, hk, on, rfl⟩ := shares_on A.words h
    obtain ⟨S, p', body, a⟩ := asks h o
    obtain ⟨B, G, eo, R, nl, e, s, q, out, hq, st, sb⟩ := started A.words fit hk on a ho
    obtain ⟨pl, tk⟩ := round_zero aes A Al hk R nl hq st
    obtain ⟨s', w⟩ := leading_work aes A fit on z a R e
    refine ⟨sh, k, B, fit, hk, on, rfl, eo, ?_, .start s q _ o _ B out sb, tk, s', S, pl ▸ w⟩
    obtain ⟨P | _, er, t⟩ := spec_imp_exists ((Holder.starts_holds aes A).2.1 none sh k (loosened fit) (.inr ⟨rfl, hk⟩) hk.seeded')
    · exact ⟨P, er⟩
    · exact absurd ⟨((Proof.shares_holds A.words).2.2.1 _ k hk).2 ⟨h.all, on.1⟩, on, h.loosely⟩ t.2
  · obtain ⟨k, -, sv, -⟩ := run_keys h (Array.repeat 64#usize 0#u8)
    obtain ⟨⟨G, l⟩, e⟩ := (takes engine A.words p k.terms sv).1 h
    obtain ⟨r, er, t⟩ := spec_imp_exists ((Keygen.Proof.startsOn_holds A.words).2.2.1 _ k.terms k.«name» _ e)
    exact ⟨_, .new _ _ _ _ (fun _ => h) (t.1 ▸ er), rfl, rfl⟩

end Refine.Frazil.Joined.Witness
