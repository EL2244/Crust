import Refine.Seed.Proof.LockTop.Tables
import Common.Tools.Calls
import Common.Tools.Law

/-! # The games on the code are the model's games, seen through the wrappers -/

namespace Refine.Seed.LockTop.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP Result Refine.Seed Refine.Seed.Proof Rust Classical Common
open _root_.Seed (chance)
open _root_.Seed.Keys (Rho rho pack InRange)
open _root_.Seed.Timelock (Word Kem Ek Draws Held sealMsg verdict answer)
open _root_.Seed.Setup (ManyCall ManyState manyHost nameRow point tail205)
attribute [local irreducible] List.ofFn _root_.Seed.Keys.secret

/-! ## A host seen through a wrapper -/

section
variable {Q Q' α σ τ Ω : Type} {R : Q → Type} {R' : Q' → Type}
theorem via_sim (h : (x : Q) → σ → R x × σ) (h' : (y : Q') → τ → R' y × τ) (g : (x : Q) → Prog Q' R' (R x))
    (Rel : σ → τ → Prop) (e : ∀ x s t, Rel s t → ∃ t', lawWith (fun y t => .pure (h' y t)) (g x) t =
      .pure ((h x s).1, t') ∧ Rel (h x s).2 t') (p : Prog Q R α) (s : σ) (t : τ) (r : Rel s t) :
    (lawWith (fun x s => .pure (h x s)) p s).map Prod.fst =
      (lawWith (fun y t => .pure (h' y t)) (p.via g) t).map Prod.fst := by
  induction p generalizing s t with
  | ret a => simp only [Prog.via, lawWith, PMF.pure_map]
  | draw q k ih => simp only [Prog.via, lawWith, PMF.map_bind, ih _ s t r]
  | ask x k ih =>
    obtain ⟨t', e1, e2⟩ := e x s t r
    simp only [Prog.via, lawWith_bind, lawWith, e1, PMF.pure_bind, ih _ _ t' e2]

theorem chance_sim [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → σ → R x × σ) (h' : Ω → (y : Q') → τ → R' y × τ)
    (g : (x : Q) → Prog Q' R' (R x)) (Rel : Ω → σ → τ → Prop)
    (e : ∀ ω x s t, Rel ω s t → ∃ t', lawWith (fun y t => .pure (h' ω y t)) (g x) t =
      .pure ((h ω x s).1, t') ∧ Rel ω (h ω x s).2 t') (s : σ) (t : τ) (r : ∀ ω, Rel ω s t) (p : Prog Q R α)
    (E : α → Ω → Prop) : chance h s p (fun a ω _ => E a ω) = chance h' t (p.via g) fun a ω _ => E a ω := by
  unfold chance
  congr 3
  funext ω
  have := congrArg (PMF.map (E · ω)) (via_sim (h ω) (h' ω) g (Rel ω) (e ω) p s t (r ω))
  rwa [PMF.map_comp, PMF.map_comp] at this

theorem law_ask (h' : (y : Q') → τ → R' y × τ) (y : Q') (f : R' y → α) (t : τ) :
    lawWith (fun y t => .pure (h' y t)) (f <$> call y) t = .pure (f (h' y t).1, (h' y t).2) := by
  rw [lawWith_map, lawWith_call, PMF.pure_map]
end

/-! ## Sealing and reading under a key that a call returns -/

section
variable [varve_keys.Ext] {L : Locks} {kem : Kem Capsule} (hL : LocksAre L) (hK : KemIs L kem)
include hL hK
theorem ran_seal (run view ω t offset l M up coins) :
    ran (do let k ← codeKey run view ω t offset; codeSeal k l M up coins) = some (if view.val ≤ up.val then none else
      some (sentBytes (sealMsg (tablesOf L run view.val) (kem.encaps (rho ω, t) coins) l (bitsOf M)))) :=
  ran_of (spec_bind (key_is run view ω t offset) fun k ⟨k1, k2, k3, _⟩ =>
    spec_mono (seal_is L kem hL hK k _ l M up coins k3) fun r hr => by rw [hr, k1, k2])
theorem ran_read (run view ω) (y : Fin 2 → _root_.Seed.Keys.Vec) (hy : ∀ t, InRange 2 (y t)) (l) (b : Slice U8) :
    ran (do
      let k ← codeKey run view ω (kem.keyOf (rho ω) y).1.2 0
      codeRead k (wordsAt (List.ofFn (pack (kem.keyOf (rho ω) y).2))) l b) = some (if b.length = 1632 then
      (verdict kem (tablesOf L run view.val) (kem.keyOf (rho ω) y) l (sentOf b.val)).map unbits else none) :=
  ran_of (spec_bind (key_is run view ω _ 0) fun k ⟨k1, k2, k3, _⟩ =>
    spec_mono (read_is hL hK k (rho ω) y hy k3 _ (by
      rw [wordsAt_val _ (by rw [List.length_ofFn]; norm_num), nats_words, List.map_ofFn]; rfl) l b)
      fun r hr => by rw [hr, k1, k2])
theorem ran_release (run view ω) (y : Fin 2 → _root_.Seed.Keys.Vec) (hy : ∀ t, InRange 2 (y t)) (l) (b : Slice U8)
    {tl : ℕ} (ht : tl = 205) (P : (Fin 21 → F) × (Fin tl → F)) :
    ran (do
      let k ← codeKey run view ω (kem.keyOf (rho ω) y).1.2
        (pack (kem.keyOf (rho ω) y).2 - fun i : Fin 205 => if h : i.val < tl then P.2 ⟨i.val, h⟩ else 0)
      codeOpen k (padList P) l b) = some (if b.length = 1632 then
      (verdict kem (tablesOf L run view.val) (kem.keyOf (rho ω) y) l (sentOf b.val)).map unbits else none) := by
  subst ht
  simp only [Fin.is_lt, dif_pos, Fin.eta]
  exact ran_of (spec_bind (key_is run view ω _ _) fun k ⟨k1, k2, k3, k4⟩ =>
    spec_mono (open_is hL hK k (rho ω) y hy k3 P k4 l b) fun r hr => by rw [hr, k1, k2])
end

/-! ## One key -/

section
/-- If the view has a key, the code's record holds the bytes of the challenge that the model holds. -/
def Held1 (kem : Kem Capsule) (d : Draws Label Capsule) (σ : Option (Label × List ℕ)) (h : Held Label) : Prop :=
  ∀ y ∈ _root_.Seed.Keys.secret d.1, σ = h.map fun c => (c.1,
    sentBytes (sealMsg d.2.2.2.2 (kem.encaps (kem.keyOf (rho d.2.1) y).1 d.2.2.1) c.1 (if d.2.2.2.1 then c.2.2 else c.2.1)))
/-- The wrapper gives the code's answer to the call x, and the relation holds after it. -/
def Step1 (base : varve_keys.Ext) (kem : Kem Capsule) (run : Dig) (view : Usize) (d : Draws Label Capsule)
    (σ : Option (Label × List ℕ)) (h : Held Label) (x : OneCall) : Prop :=
  ∃ t', lawWith (fun (u : _root_.Seed.Timelock.Call Label Capsule) h => .pure
      (answer kem d.1 d.2.1 (((_root_.Seed.Timelock.keyOf kem d).map (·.1.2)).getD 0)
        (kem.encaps (((_root_.Seed.Timelock.keyOf kem d).map (·.1)).getD 0) d.2.2.1) d.2.2.2.1 d.2.2.2.2 h u, u.step h))
      (oneWrap view x) h = .pure ((oneHost base kem run view d x σ).1, t') ∧
    Held1 kem d (oneHost base kem run view d x σ).2 t'

variable {base : varve_keys.Ext} {kem : Kem Capsule} {run : Dig} {view : Usize} {a : Fin 8224 → F} {ω : Fin 44 → F}
  {m : Word} {β : Bool} {T : Hashes} {σ : Option (Label × List ℕ)} {h : Held Label}
  (r : Held1 kem (a, ω, m, β, T) σ h) {L' : Locks} (hL' : @LocksAre (oneExt base run view T) L')
  (hK' : @KemIs (oneExt base run view T) L' kem) (eT : tablesOf L' run view.val = T)
include r

theorem one_start : Step1 base kem run view (a, ω, m, β, T) σ h .start := by
  refine ⟨h, (law_ask _ _root_.Seed.Timelock.Call.start _ _).trans (congrArg PMF.pure (Prod.ext (Prod.ext rfl ?_) rfl)), r⟩
  delta oneHost
  simp only [answer, _root_.Seed.Timelock.keyOf]
  cases _root_.Seed.Keys.secret a with
  | none => rfl
  | some y =>
    exact congrArg (fun z => some (ω, z))
      (ran_map (spec_mono (@key_is (oneExt base run view T) run view ω _ 0) fun k hk => hk.2.2.1)).symm

include hL' eT
theorem one_tag (κ l c M) : Step1 base kem run view (a, ω, m, β, T) σ h (.tag κ l c M) := by
  refine ⟨h, (law_ask _ _ _ _).trans ?_, r⟩
  delta oneHost
  simp only [answer, @code_tag (oneExt base run view T) L' hL', eT, _root_.Seed.Timelock.Call.step]

theorem one_mask (κ t) : Step1 base kem run view (a, ω, m, β, T) σ h (.mask κ t) := by
  refine ⟨h, (law_ask _ _ _ _).trans ?_, r⟩
  delta oneHost
  simp only [answer, @code_mask (oneExt base run view T) L' hL' run view.val, eT, _root_.Seed.Timelock.Call.step]

theorem one_reject (u) : Step1 base kem run view (a, ω, m, β, T) σ h (.reject u) := by
  refine ⟨h, (law_ask _ _ _ _).trans ?_, r⟩
  delta oneHost
  simp only [answer, @code_reject (oneExt base run view T) L' hL', eT, _root_.Seed.Timelock.Call.step]

include hK'
theorem one_challenge (l up M₀ M₁) : Step1 base kem run view (a, ω, m, β, T) σ h (.challenge l up M₀ M₁) := by
  unfold Step1 Held1
  unfold Held1 at r
  dsimp only at r
  delta oneHost
  simp only [oneWrap, _root_.Seed.Timelock.keyOf]
  cases hs : _root_.Seed.Keys.secret a with
  | none =>
    split
    · exact ⟨h, rfl, fun _ => nofun⟩
    · exact ⟨_, (law_ask _ _ _ _).trans (by simp [answer, hs]; rfl), fun _ => nofun⟩
  | some y =>
    obtain rfl := r y hs
    cases h with
    | some c =>
      split
      · exact ⟨some c, rfl, fun z hz => by obtain rfl := Option.some.inj hz; rfl⟩
      · exact ⟨some c, (law_ask _ _ _ _).trans (by simp [answer, _root_.Seed.Timelock.Call.step]),
          fun z hz => by obtain rfl := Option.some.inj hz; rfl⟩
    | none =>
      simp only [Option.map_some, Option.map_none, @ran_seal (oneExt base run view T) L' kem hL' hK', eT]
      split
      · exact ⟨none, rfl, fun _ _ => rfl⟩
      · refine ⟨some (l, bitsOf M₀, bitsOf M₁), (law_ask _ _ _ _).trans ?_, fun z hz => ?_⟩
        · simp only [answer, hs, Option.isSome_some, and_self, if_true, Option.map_some, Option.getD_some,
            _root_.Seed.Timelock.Call.step]
          cases β <;> rfl
        · obtain rfl := Option.some.inj hz
          cases β <;> rfl

theorem one_verdict (l b) : Step1 base kem run view (a, ω, m, β, T) σ h (.verdict l b) := by
  unfold Step1 Held1
  unfold Held1 at r
  dsimp only at r
  delta oneHost
  simp only [oneWrap, _root_.Seed.Timelock.keyOf]
  cases hs : _root_.Seed.Keys.secret a with
  | none =>
    split
    · exact ⟨h, (law_ask _ _ _ _).trans (by simp [answer, hs, _root_.Seed.Timelock.Call.step]), fun _ => nofun⟩
    · exact ⟨h, rfl, fun _ => nofun⟩
  | some y =>
    have e := r y hs
    have keep : ∀ z ∈ some y, σ = h.map fun c => (c.1, sentBytes (sealMsg T (kem.encaps (kem.keyOf (rho ω) z).1 m) c.1
        (if β then c.2.2 else c.2.1))) := fun z hz => by obtain rfl := Option.some.inj hz; exact e
    simp only [Option.map_some, @ran_read (oneExt base run view T) L' kem hL' hK' run view ω y
      (_root_.Seed.Keys.packHolds.1 a y hs), eT]
    split
    · rename_i len
      refine ⟨h, (law_ask _ _ _ _).trans ?_, keep⟩
      simp only [answer, hs, Option.map_some, Option.bind_some, Option.getD_some, _root_.Seed.Timelock.Call.step]
      congr 2
      subst e
      cases h with
      | none => simp
      | some c =>
        simp only [Option.mem_def, Option.some.injEq, forall_eq', Option.map_some, Prod.mk.injEq, sent_iff _ len,
          ne_eq, ite_not, eq_comm (a := c.1), eq_comm (b := sentOf b.val)]
        split_ifs <;> rfl
    · exact ⟨h, by rw [ite_self]; rfl, keep⟩
end

theorem one_is : OneIs := fun base L kem hL hK run view α 𝒜 E => by
  refine chance_sim _ _ _ (Held1 kem) (fun d x σ h r => ?_) none none (fun _ _ _ => rfl) 𝒜 E
  obtain ⟨a, ω, m, β, T⟩ := d
  obtain ⟨L', hL', hK', hT⟩ := tables_are base L kem T.2.1 (fun r u => if r = run ∧ u = view.val then some T else none) hL hK
  have eT : tablesOf L' run view.val = T := (hT run view.val).2 T (if_pos ⟨rfl, rfl⟩)
  exact match x with
    | .start => one_start r
    | .challenge l up M₀ M₁ => one_challenge r hL' hK' eT l up M₀ M₁
    | .verdict l b => one_verdict r hL' hK' eT l b
    | .tag κ l c M => one_tag r hL' eT κ l c M
    | .mask κ t => one_mask r hL' eT κ t
    | .reject u => one_reject r hL' eT u

theorem one_hidden : OneHidden := fun base L kem hL hK run view 𝒜 h N h1 h2 => by
  intro ℬ
  rw [one_is base L kem hL hK run view 𝒜 fun b d => b = d.2.2.2.1]
  refine (_root_.Seed.timelock_claim Label Capsule kem).1 ℬ h N (one_mul h ▸ Prog.Calls.via (k := 1) (fun x => ?_) h1)
    (one_mul N ▸ Prog.Calls.via (k := 1) (fun x => ?_) h2) <;>
  cases x <;> first
    | exact (Prog.Calls.call _).map
    | exact Prog.Calls.ite trivial (Prog.Calls.call _).map
    | exact Prog.Calls.ite (Prog.Calls.call _).map trivial

/-! ## Many messages and rows -/

theorem usz_val (v : RowN) : (usz v).val = v.val := by
  show (BitVec.ofNat _ v.val).toNat = _
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (v.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  cases System.Platform.numBits_eq <;> simp [*]

section
variable {S : Type} {st : varve.setup.Setup} {Q : ℕ}
/-- The code's record of challenges holds the bytes of the model's, whose labels name their rows. -/
def Rel (σ : CodeState S st) (τ : (setupOf S st).ManyState Key (Lb S) Capsule) : Prop := τ.game = σ.game ∧
  σ.sent = τ.sent.map (fun e => (e.1, e.2.1.2, sentBytes e.2.2)) ∧ ∀ e ∈ τ.sent, e.2.1.1 = e.1
/-- The wrapper gives the code's answer to the call x, and the relation holds after it. -/
def Step (base : varve_keys.Ext) (kem : Kem Capsule) (run : S → Dig) (β : Bool) (d : Drawn S st Q)
    (g : (setupOf S st).State Key) (sent : List ((S × RowN) × Lb S × _root_.Seed.Timelock.Sent Capsule))
    (x : CodeCall S st) : Prop :=
  ∃ t', lawWith (fun y t => .pure (manyHost kem (keyed st) (fun _ => β) d y t)) (manyWrap x) ⟨g, sent⟩ =
    .pure ((codeHost base kem run β d x ⟨g, sent.map fun e => (e.1, e.2.1.2, sentBytes e.2.2)⟩).1, t') ∧
    Rel (codeHost base kem run β d x ⟨g, sent.map fun e => (e.1, e.2.1.2, sentBytes e.2.2)⟩).2 t'

variable {base : varve_keys.Ext} {kem : Kem Capsule} {run : S → Dig} {β : Bool} {d : Drawn S st Q}
  {g' : (setupOf S st).State Key} {sent' : List ((S × RowN) × Lb S × _root_.Seed.Timelock.Sent Capsule)}
  (r : ∀ e ∈ sent', e.2.1.1 = e.1) {L' : Locks} (hL' : @LocksAre (manyExt base run d) L')
  (hK' : @KemIs (manyExt base run d) L' kem) (eT : ∀ s v, tablesOf L' (run s) (usz v).val = rowTables d s v)
include r

theorem step_game (y) : Step base kem run β d g' sent' (.game y) :=
  ⟨(manyHost kem (keyed st) (fun _ => β) d (.game y) ⟨g', sent'⟩).2, (lawWith_call _ _ _).trans (by cases y <;> rfl),
    by cases y <;> exact ⟨rfl, rfl, r⟩⟩

theorem step_name (s v) : Step base kem run β d g' sent' (.name s v) := by
  unfold Step Rel
  refine ⟨(nameRow (keyed st) s v ⟨g', sent'⟩).2, (lawWith_call _ _ _).trans ?_, ?_⟩ <;>
    simp only [codeHost, manyHost, nameRow] <;> split <;> first | rfl | exact ⟨rfl, rfl, r⟩

theorem step_keys (s v) : Step base kem run β d g' sent' (.keys s v) := by
  unfold Step Rel
  refine ⟨⟨g', sent'⟩, (law_ask _ _ _ _).trans ?_, rfl, rfl, r⟩
  simp only [codeHost, manyHost]
  congr 2
  split
  swap
  · rfl
  cases hD : g'.deal s with
  | none => rfl
  | some D =>
    simp only [Option.map_some, Option.map_map]
    congr 2
    simp only [_root_.Seed.Setup.ManyDraws.key]
    cases _root_.Seed.Keys.secret (d.rows s v).1 with
    | none => rfl
    | some y =>
      simp only [Option.map_some, Function.comp, rowKey, hD, Option.elim_some]
      congr 2
      refine (ran_map (spec_bind (@key_is (manyExt base run d) _ _ _ _ _) fun k ⟨_, _, k3, k4⟩ =>
        spec_mono (Locks.leaf_spec (some k) fun x hx => ?_) fun b hb => ?_)).symm
      · obtain rfl := Option.some.inj hx
        refine ⟨by show k.ek.val.length = _; rw [← Rust.nats_length, k3, ek_length],
          by show k.offset.val.length = _; rw [← Rust.nats_length, k4, List.length_ofFn], fun y hy => ?_⟩
        have : y.val ∈ nats k.offset.val := List.mem_map_of_mem hy
        rw [k4] at this
        obtain ⟨i, e⟩ := List.mem_ofFn.1 this
        have : y.val < 3329 := by rw [← e]; exact ZMod.val_lt _
        omega
      · rw [hb]; dsimp only; rw [k3, k4]

include hL' in
theorem step_mask (hm : (tablesOf L' 0 0).2.1 = d.mask) (κ t) : Step base kem run β d g' sent' (.mask κ t) := by
  refine ⟨⟨g', sent'⟩, (law_ask _ _ _ _).trans ?_, rfl, rfl, r⟩
  simp only [codeHost, manyHost, @code_mask (manyExt base run d) L' hL' 0 0, hm]

include hL' eT
theorem step_tag (s v κ l c M) : Step base kem run β d g' sent' (.tag s v κ l c M) := by
  refine ⟨⟨g', sent'⟩, (law_ask _ _ _ _).trans ?_, rfl, rfl, r⟩
  simp only [codeHost, manyHost, @code_tag (manyExt base run d) L' hL', eT, rowTables]

theorem step_reject (s v u) : Step base kem run β d g' sent' (.reject s v u) := by
  refine ⟨⟨g', sent'⟩, (law_ask _ _ _ _).trans ?_, rfl, rfl, r⟩
  simp only [codeHost, manyHost, @code_reject (manyExt base run d) L' hL', eT, rowTables]

include hK'
theorem step_challenge (s v l up M₀ M₁) : Step base kem run β d g' sent' (.challenge s v l up M₀ M₁) := by
  unfold Step Rel
  simp only [codeHost, manyWrap, List.length_map, rowKey, @ran_seal (manyExt base run d) L' kem hL' hK', eT]
  simp only [usz_val]
  by_cases hup : v.val ≤ up.val
  · refine ⟨⟨g', sent'⟩, ?_, ?_⟩ <;> simp only [hup, if_true] <;> split <;> (try split) <;>
      first | rfl | exact ⟨rfl, rfl, r⟩ | exact ⟨rfl, List.append_nil _, r⟩
  · simp only [hup, if_false]
    refine ⟨(manyHost kem (keyed st) (fun _ => β) d (.challenge s v ((s, v), l) (bitsOf M₀) (bitsOf M₁)) ⟨g', sent'⟩).2,
      (law_ask _ _ _ _).trans ?_, ?_⟩
    all_goals simp only [manyHost]
    all_goals split
    all_goals try first | rfl | exact ⟨rfl, rfl, r⟩
    all_goals simp only [_root_.Seed.Setup.ManyDraws.key]
    all_goals cases _root_.Seed.Keys.secret (d.rows s v).1
    all_goals try first | rfl | exact ⟨rfl, rfl, r⟩
    · cases β <;> rfl
    · refine ⟨rfl, by simp only [Option.map_some, List.map_append]; cases β <;> rfl, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact r e he
      · obtain rfl := List.mem_singleton.1 he; rfl

theorem step_verdict (s v l b) : Step base kem run β d g' sent' (.verdict s v l b) := by
  have out : (codeHost base kem run β d (.verdict s v l b) ⟨g', sent'.map fun e => (e.1, e.2.1.2, sentBytes e.2.2)⟩).1 =
      some (if b.length = 1632 then ((manyHost kem (keyed st) (fun _ => β) d (.verdict s v ((s, v), l) (sentOf b.val))
        ⟨g', sent'⟩).1).map unbits else none) := by
    simp only [codeHost, manyHost, _root_.Seed.Setup.ManyDraws.key]
    cases hD : g'.deal s with
    | none => simp
    | some D =>
      cases hs : _root_.Seed.Keys.secret (d.rows s v).1 with
      | none => simp
      | some y =>
        simp only [Option.map_some, Option.bind_some, rowKey, hD, Option.elim_some]
        by_cases hk : keyed st v
        swap
        · simp [hk]
        have run' := @ran_release (manyExt base run d) L' kem hL' hK' (run s) (usz v) (d.rows s v).2 y
          (_root_.Seed.Keys.packHolds.1 _ y hs) l b ((setupOf S st).t v)
          (by show padLen st.plan v.val - 21 = 205; rw [padLen, if_pos (show (rankOf st.plan v.val).isSome = true from hk)]) (point d.game s D v 0)
        rw [eT] at run'
        by_cases len : b.length = 1632
        · have mem : ((s, v), l, nats b.val) ∈ sent'.map (fun e => (e.1, e.2.1.2, sentBytes e.2.2)) ↔
              ((s, v), ((s, v), l), sentOf b.val) ∈ sent' := by
            refine ⟨fun h => ?_, fun h => List.mem_map.2 ⟨_, h, by rw [sent_of _ len]⟩⟩
            obtain ⟨⟨e1, ⟨e2, e3⟩, e4⟩, he, h⟩ := List.mem_map.1 h
            obtain rfl : e2 = e1 := r _ he
            simp only [Prod.mk.injEq, sent_iff _ len] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact he
          simp only [hk, mem, len, if_true, true_and, ne_eq, reduceCtorEq, not_false_eq_true] at run' ⊢
          split
          · exact run'
          · rfl
        · simp only [len, if_false] at run' ⊢
          split
          · exact run'
          · rfl
  refine ⟨⟨g', sent'⟩, ?_, rfl, rfl, r⟩
  rw [out]
  simp only [manyWrap]
  split
  · exact law_ask _ _ _ _
  · rfl
end

theorem many_tables {base : varve_keys.Ext} {L kem} (hL : @LocksAre base L) (hK : @KemIs base L kem) {S : Type}
    {run : S → Dig} (inj : Function.Injective run) {st : varve.setup.Setup} {Q : ℕ} (d : Drawn S st Q) :
    ∃ L', @LocksAre (manyExt base run d) L' ∧ @KemIs (manyExt base run d) L' kem ∧ (tablesOf L' 0 0).2.1 = d.mask ∧
      ∀ s v, tablesOf L' (run s) (usz v).val = rowTables d s v := by
  obtain ⟨L', hL', hK', hT⟩ := tables_are base L kem d.mask (fun r u =>
    if h : (∃ s, run s = r) ∧ u < 2 ^ 32 then some (rowTables d h.1.choose (r32 u)) else none) hL hK
  have eT : ∀ s v, tablesOf L' (run s) (usz v).val = rowTables d s v := fun s v => by
    have h : (∃ s', run s' = run s) ∧ (usz v).val < 2 ^ 32 := ⟨⟨s, rfl⟩, (usz_val v).trans_lt v.isLt⟩
    refine ((hT _ _).2 _ (dif_pos h)).trans ?_
    rw [inj h.1.choose_spec, show r32 (usz v).val = v from Fin.ext (by rw [usz_val]; exact Nat.mod_eq_of_lt v.isLt)]
    rfl
  exact ⟨L', hL', hK', (hT 0 0).1, eT⟩

theorem many_is : ManyIs := fun base L kem hL hK S _ run inj st Q α 𝒜 E => by
  refine chance_sim _ _ _ (fun _ => Rel) (fun z x σ τ r => ?_) {} {} (fun _ => ⟨rfl, rfl, nofun⟩) 𝒜 E
  obtain ⟨d, β⟩ := z
  obtain ⟨g, sent⟩ := σ
  obtain ⟨g', sent'⟩ := τ
  obtain ⟨e1, e2, r⟩ := r
  dsimp only at e1 e2 r
  subst e1 e2
  obtain ⟨L', hL', hK', hm, eT⟩ := many_tables hL hK inj d
  cases x with
  | game y => exact step_game r y
  | «name» s v => exact step_name r s v
  | keys s v => exact step_keys r s v
  | challenge s v l up M₀ M₁ => exact step_challenge r hL' hK' eT s v l up M₀ M₁
  | verdict s v l b => exact step_verdict r hL' hK' eT s v l b
  | tag s v κ l c M => exact step_tag r hL' eT s v κ l c M
  | mask κ t => exact step_mask r hL' hm κ t
  | reject s v u => exact step_reject r hL' eT s v u

theorem many_hidden : ManyHidden := fun base L kem hL hK S _ run inj st hst Q R _ _ hR 𝒜 n h r h1 h2 h3 => by
  intro ℬ
  rw [many_is base L kem hL hK S run inj st Q 𝒜 fun b z => b = z.2]
  have B := _root_.Seed.lock_many_end_to_end (K := Key) (Y := Key) (Lb := Lb S) (setupOf S st) kem (keyed st) Q st.n.val R _
    (ok_at S st hst) (fun v hv => by show 205 ≤ padLen st.plan v.val - 21; rw [padLen, if_pos (show (rankOf st.plan v.val).isSome = true from hv)]) hR (𝒜.via manyWrap) n h r
    (one_mul n ▸ Prog.Calls.via (k := 1) (fun x => ?_) h1) (one_mul h ▸ Prog.Calls.via (k := 1) (fun x => ?_) h2)
    (one_mul r ▸ Prog.Calls.via (k := 1) (fun x => ?_) h3)
  · have c : (Fintype.card Key : ℝ) = 2 ^ 256 := by
      simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
    rw [c] at B
    exact B
  all_goals
    rcases x with y | _ | _ | _ | _ | _ | _ | _ <;> (try cases y) <;> first
      | exact Prog.Calls.call _
      | exact (Prog.Calls.call _).map
      | exact Prog.Calls.ite trivial (Prog.Calls.call _).map
      | exact Prog.Calls.ite (Prog.Calls.call _).map trivial

theorem claim : Claim :=
  ⟨fun {_} => ⟨key_is, seal_is, code_opens⟩, tables_are, kem_exists, one_is, one_hidden, many_is, many_hidden, small⟩

end Refine.Seed.LockTop.Proof
