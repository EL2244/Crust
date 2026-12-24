import GyreHelped.Engine.Witness.RunTape
import GyreHelped.Engine.Witness.RunKeyPlan
import GyreHelped.Engine.Proof.OneKey
import GyreHelped.Engine.Proof.Basic
/-! # One path of key generation

With no corrupt party, some moves take all helpers through a key generation on true inputs: each deals, takes what the others sent,
opens and echoes, and the run counts and ends with each helper keeping its point of `s₁`, the seed `ρ` and `t = A s₁ + s₂`,
for any draw of a short key and a seed (`key_run`, `keys_made`). The table has zero keys and blinds, and streams from which
batch 1's first take gives the tape of that draw (`KeyTable`). -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial
open Gyre.Circuit (KeyDraw)

variable {p : Setup} {L : Layer.LockField}
variable {O : Fix p L} {H : Bytes → Out} {E : Rho → Mat} {sl : Key.Slots L} {ω : Table p L}

/-- The streams among helpers of take `k` of a dealing. -/
abbrev among (ω : Table p L) (r : Run p) (d : Dealing p) (k : ℕ) : Deal.Streams p.M := fun a b => ω.streams r d k (.inl a) (.inl b)

/-- The table for run `r`'s key generation: zero keys, blinds and streams, but for the take of batch 1's tape, from which each
helper extracts the lane values `τ`. -/
structure KeyTable (ω : Table p L) (r : Run p) (τ : Key.Tape) : Prop where
  key : ∀ i, ω.key r i = 0
  blind : ∀ a, ω.blind r a = 0
  zero : ∀ k ≠ 1, ∀ a b, ω.streams r (.inr ()) k a b = 0
  one : ∀ j, ∀ x < Key.tapeLen, Deal.tape (Key.geo p.M p.h) (among ω r (.inr ()) 1)
    (fun i => Deal.sent (Key.geo p.M p.h) ⟨Key.tapeLen, Key.showLen⟩ (among ω r (.inr ()) 1) i j) j x = pubAt j (Key.clear τ x)

/-- What the coordinator delivers at the take of the forms: what each party sent. -/
def relayForms (sl : Key.Slots L) (ω : Table p L) (r : Run p) (j : Fin p.M) (a : Role p) : List Fq :=
  if p.settingA = true ∧ a.isRight then [] else
  Deal.formSent p.levels (formSeedsOf a) a.helper (dealtCount sl a) (dealtValues sl ω r a)
    (fun b => ω.streams r (.inr ()) 0 a (.inl b)) j

variable {r : Run p} {τ : Key.Tape}

theorem KeyTable.values (hω : KeyTable ω r τ) (a : Role p) : dealtValues sl ω r a = 0 := by
  have e : keyValues sl (0 : Fin L.ℓ → L.F) = 0 := by
    funext u; unfold keyValues Key.flat; split_ifs <;> simp [Key.Slots.coords]
  funext c
  cases a with
  | inr i => simp [dealtValues, hω.key, e]
  | inl a => simp [dealtValues, hω.key, hω.blind, e]

theorem relayForms_zero (hω : KeyTable ω r τ) (j : Fin p.M) (a : Role p) : ∀ y ∈ relayForms sl ω r j a, y = 0 := by
  unfold relayForms
  split_ifs
  · simp
  · rw [hω.values, show (fun b => ω.streams r (.inr ()) 0 a (.inl b)) = 0 from _root_.funext fun b => hω.zero 0 (by simp) _ _]
    exact formSent_zero _ _ _ _ _

/-- What was delivered: batch 1's tape as sent, and zeros at every other take. -/
def KeyGot (ω : Table p L) (r : Run p) (j : Fin p.M) (gs : List (Role p → List Fq)) : Prop :=
  2 ≤ gs.length ∧ (∀ i, (gs.getD 1 fun _ => []) (.inl i) =
    Deal.sent (Key.geo p.M p.h) ⟨Key.tapeLen, Key.showLen⟩ (among ω r (.inr ()) 1) i j) ∧
  ∀ k ≠ 1, ∀ a, ∀ y ∈ (gs.getD k fun _ => []) a, y = 0

variable (E sl) in
/-- Key generation in the clear on the tape `τ`, with zero keys and blinds. -/
def keyLanes (p : Setup) (τ : Key.Tape) : Plan 1 (Fin 1 → Fq) (Key.Held (Fin 1 → Fq) p.N L.ℓ sl.d) :=
  .deal 0 0 (Key.plan sl p.N p.M p.h p.levels E LinearMap.id (zeroForms _ p.N p.M L.ℓ sl.d) (Key.clear τ) 0 0 0)

/-- A helper's process of key generation, before it has done anything. -/
abbrev keyBase (r : Run p) (j : Fin p.M) : Proc p 1 := Proc.start (.inl j) r 0 (fun _ => 0, 0)

theorem keyAt_good (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hω : KeyTable ω r τ) {j : Fin p.M} {R : Rec p 1} (hR : KeyGot ω r j R.gs)
    {W : List (Input 1)} (hW : 2 ≤ takesIn W) :
    (withRec (keyBase r j) R).keyAt E sl ω W = ((keyLanes E sl p τ).run W).map (pubAt j) (Key.Held.map (pubAt j)) := by
  set x := withRec (keyBase r j) R
  have hz (k : ℕ) (hk : k ≠ 1) : (x.held ω (.inr ()) W k).1 = 0 := held_zero hC ω x _ W k (hω.zero k hk) (hR.2.2 k hk)
  have hf : x.forms sl ω W = zeroForms _ p.N p.M L.ℓ sl.d := by
    have e (a : Role p) (c : ℕ) (f : Deal.Form) : Deal.formTaken p.levels (formSeedsOf a) a.helper (dealtValues sl ω x.run a)
        (fun b' => x.stream ω (.inr ()) 0 a (.inl b')) j ((x.got.getD 0 fun _ => []) a) c f = 0 := by
      rw [show dealtValues sl ω x.run a = 0 from hω.values a, show (fun b' => x.stream ω (.inr ()) 0 a (.inl b')) = 0 from
        _root_.funext fun b => (stream_honest hC ω x _ 0 _ _).trans (hω.zero 0 (by simp) _ _)]
      exact formTaken_zero _ _ _ _ (hR.2.2 0 (by simp) a) c f
    unfold Proc.forms
    simp only [show x.party = .inl j from rfl, if_pos (show 0 < takesIn W by omega), e]
    rfl
  have h1 : ∀ u < Key.tapeLen, (x.held ω (.inr ()) W 1).1 u = (pubAt j ∘ Key.clear τ) u := by
    intro u hu
    unfold Proc.held
    simp only [show x.party = .inl j from rfl, if_pos (show 1 < takesIn W by omega)]
    rw [show x.streams ω (.inr ()) 1 = among ω r (.inr ()) 1 from
      _root_.funext fun a => _root_.funext fun b => stream_honest hC ω x _ 1 _ _]
    rw [show (fun i => (x.got.getD 1 fun _ => []) (.inl i)) = _ from _root_.funext hR.2.1]
    exact hω.one j u hu
  have hplan : x.keyPlan E sl ω W = (keyLanes E sl p τ).map (pubAt j) (Key.Held.map (pubAt j)) := by
    unfold Proc.keyPlan keyLanes
    simp only [show x.party = .inl j from rfl, hf, hz 2 (by simp), hz 3 (by simp), hz 4 (by simp), Plan.map]
    rw [Key.plan_natural Check.natural, LinearMap.comp_id]
    have z : (pubAt j : (Fin 1 → Fq) → Fq) ∘ (0 : ℕ → Fin 1 → Fq) = 0 := _root_.funext fun _ => map_zero _
    have zf : (zeroForms (Fin 1 → Fq) p.N p.M L.ℓ sl.d).map (pubAt j) = zeroForms _ p.N p.M L.ℓ sl.d := by
      simp only [zeroForms, Key.Forms.map, Pi.zero_apply, map_zero]; rfl
    rw [z, zf]
    unfold Key.plan
    rw [Key.counts.2.1 _ _ _ h1, batch_congr (Key.geo p.M p.h) _ _ _ _ _ h1]
  unfold Proc.keyAt
  rw [hplan, Plan.run_map]

theorem takesIn_next {κ : ℕ} (V : List (Input κ)) (e : Input κ) : takesIn V ≤ takesIn (V ++ [e]) := by
  simp [takesIn]

theorem KeyGot.relay (hω : KeyTable ω r τ) {j : Fin p.M} {R : Rec p 1} (h : KeyGot ω r j R.gs) :
    KeyGot ω r j (R.gs ++ [relay ω r (.inr ()) j R]) := by
  have h2 := h.1
  refine ⟨by simp; omega, fun i => by rw [List.getD_append _ _ _ _ (by omega)]; exact h.2.1 i, fun k hk a => ?_⟩
  by_cases hlt : k < R.gs.length
  · rw [List.getD_append _ _ _ _ hlt]; exact h.2.2 k hk a
  rw [List.getD_append_right _ _ _ _ (by omega)]
  by_cases e : k - R.gs.length = 0
  · rw [e]
    cases a with
    | inr i => simp [Witness.relay]
    | inl i =>
      show ∀ y ∈ Deal.sent ⟨p.M, p.h, 1⟩ (R.cs.getD R.gs.length ⟨0, 0⟩) (among ω r (.inr ()) R.gs.length) i j, y = 0
      rw [show among ω r (.inr ()) R.gs.length = 0 from
        _root_.funext fun a => _root_.funext fun b => hω.zero _ (by omega) _ _]
      exact sent_zero ⟨p.M, p.h, 1⟩ _ i j
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

theorem keyAt_start {x : Proc p 1} {j : Fin p.M} (hx : x.party = .inl j) :
    (∃ k, x.keyAt E sl ω [.dealt, .taken] = .deal Key.tapeLen Key.showLen k) ∧
      ∃ k, x.keyAt E sl ω [.dealt, .taken, .dealt] = .take k := by
  have cap : ¬ 2 ^ 24 < Key.tapeLen + Key.showLen := by norm_num [Key.tapeLen, Key.showLen]
  unfold Proc.keyAt Proc.keyPlan
  simp only [hx]
  unfold Key.plan batch
  simp only [if_neg cap]
  exact ⟨⟨_, rfl⟩, _, rfl⟩

/-- Every pass of the plan comes right after an echo. -/
inductive EchoEnd {κ : ℕ} {S α : Type} : Plan κ S α → Prop
  | stop : EchoEnd .stop
  | last (a : α) : EchoEnd (.echo (.pass a))
  | step {c : Plan κ S α} : (∀ a, c ≠ .pass a) → (∀ e, EchoEnd (c.after e)) → EchoEnd c

theorem EchoEnd.ne_pass {κ : ℕ} {S α : Type} {c : Plan κ S α} (h : EchoEnd c) (a : α) : c ≠ .pass a := by
  cases h with
  | stop => simp
  | last => simp
  | step h _ => exact h a

theorem EchoEnd.run {κ : ℕ} {S α : Type} {c : Plan κ S α} (h : EchoEnd c) {X : List (Input κ)} {a : α} (hX : c.run X = .pass a) :
    ∃ W, X = W ++ [.echoed] ∧ c.run W = .echo (.pass a) := by
  induction h generalizing X with
  | stop => simp at hX
  | last b =>
    rcases X with _ | ⟨e, X⟩
    · cases hX
    · cases e <;> simp only [Plan.run_cons, Plan.after, Plan.run_stop, reduceCtorEq] at hX
      obtain ⟨rfl, rfl⟩ := Plan.run_pass_eq hX
      exact ⟨[], rfl, rfl⟩
  | step h _ ih =>
    rcases X with _ | ⟨e, X⟩
    · exact (h a hX).elim
    · obtain ⟨W, rfl, hW⟩ := ih e hX
      exact ⟨e :: W, rfl, hW⟩

theorem EchoEnd.bind {κ : ℕ} {S α β : Type} {k : α → Plan κ S β} (hk : ∀ a, EchoEnd (k a)) (c : Plan κ S α) :
    EchoEnd (c.bind k) := by
  induction c with
  | pass a => exact hk a
  | stop => exact .stop
  | deal _ _ _ ih => exact .step (by simp [Plan.bind]) fun e => by cases e <;> first | exact ih | exact .stop
  | echo _ ih => exact .step (by simp [Plan.bind]) fun e => by cases e <;> first | exact ih | exact .stop
  | take _ ih => exact .step (by simp [Plan.bind]) fun e => by cases e <;> first | exact ih | exact .stop
  | coin _ _ ih => exact .step (by simp [Plan.bind]) fun e => by cases e <;> first | exact ih _ | exact .stop
  | «show» _ _ ih =>
    exact .step (by simp [Plan.bind]) fun e => by
      cases e <;> simp only [Plan.bind, Plan.after] <;> first | exact .stop | (split_ifs; exacts [ih _, .stop])
  | list _ _ ih =>
    exact .step (by simp [Plan.bind]) fun e => by
      cases e <;> simp only [Plan.bind, Plan.after] <;> first | exact .stop | (split_ifs; exacts [ih _, .stop])
  | sealed _ _ ih =>
    exact .step (by simp [Plan.bind]) fun e => by
      cases e <;> simp only [Plan.bind, Plan.after] <;> first | exact .stop | (split_ifs; exacts [ih _, .stop])

section EchoEnd
variable {κ : ℕ} {S α : Type}
theorem EchoEnd.deal {r n : ℕ} {k : Plan κ S α} (h : EchoEnd k) : EchoEnd (.deal r n k) :=
  EchoEnd.bind (k := fun _ : Unit => k) (fun _ => h) (.deal r n (.pass ()))
theorem EchoEnd.take {k : Plan κ S α} (h : EchoEnd k) : EchoEnd (.take k) :=
  EchoEnd.bind (k := fun _ : Unit => k) (fun _ => h) (.take (.pass ()))
theorem EchoEnd.echo {k : Plan κ S α} (h : EchoEnd k) : EchoEnd (.echo k) :=
  EchoEnd.bind (k := fun _ : Unit => k) (fun _ => h) (.echo (.pass ()))
theorem EchoEnd.list {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, EchoEnd (k ps)) : EchoEnd (.list v k) :=
  EchoEnd.bind h (.list v .pass)
theorem EchoEnd.sealed {v : List (S × ℕ)} {k : List Fq[X] → Plan κ S α} (h : ∀ ps, EchoEnd (k ps)) : EchoEnd (.sealed v k) :=
  EchoEnd.bind h (.sealed v .pass)
theorem EchoEnd.coin {t : Tag} {k : Ext Fq → Plan κ S α} (h : ∀ r, EchoEnd (k r)) : EchoEnd (.coin t k) :=
  EchoEnd.bind h (.coin t .pass)
end EchoEnd

theorem keyLanes_echoEnd : EchoEnd (keyLanes E sl p τ) := by
  unfold keyLanes Key.plan
  refine .deal (.take (EchoEnd.bind (fun o => ?_) _))
  cases o with
  | none => exact .stop
  | some o =>
    unfold Key.rest Key.formPlan
    refine .list fun _ => .coin fun δ => .echo (.list fun ps => ?_)
    split_ifs
    · refine .sealed fun pr => ?_
      split_ifs
      · exact .sealed fun pt => EchoEnd.bind (fun x => .last _) _
      · exact .stop
    · exact .stop

/-- **All helpers end key generation.** From new processes, some moves take every helper to the pass of its key generation, with
what key generation keeps in the clear read at its point, and the run counts. -/
theorem key_run (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hO : ∀ z, O (.coin z) = offNode) (hω : KeyTable ω r τ)
    {o : Key.Held (Fin 1 → Fq) p.N L.ℓ sl.d} (hτ : Ends offNode (keyLanes E sl p τ) o) {idx : Fin p.M → ℕ} (hi : Injective idx)
    {s : State p L} (hs : ∀ j, s.keys[idx j]? = some (keyBase r j)) :
    ∃ s' W, (keyPlaces E sl ω idx r).On O H E sl ω s s' ∧ r ∈ s'.born ∧ ∀ j, ∃ x, s'.keys[idx j]? = some x ∧
      x.party = .inl j ∧ x.run = r ∧ firstPass (x.keyAt E sl ω) x.view = some (o.map (pubAt j)) ∧
      x.keyAt E sl ω W = .echo (.pass (o.map (pubAt j))) ∧ (p.settingA = false → ∀ i, (j, .toHolder r W i) ∈ s'.said) := by
  have hF := keyFam (H := H) (E := E) (sl := sl) (ω := ω) hO hi r
  have hM : 1 ≤ p.M := by have := hp.1.2.2.1; omega
  let R₀ : Rec p 1 := ⟨[], [], [], [], []⟩
  let R₁ (j : Fin p.M) : Rec p 1 := (R₀.dealt 0 0).taken (relayForms sl ω r j)
  let R₂ (j : Fin p.M) : Rec p 1 := (R₁ j).dealt Key.tapeLen Key.showLen
  let R₃ (j : Fin p.M) : Rec p 1 := (R₂ j).taken (relay ω r (.inr ()) j (R₂ j))
  have cap : ¬ 2 ^ 24 < Key.tapeLen + Key.showLen := by norm_num [Key.tapeLen, Key.showLen]
  obtain ⟨s₁, a₁, b₁⟩ := hF.all' (R := fun _ => R₀) (R' := fun _ => R₀.dealt 0 0) hs fun j s₁ _ h => hF.deal s₁ j _ 0 0 _ h rfl
  obtain ⟨s₂, a₂, b₂⟩ := hF.all' (R' := R₁) b₁ fun j s₁ _ h => hF.take s₁ j _ _ _ h rfl
  obtain ⟨s₃, a₃, b₃⟩ := hF.all' (R' := R₂) b₂ fun j s₁ _ h =>
    let ⟨_, e⟩ := (keyAt_start (E := E) (sl := sl) (ω := ω) (x := withRec (keyBase r j) (R₁ j)) rfl).1
    hF.deal s₁ j _ _ _ _ h e
  obtain ⟨s₄, a₄, b₄⟩ := hF.all' (R' := R₃) b₃ fun j s₁ _ h =>
    let ⟨_, e⟩ := (keyAt_start (E := E) (sl := sl) (ω := ω) (x := withRec (keyBase r j) (R₂ j)) rfl).2
    hF.take s₁ j _ _ _ h e
  have g₃ (j : Fin p.M) : KeyGot ω r j (R₃ j).gs := by
    refine ⟨le_rfl, fun i => rfl, fun k hk a => ?_⟩
    match k, hk with
    | 0, _ => exact relayForms_zero hω j a
    | k + 2, _ => simp [R₃, R₂, R₁, R₀, Rec.taken, Rec.dealt]
  -- the honest path from there
  have hE : Ends offNode ((keyLanes E sl p τ).run [.dealt, .taken, .dealt, .taken]) o := by
    unfold keyLanes Key.plan batch at hτ ⊢
    rw [if_neg cap] at hτ ⊢
    cases hτ with | deal h =>
    cases h with | take h =>
    cases h with | deal h =>
    cases h with | take h =>
    exact h
  obtain ⟨U, s', R', a₅, hpass, b₅, hB, hL⟩ := hF.drive hp ⟨le_rfl, hM⟩ (keyLanes E sl p τ) (fun j => Key.Held.map (pubAt j))
    (fun j R => KeyGot ω r j R.gs ∧ 2 ≤ takesIn R.V) (fun j R => relay ω r (.inr ()) j R)
    (fun j R h => keyAt_good hC hω h.1 h.2) (fun j R e h _ => ⟨h.1, h.2.trans (takesIn_next _ _)⟩)
    (fun j R _ _ h => ⟨h.1, h.2.trans (takesIn_next _ _)⟩) (fun j R h => ⟨h.1.relay hω, h.2.trans (takesIn_next _ _)⟩)
    hE _ s₄ R₃ rfl fun j => ⟨b₄ j, ⟨g₃ j, le_rfl⟩, rfl⟩
  have hat (j : Fin p.M) : (withRec (keyBase r j) (R' j)).keyAt E sl ω (R' j).V = .pass (o.map (pubAt j)) := by
    rw [keyAt_good hC hω (b₅ j).2.1.1 (b₅ j).2.1.2, (b₅ j).2.2, hpass]; rfl
  obtain ⟨W, hW, hWe⟩ := keyLanes_echoEnd.run hpass
  have hVW : [.dealt, .taken, .dealt, .taken] <+: W := by
    rcases List.eq_nil_or_concat U with rfl | ⟨U', e, rfl⟩
    · have := congrArg List.getLast? hW
      simp at this
    · rw [List.concat_eq_append, ← List.append_assoc] at hW
      exact ⟨U', (List.append_inj' hW rfl).1⟩
  have hW2 : 2 ≤ takesIn W := le_trans (le_refl 2) (takesIn_mono hVW)
  refine ⟨s', W, hF.on_trans a₁ (hF.on_trans a₂ (hF.on_trans a₃ (hF.on_trans a₄ a₅))), hB ?_,
    fun j => ⟨withRec (keyBase r j) (R' j), (b₅ j).1, rfl, rfl, ?_, by rw [keyAt_good hC hω (b₅ j).2.1.1 hW2, hWe]; rfl,
      hL W hW hVW j⟩⟩
  · let j : Fin p.M := ⟨0, hM⟩
    obtain ⟨W₁, U', o₁, hV, -, hr⟩ := OneKey.keyAt_split (y := withRec (keyBase r j) (R' j)) rfl (hat j) (.inr ⟨_, .inr rfl⟩)
    obtain ⟨c, δ, f, pr, pt, U'', hU, -⟩ := OneKey.rest_final (Or.inr hr)
    have hm : Input.sealed pr ∈ (R' j).V := by rw [hV, hU]; simp
    rw [(b₅ j).2.2] at hm
    exact ⟨pr, by simpa using hm⟩
  · refine OneKey.findSome_unique (fun W hW b hb => ?_) ⟨(R' j).V, by simp [withRec], by beta_reduce; rw [hat j]⟩
    have hb' : (withRec (keyBase r j) (R' j)).keyAt E sl ω W = .pass b := by
      split at hb
      · rename_i e; rw [e, Option.some.inj hb]
      · cases hb
    obtain ⟨W₁, U', o₁, hV, h1, -⟩ := OneKey.keyAt_split (y := withRec (keyBase r j) (R' j)) rfl hb' (.inr ⟨_, .inr rfl⟩)
    have h2 : 2 ≤ takesIn W := by
      have := OneKey.keyBatch1_takes h1
      rw [hV]; simp only [takesIn, List.filter_cons, List.filter_append] at this ⊢; simp; omega
    rw [keyAt_good hC hω (b₅ j).2.1.1 h2] at hb'
    obtain ⟨b₀, hb₀, rfl⟩ := Plan.map_eq_pass hb'
    obtain ⟨T, hT⟩ := (List.mem_inits _ _).1 hW
    have hT' : W ++ T = [.dealt, .taken, .dealt, .taken] ++ U := hT.trans (b₅ j).2.2
    rw [← hT', Plan.run_append, hb₀] at hpass
    rw [(Plan.run_pass_eq hpass).2]

/-- New processes of key generation for honest parties, in order. -/
theorem keys_start (hC : p.Ch = ∅ ∧ p.Cs = ∅) (r : Run p) {s : State p L} (hs : s.keys = []) (l : List (Role p)) (hl : l.Nodup)
    (hA : p.settingA = true → ∀ a ∈ l, a.isLeft) (hn : l.length ≤ p.procs) :
    Leads O H E sl ω s { s with keys := l.map fun a => Proc.start a r 0 (fun _ => 0, 0) } := by
  induction l using List.reverseRecOn with
  | nil => rw [List.map_nil, ← hs]; exact .refl s
  | append_singleton l a ih =>
    rw [List.nodup_append] at hl
    refine (ih hl.1 (fun h b hb => hA h b (by simp [hb])) (by simp at hn; omega)).trans
      (.one (.keygen a r) (r := some l.length) ?_)
    have h1 : ¬ a.Bad := by cases a <;> simp [Role.Bad, hC.1, hC.2]
    have h2 : (State.keyProc { s with keys := l.map fun a => Proc.start a r 0 (fun _ => 0, 0) } a r).isNone := by
      simp only [State.keyProc, Option.isNone_iff_eq_none, List.find?_eq_none, List.mem_map]
      rintro _ ⟨b, hb, rfl⟩
      have : b ≠ a := hl.2.2 b hb a (by simp)
      simp [Proc.start, this]
    have h3 : l.length < p.procs := by simp at hn; omega
    simp only [answer, answerWith, h1, h2, List.length_map, h3, not_false_eq_true, and_true, true_and]
    rw [if_pos fun h => hA h a (by simp), List.map_append]
    rfl

/-- A table for run `r`'s key generation, whatever it holds for the signing batches. -/
theorem exists_keyTable (hp : p.Ok) (τ : Key.Tape) : ∃ st : Deal.Streams p.M, ∀ (St : Run p → Dealing p → ℕ → Deal.Streams p.M) r,
    (∀ k, St r (.inr ()) k = if k = 1 then st else 0) → KeyTable (tableOf (L := L) St) r τ := by
  have hg : (Key.geo p.M p.h).Ok := by
    obtain ⟨h1, h2, h3, h4⟩ := hp.1
    refine ⟨le_rfl, by simp, ?_, h4⟩
    unfold Geometry.D₀ at *; simp only; omega
  obtain ⟨st, h1, h2⟩ := exists_streams hg ⟨Key.tapeLen, Key.showLen⟩ (by norm_num [Key.tapeLen, Key.showLen]) (Key.clear τ)
  refine ⟨st, fun St r hS => ⟨fun _ => rfl, fun _ => rfl, fun k hk => tableOf_zero St r _ (by rw [hS, if_neg hk]), ?_⟩⟩
  have e : among (tableOf (L := L) St) r (.inr ()) 1 = st :=
    (tableOf_streams hp St r _ (by norm_num) (by rw [hS, if_pos rfl]; exact h1)).trans (by rw [hS, if_pos rfl])
  rw [e]
  exact h2

/-- Steps for each member of a finite type, each of which may be taken while its aim is not yet met, can all be taken. -/
theorem leads_all {ι : Type} [Fintype ι] (I : State p L → Prop) (Q : ι → State p L → Prop)
    (step : ∀ i s, I s → ¬ Q i s → ∃ s', Leads O H E sl ω s s' ∧ I s' ∧ Q i s' ∧ ∀ i', Q i' s → Q i' s')
    {s : State p L} (hs : I s) : ∃ s', Leads O H E sl ω s s' ∧ I s' ∧ ∀ i, Q i s' := by
  have key : ∀ S : Finset ι, ∃ s', Leads O H E sl ω s s' ∧ I s' ∧ ∀ i ∈ S, Q i s' := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨s, .refl s, hs, by simp⟩
    | insert a S _ ih =>
      obtain ⟨s₁, h1, h2, h3⟩ := ih
      by_cases ha : Q a s₁
      · exact ⟨s₁, h1, h2, fun i hi => (mem_insert.1 hi).elim (fun e => e ▸ ha) (h3 i)⟩
      · obtain ⟨s₂, h4, h5, h6, h7⟩ := step a s₁ h2 ha
        exact ⟨s₂, h1.trans h4, h5, fun i hi => (mem_insert.1 hi).elim (fun e => e ▸ h6) fun hi => h7 i (h3 i hi)⟩
  obtain ⟨s', h1, h2, h3⟩ := key univ
  exact ⟨s', h1, h2, fun i => h3 i (mem_univ i)⟩

theorem pubAt_one (j : Fin p.M) (u : Fin 1 → Fq) : pubAt j u = u 0 := by
  simp [pubAt, At, evalAt, lanePoly, laneBasis]

theorem heldValues_kept (k : KeyDraw) (j : Fin p.M) : heldValues ((keptLane sl p.N E k).map (pubAt j)) =
    fun v => if h : v < 5 * 256 then modq k.key.1 ⟨v, h⟩ else 0 := by
  funext v
  unfold heldValues
  split_ifs
  · exact pubAt_one _ _
  · unfold Key.flat
    split_ifs
    · exact map_zero _
    · rfl

theorem share_kept (k : KeyDraw) :
    ((fun v : Fin (5 * 256) => if h : v.val < 5 * 256 then modq k.key.1 ⟨v, h⟩ else 0,
      fun (i' : Fin p.N) (m : Fin 256) => sl.elt fun c => if h : 5 * 256 + (i'.val * 256 + m.val) * sl.d + c.val < 5 * 256 then
        modq k.key.1 ⟨_, h⟩ else 0) : Layer.KeyShare L p.N) = (modq k.key.1, 0) := by
  refine Prod.ext (_root_.funext fun v => dif_pos v.2) (_root_.funext fun i' => _root_.funext fun m => ?_)
  have : (fun c : Fin sl.d => if h : 5 * 256 + (i'.val * 256 + m.val) * sl.d + c.val < 5 * 256 then modq k.key.1 ⟨_, h⟩ else 0) =
      0 := _root_.funext fun c => dif_neg (by omega)
  simp only [this, Key.Slots.elt, map_zero, Pi.zero_apply]

variable (E sl ω) in
/-- Key generation of run `r` has ended with the draw `k`, and nothing else has happened: the run alone counts, each helper keeps
its point of `s₁`, zero `σ` and levels, `ρ` and `t`, and each holder keeps its share of `s₁`, zero `σ`, `ρ` and `t`. -/
structure KeyMade (r : Run p) (k : KeyDraw) (s : State p L) : Prop where
  rest : s = { (State.empty : State p L) with keys := s.keys, said := s.said, born := [r], accepted := s.accepted }
  helper : ∀ j, helperKey E sl ω s j r = some ((keptLane sl p.N E k).map (pubAt j))
  holder : ∀ i, holderKey E sl ω s i r = some ((modq k.key.1, 0), k.2.2, image (E k.2.2) k.key)

/-- Setting B: the holders' processes stand after the helpers', and each deals its key. -/
theorem holders_deal (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hB : p.settingA = false) (hM : p.M + p.N ≤ p.procs) (r : Run p) :
    ∃ s, Leads O H E sl ω State.empty s ∧ s = { (State.empty : State p L) with keys := s.keys } ∧
      (∀ j : Fin p.M, s.keys[j.val]? = some (keyBase r j)) ∧
      ∀ i : Fin p.N, ∃ x, s.keys[p.M + i.val]? = some x ∧ x.party = .inr i ∧ x.run = r ∧ x.dealNamed ≠ [] := by
  have h0 := keys_start (O := O) (H := H) (E := E) (sl := sl) (ω := ω) hC r (s := State.empty) rfl
    ((List.finRange p.M).map .inl ++ (List.finRange p.N).map .inr)
    (List.Nodup.append ((List.nodup_finRange _).map Sum.inl_injective) ((List.nodup_finRange _).map Sum.inr_injective)
      (by simp [List.disjoint_left])) (by simp [hB]) (by simpa using hM)
  obtain ⟨s, h1, ⟨h2, h3, -⟩, h4⟩ := leads_all (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (fun s => s = { (State.empty : State p L) with keys := s.keys } ∧ (∀ j : Fin p.M, s.keys[j.val]? = some (keyBase r j)) ∧
      ∀ i : Fin p.N, ∃ x, s.keys[p.M + i.val]? = some x ∧ x.party = .inr i ∧ x.run = r ∧ x.halted = false)
    (fun (i : Fin p.N) s => ∃ x, s.keys[p.M + i.val]? = some x ∧ x.party = .inr i ∧ x.run = r ∧ x.dealNamed ≠ [])
    (fun i s ⟨a1, a2, a3⟩ hq => by
      obtain ⟨x, hx, hp, hr, hh⟩ := a3 i
      have hd : x.dealNamed = [] := by by_contra h; exact hq ⟨x, hx, hp, hr, h⟩
      have hlt := (List.getElem?_eq_some_iff.1 hx).1
      have other (i' : Fin p.N) (h : i' ≠ i) : (s.keys.set (p.M + i.val) { x with dealNamed := [0] })[p.M + i'.val]? =
          s.keys[p.M + i'.val]? := List.getElem?_set_ne fun e => h (Fin.ext (by omega))
      refine ⟨{ s with keys := s.keys.set (p.M + i.val) { x with dealNamed := [0] } },
        .one (.deal (.inr (p.M + i.val)) 0) (r := _) (by simp only [answer, answerWith, procStep, hx, hp, hd, hh]; rfl),
        ⟨by rw [a1], fun j => (List.getElem?_set_ne (by omega)).trans (a2 j), fun i' => ?_⟩,
        ⟨_, List.getElem?_set_self hlt, hp, hr, by simp⟩, fun i' h => ?_⟩
      · by_cases e : i' = i
        · subst e; exact ⟨_, List.getElem?_set_self hlt, hp, hr, hh⟩
        · rw [other i' e]; exact a3 i'
      · by_cases e : i' = i
        · subst e; exact (hq h).elim
        · rw [other i' e]; exact h)
    (s := { (State.empty : State p L) with keys := (((List.finRange p.M).map Sum.inl ++ (List.finRange p.N).map Sum.inr).map
      fun a => Proc.start a r 0 (fun _ => 0, 0)) })
    ⟨rfl, fun j => by simp [List.getElem?_append_left], fun i => ⟨Proc.start (.inr i) r 0 (fun _ => 0, 0),
      by simp [List.getElem?_append_right], rfl, rfl, rfl⟩⟩
  exact ⟨s, h0.trans h1, h2, h3, h4⟩

/-- Setting B: each holder stores, on the helpers' last messages. -/
theorem holders_store (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hB : p.settingA = false) (r : Run p) (rc : Received p) {s : State p L}
    (ha : s.accepted = []) (hk : ∀ i, ∃ x, s.keyProc (.inr i) r = some x ∧ x.dealNamed ≠ [])
    (hs : ∀ a i, (a, .toHolder r rc.view i) ∈ s.said) :
    ∃ acc, Leads O H E sl ω s { s with accepted := acc } ∧ ∀ i, acc.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, rc) := by
  obtain ⟨s', h1, ⟨h2, -⟩, h3⟩ := leads_all (O := O) (H := H) (E := E) (sl := sl) (ω := ω)
    (fun s' => s' = { s with accepted := s'.accepted } ∧ ∀ y ∈ s'.accepted, y.2 = (r, rc))
    (fun (i : Fin p.N) s' => s'.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = some (i, r, rc))
    (fun i s' ⟨a1, a2⟩ hq => by
      have hn : s'.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) = none := by
        cases h : s'.accepted.find? (fun y => y.1 = i ∧ y.2.1 = r) with
        | none => rfl
        | some y =>
          have h1 := List.find?_some h
          have h2 := a2 y (List.mem_of_find?_eq_some h)
          simp only [decide_eq_true_eq] at h1
          exact (hq (h.trans (congrArg some (Prod.ext h1.1 h2)))).elim
      obtain ⟨x, hx, hd⟩ := hk i
      have hx' : s'.keyProc (.inr i) r = some x := by rw [a1]; exact hx
      have hs' : ∀ a, (a, Said.toHolder r rc.view i) ∈ s'.said := fun a => by rw [a1]; exact hs a i
      refine ⟨{ s' with accepted := s'.accepted ++ [(i, r, rc)] }, .one (.receive i r rc) (r := true) ?_, ⟨by rw [a1], ?_⟩,
        by rw [List.find?_append, hn]; simp, fun i' h => by rw [List.find?_append, h]; rfl⟩
      · simp only [answer, answerWith]
        rw [if_pos ⟨by simp [hC.2], hB, by simp [hx', hd], by rw [hn]; rfl, fun a _ => hs' a⟩]
        rfl
      · intro y hy
        rcases List.mem_append.1 hy with h | h
        · exact a2 y h
        · rw [List.mem_singleton.1 h])
    (s := s) ⟨rfl, by simp [ha]⟩
  exact ⟨s'.accepted, h2 ▸ h1, h3⟩

/-- From a tape on which key generation ends in the clear with the draw, and a table for that tape, the moves of key generation. -/
theorem keys_from (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hO : ∀ z, O (.coin z) = offNode) {k : KeyDraw}
    (hτ : Ends offNode (Key.plan sl p.N p.M p.h p.levels E LinearMap.id (zeroForms _ p.N p.M L.ℓ sl.d) (Key.clear τ) 0 0 0)
      (keptLane sl p.N E k)) (hω : KeyTable ω r τ) : ∃ s, Leads O H E sl ω State.empty s ∧ KeyMade E sl ω r k s := by
  have hM0 : 0 < p.M := by have := hp.1.2.2.1; omega
  -- the processes
  have start : ∃ s, Leads O H E sl ω State.empty s ∧ s = { (State.empty : State p L) with keys := s.keys } ∧
      (∀ j : Fin p.M, s.keys[j.val]? = some (keyBase r j)) ∧ (p.settingA = false →
      ∀ i : Fin p.N, ∃ x, s.keys[p.M + i.val]? = some x ∧ x.party = .inr i ∧ x.run = r ∧ x.dealNamed ≠ []) := by
    cases hA : p.settingA with
    | false => exact (holders_deal hC hA hM r).imp fun s h => ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩
    | true =>
      exact ⟨_, keys_start hC r (s := State.empty) rfl ((List.finRange p.M).map .inl)
        ((List.nodup_finRange _).map Sum.inl_injective) (by simp) (by simp; omega), rfl, fun j => by simp, fun h => by cases h⟩
  obtain ⟨s₀, h0, e0, hk0, hh0⟩ := start
  obtain ⟨s, W, ⟨h1, ⟨h2, h3, -, h4⟩, -⟩, h5, h6⟩ := key_run (O := O) (H := H) hp hC hO hω
    (.deal hτ) (idx := Fin.val) Fin.val_injective hk0
  have hl := h0.trans h1
  have hb : s.born = [r] := by
    rw [e0] at h3
    rcases h3 with e | ⟨-, e⟩
    · rw [e] at h5; cases h5
    · exact e
  have hB := (reaches p L sl H E ω hp).2 s hl.reached
  have hproc (j : Fin p.M) : ∃ x, s.keyProc (.inl j) r = some x ∧ x.run = r ∧
      firstPass (x.keyAt E sl ω) x.view = some ((keptLane sl p.N E k).map (pubAt j)) ∧
      x.keyAt E sl ω W = .echo (.pass ((keptLane sl p.N E k).map (pubAt j))) := by
    obtain ⟨x, hx, hxp, hxr, hf, he, -⟩ := h6 j
    have := (hB.keys _ x hx).2.1
    rw [hxp, hxr] at this
    exact ⟨x, this, hxr, hf, he⟩
  have hhelp (j : Fin p.M) : helperKey E sl ω s j r = some ((keptLane sl p.N E k).map (pubAt j)) := by
    obtain ⟨x, hx, -, hf, -⟩ := hproc j
    rw [helperKey, hx]; exact hf
  have hrest : s = { (State.empty : State p L) with keys := s.keys, said := s.said, born := [r] } := by
    rw [← hb]; rw [e0] at h2; exact h2
  cases hA : p.settingA with
  | true =>
    refine ⟨s, hl, by rw [hrest], hhelp, fun i => ?_⟩
    have hi : i.val < p.M := by rw [(hp.2.2.2.2.2.2.2.2.1 hA).1]; exact i.2
    simp only [holderKey, hA, if_true, dif_pos hi, hhelp, Option.map_some, heldValues_kept, share_kept]
    rfl
  | false =>
    obtain ⟨acc, h7, h8⟩ := holders_store (O := O) (H := H) (E := E) (sl := sl) (ω := ω) hC hA r ⟨W, 0, fun _ => [], 0⟩ (s := s)
      (by rw [hrest]; rfl) (fun i => by
        obtain ⟨x, hx, hxp, hxr, hd⟩ := hh0 hA i
        have := (hB.keys _ x ((h4 _ fun j => by omega).trans hx)).2.1
        rw [hxp, hxr] at this
        exact ⟨x, this, hd⟩) fun a i => by obtain ⟨x, -, -, -, -, -, h⟩ := h6 a; exact h hA i
    refine ⟨_, hl.trans h7, by rw [hrest], hhelp, fun i => ?_⟩
    choose x hx hxr _ hxe using hproc
    have hkp (a : Fin p.M) : State.keyProc { s with accepted := acc } (.inl a) r = some (x a) := hx a
    have hms (a : Fin p.M) : (x a).maskStreams ω = 0 := _root_.funext fun j =>
      (stream_honest hC ω (x a) _ 0 _ _).trans (by rw [hxr]; exact hω.zero 0 (by simp) _ _)
    have hmp (S : Finset (Fin p.N)) (v : ℕ) : Deal.maskPoly S 0 v = 0 := map_zero _
    have hy (a : Fin p.M) (w : ℕ → Fq) : Deal.masked (Deal.maskSeeds p.N p.T a.val) 0 w = w := by
      funext v; simp [Deal.masked, hmp]
    have hm (a : Fin p.M) (n : ℕ) : Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) 0 i
        (Deal.maskSent (Deal.maskSeeds p.N p.T a.val) 0 n i) = 0 := by
      funext v
      unfold Deal.maskTaken Deal.maskSent
      split_ifs
      · rfl
      · rw [getD_zero (by simp [hmp])]; simp
    have hsum (w : ℕ → Fq) : Deal.holderShare (fun _ : Fin p.M => w) (fun _ => 0) = w := by
      funext v
      have := sum_helperWeight_of_fit (M := p.M) (by have := hp.1.2.2.2; norm_num [q]; omega) (J := univ) (P := C (w v))
        (lt_of_le_of_lt degree_C_le (by simpa using hM0)) (v := fun _ => w v) (fun _ _ => eval_C) 0
      simpa [Deal.holderShare] using this
    obtain ⟨a, ha⟩ : ∃ a, (p.J 1).toList.head? = some a := by
      have h1 : #p.C' ≤ p.h := by
        have := OneKey.card_firstOut p.Ch (n := p.h - #p.Ch) (by have := OneKey.h_lt_M hp; omega)
        exact (Finset.card_union_le _ _).trans (by have := hp.2.2.2.2.1; omega)
      have h2 : #(p.J 1) = 1 := OneKey.card_firstOut _ (by have := OneKey.h_lt_M hp; omega)
      cases h : (p.J 1).toList with
      | nil => rw [← Finset.length_toList, h] at h2; cases h2
      | cons a _ => exact ⟨a, rfl⟩
    simp only [holderKey, hA, Bool.false_eq_true, if_false, h8, Option.bind_some, hkp, hxe, hC.1, Finset.notMem_empty,
      Option.map_some, Option.getD_some, hms, hy, hm, heldValues_kept, hsum, ha, share_kept]
    rfl

/-- **A key generation ends.** With no corrupt party and room for the parties' processes, for each draw `k` of a key and a seed
there is a tape such that on each table for it some moves lead from the start to the end of run `r`'s key generation with that draw. -/
theorem keys_made (hp : p.Ok) (hC : p.Ch = ∅ ∧ p.Cs = ∅) (hM : p.M + p.N ≤ p.procs) (hd : sl.d ≤ 32)
    (hO : ∀ z, O (.coin z) = offNode) (k : KeyDraw) : ∃ τ : Key.Tape, ∀ (ω : Table p L) (r : Run p), KeyTable ω r τ →
      ∃ s, Leads O H E sl ω State.empty s ∧ KeyMade E sl ω r k s :=
  let ⟨τ, hτ⟩ := ends_keyPlan offNode_ne k
  ⟨τ, fun _ _ hω => keys_from hp hC hM hO (hτ sl hp.2.2.2.1 hd p.M p.h p.levels E) hω⟩
end GyreHelped.Engine.Witness
