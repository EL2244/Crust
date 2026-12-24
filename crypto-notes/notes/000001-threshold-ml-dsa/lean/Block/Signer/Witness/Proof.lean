import Block.Signer.Witness.Paths
/-! # Proofs of the witnesses and of the controls -/
noncomputable section
namespace BlockSigner.Witness
open Common Moulin Classical Function
open Moulin.Witness (key)
open IdealSigner (Oracle Attempt Stage Output Fresh muAt fixed_mu fixed_digest)
open Common.Hop (calls_add calls_via calls_call calls_each calls_one leaves_bind fixed_map)
open Shared.Gauss.Core (leaves_ite leaves_any' support_fixed)
open Shared.Gauss.Four (Ends ends_bind ends_then ends_pure ends_map ends_any)
attribute [local irreducible] ranked moved

/-! ## Counts -/
theorem calls_attempt (c : Call → Bool) (n m : ℕ) (h : ∀ z, (c (.oracle z)).toNat ≤ n) (h' : ∀ x : Call, ¬ x.isOracle → (c x).toNat ≤ m)
    (D R k file j rho t) : Law.Calls c (attempt D R k file j rho t) (n * 35 + 5 * m) := by
  have one (y) : Law.Calls (fun _ => true) (call (Oracle.hash y) : Prog Oracle Oracle.Answer Out) 1 := calls_one _
  have ask (x : Call) (hx : ¬ x.isOracle) : Law.Calls c (call x : Prog Call Call.Reply _) m := calls_call x (h' x hx)
  have p (w) : Law.Calls c (asking (picking D R file rho t w)) (n * 35) := by
    refine calls_via (c := fun _ => true) (calls_add (n := 1) (m := 34) (calls_one _) fun _ => calls_add (n := 2) (m := 32)
      (Moulin.Proof.Chain.calls_digest one ..) fun _ => ?_) fun z => ⟨(h z).trans (by simp), fun _ => trivial⟩
    unfold pick; split_ifs
    · trivial
    · exact calls_add (n := 16 * 1) (m := 16 * 1) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (one _)) fun _ =>
        calls_add (m := 0) (calls_each fun _ => Shared.Gauss.Core.calls_map _ (one _)) fun _ => trivial
  exact Law.calls_mono (calls_add (calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => ask _ nofun) fun _ =>
    calls_add (p _) fun _ => calls_add (ask _ nofun) fun _ => calls_add (m := 0) (ask _ nofun) fun _ => trivial) (by omega)
theorem calls_both (c : Call → Bool) (n m : ℕ) (h : ∀ z, (c (.oracle z)).toNat ≤ n) (h' : ∀ x : Call, ¬ x.isOracle → (c x).toNat ≤ m)
    (R file j file' i) : Law.Calls c (both R file j file' i) (n * 70 + 13 * m) := by
  have ask (x : Call) (hx : ¬ x.isOracle) : Law.Calls c (call x : Prog Call Call.Reply _) m := calls_call x (h' x hx)
  exact Law.calls_mono (calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ => calls_add (ask _ nofun) fun _ =>
    calls_add (calls_attempt c n m h h' ..) fun _ => calls_add (m := 0) (calls_attempt c n m h h' ..) fun _ => trivial) (by omega)

/-! ## Wins -/
theorem ready {D : KeySet} {k} (hk : k ∈ D.sets) (n : ℕ) : Ready D (caps (n + 1)) made k :=
  ⟨rfl, hk, Nat.one_pos, nofun, nofun, Finset.sum_pos (fun _ _ => Nat.one_pos) ⟨k, hk⟩, n.succ_pos⟩
attribute [local irreducible] attempt opening
theorem releases : Releases := by
  refine ⟨fun R file j file' => ⟨calls_both _ 1 0 (fun _ => le_rfl) (fun x h => by simp [Bool.eq_false_iff.2 h]) R file j file',
    calls_both _ 0 1 (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) R file j file', fun s => ?_⟩, fun D R s k hk file j => ?_⟩
  · obtain ⟨σ₁, B₁, p₁, a₁, -⟩ := attempt_path s (ready (D := .four) (k := .first) (by decide) 1) .empty file j true
    have r : Ready .four (caps 2) σ₁ .second := by
      have len := congrArg List.length a₁.2.2.1
      rw [List.length_map] at len
      refine ⟨a₁.1, by decide, by rw [a₁.2.1]; decide, by rw [a₁.2.1]; decide, by rw [a₁.2.2.1]; decide, by rw [len]; decide, by rw [a₁.2.2.2]; decide⟩
    obtain ⟨σ₂, B₂, p₂, a₂, -⟩ := attempt_path s r B₁ file' j true
    refine reaches .signing .message (p₁.bind (p₂.bind (.pure _ _))) (hands ⟨rfl, rfl⟩ (a₂.1.trans a₁.1) ?_)
    simp [Fresh.Holds, closing, a₂.2.2.2, a₁.2.2.2]
  · obtain ⟨σ₁, B₁, p₁, a₁, -⟩ := attempt_path s (ready hk 0) .empty file j true
    refine reaches .signing .message (p₁.bind (.pure _ _)) (hands rfl a₁.1 ?_)
    simp [Fresh.Holds, closing, a₁.2.2.2]
theorem refused : Refused := fun D R C s no σ => by
  refine ⟨fun h => ?_, fun h file a => ?_⟩
  · rw [answer, if_neg fun d => by rcases h with h | h | h; exacts [h d.2.2.1, h.not_gt d.2.2.2, h d.2.1]]
  · rw [answer]
    split
    · rename_i e
      rw [if_neg fun d => h.elim (fun h => by rw [h] at e; cases e) fun h => h d.2.1]
    · rfl
theorem probes : Probes :=
  ⟨⟨by simp [Quantum.mass, probing, Pi.single_apply, apply_ite]; exact Finset.mem_univ _, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, trivial⟩⟩,
  fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩

/-! ## Controls -/
section
variable {D : KeySet} {R : Rule} {C : Caps} {g : (z : Oracle) → z.Answer} {β γ : Type}
/-- What holds at the end of each run of a program from the state u. -/
def Stops (D : KeySet) (R : Rule) (C : Caps) (g : (z : Oracle) → z.Answer) (p : Prog Call Call.Reply β) (u : Whole) (E : β × Whole → Prop) : Prop := Ends g (p.serve (late D R C) u) E
theorem Stops.bind {p : Prog Call Call.Reply β} {f : β → Prog Call Call.Reply γ} {u P E} (h : Stops D R C g p u P)
    (h' : ∀ r, P r → Stops D R C g (f r.1) r.2 E) : Stops D R C g (p >>= f) u E := by
  rw [Stops, serve_seq]; exact ends_bind h h'
theorem Stops.call {x : Call} {u : Whole} {E : x.Reply × Whole → Prop} (h : Ends g (answer D R C u.1 x u.2.1) fun y =>
    E (y.1, u.1, y.2, u.2.2.note y.2.log.head? x y.1)) : Stops D R C g (call x) u E := by
  rw [Stops, serve_call, late]; exact ends_map h fun _ e => e
theorem Stops.asking {p : Prog Oracle Oracle.Answer β} {u E} (h : ∀ b, E (b, u)) : Stops D R C g (asking p) u E := by
  rw [Stops, asking_serve]; exact ends_map (ends_any _) fun b _ => h b
def Stuck (ok : Stage → Prop) (σ : State) : Prop := ∀ b ∈ σ.blocks, ∀ j, ok (b.2 j).stage
theorem Stuck.get {ok} {σ : State} (h : Stuck ok σ) {no j τ} (e : σ.attempt no j = some τ) : ok τ.stage := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hf
  exact h (no, f) (by simp [e]) j
theorem Stuck.set {ok} {σ : State} (h : Stuck ok σ) (no j) {τ : Attempt} (e : ok τ.stage) : Stuck ok (σ.setAttempt no j τ) := by
  intro b hb i
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  split_ifs
  · by_cases c : i = j
    · subst c; simpa only [update_self] using e
    · simpa only [update_of_ne c] using h a ha i
  · exact h a ha i
def Plainly : Call → Prop | .commit .. | .test .. | .release .. => False | _ => True
theorem stays {ok : Stage → Prop} (m : ok .made) (s) {x : Call} (hx : Plainly x) {σ} (h : Stuck ok σ) :
    Leaves (fun y => Stuck ok y.2) (answer D R C s x σ) := by
  rcases x with z | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [answer]
  · exact fun _ => h
  · exact leaves_ite (fun _ _ => h) fun _ => h
  · split; exacts [fun _ => h, h]
  · split; exacts [fun _ _ => h, h]
  · split; exacts [fun _ _ => h, h]
  · exact leaves_ite (fun _ _ => h) fun _ => h
  · split
    swap; · exact h
    refine leaves_ite (fun _ _ _ b hb j => ?_) fun _ => h
    rcases List.mem_append.1 hb with hb | hb
    exacts [h b hb j, List.mem_singleton.1 hb ▸ m]
  all_goals exact hx.elim
theorem Stops.plain {x : Call} (hx : Plainly x) {u : Whole} (h : Stuck (· = .made) u.2.1) :
    Stops D R C g (Common.call x) u fun r => Stuck (· = .made) r.2.2.1 := .call (support_fixed g (stays (ok := (· = .made)) rfl _ hx h))
theorem stops_keyed {k : Rho → Vec 6 Fq → Prog Call Call.Reply Output} {E} (s)
    (h : ∀ rho t (u : Whole), Stuck (· = .made) u.2.1 → Stops D R C g (k rho t) u E) :
    Stops D R C g (keyed k ()) (s, .empty, .empty) E :=
  .bind (.plain (by trivial) nofun) fun _ a => .bind (.plain (by trivial) a) fun _ a =>
    .bind (.plain (by trivial) a) fun _ a => h _ _ _ a
/-- The empty message with its digest is in the log, and in the book under the attempt. -/
def Logged (g : (z : Oracle) → z.Answer) (k : Params) (j : Slot) (u : Whole) : Prop := ∃ x ∈ u.2.1.key,
  ([], muAt (fun x => g (.hash x)) x.1 []) ∈ u.2.1.log ∧ u.2.2.opened ((0, k), j) = some ([], muAt (fun x => g (.hash x)) x.1 [])
/-- No attempt holds a pick. -/
def Bare : Stage → Prop | .made => True | .opened p => p = none | .tested p .. => p = none | .spent => False
attribute [local irreducible] digest in
theorem stops_opening (k file j) {u : Whole} (h : Stuck (· = .made) u.2.1) : Stops D R C g (opening k file j) u fun r =>
    (r.1 = none ∧ Stuck (· = .made) r.2.2.1 ∨ Logged g k j r.2) ∧ ((∀ f A w, Repeats D (moved D R f A w)) → Stuck Bare r.2.2.1) := by
  unfold opening
  refine .bind (.plain (by trivial) h) fun _ a => .bind (.plain (by trivial) a) fun r a => .call ?_
  have bare : Stuck Bare r.2.2.1 := fun b hb i => by rw [a b hb i]; trivial
  simp only [answer]
  split
  swap; · exact ends_pure ⟨.inl ⟨rfl, a⟩, fun _ => bare⟩
  split_ifs
  swap; · exact ends_pure ⟨.inl ⟨rfl, a⟩, fun _ => bare⟩
  refine ends_bind (P := (· = muAt (fun x => g (.hash x)) _ [])) (fun b hb => ?_) fun mu e =>
    ends_bind (P := fun p => (∀ f A w, Repeats D (moved D R f A w)) → p = none) (fun p hp all => ?_) fun p hp =>
      ends_pure ⟨.inr ⟨_, ‹_›, by rw [← e]; exact List.mem_cons_self, (update_self ..).trans (congrArg (fun m => some ([], m)) e)⟩,
        fun all => bare.set _ _ (hp all)⟩
  · rw [fixed_digest (H := fun x => g (.hash x)) fun _ => rfl, fixed_mu] at hb; exact (PMF.mem_support_pure_iff ..).1 hb
  · rw [pick, if_pos (all ..)] at hp; exact (PMF.mem_support_pure_iff ..).1 hp
theorem stops_attempt (k file j rho t) {u : Whole} (h : Stuck (· = .made) u.2.1) : Stops D R C g (attempt D R k file j rho t) u fun r =>
    (r.1 ≠ none → ∃ x ∈ r.2.2.1.key, ([], muAt (fun x => g (.hash x)) x.1 []) ∈ r.2.2.1.log ∧
      (r.1 = some true → ([], muAt (fun x => g (.hash x)) x.1 []) ∈ r.2.2.2.released)) ∧
    ((∀ f A w, Repeats D (moved D R f A w)) → r.1 = none) := by
  let Mid (u : Whole) := (Stuck (· = .made) u.2.1 ∨ Logged g k j u) ∧ ((∀ f A w, Repeats D (moved D R f A w)) → Stuck Bare u.2.1)
  unfold attempt
  refine .bind (stops_opening k file j h) fun _ a => .bind (P := fun r => Mid r.2) (.asking fun _ => ⟨a.1.imp_left (·.2), a.2⟩) fun r a =>
    .bind (P := fun r => Mid r.2) (.call (ends_pure ?_)) fun r a => .bind (P := fun y => (y.1 ≠ none → ∃ x ∈ y.2.2.1.key,
      ([], muAt (fun x => g (.hash x)) x.1 []) ∈ y.2.2.1.log ∧ (y.1.map Option.isSome = some true →
        ([], muAt (fun x => g (.hash x)) x.1 []) ∈ y.2.2.2.released)) ∧ ((∀ f A w, Repeats D (moved D R f A w)) → y.1 = none))
      (.call (ends_pure ?_)) fun y b => ends_pure ⟨fun n => b.1 fun e => n (congrArg (Option.map Option.isSome) e), fun all => congrArg (Option.map Option.isSome) (b.2 all)⟩
  · split
    · rename_i e
      exact ⟨.inr (a.1.resolve_left fun c => by cases c.get e), fun all => (a.2 all).set _ _ (by have := (a.2 all).get e; exact this)⟩
    · exact a
  · split
    swap; · exact ⟨fun n => (n rfl).elim, fun _ => rfl⟩
    rename_i at'
    obtain ⟨x, hx, m, e⟩ := a.1.resolve_left fun c => by cases c.get at'
    have no : ¬ ∀ f A w, Repeats D (moved D R f A w) := fun all => by cases (a.2 all).get at'
    split_ifs
    · exact ⟨fun _ => ⟨x, hx, m, fun _ => by simp only [Book.note, e, Option.toList_some]; exact List.mem_cons_self⟩, fun all => (no all).elim⟩
    · exact ⟨fun _ => ⟨x, hx, m, nofun⟩, fun all => (no all).elim⟩
    · exact ⟨fun n => (n rfl).elim, fun _ => rfl⟩
attribute [local irreducible] muAt in
theorem loses {H : Bytes → Out} {new msg} {yes : Prop} {σ : State} (h : yes → ∃ x ∈ σ.key, (msg, muAt H x.1 msg) ∈ σ.log) :
    ¬ WinsAt H new (hand msg yes) σ := by
  rintro ⟨x, hx, ⟨f, hf, -, fresh⟩ | ⟨_, e, -⟩⟩
  swap; · cases e
  obtain ⟨c, rfl⟩ := Option.ite_none_right_eq_some.1 hf |>.imp_right Option.some.inj
  obtain ⟨x', hx', m⟩ := h c
  obtain rfl : x' = x := Option.some.inj (hx'.symm.trans hx)
  cases new
  exacts [fresh (List.mem_map_of_mem (f := Prod.fst) m), fresh (List.mem_map.2 ⟨_, m, rfl⟩)]
end
theorem fresh_nil (new : Fresh) (m mu) : new.Holds [] m mu := by cases new <;> exact List.not_mem_nil
theorem forges : Forges := by
  refine ⟨fun F D R C new => reaches F new (.pure _ _) (hands trivial (by cases F <;> rfl) (by cases F <;> exact fresh_nil ..)),
    fun D R k hk file j new => ⟨⟨?_, ?_⟩, ⟨fun s => ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨τ, w, p, σ, path, -, -, -, a⟩ := opening_path (R := R) (ready hk 0) .empty file j true
    exact reaches .late new (path.bind (.pure _ _)) (hands rfl a.1 (fresh_nil ..))
  · refine never D R _ .signing new _ fun g s => stops_keyed s fun _ _ u h => .bind (stops_opening k file j h) fun r a => ends_pure ?_
    refine loses fun y => ?_
    obtain ⟨x, hx, m, -⟩ := a.1.resolve_left fun c => by rw [c.1] at y; cases y
    exact ⟨x, hx, m⟩
  · obtain ⟨σ, B, path, a, e⟩ := attempt_path s (ready hk 0) .empty file j false
    exact reaches .late new (path.bind (.pure _ _)) (hands rfl a.1 (by rw [closing, e rfl]; exact fresh_nil ..))
  · refine never D R _ .signing new _ fun g s => stops_keyed s fun _ _ u h => .bind (stops_attempt k file j _ _ h) fun r a => ends_pure ?_
    refine loses fun y => ?_
    obtain ⟨x, hx, m, -⟩ := a.1 (by rw [y]; nofun)
    exact ⟨x, hx, m⟩
  · refine never D R _ .late new _ fun g s => stops_keyed s fun _ _ u h => .bind (stops_attempt k file j _ _ h) fun r a => ends_pure ?_
    refine loses fun y => ?_
    obtain ⟨x, hx, -, m⟩ := a.1 (by rw [y]; nofun)
    exact ⟨x, hx, m y⟩
theorem repeated : Repeated := fun R h => ⟨repeats h, fun F C new k file j b msg =>
  never _ R C F new _ fun g s => stops_keyed s fun _ _ u a => .bind (stops_attempt k file j _ _ a) fun r e =>
    ends_pure (loses fun y => nomatch (e.2 (repeats h)).symm.trans y)⟩
end BlockSigner.Witness
