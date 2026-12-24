import ExactSeeds.SlotBatch.Proof.Joined.WholeGround
import ExactSeeds.SlotBatch.Proof.Joined.RelabelTools
/-! # The whole protocol: what a call does to the set-up below the parties -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
open Classical Finset Function Common Suite Label
open SlotRuns (Engine)
open SeedEngine.Setting (Call KCall hiddenKeys)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Wire Look Draw gate onNames wiredSimulator front)

variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} {Y : S.Keyring} {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P)
  (F : P.Dg → Y.keying.Fn) {W : P.Wiring} {Q : Type} {R : Q → Type}
  (engine : (c : S.E.Call) → Prog Q R (Call.Ans S.E c))

variable (Y W) in
abbrev Lower := (Wire W ⊕ P.Look) ⊕ SeedEngine.Setup.Setting.Down Y.keying P
abbrev Lower.Ans : Lower Y W → Type := Two (Two Wire.Ans Look.Ans) (SeedEngine.Setup.Setting.Down.Ans (K := Y.keying))
variable (Y W) in
abbrev Deep := (((wiredSimulator W).σ × P.Func) × Y.keying.Named) × Draws P
/-- The calls below the code between the levels. -/
def deep (c : Lower Y W) (u : Deep Y W) : Prog Q R (c.Ans × Deep Y W) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (onNames T F Wire.opens (wiredSimulator W) {S.E.plus} c u.1).serve (floor Y engine) u.2
/-- The code between the levels on a call. -/
abbrev gated (c : Above Y W) (t : SeedEngine.Setup.Setting.Gate S.E P) :=
  gate T (fun c => call (R := Lower.Ans) (.inl c)) (fun c => call (R := Lower.Ans (W := W)) (.inr c)) c t
theorem through_eq (c : Above Y W) (f : Front Y W) : through Y T F W engine c f =
    (fun y => (y.1.1, ⟨y.1.2, y.2.1, y.2.2⟩)) <$> (gated T c f.gate).serve (deep T F engine) (f.step, f.draws) := by
  rw [through, serve_serve_pair, Functor.map_map]
  rfl

/-- Named streams stay, and named values and draws are kept. -/
structure Ext (u u' : Deep Y W) : Prop where
  named : u'.1.2 = u.1.2
  values : ∀ n v, u.1.1.2.named n = some v → u'.1.1.2.named n = some v
  draws : ∀ z v, u.2 z = some v → u'.2 z = some v
theorem fetch_keeps {L : Type} {V : L → Type} (ν : (l : L) → PMF (V l)) (l : L) (d : (l : L) → Option (V l)) :
    Leaves (fun r => r.2 l = some r.1 ∧ ∀ z v, d z = some v → r.2 z = some v) (fetch (Q := Q) (R := R) ν l d) := by
  unfold fetch
  split
  · exact ⟨‹_›, fun _ _ h => h⟩
  · rename_i e
    refine leaves_map.2 fun v => ⟨update_self l _ d, fun z w h => ?_⟩
    by_cases c : z = l
    · subst c; simp [e] at h
    · exact (update_of_ne c _ _).trans h
theorem step_named (c : P.Both) (s : P.Func) :
    Leaves (fun r => ∀ n v, s.named n = some v → r.2.named n = some v) (SeedEngine.Setup.Setting.step c s) := by
  rcases c with (⟨m, i, τ⟩ | ⟨m⟩ | ⟨m, l, y⟩) | ⟨m, n⟩ | ⟨m, k, t⟩ <;> simp only [SeedEngine.Setup.Setting.step]
  · split <;> exact fun _ _ h => h
  · split
    · exact fun _ _ _ h => h
    · exact fun _ _ h => h
  · split
    · split
      · split
        · exact fun _ _ h => h
        · exact fun _ _ _ h => h
      · exact fun _ _ h => h
    · exact fun _ _ h => h
  · split <;> exact fun _ _ h => h
  · refine leaves_pure.2 fun n v h => ?_
    split
    · split
      · rename_i n' _ _ _
        by_cases c : n = n'
        · subst c; simp [h]
        · simp [update_of_ne c, h]
      · exact h
    · exact h
theorem draws_kept {α : Type} {A : α → Prop} {p : Prog P.Draw (Draw.Ans P) α} (hp : Leaves A p) (d : Draws P) :
    Leaves (fun r => A r.1 ∧ ∀ z v, d z = some v → r.2 z = some v)
      ((p.via fun z => (.ask (.inr z) .ret : Prog (KCall Y.keying ⊕ P.Draw) (Two (KCall.Ans Y.keying) (Draw.Ans P)) _)).serve
        (floor Y engine) d) := by
  induction p generalizing d with
  | ret a => exact ⟨hp, fun _ _ h => h⟩
  | draw l k ih => exact fun b => ih b (hp b) d
  | ask z k ih =>
    refine leaves_seq.2 (leaves_mono (fetch_keeps (Draw.law P) z d) fun r hr => leaves_mono (ih r.1 (hp r.1) r.2) fun y hy => ?_)
    exact ⟨hy.1, fun z v h => hy.2 z v (hr.2 z v h)⟩
theorem deep_lower (c : Wire W ⊕ P.Look) (u : Deep Y W) : Leaves (fun r => Ext u r.2) (deep T F engine (.inl c) u) := by
  have a : Leaves (fun r => ∀ n v, u.1.1.2.named n = some v → r.2.named n = some v)
      ((front Wire.opens (wiredSimulator W) c u.1.1.1).serve SeedEngine.Setup.Setting.step u.1.1.2) :=
    leaves_serve (S := fun _ => True) (I := fun s : P.Func => ∀ n v, u.1.1.2.named n = some v → s.named n = some v)
      (fun x s _ i => leaves_mono (step_named x s) fun r hr n v h => hr n v (i n v h)) (only_true _) fun _ _ h => h
  simp only [deep, onNames, serve_map, Functor.map_map]
  exact leaves_map.2 (leaves_mono (draws_kept engine a u.2) fun r hr => ⟨rfl, hr.1, hr.2⟩)
theorem deep_result (m : P.Id) (u : Deep Y W) : Leaves (fun r => ∀ a : P.Result, r.1 = some a → r.2.1.1.2.named a.name ≠ none)
    (deep T F engine (.inl (.inr (.result m))) u) := by
  have a : Leaves (fun r : (Option P.Result × (wiredSimulator W).σ) × P.Func => ∀ a, r.1.1 = some a → r.2.named a.name ≠ none)
      ((front Wire.opens (wiredSimulator W) (.inr (.result m)) u.1.1.1).serve SeedEngine.Setup.Setting.step u.1.1.2) := by
    refine leaves_seq.2 ?_
    simp only [SeedEngine.Setup.Setting.step]
    split
    · rename_i h k t e
      intro hid a ha
      obtain rfl := Option.some.inj ha
      simp only [SeedEngine.Setup.Setting.Func.kept, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
      obtain ⟨o, -, n, -, v, hv, e⟩ := e
      split at e
      · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj e)
        simp [hv]
      · cases e
    · exact fun _ ha => nomatch ha
  simp only [deep, onNames, serve_map, Functor.map_map]
  exact leaves_map.2 (leaves_mono (draws_kept engine a u.2) fun r hr => hr.1)
theorem deep_run (c : S.E.Call) (runs) (u : Deep Y W) : Leaves (fun r => r.2 = u) (deep T F engine (.inr (.run c runs)) u) := by
  have a : Leaves (fun r => r.2 = u.2) (floor Y engine (.inl (.run c)) u.2) := by
    cases c <;> first | exact rfl | exact leaves_map.2 (leaves_all (fun _ => rfl) _)
  exact leaves_map.2 (leaves_seq.2 (leaves_mono a fun r hr => Prod.ext rfl hr))
theorem deep_fix (n : P.Dg) (u : Deep Y W) : Leaves (fun r => ∃ hid, r.2.2 (.inl n) = some hid ∧ r.2.1.1 = u.1.1 ∧
      r.2.1.2 = SeedEngine.Setup.Setting.naming T F n ((u.1.1.2.named n).getD (Classical.arbitrary _)) hid ∧
      ∀ z v, u.2 z = some v → r.2.2 z = some v) (deep T F engine (.inr (.fix n)) u) := by
  refine leaves_map.2 (leaves_seq.2 (leaves_mono (fetch_keeps (Draw.law P) (.inl n) u.2) fun r hr => ?_))
  exact leaves_seq.2 fun spare => leaves_map.2 (leaves_all (fun _ => ⟨r.1, hr.1, rfl, rfl, hr.2⟩) _)

/-- Once a name is admitted, the named streams are those of this name. -/
def Firm (f : Front Y W) : Prop := (∀ j, (f.gate.runs j).isSome → f.gate.name ≠ none) ∧ ∀ n ∈ f.gate.name, ∃ v hid,
  f.step.1.2.named n = some v ∧ f.draws (.inl n) = some hid ∧ f.step.2 = SeedEngine.Setup.Setting.naming T F n v hid
/-- Admitted runs and the named streams stay. -/
def Moves (f f' : Front Y W) : Prop := (∀ j, (f.gate.runs j).isSome → (f'.gate.runs j).isSome) ∧
  (f.gate.name ≠ none → f'.gate.name ≠ none ∧ f'.step.2 = f.step.2)
theorem firm_ext {f : Front Y W} (h : Firm T F f) {t : SeedEngine.Setup.Setting.Gate S.E P} {u : Deep Y W}
    (e : t.name = f.gate.name ∧ t.runs = f.gate.runs) (x : Ext (f.step, f.draws) u) :
    Firm T F (⟨t, u.1, u.2⟩ : Front Y W) ∧ Moves f ⟨t, u.1, u.2⟩ := by
  refine ⟨⟨by simpa only [e.1, e.2] using h.1, fun n hn => ?_⟩, fun j hj => by simpa only [e.2] using hj,
    fun c => ⟨by simpa only [e.1] using c, x.named⟩⟩
  obtain ⟨v, hid, a, b, c⟩ := h.2 n (e.1 ▸ hn)
  exact ⟨v, hid, x.values _ _ a, x.draws _ _ b, x.named.trans c⟩
theorem Ext.refl (u : Deep Y W) : Ext u u := ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩
theorem Ext.trans {a b c : Deep Y W} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨h'.named.trans h.named, fun n v e => h'.values n v (h.values n v e), fun z v e => h'.draws z v (h.draws z v e)⟩
/-- The call is the read of a stream. -/
def isStream : Above Y W → Bool
  | .inr (.stream ..) => true
  | _ => false
theorem through_firm (c : Above Y W) (hc : isStream c = false) (f : Front Y W) (h : Firm T F f) :
    Leaves (fun r => Firm T F r.2 ∧ Moves f r.2) (through Y T F W engine c f) := by
  rw [through_eq]
  refine leaves_map.2 ?_
  have low (c : Wire W ⊕ P.Look) (u) (x : Ext (f.step, f.draws) u) : Leaves (fun r => Ext (f.step, f.draws) r.2)
      (deep T F engine (.inl c) u) := leaves_mono (deep_lower T F engine c u) fun _ => x.trans
  rcases c with (c | m | ⟨m, l, y⟩) | c | ⟨i, m⟩ | ⟨i, a, x⟩
  · simp only [gated, gate, serve_map, serve_call]
    exact leaves_map.2 (leaves_mono (low _ _ (.refl _)) fun r hr => firm_ext T F h ⟨rfl, rfl⟩ hr)
  · simp only [gated, gate, serve_map, serve_call]
    refine leaves_map.2 (leaves_mono (low (.inr (.result m)) _ (.refl _)) fun r hr => ?_)
    rcases r with ⟨_ | a, u⟩
    · exact firm_ext T F h ⟨rfl, rfl⟩ hr
    · refine firm_ext T F (u := u) h ?_ hr
      dsimp only; split <;> exact ⟨rfl, rfl⟩
  · simp only [gated, gate]
    split
    · refine leaves_seq.2 (leaves_mono (low (.inr (.result m)) _ (.refl _)) fun r hr => ?_)
      rcases r with ⟨_ | a, u⟩
      · exact firm_ext T F h ⟨rfl, rfl⟩ hr
      · show Leaves _ (Prog.serve _ (if _ then _ else _) _)
        split
        · exact firm_ext T F h ⟨rfl, rfl⟩ hr
        · simp only [serve_map, serve_call]
          exact leaves_map.2 (leaves_mono (low _ _ hr) fun r hr => firm_ext T F h ⟨rfl, rfl⟩ hr)
    · simp only [serve_map, serve_call]
      exact leaves_map.2 (leaves_mono (low _ _ (.refl _)) fun r hr => firm_ext T F h ⟨rfl, rfl⟩ hr)
  · have run (c : S.E.Call) : Leaves (fun r => Firm T F (⟨r.1.2, r.2.1, r.2.2⟩ : Front Y W) ∧ Moves f ⟨r.1.2, r.2.1, r.2.2⟩)
        (((·, f.gate) <$> call (R := Lower.Ans (W := W)) (.inr (.run c f.gate.runs))).serve (deep T F engine) (f.step, f.draws)) := by
      simp only [serve_map, serve_call]
      exact leaves_map.2 (leaves_mono (deep_run T F engine c _ _) fun r hr => firm_ext T F h ⟨rfl, rfl⟩ (hr ▸ .refl _))
    cases c
    case draw i =>
      simp only [gated, gate]
      split
      · exact run _
      · exact firm_ext T F h ⟨rfl, rfl⟩ (.refl _)
    all_goals exact run _
  · simp only [gated, gate]
    refine leaves_seq.2 (leaves_mono (leaves_and (low (.inr (.result m)) _ (.refl _)) (deep_result T F engine m _)) fun r hr => ?_)
    rcases r with ⟨_ | a, u⟩
    · exact firm_ext T F h ⟨rfl, rfl⟩ hr.1
    · show Leaves _ (Prog.serve _ (if _ then _ else _) _)
      split
      swap
      · exact firm_ext T F h ⟨rfl, rfl⟩ hr.1
      rename_i ok
      simp only [serve_map, serve_call]
      refine leaves_map.2 (leaves_mono (deep_fix T F engine a.name u) fun r ⟨hid, d, s, k, keep⟩ => ?_)
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hr.2 a rfl)
      rw [hv, Option.getD_some] at k
      refine ⟨⟨fun _ _ => nofun, fun n hn => ?_⟩, fun j hj => ?_, fun c => ⟨nofun, ?_⟩⟩
      · obtain rfl := Option.some.inj hn
        exact ⟨v, hid, s ▸ hv, d, k⟩
      · by_cases e : j = i
        · subst e; simp
        · simpa [update_of_ne e] using hj
      · obtain ⟨v', hid', a', b', c'⟩ := h.2 a.name (ok.2.2.elim id fun z => absurd z.1 c)
        obtain rfl : v' = v := Option.some.inj ((hr.1.values _ _ a').symm.trans hv)
        obtain rfl : hid' = hid := Option.some.inj ((keep _ _ (hr.1.draws _ _ b')).symm.trans d)
        exact k.trans c'.symm
  · cases hc
end ExactSeeds.SlotBatch.Joined.Proof.Whole.Back
