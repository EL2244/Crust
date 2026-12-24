import Pingo.Game.Engine.Defs
import Pingo.Engine.Proof.CircuitTop
/-! The first states of the games, and logs that give one verdict. -/
noncomputable section
namespace Pingo.Game.Engine
open Classical Finset Function
open Common Common.Threshold
open Pingo.Engine (Setting)
open Pingo.Engine.Setting
open scoped ENNReal
variable {Γ : Family} {κ : Arith Γ} {C : Finset (Party Γ)}

/-- The second part of an involution of a uniform pair is uniform. -/
theorem mean_swap {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] {f : α × β → α × β} (h : Involutive f)
    (φ : β → ℝ≥0∞) : (mean (unif α) fun a => mean (unif β) fun b => φ (f (a, b)).2) = mean (unif β) φ := by
  rw [← mean_unif_prod fun x => φ (f x).2]
  refine (mean_unif_congr h.toPerm fun x => φ x.2).trans ?_
  rw [mean_unif_prod]
  exact mean_const (unif α) (mean (unif β) φ)
theorem bits_hidden {T : Tapes Γ} {B : Dig → Finset (Party Γ) → κ.bare.Bits} {A : Finset (Party Γ)} (h : Disjoint A C) (pid : Dig) :
    bitsAt κ (mixT C T B) pid A = B pid A := by
  funext a s l
  have k : ∃ s', κ.seat a.1 s' = κ.seat a.1 s := ⟨s, rfl⟩
  simp only [bitsAt, mixT, if_pos h, cellOf, dif_pos k, (κ.seat a.1).injective k.choose_spec]
theorem mix_back {T : Tapes Γ} {B B' : Dig → Finset (Party Γ) → κ.bare.Bits}
    (h : ∀ pid A, Disjoint A C → B' pid A = bitsAt κ T pid A) : mixT C (mixT C T B) B' = T := by
  funext A c
  by_cases d : Disjoint A C
  · cases c with
    | bit pid b k p l =>
      by_cases e : ∃ s, κ.seat b s = p
      · simp only [mixT, if_pos d, cellOf, dif_pos e, h _ _ d, bitsAt]
        rw [e.choose_spec]
      · simp only [mixT, if_pos d, cellOf, dif_neg e]
    | _ => simp only [mixT, if_pos d, cellOf]
  · simp only [mixT, if_neg d]
theorem pick_pos {β : Type} {a b : Finset (Party Γ) → β} {A} (h : Disjoint A C) : pick (G := κ.setting C) a b A = a A := if_pos h
theorem pick_neg {β : Type} {a b : Finset (Party Γ) → β} {A} (h : ¬ Disjoint A C) : pick (G := κ.setting C) a b A = b A := if_neg h

theorem mean_mix_real (φ : Tapes Γ → κ.Pages → ℝ≥0∞) :
    (mean (unif (κ.setting C).Table) fun t => mean (unif (Tapes Γ)) fun T => mean (unif κ.Pages) fun S =>
      φ (mixT (κ := κ) C T t.bits) (mixS C S t)) = mean (unif (Tapes Γ)) fun T => mean (unif κ.Pages) (φ T) := by
  have inv : Involutive fun x : (κ.setting C).Table × Tapes Γ × κ.Pages =>
      ((κ.table C x.2.2 (bitsAt κ x.2.1)).mix x.1, mixT (κ := κ) C x.2.1 x.1.bits, mixS C x.2.2 x.1) := by
    rintro ⟨t, T, S⟩
    refine Prod.ext ?_ (Prod.ext (mix_back fun pid A d => pick_pos d) ?_)
    · obtain ⟨t1, t2, t3, t4, t5⟩ := t
      simp only [Table.mix, Table.mk.injEq]
      refine ⟨?_, ?_, ?_, funext fun r => ?_, ?_⟩ <;> funext g A <;> by_cases d : Disjoint A C
      all_goals first
        | rw [pick_neg d, pick_neg d]
        | (rw [pick_pos d]; first | exact bits_hidden d g | simp only [Arith.table, mixS, if_pos d])
    · funext A g
      by_cases d : Disjoint A C
      · simp only [mixS, if_pos d, Table.mix, pick_pos d, Arith.table]
      · simp only [mixS, if_neg d]
  have := mean_swap inv fun x => φ x.1 x.2
  simpa only [mean_unif_prod] using this
theorem mean_mix_ideal [Fintype ((κ.setting C).Dg → (κ.setting C).Group → (κ.setting C).Bits)] (φ : Tapes Γ → ℝ≥0∞) :
    (mean (unif ((κ.setting C).Dg → (κ.setting C).Group → (κ.setting C).Bits)) fun b => mean (unif (Tapes Γ)) fun T =>
      φ (mixT (κ := κ) C T b)) = mean (unif (Tapes Γ)) φ := by
  have inv : Involutive fun x : ((κ.setting C).Dg → (κ.setting C).Group → (κ.setting C).Bits) × Tapes Γ =>
      (fun pid => pick (G := κ.setting C) (bitsAt κ x.2 pid) (x.1 pid), mixT (κ := κ) C x.2 x.1) := by
    rintro ⟨b, T⟩
    refine Prod.ext ?_ (mix_back fun pid A d => pick_pos d)
    funext g A
    by_cases d : Disjoint A C
    · exact (pick_pos d).trans (bits_hidden d g)
    · exact (pick_neg d).trans (pick_neg d)
  exact mean_swap inv φ
theorem mean_fair [Fintype (Pingo.Engine.Proof.Fairs (κ.setting C))] (φ : Fair Γ → ℝ≥0∞) :
    (mean (unif (Pingo.Engine.Proof.Fairs (κ.setting C))) fun ρ => φ (fairOf ρ)) = mean (unif (Fair Γ)) φ :=
  mean_unif_congr (α := Pingo.Engine.Proof.Fairs (κ.setting C)) (β := Fair Γ) (Equiv.piCongrRight fun _ => (Equiv.piCongrRight fun _ => Pingo.Engine.Proof.Wires.bitsEquiv _).trans
    (Equiv.curry _ _ _)) φ

section Logs
variable {O : Type} {RO : O → Type} {S : Scheme (types Γ) O RO}
theorem corrupt_first (p : Public Γ.X) (i) : (⟨p, C.toList.map .corrupt⟩ : Log S).Corrupt i ↔ i ∈ C := by simp [Log.Corrupt]
theorem corrupt_add (w : Log S) (i n x o l c) : (w.add (.step i n x o l)).Corrupt c ↔ w.Corrupt c := by simp [Log.Corrupt, Log.add]
theorem started_add (w : Log S) (i n x o l c m t) :
    (w.add (.step i n x o l)).Started c m t ↔ w.Started c m t ∨ (c = i ∧ m = n ∧ x = .inl t) := by
  refine ⟨fun ⟨a, b, k⟩ => ?_, fun k => ?_⟩
  · rcases List.mem_cons.1 k with k | k
    · cases k; exact .inr ⟨rfl, rfl, rfl⟩
    · exact .inl ⟨a, b, k⟩
  · rcases k with ⟨a, b, k⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨a, b, List.mem_cons_of_mem _ k⟩
    · exact ⟨o, l, List.mem_cons_self⟩
theorem noted_add {w : Log S} {i n x o c m y} (h : ¬ w.Noted c m y) : ¬ (w.add (.step i n x o [])).Noted c m y := by
  rintro ⟨a, b, l, k, hy⟩
  rcases List.mem_cons.1 k with k | k
  · cases k; cases hy
  · exact h ⟨a, b, l, k, hy⟩
end Logs

/-- The logs hold the same public values, commands and corrupt parties, and no note. -/
structure Alike (w : Log (whole κ)) (w' : Log (scheme Γ)) : Prop where
  pub : w.pub = w'.pub
  started : ∀ i n t, w.Started i n t ↔ w'.Started i n t
  corrupt : ∀ i, w.Corrupt i ↔ w'.Corrupt i
  noted : ∀ i n y, ¬ w.Noted i n y ∧ ¬ w'.Noted i n y
theorem Alike.verdicts {w : Log (whole κ)} {w' : Log (scheme Γ)} (h : Alike w w') (f : Forgery (types Γ)) :
    ((model (whole κ)).Protects w (strictAt 4) f.origin ↔ (model (scheme Γ)).Protects w' (strictAt 4) f.origin) ∧
    ((model (whole κ)).New w w.Approved false 4 f ↔ (model (scheme Γ)).New w' w'.Approved false 4 f) := by
  have party : ∀ c (P : Party Γ → Prop), (w.Party c P ↔ P c) ∧ (w'.Party c P ↔ P c) := fun c P =>
    ⟨⟨fun ⟨_, e, k⟩ => e ▸ k, fun k => ⟨c, rfl, k⟩⟩, ⟨fun ⟨_, e, k⟩ => e ▸ k, fun k => ⟨c, rfl, k⟩⟩⟩
  have p1 := fun c P => (party c P).1
  have p2 := fun c P => (party c P).2
  have honest : (model (whole κ)).Honest w = (model (scheme Γ)).Honest w' := by
    funext x c
    simp only [Model.Honest, p1, p2, h.corrupt, (h.noted _ _ _).1, (h.noted _ _ _).2, exists_false, and_false]
  have enough : (model (whole κ)).Enough w = (model (scheme Γ)).Enough w' := by
    funext x P; simp only [Model.Enough, honest]
  have agreed : (model (whole κ)).Agreed w = (model (scheme Γ)).Agreed w' := by
    funext b x c; simp only [Model.Agreed, enough, p1, p2, h.started]
  have fit : (model (whole κ)).Fit w = (model (scheme Γ)).Fit w' := by
    funext x; simp only [Model.Fit, honest]; rfl
  have born : w.Born = w'.Born := by
    funext x; simp only [Log.Born, p1, p2, h.pub, (h.noted _ _ _).1, (h.noted _ _ _).2, h.started]
  have reach : ∀ b x y, (model (whole κ)).Reach w b x y ↔ (model (scheme Γ)).Reach w' b x y := fun b x y =>
    ⟨fun r => by induction r with
      | first => exact .first
      | next _ a ih => exact ih.next (agreed ▸ a),
    fun r => by induction r with
      | first => exact .first
      | next _ a ih => exact ih.next (agreed ▸ a)⟩
  have line : ∀ b x y, ((model (whole κ)).Line w b x y ↔ y = x) ∧ ((model (scheme Γ)).Line w' b x y ↔ y = x) := fun b x y =>
    ⟨⟨fun r => by cases r with
      | first => rfl
      | next _ _ _ k => obtain ⟨_, _, _, _, -, k⟩ := k; exact ((h.noted _ _ _).1 k).elim, fun e => e ▸ .first⟩,
    ⟨fun r => by cases r with
      | first => rfl
      | next _ _ _ k => obtain ⟨_, _, _, _, -, k⟩ := k; exact ((h.noted _ _ _).2 k).elim, fun e => e ▸ .first⟩⟩
  have approved : w.Approved = w'.Approved := by
    funext c r; simp only [Log.Approved, p1, p2, h.started]
  have triv : ∀ did x m, (model (whole κ)).Trivial w did false x m 4 ↔ (model (scheme Γ)).Trivial w' did false x m 4 := by
    intro did x m
    change (∃ r, _ ∧ _ ∧ _ ∧ _) ↔ ∃ r, _ ∧ _ ∧ _ ∧ _
    simp only [enough, honest, Bool.false_eq_true, false_imp_iff]
  simp only [Model.Protects, Model.New, born, reach, fit, (line _ _ _).1, (line _ _ _).2, approved, triv, and_self]
theorem Alike.counts {w : Log (whole κ)} {w' : Log (scheme Γ)} (h : Alike w w') (f) : Counts w f ↔ Counts w' f :=
  and_congr (h.verdicts f).1 (h.verdicts f).2
theorem Alike.first (p : Public Γ.X) : Alike (κ := κ) ⟨p, C.toList.map .corrupt⟩ ⟨p, C.toList.map .corrupt⟩ :=
  ⟨rfl, fun _ _ _ => by simp [Log.Started], fun _ => by simp [Log.Corrupt], fun _ _ _ => by simp [Log.Noted]⟩
theorem Alike.both {w : Log (whole κ)} {w' : Log (scheme Γ)} (h : Alike w w') (i n) (x : Command (types Γ) ⊕ Inbound κ) (o o') :
    Alike (w.add (.step i n x o [])) (w'.add (.step i n (x.map id (·.plain)) o' [])) := by
  refine ⟨h.pub, fun c m t => ?_, fun c => by rw [corrupt_add, corrupt_add, h.corrupt], fun c m y =>
    ⟨noted_add (h.noted c m y).1, noted_add (h.noted c m y).2⟩⟩
  rw [started_add, started_add, h.started]
  cases x <;> simp
theorem Alike.left {w : Log (whole κ)} {w' : Log (scheme Γ)} (h : Alike w w') (i n) (y : Inbound κ) (o) :
    Alike (w.add (.step i n (.inr y) o [])) w' :=
  ⟨h.pub, fun c m t => by rw [started_add, h.started]; simp, fun c => by rw [corrupt_add, h.corrupt], fun c m y =>
    ⟨noted_add (h.noted c m y).1, (h.noted c m y).2⟩⟩
end Pingo.Game.Engine
