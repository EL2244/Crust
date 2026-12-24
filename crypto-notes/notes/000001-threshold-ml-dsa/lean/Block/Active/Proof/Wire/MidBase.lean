import Block.Active.Proof.Wire.Core
import Common.Tools.Law
import Common.Tools.Prog
import Common.OracleGames.Proof.CountLaw
/-! # Tools for the middle step: related programs, programs that only draw, and views -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common Common.Channels MoulinBlock.Engine Classical Finset Function
open scoped ENNReal

section
variable {Z α β α' β' γ δ : Type} {V : Z → Type}
/-- Under any host, the results can be paired inside `Rel`, with one state of the host. -/
def Cp (Rel : α → β → Prop) (p : Prog Z V α) (p' : Prog Z V β) : Prop :=
  ∀ (σ : Type) (h : (x : Z) → σ → PMF (V x × σ)) (T : σ) (F : α × σ → ℝ≥0∞) (F' : β × σ → ℝ≥0∞),
    (∀ a b T, Rel a b → F (a, T) ≤ F' (b, T)) → mean (lawWith h p T) F ≤ mean (lawWith h p' T) F'
namespace Cp
variable {Rel Rel' : α → β → Prop} {Rel₂ : α' → β' → Prop} {p : Prog Z V α} {p' : Prog Z V β}
theorem pure {a : α} {b : β} (r : Rel a b) : Cp (V := V) Rel (pure a) (pure b) := fun _ _ T _ _ h => by
  simpa [lawWith_pure] using h a b T r
theorem mono (c : Cp Rel p p') (h : ∀ a b, Rel a b → Rel' a b) : Cp Rel' p p' :=
  fun σ g T F F' hF => c σ g T F F' fun a b T r => hF a b T (h a b r)
theorem bind {f : α → Prog Z V α'} {f' : β → Prog Z V β'} (c : Cp Rel p p') (c₂ : ∀ a b, Rel a b → Cp Rel₂ (f a) (f' b)) :
    Cp Rel₂ (p >>= f) (p' >>= f') := fun σ g T F F' hF => by
  rw [lawWith_seq, lawWith_seq, mean_bind, mean_bind]
  exact c σ g T _ _ fun a b T r => c₂ a b r σ g T F F' hF
theorem map {f : α → α'} {f' : β → β'} (c : Cp (fun a b => Rel₂ (f a) (f' b)) p p') : Cp Rel₂ (f <$> p) (f' <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact c.bind fun a b r => pure r
theorem refl (p : Prog Z V α) : Cp Eq p p := fun _ _ _ _ _ hF => mean_mono _ fun r _ => hF r.1 r.1 r.2 rfl
theorem same (μ : PMF γ) {f : γ → Prog Z V α} {f' : γ → Prog Z V β} (c : ∀ x ∈ μ.support, Cp Rel (f x) (f' x)) :
    Cp Rel (sample μ >>= f) (sample μ >>= f') := fun σ g T F F' hF => by
  rw [lawWith_sample_seq, lawWith_sample_seq, mean_bind, mean_bind]
  exact mean_mono _ fun x hx => c x hx σ g T F F' hF
theorem sample (μ : PMF γ) {f : γ → α} {f' : γ → β} (c : ∀ x ∈ μ.support, Rel (f x) (f' x)) :
    Cp (V := V) Rel (f <$> sample μ) (f' <$> sample μ) := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact same μ fun x hx => pure (c x hx)
theorem maps {ε : Type} (ν : PMF ε) (g : ε → γ) (g' : ε → δ) {f : γ → α} {f' : δ → β}
    (c : ∀ x ∈ ν.support, Rel (f (g x)) (f' (g' x))) :
    Cp (V := V) Rel (f <$> Common.sample (ν.map g)) (f' <$> Common.sample (ν.map g')) := fun σ h T F F' hF => by
  simp only [lawWith_map, lawWith_sample, mean_map]
  exact mean_mono _ fun x hx => hF _ _ _ (c x hx)
theorem pures {x : γ} {y : δ} {f : γ → α} {f' : δ → β} (c : Rel (f x) (f' y)) :
    Cp (V := V) Rel (f <$> Common.sample (.pure x)) (f' <$> Common.sample (.pure y)) := fun σ h T F F' hF => by
  simp only [lawWith_map, lawWith_sample, mean_map, mean_pure]
  exact hF _ _ _ c
theorem right (μ : PMF γ) {f' : γ → Prog Z V β} (c : ∀ x ∈ μ.support, Cp Rel p (f' x)) : Cp Rel p (Common.sample μ >>= f') :=
  fun σ g T F F' hF => by
    rw [lawWith_sample_seq, mean_bind]
    exact le_mean _ fun x hx => c x hx σ g T F F' hF
theorem coin [Fintype γ] [Nonempty γ] {f' : γ → Prog Z V β} (c : Cp Rel p (Common.sample (unif γ) >>= f')) :
    Cp Rel p (ofCoins (Coin.unif γ) >>= f') := fun σ g T F F' hF => (c σ g T F F' hF).trans_eq <| by
  rw [lawWith_sample_seq, mean_bind]
  show _ = mean (PMF.bind _ _) _
  rw [mean_bind]
  exact (mean_unif_congr _ fun x => mean (lawWith g (f' x) T) F').symm
theorem left_bind (μ : PMF γ) (ν : γ → PMF δ) {f : δ → α} (c : Cp Rel (Common.sample μ >>= fun a => f <$> Common.sample (ν a)) p') :
    Cp Rel (f <$> Common.sample (μ.bind ν)) p' := fun σ g T F F' hF => le_of_eq_of_le (by
  simp only [lawWith_map, lawWith_sample, lawWith_sample_seq, mean_map, mean_bind]) (c σ g T F F' hF)
theorem left_map (μ : PMF γ) (k : γ → δ) {f : δ → α} (c : Cp Rel ((f ∘ k) <$> Common.sample μ) p') :
    Cp Rel (f <$> Common.sample (μ.map k)) p' := fun σ g T F F' hF => le_of_eq_of_le (by
  simp only [lawWith_map, lawWith_sample, mean_map, Function.comp]) (c σ g T F F' hF)
/-- One draw on the left is a function of two draws on the right. -/
theorem two {ε : Type} (μ : PMF γ) (ν : PMF δ) (ν' : δ → PMF ε) (φ : δ → ε → γ)
    (e : ∀ g, mean μ g = mean ν fun a => mean (ν' a) fun b => g (φ a b)) {f : γ → Prog Z V α} {f' : δ → ε → Prog Z V β}
    (c : ∀ a, ∀ b ∈ (ν' a).support, Cp Rel (f (φ a b)) (f' a b)) :
    Cp Rel (Common.sample μ >>= f) (Common.sample ν >>= fun a => Common.sample (ν' a) >>= f' a) := fun σ g T F F' hF => by
  rw [lawWith_sample_seq, lawWith_sample_seq, mean_bind, mean_bind, e]
  refine mean_mono _ fun a _ => ?_
  rw [lawWith_sample_seq, mean_bind]
  exact mean_mono _ fun b hb => c a b hb σ g T F F' hF
theorem pr {p p' : Prog Z V Prop} (c : Cp Eq p p') (E : Env Z V) : E.Pr p ≤ E.Pr p' := by
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _)
    (mean_mono _ fun s _ => c _ _ s _ _ fun a b T r => r ▸ le_rfl)
end Cp
end

variable {G : Setup} {α β γ : Type} {F : Face G}
/-- The program only draws, and its results meet `P`. -/
inductive Draws (P : β → Prop) : Mid F β → Prop
  | ret {a} : P a → Draws P (.ret a)
  | coin (n k) : (∀ i, Draws P (k i)) → Draws P (.coin n k)
  | draw (b l k) : (∀ z, Draws P (k z)) → Draws P (.ask (.draw b l) k)
theorem Draws.bind {P : β → Prop} {Q : γ → Prop} {p : Mid F β} {f : β → Mid F γ} (h : Draws P p) (hf : ∀ a, P a → Draws Q (f a)) :
    Draws Q (p >>= f) := by
  induction h with
  | ret h => exact hf _ h
  | coin n k _ ih => exact .coin n _ ih
  | draw b l k _ ih => exact .draw b l _ ih
theorem Draws.cp {P : β → Prop} {p : Mid F β} (h : Draws P p) (K : After F α) (k k' : K.σ) :
    Cp (fun r r' => r' = (r.1, k') ∧ r.2 = k ∧ P r.1) ((ofCoins p).serve K.around k) ((ofCoins p).serve K.around k') := by
  induction h with
  | ret h => exact .pure ⟨rfl, rfl, h⟩
  | coin n f _ ih => exact .same _ fun i _ => ih i
  | draw b l f _ ih => exact .same (l.pmf b) fun z _ => ih z
/-- What is known of a run that waits on the echo `e`. -/
def Next (t : Task G) (e : Option Echo) (n k : ℕ) (f : Got G → PartyProg G β) : Prop :=
  (∀ r, Shape n k (f r)) ∧ (t.to = none → e ≠ some .four ∧ ∀ r, Never (f r))
theorem draws_advance {n k : ℕ} {p : PartyProg G β} {t : Task G} (h : Shape n k p) (h' : t.to = none → Never p) (b : Bool) :
    Draws (F := F) (Sum.elim (fun _ => True) fun y => (y.1.echo = some .one ↔ n = 1) ∧
      (∀ e ∈ y.1.echo, k < Echo.rank e ∧ e ≠ .final ∧ n ≠ 0) ∧ Next t y.1.echo (n + 1) (y.1.echo.elim k Echo.rank) y.2)
      (advance b p) := by
  induction h with
  | ret => exact .ret trivial
  | coin m f _ ih => exact .coin _ _ fun i => ih i fun e => by cases h' e with | coin _ _ h => exact h i
  | draw l f _ ih => exact .draw _ _ _ fun i => ih i fun e => by cases h' e with | draw _ _ h => exact h i
  | send m f h1 h2 h3 => exact .ret ⟨h1, h2, h3, fun e => by cases h' e with | send _ _ h h' => exact ⟨h, h'⟩⟩
theorem draws_any (p : PartyProg G β) (b : Bool) : Draws (F := F) (fun _ => True) (advance b p) := by
  induction p with
  | ret => exact .ret trivial
  | coin m f ih => exact .coin _ _ ih
  | ask x f ih => cases x with
    | draw l => exact .draw _ _ _ ih
    | send m => exact .ret trivial

/-! ## Views -/
theorem length_nearAll (t : Task G) (l) : (nearAll t l).length = l.length := by induction l <;> simp [nearAll, *]
theorem near_near (t : Task G) (r : Common G) (n) : (r.near t n).near t n = r.near t n := by
  rcases n with _ | _ | _ | _ | n <;> simp [Common.near]
  funext j; split_ifs <;> rfl
theorem nearAll_nearAll (t : Task G) (l) : nearAll t (nearAll t l) = nearAll t l := by
  induction l <;> simp [nearAll, length_nearAll, near_near, *]
theorem getLast?_nearAll (t : Task G) : ∀ l, (nearAll t l).getLast? = l.getLast?.map (·.near t 0)
  | [] => rfl
  | [_] => rfl
  | r :: r' :: l => by
    have := getLast?_nearAll t (r' :: l)
    simp only [nearAll, List.getLast?_cons_cons] at this ⊢; exact this
variable (d d' : Digest G)
@[simp] theorem near_task : d.near.1 = d.1 := by unfold Digest.near; split <;> rfl
@[simp] theorem near_length : d.near.2.length = d.2.length := by unfold Digest.near; split <;> simp [length_nearAll]
@[simp] theorem Digest.near_near : d.near.near = d.near := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d <;> simp [Digest.near, nearAll_nearAll]
@[simp] theorem nameOf_near : nameOf d.near = nameOf d := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d <;> simp [Digest.near, nameOf, getLast?_nearAll]
  cases l.getLast? <;> rfl
theorem near_rid : d.near.rid = d.rid.near := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d <;> simp [Digest.near, Digest.rid, getLast?_nearAll]
  cases l.getLast? <;> rfl
@[simp] theorem nameOf_rid : nameOf d.rid = nameOf d := by
  obtain ⟨t, l⟩ := d; simp only [nameOf, Digest.rid]; cases l.getLast? <;> rfl
theorem held_task (j) : (d.held j).1 = d.1 := by unfold Digest.held; split_ifs <;> simp
theorem near_held (j) : (d.held j).near = d.near := by unfold Digest.held; split_ifs <;> simp
variable {d d'}
theorem near_of_held {j} (h : d.held j = d'.held j) : d.near = d'.near := by rw [← near_held d j, h, near_held]
theorem name_of_near (h : d.near = d'.near) : nameOf d = nameOf d' := by rw [← nameOf_near, h, nameOf_near]
theorem task_of_near (h : d.near = d'.near) : d.1 = d'.1 := by rw [← near_task d, h, near_task]
theorem eq_of_held {j} (h : d.held j = d'.held j) (hj : j ∈ d'.1.old) : d = d' := by
  have := task_of_near (near_of_held h)
  simpa [Digest.held, hj, this] using h
/-- A receiver reads the part of a digest that new parties read. -/
theorem held_new (ok : d.1.Ok) {j} (hj : j ∈ d.1.new) : d.held j = d.near := by
  obtain ⟨⟨ρ | _ | ⟨P, home, no, ρ⟩⟩, l⟩ := d
  · simp [Digest.held, Digest.near]
  · simp [Task.new, Task.to] at hj
  · refine if_neg fun h => ok.2.2.2 ?_
    have a := ok.2.1 h
    simp only [Task.new, Task.to, Option.elim, Moulin.Engine.Setup.on, mem_filter] at a hj
    exact hj.2.symm.trans a.2
theorem aux_near {j} (hj : j ∈ d.1.new) : d.near.2.getLast?.elim [] (·.aux j) = d.2.getLast?.elim [] (·.aux j) := by
  obtain ⟨⟨_ | _ | _⟩, l⟩ := d <;> simp only [Digest.near, getLast?_nearAll]
  cases l.getLast? <;> simp_all [Common.near]
theorem card_on (hG : G.Ok) (ρ) : #(G.on ρ) ≤ 128 := by
  have := card_le_card_of_injOn (s := G.on ρ) (t := Icc 1 128) G.point (fun j _ => by simpa using hG.1 j) (hG.2 ρ).1.injOn
  simpa using this
theorem holders_eq (hG : G.Ok) {s : Name G} (ok : s.1.Ok) (e) : holders (s, e) = e.pieces s.1 := by
  refine if_pos ?_
  have old : #s.1.old ≤ 128 := by
    obtain ⟨⟨_ | _ | _⟩, _⟩ := s
    exacts [card_on hG _, (card_le_card ok.2.1).trans (card_on hG _), (card_le_card ok.2.1).trans (card_on hG _)]
  have new : #s.1.new ≤ 128 := by unfold Task.new; cases s.1.to; exacts [by simp, card_on hG _]
  cases e <;> assumption
theorem honest_new (hG : G.Ok) {t : Task G} (ok : t.Ok) {i} (hi : i ∈ t.new) : (t.new \ G.C).Nonempty := by
  unfold Task.new at hi ⊢
  cases e : t.to with
  | none => simp [e] at hi
  | some ρ =>
    have := ((hG.2 ρ).2.2.2.1.trans_le (ok.1 ρ e))
    rw [← card_pos, Option.elim, ← sdiff_inter_self_left, card_sdiff_of_subset inter_subset_left]; omega
end MoulinBlock.EngineWire
