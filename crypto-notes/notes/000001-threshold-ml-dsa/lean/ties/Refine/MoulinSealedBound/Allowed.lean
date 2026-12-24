import Refine.MoulinSealedBound.Fresh.Statement
import Refine.MoulinSealedBound.Keys.Fresh.Statement
import Refine.MoulinSealedBound.Ids.Statement
import Refine.MoulinSealedBound.Proof.Forks
/-! # What the premises on the attacker allow

The bounds with no copy and no repeated draw would also hold if Sound barred more or the chance kept a budget, those with a cap on starts if more calls counted as starts, and those counted in identifiers if the
count read more than identifiers. These claims fix these from the other side. -/
namespace Refine.MoulinSealedBound
open Classical Finset Common Common.Threshold MoulinMajority MoulinMajority.Sealed.OnBytes Shared.Games Moulin.Proof
open Refine.Moulin (part)

/-- The program can begin with the calls of the list, at some draws and answers. -/
inductive Begins {Q α : Type} {R : Q → Type} : Prog Q R α → List Q → Prop
  | none (p) : Begins p []
  | draw {β : Type} {q : PMF β} {k b l} : b ∈ q.support → Begins (k b) l → Begins (.draw q k) l
  | ask {x k y l} : Begins (k y) l → Begins (.ask x k) (x :: l)
/-- A program is allowed if on each path no call copies a process and any two starts differ in the machine, the period or the seed. -/
def Fresh.Allows : Prop := ∀ (G : Setup) (V α : Type) (A : Prog (Call G V) Call.Reply α), (∀ l, Begins A l → (∀ i run p p', .step i run (.inr (.copy p p')) ∉ l) ∧
  l.Pairwise (fun x y => ∀ i t u run p task run' p' task', x = .step i run (.inr (.open p task t u)) → y ≠ .step i run' (.inr (.open p' task' t u)))) → Fresh.Sound A []
/-- The chance with no budget is at least the chance under each condition on the record, the trivial one included. -/
def Fresh.Wider : Prop := ∀ (G : Setup) (V α : Type) (N : Setting G V) K r (win : Goal (layered N.form) α) A P,
  Refine.Moulin.upper (fun d => playWith N (tablesOf K r d) P win A True) ≤ Fresh.free N K r win A
/-- The same as Allows with key generation, where the two starts may also differ in the kind of task alone. Only starts of key generation count against the cap. -/
def Keys.Fresh.Allows : Prop := ∀ (G : Setup), (∀ (α : Type) (A : Prog (Keys.Call G) Keys.Call.Reply α), (∀ l, Begins A l → (∀ i run p p', .step i run (.inr (.copy p p')) ∉ l) ∧
  l.Pairwise (fun x y => ∀ i t u run p task run' p' task', x = .step i run (.inr (.open p task t u)) → y = .step i run' (.inr (.open p' task' t u)) → part task 1 ≠ part task' 1)) →
    Keys.Fresh.Sound A []) ∧ ∀ x : Keys.Call G, x.makes → ∃ i run p task t u, x = .step i run (.inr (.open p task t u)) ∧ part task 1 = [1]
/-- Where all marked steps carry identifiers from a set of at most S, however many steps these are, the count takes nothing from a goal. -/
def Ids.Allows : Prop := ∀ (G : Setup) (V α : Type) (D : Form G V) (S : ℕ) (R : Finset Dig) (win : Goal (layered D) α) a g o, #R ≤ S →
  (∀ i run x word t rid age notes, .step i run x (word, some (t, rid, age)) notes ∈ g.log.events → rid ∈ R) → fixed o (Ids.fewIds S win a g) = fixed o (win a g)

theorem Fresh.allows : Fresh.Allows := fun G V α A => by
  suffices ∀ L, (∀ l, Begins A l → (∀ i run p p', .step i run (.inr (.copy p p')) ∉ l) ∧ l.Pairwise _ ∧ ∀ x ∈ l, ∀ z ∈ Fresh.named x, z ∉ L) → Fresh.Sound A L from
    fun a => this [] fun l b => ⟨(a l b).1, (a l b).2, fun _ _ _ _ => List.not_mem_nil⟩
  induction A with
  | ret => exact fun _ _ => trivial
  | draw q k ih => exact fun L a b hb => ih b L fun l w => a l (.draw hb w)
  | ask x k ih =>
    refine fun L a => ?_
    have one := fun y => a [x] (.ask (y := y) (.none _))
    have some' : Nonempty x.Reply := by cases x <;> first | exact ⟨none⟩ | exact ⟨[]⟩ | exact ⟨(PMF.support_nonempty (Box.Ora.law _)).some⟩ | exact ⟨(PMF.support_nonempty (Fun.law _)).some⟩
    obtain ⟨y₀⟩ := some'
    refine ⟨fun i run p p' e => (one y₀).1 i run p p' (e ▸ List.mem_cons_self), (one y₀).2.2 x List.mem_cons_self, fun y => ih y _ fun l w => ?_⟩
    obtain ⟨a, b, c⟩ := a _ (.ask w)
    refine ⟨fun i run p p' m => a i run p p' (List.mem_cons_of_mem _ m), (List.pairwise_cons.1 b).2, fun y hy z hz m => ?_⟩
    refine (List.mem_append.1 m).elim (fun m => ?_) (c y (List.mem_cons_of_mem _ hy) z hz)
    unfold Fresh.named at m hz
    split at m <;> split at hz <;> simp only [List.mem_singleton, List.not_mem_nil] at m hz
    obtain ⟨rfl, e, rfl⟩ : _ ∧ _ ∧ _ := by simpa using m.symm.trans hz
    cases Fin.ext e
    exact (List.pairwise_cons.1 b).1 _ hy _ _ _ _ _ _ _ _ _ rfl rfl
theorem Fresh.wider : Fresh.Wider := fun G V α N K r win A P => by
  refine upper_mono (fun d => ?_) fun d => PMF.coe_le_one _ _
  have bind' {β γ : Type} (p : PMF β) (f : β → PMF γ) (φ) : avg (p.bind f) φ = avg p fun b => avg (f b) φ := avg_bind ..
  show playWith N _ _ win A True ≤ playWith N _ _ win A True
  rw [← avg_true, ← avg_true, playWith, playWith, bind', bind']
  refine Hop.avg_le_avg fun y _ => ?_
  rw [bind', bind']
  refine Hop.avg_le_avg fun w _ => ?_
  rw [Hop.avg_map, Hop.avg_map]
  refine Hop.avg_le_avg fun b _ => ?_
  dsimp only [Function.comp]
  split_ifs with u v
  exacts [le_rfl, (v (u.imp_right fun u => ⟨u.1, trivial⟩)).elim, zero_le_one, le_rfl]
theorem Keys.Fresh.allows : Keys.Fresh.Allows := fun G => ⟨fun α A => by
  suffices ∀ L, (∀ l, Begins A l → (∀ i run p p', .step i run (.inr (.copy p p')) ∉ l) ∧ l.Pairwise _ ∧ ∀ x ∈ l, ∀ z ∈ Keys.Fresh.named x, z ∉ L) → Keys.Fresh.Sound A L from
    fun a => this [] fun l b => ⟨(a l b).1, (a l b).2, fun _ _ _ _ => List.not_mem_nil⟩
  induction A with
  | ret => exact fun _ _ => trivial
  | draw q k ih => exact fun L a b hb => ih b L fun l w => a l (.draw hb w)
  | ask x k ih =>
    refine fun L a => ?_
    have one := fun y => a [x] (.ask (y := y) (.none _))
    have some' : Nonempty x.Reply := by cases x <;> first | exact ⟨none⟩ | exact ⟨[]⟩ | exact ⟨(PMF.support_nonempty (Box.Ora.law _)).some⟩ | exact ⟨(PMF.support_nonempty (Fun.law _)).some⟩
    obtain ⟨y₀⟩ := some'
    refine ⟨fun i run p p' e => (one y₀).1 i run p p' (e ▸ List.mem_cons_self), (one y₀).2.2 x List.mem_cons_self, fun y => ih y _ fun l w => ?_⟩
    obtain ⟨a, b, c⟩ := a _ (.ask w)
    refine ⟨fun i run p p' m => a i run p p' (List.mem_cons_of_mem _ m), (List.pairwise_cons.1 b).2, fun y hy z hz m => ?_⟩
    refine (List.mem_append.1 m).elim (fun m => ?_) (c y (List.mem_cons_of_mem _ hy) z hz)
    unfold Keys.Fresh.named at m hz
    split at m <;> split at hz <;> simp only [List.mem_singleton, List.not_mem_nil] at m hz
    obtain ⟨rfl, q, e, rfl⟩ : _ ∧ _ ∧ _ ∧ _ := by simpa using m.symm.trans hz
    cases Fin.ext e
    exact (List.pairwise_cons.1 b).1 _ hy _ _ _ _ _ _ _ _ _ rfl rfl q, fun x h => by
  unfold Keys.Call.makes at h
  split at h
  exacts [⟨_, _, _, _, _, _, rfl, of_decide_eq_true h⟩, nomatch h]⟩
theorem Ids.allows : Ids.Allows := fun G V α D S R win a g o r h => by
  have : #(Ids.ids g.log) ≤ S := (card_le_card fun rid m => by
    obtain ⟨e, he, q⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 m)
    split at q
    · cases q; exact h _ _ _ _ _ _ _ _ he
    · cases q).trans r
  simp only [Ids.fewIds, this, and_true, bind_pure]
theorem allowed : Fresh.Allows ∧ Fresh.Wider ∧ Keys.Fresh.Allows ∧ Ids.Allows := ⟨Fresh.allows, Fresh.wider, Keys.Fresh.allows, Ids.allows⟩
end Refine.MoulinSealedBound
