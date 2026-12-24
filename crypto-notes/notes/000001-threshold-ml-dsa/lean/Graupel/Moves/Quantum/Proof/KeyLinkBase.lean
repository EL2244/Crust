import Graupel.Moves.Proof.RareKeyBets
import Graupel.Moves.Quantum.Proof.KeyPlan
/-! # Names for the pair keys of runs

A handle is an ordered pair of parties with a number. The machine that first forms a hidden pair key writes the half under its
own capsule, so that the key is the name of a new handle. -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Link
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem} {CT : Type} {u : ℕ}

abbrev Handle (u : ℕ) := (Party × Party) × Fin (2 * u)
/-- The parties that an input under a pair key names. -/
def duo : PrfIn CT → Option (Finset Party)
  | .tag t => some {t.lo.party, t.hi.party} | .point _ a b _ => some {a.party, b.party} | .stored _ a b => some {a, b} | _ => none
variable (v : Vault L kem) (γ : Ghost L kem (Handle u)) (x : Door L kem)
/-- The call forms a hidden pair key whose own half is new, and η is a handle of its parties that is not made. -/
def New (z : Spot L kem.CT) (η : Handle u) (e : Seat L × Seat L) : Prop := ∃ s ek r me k tid got y d, x = .key s ek (.link r me k tid got) ∧
  (v.ring s).sent r k = some y ∧ v.dest s r k = some d ∧ s ∉ v.fallen ∧ d ∉ v.fallen ∧ me ≠ k ∧
  (∀ κ, .used (.capsule y.1 s d) κ (half me k tid y.1 got me k) true ∉ v.log) ∧ γ.W z = none ∧
  (∀ h, v.label s (.got got) = some h → γ.W (cell h (half me k tid y.1 got k me)) = none) ∧
  z = cell (.capsule y.1 s d) (half me k tid y.1 got me k) ∧ η.1 = (me.party, k.party) ∧ γ.tied η = none ∧ e = (s, d)
/-- The ghost with this point and this handle. -/
def put (z : Spot L kem.CT) (η : Handle u) (e : Seat L × Seat L) (c : Key) : Ghost L kem (Handle u) :=
  ⟨update γ.W z (some (η, c)), update γ.tied η (some e)⟩
def plant (x : Door L kem) (v : Vault L kem) (γ : Ghost L kem (Handle u)) (c : Key) : Ghost L kem (Handle u) :=
  if h : ∃ t : Spot L kem.CT × Handle u × Seat L × Seat L, New v γ x t.1 t.2.1 t.2.2 then put γ h.choose.1 h.choose.2.1 h.choose.2.2 c else γ
variable (L kem u) in
def naming : Naming L kem := ⟨Handle u, fun η x => duo x = some {η.1.1, η.1.2}, fun e _ => e, ⟨fun _ => none, fun _ => none⟩, plant⟩
theorem plant_cases (c) : (plant x v γ c = γ ∧ ∀ z η e, ¬ New v γ x z η e) ∨ ∃ z η e, New v γ x z η e ∧ plant x v γ c = put γ z η e c := by
  unfold plant
  split
  · rename_i h; exact .inr ⟨_, _, _, h.choose_spec, rfl⟩
  · rename_i h; exact .inl ⟨rfl, fun z η e n => h ⟨(z, η, e), n⟩⟩
variable {v γ x} {z z' : Spot L kem.CT} {η η' : Handle u} {e e' : Seat L × Seat L} {c c' : Key}
theorem New.free (n : New v γ x z η e) : γ.W z = none ∧ γ.tied η = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, a, -, -, -, b, -⟩ := n; exact ⟨a, b⟩
theorem put_W (m : (put γ z η e c).W z' = some (η', c')) : z' = z ∧ η' = η ∧ c' = c ∨ z' ≠ z ∧ γ.W z' = some (η', c') := by
  by_cases o : z' = z
  · subst o; simp only [put, update_self, Option.some.injEq, Prod.mk.injEq] at m; exact .inl ⟨rfl, m.1.symm, m.2.symm⟩
  · exact .inr ⟨o, (update_of_ne o ..).symm.trans m⟩
theorem New.stays (n : New v γ x z η e) (m : γ.tied η' = some e') : (put γ z η e c).tied η' = some e' :=
  (update_of_ne (fun o => by rw [o, n.free.2] at m; cases m) ..).trans m
theorem New.keeps (n : New v γ x z η e) {w} (m : γ.W z' = some w) : (put γ z η e c).W z' = some w :=
  (update_of_ne (fun o => by rw [o, n.free.1] at m; cases m) ..).trans m
theorem stays (m : γ.tied η = some e) : (plant x v γ c).tied η = some e := by
  rcases plant_cases v γ x c with ⟨p, -⟩ | ⟨_, _, _, n, p⟩ <;> rw [p]; exacts [m, n.stays m]
theorem two_ways {α : Type} [DecidableEq α] {a b p q : α} (m : ({a, b} : Finset α) = {p, q}) : (a, b) ∈ ({(p, q), (q, p)} : Finset (α × α)) := by
  simpa [Prod.ext_iff] using Set.pair_eq_pair_iff.1 (by simpa using congrArg (fun s : Finset α => (s : Set α)) m)
theorem few {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] (o : Option (Finset α)) {I : Fintype ((α × α) × β)}
    {D : DecidablePred fun η : (α × α) × β => o = some {η.1.1, η.1.2}} : #{η : (α × α) × β | o = some {η.1.1, η.1.2}} ≤ 2 * Fintype.card β := by
  by_cases z : ∃ p q, o = some {p, q}
  swap; · rw [filter_eq_empty_iff.2 fun η _ m => z ⟨_, _, m⟩]; exact Nat.zero_le _
  obtain ⟨p, q, z⟩ := z
  refine (card_le_card (t := {(p, q), (q, p)} ×ˢ univ) fun η m => ?_).trans ?_
  · exact mem_product.2 ⟨two_ways (Option.some.inj ((mem_filter.1 m).2.symm.trans z)), mem_univ _⟩
  · rw [card_product, card_univ]
    exact Nat.mul_le_mul_right _ card_le_two
variable {κ : Pairs L kem} {Q : ℕ} {ρ : Room L} {l : List (Mark L kem.CT)}
/-- A pair key is formed on the numbers and toward the machine of the capsule that was sent. -/
theorem aimed_of (a : Sane κ Q ρ (v, l)) {s ek r me k tid got y} (o : .odd ∉ warned l v (.key s ek (.link r me k tid got)) ++ l)
    (m : (v.ring s).sent r k = some y) : me ≠ k ∧ ∃ d, .aimed s r me k tid d ∈ l ∧
      (v.dest s r k = some d ∧ .wrapped y.1 y.2 s d true ∈ v.log ∨ v.dest s r k = none ∧ d ∈ v.fallen) := by
  have p : ¬ Odd l v s (.link r me k tid got) := fun p => o (by simp [warned, p])
  simp only [Odd, m, Option.isSome_some, true_and, not_forall, not_not] at p
  obtain ⟨d, p⟩ := p
  obtain ⟨me', tid', d', p', q⟩ := a.sent _ _ _ _ m
  obtain ⟨ne, -, same⟩ := a.seated (List.suffix_refl _) (fun z => o (List.mem_append_right _ z)) p p'
  obtain rfl : d' = d := by rcases same with w | w; exacts [by cases w; rfl, absurd rfl w.1]
  exact ⟨ne, _, p, q⟩
theorem fit (a : Sane κ Q ρ (v, l)) (o : .odd ∉ warned l v x ++ l) (f : Fit 4 γ l) : Fit 4 (plant x v γ c) l := by
  rcases plant_cases v γ x c with ⟨p, -⟩ | ⟨z, η, e, n, p⟩ <;> rw [p]; · exact f
  intro z' η' c' m
  rcases put_W m with ⟨rfl, rfl, rfl⟩ | ⟨-, m⟩
  · obtain ⟨s, ek, r, me, k, tid, got, y, d, rfl, i, j, -, -, -, -, -, -, rfl, -, -, rfl⟩ := n
    obtain ⟨-, d', w, ⟨w', -⟩ | ⟨w', -⟩⟩ := aimed_of a o i <;> cases j.symm.trans w'
    exact ⟨_, update_self .., .inr (.inl ⟨_, _, _, _, _, _, _, _, r, rfl, rfl, w, rfl⟩)⟩
  · obtain ⟨e', i, j⟩ := f _ _ _ m
    exact ⟨e', n.stays i, j⟩
theorem blind {v' : Vault L kem} (a : Like v v') (o : c' = c ∨ ∃ s ek r me k tid got y h, x = .key s ek (.link r me k tid got) ∧
    (v.ring s).sent r k = some y ∧ v.label s (.got got) = some h ∧ γ.W (cell h (half me k tid y.1 got k me)) ≠ none) :
    plant x v' γ c' = plant x v γ c := by
  have same : New v' γ x = New v γ x := by
    funext z η e
    have u (h y) : (∀ k, .used h k y true ∉ v'.log) ↔ ∀ k, .used h k y true ∉ v.log := by simpa using (a.used h y).not
    simp only [New, a.sent, a.dest, a.fallen, a.label, u]
  rcases o with rfl | ⟨s, ek, r, me, k, tid, got, y, h, rfl, i, j, w⟩
  · simp only [plant, same]
  have no {z η e} : ¬ New v γ (.key s ek (.link r me k tid got)) z η e := fun ⟨_, _, _, _, _, _, _, _, _, p, q, _, _, _, _, _, _, t, _⟩ => by
    cases p; cases i.symm.trans q; exact w (t h j)
  rw [plant, plant, dif_neg fun ⟨_, n⟩ => no (same ▸ n), dif_neg fun ⟨_, n⟩ => no n]
theorem written : Written 4 (naming L kem u) := by
  refine ⟨fun _ _ => rfl, fun γ => (∀ z η c, γ.W z = some (η, c) → γ.tied η ≠ none ∧ ∃ ct a b y, z = cell (.capsule ct a b) y ∧ Paired y) ∧
    ∀ z z' η c c', γ.W z = some (η, c) → γ.W z' = some (η, c') → z = z', ⟨fun _ _ _ m => (by cases m), fun _ _ _ _ _ m => (by cases m)⟩, fun γ ⟨a, b⟩ => ⟨b, fun z m => ?_, fun x v c => ?_⟩⟩
  · obtain ⟨⟨η, c⟩, m⟩ := Option.ne_none_iff_exists'.1 m
    obtain ⟨-, _, _, _, y, rfl, p⟩ := a z η c m
    exact .inr ⟨_, y, rfl, le_refl 3, .inl p⟩
  change (_ ∧ _) ∧ ∀ z, (plant x v γ c).W z = _ ∨ _
  simp only [naming]
  rcases plant_cases v γ x c with ⟨p, -⟩ | ⟨z, η, e, n, p⟩ <;> rw [p]; · exact ⟨⟨a, b⟩, fun _ => .inl rfl⟩
  refine ⟨⟨fun z' η' c' m => ?_, fun z₁ z₂ η' c₁ c₂ m m' => ?_⟩, fun z' => ?_⟩
  · rcases put_W m with ⟨rfl, rfl, rfl⟩ | ⟨-, m⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl, -⟩ := n
      exact ⟨by simp [put], _, _, _, _, rfl, trivial⟩
    · obtain ⟨e', i⟩ := Option.ne_none_iff_exists'.1 (a _ _ _ m).1
      exact ⟨by rw [n.stays i]; nofun, (a _ _ _ m).2⟩
  · rcases put_W m with ⟨rfl, rfl, -⟩ | ⟨-, i⟩ <;> rcases put_W m' with ⟨rfl, w, -⟩ | ⟨-, j⟩
    exacts [rfl, absurd n.free.2 (a _ _ _ j).1, absurd (w ▸ n.free.2) (a _ _ _ i).1, b _ _ _ _ _ i j]
  · by_cases o : z' = z
    swap; · exact .inl (update_of_ne o ..)
    subst o
    refine .inr ⟨n.free.1, ?_⟩
    obtain ⟨s, ek, r, me, k, tid, got, y, d, rfl, i, -, -, -, ne, w, -, -, rfl, -⟩ := n
    refine ⟨_, _, rfl, w, fun q m => ?_⟩
    simp only [probed, i, Option.map_some, Option.mem_def, Option.some.injEq] at m
    subst m
    exact fun t => ne (PrfIn.pair.inj t).1.symm
end Graupel.Reshare.Moves.Named.Link
