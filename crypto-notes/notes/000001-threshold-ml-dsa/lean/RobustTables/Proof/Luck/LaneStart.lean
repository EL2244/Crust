import RobustTables.Proof.Luck.BeforeStay
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # (Z1): the facts after the first order -/
noncomputable section
namespace RobustTables.Luck.Lane
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p} {α : Type} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {ε : ℝ}

theorem later_refl (s : X.State) : Later s s :=
  ⟨fun _ h => h, subset_rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ h => h,
    fun _ => subset_rfl, fun _ _ o h => ⟨o, h, rfl, List.prefix_rfl⟩⟩
theorem plays_keep (hk : Sound.Keeps) (fine : X.Fine C C' ε) {A : X.Player α} {s t a} (h : Plays C C' Q key g A s a t) (i : Sane C key s) :
    Sane C key t ∧ Later s t :=
  Path.keeps later_refl (fun _ _ _ => later_trans) (hk p X C C' Q ε key g fine).2 h i
theorem peep_holds {M : Set Item} {y T s r T' t} (h : Plays C C' Q key g (peep M y T) s (r, T') t) (i : g.Holds T) : g.Holds T' := by
  have same {β : Type} {c : X.Player β} {f : β → Two (fun _ => Out) Peep.Reply y} (h : Plays C C' Q key g ((fun a => (f a, T)) <$> c) s (r, T') t) :
      g.Holds T' := by
    obtain ⟨a, -, e⟩ := path_map.1 h
    rwa [(Prod.mk.inj e).2]
  rcases y with y | y
  · exact same (f := id) h
  cases y with
  | early z =>
    obtain ⟨a, ha, e⟩ := path_map.1 h
    have ha := path_call.1 ha
    obtain ⟨b, hb, e'⟩ := mem_fixed_map.1 ha
    have hb := mem_fixed_own.1 hb
    rw [(Prod.mk.inj e).2, (Prod.mk.inj e').1, hb]
    intro z' y hy
    by_cases n : z' = z
    · subst n; rw [update_self] at hy; exact (Option.some.inj hy).symm
    · rw [update_of_ne n] at hy; exact i z' y hy
  | late z => cases z <;> exact same (f := id) h
  | plus κ l n => exact same (f := Prod.fst) h
  | _ => exact same (f := id) h
theorem tell_holds {w N s r t} (h : Plays C C' Q key g (tell Z w N) s r t) (i : g.Holds N.asked) : g.Holds r.2.asked ∧ r.2.fixed = N.fixed := by
  obtain ⟨a, ha, rfl⟩ := path_map.1 h
  have hb := path_serve.1 ha
  exact ⟨(Path.keeps (I := fun u : X.Asked × X.State => g.Holds u.1) (L := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ h i => ⟨peep_holds h i, trivial⟩) hb i).1, rfl⟩
theorem key_set {named r t} (h : Moves C C' Q key g (.inr (.late (.call .key named))) ({}, {}, {}) r t) : t.2.1.desk.book.key = r.1 := by
  obtain ⟨a, ha, e⟩ := mem_fixed_map.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  rw [fixed_lift] at ha
  simp only [step, Desk.Admits, Allows, and_self, if_true, mem_fixed_bind, fixed_lift, Core.note, Desk.note, mem_fixed_pure] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have hb := mem_fixed_serve.1 hb
  simp only [Book.step, if_false, path_map] at hb
  obtain ⟨k, -, e⟩ := hb
  show b.1.2.key = b.1.1
  rw [e]
/-- After the key has shown, it is set and named, and the facts on the network hold. -/
theorem after_key (hk : Sound.Keeps) (fine : X.Fine C C' ε) {r t} (h : Plays C C' Q key g (network C Z (.inr .key) { own := Z.start }) ({}, {}, {}) r t)
    (n : r.1 ≠ none) : Sane C key t ∧ t.2.1.desk.book.key ≠ none ∧ t.1.names none ≠ none ∧ Netted g Z (r.2, t) := by
  have s0 := (hk p X C C' Q ε key g fine).1
  simp only [network, aloud, naming, signers, play, path_bind, path_pure, path_call] at h
  obtain ⟨_, _, ⟨a, s1, h1, b, s2, h2, rfl, rfl⟩, _, _, ⟨c, s3, h3, _, s4, h4, rfl, rfl⟩, rfl, rfl⟩ := h
  have k1 := (hk p X C C' Q ε key g fine).2 _ _ _ _ h1 s0
  have k2 := plays_keep hk fine h2 k1.1
  have k3 := plays_keep hk fine h3 k2.1
  have k4 := (hk p X C C' Q ε key g fine).2 _ _ _ _ h4 k3.1
  have t2 := tell_holds h2 (fun _ _ h => nomatch h)
  have t3 := tell_holds h3 t2.1
  obtain ⟨k, ek⟩ := Option.ne_none_iff_exists'.1 n
  refine ⟨k4.1, by rw [k4.2.key k (k3.2.key k (k2.2.key k ((key_set h1).trans ek)))]; simp, ?_, ⟨fun y hy => ?_, t3.1⟩⟩
  · have e := mem_fixed_pure.1 h4
    rw [(Prod.mk.inj e).2]
    simp only [Front.note]
    split
    · simp
    · rename_i hn; simpa using hn
  · simp [t3.2, t2.2] at hy

end RobustTables.Luck.Lane
