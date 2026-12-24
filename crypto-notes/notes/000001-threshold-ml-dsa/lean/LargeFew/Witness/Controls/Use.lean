import LargeFew.Witness.Controls.Lists
import MoulinTables.Witness.Steady

/-! # Controls on one use: each of five rules is needed

Each script runs beside the true vault, with one honest helper, one honest signer, a key that passes its test and a fixed hash that gives each message one admitted
challenge. With all rules kept, Controls.kept says that no script gets what these get. -/
noncomputable section
namespace LargeFew.Controls
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item KeyTest)
open MoulinTables.Witness (Steady)
open LargeFew.Plays (Steps)
variable {r : Option Rule} {H : Bytes → Out} {key : Key} {m m' : Bytes} {c c' : Chal} {P : Book tiny → Prop} {l : Steps tiny}

/-- From the key to the first Take. -/
def stock : Steps tiny := making ++ handing 1
theorem has_free (s) : (req s).Has (.attempt (nm 0)) ∧ (req s).Has (.attempt (nm 1)) ∧ (req s).Has (.kit (nm 0)) ∧ (req s).Has (.kit (nm 1)) := by
  simp [Request.Has, all_attempts, all_kits]
theorem from_stock (hk : KeyTest key.2) (h : ∀ B V M F, Now key B B V M F (B.lists 0) (B.called 0) (fun _ => none) →
    (¬ On r .once → ∀ s, bundles (req s) ⊆ B.stock 0) → B.salts 0 = 1 → (∀ a, (req 2, a) ∉ B.committed) → B.Lets ∅ (.take 0 (req 1) 0) →
    (∀ y, (req 1).Has y → M y = .free) → (req 1, 0) ∈ F → (req 1, 1) ∈ F → Leads r H key l B V P) : ∃ e ∈ played r H key (stock ++ l), P e.1.2 := by
  refine Leads.played ?_
  rw [stock, List.append_assoc]
  refine on_making hk fun B V b st sa cm _ _ _ rc => on_handing b (st 1) (by simp [sa]) (by simp [cm]) fun B' V' b' a₁ a₂ a₃ a₄ a₅ a₆ _ a₈ => ?_
  exact h B' V' _ _ (rc ▸ a₈ ▸ b'.now) (fun z s => a₁ z ▸ st s) a₂ (fun a z => by simpa [cm, req_inj] using a₃ _ a z) a₄ (fun y z => by simp [a₅, z])
    (by simp [a₆]) (by simp [a₆])
theorem releases {B : Book tiny} {S : Coin tiny → Option (Record tiny)} {n n' t t' a g g'} (e : B.records = update (update S n (some t)) n' (some t')) (ne : n ≠ n')
    (u : t.list = listOf n m [(a, g)]) (w : t'.list = listOf n' m' [(a, g')]) (x : t.passed = some 0) (y : t'.passed = some 0) : TwoReleases B :=
  ⟨n, n', t, t', 0, 0, ne, by simp [e, ne], by simp [e], x, y, by rw [u, w]; rfl⟩
theorem done {B : Book tiny} {V} (h : P B) : Leads r H key [] B V P := Plays.reaches_pure h

/-- Control: let a helper keep the groups and wires that it hands. A second hand-off under a new salt frees the attempt that was released, and some end has a second release. -/
theorem once_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := tiny) ∅ ∅ ∧
    ∃ e ∈ played (some .once) H key (stock ++ (single (req 1, 0) m 0 0 ++ (handing 2 ++ (single (req 2, 0) m' 0 1 ++ [])))), TwoReleases e.1.2 := by
  refine ⟨tiny_ok, from_stock hk fun B V M F h st sa new _ free c₀ _ => ?_⟩
  refine h.on_single hc rfl c₀ two_pos two_pos (free _ (has_free 1).1) (free _ (has_free 1).2.2.1) fun B₁ V₁ _ _ _ v t h₁ _ u _ w x _ _ _ => ?_
  refine on_handing h₁.base (h₁.rest.1 ▸ st (by simp) 2) (by rw [h₁.rest.2.1, sa]) (h₁.rest.2.2.2 ▸ new) fun B₂ V₂ b _ _ _ _ a₅ a₆ _ a₈ => ?_
  refine b.now.on_single hc' rfl (by simp [a₆]) two_pos one_lt_two (by simp [a₅, (has_free 2).1]) (by simp [a₅, (has_free 2).2.2.2])
    fun B₃ _ _ _ _ v' t' h₃ _ u' _ w' x' _ _ _ => done ?_
  exact releases (by rw [h₃.records, a₈, h₁.records]) (by simp [req_inj]) (w.trans u) (w'.trans u') x x'
/-- Control: let Take not ask for the newest salt. A second Take of one request frees the attempt that was released, and some end has a second release. -/
theorem newest_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := tiny) ∅ ∅ ∧
    ∃ e ∈ played (some .newest) H key (stock ++ (single (req 1, 0) m 0 0 ++ ((fun _ => .take 0 (req 1) 0) :: (single (req 1, 1) m' 0 1 ++ [])))), TwoReleases e.1.2 := by
  refine ⟨tiny_ok, from_stock hk fun B V M F h _ _ _ lets free c₀ c₁ => ?_⟩
  refine h.on_single hc rfl c₀ two_pos two_pos (free _ (has_free 1).1) (free _ (has_free 1).2.2.1) fun B₁ V₁ _ _ _ v t h₁ _ u _ w x _ _ _ => ?_
  have lets₁ : B₁.Lets ∅ (.take 0 (req 1) 0) := by unfold Lets at lets ⊢; rw [h₁.rest.2.2.1, h₁.rest.2.2.2]; exact lets
  refine on_pure (o := (True, B₁.taken 0 (req 1) 0)) h₁.base.key rfl (by
    simp only [actBy]; rw [if_pos ⟨mem_univ _, ⟨rfl, rfl, rfl⟩, by simp, nofun⟩, if_pos (by exact lets₁)]; rfl) ?_
  have b : Base key (B₁.taken 0 (req 1) 0) V₁ := { h₁.base with took := by funext j a; rw [Subsingleton.elim j 0]; simp [taken, h₁.base.took] }
  refine b.now.on_single hc' rfl (by simp [taken, h₁.coins, c₁]) two_pos one_lt_two (by simp [taken_mark, (has_free 1).1]) (by simp [taken_mark, (has_free 1).2.2.2])
    fun B₃ _ _ _ _ v' t' h₃ _ u' _ w' x' _ _ _ => done ?_
  exact releases (by rw [h₃.records, ← h₁.records]; rfl) (by simp) (w.trans u) (w'.trans u') x x'
/-- Control: let a showing also free the position that has passed. Its attempt is listed again, and some end has a second release. -/
theorem final_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := tiny) ∅ ∅ ∧
    ∃ e ∈ played (some .final) H key (stock ++ (single (req 1, 0) m 0 0 ++ ((fun _ => .show 0 (req 1, 0) 0) :: (single (req 1, 1) m' 0 1 ++ [])))), TwoReleases e.1.2 := by
  refine ⟨tiny_ok, from_stock hk fun B V M F h _ _ _ _ free c₀ c₁ => ?_⟩
  refine h.on_single hc rfl c₀ two_pos two_pos (free _ (has_free 1).1) (free _ (has_free 1).2.2.1) fun B₁ V₁ _ _ _ v t h₁ hv u a w x _ ma old => ?_
  refine h₁.on_show hv (by omega) (fun _ => ⟨t, update_self .., w, x⟩) fun B₂ M₂ f₁ f₂ h₂ => ?_
  refine h₂.on_single hc' rfl (by simp [c₁]) two_pos one_lt_two (f₁ _ ma (by simp [u, listOf]))
    (f₂ _ ((old (.kit (nm 1)) nofun (by simp [nm_ne.symm])).trans (free _ (has_free 1).2.2.2))) fun B₃ _ _ _ _ v' t' h₃ _ u' _ w' x' _ _ _ => done ?_
  exact releases h₃.records (by simp) (w.trans u) (w'.trans u') x x'

/-- A list of two positions, masked together and answered together, up to the ask for the first one. -/
def double (n : Coin tiny) (m : Bytes) : Steps tiny :=
  listing n m [(nm 0, nm 0), (nm 1, nm 1)] ++ [masking n 2, numbering n 0, numbering n 1, opening n 2, masking n 0, asking n]
attribute [local simp] View.told View.picks View.answered listOf Listing.items Listing.at nm_ne
/-- Control: let a kit stay listed when it is masked. After a pass at the first of two positions the showing frees the second kit, and at some end it has shown a
number on two lists. -/
theorem masked_needed (hk : KeyTest key.2) (hc : Steady H key m c) (hc' : Steady H key m' c') : Bounded (p := tiny) ∅ ∅ ∧
    ∃ e ∈ played (some .masked) H key (stock ++ (double (req 1, 0) m ++ ((fun _ => .show 0 (req 1, 0) 0) :: (single (req 1, 1) m' 1 1 ++ [])))), TwoNumbers e.1.2 := by
  refine ⟨tiny_ok, from_stock hk fun B V M F h _ _ _ _ free c₀ c₁ => ?_⟩
  obtain ⟨f₁, f₂, f₃, f₄⟩ := has_free 1
  simp only [double, List.append_assoc, List.cons_append, List.nil_append]
  refine h.on_listing c₀ (by simp) (by simp) (by simp [free _ f₁, free _ f₂, free _ f₃, free _ f₄]) (by simp [pairs]) fun B₁ sd h₁ => ?_
  refine h₁.on_step rfl (update_self ..) rfl rfl hc (by simp) fun B₂ V₂ πs len h₂ => ?_
  obtain ⟨π, π', rfl⟩ := List.length_eq_two.1 len
  refine h₂.on_number (i := 0) (π := π) (by simp [numbering, viewIn, h₂.lists]) (update_self ..) rfl rfl (.inl rfl) rfl (by simp) fun B₃ D h₃ => ?_
  refine h₃.on_number (i := 1) (π := π') (by simp [numbering, viewIn, h₃.lists]) (update_self ..) rfl (by simp) (.inl rfl) rfl (by simp) fun B₄ D' h₄ => ?_
  refine h₄.on_step (numbers := [D, D']) (count := 0) (by simp [opening, numbersIn, h₄.records, List.range_succ]) (update_self ..) rfl rfl hc (by simp)
    fun B₅ V₅ πs len h₅ => ?_
  obtain rfl := List.length_eq_zero_iff.1 len
  refine h₅.on_step rfl (update_self ..) rfl rfl hc (by simp) fun B₆ V₆ πs len h₆ => ?_
  obtain rfl := List.length_eq_zero_iff.1 len
  refine h₆.on_ask (y := (π, D)) (by simp only [asking, viewIn, h₆.lists, update_self]; rfl) (update_self ..) rfl (.inl rfl) (by simp)
    (by simp; intro i lt; interval_cases i <;> simp) two_pos rfl fun B₇ h₇ => ?_
  refine h₇.on_show (update_self ..) (by simp) (by simp) fun B₈ M₈ g₁ _ h₈ => ?_
  refine h₈.on_single hc' rfl (by simp [c₁]) one_lt_two one_lt_two (g₁ _ (by simp) (by simp)) (g₁ _ (by simp) (by simp))
    fun B₉ _ _ _ _ v' t' h₉ _ u' _ w' _ x' _ _ => done ?_
  exact ⟨(req 1, 0), (req 1, 1), _, t', 1, 0, by simp, by rw [h₉.records, update_of_ne (by simp)]; exact update_self .., by rw [h₉.records, update_self], by simp, x',
    by rw [w', u']; rfl⟩
/-- Control: let a showing pass with no test. With no verdict at the first of two positions the second attempt is freed, and at some end it stands in two complete lists
with no pass before it. -/
theorem showing_needed (hk : KeyTest key.2) (hc : Steady H key m c) : Bounded (p := tiny) ∅ ∅ ∧
    ∃ e ∈ played (some .showing) H key (stock ++ (listing (req 1, 0) m [(nm 0, nm 0), (nm 1, nm 1)] ++ (masking (req 1, 0) 1 :: (fun _ => .step 0 (req 1, 0) [0] 0 ()) ::
      masking (req 1, 0) 0 :: (fun _ => .show 0 (req 1, 0) 0) :: (listing (req 1, 1) m' [(nm 1, nm 1)] ++ [])))), TwoLive e.1.2 := by
  refine ⟨tiny_ok, from_stock hk fun B V M F h _ _ _ _ free c₀ c₁ => ?_⟩
  obtain ⟨f₁, f₂, f₃, f₄⟩ := has_free 1
  refine h.on_listing c₀ (by simp) (by simp) (by simp [free _ f₁, free _ f₂, free _ f₃, free _ f₄]) (by simp [pairs]) fun B₁ sd h₁ => ?_
  refine h₁.on_step rfl (update_self ..) rfl rfl hc (by simp) fun B₂ V₂ πs len h₂ => ?_
  obtain ⟨π, rfl⟩ := List.length_eq_one_iff.1 len
  refine h₂.on_step rfl (update_self ..) rfl rfl hc (by simp) fun B₃ V₃ πs len h₃ => ?_
  obtain rfl := List.length_eq_zero_iff.1 len
  refine h₃.on_step rfl (update_self ..) rfl rfl hc (by simp) fun B₄ V₄ πs len h₄ => ?_
  obtain rfl := List.length_eq_zero_iff.1 len
  refine h₄.on_show (update_self ..) (by simp) (by simp) fun B₅ M₅ g₁ _ h₅ => ?_
  refine h₅.on_listing (by simp [c₁]) (by simp) (by simp) (by simpa using ⟨g₁ _ (by simp) (by simp), g₁ _ (by simp [nm_ne.symm]) (by simp)⟩) (by simp [pairs])
    fun B₆ sd' h₆ => done ?_
  exact ⟨(req 1, 0), (req 1, 1), _, _, 1, 0, .attempt (nm 1), by simp, by rw [h₆.records, update_of_ne (by simp)]; exact update_self .., by rw [h₆.records, update_self],
    ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, by simp, by simp⟩
/-- Witness: a stock key, a fixed hash and two messages meet the premises. -/
theorem steady_met : ∃ (H : Bytes → Out) (key : Key) (m m' : Bytes) (c c' : Chal), key.2 ∈ Stock.key.support ∧ KeyTest key.2 ∧ Steady H key m c ∧ Steady H key m' c' ∧
    modq (scale c key.2.1) - modq (scale c' key.2.1) ≠ (0 : Vec 5 Fq) := by
  obtain ⟨H, key, m, m', _, c, a, b, _, _, _, d, e, _, f⟩ := MoulinTables.Witness.steady_met
  exact ⟨H, key, m, m', c, -c, a, b, d, e, f⟩

end LargeFew.Controls
