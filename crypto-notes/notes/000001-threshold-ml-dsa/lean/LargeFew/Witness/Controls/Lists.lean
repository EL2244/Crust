import LargeFew.Witness.Controls.Script

/-! # Lists served by a script, with one rule dropped -/
noncomputable section
namespace LargeFew.Controls
open Common Common.KeyOnly Finset Function Classical Book
open MoulinCores (Chal)
open MoulinTables (Name Item Position)
open MoulinTables.Witness (Steady)
open LargeTables (Long)
open LargeFew.Plays (Steps Reaches reaches_pure reaches_bind reaches_vault gives_pick)
variable {r : Option Rule} {H : Bytes → Out} {key : Key} {B₀ B : Book tiny} {V : Vault tiny} {P : Book tiny → Prop} {l : Steps tiny} {x : Book tiny → Call tiny}
  {M : Item → Mark tiny} {F : Set (Coin tiny)} {L : Coin tiny → Option (View tiny)} {K : Set (View tiny)} {S : Coin tiny → Option (Record tiny)}
  {n : Coin tiny} {v : View tiny} {c : Chal}
attribute [local irreducible] pick

/-- The book B has the marks M, coins F, lists L, views K and records S, and agrees with B₀ on the hand-offs. -/
structure Now (key : Key) (B₀ B : Book tiny) (V : Vault tiny) (M : Item → Mark tiny) (F : Set (Coin tiny)) (L : Coin tiny → Option (View tiny)) (K : Set (View tiny))
    (S : Coin tiny → Option (Record tiny)) : Prop where
  (base : Base key B V) (rest : B.stock = B₀.stock ∧ B.salts = B₀.salts ∧ B.handed = B₀.handed ∧ B.committed = B₀.committed)
  (mark : B.mark 0 = M) (coins : B.coins 0 = F) (lists : B.lists 0 = L) (called : B.called 0 = K) (records : B.records = S)
theorem Base.now (b : Base key B V) : Now key B B V (B.mark 0) (B.coins 0) (B.lists 0) (B.called 0) B.records := ⟨b, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
theorem agreed (e : v ∈ B.called 0) : B.Agreed ∅ v := fun j _ => Subsingleton.elim 0 j ▸ e
/-- The list with these pairs, w* = 0 and the root 0. -/
def listOf (n : Coin tiny) (m : Bytes) (ps : List (Name × Name)) : Listing tiny := ⟨n, m, 0, ps.map fun y => ⟨y.1, 0, y.2⟩⟩
/-- The view, the picks, the numbers and the seeds, as a script reads them in the book. -/
def viewIn (B : Book tiny) (n : Coin tiny) : View tiny := (B.lists 0 n).getD (base (listOf n [] []))
def numbersIn (B : Book tiny) (n : Coin tiny) (k : ℕ) : List Long := (List.range k).map fun i => (((B.records n).bind (·.numbers i)).map (·.2)).getD 0
def listing (n : Coin tiny) (m : Bytes) (ps : List (Name × Name)) : Steps tiny :=
  [fun _ => .list 0 n m 0 ps 0, fun B => .seeds 0 n (((B.records n).map (·.seeds)).getD 0)]
def masking (n : Coin tiny) (k : ℕ) : Book tiny → Call tiny := fun _ => .step 0 n [] k ()
def numbering (n : Coin tiny) (i : ℕ) : Book tiny → Call tiny := fun B => .number n i ((viewIn B n).picks.getD i ⟨[], 0, 0⟩)
def opening (n : Coin tiny) (k : ℕ) : Book tiny → Call tiny := fun B => .step 0 n (numbersIn B n k) 0 ()
def asking (n : Coin tiny) : Book tiny → Call tiny := fun B => .ask (viewIn B n)

namespace Now
variable (h : Now key B₀ B V M F L K S)
include h
theorem on_listing {m ps} (a : n ∈ F) (b : ps ≠ [] ∧ ps.length ≤ 16) (d : (listOf n m ps).items.Nodup) (e : ∀ y ∈ (listOf n m ps).items, M y = .free)
    (f : ∀ y ∈ ps, n.1.Pairs y.1 y.2) (next : ∀ B' s, Now key B₀ B' V (fun y => if y ∈ (listOf n m ps).items then .listed n else M y) (F \ {n})
      (update L n (some { list := listOf n m ps, seeds := some s })) (insert { list := listOf n m ps } K) (update S n (some ⟨listOf n m ps, s, fun _ => none, 0, none⟩)) →
      Leads r H key l B' V P) : Leads r H key (listing n m ps ++ l) B V P := by
  have el : B.listing 0 n m 0 ps = listOf n m ps := by simp [Book.listing, listOf, h.base.took]
  have t : B.Lists 0 (listOf n m ps) := ⟨h.coins ▸ a, by simpa [listOf] using b.1, by simpa [listOf, Profile.longest] using b.2, d, h.mark ▸ e, List.forall_mem_map.2 f⟩
  refine on_act h.base.key rfl ?_
  simp only [actBy, act_list, el, if_pos t, if_pos (agreed (marked_called.2 (.inl ⟨rfl, rfl⟩))), h.base.barred, if_true]
  have cn : (listOf n m ps).coin = n := rfl
  generalize listOf n m ps = z at *
  subst cn
  refine reaches_vault (r := ((0 : Word), V)) ((PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩) ?_
  have h₁ : Now key B₀ (B.completed ∅ 0 z 0 0) V (fun y => if y ∈ z.items then .listed z.coin else M y) (F \ {z.coin}) (update L z.coin (some { list := z }))
      (insert { list := z } K) (update S z.coin (some ⟨z, update (B.known ∅ z 0) 0 0, fun _ => none, 0, none⟩)) := by
    have := h.base; have := h.rest
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, h.base.sure⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks, update_self, h.mark, h.coins, h.lists, h.called, h.records, h.base.key, h.base.barred, h.base.took] <;>
      first | exact h.base.batches | exact h.base.begun | exact h.rest
  generalize B.completed ∅ 0 z 0 0 = B₁ at h₁ ⊢
  generalize update (B.known ∅ z 0) 0 0 = s at h₁
  refine on_pure (y := .seeds 0 z.coin s) (o := (True, B₁.put 0 { list := z, seeds := some s })) h₁.base.key (by simp [h₁.records]) ?_
    (next _ s ⟨{ h₁.base with }, h₁.rest, h₁.mark, h₁.coins, by simp [Book.put, h₁.lists], h₁.called, h₁.records⟩)
  have lets : B₁.Lets ∅ (.seeds 0 z.coin s) := fun v' u => by
    rw [Option.mem_def, h₁.lists, update_self] at u; cases u
    rw [h₁.base.barred]; exact ⟨_, by rw [h₁.records]; exact update_self .., rfl, rfl⟩
  simp only [actBy, act, onList, h₁.lists, update_self, Option.elim, letsBy, lets, and_self, if_true]
theorem on_step {numbers count} (hx : x B = .step 0 n numbers count ()) (hv : L n = some v) (cn : v.list.coin = n) {e} (he : v.seeds = some e)
    (hc : Steady H key v.list.msg c) (a : v.told.length + numbers.length = v.picks.length ∧ count ≤ 16 ∧ v.picks.length + count ≤ v.list.positions.length ∧
      (v.answered < v.picks.length ∨ 0 < count))
    (next : ∀ B' V' picks, picks.length = count → Now key B₀ B' V'
      (fun y => if On r .masked ∧ ∃ i < count, y = .kit (v.list.at (v.picks.length + i)).kit then .masked n else M y) F
      (update L n (some (v.next ⟨numbers, picks, ()⟩))) (insert (v.next ⟨numbers, picks, ()⟩) K) S → Leads r H key l B' V' P) : Leads r H key (x :: l) B V P := by
  have picks (is : List ℕ) (V : Vault tiny) : Reaches H key (fun o V' => V'.kits = V.kits ∧ ∃ πs : List Pick, πs.length = is.length ∧ o = πs.map some)
      (is.mapM (pick key.pub v.list e)) V := by
    induction is generalizing V with
    | nil => exact reaches_pure ⟨rfl, [], rfl, rfl⟩
    | cons i is ih =>
      have one : Reaches H key (fun o V' => V'.kits = V.kits ∧ ∃ π, o = some π) (pick key.pub v.list e i) V := by
        obtain ⟨⟨y, T⟩, m₀⟩ := (MoulinTables.lookUp V.shifts (e, v.list, i)).support_nonempty
        have ty : T (e, v.list, i) = some y := by
          unfold MoulinTables.lookUp at m₀
          rcases z : V.shifts (e, v.list, i) with _ | y' <;> rw [z] at m₀
          · obtain ⟨_, -, u⟩ := (PMF.mem_support_map_iff ..).1 m₀; cases u; simp
          · cases (PMF.mem_support_pure_iff ..).1 m₀; exact z
        obtain ⟨π, g⟩ := gives_pick (V := { V with shifts := T }) hc ty
        refine ⟨(some π, { V with shifts := T }), ?_, rfl, π, rfl⟩
        have m := (PMF.mem_support_pure_iff (some π, ({ V with shifts := T } : Vault tiny)) _).2 rfl
        rw [show PMF.pure _ = _ from Eq.symm g] at m
        unfold pick at m ⊢
        obtain ⟨u, m₁, m₂⟩ := mem_lawWith_seq.1 m
        refine mem_lawWith_seq.2 ⟨u, ?_, m₂⟩
        simp only [vault, lawWith_call, Plays.beside, Vault.answer] at m₁ ⊢
        simp only [MoulinTables.lookUp, ty, Option.elim, map_pure] at m₁
        rw [(PMF.mem_support_pure_iff ..).1 m₁]
        exact (PMF.mem_support_map_iff ..).2 ⟨_, m₀, rfl⟩
      rw [List.mapM_cons]
      refine reaches_bind (one.mono fun _ V₁ ⟨e₁, π, e⟩ => reaches_bind ((ih V₁).mono fun _ V₂ ⟨e₂, πs, len, e'⟩ => reaches_pure ?_))
      exact ⟨e₂.trans e₁, π :: πs, by simp [len], by simp [e, e']⟩
  refine on_act h.base.key hx ?_
  simp only [actBy, h.lists, hv, Option.elim, he, letsBy, Lets, true_and, if_pos a]
  refine reaches_bind ((picks _ V).mono fun _ V' ⟨e₁, πs, len, e₂⟩ => ?_)
  subst e₂
  rw [if_neg (by simp)]
  refine reaches_pure (next _ V' πs (by simpa using len) ⟨{ h.base with sure := e₁ ▸ h.base.sure }, h.rest, ?_, h.coins, ?_, ?_, h.records⟩) <;>
    simp [Book.filed, Book.holding, Book.handing, Book.drawn, Book.forgot, Book.taken, Book.marked, Book.listed, Book.completed, Book.voided, Book.barring, Book.stepped, Book.freed, Book.restarted, Book.numbered, Book.asked, Book.close, Book.leave, Book.put, Book.send, Book.note, Book.setMarks, h.mark, h.lists, h.called, cn, View.next, he]
theorem on_number {s i π} (hx : x B = .number n i π) (hs : S n = some s) (cn : s.list.coin = n) (a : s.numbers i = none) (b : v ∈ K) (d : v.list = s.list)
    (e : v.picks[i]? = some π) (next : ∀ B' D, Now key B₀ B' V M F L K (update S n (some { s with numbers := update s.numbers i (some (π, D)) })) →
      Leads r H key l B' V P) : Leads r H key (x :: l) B V P := by
  refine on_act h.base.key hx ?_
  simp only [actBy, act, h.records, hs, Option.elim]
  rw [if_pos ⟨a, fun j _ => ⟨v, Subsingleton.elim 0 j ▸ h.called ▸ b, d, e⟩⟩]
  exact reaches_vault ((PMF.mem_support_pure_iff ..).2 rfl) (next _ _ ⟨{ h.base with }, h.rest, h.mark, h.coins, h.lists, h.called, by simp only [note, h.records, cn]; rfl⟩)
theorem on_ask {s y g} (hx : x B = .ask v) (hs : S v.list.coin = some s) (d : s.list = v.list) (b : v ∈ K) (hy : s.numbers s.asked = some y)
    (a : s.asked < v.answered ∧ s.passed = none ∧ ∀ i < v.answered, (s.numbers i).map (·.2) = v.told[i]?) (lt : g < 2) (e : (s.list.at s.asked).kit = nm g)
    (next : ∀ B', Now key B₀ B' V M F L K (update S v.list.coin (some { s with asked := s.asked + 1, passed := some s.asked })) → Leads r H key l B' V P) :
    Leads r H key (x :: l) B V P := by
  refine on_act h.base.key hx ?_
  simp only [actBy, act, h.records, hs, hy, Option.elim]
  rw [if_pos ⟨d, agreed (h.called ▸ b), a⟩]
  refine reaches_vault ((PMF.mem_support_pure_iff ..).2 rfl) (next _ ⟨{ h.base with }, h.rest, h.mark, h.coins, h.lists, h.called, ?_⟩)
  have := LargeTables.Witness.Controls.top_passes (e ▸ h.base.sure g lt) (LargeTables.index y.2)
  simp only [note, h.records, if_pos this, Option.map_some]; rw [← d]
theorem on_show {i} (hv : L n = some v) (a : i < v.answered) (b : On r .showing → ∃ s, S n = some s ∧ s.list = v.list ∧ s.passed = some i)
    (next : ∀ B' M', (∀ y, M y = .listed n → (∃ z ∈ v.list.positions.drop (if On r .final then i + 1 else i), y = .attempt z.attempt ∨ y = .kit z.kit) → M' y = .free) →
      (∀ y, M y = .free → M' y = .free) → Now key B₀ B' V M' (F \ {n}) (update L n none) K S → Leads r H key l B' V P) :
    Leads r H key ((fun _ => .show 0 n i) :: l) B V P := by
  refine on_pure h.base.key rfl (by
    simp only [actBy, onList, h.lists, hv, Option.elim, letsBy]
    rw [if_pos ⟨trivial, a, fun z v' w => by cases (h.lists ▸ hv : B.lists 0 n = _).symm.trans w; exact h.records ▸ b z⟩]) ?_
  refine next _ _ (fun y u w => ?_) (fun y u => ?_) ⟨{ h.base with }, h.rest, rfl, by simp [leave, h.coins], by simp [leave, h.lists], h.called, h.records⟩
  · simp only [leave_mark, In, h.mark, u, true_or, and_self, if_true, true_and, if_pos w]
  · simp [leave_mark, In, h.mark, u]

/-- A list of one position, up to its release. -/
def _root_.LargeFew.Controls.single (n : Coin tiny) (m : Bytes) (a g : ℕ) : Steps tiny :=
  listing n m [(nm a, nm g)] ++ [masking n 1, numbering n 0, opening n 1, masking n 0, asking n]
theorem on_single {m a g s} (hc : Steady H key m c) (e : n.1 = req s) (u : n ∈ F) (la : a < 2) (lg : g < 2) (fa : M (.attempt (nm a)) = .free) (fg : M (.kit (nm g)) = .free)
    (next : ∀ B' V' M' L' K' v t, Now key B₀ B' V' M' (F \ {n}) L' K' (update S n (some t)) → L' n = some v → v.list = listOf n m [(nm a, nm g)] → v.answered = 1 →
      t.list = v.list → t.passed = some 0 → t.numbers 0 ≠ none → M' (.attempt (nm a)) = .listed n → (∀ y, y ≠ .attempt (nm a) → y ≠ .kit (nm g) → M' y = M y) →
      Leads r H key l B' V' P) : Leads r H key (single n m a g ++ l) B V P := by
  simp only [single, List.append_assoc, List.cons_append, List.nil_append]
  refine h.on_listing u (by simp) (by simp [listOf, Listing.items]) (by simp [listOf, Listing.items, fa, fg]) (by simpa [e] using pairs s la lg) fun B₁ sd h₁ => ?_
  refine h₁.on_step rfl (update_self ..) rfl rfl hc (by simp [View.told, View.picks, listOf]) fun B₂ V₂ πs len h₂ => ?_
  obtain ⟨π, rfl⟩ := List.length_eq_one_iff.1 len
  refine h₂.on_number (i := 0) (π := π) (by simp [numbering, viewIn, h₂.lists, View.picks]) (update_self ..) rfl rfl (.inl rfl) rfl (by simp [View.picks]) fun B₃ D h₃ => ?_
  refine h₃.on_step (numbers := [D]) (count := 0) (by simp [opening, numbersIn, h₃.records]) (update_self ..) rfl rfl hc (by simp [View.told, View.picks, View.answered, listOf])
    fun B₄ V₄ πs len h₄ => ?_
  obtain rfl := List.length_eq_zero_iff.1 len
  refine h₄.on_step rfl (update_self ..) rfl rfl hc (by simp [View.told, View.picks, View.answered, listOf]) fun B₅ V₅ πs len h₅ => ?_
  obtain rfl := List.length_eq_zero_iff.1 len
  refine h₅.on_ask (y := (π, D)) (by simp only [asking, viewIn, h₅.lists, update_self]; rfl) (update_self ..) rfl (.inl rfl) (by simp [listOf])
    (by simp [View.told, View.answered, listOf]) lg rfl fun B₆ h₆ => ?_
  refine next _ _ _ _ _ _ _ (by simpa only [View.next_list, listOf, update_idem] using h₆) (update_self ..) rfl (by simp [View.answered]) rfl rfl (by simp)
    (by simp [listOf, Listing.items]) fun y u w => by simp [listOf, Listing.items, Listing.at, View.picks, u, w]
end Now

end LargeFew.Controls
