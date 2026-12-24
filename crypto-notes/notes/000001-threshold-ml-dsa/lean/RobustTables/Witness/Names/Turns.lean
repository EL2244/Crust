import RobustTables.Witness.Names.BatchEnds
import RobustTables.Witness.Names.Stays
import RobustTables.Witness.Signs.Ends

/-! # The steps of a session, and a sound end after an event in the first batch -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows Signs Sound Sound.Session
open MoulinCores (Chal bits)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p} {C C' : Finset p.Party} {Q n : ℕ} {ε : ℝ} {key : Key} {g : X.Fixed} {next : Books p → Turn p} {B B' : Books p}
section
variable {Z : X.Cheats} {u u' : Both' Z}
/-- A key that passes its test shows. -/
theorem start_key (hk : KeyTest key.2) {r} (h : Runs C C' Q key g Z (order .key) ({ own := Z.start }, {}, {}, {}) r u') : r = some key.pub := by
  have h := (runs_order.1 h).1
  simp only [Carries, network, aloud, naming, signers, path_bind, path_pure] at h
  obtain ⟨_, _, ⟨a, s₁, h1, x, s₂, h2, rfl, rfl⟩, y, _, ⟨m, s₃, h3, _, s₄, h4, rfl, rfl⟩, e, e'⟩ := h
  obtain ⟨e1, h1⟩ := (plays_late (by simp) (by simp)).1 h1
  obtain ⟨a', Bk, V', h5, h6⟩ := (mem_step_call (by exact ⟨trivial, trivial⟩)).1 h1
  simp only [Book.step, if_false, path_map, vault, path_call, Vaults, Stays, if_true, Vault.answer, PMF.mem_support_pure_iff, Prod.mk.injEq, pure] at h5
  obtain ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩ := h5
  have h6 : (a, s₁.2) = _ := h6
  rw [(Prod.mk.inj e).1, (Prod.mk.inj h6).1]; exact if_pos hk
/-- An admitted batch. -/
theorem turn_batch (fine : X.Fine C C' ε) (i : Inv C C' key g Z next B u) {b size} (nx : next B = .batch b size) (ad : B.Admits X Q (.batch b size))
    (h : Runs' C C' Q key g Z (session' key.pub Q next (n + 1) B) u B' u') : ∃ r w, Runs C C' Q key g Z (prepare key.1.2 b size).run u r w ∧
      Inv C C' key g Z next (B.afterBatch X b r) w ∧ Runs' C C' Q key g Z (session' key.pub Q next n (B.afterBatch X b r)) w B' u' := by
  rw [session', if_pos (nx ▸ ad)] at h
  simp only [nx, path_bind, path_map] at h
  obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
  exact ⟨r, w, runs_plain.1 h1, i.batch Sound.keeps keepsNet prepares fine nx ad (runs_plain.1 h1), h2⟩
/-- An admitted list. -/
theorem turn_list {l plan} (nx : next B = .list l plan) (ad : B.Admits X Q (.list l plan))
    (h : Runs' C C' Q key g Z (session' key.pub Q next (n + 1) B) u B' u') : ∃ r w, Runs' C C' Q key g Z (serve' key.pub B.sum l plan) u r w ∧
      Runs' C C' Q key g Z (session' key.pub Q next n (B.afterList l r)) w B' u' := by
  rw [session', if_pos (nx ▸ ad)] at h
  simp only [nx, path_bind, path_map] at h
  obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
  exact ⟨r, w, h1, h2⟩
/-- A batch with no event gives its attempts outside the audited set. -/
theorem prepare_gave (h : Laid X) {b size x A} (sz : size ≤ (X.attempts b).length) (run : Runs C C' Q key g Z (prepare A b size).run u (.ok x) u') :
    ∃ K ⊆ (X.attempts b).toFinset, #K = size ∧ x.map (·.attempt) = (X.attempts b).filter (· ∉ K) :=
  holds_path (ok := free) (I := fun _ => True) (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    (prepare_gives A (size := size) (by rw [List.toFinset_card_of_nodup (h.apart b).1]; exact sz)) run trivial
/-- Any step. -/
theorem turn_any (h : Laid X) {k} (run : Runs' C C' Q key g Z (session' k Q next (n + 1) B) u B' u') :
    ∃ B₁ w, Turned X Q next B B₁ ∧ Runs' C C' Q key g Z (session' k Q next n B₁) w B' u' := by
  rw [session'] at run
  by_cases ad : B.Admits X Q (next B)
  · rw [if_pos ad] at run
    cases nx : next B with
    | batch b size =>
      simp only [nx, path_bind, path_map] at run ad
      obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := run
      refine ⟨_, w, ⟨fun b' size' e' _ => ?_, fun _ _ e' => (by rw [nx] at e'; cases e'), by cases r <;> exact List.subset_cons_self ..⟩, h2⟩
      rw [nx] at e'; cases e'
      exact ⟨r, rfl, by rintro x rfl; exact prepare_gave h ad.2.2.1 (runs_plain.1 h1)⟩
    | list l plan =>
      simp only [nx, path_bind, path_map] at run
      obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := run
      refine ⟨_, w, ⟨fun _ _ e' => (by rw [nx] at e'; cases e'), fun l' plan' e' _ => ?_, by cases r <;> exact List.Subset.refl _⟩, h2⟩
      rw [nx] at e'; cases e'
      exact ⟨r, rfl⟩
    | rest => rw [nx] at ad; exact ad.elim
  · rw [if_neg ad] at run
    exact ⟨B, u, ⟨fun _ _ e a' => (ad (e ▸ a')).elim, fun _ _ e a' => (ad (e ▸ a')).elim, List.Subset.refl _⟩, run⟩
end
/-- The first step of the rule: all holders prepare a batch, beside the cheaters. -/
theorem first_batch (h : Met p d X) (fine : X.Fine C C' (bits 256)) (hk : KeyTest key.2) (hQ : 36 ≤ Q) {k : ℕ} {msg : Books p → Bytes} {t : Twist X} {u' : Here C key t}
    (run : Runs' C C' Q key g _ (coordinator' X Q (rule X k msg) (n + 1)) ({ own := (cheat C key.pub t).start }, {}, {}, {}) B' u') : let b := fresh X {}
    X.crew b = univ ∧ ∃ u r w, Begins C key g t Q b 1 u ∧ Runs C C' Q key g _ (prepare key.1.2 b 1).run u r w ∧ u.2.2.1.opened = ∅ ∧
      Inv C C' key g _ (rule X k msg) (({} : Books p).afterBatch X b r) w ∧
      Runs' C C' Q key g _ (session' key.pub Q (rule X k msg) n (({} : Books p).afterBatch X b r)) w B' u' := by
  intro b
  have all : ({} : Books p).active = univ := by simp [Books.active]
  have hT : p.T ≤ #({} : Books p).active := enough_active h.ok (C := ∅) (Nat.zero_le _) (by simp)
  have crew := (fresh_mem h.laid hT).2
  have nx : rule X k msg {} = .batch b 1 := if_neg fun e => e.2.2 rfl
  have ad : Books.Admits {} X Q (.batch b 1) := ⟨List.not_mem_nil, crew.subset, by simp [h.laid.attempts], by simpa [h.laid.attempts] using hQ⟩
  obtain ⟨a, u, h1, h2⟩ := path_bind.1 run
  obtain rfl := start_key hk (runs_plain.1 h1)
  obtain ⟨-, i⟩ := (start (next := rule X k msg) Sound.keeps fine (runs_plain.1 h1)).resolve_left nofun
  obtain ⟨r, w, h3, i', h4⟩ := turn_batch fine i nx ad h2
  exact ⟨crew.trans all, u, r, w, ⟨i.set, staysZero p X C C' Q _ key g t fine _ _ _ _ _ h1 ⟨nofun, rfl⟩, i.fresh b List.not_mem_nil, ad.2.2.1,
    (Nat.add_le_add_right i.tries _).trans ad.2.2.2⟩, h3, (staysHeld p X C C' Q _ key g t fine _ _ _ _ (runs_order.1 (runs_plain.1 h1)).1).2.2 nofun, i', h4⟩

/-- The books hold one list, which holders outside `C` have signed with a valid signature. -/
def SignedBy (C : Finset p.Party) (H : Bytes → Out) (key : Key) (B : Books p) : Prop :=
  ∃ l e i n σ, B.lists = [(l, e, .signed i n σ)] ∧ Disjoint l.signers C ∧ MoulinCores.Valid H key.pub.pk l.msg σ
/-- After an event on all cheaters in the first batch, a sound end has no further event, and the list is signed, or the first attempt of the second batch was audited, or the verdict on its
first attempt and kit is a refusal. -/
theorem sound_after (h : Met p d X) (fine : X.Fine C C' (bits 256)) (hr : 11 ≤ X.digits) (hT : p.T₂ ≤ 25) (hA : key.1.2 = 0)
    (hs : key.2 = 0) {k : ℕ} (hQ : 72 ≤ Q) (k1 : 1 ≤ k) (k5 : k ≤ 5) {msg : Books p → Bytes} {H : Bytes → Out} {c : Chal} (adm : Admitted c)
    (hc : ∀ B, sampleInBall (H (MoulinCores.commitment H key.pub.pk (msg B) 0)) = c) {σ : Type} {N : X.Net σ} {s : X.State} {m} {b₀ : Name} {e : Event p} {B₂ : Books p}
    (sound : Firm.Sound C (rule X k msg) H key B N s m) (all : e.all = C) (t₁ : Turned X Q (rule X k msg) (({} : Books p).afterBatch X b₀ (.error e)) B₂)
    (t₂ : Turned X Q (rule X k msg) B₂ B) (calm : ∀ y ∈ B.given, Calm X C' key s.2.2 y.attempt (m y.attempt)) :
    let b := second X C b₀; (B.events = 1 ∧ B.named ∪ B.late = C) ∧
      (SignedBy C H key B ∨ Audited b (36 * b) B ∨ b ∈ B.batches.map (·.1) ∧ ∃ w, ¬ s.2.2.Passes key ⟨36 * b, w, 128 * b⟩ c) := by
  intro b
  have small : #C ≤ p.f := (card_le_card fine.sub).trans fine.card.le
  generalize e₁ : ({} : Books p).afterBatch X b₀ (.error e) = B₁ at t₁
  have ⟨n₁, v₁, a₁, κ₁, c₁, b₁, s₁, y₁⟩ : B₁.named ∪ B₁.late = C ∧ B₁.events = 1 ∧ B₁.attempts = [] ∧ B₁.kits = [] ∧ B₁.coins = [] ∧
      B₁.batches = [(b₀, .inl e)] ∧ B₁.lists = [] ∧ B₁.tries = 36 := by subst e₁; simpa [Books.afterBatch, Books.suffer, h.laid.attempts, Event.all] using all
  have active : B₁.active = univ \ C := by rw [Books.active, n₁]
  have many : p.T ≤ #B₁.active := enough_active h.ok small n₁.subset
  have fresh₁ : fresh X B₁ = b := by rw [fresh, active, b₁]; rfl
  have crew : X.crew b = univ \ C := by rw [← fresh₁, (fresh_mem h.laid many).2, active]
  have next₁ : rule X k msg B₁ = .batch b 1 := by rw [rule, if_neg fun e => e.2.2 (by rw [c₁]; rfl), fresh₁]
  obtain ⟨r, rfl, gives⟩ := t₁.batch b 1 next₁ (next₁ ▸ rule_admitted h.laid k1 k5 msg B₁ many fun _ => by omega)
  rcases r with e | x
  · obtain ⟨⟨j, hj⟩, sub⟩ := sound.batches.1 b e (t₂.keeps List.mem_cons_self)
    have := sub hj
    rw [crew] at this; simp at this
  obtain ⟨K, sub, one, xs⟩ := gives x rfl
  have nd : (x.map (·.attempt)).Nodup := xs ▸ (h.laid.apart b).1.filter _
  have own : ∀ y ∈ x, y.attempt ∈ X.attempts b := fun y hy => (List.mem_filter.1 (xs ▸ List.mem_map_of_mem hy)).1
  have len : x.length = 35 := by
    rw [← List.length_map (·.attempt), ← List.toFinset_card_of_nodup nd, xs, List.toFinset_filter, show ({a ∈ _ | decide (a ∉ K) = true} : Finset ℕ) =
      (X.attempts b).toFinset \ K by ext; simp, card_sdiff_of_subset sub, (h.laid.apart b).2, one]
  have next₂ := rule_lists (k := k) h.laid h.ok k5 msg (B := B₁) (b := b) (x := x) (by rw [active, crew]) nd own (by omega)
  dsimp only at next₂
  generalize e₂ : B₁.afterBatch X b (.ok x) = B₂ at t₂ next₂
  have ⟨n₂, v₂, a₂, κ₂, b₂, s₂⟩ : B₂.named ∪ B₂.late = C ∧ B₂.events = 1 ∧ B₂.attempts = x ∧ B₂.kits = List.range' (128 * b) 128 ∧
      B₂.batches = [(b, .inr x), (b₀, .inl e)] ∧ B₂.lists = [] := by
    subst e₂; simp [Books.afterBatch, *, h.laid.items, List.filterMap_append, List.filterMap_map]
  have active₂ : B₂.active = univ \ C := by rw [Books.active, n₂]
  have enough : Enough X B₂ k := by_contra fun n => by rw [rule, if_neg n] at next₂; cases next₂
  obtain ⟨r, rfl⟩ := t₂.list _ _ next₂ (oldest_admitted k1 k5 (by rw [active₂, ← active]; exact many) enough _)
  generalize e₃ : oldest X B₂ k (msg B₂) = l at sound calm
  have ⟨lsts, batches⟩ : (B₂.afterList l r).lists = [(l, B₂.sum, r)] ∧ (B₂.afterList l r).batches = B₂.batches := by
    cases r <;> exact ⟨congrArg _ s₂, rfl⟩
  have apart : Disjoint l.signers C := by
    rw [← e₃]; exact Disjoint.mono_left ((filter_subset _ _).trans active₂.subset) sdiff_disjoint
  have given : (B₂.afterList l r).given = x := by simp [Books.given, batches, b₂]
  have text : l.msg = msg B₂ := by rw [← e₃]; rfl
  have calm' {i : ℕ} {y : Position} (hy : l.positions[i]? = some y) : Small key s.2.2 y (B₂.sum y.attempt) := by
    have mem := sound.listed _ (by rw [lsts]; exact List.mem_cons_self) y (List.mem_of_getElem? hy)
    refine small_of_calm cleanForms h.ok fine.card hr hT hA (calm _ mem) (sound.clean _ mem fun j hj => ?_)
    have := members_sub h.ok (own _ (given ▸ mem)) (mem_inter.1 hj).1
    rw [crew] at this
    exact ((mem_sdiff.1 this).2 (mem_inter.1 hj).2).elim
  have chal {i : ℕ} {y : Position} (hy : l.positions[i]? = some y) (z j) : chalAt H key l y z j = c := by rw [(calm' hy).chal hA, text, hc]
  have ends := sound.lists _ (by rw [lsts]; exact List.mem_cons_self)
  cases r with
  | signed i n σ => exact ⟨⟨v₂, n₂⟩, .inl ⟨_, _, i, n, σ, lsts, apart, ends.1⟩⟩
  | missed i n =>
    obtain ⟨_, ⟨-, y, z, j, pick, -, rfl⟩, bad⟩ := ends
    exact (bad ((calm' pick.1).valid hA hs z j)).elim
  | unpicked n i =>
    obtain ⟨-, -, y, hy, z, -, none⟩ := ends
    rw [Honest.firstRank_zero (by rw [chal hy]; exact adm)] at none; cases none
  | stalled => exact ends.elim
  | event e made =>
    obtain ⟨⟨j, hj⟩, sub, -⟩ := ends
    exact (disjoint_left.1 apart (mem_inter.1 (sub hj)).1 (mem_inter.1 (sub hj)).2).elim
  | refused =>
    refine ⟨⟨v₂, n₂⟩, ?_⟩
    by_cases audited : 36 * b ∈ K
    · exact .inr (.inl ⟨x, by rw [batches, b₂]; exact List.mem_cons_self, fun m => by
        have := (List.mem_filter.1 (xs ▸ m)).2
        exact of_decide_eq_true this audited⟩)
    have made {y : Item} (hy : y ∈ X.items b) : B₂.active ⊆ X.makers y := by rw [makers, ((h.ok.items b).2 y).1 hy, active₂, crew]
    have head : l.positions[0]? = some ⟨36 * b, commitment B₂ (36 * b), 128 * b⟩ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' k1
      rw [← e₃, oldest, a₂, κ₂, serving_all nd fun n hn => made (by obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hn; simpa [h.laid.items, h.laid.attempts] using own y hy),
        serving_all (List.nodup_range' (step := 1)) fun n hn => made (by simpa [h.laid.items] using hn), xs, h.laid.attempts, List.range'_succ (n := 35),
        List.filter_cons_of_pos (by simpa using audited), List.range'_succ (n := 127)]
      rfl
    obtain ⟨y, z, j, pick, no⟩ := ends 0 (List.getElem?_eq_some_iff.1 head).1
    rw [chal pick.1] at no
    obtain rfl := Option.some.inj (head.symm.trans pick.1)
    exact .inr (.inr ⟨by rw [batches, b₂]; exact List.mem_cons_self, _, no⟩)

end RobustTables.Witness.Names
