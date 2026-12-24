import Block.Signer.Proof.Chain.Spec
import Moulin.Proof.Lines.Rows.Bridge
/-! # The signs of each block, read at its place -/
open Common Moulin.Proof.Lines Moulin.Proof.Lines.Chain Moulin.Proof.Lines.Box
set_option linter.unusedSectionVars false
noncomputable section
namespace BlockSigner.Chain.Bridge
open Classical Function Shared.Games
open Moulin.Proof.Lines.Trees (atP atS atP_val atS_val fillTry Steered mem_of_get lookup_none_keys lookup_put)
variable [Kit] [Steer] {n : ℕ} (α : Fin n → Kit.Pub) (β : Fin n → Kit.Sec)

def fill (t : Attempts) : Attempts :=
  ⟨t.blocks.map fun b => (b.1, fun i => fillTry α β i (b.2 i)), t.mus, t.drawn.map fun e => (e.1, atP α (Steer.place e.1))⟩
theorem lookup_drawn (t : Attempts) (no : ℕ) :
    (fill α β t).drawn.lookup no = (t.drawn.lookup no).map fun _ => atP α (Steer.place no) := by
  obtain ⟨l, m, d⟩ := t
  induction d with
  | nil => rfl
  | cons b d ih =>
    simp only [fill, List.map_cons, List.lookup] at ih ⊢
    by_cases e : no = b.1
    · subst e; simp
    · have : (no == b.1) = false := by simp [e]
      simp only [this]; exact ih
theorem lookup_fill (t : Attempts) (no : ℕ) :
    (fill α β t).blocks.lookup no = (t.blocks.lookup no).map fun f i => fillTry α β i (f i) := Trees.lookup_fill α β t no
theorem get_fill (t : Attempts) (no : ℕ) (i : Slot) : (fill α β t).get no i = (t.get no i).map (fillTry α β i) :=
  Trees.get_fill α β t no i
theorem put_fill (t : Attempts) (no : ℕ) (i : Slot) (τ : Attempt) :
    (fill α β t).put no i (fillTry α β i τ) = fill α β (t.put no i τ) := by
  have := Trees.put_fill α β t no i τ
  simp only [Trees.fill, Attempts.put, Attempts.mk.injEq] at this
  simp only [fill, Attempts.put, Attempts.mk.injEq]
  exact ⟨this.1, trivial, trivial⟩
theorem length_fill (t : Attempts) : (fill α β t).blocks.length = t.blocks.length := List.length_map _

def Fine (K : Finset (Fin n)) (U O : Finset (Fin n × Slot)) (no : ℕ) (i : Slot) (τ : Attempt) : Prop :=
  ∃ B ∈ K, τ.gn = B ∧ Steer.place no = B ∧ ((B, i) ∈ U → τ.stage = .done) ∧ (τ.stage ≠ .made → (B, i) ∈ O) ∧ Steered τ.stage
structure Holds (O : Finset (Fin n × Slot)) (M : ℕ) (t : Attempts) (D K : Finset (Fin n)) (U : Finset (Fin n × Slot)) : Prop where
  inj : ∀ a b, Steer.place a < n → Steer.place a = Steer.place b → a = b
  sub : U ⊆ O
  card : O.card ≤ t.mus.length
  room : t.mus.length ≤ M
  used : ∀ x ∈ U, x.1 ∈ K
  fine : ∀ e ∈ t.blocks, ∀ i, Fine K U O e.1 i (e.2 i)
  small : ∀ e ∈ t.drawn, Steer.place e.1 < n
  drawn : ∀ B : Fin n, B ∈ D ↔ ∃ e ∈ t.drawn, Steer.place e.1 = B
  made : K ⊆ D
  keys : ∀ B ∈ K, ∃ no, Steer.place no = B ∧ t.blocks.lookup no ≠ none
def Inv (M : ℕ) (t : Attempts) (D K : Finset (Fin n)) (U : Finset (Fin n × Slot)) : Prop := ∃ O, Holds O M t D K U
variable {α β} {M : ℕ} {t : Attempts} {D K : Finset (Fin n)} {U U' O O' : Finset (Fin n × Slot)} {no : ℕ} {i : Slot} {τ : Attempt}
theorem inv_start (inj : ∀ a b, Steer.place a < n → Steer.place a = Steer.place b → a = b) : Inv (n := n) M ⟨[], [], []⟩ ∅ ∅ ∅ :=
  ⟨∅, ⟨inj, subset_rfl, le_rfl, Nat.zero_le _, by simp, by simp, by simp, by simp, subset_rfl, by simp⟩⟩
theorem Inv.cap (h : Inv M t D K U) : U.card ≤ M := by
  obtain ⟨_, h⟩ := h
  exact (Finset.card_le_card h.sub).trans (h.card.trans h.room)
theorem fine_put (inj : ∀ a b, Steer.place a < n → Steer.place a = Steer.place b → a = b)
    (h : ∀ e ∈ t.blocks, ∀ i, Fine K U O e.1 i (e.2 i)) {B : Fin n} (hB : Steer.place no = B)
    (hU : ∀ x ∈ U', x = (B, i) ∨ x ∈ U) (hO : O ⊆ O') (new : Fine K U' O' no i τ) :
    ∀ e ∈ (t.put no i τ).blocks, ∀ j, Fine K U' O' e.1 j (e.2 j) := by
  intro e he j
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have old (ne : d.1 = no → j ≠ i) : Fine K U' O' d.1 j (d.2 j) := by
    obtain ⟨C, k, g, o, u, m, s⟩ := h d hd j
    refine ⟨C, k, g, o, fun x => u ((hU _ x).resolve_left fun e => ?_), fun x => hO (m x), s⟩
    obtain ⟨rfl, rfl⟩ := e
    exact ne (inj _ _ (o.trans_lt (Fin.is_lt _)) (o.trans hB.symm)) rfl
  split_ifs with c
  · by_cases e : j = i
    · subst e; simpa only [update_self] using new
    · simpa only [update_of_ne e, c] using old fun _ => e
  · exact old fun e => (c e).elim
theorem Holds.put (h : Holds O M t D K U) {O' U'} {t' : Attempts} (eb : t'.blocks = (t.put no i τ).blocks)
    (ed : t'.drawn = t.drawn) (sub : U' ⊆ O') (card : O'.card ≤ t'.mus.length) (room : t'.mus.length ≤ M)
    (used : ∀ x ∈ U', x.1 ∈ K) (fine : ∀ e ∈ t'.blocks, ∀ i, Fine K U' O' e.1 i (e.2 i)) : Holds O' M t' D K U' :=
  ⟨h.inj, sub, card, room, used, fine, ed ▸ h.small, ed ▸ h.drawn, h.made, fun B k =>
    let ⟨m, a, b⟩ := h.keys B k; ⟨m, a, by rw [eb]; exact (lookup_put ..).not.2 b⟩⟩
theorem Inv.opened (h : Inv M t D K U) (g : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < M)
    {mu w p} (hp : ∀ x ∈ p, Picked x.c) :
    Inv M { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus } D K U := by
  obtain ⟨O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, -, -⟩ := h.fine x hx i
  refine ⟨insert (B, i) O, h.put rfl rfl (h.sub.trans (Finset.subset_insert ..))
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ h.card)) room h.used
    (fine_put h.inj h.fine o (fun _ => .inr) (Finset.subset_insert ..) ⟨B, k, gn, o, fun m => ?_, fun _ => Finset.mem_insert_self .., hp⟩)⟩
  cases made.symm.trans (u m)
theorem Inv.gated (h : Inv M t D K U) (g : t.get no i = some τ) {mu w p} (st : τ.stage = .opened mu w p) (c gv) :
    Inv M (t.put no i { τ with stage := .gated mu w p c gv }) D K U := by
  obtain ⟨O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := h.fine x hx i
  rw [st] at u m s
  exact ⟨O, h.put rfl rfl h.sub h.card h.room h.used (fine_put h.inj h.fine o (fun _ => .inr) subset_rfl
    ⟨B, k, gn, o, fun z => (by cases u z), fun _ => m (by simp), s⟩)⟩
theorem Inv.done (h : Inv M t D K U) (g : t.get no i = some τ) {mu w p c gv} (st : τ.stage = .gated mu w (some p) c gv) :
    ∃ B ∈ K, B ∈ D ∧ τ.gn = B ∧ Steer.place no = B ∧ (B, i) ∉ U ∧ Picked p.c ∧
      Inv M (t.put no i { τ with stage := .done }) D K (insert (B, i) U) := by
  obtain ⟨O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := h.fine x hx i
  rw [st] at u m s
  have mem := m (by simp)
  refine ⟨B, k, h.made k, gn, o, fun z => (by cases u z), s p rfl, O, h.put rfl rfl (Finset.insert_subset mem h.sub)
    h.card h.room (fun y hy => ?_) (fine_put h.inj h.fine o (fun _ => Finset.mem_insert.1) subset_rfl
      ⟨B, k, gn, o, fun _ => rfl, fun _ => mem, trivial⟩)⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  exacts [k, h.used y hy]
theorem fine_mono {K'} (hK : K ⊆ K') {no i τ} (h : Fine K U O no i τ) : Fine K' U O no i τ := by
  obtain ⟨B, k, r⟩ := h
  exact ⟨B, hK k, r⟩
theorem fill_blocks_congr {α' : Fin n → Kit.Pub} {β' : Fin n → Kit.Sec} (h : Holds O M t D K U)
    (e : ∀ B ∈ K, α' B = α B ∧ β' B = β B) : (fill α' β' t).blocks = (fill α β t).blocks := by
  refine List.map_congr_left fun b hb => congrArg _ (funext fun i => ?_)
  obtain ⟨B, k, gn, -⟩ := h.fine b hb i
  simp only [fillTry, gn, atP_val, atS_val, (e B k).1, (e B k).2]
theorem Inv.draw (h : Inv M t D K U) (hn : t.drawn.lookup no = none) (hl : Steer.place no < n) :
    (⟨Steer.place no, hl⟩ : Fin n) ∉ D ∧
      (∀ d, Inv M { t with drawn := t.drawn ++ [(no, d)] } (insert ⟨Steer.place no, hl⟩ D) K U) ∧
      ∀ (α : Fin n → Kit.Pub) β p d, fill (update α ⟨Steer.place no, hl⟩ p) β { t with drawn := t.drawn ++ [(no, d)] } =
        ⟨(fill α β t).blocks, t.mus, (fill α β t).drawn ++ [(no, p)]⟩ := by
  obtain ⟨O, h⟩ := h
  set B : Fin n := ⟨Steer.place no, hl⟩
  have new : B ∉ D := fun k => by
    obtain ⟨e, he, a⟩ := (h.drawn B).1 k
    exact (lookup_none_keys _ _).1 hn (h.inj _ _ hl a.symm ▸ List.mem_map_of_mem he)
  have ne (C : Fin n) (k : C ∈ D) : C ≠ B := fun e => new (e ▸ k)
  refine ⟨new, fun d => ⟨O, ⟨h.inj, h.sub, h.card, h.room, h.used, h.fine, fun e he => ?_, fun C => ?_,
    fun C k => Finset.mem_insert_of_mem (h.made k), h.keys⟩⟩, fun α β p d => ?_⟩
  · rcases List.mem_append.1 he with he | he
    exacts [h.small e he, List.mem_singleton.1 he ▸ hl]
  · simp only [Finset.mem_insert, h.drawn, List.mem_append, List.mem_singleton]
    constructor
    · rintro (rfl | ⟨e, he, a⟩)
      exacts [⟨_, .inr rfl, rfl⟩, ⟨e, .inl he, a⟩]
    · rintro ⟨e, he | rfl, a⟩
      exacts [.inr ⟨e, he, a⟩, .inl (Fin.ext a.symm)]
  · have eb := fill_blocks_congr (α' := update α B p) (β' := β) h fun C k => ⟨update_of_ne (ne C (h.made k)) .., rfl⟩
    simp only [fill] at eb ⊢
    rw [Attempts.mk.injEq]
    refine ⟨eb, rfl, ?_⟩
    rw [List.map_append, List.map_singleton]
    refine congrArg₂ _ (List.map_congr_left fun e he => congrArg _ ?_) (congrArg (fun x => [(no, x)]) ?_)
    · let C : Fin n := ⟨_, h.small e he⟩
      exact (atP_val _ C).trans ((update_of_ne (ne C ((h.drawn C).2 ⟨e, he, rfl⟩)) ..).trans (atP_val α C).symm)
    · exact (atP_val _ B).trans (update_self ..)
theorem Inv.block (h : Inv M t D K U) (hp : t.drawn.lookup no ≠ none) (hb : t.blocks.lookup no = none) :
    ∃ B : Fin n, B ∈ D ∧ B ∉ K ∧ (∀ α β, (fill α β t).drawn.lookup no = some (α B)) ∧
      (∀ f : Slot → Attempt, (∀ i, (f i).gn = B ∧ (f i).stage = .made) →
        Inv M { t with blocks := t.blocks ++ [(no, f)] } D (insert B K) U) ∧
      ∀ α β b, fill α (update β B b) t = fill α β t := by
  obtain ⟨O, h⟩ := h
  have mem : no ∈ t.drawn.map Prod.fst := by by_contra c; exact hp ((lookup_none_keys _ _).2 c)
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 mem
  let B : Fin n := ⟨_, h.small e he⟩
  have BD : B ∈ D := (h.drawn B).2 ⟨e, he, rfl⟩
  have notK : B ∉ K := fun k => by
    obtain ⟨m, a, b⟩ := h.keys B k
    exact b (h.inj _ _ B.2 a.symm ▸ hb)
  refine ⟨B, BD, notK, fun α β => ?_, fun g hg => ⟨O, ⟨h.inj, h.sub, h.card, h.room,
    fun x hx => Finset.mem_insert_of_mem (h.used x hx), fun e he i => ?_, h.small, h.drawn,
    Finset.insert_subset BD h.made, fun C k => ?_⟩⟩, fun α β b => ?_⟩
  · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hp
    rw [lookup_drawn, hp]; exact congrArg some (atP_val α B)
  · rcases List.mem_append.1 he with he | he
    · exact fine_mono (Finset.subset_insert ..) (h.fine e he i)
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨B, Finset.mem_insert_self .., (hg i).1, rfl, fun u => (notK (h.used _ u)).elim,
        fun m => (m (hg i).2).elim, by simp only [(hg i).2, Steered]⟩
  · rcases Finset.mem_insert.1 k with rfl | k
    · exact ⟨e.1, rfl, by rw [Ne, lookup_none_keys, not_not, List.map_append]; simp⟩
    · obtain ⟨m, a, b⟩ := h.keys C k
      refine ⟨m, a, ?_⟩
      rw [Ne, lookup_none_keys, not_not] at b ⊢
      rw [List.map_append]; exact List.mem_append_left _ b
  · have eb := fill_blocks_congr (α' := α) (β' := update β B b) h fun C k =>
      ⟨rfl, update_of_ne (fun e : C = B => notK (e ▸ k)) ..⟩
    simp only [fill] at eb ⊢
    rw [eb]
end BlockSigner.Chain.Bridge
