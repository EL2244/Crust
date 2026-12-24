import Common.Tools.Prog
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Lines.Chain.Plan
import Moulin.Proof.Oracle.Lifted.Base
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Trees
open Classical Function Shared.Games Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
variable {n : ℕ} (α : Fin n → Kit.Pub) (β : Fin n → Kit.Sec)

def atP (k : ℕ) : Kit.Pub := if h : k < n then α ⟨k, h⟩ else Classical.ofNonempty
def atS (k : ℕ) : Kit.Sec := if h : k < n then β ⟨k, h⟩ else Classical.ofNonempty
theorem atP_val (B : Fin n) : atP α B = α B := dif_pos B.2
theorem atS_val (B : Fin n) : atS β B = β B := dif_pos B.2
def fillTry (i : Slot) (τ : Attempt) : Attempt := { τ with x := Kit.src.nonce (atP α τ.gn) (atS β τ.gn) i, gn := 0 }
def fillFrom : ℕ → List (ℕ × Kit.Pub) → List (ℕ × Kit.Pub)
  | _, [] => []
  | k, e :: l => (e.1, atP α k) :: fillFrom (k + 1) l
def fill (t : Attempts) : Attempts :=
  ⟨t.blocks.map fun b => (b.1, fun i => fillTry α β i (b.2 i)), t.mus, fillFrom α 0 t.drawn⟩

theorem fillFrom_length : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)), (fillFrom α k l).length = l.length
  | _, [] => rfl
  | k, _ :: l => congrArg (· + 1) (fillFrom_length (k + 1) l)
theorem fillFrom_append : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)) (e : ℕ × Kit.Pub),
    fillFrom α k (l ++ [e]) = fillFrom α k l ++ [(e.1, atP α (k + l.length))]
  | k, [], e => by simp [fillFrom]
  | k, d :: l, e => by
    rw [List.cons_append, fillFrom, fillFrom, fillFrom_append (k + 1) l e, List.length_cons, List.cons_append,
      show k + 1 + l.length = k + (l.length + 1) by omega]
theorem fillFrom_congr {α' : Fin n → Kit.Pub} : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)),
    (∀ j, k ≤ j → j < k + l.length → atP α' j = atP α j) → fillFrom α' k l = fillFrom α k l
  | _, [], _ => rfl
  | k, e :: l, h => by
    rw [fillFrom, fillFrom, h k le_rfl (by simp),
      fillFrom_congr (k + 1) l fun j a b => h j (by omega) (by simp only [List.length_cons]; omega)]
theorem fillFrom_lookup_none : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)) (no : ℕ),
    (fillFrom α k l).lookup no = none ↔ l.lookup no = none
  | _, [], _ => Iff.rfl
  | k, e :: l, no => by
    by_cases h : no = e.1
    · simp [fillFrom, List.lookup, h]
    · have : (no == e.1) = false := by simp [h]
      simp only [fillFrom, List.lookup, this]
      exact fillFrom_lookup_none (k + 1) l no
theorem fillFrom_lookup : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)) (no : ℕ) (j : ℕ) (hj : j < l.length), l[j].1 = no →
    (∀ j' < j, ∀ h : j' < l.length, l[j'].1 ≠ no) → (fillFrom α k l).lookup no = some (atP α (k + j))
  | _, [], _, _, hj, _, _ => by simp at hj
  | k, e :: l, no, 0, _, h, _ => by
    simp only [List.getElem_cons_zero] at h
    simp [fillFrom, List.lookup, h]
  | k, e :: l, no, j + 1, hj, h, h' => by
    have ne : e.1 ≠ no := h' 0 (by omega) (by simp)
    have : (no == e.1) = false := by simp [Ne.symm ne]
    simp only [fillFrom, List.lookup, this]
    rw [fillFrom_lookup (k + 1) l no j (by simpa using hj) (by simpa using h)
      fun j' a b => by
        have := h' (j' + 1) (by omega) (by simp only [List.length_cons]; omega)
        rwa [List.getElem_cons_succ] at this,
      show k + 1 + j = k + (j + 1) by omega]
theorem lookup_fill (t : Attempts) (no : ℕ) :
    (fill α β t).blocks.lookup no = (t.blocks.lookup no).map fun f i => fillTry α β i (f i) := by
  obtain ⟨l, m, d⟩ := t
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [fill, List.map_cons, List.lookup] at ih ⊢
    cases no == b.1
    exacts [ih, rfl]
theorem get_fill (t : Attempts) (no : ℕ) (i : Slot) : (fill α β t).get no i = (t.get no i).map (fillTry α β i) := by
  simp only [Attempts.get, lookup_fill, Option.map_map]; rfl
theorem put_fill (t : Attempts) (no : ℕ) (i : Slot) (τ : Attempt) :
    (fill α β t).put no i (fillTry α β i τ) = fill α β (t.put no i τ) := by
  simp only [fill, Attempts.put, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  by_cases h : b.1 = no
  · simp only [comp, if_pos h]
    refine congrArg _ (funext fun j => ?_)
    by_cases e : j = i
    · subst e; simp only [update_self]
    · simp only [update_of_ne e]
  · simp only [comp, if_neg h]
theorem length_fill (t : Attempts) : (fill α β t).blocks.length = t.blocks.length := List.length_map _
theorem drawn_length_fill (t : Attempts) : (fill α β t).drawn.length = t.drawn.length := fillFrom_length α 0 _
theorem mem_of_get {t : Attempts} {no i τ} (h : t.get no i = some τ) : ∃ e ∈ t.blocks, e.1 = no ∧ e.2 i = τ := by
  obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 hf
  exact ⟨(no, f), by simp [e], rfl, rfl⟩
theorem lookup_none_keys {γ : Type} (l : List (ℕ × γ)) (j : ℕ) : l.lookup j = none ↔ j ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : j = b.1
    · simp [List.lookup, h]
    · have : (j == b.1) = false := by simp [h]
      simp only [List.lookup, this, ih, List.map_cons, List.mem_cons, h, false_or]
theorem keys_put (t : Attempts) (no : ℕ) (i : Slot) (τ : Attempt) :
    (t.put no i τ).blocks.map Prod.fst = t.blocks.map Prod.fst := by
  simp only [Attempts.put, List.map_map]
  exact List.map_congr_left fun b _ => by by_cases h : b.1 = no <;> simp [h]
theorem lookup_put (t : Attempts) (no j : ℕ) (i : Slot) (τ : Attempt) :
    (t.put no i τ).blocks.lookup j = none ↔ t.blocks.lookup j = none := by
  rw [lookup_none_keys, lookup_none_keys, keys_put]

def Steered : Stage → Prop
  | .opened _ _ p | .gated _ _ p .. => ∀ x ∈ p, Picked x.c
  | _ => True
def Fine (own : Fin n → ℕ) (K : Finset (Fin n)) (U O : Finset (Fin n × Slot)) (no : ℕ) (i : Slot) (τ : Attempt) : Prop :=
  ∃ B ∈ K, τ.gn = B ∧ own B = no ∧ ((B, i) ∈ U → τ.stage = .done) ∧ (τ.stage ≠ .made → (B, i) ∈ O) ∧ Steered τ.stage
structure Holds (own : Fin n → ℕ) (O : Finset (Fin n × Slot)) (M : ℕ) (t : Attempts) (D K : Finset (Fin n))
    (U : Finset (Fin n × Slot)) : Prop where
  sub : U ⊆ O
  card : O.card ≤ t.mus.length
  room : t.mus.length ≤ M
  used : ∀ x ∈ U, x.1 ∈ K
  fine : ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)
  len : t.drawn.length ≤ n
  drawn : ∀ B : Fin n, B ∈ D ↔ B.val < t.drawn.length
  names : ∀ (B : Fin n) (h : B.val < t.drawn.length), (t.drawn[B.val]'h).1 = own B
  nodup : (t.drawn.map Prod.fst).Nodup
  made : K ⊆ D
  keys : ∀ B ∈ K, t.blocks.lookup (own B) ≠ none
def Inv (M : ℕ) (t : Attempts) (D K : Finset (Fin n)) (U : Finset (Fin n × Slot)) : Prop := ∃ own O, Holds own O M t D K U
variable {α β} {M : ℕ} {t : Attempts} {D K : Finset (Fin n)} {U U' O O' : Finset (Fin n × Slot)} {own : Fin n → ℕ} {no : ℕ}
  {i : Slot} {τ : Attempt}
theorem inv_start : Inv (n := n) M ⟨[], [], []⟩ ∅ ∅ ∅ :=
  ⟨fun _ => 0, ∅, ⟨subset_rfl, le_rfl, Nat.zero_le _, by simp, by simp, Nat.zero_le _, by simp, fun _ h => (Nat.not_lt_zero _ h).elim,
    List.nodup_nil, subset_rfl, by simp⟩⟩
theorem Inv.cap (h : Inv M t D K U) : U.card ≤ M := by
  obtain ⟨_, _, h⟩ := h
  exact (Finset.card_le_card h.sub).trans (h.card.trans h.room)
theorem fine_put (h : ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)) {B} (hB : own B = no)
    (hU : ∀ x ∈ U', x = (B, i) ∨ x ∈ U) (hO : O ⊆ O') (new : Fine own K U' O' no i τ) :
    ∀ e ∈ (t.put no i τ).blocks, ∀ j, Fine own K U' O' e.1 j (e.2 j) := by
  intro e he j
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
  have old (ne : d.1 = no → j ≠ i) : Fine own K U' O' d.1 j (d.2 j) := by
    obtain ⟨C, k, g, o, u, m, s⟩ := h d hd j
    refine ⟨C, k, g, o, fun x => u ((hU _ x).resolve_left fun e => ?_), fun x => hO (m x), s⟩
    obtain ⟨rfl, rfl⟩ := e
    exact ne (o.symm.trans hB) rfl
  split_ifs with c
  · by_cases e : j = i
    · subst e; simpa only [update_self] using new
    · simpa only [update_of_ne e, c] using old fun _ => e
  · exact old fun e => (c e).elim
theorem Holds.put (h : Holds own O M t D K U) {O' U'} {t' : Attempts} (eb : t'.blocks = (t.put no i τ).blocks)
    (ed : t'.drawn = t.drawn) (sub : U' ⊆ O') (card : O'.card ≤ t'.mus.length) (room : t'.mus.length ≤ M)
    (used : ∀ x ∈ U', x.1 ∈ K) (fine : ∀ e ∈ t'.blocks, ∀ i, Fine own K U' O' e.1 i (e.2 i)) : Holds own O' M t' D K U' :=
  ⟨sub, card, room, used, fine, ed ▸ h.len, ed ▸ h.drawn, ed ▸ h.names, ed ▸ h.nodup, h.made,
    fun B k => by rw [eb]; exact (lookup_put ..).not.2 (h.keys B k)⟩
theorem Inv.opened (h : Inv M t D K U) (g : t.get no i = some τ) (made : τ.stage = .made) (room : t.mus.length < M)
    {mu w p} (hp : ∀ x ∈ p, Picked x.c) :
    Inv M { t.put no i { τ with stage := .opened mu w p } with mus := mu :: t.mus } D K U := by
  obtain ⟨own, O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, -, -⟩ := h.fine x hx i
  refine ⟨own, insert (B, i) O, h.put rfl rfl (h.sub.trans (Finset.subset_insert ..))
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ h.card)) room h.used
    (fine_put h.fine o (fun _ => .inr) (Finset.subset_insert ..) ⟨B, k, gn, o, fun m => ?_, fun _ => Finset.mem_insert_self .., hp⟩)⟩
  cases made.symm.trans (u m)
theorem Inv.gated (h : Inv M t D K U) (g : t.get no i = some τ) {mu w p} (st : τ.stage = .opened mu w p) (c gv) :
    Inv M (t.put no i { τ with stage := .gated mu w p c gv }) D K U := by
  obtain ⟨own, O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := h.fine x hx i
  rw [st] at u m s
  exact ⟨own, O, h.put rfl rfl h.sub h.card h.room h.used (fine_put h.fine o (fun _ => .inr) subset_rfl
    ⟨B, k, gn, o, fun z => (by cases u z), fun _ => m (by simp), s⟩)⟩
theorem Inv.done (h : Inv M t D K U) (g : t.get no i = some τ) {mu w p c gv} (st : τ.stage = .gated mu w (some p) c gv) :
    ∃ B ∈ K, B ∈ D ∧ τ.gn = B ∧ (B, i) ∉ U ∧ Picked p.c ∧
      Inv M (t.put no i { τ with stage := .done }) D K (insert (B, i) U) := by
  obtain ⟨own, O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := h.fine x hx i
  rw [st] at u m s
  have mem := m (by simp)
  refine ⟨B, k, h.made k, gn, fun z => (by cases u z), s p rfl, own, O, h.put rfl rfl (Finset.insert_subset mem h.sub)
    h.card h.room (fun y hy => ?_) (fine_put h.fine o (fun _ => Finset.mem_insert.1) subset_rfl
      ⟨B, k, gn, o, fun _ => rfl, fun _ => mem, trivial⟩)⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  exacts [k, h.used y hy]
theorem fine_mono {K'} (hK : K ⊆ K') {no i τ} (h : Fine own K U O no i τ) : Fine own K' U O no i τ := by
  obtain ⟨B, k, r⟩ := h
  exact ⟨B, hK k, r⟩
theorem fill_blocks_congr {α' : Fin n → Kit.Pub} {β' : Fin n → Kit.Sec} (h : Holds own O M t D K U)
    (e : ∀ B ∈ K, α' B = α B ∧ β' B = β B) : (fill α' β' t).blocks = (fill α β t).blocks := by
  refine List.map_congr_left fun b hb => congrArg _ (funext fun i => ?_)
  obtain ⟨B, k, gn, -⟩ := h.fine b hb i
  simp only [fillTry, gn, atP_val, atS_val, (e B k).1, (e B k).2]
theorem Inv.draw (h : Inv M t D K U) (hn : t.drawn.lookup no = none) (hl : t.drawn.length < n) :
    (⟨t.drawn.length, hl⟩ : Fin n) ∉ D ∧ (∀ d, Inv M { t with drawn := t.drawn ++ [(no, d)] } (insert ⟨t.drawn.length, hl⟩ D) K U) ∧
      ∀ α β p d, fill (update α ⟨t.drawn.length, hl⟩ p) β { t with drawn := t.drawn ++ [(no, d)] } =
        ⟨(fill α β t).blocks, t.mus, (fill α β t).drawn ++ [(no, p)]⟩ := by
  obtain ⟨own, O, h⟩ := h
  set B : Fin n := ⟨t.drawn.length, hl⟩
  have new : B ∉ D := fun k => (Nat.lt_irrefl _ ((h.drawn B).1 k))
  have ne (C : Fin n) (k : C ∈ K) : C ≠ B := fun e => new (e ▸ h.made k)
  refine ⟨new, fun d => ⟨update own B no, O, ⟨h.sub, h.card, h.room, h.used, fun e he i => ?_, by simpa using hl,
    fun C => ?_, fun C hC => ?_, ?_, fun C k => Finset.mem_insert_of_mem (h.made k), fun C k => ?_⟩⟩, fun α β p d => ?_⟩
  · obtain ⟨C, k, gn, o, r⟩ := h.fine e he i
    exact ⟨C, k, gn, (update_of_ne (ne C k) ..).trans o, r⟩
  · simp only [Finset.mem_insert, h.drawn, List.length_append, List.length_singleton, B, Fin.ext_iff]; omega
  · simp only [List.length_append, List.length_singleton] at hC
    by_cases c : C.val < t.drawn.length
    · rw [List.getElem_append_left c, h.names C c, update_of_ne (fun e => by rw [e] at c; exact Nat.lt_irrefl _ c)]
    · have e : C = B := Fin.ext (by simp only [B]; omega)
      subst e
      simp [B]
  · rw [List.map_append, List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; rintro rfl; exact (lookup_none_keys _ _).1 hn ha⟩
  · rw [update_of_ne (ne C k)]; exact h.keys C k
  · have eb := fill_blocks_congr (α' := update α B p) (β' := β) h fun C k => ⟨update_of_ne (ne C k) .., rfl⟩
    simp only [fill] at eb ⊢
    rw [Attempts.mk.injEq]
    refine ⟨eb, rfl, ?_⟩
    have cg : fillFrom (update α B p) 0 t.drawn = fillFrom α 0 t.drawn := fillFrom_congr _ 0 t.drawn fun j _ hj => by
      have hj' : j < t.drawn.length := by omega
      have : j < n := hj'.trans_le (Nat.le_of_lt hl)
      rw [show atP (update α B p) j = update α B p ⟨j, this⟩ from dif_pos this, show atP α j = α ⟨j, this⟩ from dif_pos this,
        update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp only [B] at e; omega)]
    rw [fillFrom_append, zero_add, cg, show atP (update α B p) t.drawn.length = update α B p B from atP_val _ B, update_self]
theorem Inv.block (h : Inv M t D K U) (hp : t.drawn.lookup no ≠ none) (hb : t.blocks.lookup no = none) :
    ∃ B : Fin n, B ∈ D ∧ B ∉ K ∧ (∀ α β, (fill α β t).drawn.lookup no = some (α B)) ∧
      (∀ f : Slot → Attempt, (∀ i, (f i).gn = B ∧ (f i).stage = .made) →
        Inv M { t with blocks := t.blocks ++ [(no, f)] } D (insert B K) U) ∧
      ∀ α β b, fill α (update β B b) t = fill α β t := by
  obtain ⟨own, O, h⟩ := h
  have mem : no ∈ t.drawn.map Prod.fst := by by_contra c; exact hp ((lookup_none_keys _ _).2 c)
  obtain ⟨j, hj, hjno⟩ := List.mem_iff_getElem.1 mem
  rw [List.getElem_map] at hjno
  have hj' : j < t.drawn.length := by simpa using hj
  set B : Fin n := ⟨j, hj'.trans_le h.len⟩
  have own_B : own B = no := (h.names B hj').symm.trans hjno
  have notK : B ∉ K := fun k => h.keys B k (by rw [own_B]; exact hb)
  refine ⟨B, (h.drawn B).2 hj', notK, fun α β => ?_, fun g hg => ⟨own, O, ⟨h.sub, h.card, h.room,
    fun x hx => Finset.mem_insert_of_mem (h.used x hx), fun e he i => ?_, h.len, h.drawn, h.names, h.nodup,
    Finset.insert_subset ((h.drawn B).2 hj') h.made, fun C k => ?_⟩⟩, fun α β b => ?_⟩
  · rw [show (fill α β t).drawn = fillFrom α 0 t.drawn from rfl,
      fillFrom_lookup α 0 t.drawn no j hj' hjno fun j' a b e => ?_, zero_add]
    · exact congrArg some (atP_val α B)
    · have := (List.Nodup.getElem_inj_iff h.nodup (i := j') (j := j) (hi := by simpa using b) (hj := hj)).1
        (by rw [List.getElem_map, List.getElem_map, e, hjno])
      omega
  · rcases List.mem_append.1 he with he | he
    · exact fine_mono (Finset.subset_insert ..) (h.fine e he i)
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨B, Finset.mem_insert_self .., (hg i).1, own_B, fun u => (notK (h.used _ u)).elim,
        fun m => (m (hg i).2).elim, by simp only [(hg i).2, Steered]⟩
  · rw [Ne, lookup_none_keys, not_not, List.map_append, List.mem_append]
    rcases Finset.mem_insert.1 k with rfl | k
    · exact .inr (by simp [own_B])
    · exact .inl (by by_contra c; exact h.keys C k ((lookup_none_keys _ _).2 c))
  · have eb := fill_blocks_congr (α' := α) (β' := update β B b) h fun C k =>
      ⟨rfl, update_of_ne (fun e : C = B => notK (e ▸ k)) ..⟩
    simp only [fill] at eb ⊢
    rw [eb]
end Moulin.Proof.Lines.Trees
