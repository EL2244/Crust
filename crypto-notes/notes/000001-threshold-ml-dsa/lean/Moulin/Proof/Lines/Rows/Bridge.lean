import Moulin.Proof.Lines.Chain.BridgeAll
import Moulin.Proof.Lines.Rows.Games
open Common Common.Hop Shared.Games.Lifted Moulin.Proof.Lines.Chain
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Rows
open Shared.Games
theorem gram'_eq (k : Class) (s : Pair) (i : Fin 256) : gram' k.row s i = paired 1 16 s s i := by
  rcases Class.stock_cases k with ⟨w, d, e⟩ | ⟨w, d, e⟩ <;> rw [e] <;>
    simp only [gram', gram, paired, Class.stock] <;> push_cast <;> omega
theorem passes_iff (k k' : Class) (s : Pair) : Passes k.row s ↔ Passes k'.row s := by
  simp only [Passes, gram'_eq]
  rcases Class.stock_cases k with ⟨w, d, e⟩ | ⟨w, d, e⟩ <;> rcases Class.stock_cases k' with ⟨w', d', e'⟩ | ⟨w', d', e'⟩ <;>
    rw [e, e'] <;> simp only [Class.stock]
end Moulin.Proof.Lines.Rows
end
noncomputable section
namespace Moulin.Proof.Lines.Trees.Mix
export Moulin.Proof.Lines.Rows (step signs reply ideal single core Tests Moves Plants Guards Dithers Tilts Sets Swaps number kind)
open Classical Function Shared.Games Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
variable {n : ℕ} (α : Fin n → Kit.Pub) (β : Fin n → Kit.Sec)

def fillD : ℕ → List (ℕ × Kit.Pub) → List (ℕ × Kit.Pub)
  | _, [] => []
  | k, e :: l => (e.1, atP α (k)) :: fillD (k + 1) l
def fill (t : Attempts) : Attempts :=
  ⟨t.blocks.map fun b => (b.1, fun i => fillTry α β i (b.2 i)), t.mus, fillD α 0 t.drawn⟩
theorem fillD_length : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)), (fillD α k l).length = l.length
  | _, [] => rfl
  | k, _ :: l => congrArg (· + 1) (fillD_length (k + 1) l)
theorem fillD_append : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)) (e : ℕ × Kit.Pub),
    fillD α k (l ++ [e]) = fillD α k l ++ [(e.1, atP α ((k + l.length)))]
  | k, [], e => by simp [fillD]
  | k, d :: l, e => by
    rw [List.cons_append, fillD, fillD, fillD_append (k + 1) l e, List.length_cons, List.cons_append,
      show k + 1 + l.length = k + (l.length + 1) by omega]
theorem fillD_congr {α' : Fin n → Kit.Pub} : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)),
    (∀ j, j < k + l.length → atP α' j = atP α j) → fillD α' k l = fillD α k l
  | _, [], _ => rfl
  | k, e :: l, h => by
    rw [fillD, fillD, h _ (by simp only [List.length_cons]; omega),
      fillD_congr (k + 1) l fun j b => h j (by simp only [List.length_cons]; omega)]
theorem fillD_lookup_none : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)) (no : ℕ),
    (fillD α k l).lookup no = none ↔ l.lookup no = none
  | _, [], _ => Iff.rfl
  | k, e :: l, no => by
    by_cases h : no = e.1
    · simp [fillD, h]
    · have : (no == e.1) = false := by simp [h]
      simp only [fillD, List.lookup, this]
      exact fillD_lookup_none (k + 1) l no
theorem fillD_lookup : ∀ (k : ℕ) (l : List (ℕ × Kit.Pub)) (no : ℕ) (j : ℕ) (hj : j < l.length), l[j].1 = no →
    (∀ j' < j, ∀ h : j' < l.length, l[j'].1 ≠ no) → (fillD α k l).lookup no = some (atP α ((k + j)))
  | _, [], _, _, hj, _, _ => by simp at hj
  | k, e :: l, no, 0, _, h, _ => by
    simp only [List.getElem_cons_zero] at h
    simp [fillD, h]
  | k, e :: l, no, j + 1, hj, h, h' => by
    have ne : e.1 ≠ no := h' 0 (by omega) (by simp)
    have : (no == e.1) = false := by simp [Ne.symm ne]
    simp only [fillD, List.lookup, this]
    rw [fillD_lookup (k + 1) l no j (by simpa using hj) (by simpa using h)
      fun j' a b => by
        have := h' (j' + 1) (by omega) (by simp only [List.length_cons]; omega)
        rwa [List.getElem_cons_succ] at this,
      show k + 1 + j = k + (j + 1) by omega]
theorem lookup_fill (t : Attempts) (no : ℕ) :
    (fill α β t).blocks.lookup no = (t.blocks.lookup no).map fun f i => fillTry α β i (f i) :=
  Trees.lookup_fill α β t no
theorem get_fill (t : Attempts) (no : ℕ) (i : Slot) : (fill α β t).get no i = (t.get no i).map (fillTry α β i) :=
  Trees.get_fill α β t no i
theorem put_fill (t : Attempts) (no : ℕ) (i : Slot) (τ : Attempt) :
    (fill α β t).put no i (fillTry α β i τ) = fill α β (t.put no i τ) := by
  have := Trees.put_fill α β t no i τ
  simp only [Trees.fill, Attempts.put, Attempts.mk.injEq] at this
  simp only [fill, Attempts.put, Attempts.mk.injEq]
  refine ⟨this.1, ?_⟩
  simp
theorem length_fill (t : Attempts) : (fill α β t).blocks.length = t.blocks.length := List.length_map _
theorem drawn_length_fill (t : Attempts) : (fill α β t).drawn.length = t.drawn.length := fillD_length α 0 _

def Fine (own : Fin n → ℕ) (K : Finset (Fin n)) (U O : Finset (Fin n × Slot)) (no : ℕ) (i : Slot) (τ : Attempt) : Prop :=
  ∃ B ∈ K, τ.gn = B ∧ (own B = no ∧ kind B = kind no) ∧ ((B, i) ∈ U → τ.stage = .done) ∧ (τ.stage ≠ .made → (B, i) ∈ O) ∧
    Steered τ.stage
structure Holds (own : Fin n → ℕ) (O : Finset (Fin n × Slot)) (M : ℕ) (t : Attempts) (D K : Finset (Fin n))
    (U : Finset (Fin n × Slot)) : Prop where
  sub : U ⊆ O
  card : O.card ≤ t.mus.length
  room : t.mus.length ≤ M
  used : ∀ x ∈ U, x.1 ∈ K
  fine : ∀ e ∈ t.blocks, ∀ i, Fine own K U O e.1 i (e.2 i)
  len : t.drawn.length ≤ n
  drawn : ∀ B : Fin n, B ∈ D ↔ ∃ j, ∃ h : j < t.drawn.length, B.val = j
  names : ∀ j (h : j < t.drawn.length) (B : Fin n), B.val = j → own B = (t.drawn[j]'h).1
  nodup : (t.drawn.map Prod.fst).Nodup
  made : K ⊆ D
  keys : ∀ B ∈ K, t.blocks.lookup (own B) ≠ none
def Inv (M : ℕ) (t : Attempts) (D K : Finset (Fin n)) (U : Finset (Fin n × Slot)) : Prop := ∃ own O, Holds own O M t D K U
variable {α β} {M : ℕ} {t : Attempts} {D K : Finset (Fin n)} {U U' O O' : Finset (Fin n × Slot)} {own : Fin n → ℕ} {no : ℕ}
  {i : Slot} {τ : Attempt}
theorem inv_start : Inv (n := n) M ⟨[], [], []⟩ ∅ ∅ ∅ :=
  ⟨fun _ => 0, ∅, ⟨subset_rfl, le_rfl, Nat.zero_le _, by simp, by simp, Nat.zero_le _, by simp,
    fun _ h => (Nat.not_lt_zero _ h).elim, List.nodup_nil, subset_rfl, by simp⟩⟩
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
    exact ne (o.1.symm.trans hB) rfl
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
    (fine_put h.fine o.1 (fun _ => .inr) (Finset.subset_insert ..) ⟨B, k, gn, o, fun m => ?_, fun _ => Finset.mem_insert_self .., hp⟩)⟩
  cases made.symm.trans (u m)
theorem Inv.gated (h : Inv M t D K U) (g : t.get no i = some τ) {mu w p} (st : τ.stage = .opened mu w p) (c gv) :
    Inv M (t.put no i { τ with stage := .gated mu w p c gv }) D K U := by
  obtain ⟨own, O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := h.fine x hx i
  rw [st] at u m s
  exact ⟨own, O, h.put rfl rfl h.sub h.card h.room h.used (fine_put h.fine o.1 (fun _ => .inr) subset_rfl
    ⟨B, k, gn, o, fun z => (by cases u z), fun _ => m (by simp), s⟩)⟩
theorem Inv.done (h : Inv M t D K U) (g : t.get no i = some τ) {mu w p c gv} (st : τ.stage = .gated mu w (some p) c gv) :
    ∃ B ∈ K, B ∈ D ∧ τ.gn = B ∧ kind B = kind no ∧ (B, i) ∉ U ∧ Picked p.c ∧
      Inv M (t.put no i { τ with stage := .done }) D K (insert (B, i) U) := by
  obtain ⟨own, O, h⟩ := h
  obtain ⟨x, hx, rfl, rfl⟩ := mem_of_get g
  obtain ⟨B, k, gn, o, u, m, s⟩ := h.fine x hx i
  rw [st] at u m s
  have mem := m (by simp)
  refine ⟨B, k, h.made k, gn, o.2, fun z => (by cases u z), s p rfl, own, O, h.put rfl rfl (Finset.insert_subset mem h.sub)
    h.card h.room (fun y hy => ?_) (fine_put h.fine o.1 (fun _ => Finset.mem_insert.1) subset_rfl
      ⟨B, k, gn, o, fun _ => rfl, fun _ => mem, trivial⟩)⟩
  rcases Finset.mem_insert.1 hy with rfl | hy
  exacts [k, h.used y hy]
theorem fine_mono {K'} (hK : K ⊆ K') {no i τ} (h : Fine own K U O no i τ) : Fine own K' U O no i τ := by
  obtain ⟨B, k, r⟩ := h
  exact ⟨B, hK k, r⟩
theorem place_lt (h : Holds own O M t D K U) {B : Fin n} (hB : B ∈ D) : B.val < t.drawn.length := by
  obtain ⟨j, hj, e⟩ := (h.drawn B).1 hB
  have := Nat.mod_lt (t.drawn[j]'hj).1 (show 0 < 2 by norm_num)
  omega
theorem fill_blocks_congr {α' : Fin n → Kit.Pub} {β' : Fin n → Kit.Sec} (h : Holds own O M t D K U)
    (e : ∀ B ∈ K, α' B = α B ∧ β' B = β B) : (fill α' β' t).blocks = (fill α β t).blocks := by
  refine List.map_congr_left fun b hb => congrArg _ (funext fun i => ?_)
  obtain ⟨B, k, gn, -⟩ := h.fine b hb i
  simp only [fillTry, gn, atP_val, atS_val, (e B k).1, (e B k).2]
theorem Inv.draw (h : Inv M t D K U) (hn : t.drawn.lookup no = none) (hl : t.drawn.length + 1 ≤ n) :
    (⟨t.drawn.length, by omega⟩ : Fin n) ∉ D ∧
      (∀ d, Inv M { t with drawn := t.drawn ++ [(no, d)] } (insert ⟨t.drawn.length, by omega⟩ D) K U) ∧
      ∀ (α : Fin n → Kit.Pub) β p d, fill (update α ⟨t.drawn.length, by omega⟩ p) β { t with drawn := t.drawn ++ [(no, d)] } =
        ⟨(fill α β t).blocks, t.mus, (fill α β t).drawn ++ [(no, p)]⟩ := by
  obtain ⟨own, O, h⟩ := h
  set B : Fin n := ⟨t.drawn.length, by omega⟩
  have new : B ∉ D := fun k => by have := place_lt h k; simp only [B] at this; omega
  have ne (C : Fin n) (k : C ∈ D) : C ≠ B := fun e => new (e ▸ k)
  refine ⟨new, fun d => ⟨update own B no, O, ⟨h.sub, h.card, h.room, h.used, fun e he i => ?_, by simp only [List.length_append, List.length_singleton]; omega,
    fun C => ?_, fun j hj C hC => ?_, ?_, fun C k => Finset.mem_insert_of_mem (h.made k), fun C k => ?_⟩⟩, fun α β p d => ?_⟩
  · obtain ⟨C, k, gn, o, r⟩ := h.fine e he i
    exact ⟨C, k, gn, ⟨(update_of_ne (ne C (h.made k)) ..).trans o.1, o.2⟩, r⟩
  · simp only [Finset.mem_insert, h.drawn, List.length_append, List.length_singleton]
    constructor
    · rintro (rfl | ⟨j, hj, e⟩)
      · exact ⟨t.drawn.length, by omega, by simp [B]⟩
      · exact ⟨j, by omega, e⟩
    · rintro ⟨j, hj, e⟩
      by_cases c : j < t.drawn.length
      · exact .inr ⟨j, c, e⟩
      · have : j = t.drawn.length := by omega
        subst this
        refine .inl (Fin.ext ?_)
        exact e
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases c : j < t.drawn.length
    · simp only [List.getElem_append_left c] at hC ⊢
      have hne : C ≠ B := fun e => by
        have m1 := Nat.mod_lt (t.drawn[j]'c).1 (show 0 < 2 by norm_num)
        have := congrArg Fin.val e
        simp only [B] at this
        omega
      rw [update_of_ne hne]
      exact h.names j c C hC
    · have : j = t.drawn.length := by omega
      subst this
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton] at hC ⊢
      rw [show C = B from Fin.ext hC, update_self]
  · rw [List.map_append, List.nodup_append]
    exact ⟨h.nodup, by simp, fun a ha b hb => by
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb; rintro rfl; exact (lookup_none_keys _ _).1 hn ha⟩
  · rw [update_of_ne (ne C (h.made k))]; exact h.keys C k
  · have eb := fill_blocks_congr (α' := update α B p) (β' := β) h fun C k => ⟨update_of_ne (ne C (h.made k)) .., rfl⟩
    simp only [fill] at eb ⊢
    rw [Attempts.mk.injEq]
    refine ⟨eb, rfl, ?_⟩
    have cg : fillD (update α B p) 0 t.drawn = fillD α 0 t.drawn := fillD_congr _ 0 t.drawn fun j hj => by
      by_cases hn' : j < n
      · rw [show atP (update α B p) j = update α B p ⟨j, hn'⟩ from dif_pos hn', show atP α j = α ⟨j, hn'⟩ from dif_pos hn',
          update_of_ne (fun e => by rw [Fin.ext_iff] at e; simp only [B] at e; omega)]
      · rw [show atP (update α B p) j = Classical.ofNonempty from dif_neg hn', show atP α j = Classical.ofNonempty from dif_neg hn']
    rw [fillD_append, zero_add, cg, show atP (update α B p) (t.drawn.length) = update α B p B from atP_val _ B,
      update_self]
theorem Inv.block (h : Inv M t D K U) (hp : t.drawn.lookup no ≠ none) (hb : t.blocks.lookup no = none) :
    ∃ B : Fin n, B ∈ D ∧ B ∉ K ∧ kind B = kind no ∧ (∀ α β, (fill α β t).drawn.lookup no = some (α B)) ∧
      (∀ f : Slot → Attempt, (∀ i, (f i).gn = B ∧ (f i).stage = .made) →
        Inv M { t with blocks := t.blocks ++ [(no, f)] } D (insert B K) U) ∧
      ∀ α β b, fill α (update β B b) t = fill α β t := by
  obtain ⟨own, O, h⟩ := h
  have mem : no ∈ t.drawn.map Prod.fst := by by_contra c; exact hp ((lookup_none_keys _ _).2 c)
  obtain ⟨j, hj, hjno⟩ := List.mem_iff_getElem.1 mem
  rw [List.getElem_map] at hjno
  have hj' : j < t.drawn.length := by simpa using hj
  set B : Fin n := ⟨j, by have := h.len; have := Nat.mod_lt no (show 0 < 2 by norm_num); omega⟩
  have own_B : own B = no := (h.names j hj' B (by simp only [B, hjno])).trans hjno
  have BD : B ∈ D := (h.drawn B).2 ⟨j, hj', by simp only [B, hjno]⟩
  have notK : B ∉ K := fun k => h.keys B k (by rw [own_B]; exact hb)
  have par : kind B = kind no := rfl
  refine ⟨B, BD, notK, par, fun α β => ?_, fun g hg => ⟨own, O, ⟨h.sub, h.card, h.room,
    fun x hx => Finset.mem_insert_of_mem (h.used x hx), fun e he i => ?_, h.len, h.drawn, h.names, h.nodup,
    Finset.insert_subset BD h.made, fun C k => ?_⟩⟩, fun α β b => ?_⟩
  · rw [show (fill α β t).drawn = fillD α 0 t.drawn from rfl,
      fillD_lookup α 0 t.drawn no j hj' hjno fun j' a b e => ?_, zero_add]
    · exact congrArg some (atP_val α B)
    · have := (List.Nodup.getElem_inj_iff h.nodup (i := j') (j := j) (hi := by simpa using b) (hj := hj)).1
        (by rw [List.getElem_map, List.getElem_map, e, hjno])
      omega
  · rcases List.mem_append.1 he with he | he
    · exact fine_mono (Finset.subset_insert ..) (h.fine e he i)
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨B, Finset.mem_insert_self .., (hg i).1, ⟨own_B, par⟩, fun u => (notK (h.used _ u)).elim,
        fun m => (m (hg i).2).elim, by simp only [(hg i).2, Steered]⟩
  · rw [Ne, lookup_none_keys, not_not, List.map_append, List.mem_append]
    rcases Finset.mem_insert.1 k with rfl | k
    · exact .inr (by simp [own_B])
    · exact .inl (by by_contra c; exact h.keys C k ((lookup_none_keys _ _).2 c))
  · have eb := fill_blocks_congr (α' := α) (β' := update β B b) h fun C k =>
      ⟨rfl, update_of_ne (fun e : C = B => notK (e ▸ k)) ..⟩
    simp only [fill] at eb ⊢
    rw [eb]
end Moulin.Proof.Lines.Trees.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Trees.Mix
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Gauss.Core (avg_map avg_bind' avg_const avg_prod coin_true)
open Shared.Gauss (Chal Key)
open Shared.Gauss.Numbers (RealPair coin)
open scoped ENNReal
variable (C : Caps) (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq) (cls : Class) (rho : Key) (set : Cover)

def host (w : Bool) (x : Ask) (σ : Pair × State) : PMF (x.Reply × Pair × State) :=
  fixed g ((fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2)
variable {C g s A T cls rho set}
theorem host_use {w u t} {γ : Type} {p : Common.P γ} {v : γ → u.Value} {t' : γ → Attempts}
    (h : late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) = (fun x => some (v x, t' x, set)) <$> p) (F) :
    avg (host C g w (.use u) (named s A T cls rho set t)) F =
      avg (fixed g p) fun x => F (some (v x), named s A T cls rho set (t' x)) := by
  have e : code C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h, fixed_map', Shared.Gauss.Core.avg_map]
theorem host_none {w u t} (h : late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) = pure none) :
    host C g w (.use u) (named s A T cls rho set t) = .pure (none, named s A T cls rho set t) := by
  have e : code C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) =
      late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (t, set) := by cases w <;> rfl
  simp only [host, named, reply, State.pk, e, h]; rfl
variable {t : Attempts} {D K : Finset (Fin C.blocks)} {U : Finset (Fin C.blocks × Slot)}
variable (g s A T cls rho set) in
abbrev Is (x : Ask) (t : Attempts) (D K : Finset (Fin C.blocks)) (U : Finset (Fin C.blocks × Slot)) : Prop :=
  Game.Kind Kit.src (fun w (B : Fin C.blocks) => Tw s (kind B) w) (host C g) (fun α β t => named s A T cls rho set (fill α β t)) (Inv C.opens) x t D K U
theorem is_none (inv : Inv C.opens t D K U) {u}
    (h : ∀ w (α : Fin C.blocks → Kit.Pub) (β : Fin C.blocks → Kit.Sec),
      late C (mode w) s (kind (number u)).row ⟨rho, A, high T⟩ T u (fill α β t, set) = pure none) :
    Is g s A T cls rho set (.use u) t D K U :=
  .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w α β F => by
    rw [host_none (h w α β), avg_pure, avg_pure]
theorem of_get_fill {α : Fin C.blocks → Kit.Pub} {β : Fin C.blocks → Kit.Sec} {no i τ'} (h : (fill α β t).get no i = some τ') :
    ∃ τ, t.get no i = some τ ∧ τ.stage = τ'.stage := by
  obtain ⟨τ, e, rfl⟩ := Option.map_eq_some_iff.1 ((get_fill α β t no i).symm.trans h)
  exact ⟨τ, e, rfl⟩
theorem get_fill_of (α : Fin C.blocks → Kit.Pub) (β : Fin C.blocks → Kit.Sec) {no i τ} (h : t.get no i = some τ) :
    (fill α β t).get no i = some (fillTry α β i τ) := by rw [get_fill, h]; rfl

theorem is_next1 (inv : Inv C.opens t D K U) (no i msg aw sh) :
    Is g s A T cls rho set (.use (.commit no i msg aw sh)) t D K U := by
  by_cases ok : ∃ τ, t.get no i = some τ ∧ τ.stage = .made ∧ t.mus.length < C.opens
  · obtain ⟨τ, h, st, room⟩ := ok
    refine .idle ((fixed g (opening (kind no).row ⟨rho, A, high T⟩ set msg aw sh)).map fun x => (some x.2.1,
      { t.put no i { τ with stage := .opened x.1 x.2.1 x.2.2 } with mus := x.1 :: t.mus })) (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.opened h st room (leaves_fixed' g (opening_picked msg aw sh) x hx)
    · rw [host_use (late_next1 (mode_ne w) (get_fill_of α β h) st room msg aw sh), Shared.Gauss.Core.avg_map]
      refine congrArg _ (funext fun x => congrArg (fun b => F (_, named s A T cls rho set ⟨b, _, _⟩)) ?_)
      exact congrArg Attempts.blocks (put_fill α β t no i { τ with stage := .opened x.1 x.2.1 x.2.2 })
  · refine is_none inv fun w α β => late_next1_none fun τ' h st room => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, e, e'.trans st, room⟩
theorem is_next2 (inv : Inv C.opens t D K U) (no i c) : Is g s A T cls rho set (.use (.test no i c)) t D K U := by
  by_cases ok : ∃ τ mu w p, t.get no i = some τ ∧ τ.stage = .opened mu w p
  · obtain ⟨τ, mu, v, p, h, st⟩ := ok
    refine .idle ((unif Fp).map fun gv => (some gv, t.put no i { τ with stage := .gated mu v p c gv }))
      (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv.gated h st c x
    · rw [host_use (late_next2 (get_fill_of α β h) st c), Shared.Gauss.Core.avg_map, fixed_sample']
      exact congrArg _ (funext fun gv => congrArg (fun b => F (_, named s A T cls rho set b))
        (put_fill α β t no i { τ with stage := .gated mu v p c gv }))
  · refine is_none inv fun w α β => late_next2_none fun τ' h mu v p st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, e, e'.trans st⟩
theorem is_draw (inv : Inv C.opens t D K U) (no) : Is g s A T cls rho set (.use (.draw no)) t D K U := by
  by_cases ok : t.drawn.lookup no = none ∧ t.drawn.length < C.blocks
  · obtain ⟨new, keep, feq⟩ := inv.draw ok.1 (by have := ok.2; omega)
    refine .draw _ new (fun p => some p) (fun _ => { t with drawn := t.drawn ++ [(no, Classical.ofNonempty)] })
      (fun _ => keep _) fun w α β F => ?_
    have c : (fill α β t).drawn.lookup no = none ∧ (fill α β t).drawn.length < C.blocks :=
      ⟨(fillD_lookup_none α 0 t.drawn no).2 ok.1, (drawn_length_fill α β t).trans_lt ok.2⟩
    rw [host_use (p := sample (unif Kit.Pub)) (v := id)
      (t' := fun p => { fill α β t with drawn := (fill α β t).drawn ++ [(no, p)] }) ((late_draw).trans (if_pos c)),
      fixed_sample']
    refine congrArg _ (funext fun p => ?_)
    rw [feq]; rfl
  · refine is_none inv fun w α β => (late_draw).trans (if_neg fun c => ok ⟨?_, ?_⟩)
    · exact (fillD_lookup_none α 0 t.drawn no).1 c.1
    · exact (drawn_length_fill α β t).symm.trans_lt c.2
theorem is_block (inv : Inv C.opens t D K U) (no a) : Is g s A T cls rho set (.use (.block no a)) t D K U := by
  by_cases ok : t.drawn.lookup no ≠ none ∧ t.blocks.lookup no = none ∧ t.blocks.length < C.blocks
  · obtain ⟨B, BD, BK, -, look, keep, same⟩ := inv.block ok.1 ok.2.1
    let blank (e : Slot → Both Fp) (i : Slot) : Attempt :=
      ⟨0, B, 0, a i, (fun k => ((e i).1 k).valMinAbs, fun k => ((e i).2 k).valMinAbs), 0, .made⟩
    refine .make B BD BK ((unif _).map fun e => (some fun i => (blank e i).e, { t with blocks := t.blocks ++ [(no, blank e)] }))
      (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨e, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact keep _ fun _ => ⟨rfl, rfl⟩
    · have c : (fill α β t).blocks.lookup no = none ∧ (fill α β t).blocks.length < C.blocks :=
        ⟨by rw [lookup_fill, ok.2.1]; rfl, (length_fill α β t).trans_lt ok.2.2⟩
      have e1 : late C (mode w) s (kind no).row ⟨rho, A, high T⟩ T (.block no a) (fill α β t, set) =
          (fun τ => some (fun i => (τ i).e, { fill α β t with blocks := (fill α β t).blocks ++ [(no, τ)] }, set)) <$>
            sample (made (α B) a) := by
        rw [late_block, look α β]; exact if_pos c
      rw [host_use e1, fixed_sample', made, Shared.Gauss.Core.avg_map, avg_prod]
      refine congrArg _ (funext fun b => ?_)
      rw [Shared.Gauss.Core.avg_map]
      refine congrArg _ (funext fun e => congrArg (fun u => F (_, named s A T cls rho set u)) ?_)
      rw [← same α β b]
      simp only [Mix.fill, List.map_append, List.map_cons, List.map_nil]
      congr 2
      refine congrArg (fun f => [(no, f)]) (funext fun i => ?_)
      simp only [fillTry, blank, atP_val α B, atS_val (update β B b) B, update_self]
  · refine is_none inv fun w α β => (late_block a).trans ?_
    rcases hl : (fill α β t).drawn.lookup no with _ | p
    · rfl
    · refine if_neg fun c => ok ⟨fun h => ?_, ?_, (length_fill α β t).symm.trans_lt c.2⟩
      · have e : (fill α β t).drawn.lookup no = none := (fillD_lookup_none α 0 t.drawn no).2 h
        rw [e] at hl; cases hl
      · exact Option.map_eq_none_iff.1 ((lookup_fill α β t no).symm.trans c.1)
theorem is_next3 (ch : ∀ w, Game.Chances (fun B : Fin C.blocks => Tw s (kind B) w)) (inv : Inv C.opens t D K U) (no i) :
    Is g s A T cls rho set (.use (.release no i)) t D K U := by
  by_cases ok : ∃ τ mu w p gv, t.get no i = some τ ∧ τ.stage = .gated mu w (some p) p.c gv
  · obtain ⟨τ, mu, v, p, gv, h, st⟩ := ok
    obtain ⟨B, old, BD, gn, par, free, picked, keep⟩ := inv.done h st
    have hk : kind B = kind no := par
    refine .use B i (gv, p.c) BD old free Pair _
      (meas_seen (kind no).row A (centre (kind no).row { τ with x := 0 }) (v + scale p.c T))
      (fun o => some (o.map fun Z => modq Z.1)) _ keep fun w α β F => ?_
    have x : (fillTry α β i τ).x = Kit.src.nonce (α B) (β B) i := by simp only [fillTry, gn, atP_val, atS_val]
    have put : (fill α β t).put no i { fillTry α β i τ with stage := .done } = fill α β (t.put no i { τ with stage := .done }) :=
      put_fill α β t no i { τ with stage := .done }
    have law (pa : PMF Bool) (pz : PMF Pair) (t' : Attempts) (e : late C (mode w) s (kind no).row ⟨rho, A, high T⟩ T (.release no i)
        (fill α β t, set) = sample pa >>= fun acc => sample pz >>= fun Z =>
          pure (some (if acc then some (modq Z.1) else none, t', set))) {y : ℝ} (hy : pa true = .ofReal y) (h0 : 0 ≤ y) :
        avg (host C g w (.use (.release no i)) (named s A T cls rho set (fill α β t))) F =
          .ofReal y * avg pz (fun Z => F (some (some (modq Z.1)), named s A T cls rho set t')) +
          .ofReal (1 - y) * F (some none, named s A T cls rho set t') := by
      rw [host_use (p := sample pa >>= fun acc => sample pz >>= fun Z => pure (acc, Z))
        (v := fun x => if x.1 then some (modq x.2.1) else none) (t' := fun _ => t') (e.trans (by
          simp only [map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]))]
      simp only [fixed_bind', fixed_sample', fixed_pure', avg_bind']
      rw [avg_bool hy h0]
      simp only [pure, avg_pure, if_true, Bool.false_eq_true, if_false, Shared.Gauss.Core.avg_const]
    have c := ch w B (gv, p.c) (Kit.src.nonce (α B) (β B) i)
    dsimp only at c ⊢
    rw [hk] at c ⊢
    have ce : centre (kind no).row ⟨0, (fillTry α β i τ).gn, (fillTry α β i τ).gr, (fillTry α β i τ).a, (fillTry α β i τ).e,
        (fillTry α β i τ).y, (fillTry α β i τ).stage⟩ = centre (kind no).row ⟨0, τ.gn, τ.gr, τ.a, τ.e, τ.y, τ.stage⟩ := rfl
    have hy : (if mode w = .split then (unif Coin).map fun u =>
        decide (Accepts (kind no).row gv (gv - (logRatio (kind no).row (fillTry α β i τ).x s p.c + u.gn))) else coin (rate (kind no).row gv)) true =
        .ofReal ((Tw s (kind no) w).p (gv, p.c) 0 (Kit.src.nonce (α B) (β B) i)) := by
      cases w
      · rw [if_neg fun h => nomatch h]; exact coin_true c.2
      · rw [if_pos (show mode true = .split from rfl), x]; exact acc_real (kind no).row gv picked _
    have hv : ((unit (kind no).row.lift1 • ((Tw s (kind no) w).ν (gv, p.c)).1, unit (kind no).row.lift2 • ((Tw s (kind no) w).ν (gv, p.c)).2) : RealPair) =
        if mode w = .split then ((fun k => (scale p.c s.1 k : ℤ), fun k => (scale p.c s.2 k : ℤ)) : RealPair) else 0 := by
      cases w
      · exact (Prod.ext (smul_zero _) (smul_zero _)).trans (if_neg fun h => nomatch h).symm
      · rw [if_pos (show mode true = .split from rfl), Tw]; exact shift_real (s := s) (kind no) gv picked
    rw [law _ _ _ (late_next3 (get_fill_of α β h) st) hy c.1]
    rw [blur_eq _ _ _ _ x (Tw s (kind no) w) (gv, p.c) _ hv]
    rw [put, ce]
    simp only [Option.map_some, Option.map_none]
  · refine is_none inv fun w α β => late_next3_none fun τ' h mu v p gv st => ?_
    obtain ⟨τ, e, e'⟩ := of_get_fill h
    exact ok ⟨τ, mu, v, p, gv, e, e'.trans st⟩
theorem is_kind (ch : ∀ w, Game.Chances (fun B : Fin C.blocks => Tw s (kind B) w)) (x : Ask) (inv : Inv C.opens t D K U) :
    Is g s A T cls rho set x t D K U := by
  rcases x with y | ⟨c, k⟩ | u
  · refine .idle ((fixed g (Lines.Chain.read set y)).map (·, t)) (fun r hr => ?_) fun w α β F => ?_
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact inv
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
  · exact .idle (.pure (none, t)) (fun r hr => by cases (PMF.mem_support_pure_iff _ _).1 hr; exact inv) fun w α β F =>
      (avg_pure _ _).trans (avg_pure (none, t) fun r => F (r.1, named s A T cls rho set (fill α β r.2))).symm
  · cases u
    exacts [is_draw inv .., is_block inv .., is_next1 inv .., is_next2 inv .., is_next3 ch inv ..]
end Moulin.Proof.Lines.Trees.Mix
end
noncomputable section
namespace Moulin.Proof.Lines.Trees.Mix
open Moulin.Proof.Lines.Rows (passes_iff)
open Classical Function MeasureTheory Shared.Games Common Moulin.Proof.Lines.Box Moulin.Proof.Lines.Chain
open Shared.Gauss.Core (avg_bind' avg_map avg_const avg_mono avg_add avg_mul avg_zero val_ret val_draw val_ask)
open Shared.Gauss (Chal Key)
open Common.Hop (Tools val)
open scoped ENNReal

def closing (o : Claim) (σ : Pair × State) : Common.P Bool :=
  (· && decide (∀ n ∈ σ.2.named, Passes n.1.row σ.1 ∧ (true → ∀ k, Good k σ.2.A))) <$> ending o σ.2
variable {C : Caps} {L : Constants} (g : Bytes → Out) (s : Pair) (A : Mat) (T : Vec 6 Fq)
def worth (C : Caps) (w : Bool) : Prog Ask Ask.Reply Claim → Pair × State → ℝ≥0∞ :=
  val (host C g w) fun o σ => fixed g (closing o σ) true
def tilted (C : Caps) (L : Constants) (y : ℝ≥0∞) : ℝ≥0∞ := L.bound C.blocks C.opens y
theorem worth_fails {cls : Class} (h : ¬ Passes cls.row s) (rho w) (p : Prog Ask Ask.Reply Claim) (set t) :
    worth g C w p (named s A T cls rho set t) = 0 := by
  unfold worth
  induction p generalizing set t with
  | ret a =>
    have e : decide (∀ n ∈ (named s A T cls rho set t).2.named, Passes n.1.row (named s A T cls rho set t).1 ∧
      (true → ∀ k, Good k (named s A T cls rho set t).2.A)) = false := decide_eq_false fun k => h (k _ rfl).1
    rw [Shared.Gauss.Core.val_ret, closing, e, fixed_map', ← avg_ind, Shared.Gauss.Core.avg_map]
    simp only [Bool.and_false]; exact avg_zero _
  | draw q k ih => simp only [Shared.Gauss.Core.val_draw, ih, avg_zero]
  | ask x k ih =>
    rw [Shared.Gauss.Core.val_ask]
    rcases x with y | ⟨c, k⟩ | u
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      exact (congrArg _ (funext fun o => ih o set t)).trans (avg_zero _)
    · exact (avg_pure _ _).trans (ih none set t)
    · simp only [host, named, reply, fixed_map', Shared.Gauss.Core.avg_map]
      refine (congrArg _ (funext fun o => ?_)).trans (avg_zero _)
      rcases o with _ | o
      exacts [ih none set t, ih (some o.1) o.2.2 o.2.1]
theorem worth_named (hP : Premises L) (hs : InRange s) (cls rho set) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (named s A T cls rho set ⟨[], [], []⟩) ≤ tilted C L (worth g C false p (named s A T cls rho set ⟨[], [], []⟩)) := by
  by_cases h : Passes cls.row s
  · choose Bk hB hB0 fair flat using fun k => hP.2 k s hs ((passes_iff cls k s).1 h)
    have ch : ∀ w, Game.Chances (fun B : Fin C.blocks => Tw s (kind B) w) := fun
      | true => fun B a x => ⟨(fair _).p_nonneg a 0 x, by
          show (test (kind B).row s).p a 0 x ≤ 1; simpa using (fair (kind B)).p_le a x⟩
      | false => fun B a x => ⟨(fair _).p₀_nonneg a 0, by
          have := (fair (kind B)).p₀_le a; simp only [Fin.sum_univ_one] at this; show (test (kind B).row s).p₀ a 0 ≤ 1; linarith⟩
    exact Game.prog_bound (N := Kit.src) (Tw := fun w (B : Fin C.blocks) => Tw s (kind B) w) (h := host C g)
      (fill := fun α β t => named s A T cls rho set (Mix.fill α β t))
      (Inv := Inv C.opens) (fin := fun o σ => fixed g (closing o σ) true) hP.1.2.2.2.2.2 (bound_mono hP.1) (w := true) (w' := false)
      (fun _ => rfl) (fun B => Bk (kind B)) (fun B => ⟨hB _, hB0 _, fair _, flat _⟩) (fun t D K U inv => inv.cap)
      (fun x t D K U inv => is_kind ch x inv)
      (fun o t => ⟨fixed g (closing o (named s A T cls rho set t)), fun _ _ => rfl⟩) p inv_start
      (fun _ => Classical.ofNonempty) (fun _ => Classical.ofNonempty)
  · rw [worth_fails g s A T h]; exact zero_le
theorem worth_start (tools : Tools) (hP : Premises L) (hs : InRange s) (p : Prog Ask Ask.Reply Claim) :
    worth g C true p (s, .start A T) ≤ tilted C L (worth g C false p (s, .start A T)) := by
  have θ := theta hP.1
  induction p with
  | ret a =>
    rw [worth, Shared.Gauss.Core.val_ret]
    exact (PMF.pure_apply_of_ne false true (by simp)).trans_le zero_le
  | draw q k ih =>
    simp only [worth, Shared.Gauss.Core.val_draw]
    exact avg_power tools θ.1 θ.2 q ih
  | ask x k ih =>
    have step (w) (r) (e : host C g w x (s, .start A T) = .pure r) :
        worth g C w (.ask x k) (s, .start A T) = worth g C w (k r.1) r.2 := by
      rw [worth, Shared.Gauss.Core.val_ask, e, avg_pure]
    rcases x with y | ⟨cls, rho⟩ | u
    · rw [step true (g y, s, .start A T) rfl, step false (g y, s, .start A T) rfl]; exact ih _
    · rw [step true (some T, named s A T cls rho (fun _ => none) ⟨[], [], []⟩) rfl,
        step false (some T, named s A T cls rho (fun _ => none) ⟨[], [], []⟩) rfl]
      exact worth_named g s A T hP hs ..
    · rw [step true (none, s, .start A T) rfl, step false (none, s, .start A T) rfl]; exact ih _

def run (C : Caps) (w : Bool) (B : Lines.Chain.Inner) : Common.P Bool :=
  play opener (fun x σ => (fun y => (y.1, σ.1, y.2)) <$> reply (code C (mode w) σ.1) x σ.2) closing B
theorem chance_eq (w : Bool) (B : Lines.Chain.Inner) : (core C (mode w) true).chance B =
    (lazy (fun _ : Bytes => unif Out) (run C w B) (fun _ => none) true).toReal := chance_on ..
theorem fixed_eq (w : Bool) (B : Lines.Chain.Inner) : fixed g (run C w B) true =
    avg (unif Mat) fun A => avg keyLaw fun s => worth g C w (B A) (s, .start A (image A s)) := by
  rw [run, play, fixed_bind', bind_true, opener, fixed_bind', fixed_sample', avg_bind']
  refine congrArg _ (funext fun A => ?_)
  rw [fixed_bind', fixed_sample', avg_bind']
  exact congrArg _ (funext fun s => (avg_pure _ _).trans (fixed_run ..))
theorem tilted_real (hL : Rejects L) {x y : ℝ≥0∞} (hy : y ≠ ⊤) (h : x ≤ tilted C L y) :
    x.toReal ≤ (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) * y.toReal ^ (((L.a : ℝ) - 1) / L.a) +
      (L.charged C.blocks C.opens : ℕ) * L.eps := by
  have θ := theta hL
  have c : 0 ≤ L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens :=
    mul_nonneg (pow_nonneg (zero_le_one.trans hL.1) _) (pow_nonneg (zero_le_one.trans hL.2.1) _)
  have a : ENNReal.ofReal (L.s0 ^ L.charged C.blocks C.opens * L.σ ^ C.opens) ^ (1 / (L.a : ℝ)) *
      y ^ (((L.a : ℝ) - 1) / L.a) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg θ.1.le hy)
  have b : ((L.charged C.blocks C.opens : ℕ) : ℝ≥0∞) * .ofReal L.eps ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a, b⟩) h).trans_eq ?_
  rw [ENNReal.toReal_add a b, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal c, ENNReal.toReal_ofReal hL.2.2.1, ENNReal.toReal_natCast]
theorem lazy_tilted (tools : Tools) (hP : Premises L) (B : Lines.Chain.Inner) :
    lazy (fun _ : Bytes => unif Out) (run C true B) (fun _ => none) true ≤
      tilted C L (lazy (fun _ : Bytes => unif Out) (run C false B) (fun _ => none) true) := by
  have θ := theta hP.1
  refine lazy_power θ.1 θ.2 _ fun g => ?_
  rw [fixed_eq, fixed_eq]
  exact avg_power tools θ.1 θ.2 _ fun A => avg_power_on tools θ.1 θ.2 _ fun s hs =>
    worth_start g s A _ tools hP (OneKey.key_range s hs) (B A)
theorem tilts (T : Tools) : Tilts := fun C L B hP => by
  have h := tilted_real hP.1 (PMF.apply_ne_top _ _) (lazy_tilted (C := C) T hP B)
  rwa [← chance_eq, ← chance_eq] at h
end Moulin.Proof.Lines.Trees.Mix
end
