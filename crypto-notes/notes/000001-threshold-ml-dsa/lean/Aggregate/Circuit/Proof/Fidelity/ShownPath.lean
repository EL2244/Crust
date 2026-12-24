import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Circuit.Proof.Fidelity.Run
import Aggregate.Circuit.Proof.Fidelity.TranscriptAll
import Aggregate.Circuit.Statement.Fidelity.OnRowsBase
open Aggregate.Iop.Events Aggregate.Iop.Fields

open Classical Finset

namespace Aggregate.Iop.Fidelity.Shown

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Ran Aggregate.Iop.InnerGame Aggregate.Iop.Events
open Aggregate.Iop.Fields (K E4)

variable {β : Type} {ys : List (System β)} {d : Doms} {D : Compressed.DB (Cell sorts) sorts.Val}
  {X : Model K Q} {s : sorts.Salt} {tag : K}

theorem wd_zero : word 0 = (0 : K) := by
  have := limb_words.2.2.2.1 0 0
  change word (0 ^^^ 0) = word 0 + word 0 at this
  simpa using this

theorem word_level : word 65535 + 1 = (word 65534 : K) := by
  have := limb_words.2.2.2.1 65535 1
  change word (65535 ^^^ 1) = word 65535 + word 1 at this
  rw [show word 1 = (1 : K) from limbs.one] at this
  exact this.symm

theorem said_wide {σ : ℕ → K} (h : said σ 16 7 = List.ofFn s) (i : ℕ) (hi : i < 7) :
    σ (stmt (16 + i)) = wide s i := by
  have := congrArg (fun l => l[i]?) h
  simp only [said, List.getElem?_map, List.getElem?_range hi, Option.map_some, List.getElem?_ofFn,
    dif_pos hi, Option.some.injEq] at this
  rw [this, wide, dif_pos hi]

theorem iv_congr {a b : ℕ → K} (h : ∀ i < 7, a i = b i) : ivFs X a tag = ivFs X b tag := by
  unfold ivFs
  rw [List.map_congr_left fun i hi => h i ((List.mem_range.1 hi).trans (by norm_num)), h 6 (by norm_num)]

theorem enter_fill (cap : List K) (r : List (List K)) :
    enter X cap (r.map fill) = enter X cap r ∧ stream X cap (r.map fill) = stream X cap r :=
  (fs_all.2.1 K Q X 0 0).2 cap r

theorem lists_start {ch rs} (h : Lists X s tag ch rs) : ch.start.salt = s ∧ ch.start.tag = tag ∧
    (rs.getLast?.map (List.map fill)) = some ch.start.msg.1 := by
  induction h with
  | first m r e => exact ⟨rfl, rfl, congrArg some e.symm⟩
  | next k m r h _ _ ih =>
    refine ⟨ih.1, ih.2.1, ?_⟩
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 ih.2.2
    rw [List.getLast?_cons, hx]; exact congrArg some e

theorem lists_cv {ch rs} (h : Lists X s tag ch rs) (ha : Agrees X D ch.last) :
    ∃ v, D ch.last = some v ∧ List.ofFn v.1 = cv X (ivFs X (wide s) tag) rs := by
  obtain ⟨v, hv, h2⟩ := ha
  cases h with
  | first m r e => exact ⟨v, hv, h2.1.trans (by rw [e, (enter_fill _ r).1]; rfl)⟩
  | next k m r _ hk e => exact ⟨v, hv, h2.1.trans (by rw [hk, e, (enter_fill _ r).1]; rfl)⟩

theorem self_mem_prefixes (ch : Chain sorts) : ch ∈ ch.prefixes := by
  cases ch <;> simp [Chain.prefixes]

theorem lists_linked {ch rs} (h : Lists X s tag ch rs) (ha : ∀ c ∈ ch.prefixes, Agrees X D c.last) :
    (game ys d).Linked D ch := by
  induction h with
  | first m => trivial
  | next k m r h hk _ ih =>
    have ha' := fun c hc => ha c (List.mem_cons_of_mem _ hc)
    obtain ⟨v, hv, e⟩ := lists_cv h (ha' _ (self_mem_prefixes _))
    exact ⟨ih ha', v, hv, List.ofFn_injective (e.trans hk.symm)⟩

theorem el_unit (u) (w : List K) : Fold.el limbs embAlg w = Fold.el (unit u) embAlg w := rfl

theorem el_congr {a b : List K} (h : ∀ p < 4, a.getD p 0 = b.getD p 0) :
    Fold.el X embAlg a = Fold.el X embAlg b := by
  unfold Fold.el elem
  rw [sum_congr rfl fun p hp => by rw [h p (mem_range.1 hp)]]

theorem lists_carries {u ch rs} (h : Lists (unit u) s tag ch rs)
    (ha : ∀ c ∈ ch.prefixes, Agrees (unit u) D c.last)
    (h8 : ∀ r ∈ rs.dropLast, ∃ ws, r = [ws] ∧ ws.length = 8) :
    Fold.Carries (unit u) embAlg (foldReader ys) D ch
      (cells (unit u) (ivFs (unit u) (wide s) tag) rs).reverse := by
  induction h with
  | first m r e =>
    obtain ⟨v, hv, -, h2⟩ := ha _ (self_mem_prefixes _)
    refine .first _ _ fun v' hv' => ?_
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    simp only [foldReader, h2, el_unit u, e, (enter_fill _ r).2]; rfl
  | @next ch older k m r h hk e ih =>
    have ha' := fun c hc => ha c (List.mem_cons_of_mem _ hc)
    obtain ⟨v, hv, -, h2⟩ := ha _ (self_mem_prefixes _)
    obtain ⟨w, hw, -⟩ := ha' _ (self_mem_prefixes _)
    have ne : older ≠ [] := by cases h <;> simp
    rw [List.dropLast_cons_of_ne_nil ne] at h8
    rw [cells, List.reverse_append, List.reverse_singleton, List.singleton_append]
    refine .next k m _ (ih ha' fun r hr => h8 r (List.mem_cons_of_mem _ hr)) (by rw [hw]; rfl) ?_
      fun v' hv' => ?_
    · obtain ⟨ws, rfl, l8⟩ := h8 r List.mem_cons_self
      simp only [foldReader, el_unit u, e, List.map_cons, List.map_nil, List.reverse_singleton,
        List.flatten_singleton, fill]
      rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
      exact congrArg _ (el_congr fun p hp => List.getD_append _ _ _ _ (by simp; omega))
    obtain rfl : v = v' := Option.some.inj (hv.symm.trans hv')
    simp only [foldReader, h2, hk, el_unit u, e, (enter_fill _ r).2]

theorem hash_zero {u} {a : ℕ → K} (h : ∀ i < 7, a i = wide s i) (dom : ℕ) (hr : dom ≠ 0x29) (w : List K) (i : ℕ) :
    hashT (unit u) (wide s) dom (word 0) w i = hashK (unit u) a dom w i := by
  unfold hashT hashK
  simp only [if_neg hr]
  refine congrFun (chain_congr _ _ _ _ fun l _ => ?_) _
  split_ifs with h1
  · exact (h l (by omega)).symm
  · rw [wd_zero, zero_add]
  · exact (h 6 (by norm_num)).symm

theorem dig_called {u} {a : ℕ → K} (h : ∀ i < 7, a i = wide s i) {dom : ℕ} (hd : dom < 2 ^ 24 ∧ dom ≠ 0x29)
    {w : List K} (hc : w.length < 2 ^ 24 ∧ Agrees (unit u) D (.hash s (label 0 dom) (input w))) :
    digOf (game ys d) D s (label 0 dom) (input w) = some fun i : Fin 7 => hashK (unit u) a dom w i := by
  obtain ⟨hl, v, hv, h2⟩ := hc
  rw [digOf, hv, Option.map_some]
  congr 1
  funext i
  have := h2 i
  simp only [label, input, dif_pos hl, Fin.val_ofNat, Nat.mod_eq_of_lt hd.1] at this
  exact this.trans (hash_zero h dom hd.2 w i)

theorem climb_up {u} {a top : ℕ → K} (h : ∀ i < 7, a i = wide s i) (com : index.Com) (t : ℕ) :
    ∀ (kids : List (List K)) (ss : List sorts.Dig) (cur : ℕ → K),
    Events.climb (game ys d) D s com t ss = some (fun i : Fin 7 => cur i) →
    (∀ w ∈ kids, w.length < 2 ^ 24 ∧ Agrees (unit u) D (.hash s (label 0 0x1e) (input w))) →
    Climbs (unit u) a top cur ((List.range' ss.length kids.length).map fun l =>
      if t.testBit l then 1 else 0) kids →
    ∃ free : List sorts.Dig, free.length = ss.length + kids.length ∧
      Events.climb (game ys d) D s com t free = some fun i : Fin 7 => top i
  | [], ss, cur, hc, _, hk => ⟨ss, rfl, by
      rw [hc]; congr 1; funext i; exact hk i i.2⟩
  | k :: ks, ss, cur, hc, hw, hk => by
    rw [List.length_cons, List.range'_succ, List.map_cons] at hk
    obtain ⟨h14, hcur, hk⟩ := hk
    have hd := dig_called (ys := ys) (d := d) h (by norm_num) (hw k List.mem_cons_self)
    have two : List.ofFn (digest k 0) ++ List.ofFn (digest k 1) = k := by
      refine List.ext_getElem (by simp [h14]) fun i h1 h2 => ?_
      by_cases hi : i < 7
      · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn, digest,
          List.getD_eq_getElem _ _ (by simpa using h2)]
        simp
      · rw [List.getElem_append_right (by simpa using hi), List.getElem_ofFn, digest,
          List.getD_eq_getElem _ _ (by simp; omega)]
        congr 1; simp; omega
    have nd : index.node (digest k 0) (digest k 1) = input k := by
      rw [input, dif_pos (by omega)]; exact Subtype.ext two
    obtain ⟨free, hl, hf⟩ := climb_up h com t ks
      ((if t.testBit ss.length then digest k 0 else digest k 1) :: ss) (hashK (unit u) a 0x1e k)
      (by
        rw [Events.climb, hc, Option.bind_some, ← hd, ← nd]
        by_cases hb : t.testBit ss.length
        · have : (fun i : Fin 7 => cur i) = digest k 1 := funext fun i => by
            simpa [hb, digest] using hcur i i.2
          rw [if_pos hb, if_pos hb, this]; rfl
        · have : (fun i : Fin 7 => cur i) = digest k 0 := funext fun i => by
            simpa [hb, digest] using hcur i i.2
          rw [if_neg hb, if_neg hb, this]; rfl)
      (fun w h' => hw w (List.mem_cons_of_mem _ h')) (by simpa using hk)
    exact ⟨free, by rw [hl]; simp; omega, hf⟩

theorem climbs_length {a top : ℕ → K} : ∀ (cur : ℕ → K) (ds : List K) (ks : List (List K)),
    Climbs X a top cur ds ks → ks.length = ds.length
  | _, [], [], _ => rfl
  | _, _ :: ds, _ :: ks, h => congrArg (· + 1) (climbs_length _ ds ks h.2.2)
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

end Aggregate.Iop.Fidelity.Shown
