import MoulinHelped.Adaptive.Counted.Witness.Codes
import MoulinHelped.Adaptive.Counted.Witness.Writes
/-! # What the adversary reads fixes the reply -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost Cost.Val
open Cost.Data (code)
open Moulin.Engine (nth)
open Front
variable {G : Setup} {α β γ : Type} {n : ℕ}

theorem tabulated_get [Data β] (f : ℕ → β) : ∀ {n i : ℕ}, i < n → (tabulated n f).get (num i).path = code (f i)
  | n + 1, i, h => by
    rw [tabulated, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, get_put]
    split_ifs with e
    · rw [num.inj e]
    · exact tabulated_get f (lt_of_le_of_ne (Nat.le_of_lt_succ h) fun c => e (congrArg num c))
theorem tabulated_inj [Data β] [Faithful β] {f f' : ℕ → β} (e : tabulated n f = tabulated n f') (i : ℕ) (h : i < n) : f i = f' i :=
  code_inj ((tabulated_get f h).symm.trans (e ▸ tabulated_get f' h))
theorem past_ext {x : β} {f f' : ℕ → β} (h : Past n x f) (h' : Past n x f') (e : ∀ i < n, f i = f' i) : f = f' := funext fun i =>
  (lt_or_ge i n).elim (e i) fun c => (h i c).trans (h' i c).symm
theorem first_inj {x : β} {f f' : ℕ → β} (h : Past n x f) (h' : Past n x f') (e : first n f = first n f') : f = f' :=
  past_ext h h' fun i c => List.map_inj_left.1 e i (List.mem_range.2 c)
attribute [local irreducible] tabulated first uses outputs
theorem vec_inj {x x' : Vals} (h : Short x) (h' : Short x') (e : vec x = vec x') : x = x' := past_ext h h' (tabulated_inj e)
theorem stream_inj {s s' : Fin (2 ^ 21) → Twin} (e : tabulated (2 ^ 21) (nth s) = tabulated (2 ^ 21) (nth s')) : s = s' := funext fun g =>
  (dif_pos g.2).symm.trans ((tabulated_inj e g g.2).trans (dif_pos g.2))
theorem strands_inj : Injective strands := fun p p' e => by
  have at' (u : Use) := List.map_inj_left.1 (code_inj (α := List (Val × Val)) e) u (mem_uses u)
  exact Prod.ext (funext fun u => stream_inj (congrArg Prod.fst (at' u))) (funext fun u => stream_inj (congrArg Prod.snd (at' u)))
theorem only_congr {l : List (Party G)} {x : β} {f f' : Party G → β} (h : ∀ j ∈ l, f j = f' j) : Front.only l x f = Front.only l x f' :=
  funext fun j => by unfold Front.only; split_ifs with c; exacts [h j c, rfl]
theorem map_through {f : α → β} {h : α → γ} : ∀ {l l' : List α}, l.map f = l'.map f → (∀ a ∈ l, ∀ a' ∈ l', f a = f a' → h a = h a') →
    l.map h = l'.map h
  | [], [], _, _ => rfl
  | a :: _, a' :: _, e, c => congrArg₂ List.cons (c a List.mem_cons_self a' List.mem_cons_self (List.cons.inj e).1)
    (map_through (List.cons.inj e).2 fun b m b' m' => c b (List.mem_cons_of_mem _ m) b' (List.mem_cons_of_mem _ m'))
theorem zip_through {τ : Type} {f : τ × α → β} {h : τ × α → γ} : ∀ {l : List τ} {p p' : List α}, (l.zip p).map f = (l.zip p').map f →
    (∀ t, ∀ a ∈ p, ∀ a' ∈ p', f (t, a) = f (t, a') → h (t, a) = h (t, a')) → (l.zip p).map h = (l.zip p').map h
  | [], _, _, _, _ | _ :: _, [], [], _, _ => rfl
  | t :: _, a :: _, a' :: _, e, c => congrArg₂ List.cons (c t a List.mem_cons_self a' List.mem_cons_self (List.cons.inj e).1)
    (zip_through (List.cons.inj e).2 fun t b m b' m' => c t b (List.mem_cons_of_mem _ m) b' (List.mem_cons_of_mem _ m'))
theorem eq_through {f : α → β} {l l' : List α} (e : l.map f = l'.map f) (c : ∀ a ∈ l, ∀ a' ∈ l', f a = f a' → a = a') : l = l' := by
  simpa using map_through (h := id) e c
theorem offList_inj {x : β} {g : β → γ} {f f' : Party G → β} (h : ∀ j, g (f j) = g (f' j) → f j = f' j) (e : offList x g f = offList x g f') :
    f = f' := by
  have one {f f' : Party G → β} (e : offList x g f = offList x g f') (j) (c : f j ≠ x) : g (f j) = g (f' j) := by
    obtain ⟨i, -, u⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem ((mem_sort _).2 (mem_filter.2 ⟨mem_univ j, c⟩)) : (j, g (f j)) ∈ offList x g f')
    obtain ⟨rfl, u⟩ := Prod.mk.inj u
    exact u.symm
  funext j
  by_cases c : f j = x
  · by_contra c'; exact c' (h j (one e.symm j fun u => c' (c.trans u.symm)).symm)
  · exact h j (one e j c)

/-- Two rows of a string of bits that ends fix the other rows. -/
theorem rows_fixed {R : ℕ → Bool} (h : Past n false R) {s s' : ℕ} (e : ∀ i, R (s + i) = R (s' + i)) (g i : ℕ) : R (s * g + i) = R (s' * g + i) := by
  wlog c : s < s' generalizing s s'
  · rcases (not_lt.1 c).eq_or_lt with rfl | c
    exacts [rfl, (this (fun i => (e i).symm) c).symm]
  have up (k i : ℕ) : R (s + i) = R (s + (i + k * (s' - s))) := by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, e]; congr 1; rw [add_mul]; omega
  have off (m : ℕ) (hm : s ≤ m) : R m = false := by
    have := up n (m - s)
    rw [Nat.add_sub_cancel' hm] at this
    exact this.trans (h _ (by have := Nat.mul_le_mul_left n (show 1 ≤ s' - s by omega); omega))
  rcases g with _ | g
  · simp
  · rw [off _ (by rw [mul_add]; omega), off _ (by rw [mul_add]; omega)]
theorem getD_past {l : List β} {x : β} (h : l.length ≤ n) : Past n x (l.getD · x) := fun _ c => List.getD_eq_default _ _ (h.trans c)
theorem short_given {l : List (Party G × List Twin)} (h : Entries l) (j : Party G) : Short (vector (given [] l j)) := by
  refine getD_past ?_
  rcases e : l.lookup j with _ | v <;> rw [given, e]
  · exact Nat.zero_le _
  · obtain ⟨a, b, u, -⟩ := List.lookup_eq_some_iff.1 e
    exact h.2 (j, v) (by simp [u])
theorem written_apart : WrittenApart := by
  rintro G _ _ ⟨B, c, t, rfl⟩ ⟨B', c', t', rfl⟩ e
  have e := code_inj (α := Val × Val × List (Party G × Val) × List (Party G × (ℕ ⊕ ℕ)) × Dig × List ℕ × Val × Val × (List ℕ × Bytes) × Bytes × Bool) e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := e
  have row {c : Cast G} {B} (t : c.Tidy B) (g) : Past (2 ^ 28) false (c.read.rows g) := fun i h =>
    getD_past t.2.2.2.2.2.2.1 _ (by omega)
  have r0 := past_ext (row t 0) (row t' 0) (tabulated_inj e7)
  have r1 := past_ext (row t 1) (row t' 1) (tabulated_inj e8)
  have same : (c.rows.getD · false) = (c'.rows.getD · false) := by simpa only [Cast.read, mul_zero, zero_add] using r0
  have rows : c.read.rows = c'.read.rows := funext₂ fun g i => by
    refine Eq.trans (rows_fixed (getD_past t.2.2.2.2.2.2.1) (s' := c'.stride) (fun i => ?_) g i) (congrFun same _)
    simpa only [Cast.read, mul_one, congrFun same (c'.stride + i)] using congrFun r1 i
  have aux (c : Cast G) : c.read.aux.map (Fin.ofNat 256) = c.aux := by simp [Cast.read, Function.comp_def]
  rw [aux, aux] at e10
  have a : c.read.aux = c'.read.aux := congrArg (List.map Fin.val) e10
  have au : c.read.audited = c'.read.audited := by rw [← sort_toFinset c.read.audited (· ≤ ·), e6, sort_toFinset]
  have s := vec_inj (x := c.read.sum) (x' := c'.read.sum) (getD_past t.1) (getD_past t'.1) e1
  have w := vec_inj (x := c.read.word) (x' := c'.read.word) (getD_past t.2.1) (getD_past t'.2.1) e2
  have l : c.read.list = c'.read.list := offList_inj (fun j => vec_inj (short_given t.2.2.1 j) (short_given t'.2.2.1 j)) e3
  have no : c.read.nonces = c'.read.nonces := offList_inj (g := id) (fun _ u => u) e4
  generalize c.read = r at *
  generalize c'.read = r' at *
  cases r; cases r'; simp_all

theorem said_inj {l s : List (Party G)} {t t' : Task G} : ∀ {y y' : Response G}, Said t y → Said t' y' → said l s y = said l s y' →
    cutSaid l s y = cutSaid l s y' := by
  rintro (_ | b | j | ⟨k, d⟩) (_ | b' | j' | ⟨k', d'⟩) h h' e <;> try (cases MoulinHelped.Counted.Witness.tag e; done)
  · rfl
  · have e := code_inj (α := Val × Val × List (Val × Val × Val) × List (Option Pair) × Val) (pair.inj e).2
    simp only [Prod.mk.injEq, List.map_inj_left] at e
    obtain ⟨-, ⟨h1, h2, h3, h4⟩, h5, -⟩ := h
    obtain ⟨-, ⟨h1', h2', h3', h4'⟩, h5', -⟩ := h'
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    simp only [cutSaid, vec_inj h1 h1' e1, vec_inj h2 h2' e2, vec_inj h3 h3' e5, first_inj h4 h4' e4,
      only_congr fun j m => vec_inj (h5 j).1 (h5' j).1 (e3 j m).1]
    congr 2; funext k
    exact only_congr fun j m => vec_inj ((h5 j).2 k) ((h5' j).2 k) (by cases k; exacts [(e3 j m).2.1, (e3 j m).2.2])
  · cases code_inj (α := Party G) (pair.inj e).2; rfl
  · exact False.elim h
theorem aborted_inj {l s : List (Party G)} : ∀ {y y' : Response G}, Aborted y → Aborted y' → said l s y = said l s y' → cutSaid l s y = cutSaid l s y' := by
  rintro (_ | b | j | ⟨k, d⟩) (_ | b' | j' | ⟨k', d'⟩) h h' e <;> try first | exact False.elim h | (cases MoulinHelped.Counted.Witness.tag e; done)
  · rfl
  · have e := Prod.mk.inj (code_inj (α := List Val × List Pair) (pair.inj e).2)
    rw [cutSaid, cutSaid, first_inj h h' e.2, only_congr fun j m => strands_inj (List.map_inj_left.1 e.1 j m)]
theorem summed_inj {y y' : Response G} (h : Summed y) (h' : Summed y') (e : said [] [] y = said [] [] y') : y = y' := by
  rcases h with rfl | ⟨v, h, rfl⟩ <;> rcases h' with rfl | ⟨v', h', rfl⟩ <;> try first | rfl | (cases MoulinHelped.Counted.Witness.tag e; done)
  rw [vec_inj h h' (Prod.mk.inj (code_inj (α := Val × Val × List (Val × Val × Val) × List (Option Pair) × Val) (pair.inj e).2)).1]
theorem told_inj : ∀ {d d' : Transcript G}, Told d → Told d' → told d = told d' → d = d'
  | ⟨_, _⟩, ⟨_, _⟩, h, h', e => by
    have e := Prod.mk.inj (code_inj (α := Task G × List Val) e)
    exact congrArg₂ Transcript.mk e.1 (eq_through e.2 fun r m r' m' => written_apart G r r' (h r m) (h' r' m'))
theorem tagged_inj {τ τ' : Tag G} (h : Tagged τ) (h' : Tagged τ') (e : tagged τ = tagged τ') : cutTag τ = cutTag τ' := by
  obtain ⟨j, d, v⟩ := τ
  obtain ⟨j', d', v'⟩ := τ'
  have e := code_inj (α := Party G × Val × List Val) e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e2, e3⟩ := e
  obtain rfl : d = d' := told_inj h.1 h'.1 e2
  rw [cutTag, cutTag, only_congr fun i m => vec_inj (h.2.1 i) (h'.2.1 i) (List.map_inj_left.1 e3 i m)]
theorem tags_inj {l l' : List (Tag G)} (h : ∀ τ ∈ l, Tagged τ) (h' : ∀ τ ∈ l', Tagged τ) (e : l.map tagged = l'.map tagged) :
    l.map cutTag = l'.map cutTag := map_through e fun τ m τ' m' => tagged_inj (h τ m) (h' τ' m')
theorem stepped_inj : ∀ {s s' : Step}, Stepped s → Stepped s' → stepped s = stepped s' → cutStep s = cutStep s' := by
  rintro (_ | _ | ⟨A, v⟩ | c | v | v | ⟨k, no, x, s⟩) (_ | _ | ⟨A', v'⟩ | c' | v' | v' | ⟨k', no', x', s'⟩) h h' e <;> try first | rfl | (cases MoulinHelped.Counted.Witness.tag e; done)
  · have e := Prod.mk.inj (code_inj (α := Mat × List (Vec 6 Fq)) (pair.inj e).2)
    exact congrArg₂ Step.w e.1 (first_inj h h' e.2)
  · exact congrArg Step.testValue (first_inj h h' (code_inj (α := List (Option Shared.Gauss.Chal)) (pair.inj e).2))
  · exact congrArg Step.accept (first_inj h h' (code_inj (α := List (Option Moulin.Fp)) (pair.inj e).2))
  · exact congrArg Step.release (first_inj h h' (code_inj (α := List (Option Moulin.Fp)) (pair.inj e).2))
  · have short (v : Vals) : Short (MoulinMajority.cut (16, 32) v) := fun _ _ => Prod.ext (if_neg (by omega)) (if_neg (by omega))
    have e := code_inj (α := ℕ × ℕ × Val) (pair.inj e).2
    simp only [Prod.mk.injEq] at e
    rw [cutStep, cutStep, e.1, e.2.1, vec_inj (short s) (short s') e.2.2]
theorem fallen_inj {l : List (Task G)} {y y' : Shown G} (h : Fallen y) (h' : Fallen y') (e : fallen l y = fallen l y') :
    cutShown l y = cutShown l y' := by
  have e := code_inj (α := List ((Task G × List (Option (ℕ ⊕ ℕ)) × Dig) × List Val) × List (List (Option Val × Val × Val) × List Pair) ×
    List (ℕ × List Val) × List (KeyInfo × Val) × List (Val × List (Val × Val)) × List (Val × Val)) e
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  simp only [cutShown, Shown.mk.injEq]
  refine ⟨map_through e1 ?_, zip_through e2 ?_, eq_through e3 ?_, eq_through e4 ?_, map_through e5 ?_, eq_through e6 ?_⟩
  · rintro ⟨⟨t, no, sid⟩, v⟩ m ⟨⟨t', no', sid'⟩, v'⟩ m' u
    simp only [Prod.mk.injEq] at u
    obtain ⟨⟨rfl, u1, rfl⟩, u2⟩ := u
    obtain rfl : no = no' := funext fun j => (Classical.em (j ∈ participants t)).elim (List.map_inj_left.1 u1 j) fun c => (h.1 _ m j c).trans (h'.1 _ m' j c).symm
    rw [only_congr fun j c => strands_inj (List.map_inj_left.1 u2 j c)]
  · rintro t ⟨⟨k, v, s⟩, d⟩ m ⟨⟨k', v', s'⟩, d'⟩ m' u
    obtain ⟨h1, rfl, h2⟩ := h.2.1 _ m
    obtain ⟨h1', rfl, h2'⟩ := h'.2.1 _ m'
    simp only [Prod.mk.injEq, List.map_inj_left, Private.mk.injEq, and_true] at u ⊢
    refine ⟨⟨only_congr fun j c => Option.map_injective strands_inj (u.1 j c).1, funext fun b => only_congr fun j c => ?_⟩, first_inj h2 h2' u.2⟩
    exact vec_inj (h1 b j) (h1' b j) (by cases b; exacts [(u.1 j c).2.1, (u.1 j c).2.2])
  · rintro ⟨no, o⟩ m ⟨no', o'⟩ m' u
    obtain ⟨rfl, u⟩ := Prod.mk.inj u
    refine congrArg _ (funext fun x => (Classical.em (x ∈ outputs)).elim (fun c => ?_) fun c => ((h.2.2.1 _ m x).2 c).trans ((h'.2.2.1 _ m' x).2 c).symm)
    exact vec_inj (h.2.2.1 _ m x).1 (h'.2.2.1 _ m' x).1 (List.map_inj_left.1 u x c)
  · rintro ⟨k, v⟩ m ⟨k', v'⟩ m' u
    obtain ⟨rfl, u⟩ := Prod.mk.inj u
    exact congrArg _ (vec_inj (h.2.2.2.1 _ m) (h'.2.2.2.1 _ m') u)
  · rintro ⟨d, v⟩ m ⟨d', v'⟩ m' u
    obtain ⟨u1, u⟩ := Prod.mk.inj u
    obtain rfl : d = d' := told_inj (h.2.2.2.2.1 _ m) (h'.2.2.2.2.1 _ m') u1
    refine congrArg _ (only_congr fun j c => ?_)
    obtain ⟨a, b⟩ := Prod.mk.inj (List.map_inj_left.1 u j c)
    rw [stream_inj a, stream_inj b]
  · rintro ⟨d, v⟩ m ⟨d', v'⟩ m' u
    obtain ⟨u1, u⟩ := Prod.mk.inj u
    exact Prod.ext (told_inj (h.2.2.2.2.2 _ m).1 (h'.2.2.2.2.2 _ m').1 u1) (vec_inj (h.2.2.2.2.2 _ m).2 (h'.2.2.2.2.2 _ m').2 u)
theorem said_of {α : Type} {o : Option α} {f : α → Task G} {y : Response G} (h : o.elim (y = .quiet) fun a => Said (f a) y) : ∃ t, Said t y := by
  cases o with
  | none => exact ⟨.keygen 0, (show y = .quiet from h) ▸ trivial⟩
  | some a => exact ⟨_, h⟩
theorem aborted_of {α : Type} {o : Option α} {y : Response G} (h : o.elim (y = .quiet) fun _ => Aborted y) : Aborted y := by
  cases o
  exacts [(show y = .quiet from h) ▸ trivial, h]
theorem reads : Reads := by
  intro G b z z' x y y' h h' e
  cases x with
  | h | a => exact e
  | tie _ _ i => exact congrArg (Pi.single i) e
  | start => exact said_inj h h' e
  | abort => exact aborted_inj (aborted_of h) (aborted_of h') e
  | reply | next | sign => exact (said_of h).elim fun _ u => (said_of h').elim fun _ u' => said_inj u u' e
  | fastSign | fastNext => exact summed_inj h h' e
  | peek => exact stepped_inj h h' e
  | look =>
    have e := Prod.mk.inj (code_inj (α := List Val × ℕ) e)
    exact Prod.ext (tags_inj h h' e.1) e.2
  | watch c =>
    have e := code_inj (α := List Val × ℕ × Option Val × List (Party G × KeyInfo)) e
    simp only [Prod.mk.injEq] at e
    refine Prod.ext (tags_inj h.1 h'.1 e.1) (Prod.ext (List.ext_getElem (by simpa [Front.cut] using e.2.1) fun i u u' => ?_) e.2.2.2)
    simp only [Front.cut, List.length_mapIdx, List.getElem_mapIdx] at u u' ⊢
    split_ifs with v
    · subst v
      refine stepped_inj (h.2 _ (List.getElem_mem u)) (h'.2 _ (List.getElem_mem u')) ?_
      simpa only [List.getElem?_eq_getElem u, List.getElem?_eq_getElem u', Option.map_some, Option.some.injEq] using e.2.2.1
    · rfl
  | fall j =>
    have e := code_inj (α := Option Val) e
    rcases y with _ | u <;> rcases y' with _ | u'
    exacts [rfl, (Option.some_ne_none _ e.symm).elim, (Option.some_ne_none _ e).elim,
      congrArg some (fallen_inj (h _ rfl) (h' _ rfl) (Option.some.inj e))]

theorem item_code [Data β] : ∀ (l : List β) (i : ℕ) (h : i < l.length), item (code l) i = code l[i]
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => item_code l i (Nat.lt_of_succ_lt_succ h)
theorem item_mem [Data β] {l : List β} {a : β} (h : a ∈ l) : ∃ i, item (code l) i = code a := by
  obtain ⟨i, u, rfl⟩ := List.getElem_of_mem h; exact ⟨i, item_code l i u⟩
theorem lays_of {v : Val} {x : Vals} (e : v = vec x) : Lays v x := fun _ h => e ▸ tabulated_get x h
theorem mem_outputs (o : Output) (h : ∀ τ, o ∈ [.nonce τ, .cross τ, .noise τ] → τ < 32) : o ∈ outputs := by
  unfold outputs first
  cases o <;> simp at h ⊢ <;> exact h
theorem code_val (v : Val) : code v = v := rfl
theorem fst_code [Data α] (v : Val) (a : α) : (code (v, a)).fst = v := rfl
theorem snd_code [Data α] (a : α) (v : Val) : (code (a, v)).snd = v := rfl
theorem shows_shares : ShowsShares := by
  refine ⟨mem_outputs, fun G z j b may => ⟨_, congrArg pure (if_pos may), fun key x m => ?_, fun a m e => ?_⟩⟩
  · obtain ⟨i, u⟩ := item_mem (β := KeyInfo × Val) (l := (z.history j).stored.map fun x => (x.1, vec x.2)) (a := (key, vec x))
      (List.mem_map.2 ⟨(key, x), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m, decide_eq_true rfl⟩, rfl⟩, rfl⟩)
    exact ⟨i, congrArg Val.fst u, lays_of ((congrArg Val.snd u).trans (snd_code ..))⟩
  · obtain ⟨i, u⟩ := item_mem (β := ℕ × List Val) (l := (z.history j).online.map fun x => (x.1, outputs.map fun o => vec (x.2 o)))
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true e⟩)))
    exact ⟨i, congrArg Val.fst u, fun k => lays_of ((congrArg (item ·.snd k) u).trans
      ((item_code (outputs.map fun o => vec (a.own.2 o)) k (by simp)).trans ((code_val _).trans (List.getElem_map _))))⟩
theorem streams_of {v : Val} {x : Fin (2 ^ 21) → Twin} (e : v = tabulated (2 ^ 21) (nth x)) : Streams v x := fun n =>
  e ▸ (tabulated_get _ n.2).trans (congrArg code (dif_pos n.2))
theorem shows_pads : ShowsPads := by
  refine fun G z j b may => ⟨_, congrArg pure (if_pos may), fun d π m e => ?_, fun d x m => ?_⟩
  · obtain ⟨i, u⟩ := item_mem (β := Val × List (Val × Val)) (l := (z.history j).pads.map fun x => (told x.1, (x.1.task.signers.sort (· ≤ ·)).map fun j =>
      (tabulated (2 ^ 21) (nth ((x.2 j).1 .online)), tabulated (2 ^ 21) (nth ((x.2 j).2 .online)))))
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.2 ⟨m, decide_eq_true e⟩)))
    refine ⟨i, congrArg Val.fst u, fun k => ?_⟩
    have v := (congrArg (item ·.snd k) u).trans ((item_code ((d.task.signers.sort (· ≤ ·)).map fun i =>
      (tabulated (2 ^ 21) (nth (π j i .online)), tabulated (2 ^ 21) (nth (π i j .online)))) k (by simpa using k.2)).trans (congrArg code (List.getElem_map _)))
    exact ⟨streams_of ((congrArg Val.fst v).trans (fst_code ..)), streams_of ((congrArg Val.snd v).trans (snd_code ..))⟩
  · obtain ⟨i, u⟩ := item_mem (β := Val × Val) (l := (z.history j).formed.map fun x => (told x.1, vec x.2)) (a := (told d, vec x))
      (List.mem_map.2 ⟨(d, x), List.mem_map.2 ⟨_, List.mem_filter.2 ⟨m, decide_eq_true rfl⟩, rfl⟩, rfl⟩)
    exact ⟨i, congrArg Val.fst u, lays_of ((congrArg Val.snd u).trans (snd_code ..))⟩
theorem pad_reads : PadReads := by
  intro _ G π π' a f x s j e
  have : padAmong π (a.transcript.task.signers \ G.corrupt) a.party = padAmong π' (a.transcript.task.signers \ G.corrupt) a.party :=
    if_congr .rfl (sum_congr rfl fun i hi => by have := e i (erase_subset_erase _ sdiff_subset hi); simp only [j] at this; simp only [this.1, this.2]) rfl
  simp only [State.roundOn, this]
theorem tabulated_single (n : ℕ) : tabulated n (Pi.single n 1 : Vals) = tabulated n (0 : Vals) := by
  unfold tabulated
  exact List.foldl_ext _ _ _ fun t i hi => by rw [Pi.single_eq_of_ne (List.mem_range.1 hi).ne]; rfl
theorem tail_lost : TailLost := fun G => ⟨{ sum := Pi.single (2 ^ 22) 1 }, {},
  fun u => one_ne_zero ((Pi.single_eq_same ..).symm.trans (congrFun (congrArg Broadcast.sum u) (2 ^ 22))), by unfold written vec; rw [tabulated_single]⟩
end MoulinHelped.Adaptive.Counted.Witness
