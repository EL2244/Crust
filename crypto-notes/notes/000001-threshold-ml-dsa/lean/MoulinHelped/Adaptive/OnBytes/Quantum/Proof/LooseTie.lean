import MoulinHelped.Adaptive.OnBytes.Quantum.Proof.LooseLate
/-! # The table game on places in use against the ideal ring, on untangled coins -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Superposed.Loose
open Classical Common Function Shared.Games Moulin.Proof Common.Hop
open _root_.Adaptive.Tables (Box)
open _root_.Adaptive.Tables.Box (pickOne)
open MoulinHelped.Adaptive.OnBytes.Linking (RingCaller RingFair)
open Common.Hop.Key (lv lv_ret lv_draw lv_now lv_coin lv_cell lv_le_one avg_cell avg_redraw avg_comm avg_mono avg_add lazy_end)
open Common.Hop.Moment (upd_ne upd_self)
open scoped ENNReal
variable {G : Setup} {k : Kit G}

abbrev Entry (k : Kit G) := (Fin 1 → Spot k ⊕ MoulinMajority.Coins) × (Bytes × Option Bytes)
def opn (k : Kit G) (key y : Bytes) : Entry k := if key.length = 32 then (fun _ => .inr (key.getD · 0), y, none) else (fun _ => .inr 0, y, some key)
def ren (made : List (Spot k)) : PairPoint → Option (Entry k)
  | (.inl key, y) => some (opn k key y) | (.inr n, y) => made[n]?.map fun e => (fun _ => .inl e, y, none)
theorem ofFn_getD {key : Bytes} (h : key.length = 32) : List.ofFn (fun i : Fin 32 => key.getD i 0) = key := by
  refine List.ext_getElem (by simp [h]) fun i a b => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]; rfl
theorem getD_ofFn (v : MoulinMajority.Coins) : (fun i : Fin 32 => (List.ofFn v).getD i 0) = v := by
  funext i; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), List.getElem_ofFn]; rfl
theorem opn_inj {key y key' y' : Bytes} (h : opn k key y = opn k key' y') : key = key' ∧ y = y' := by
  unfold opn at h
  split_ifs at h with a b b <;> simp only [Prod.mk.injEq, Option.some.injEq, reduceCtorEq, and_false] at h
  · exact ⟨by rw [← ofFn_getD a, ← ofFn_getD b, Sum.inr.inj (congrFun h.1 0)], h.2.1⟩
  · exact ⟨h.2.2, h.2.1⟩
theorem opn_ne (key y : Bytes) (e : Spot k) (x) : opn k key y ≠ (fun _ => .inl e, x) := fun h => by
  unfold opn at h; split_ifs at h <;> cases congrFun (congrArg Prod.fst h) 0
theorem ren_inj {made : List (Spot k)} (nd : made.Nodup) {x x' w} (h : ren made x = some w) (h' : ren made x' = some w) : x = x' := by
  obtain ⟨key | n, y⟩ := x <;> obtain ⟨key' | n', y'⟩ := x' <;> simp only [ren, Option.some.injEq, Option.map_eq_some_iff] at h h'
  · obtain ⟨rfl, rfl⟩ := opn_inj (h.trans h'.symm); rfl
  · obtain ⟨e, -, rfl⟩ := h'; exact (opn_ne _ _ _ _ h).elim
  · obtain ⟨e, -, rfl⟩ := h; exact (opn_ne _ _ _ _ h').elim
  · obtain ⟨e, he, rfl⟩ := h; obtain ⟨e', he', u⟩ := h'
    obtain rfl : e' = e := Sum.inl.inj (congrFun (congrArg Prod.fst u) 0)
    obtain rfl : y' = y := congrArg (·.2.1) u
    obtain ⟨a, ha⟩ := List.getElem?_eq_some_iff.1 he; obtain ⟨b, hb⟩ := List.getElem?_eq_some_iff.1 he'
    rw [(nd.getElem_inj_iff).1 (ha.trans hb.symm)]
structure Tie (made : List (Spot k)) (T : Tab fun _ : Entry k => Stream) (T' : Tab fun _ : PairPoint => Stream) : Prop where
  same : ∀ x w, ren made x = some w → T' x = T w
  ring : ∀ n y, made.length ≤ n → T' (.inr n, y) = none
  table : ∀ e ∉ made, ∀ x, T (fun _ => .inl e, x) = none
theorem Tie.read {made : List (Spot k)} (nd : made.Nodup) {T T'} (t : Tie made T T') {x w} (h : ren made x = some w)
    {F : Stream → Tab (fun _ : Entry k => Stream) → ℝ≥0∞} {F' : Stream → Tab (fun _ : PairPoint => Stream) → ℝ≥0∞}
    (ih : ∀ u T T', Tie made T T' → F u T ≤ F' u T') : Key.cell flat w T F ≤ Key.cell flat x T' F' := by
  unfold Key.cell; rw [t.same x w h]
  cases T w with
  | some v => exact ih v T T' t
  | none =>
    refine avg_mono _ fun v => ih v _ _ ⟨fun x' w' h' => ?_, fun n y l => ?_, fun e m z => ?_⟩
    · by_cases c : x' = x
      · subst c; obtain rfl : w' = w := Option.some.inj (h'.symm.trans h); exact (upd_self (A := fun _ => Option Stream)).trans (upd_self (A := fun _ => Option Stream)).symm
      · have ne : w' ≠ w := fun u => c (ren_inj nd (u ▸ h') h)
        rw [upd_ne c, upd_ne ne]; exact t.same x' w' h'
    · refine (upd_ne fun u => ?_).trans (t.ring n y l)
      subst u; simp [ren, List.getElem?_eq_none l] at h
    · refine (upd_ne fun u => ?_).trans (t.table e m z)
      subst u
      obtain ⟨key | n, y⟩ := x <;> simp only [ren, Option.some.injEq, Option.map_eq_some_iff] at h
      · exact opn_ne _ _ _ _ h
      · obtain ⟨e', he, u⟩ := h
        obtain rfl : e' = e := Sum.inl.inj (congrFun (congrArg Prod.fst u) 0)
        exact m (List.mem_of_getElem? he)
theorem Tie.grow {made : List (Spot k)} {T T'} (t : Tie made T T') {e : Spot k} (m : e ∉ made) : Tie (made ++ [e]) T T' := by
  refine ⟨fun x w h => ?_, fun n y l => t.ring n y (by simp at l; omega), fun e' u => t.table e' fun v => u (by simp [v])⟩
  obtain ⟨key | n, y⟩ := x
  · exact t.same _ w h
  · rcases lt_or_ge n made.length with l | l
    · exact t.same _ w (by simpa only [ren, List.getElem?_append_left l] using h)
    · obtain ⟨e', he, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [List.getElem?_append_right l] at he
      obtain rfl : e' = e := by simpa using List.mem_of_getElem? he
      rw [t.ring n y l, t.table _ m]

variable (sd : Party G → Dig) (z : Spot k → MoulinMajority.Coins)
abbrev dealt : (box k).State := (box k).deal (fun b => (k.K.gen (sd b)).1) (sd, z)
def Down (d : List (Party G)) (e : Spot k) : Prop := e.1.1.1 ∈ d ∨ e.1.1.2 ∈ d
structure Rel (l : List (Bytes × ℕ)) (σ : Eager k) (s : Ring G) : Prop where
  pub : σ.1.pub = (dealt sd z).pub
  st : σ.2 = { dealt sd z with seen := σ.2.seen }
  seeds : s.seeds = sd
  made : s.made = σ.1.made.map fun e => cap sd e (z e)
  down : s.down = σ.1.down
  used : σ.1.made.Nodup ∧ ∀ e ∈ σ.1.made, Used s e
  shown : ∀ n, n ∈ s.shown ↔ ∃ e, σ.1.made[n]? = some e ∧ Down σ.1.down e
  seen : (∀ e ∈ σ.2.seen, Down σ.1.down e) ∧ ∀ e ∈ σ.1.made, Down σ.1.down e → e ∈ σ.2.seen
  got : ∀ c ∈ l, ∃ e, σ.1.made[c.2]? = some e ∧ (dealt sd z).pub.2 e = c.1
abbrev inUse (b : Book k) (e : Spot k) : Prop := true → e ∈ b.made
theorem pick_eq {E : Type} {P : E → Prop} {e : E} (h : P e) (u : ∀ e', P e' → e' = e) : pickOne P = some e := by
  have x : ∃ e, P e := ⟨e, h⟩
  rw [pickOne, dif_pos x, u _ x.choose_spec]
theorem pick_none {E : Type} {P : E → Prop} (h : ∀ e, ¬ P e) : pickOne P = none := dif_neg fun ⟨e, u⟩ => h e u
variable {sd z} {l : List (Bytes × ℕ)} {σ : Eager k} {s : Ring G} (R : Rel sd z l σ s) (un : ¬ (dealt sd z).Tangled)
include un in
theorem key_inj {e e' : Spot k} (h : (dealt sd z).key e' = (dealt sd z).key e) : e' = e := by_contra fun c => un (.inl ⟨e, e', c, h⟩)
include un in
theorem ct_inj {e e' : Spot k} (h : (dealt sd z).pub.2 e' = (dealt sd z).pub.2 e) : e' = e := (not_not.1 fun c => un (.inr c)) e' e h
include R
theorem Rel.at {n : ℕ} {c : Capsule G} : s.made[n]? = some c ↔ ∃ e, σ.1.made[n]? = some e ∧ cap sd e (z e) = c := by
  rw [R.made, List.getElem?_map, Option.map_eq_some_iff]
theorem Rel.whole {e : Spot k} (m : e ∈ σ.1.made) : e ∈ ((pairCells k).whole σ.2).seen ↔ Down σ.1.down e :=
  ⟨fun ⟨e', u, v⟩ => by have := R.seen.1 e' u; unfold Down at *; rwa [← show e'.1 = e.1 from v], fun u => ⟨e, R.seen.2 e m u, rfl⟩⟩
theorem Rel.finds {key y : Bytes} {n : ℕ} (h : s.shown.find? (fun n => true ∧ ∃ c ∈ s.made[n]?, c.key = key ∧ c.ct ∈ tails y) = some n) :
    ∃ e, σ.1.made[n]? = some e ∧ Down σ.1.down e ∧ List.ofFn ((dealt sd z).key e) = key ∧ (dealt sd z).pub.2 e ∈ tails y := by
  obtain ⟨e, he, d⟩ := (R.shown n).1 (List.mem_of_find?_eq_some h)
  have p := List.find?_some h
  simp only [true_and, decide_eq_true_eq] at p
  obtain ⟨c, hc, a, b⟩ := p
  obtain ⟨e', he', rfl⟩ := R.at.1 hc
  obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
  exact ⟨e', he, d, a, b⟩
theorem Rel.misses {key y : Bytes} (h : s.shown.find? (fun n => true ∧ ∃ c ∈ s.made[n]?, c.key = key ∧ c.ct ∈ tails y) = none) {e : Spot k}
    (m : e ∈ σ.1.made) (d : Down σ.1.down e) (a : List.ofFn ((dealt sd z).key e) = key) (b : (dealt sd z).pub.2 e ∈ tails y) : False := by
  obtain ⟨n, hn⟩ := List.getElem?_of_mem m
  have := List.find?_eq_none.1 h n ((R.shown n).2 ⟨e, hn, d⟩)
  simp only [true_and, decide_eq_true_eq] at this
  exact this ⟨_, R.at.2 ⟨e, hn, rfl⟩, a, b⟩
include un
theorem Rel.point (key y : Bytes) : ren σ.1.made (s.point true key y) = some (tablePoint inUse σ (inOpen key y)) := by
  have pub : σ.2.pub = (dealt sd z).pub := by rw [R.st]
  have ky : σ.2.key = (dealt sd z).key := by rw [R.st]
  unfold Ring.point tablePoint inOpen Box.State.entry
  cases h : s.shown.find? (fun n => true ∧ ∃ c ∈ s.made[n]?, c.key = key ∧ c.ct ∈ tails y) with
  | some n =>
    obtain ⟨e, he, d, a, b⟩ := R.finds h
    have len : key.length = 32 := by rw [← a, List.length_ofFn]
    have a' : (dealt sd z).key e = fun i : Fin 32 => key.getD i 0 := by rw [← a, getD_ofFn]
    have m := List.mem_of_getElem? he
    simp only [Option.map_some, Option.getD_some, ren, he, if_pos len, Option.some.injEq, Prod.mk.injEq, and_true]
    funext j
    simp only [Box.State.symbol]
    rw [pick_eq (e := e) ⟨⟨(R.whole m).2 d, fun _ => m⟩, ⟨trivial, pub ▸ b⟩, ky ▸ a'⟩ fun e' u => key_inj un ((ky ▸ u.2.2).trans a'.symm)]; rfl
  | none =>
    simp only [Option.map_none, Option.getD_none, ren, opn, Option.some.injEq]
    split_ifs with len <;> refine Prod.ext (funext fun j => ?_) rfl <;> simp only [Box.State.symbol]
    · rw [pick_none fun e u => R.misses h (u.1.2 rfl) ((R.whole (u.1.2 rfl)).1 u.1.1) (by rw [← ky, u.2.2, ofFn_getD len]) (pub ▸ u.2.1.2)]; rfl
    · rw [pick_none fun e u => by cases u.2.1.1]; rfl
theorem Rel.under {n : ℕ} {e : Spot k} (he : σ.1.made[n]? = some e) {y : Bytes} (b : (dealt sd z).pub.2 e ∈ tails y) :
    ren σ.1.made (s.under true n y) = some (fun _ => .inl e, y, none) := by
  unfold Ring.under
  split_ifs with c
  · simp only [ren, he, Option.map_some]
  · obtain ⟨e', he', d⟩ := (R.shown n).1 (by simpa using c)
    obtain rfl : e' = e := Option.some.inj (he'.symm.trans he)
    rw [R.at.2 ⟨e', he, rfl⟩]
    unfold Ring.point
    cases h : s.shown.find? (fun n => true ∧ ∃ c ∈ s.made[n]?, c.key = (some (cap sd e' (z e'))).elim [] (·.key) ∧ c.ct ∈ tails y) with
    | some n' =>
      obtain ⟨e₂, h₂, -, a, -⟩ := R.finds h
      obtain rfl : e₂ = e' := key_inj un (List.ofFn_injective a)
      simp only [Option.map_some, Option.getD_some, ren, h₂]
    | none => exact (R.misses h (List.mem_of_getElem? he) d rfl b).elim
end MoulinHelped.Adaptive.OnBytes.Superposed.Loose
