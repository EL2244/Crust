import MoulinMajority.Sealed.Adaptive.Keys.Proof.CoreMoves
import MoulinMajority.Sealed.Adaptive.Proof.CoreFallAmong
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.Keys.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {g : Fix G} {s s' : Mid G} {c c' : Chest G} {K : Lens G} {w : Both W} {m : ℕ} {i j : Party G} {κ : Ring G} {o : Option (Handle G)}
theorem opened_iff {F : List (Party G)} {a b : Party G} : Opened F (pairOf a b) ↔ a ∈ F ∨ b ∈ F := by
  unfold Opened pairOf; rcases le_total a b with u | u <;> simp [u, or_comm]
theorem pair_comm (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]

/-! ## The value under a name in use -/
/-- The private value under the name o. -/
def ownAt (g : Fix G) (c : Chest G) (o : Option (Handle G)) : (u : Keyed G) → u.Ans
  | .run rid p => if c.names.lookup (rid, p) = some o then cellAt g (.key rid p) else extraAt g (.run o rid p)
  | .echo a b v e => extraAt g (.echo o a b v e) | .mark l a b v => extraAt g (.mark o l a b v)
/-- The value under the key y, as calls meet it. -/
def keyedAt (g : Fix G) (c : Chest G) (y : Dig) (u : Keyed G) : u.Ans :=
  if u.pair.1 ≤ u.pair.2 ∧ Opened c.vault.fallen u.pair ∧ y = c.vault.keys.1 u.pair then ownAt g c none u
  else (c.opened.find? fun z => z.1.1 = u.pair ∧ z.2 = y).elim (base g (.keyed y u)) fun z => ownAt g c (some z.1.2) u
/-- The record of a name. -/
def entry (c : Chest G) (i j : Party G) (o : Option (Handle G)) : Option (Named G) := o.bind fun h => c.named.find? fun z => (z.i, z.j, z.h) = (i, j, h)
def valAt (g : Fix G) (c : Chest G) (i j : Party G) (o : Option (Handle G)) (u : Keyed G) : u.Ans :=
  (entry c i j o).elim (ownAt g c o u) fun z => if z.hidden then ownAt g c o u else keyedAt g c (g.value z) u
theorem Entered.found (e : Entered c i j o) : c.found W i j o = entry c i j o := by
  cases o with
  | none => rfl
  | some h => rw [Chest.found, Chest.enter_known W c (e h rfl)]; rfl
theorem entered_none : Entered c i j none := nofun
theorem entered_enter (c : Chest G) (i j o) : Entered (c.enter W i j o) i j o := fun h e => by cases e; exact c.enter_has W i j h
theorem eval_own (c : Chest G) (o u) : eval g (c.own look peek true o u) = ownAt g c o u := by
  cases u with
  | run rid p => simp only [Chest.own, ownAt, true_and]; split <;> rfl
  | _ => rfl
theorem eval_keyed (c : Chest G) {rest : (x : Point G) → Low G x.Ans} (y u) (h : eval g (rest (.keyed y u)) = base g (.keyed y u)) :
    eval g (c.ask look peek true rest (.keyed y u)) = keyedAt g c y u := by
  unfold Chest.ask Vault.ask keyedAt; dsimp only; split
  · cases u
    exacts [eval_own c none (.run ..), rfl, rfl]
  · cases c.opened.find? _
    exacts [h, eval_own ..]
theorem using_eq (e : Entered s.toChest i j o) (u) : s.usingAt W g true i j o u = valAt g s.toChest i j o u := by
  rw [Mid.usingAt, Mid.using, Chest.under_eq, e.found, valAt]
  cases entry s.toChest i j o with
  | none => exact eval_own ..
  | some z =>
    dsimp only [Option.elim]; split
    · exact eval_own ..
    · rw [eval_bind, eval_value]; exact eval_keyed _ _ _ rfl
theorem exists_fits (W : Gear G) (g : Fix G) (s : Mid G) : ∃ K, Fits W g s K :=
  ⟨⟨fun i j o u => s.usingAt W g true i j o u, fun i j o rid => if s.toChest.Noted i j o rid then
      if s.truth.lookup (rid, pairOf i j) = some o then (extraAt g (.flow rid i j), extraAt g (.flow rid j i))
      else (extraAt g (.flow rid i j) + extraAt g (.off o rid i j), extraAt g (.flow rid j i) + extraAt g (.off o rid j i))
    else let y := s.usingAt W g true i j o (.run rid (pairOf i j)); (streamAt g s.toChest y i j, streamAt g s.toChest y j i),
    fun rid a b => if Marked s.toChest rid (pairOf a b) then extraAt g (.flow rid a b) else 0⟩,
    fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ n t => (if_pos n).trans (if_pos t), fun _ _ _ _ n t => (if_pos n).trans (if_neg t),
    fun _ _ _ _ _ _ n => if_neg n, fun _ _ _ n => if_pos n, fun _ _ _ _ n => if_neg n⟩
theorem Fits.mark (h : Fits W g s K) (e : Entered s.toChest i j (κ j)) (l out v) : s.markAt W g i κ l j out v = mark g K i κ l j out v := by
  cases out
  exacts [(h.tag i j (κ j) (.mark l j i v) e (pair_comm ..) nofun).symm, (h.tag i j (κ j) (.mark l i j v) e rfl nofun).symm]
theorem Fits.echo (h : Fits W g s K) (e : Entered s.toChest i j (κ j)) (out v x) : s.echoAt W g i κ j out v x = echo g K i κ j out v x := by
  cases out
  exacts [(h.tag i j (κ j) (.echo j i v x) e (pair_comm ..) nofun).symm, (h.tag i j (κ j) (.echo i j v x) e rfl nofun).symm]
/-- In the state s, party i reads under the names κ the tags that the lens shows. -/
def Sees (W : Gear G) (g : Fix G) (s : Mid G) (K : Lens G) (i : Party G) (κ : Ring G) : Prop :=
  (∀ l j out v, s.markAt W g i κ l j out v = mark g K i κ l j out v) ∧ ∀ j out v x, s.echoAt W g i κ j out v x = echo g K i κ j out v x
theorem Fits.sees (h : Fits W g s K) (e : ∀ j, Entered s.toChest i j (κ j)) : Sees W g s K i κ := ⟨fun _ j _ _ => h.mark (e j) .., fun j _ _ _ => h.echo (e j) ..⟩
theorem Sees.congr (h : Sees W g s K i κ) (e : s'.toChest = s.toChest) : Sees W g s' K i κ := by
  unfold Sees Mid.markAt Mid.echoAt Mid.mark Mid.echo Mid.using at h ⊢; rw [e]; exact h
theorem Fits.val (h : Fits W g s K) (e : Entered s.toChest i j o) {u : Keyed G} (p : u.pair = pairOf i j)
    (r : ∀ rid p, u = .run rid p → (s.names.lookup (rid, p)).isSome ∨ Opened s.vault.fallen p) : K.tag i j o u = valAt g s.toChest i j o u :=
  (h.tag i j o u e p r).trans (using_eq e u)

/-! ## Growth of the chest -/
/-- What the later chest c' keeps of the chest c. -/
structure Grows (c c' : Chest G) : Prop where
  (keys : c'.vault.keys = c.vault.keys) (fallen : c.vault.fallen ⊆ c'.vault.fallen) (named : c.named <+: c'.named)
  opened : ∃ n, c'.opened = c.opened ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen y.1.1
  flows : ∃ n, c'.flows = c.flows ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen (pairOf y.1.2.1 y.1.2.2)
  names : ∃ n, c'.names = c.names ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen y.1.2
  truth : ∀ k h, c.truth.lookup k = some h → c'.truth.lookup k = some h
  (offs : c.offs ⊆ c'.offs) (apart : ∀ rid p h, (rid, p, h) ∈ c.offs → c.truth.lookup (rid, p) ≠ some h → c'.truth.lookup (rid, p) ≠ some h)
  shut : ∀ rid p, Opened c.vault.fallen p → c'.truth.lookup (rid, p) = c.truth.lookup (rid, p) ∧ ∀ h, (rid, p, h) ∈ c'.offs → (rid, p, h) ∈ c.offs
theorem Grows.same (e₁ : c'.vault.keys = c.vault.keys ∧ c'.vault.fallen = c.vault.fallen)
    (e₂ : c'.named = c.named ∧ c'.opened = c.opened ∧ c'.names = c.names ∧ c'.truth = c.truth ∧ c'.offs = c.offs ∧ c'.flows = c.flows) : Grows c c' := by
  obtain ⟨a, b, d, e, f, k⟩ := e₂
  exact ⟨e₁.1, e₁.2 ▸ List.Subset.refl _, a ▸ List.prefix_rfl, ⟨[], by simp [b], nofun⟩, ⟨[], by simp [k], nofun⟩, ⟨[], by simp [d], nofun⟩, fun _ _ => e ▸ id,
    f ▸ List.Subset.refl _, fun _ _ _ _ => e ▸ id, fun _ _ _ => ⟨by rw [e], fun _ => f ▸ id⟩⟩
theorem Grows.refl (c : Chest G) : Grows c c := .same ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Grows.open (h : Grows c c') {p} (u : Opened c.vault.fallen p) : Opened c'.vault.fallen p := u.imp (h.fallen ·) (h.fallen ·)
theorem Grows.trans {c'' : Chest G} (h : Grows c c') (h' : Grows c' c'') : Grows c c'' := by
  have app {A : Type} {l l' l'' : List A} {f : A → Party G × Party G} (a : ∃ n, l' = l ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen (f y))
      (b : ∃ n, l'' = l' ++ n ∧ ∀ y ∈ n, ¬ Opened c'.vault.fallen (f y)) : ∃ n, l'' = l ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen (f y) := by
    obtain ⟨n, rfl, a⟩ := a; obtain ⟨n', rfl, b⟩ := b
    exact ⟨n ++ n', List.append_assoc .., fun y m => (List.mem_append.1 m).elim (a y) fun m => mt h.open (b y m)⟩
  exact ⟨h'.keys.trans h.keys, List.Subset.trans h.fallen h'.fallen, h.named.trans h'.named, app h.opened h'.opened, app h.flows h'.flows, app h.names h'.names,
    fun k x e => h'.truth k x (h.truth k x e), List.Subset.trans h.offs h'.offs, fun r p x a b => h'.apart r p x (h.offs a) (h.apart r p x a b),
    fun r p u => ⟨(h'.shut r p (h.open u)).1.trans (h.shut r p u).1, fun x m => (h.shut r p u).2 x ((h'.shut r p (h.open u)).2 x m)⟩⟩
theorem Grows.entered (h : Grows c c') (e : Entered c i j o) : Entered c' i j o := fun x m => let ⟨z, a, b⟩ := e x m; ⟨z, h.named.subset a, b⟩
theorem Grows.entry (h : Grows c c') (e : Entered c i j o) : entry c' i j o = entry c i j o := by
  cases o with
  | none => rfl
  | some x =>
    obtain ⟨n, en⟩ := h.named; obtain ⟨z, a, b⟩ := e x rfl
    obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨z, a, decide_eq_true b⟩ : (c.named.find? fun z => (z.i, z.j, z.h) = (i, j, x)).isSome)
    simp only [Core.entry, Option.bind_some, ← en, List.find?_append, f, Option.some_or]
theorem noted_iff {rid} : c.Noted i j o rid ↔ (c.truth.lookup (rid, pairOf i j) = some o ∨ (rid, pairOf i j, o) ∈ c.offs) ∧ (o = none ∨ ∃ z ∈ entry c i j o, z.hidden) := by
  cases o <;> simp [Chest.Noted, entry]
theorem noted_entered {rid} (n : c.Noted i j o rid) : Entered c i j o := fun x m => by
  obtain ⟨z, f, -⟩ := n.2 x m
  exact ⟨z, List.mem_of_find?_eq_some f, of_decide_eq_true (List.find?_some (p := fun z : Named G => decide ((z.i, z.j, z.h) = (i, j, x))) f)⟩
theorem Grows.noted (h : Grows c c') {rid} (n : c.Noted i j o rid) : c'.Noted i j o rid := by
  have e := noted_entered n
  rw [noted_iff] at n ⊢; rw [h.entry e]
  exact ⟨n.1.imp (h.truth _ _) (h.offs ·), n.2⟩
theorem Grows.unnoted (h : Grows c c') {rid} (e : Entered c i j o) (u : Opened c.vault.fallen (pairOf i j)) (n : c'.Noted i j o rid) : c.Noted i j o rid := by
  rw [noted_iff] at n ⊢; rw [h.entry e, (h.shut rid _ u).1] at n
  exact ⟨n.1.imp_right ((h.shut rid _ u).2 o), n.2⟩
theorem Grows.marked (h : Grows c c') {rid p} (n : Marked c rid p) : Marked c' rid p :=
  n.imp (fun a => let ⟨x, e⟩ := Option.isSome_iff_exists.1 a; by rw [h.truth _ x e]; rfl) fun ⟨x, a⟩ => ⟨x, h.offs a⟩
theorem Grows.unmarked (h : Grows c c') {rid p} (u : Opened c.vault.fallen p) (n : Marked c' rid p) : Marked c rid p :=
  n.imp ((h.shut rid p u).1 ▸ id) fun ⟨x, a⟩ => ⟨x, (h.shut rid p u).2 x a⟩
theorem Grows.name (h : Grows c c') {rid p} (r : (c.names.lookup (rid, p)).isSome ∨ Opened c.vault.fallen p) : c'.names.lookup (rid, p) = c.names.lookup (rid, p) := by
  obtain ⟨n, e, a⟩ := h.names
  rw [e, List.lookup_append]
  cases f : c.names.lookup (rid, p) with
  | some x => rfl
  | none => exact List.lookup_eq_none_iff.2 fun y m => bne_iff_ne.2 fun q => a y m (by rw [← q]; exact r.resolve_left (by simp [f]))
theorem Grows.own (h : Grows c c') (o) {u : Keyed G} (r : ∀ rid p, u = .run rid p → (c.names.lookup (rid, p)).isSome ∨ Opened c.vault.fallen p) :
    ownAt g c' o u = ownAt g c o u := by
  cases u with
  | run rid p => simp only [ownAt, h.name (r rid p rfl)]
  | _ => rfl
theorem Grows.keyed (h : Grows c c') (y) {u : Keyed G} (op : Opened c.vault.fallen u.pair) : keyedAt g c' y u = keyedAt g c y u := by
  have r : ∀ rid p, u = .run rid p → (c.names.lookup (rid, p)).isSome ∨ Opened c.vault.fallen p := fun _ _ e => by subst e; exact .inr op
  obtain ⟨n, e, a⟩ := h.opened
  have f : (n.find? fun z => z.1.1 = u.pair ∧ z.2 = y) = none := List.find?_eq_none.2 fun z m q => a z m ((of_decide_eq_true q).1 ▸ op)
  simp only [keyedAt, h.keys, op, h.open op, e, List.find?_append, f, Option.or_none, h.own _ r]
theorem Grows.stream (h : Grows c c') (y) {a b : Party G} (op : Opened c.vault.fallen (pairOf a b)) : streamAt g c' y a b = streamAt g c y a b := by
  obtain ⟨n, e, k⟩ := h.flows
  have f : n.lookup (y, a, b) = none := List.lookup_eq_none_iff.2 fun z m => bne_iff_ne.2 fun q => k z m (by rw [← q]; exact op)
  simp only [streamAt, e, List.lookup_append, f, Option.or_none]
/-- A name that is not hidden has a fallen end. -/
def Veiled (c : Chest G) : Prop := ∀ z ∈ c.named, z.hidden = false → Opened c.vault.fallen (pairOf z.i z.j)
theorem entry_mem {z} (e : entry c i j o = some z) : z ∈ c.named ∧ z.i = i ∧ z.j = j ∧ o = some z.h := by
  cases o with
  | none => cases e
  | some x =>
    have := of_decide_eq_true (List.find?_some (p := fun z : Named G => decide ((z.i, z.j, z.h) = (i, j, x))) e)
    cases this; exact ⟨List.mem_of_find?_eq_some e, rfl, rfl, rfl⟩
theorem Grows.val (h : Grows c c') (v : Veiled c) (e : Entered c i j o) {u : Keyed G} (p : u.pair = pairOf i j)
    (r : ∀ rid p, u = .run rid p → (c.names.lookup (rid, p)).isSome ∨ Opened c.vault.fallen p) : valAt g c' i j o u = valAt g c i j o u := by
  rw [valAt, valAt, h.entry e, h.own o r]
  cases f : Core.entry c i j o with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]; split
    · rfl
    · obtain ⟨mz, rfl, rfl, -⟩ := entry_mem f
      exact h.keyed _ (p ▸ v z mz (by simpa using ‹¬ z.hidden = true›))
/-- A lens that fits a later state fits the earlier one. -/
theorem Fits.back (f : Fits W g s' K) (h : Grows s.toChest s'.toChest) (v : Veiled s.toChest) : Fits W g s K where
  tag i j o u e p r := (f.val (h.entered e) p fun rid q x => (r rid q x).imp (fun a => by rw [h.name (.inl a)]; exact a) h.open).trans
    ((h.val v e p r).trans (using_eq e u).symm)
  true i j o rid n t := f.true i j o rid (h.noted n) (h.truth _ _ t)
  off i j o rid n t := f.off i j o rid (h.noted n) (h.apart _ _ _ (n.1.resolve_left t) t)
  opened i j o rid e op n := (f.opened i j o rid (h.entered e) (h.open op) (mt (h.unnoted e op) n)).trans (by rw [h.stream _ op, h.stream _ (pair_comm i j ▸ op)])
  ref rid a b n := f.ref rid a b (h.marked n)
  zero rid a b op n := f.zero rid a b (h.open op) (mt (h.unmarked op) n)
theorem val_congr (e₁ : c'.vault.keys = c.vault.keys ∧ c'.vault.fallen = c.vault.fallen) (e₂ : c'.named = c.named ∧ c'.opened = c.opened ∧ c'.names = c.names) (i j o u) :
    valAt g c' i j o u = valAt g c i j o u := by
  have own (o u) : ownAt g c' o u = ownAt g c o u := by cases u <;> simp only [ownAt, e₂.2.2]
  simp only [valAt, entry, keyedAt, own, e₁.1, e₁.2, e₂.1, e₂.2.1]
/-- The lens reads these parts of the state alone. -/
theorem Fits.congr (h : Fits W g s K) (e₀ : s'.vault.keys = s.vault.keys ∧ s'.vault.fallen = s.vault.fallen ∧ s'.vault.draws = s.vault.draws)
    (e₂ : s'.named = s.named ∧ s'.opened = s.opened ∧ s'.names = s.names ∧ s'.truth = s.truth ∧ s'.offs = s.offs ∧ s'.flows = s.flows) : Fits W g s' K := by
  obtain ⟨a, b, d, e, f, k⟩ := e₂
  have e₁ := And.intro e₀.1 e₀.2.1
  have en {i j o} : Entered s'.toChest i j o ↔ Entered s.toChest i j o := by simp only [Entered, a]
  have no {i j o rid} : s'.toChest.Noted i j o rid ↔ s.toChest.Noted i j o rid := by simp only [Chest.Noted, a, e, f]
  have ma {rid p} : Marked s'.toChest rid p ↔ Marked s.toChest rid p := by simp only [Marked, e, f]
  refine ⟨fun i j o u x p r => ?_, fun i j o rid n t => h.true i j o rid (no.1 n) (e ▸ t), fun i j o rid n t => h.off i j o rid (no.1 n) (e ▸ t),
    fun i j o rid x op n => ?_, fun rid a b n => h.ref rid a b (ma.1 n), fun rid a b op n => h.zero rid a b (e₁.2 ▸ op) (mt ma.2 n)⟩
  · rw [using_eq x, val_congr e₁ ⟨a, b, d⟩]; exact h.val (en.1 x) p (d ▸ e₁.2 ▸ r)
  · simpa only [streamAt, k] using h.opened i j o rid (en.1 x) (e₁.2 ▸ op) (mt no.2 n)
theorem grows_enter (c : Chest G) (i j o) : Grows c (c.enter W i j o) := by
  obtain ⟨n, t, e⟩ := c.enter_eq W i j o
  rw [e]; exact { Grows.refl c with named := List.prefix_append .. }
theorem grows_judge {rid} (k : ¬ Opened c.vault.fallen (pairOf i j) ∨ c.Noted i j o rid) : Grows c (c.judge i j o rid).2 := by
  unfold Chest.judge; dsimp only; split
  · rename_i t
    have one (q) (e : c.truth.lookup q = none) (ne : q ≠ (rid, pairOf i j)) : (c.truth ++ [((rid, pairOf i j), o)]).lookup q = none := by
      simp [List.lookup_append, e, List.lookup_cons, beq_false_of_ne ne]
    refine { Grows.refl c with truth := fun q x e => by simp [List.lookup_append, e], apart := fun r p x a b => ?_, shut := fun r p u => ⟨?_, fun _ => id⟩ }
    · rcases e : c.truth.lookup (r, p) with _ | y
      · by_cases q : (r, p) = (rid, pairOf i j)
        · cases q; obtain t | ⟨-, t, -⟩ := t
          · cases e.symm.trans t
          · simp only [List.lookup_append, e, List.lookup_cons, beq_self_eq_true, Option.none_or]; rintro ⟨⟩; exact t a
        · rw [one _ e q]; nofun
      · simpa [List.lookup_append, e] using b
    · rcases e : c.truth.lookup (r, p) with _ | y
      · refine one _ e fun q => ?_
        cases q; obtain t | ⟨-, t, -⟩ := t
        · cases e.symm.trans t
        · exact (k.resolve_left (not_not.2 u)).1.elim (fun x => nomatch e.symm.trans x) t
      · simp [List.lookup_append, e]
  · rename_i t
    refine { Grows.refl c with offs := List.subset_cons_self .., shut := fun r p u => ⟨rfl, fun x m => (List.mem_cons.1 m).elim (fun q => ?_) id⟩ }
    cases q; exact (k.resolve_left (not_not.2 u)).1.resolve_left fun x => t (.inl x)
theorem mate_shut {p : Party G × Party G} {k} (e : c.mate j p = some k) : ¬ Opened c.vault.fallen (pairOf j k) ∧ (p = (j, k) ∨ p = (k, j)) := by
  unfold Chest.mate at e
  split_ifs at e with a b d <;> cases e
  · exact ⟨fun u => a (by subst b; exact opened_iff.1 u), .inl (by rw [← b])⟩
  · exact ⟨fun u => a (by subst d; exact (opened_iff.1 u).symm), .inr (by rw [← d])⟩
theorem flowing_shut {x} (m : x ∈ c.flowing j) : ¬ Opened c.vault.fallen (pairOf j x.2.1) := by
  rcases List.mem_append.1 m with m | m <;> obtain ⟨z, -, e⟩ := List.mem_filterMap.1 m <;> obtain ⟨k, e', rfl⟩ := Option.map_eq_some_iff.1 e <;>
    exact (mate_shut e').1
theorem grows_fell (c : Chest G) (hid j ref wide) : Grows c (c.fellAt g hid j ref wide) :=
  { Grows.refl c with
    fallen := List.subset_append_left ..
    opened := ⟨_, rfl, fun y m => by
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      have := (of_decide_eq_true (List.mem_filter.1 mz).2).2
      intro u; simp [Chest.mate, show Opened c.vault.fallen (pairOf z.i z.j) from u] at this⟩
    flows := ⟨_, rfl, fun y m => by
      obtain ⟨l, ml, my⟩ := List.mem_flatten.1 m; obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ml
      simp only [Tbl.flows, List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      exacts [flowing_shut mx, pair_comm j x.2.1 ▸ flowing_shut mx]⟩ }
section
variable [Bad]
theorem grows_does {guard ideal} (fl : ∀ i, i ∈ s.vault.fallen ↔ i ∈ G.corrupt) (hi : i ∉ G.corrupt) (x : Wish G) :
    Grows s.toChest (does W g guard true ideal i x s).2.toChest := by
  have shut {j} (hj : j ∉ G.corrupt) : ¬ Opened s.vault.fallen (pairOf i j) := fun u => (opened_iff.1 u).elim (fun a => hi ((fl _).1 a)) fun a => hj ((fl _).1 a)
  have r := Grows.refl s.toChest
  cases x with
  | cts => exact { r with }
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _ <;> exact { r with }
  | flow j h rid =>
    have en := grows_enter (W := W) s.toChest i j h
    rw [does_flow]; dsimp only; split
    · exact en
    split
    · rename_i k
      obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h
      exact en.trans (grows_judge (k.2.imp_left fun hj => by rw [e]; exact shut hj))
    · exact en
  | wide => rw [does_wide]; split <;> exact { r with }
  | old κ x =>
    cases x with
    | close => rw [does_close]; split; exacts [r, by unfold Mid.closed; split <;> exact r]
    | check => rw [does_check]; exact r
    | due => rw [does_due]; exact r
    | expects => rw [does_expects]; exact r
    | pub => rw [does_pub]; exact r
    | tag => rw [does_tag]; exact r
    | seeds => rw [does_seeds]; split <;> exact r
    | runKey j rid =>
      rw [does_runKey]; unfold Mid.listed; split_ifs with a b
      exacts [r, r, { r with names := ⟨_, rfl, fun y m => by cases List.mem_singleton.1 m; exact shut b⟩ }]
    | ora => exact r
    | hash | nonce => exact { r with }
theorem grows_runs {guard ideal} (fl : ∀ i, i ∈ s.vault.fallen ↔ i ∈ G.corrupt) (hi : i ∉ G.corrupt) (p : Acts G α) (n : NoDraw p) :
    Grows s.toChest (runs W g guard true ideal i p s).2.toChest := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw => exact n.elim
  | ask x k ih =>
    rw [runs_ask]
    refine (grows_does fl hi x).trans (ih _ (fun a => ?_) (n _))
    rw [(does_vault W g guard true ideal i s x).1, ← fl]
    cases x with
    | old κ x => cases x <;> rfl
    | _ => rfl

/-! ## The books read the same values -/
theorem rights_own {b : Books W} (o u σ) (h : ∀ rid p, u = .run rid p → (b.chest.names.lookup (rid, p)).isSome → rights g (shelved (.key rid p)) σ = .pure (cellAt g (.key rid p), σ)) :
    rights g (b.chest.own shelved extra true o u) σ = .pure (ownAt g b.chest o u, σ) := by
  obtain ⟨d, z, v, used⟩ := σ
  cases u with
  | run rid p =>
    simp only [Chest.own, ownAt, true_and]; split
    exacts [h rid p rfl (Option.isSome_iff_exists.2 ⟨_, ‹_›⟩), PMF.pure_map ..]
  | _ => exact PMF.pure_map ..
theorem rights_base (x : Point G) (σ : Under G) : rights g (aid (.ask x)) σ = .pure (base g x, σ) := by
  obtain ⟨d, z, v, used⟩ := σ
  exact PMF.pure_map ..
theorem rights_value (z : Named G) (σ : Under G) : rights g (Chest.value extra z) σ = .pure (g.value z, σ) := by
  have one (x) : rights g (Chest.read extra x) σ = .pure (g.point x, σ) := by
    obtain ⟨d, z, v, used⟩ := σ; obtain ⟨k | n, y⟩ := x <;> exact PMF.pure_map ..
  exact (rights_then _ (one _)).trans ((rights_then _ (one _)).trans (rights_pure ..))
theorem rights_keyed {b : Books W} (y u σ) (h : ∀ rid p, u = .run rid p → (b.chest.names.lookup (rid, p)).isSome → rights g (shelved (.key rid p)) σ = .pure (cellAt g (.key rid p), σ)) :
    rights g (b.ask (.keyed y u)) σ = .pure (keyedAt g b.chest y u, σ) := by
  unfold Books.ask Chest.ask Vault.ask keyedAt; dsimp only; split
  · cases u
    exacts [rights_own none (.run ..) σ h, rights_own none (.echo ..) σ h, rights_own none (.mark ..) σ h]
  · cases b.chest.opened.find? _
    exacts [rights_base .., rights_own _ _ σ h]
theorem rights_val {b : Books W} (e : Entered b.chest i j o) (u σ)
    (h : ∀ rid p, u = .run rid p → (b.chest.names.lookup (rid, p)).isSome → rights g (shelved (.key rid p)) σ = .pure (cellAt g (.key rid p), σ)) :
    rights g (b.under i j o u) σ = .pure (valAt g b.chest i j o u, σ) := by
  rw [Books.under, Chest.under_eq, e.found, valAt]
  cases entry b.chest i j o with
  | none => exact rights_own o u σ h
  | some z =>
    dsimp only [Option.elim]; split
    exacts [rights_own o u σ h, (rights_then _ (rights_value z σ)).trans (rights_keyed _ u σ h)]
/-- A call of the books for a stream under a run key. -/
theorem rights_stream {b : Books W} (y a a' σ) : rights g (b.ask (.streams y a a')) σ = .pure (streamAt g b.chest y a a', σ) := by
  unfold Books.ask Chest.ask Vault.ask streamAt; dsimp only
  cases b.chest.flows.lookup _
  exacts [rights_base .., rights_pure ..]
theorem stream_eq (y a a') : s.askAt W g true true (.streams y a a') = streamAt g s.toChest y a a' := by
  unfold Mid.askAt Mid.answer Chest.ask Vault.ask streamAt; dsimp only
  cases s.flows.lookup _ <;> rfl
theorem Fits.lit (h : Fits W g s K) {b : Books W} (e : b.chest = s.toChest) : Lit g b K := fun i j o u en p n σ => by
  rw [h.val (e ▸ en) p fun _ _ q => by subst q; exact (n rfl).elim, ← e]
  exact rights_val en u σ fun _ _ q => by subst q; exact (n rfl).elim
theorem rights_shelved {N F u} (st : Stocked (narrow g) N F u) {rid p} (n : (N.lookup (rid, p)).isSome) (le : p.1 ≤ p.2) (op : Opened F p) (d z used) :
    rights g (shelved (.key rid p)) (d, z, u, used) = .pure (cellAt g (.key rid p), d, z, u, used) := by
  refine (rights_aid (.runKey rid p)).trans ?_
  simp only [Aid.under, Aid.serve]
  split_ifs with a b
  · obtain ⟨y, my, e⟩ := st.out rid p n a le op
    obtain ⟨x, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, my, decide_eq_true e⟩ : (u.keys.find? fun z => (z.1, z.2.1) = (rid, p)).isSome)
    have := of_decide_eq_true (List.find?_some (p := fun z : Dig × (Party G × Party G) × Dig => decide ((z.1, z.2.1) = (rid, p))) f)
    have k := st.keys x (List.mem_of_find?_eq_some f)
    cases this
    rw [f, Option.elim, k]; exact PMF.pure_map ..
  · exact PMF.pure_map ..
  · exact (b (st.fallen ▸ op)).elim
/-- The books read the run key of a pair with a fallen end. -/
theorem Fits.runKey (h : Fits W g s K) {b : Books W} (ch : b.chest = s.toChest) {rid u} (e : Entered s.toChest i j o) (op : Opened s.vault.fallen (pairOf i j))
    (st : Stocked (narrow g) s.names s.vault.fallen u) (d z used) :
    rights g (b.under i j o (.run rid (pairOf i j))) (d, z, u, used) = .pure (K.tag i j o (.run rid (pairOf i j)), d, z, u, used) := by
  rw [h.val e rfl fun _ _ q => by cases q; exact .inr op, ← ch]
  exact rights_val (ch ▸ e) _ _ fun _ _ q n => by cases q; exact rights_shelved st (by rwa [ch] at n) min_le_max op ..
theorem Both.Static.runKey (h : w.Static m) {rid u} (e : Entered w.s.toChest i j o) (op : Opened w.s.vault.fallen (pairOf i j))
    (st : Stocked (narrow w.g) w.s.names w.s.vault.fallen u) (d z used) :
    rights w.g (w.B.under i j o (.run rid (pairOf i j))) (d, z, u, used) = .pure (w.K.tag i j o (.run rid (pairOf i j)), d, z, u, used) :=
  h.fits.runKey h.chest e op st ..
theorem Both.Static.lit (h : w.Static m) : Lit w.g w.B w.K := h.fits.lit h.chest
theorem Both.Names.veiled (h : w.Names) : Veiled w.s.toChest := fun z m => (h.named z m).1
theorem Both.Static.shut (h : w.Static m) (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) : ¬ Opened w.s.vault.fallen (pairOf i j) :=
  fun u => (opened_iff.1 u).elim (fun a => hi ((h.fallen _).1 a)) fun a => hj ((h.fallen _).1 a)
/-- Under a name of a pair with no fallen end the values are private. -/
theorem Veiled.own (v : Veiled c) (n : ¬ Opened c.vault.fallen (pairOf i j)) (u) : valAt g c i j o u = ownAt g c o u := by
  unfold valAt
  cases f : entry c i j o with
  | none => rfl
  | some z =>
    obtain ⟨mz, rfl, rfl, -⟩ := entry_mem f
    exact if_pos (by by_contra q; exact n (v z mz (by simpa using q)))
/-- Two standing parties that hold one name read one private tag. -/
theorem Fits.hidden (h : Fits W g s K) (v : Veiled s.toChest) (n : ¬ Opened s.vault.fallen (pairOf i j)) (e : Entered s.toChest i j o) :
    (∀ l a b x, pairOf a b = pairOf i j → K.tag i j o (.mark l a b x) = extraAt g (.mark o l a b x)) ∧
    (∀ a b v x, pairOf a b = pairOf i j → K.tag i j o (.echo a b v x) = extraAt g (.echo o a b v x)) ∧
    ∀ rid, s.names.lookup (rid, pairOf i j) = some o → K.tag i j o (.run rid (pairOf i j)) = cellAt g (.key rid (pairOf i j)) :=
  ⟨fun l a b x p => (h.val e (u := .mark l a b x) p nofun).trans (v.own n _), fun a b y x p => (h.val e (u := .echo a b y x) p nofun).trans (v.own n _),
    fun rid q => (h.val e (u := .run rid _) rfl fun _ _ x => by cases x; exact .inl (Option.isSome_iff_exists.2 ⟨_, q⟩)).trans ((v.own n _).trans (if_pos q))⟩
theorem Both.Inv.hidden (h : w.Inv m) (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) (e : Entered w.s.toChest i j o) :
    (∀ l a b v, pairOf a b = pairOf i j → w.K.tag i j o (.mark l a b v) = extraAt w.g (.mark o l a b v)) ∧
    (∀ a b v x, pairOf a b = pairOf i j → w.K.tag i j o (.echo a b v x) = extraAt w.g (.echo o a b v x)) ∧
    ∀ rid, w.s.names.lookup (rid, pairOf i j) = some o → w.K.tag i j o (.run rid (pairOf i j)) = cellAt w.g (.key rid (pairOf i j)) :=
  h.static.fits.hidden h.names.veiled (h.static.shut hi hj) e
/-- A name of a pair with no fallen end is noted once it was read under rid. -/
theorem Veiled.noted (v : Veiled c) (n : ¬ Opened c.vault.fallen (pairOf i j)) (e : Entered c i j o) {rid}
    (t : c.truth.lookup (rid, pairOf i j) = some o ∨ (rid, pairOf i j, o) ∈ c.offs) : c.Noted i j o rid := ⟨t, fun x m => by
  obtain ⟨z, a, b⟩ := e x m
  obtain ⟨y, f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨z, a, decide_eq_true b⟩ : (c.named.find? fun z => (z.i, z.j, z.h) = (i, j, x)).isSome)
  obtain ⟨my, rfl, rfl, -⟩ := entry_mem (o := some x) f
  exact ⟨y, f, by by_contra q; exact n (v y my (by simpa using q))⟩⟩
/-- A lens that fits after steps of a standing party fits before them. -/
theorem Both.Inv.back (h : w.Inv m) (hi : i ∉ G.corrupt) (p : Acts G α) (n : NoDraw p) (f : Fits W w.g (lefts W w.g i p w.s).2 K) : Fits W w.g w.s K :=
  f.back (grows_runs h.static.fallen hi p n) h.names.veiled
end
/-- The same for a fall. -/
theorem back_fall (h : @Both.Inv (Sealed.Core.at' w.s.vault.fallen) G W w m) (f : Fits W w.g (w.s.fellAt w.g true j) K) : Fits W w.g w.s K :=
  letI := Sealed.Core.at' w.s.vault.fallen
  f.back (s' := w.s.fellAt w.g true j) (grows_fell (g := w.g) w.s.toChest true j (fun rid k => (w.g.extra (.flow rid j k), w.g.extra (.flow rid k j)))
    fun u th => w.g.extra (.wide j u th)) h.names.veiled
end MoulinMajority.Adaptive.Sealed.Keys.Core
