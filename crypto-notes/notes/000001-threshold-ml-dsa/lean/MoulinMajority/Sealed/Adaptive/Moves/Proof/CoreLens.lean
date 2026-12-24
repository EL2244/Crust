import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreMoves
import MoulinMajority.Sealed.Adaptive.Moves.Proof.Numbers
import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreBack
import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
noncomputable section
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown gone shows)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {g : Fix G} {s s' : Mid G} {c c' : Chest G} {K : Lens G} {w : Both W} {m : ℕ} {i j : Party G} {κ : Ring G} {o : Option (Handle G)}
theorem opened_iff {F : List (Party G)} {a b : Party G} : Opened F (pairOf a b) ↔ a ∈ F ∨ b ∈ F := by
  unfold Opened pairOf; rcases le_total a b with u | u <;> simp [u, or_comm]
theorem pair_comm (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem pair_pair (a b : Party G) : pairOf (pairOf a b).1 (pairOf a b).2 = pairOf a b := by
  unfold pairOf; rw [min_eq_left min_le_max, max_eq_right min_le_max]
theorem pair_cases {a b a' b' : Party G} (e : pairOf a b = pairOf a' b') : (a, b) = (a', b') ∨ (a, b) = (b', a') := by
  unfold pairOf at e
  rcases le_total a b with u | u <;> rcases le_total a' b' with v | v <;>
    simp only [u, v, min_eq_left, max_eq_right, min_eq_right, max_eq_left, Prod.mk.injEq] at e ⊢ <;> tauto

/-! ## The value under a name in use -/
/-- The private value under the name o, for an honest call and for a call with labels. -/
def ownAt (g : Fix G) (c : Chest G) (o : Option (Handle G)) (R : Finset (Party G)) : (u : Keyed G) → u.Ans
  | .run rid p => if c.names.lookup (rid, p) = some o ∧ rising o R p = rising o ∅ p then cellAt g (.key rid p) else extraAt g (.run o rid p (rising o R p))
  | .echo a b v e => extraAt g (.echo o a b (marks o R a b) v e) | .mark l a b v => extraAt g (.mark o l a b (nums o R a b) v)
def ownBy (g : Fix G) (c : Chest G) (o : Option (Handle G)) (p : Party G × Party G) : (u : Keying G) → u.Ans
  | .run rid n => if c.names.lookup (rid, p) = some o ∧ n = rising o ∅ p then cellAt g (.key rid p) else extraAt g (.run o rid p n)
  | .echo n v e => let x := facing (marks o) p n; extraAt g (.echo o x.1 x.2 n v e) | .mark l n v => let x := facing (nums o) p n; extraAt g (.mark o l x.1 x.2 n v)
/-- The value under the key y, as calls meet it. -/
def keyedBy (g : Fix G) (c : Chest G) (y : Dig) (u : Keying G) : u.Ans := (c.route y).elim (base g (.keyed y u)) fun z => ownBy g c z.1 z.2 u
def keyedAt (g : Fix G) (c : Chest G) (y : Dig) (o : Option (Handle G)) (R : Finset (Party G)) : (u : Keyed G) → u.Ans
  | .run rid p => keyedBy g c y (.run rid (rising o R p)) | .echo a b v e => keyedBy g c y (.echo (marks o R a b) v e)
  | .mark l a b v => keyedBy g c y (.mark l (nums o R a b) v)
/-- The record of a name. -/
def entry (c : Chest G) (i j : Party G) (o : Option (Handle G)) : Option (Named G) := o.bind fun h => c.named.find? fun z => (z.i, z.j, z.h) = (i, j, h)
def valAt (g : Fix G) (c : Chest G) (i j : Party G) (o : Option (Handle G)) (R : Finset (Party G)) (u : Keyed G) : u.Ans :=
  (entry c i j o).elim (ownAt g c o R u) fun z => if z.hidden then ownAt g c o R u else keyedAt g c (g.value z) o R u
/-- The late pad under the name o, under the key y, and under a name in use. -/
def lateAt (g : Fix G) (c : Chest G) (o : Option (Handle G)) (rid : Dig) (x : Party G × Party G) (n : Labels G) : Pad :=
  (c.lates.lookup (o, rid, x, n)).getD (extraAt g (.pad o rid x.1 x.2 n))
def padBy (g : Fix G) (c : Chest G) (y rid : Dig) (n : Labels G) : Pad :=
  (c.route y).elim (extraAt g (.base (.pad y rid n))) fun z => lateAt g c z.1 rid (facing (marks z.1) z.2 n) n
def padAt (g : Fix G) (c : Chest G) (i j : Party G) (o : Option (Handle G)) (R : Finset (Party G)) (rid : Dig) (x : Party G × Party G) : Pad := let n := marks o R x.1 x.2
  (entry c i j o).elim (lateAt g c o rid x n) fun z => if z.hidden then lateAt g c o rid x n else padBy g c (g.value z) rid n
theorem Entered.found (e : Entered c i j o) : c.found W i j o = entry c i j o := by
  cases o with
  | none => rfl
  | some h => rw [Chest.found, Chest.enter_known W c (e h rfl)]; rfl
theorem entered_none : Entered c i j none := nofun
theorem entered_enter (c : Chest G) (i j o) : Entered (c.enter W i j o) i j o := fun h e => by cases e; exact c.enter_has W i j h
theorem eval_own (c : Chest G) (o R u) : eval g (c.own look peek true o R u) = ownAt g c o R u := by
  cases u with
  | run rid p => simp only [Chest.own, ownAt, true_and]; split <;> rfl
  | _ => rfl
theorem eval_ownBy (c : Chest G) (o p u) : eval g (c.ownAt look peek true o p u) = ownBy g c o p u := by
  cases u with
  | run rid p => simp only [Chest.ownAt, ownBy, true_and]; split <;> rfl
  | _ => rfl
theorem eval_keyed (c : Chest G) {rest : (x : Spot G) → Low G x.Ans} (y u) (h : eval g (rest (.keyed y u)) = base g (.keyed y u)) :
    eval g (c.ask look peek true rest (.keyed y u)) = keyedBy g c y u := by
  unfold Chest.ask Moves.Vault.ask keyedBy; dsimp only
  cases c.route y
  exacts [h, eval_ownBy ..]
theorem using_eq (e : Entered s.toChest i j o) (R u) : s.usingAt W g true i j o R u = valAt g s.toChest i j o R u := by
  rw [Mid.usingAt, Mid.using, Chest.under_eq, e.found, valAt]
  cases entry s.toChest i j o with
  | none => exact eval_own ..
  | some z =>
    dsimp only [Option.elim]; split
    · exact eval_own ..
    · rw [eval_bind, eval_value]; cases u
      all_goals exact eval_keyed (rest := fun x => look (.base x)) _ _ _ rfl
theorem eval_late (c : Chest G) (o rid x n) : eval g (c.late peek o rid x n) = lateAt g c o rid x n := by
  unfold Chest.late lateAt; cases c.lates.lookup _ <;> rfl
theorem padded_eq (e : Entered c i j o) (R rid x) : eval g (c.padded W peek i j o R rid x) = padAt g c i j o R rid x := by
  rw [Chest.padded_eq, e.found, padAt]
  cases entry c i j o with
  | none => exact eval_late ..
  | some z =>
    dsimp only [Option.elim]; split
    · exact eval_late ..
    · rw [eval_bind, eval_value, Chest.more, padBy]; cases c.route _
      exacts [rfl, eval_late ..]
theorem exists_fits (W : Gear G) (g : Fix G) (s : Mid G) : ∃ K, Fits W g s K :=
  ⟨⟨fun i j o R u => s.usingAt W g true i j o R u, fun i j o rid => if s.toChest.Noted i j o rid then
      if s.truth.lookup (rid, pairOf i j) = some o then (extraAt g (.flow rid i j), extraAt g (.flow rid j i))
      else (extraAt g (.flow rid i j) + extraAt g (.off o rid i j), extraAt g (.flow rid j i) + extraAt g (.off o rid j i))
    else let R := s.toChest.role rid; let y := s.usingAt W g true i j o R (.run rid (pairOf i j))
      (flowAt W g s.toChest i j o R rid y (i, j), flowAt W g s.toChest i j o R rid y (j, i)),
    fun rid a b => if Marked s.toChest rid (pairOf a b) then extraAt g (.flow rid a b) else 0⟩,
    fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ n t => (if_pos n).trans (if_pos t), fun _ _ _ _ n t => (if_pos n).trans (if_neg t),
    fun _ _ _ rid R _ _ n r _ _ => (if_neg n).trans (by rw [show s.toChest.role rid = R by rw [Chest.role, r]; rfl]), fun _ _ _ n => if_pos n, fun _ _ _ _ n => if_neg n⟩
theorem Fits.mark (h : Fits W g s K) (e : Entered s.toChest i j (κ j)) (l out v) : s.markAt W g i κ l j out v = mark g K i κ l j out v := by
  cases out
  exacts [(h.tag i j (κ j) _ (.mark l j i v) e (pair_comm ..) nofun).symm, (h.tag i j (κ j) _ (.mark l i j v) e rfl nofun).symm]
theorem Fits.echo (h : Fits W g s K) (e : Entered s.toChest i j (κ j)) (out v x) : s.echoAt W g i κ j out v x = echo g K i κ j out v x := by
  cases out
  exacts [(h.tag i j (κ j) _ (.echo j i v x) e (pair_comm ..) nofun).symm, (h.tag i j (κ j) _ (.echo i j v x) e rfl nofun).symm]
/-- In the state s, party i reads under the names κ the tags that the lens shows. -/
def Sees (W : Gear G) (g : Fix G) (s : Mid G) (K : Lens G) (i : Party G) (κ : Ring G) : Prop :=
  (∀ l j out v, s.markAt W g i κ l j out v = mark g K i κ l j out v) ∧ ∀ j out v x, s.echoAt W g i κ j out v x = echo g K i κ j out v x
theorem Fits.sees (h : Fits W g s K) (e : ∀ j, Entered s.toChest i j (κ j)) : Sees W g s K i κ := ⟨fun _ j _ _ => h.mark (e j) .., fun j _ _ _ => h.echo (e j) ..⟩
theorem Sees.congr (h : Sees W g s K i κ) (e : s'.toChest = s.toChest) : Sees W g s' K i κ := by
  unfold Sees Mid.markAt Mid.echoAt Mid.mark Mid.echo Mid.using at h ⊢; rw [e]; exact h
theorem Fits.val (h : Fits W g s K) (e : Entered s.toChest i j o) {R} {u : Keyed G} (p : u.pair = pairOf i j)
    (r : ∀ rid p, u = .run rid p → (s.names.lookup (rid, p)).isSome ∨ Opened s.vault.fallen p) : K.tag i j o R u = valAt g s.toChest i j o R u :=
  (h.tag i j o R u e p r).trans (using_eq e R u)

/-! ## Growth of the chest -/
/-- What the later chest c' keeps of the chest c. -/
structure Grows (c c' : Chest G) : Prop where
  (keys : c'.vault.keys = c.vault.keys) (fallen : c.vault.fallen ⊆ c'.vault.fallen) (named : c.named <+: c'.named)
  opened : ∃ n, c'.opened = c.opened ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen y.1.1
  lates : ∃ n, c'.lates = c.lates ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen y.1.2.2.1
  roles : ∀ rid R, c.roles.lookup rid = some R → c'.roles.lookup rid = some R
  names : ∃ n, c'.names = c.names ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen y.1.2
  truth : ∀ k h, c.truth.lookup k = some h → c'.truth.lookup k = some h
  (offs : c.offs ⊆ c'.offs) (apart : ∀ rid p h, (rid, p, h) ∈ c.offs → c.truth.lookup (rid, p) ≠ some h → c'.truth.lookup (rid, p) ≠ some h)
  shut : ∀ rid p, Opened c.vault.fallen p → c'.truth.lookup (rid, p) = c.truth.lookup (rid, p) ∧ ∀ h, (rid, p, h) ∈ c'.offs → (rid, p, h) ∈ c.offs
theorem Grows.same (e₁ : c'.vault.keys = c.vault.keys ∧ c'.vault.fallen = c.vault.fallen)
    (e₂ : c'.named = c.named ∧ c'.opened = c.opened ∧ c'.names = c.names ∧ c'.truth = c.truth ∧ c'.offs = c.offs ∧ c'.lates = c.lates ∧ c'.roles = c.roles) : Grows c c' := by
  obtain ⟨a, b, d, e, f, k, r⟩ := e₂
  exact ⟨e₁.1, e₁.2 ▸ List.Subset.refl _, a ▸ List.prefix_rfl, ⟨[], by simp [b], nofun⟩, ⟨[], by simp [k], nofun⟩, fun _ _ => r ▸ id, ⟨[], by simp [d], nofun⟩, fun _ _ => e ▸ id,
    f ▸ List.Subset.refl _, fun _ _ _ _ => e ▸ id, fun _ _ _ => ⟨by rw [e], fun _ => f ▸ id⟩⟩
theorem Grows.refl (c : Chest G) : Grows c c := .same ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Grows.open (h : Grows c c') {p} (u : Opened c.vault.fallen p) : Opened c'.vault.fallen p := u.imp (h.fallen ·) (h.fallen ·)
theorem Grows.trans {c'' : Chest G} (h : Grows c c') (h' : Grows c' c'') : Grows c c'' := by
  have app {A : Type} {l l' l'' : List A} {f : A → Party G × Party G} (a : ∃ n, l' = l ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen (f y))
      (b : ∃ n, l'' = l' ++ n ∧ ∀ y ∈ n, ¬ Opened c'.vault.fallen (f y)) : ∃ n, l'' = l ++ n ∧ ∀ y ∈ n, ¬ Opened c.vault.fallen (f y) := by
    obtain ⟨n, rfl, a⟩ := a; obtain ⟨n', rfl, b⟩ := b
    exact ⟨n ++ n', List.append_assoc .., fun y m => (List.mem_append.1 m).elim (a y) fun m => mt h.open (b y m)⟩
  exact ⟨h'.keys.trans h.keys, List.Subset.trans h.fallen h'.fallen, h.named.trans h'.named, app h.opened h'.opened, app h.lates h'.lates, fun r R e => h'.roles r R (h.roles r R e), app h.names h'.names,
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
theorem Grows.own (h : Grows c c') (o R) {u : Keyed G} (r : ∀ rid p, u = .run rid p → (c.names.lookup (rid, p)).isSome ∨ Opened c.vault.fallen p) :
    ownAt g c' o R u = ownAt g c o R u := by
  cases u with
  | run rid p => simp only [ownAt, h.name (r rid p rfl)]
  | _ => rfl
theorem Grows.late (h : Grows c c') (o rid n) {x : Party G × Party G} (op : Opened c.vault.fallen x) : lateAt g c' o rid x n = lateAt g c o rid x n := by
  obtain ⟨l, e, k⟩ := h.lates
  have f : l.lookup (o, rid, x, n) = none := List.lookup_eq_none_iff.2 fun z m => bne_iff_ne.2 fun q => k z m (by rw [← q]; exact op)
  simp only [lateAt, e, List.lookup_append, f, Option.or_none]
/-- A shown key leads to a pair with a fallen end. -/
theorem route_opened (v : ∀ y ∈ c.opened, Opened c.vault.fallen y.1.1) {y z} (e : c.route y = some z) : Opened c.vault.fallen z.2 := by
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩ <;> obtain ⟨x, f, q⟩ := Option.map_eq_some_iff.1 e <;> subst q
  · obtain ⟨a, ma, m⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some f)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 m
    exact opened_iff.2 (.inl ma)
  · exact v x (List.mem_of_find?_eq_some f)
/-- The later state leads the keys in the open as before, and gives the streams that were read in the open as before. -/
structure Steady (g : Fix G) (s s' : Mid G) : Prop where
  shown : ∀ y ∈ s.opened, Opened s.vault.fallen y.1.1
  route : ∀ z ∈ s.named, z.hidden = false → s'.toChest.route (g.value z) = s.toChest.route (g.value z)
  stream : ∀ i j o rid R y, Opened s.vault.fallen (pairOf i j) → s.roles.lookup rid = some R → Inside s.seen i j o rid → (rid, y) ∈ s.rks →
    streamAt g s'.toChest y (nums o R i j) = streamAt g s.toChest y (nums o R i j) ∧ streamAt g s'.toChest y (nums o R j i) = streamAt g s.toChest y (nums o R j i)
  (seen : s.seen ⊆ s'.seen) (rks : s.rks ⊆ s'.rks)
theorem Steady.same (v : ∀ y ∈ s.opened, Opened s.vault.fallen y.1.1) (e₁ : s'.vault.keys = s.vault.keys) (e₂ : s'.vault.fallen = s.vault.fallen) (e₃ : s'.opened = s.opened)
    (e₄ : s'.flows = s.flows) (a : s.seen ⊆ s'.seen) (b : s.rks ⊆ s'.rks) : Steady g s s' :=
  ⟨v, fun _ _ _ => by simp only [Chest.route, Vault.spare, e₁, e₂, e₃], fun _ _ _ _ _ _ _ _ _ _ => by simp only [streamAt, e₄, and_self], a, b⟩
theorem Grows.keyed (h : Grows c c') (v : ∀ y ∈ c.opened, Opened c.vault.fallen y.1.1) {y} (e : c'.route y = c.route y) (u) : keyedBy g c' y u = keyedBy g c y u := by
  rw [keyedBy, keyedBy, e]
  cases f : c.route y with
  | none => rfl
  | some z => cases u with
    | run rid n => simp only [Option.elim, ownBy, h.name (.inr (route_opened v f))]
    | _ => rfl
/-- A name that is not hidden has a fallen end. -/
def Veiled (c : Chest G) : Prop := ∀ z ∈ c.named, z.hidden = false → Opened c.vault.fallen (pairOf z.i z.j)
theorem entry_mem {z} (e : entry c i j o = some z) : z ∈ c.named ∧ z.i = i ∧ z.j = j ∧ o = some z.h := by
  cases o with
  | none => cases e
  | some x =>
    have := of_decide_eq_true (List.find?_some (p := fun z : Named G => decide ((z.i, z.j, z.h) = (i, j, x))) e)
    cases this; exact ⟨List.mem_of_find?_eq_some e, rfl, rfl, rfl⟩
theorem Grows.val (h : Grows s.toChest s'.toChest) (st : Steady g s s') (e : Entered s.toChest i j o) {R} {u : Keyed G}
    (r : ∀ rid p, u = .run rid p → (s.names.lookup (rid, p)).isSome ∨ Opened s.vault.fallen p) : valAt g s'.toChest i j o R u = valAt g s.toChest i j o R u := by
  rw [valAt, valAt, h.entry e, h.own o R r]
  cases f : Core.entry s.toChest i j o with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]; split
    · rfl
    · have := st.route z (entry_mem f).1 (by simpa using ‹¬ z.hidden = true›)
      cases u <;> exact h.keyed st.shown this _
theorem Grows.pad (h : Grows s.toChest s'.toChest) (st : Steady g s s') (e : Entered s.toChest i j o) (R rid) {x} (op : Opened s.vault.fallen x) :
    padAt g s'.toChest i j o R rid x = padAt g s.toChest i j o R rid x := by
  rw [padAt, padAt, h.entry e, h.late _ _ _ op]
  cases f : Core.entry s.toChest i j o with
  | none => rfl
  | some z =>
    dsimp only [Option.elim]; split
    · rfl
    · rw [padBy, padBy, st.route z (entry_mem f).1 (by simpa using ‹¬ z.hidden = true›)]
      cases q : s.toChest.route (g.value z) with
      | none => rfl
      | some y => exact h.late _ _ _ (by have := route_opened st.shown q; unfold facing; split; exacts [this.symm, this])
theorem Inside.mono {l l' : Seen G} {rid} (h : Inside l i j o rid) (u : l ⊆ l') : Inside l' i j o rid := let ⟨t, n, a, b⟩ := h; ⟨t, n, u a, b⟩
/-- A lens that fits a later state fits the earlier one. -/
theorem Fits.back (f : Fits W g s' K) (h : Grows s.toChest s'.toChest) (st : Steady g s s') : Fits W g s K := by
  have tag i j o R u (e : Entered s.toChest i j o) (p : u.pair = pairOf i j) (r : ∀ rid p, u = .run rid p → (s.names.lookup (rid, p)).isSome ∨ Opened s.vault.fallen p) :
      K.tag i j o R u = s.usingAt W g Bool.true i j o R u := (f.val (h.entered e) p fun rid q x => (r rid q x).imp (fun a => by rw [h.name (.inl a)]; exact a) h.open).trans
    ((h.val st e r).trans (using_eq e R u).symm)
  refine ⟨tag, fun i j o rid n t => f.true i j o rid (h.noted n) (h.truth _ _ t), fun i j o rid n t => f.off i j o rid (h.noted n) (h.apart _ _ _ (n.1.resolve_left t) t),
    fun i j o rid R e op n r ins m => (f.opened i j o rid R (h.entered e) (h.open op) (mt (h.unnoted e op) n) (h.roles _ _ r) (ins.mono st.seen) (st.rks m)).trans ?_,
    fun rid a b n => f.ref rid a b (h.marked n), fun rid a b op n => f.zero rid a b (h.open op) (mt (h.unmarked op) n)⟩
  obtain ⟨a, b⟩ := st.stream i j o rid R _ op r ins m
  have op' := opened_iff.1 op
  simp only [flowAt, a, b, padded_eq e, padded_eq (h.entered e), h.pad st e R rid (x := (i, j)) op', h.pad st e R rid (x := (j, i)) op'.symm]
theorem route_congr (e₁ : c'.vault.keys = c.vault.keys ∧ c'.vault.fallen = c.vault.fallen) (e₂ : c'.opened = c.opened) : c'.route = c.route :=
  funext fun _ => by simp only [Chest.route, Vault.spare, e₁.1, e₁.2, e₂]
theorem val_congr (e₁ : c'.vault.keys = c.vault.keys ∧ c'.vault.fallen = c.vault.fallen) (e₂ : c'.named = c.named ∧ c'.opened = c.opened ∧ c'.names = c.names) (i j o R u) :
    valAt g c' i j o R u = valAt g c i j o R u := by
  have own (o R u) : ownAt g c' o R u = ownAt g c o R u := by cases u <;> simp only [ownAt, e₂.2.2]
  have own' (o p u) : ownBy g c' o p u = ownBy g c o p u := by cases u <;> simp only [ownBy, e₂.2.2]
  cases u <;> simp only [valAt, entry, keyedAt, keyedBy, own, own', route_congr e₁ e₂.2.1, e₂.1]
theorem pad_congr (e₁ : c'.vault.keys = c.vault.keys ∧ c'.vault.fallen = c.vault.fallen) (e₂ : c'.named = c.named ∧ c'.opened = c.opened ∧ c'.lates = c.lates) (i j o R rid x) :
    padAt g c' i j o R rid x = padAt g c i j o R rid x := by
  simp only [padAt, entry, padBy, lateAt, route_congr e₁ e₂.2.1, e₂.1, e₂.2.2]
/-- The lens reads these parts of the state alone, and the logs of the later state s. -/
theorem Fits.congr (h : Fits W g s K) (e₀ : s'.vault.keys = s.vault.keys ∧ s'.vault.fallen = s.vault.fallen ∧ s'.vault.draws = s.vault.draws)
    (e₂ : s'.named = s.named ∧ s'.opened = s.opened ∧ s'.names = s.names ∧ s'.truth = s.truth ∧ s'.offs = s.offs ∧ s'.flows = s.flows)
    (e₃ : s'.lates = s.lates ∧ s'.roles = s.roles ∧ s'.seen ⊆ s.seen ∧ s'.rks ⊆ s.rks) : Fits W g s' K := by
  obtain ⟨a, b, d, e, f, k⟩ := e₂
  have e₁ := And.intro e₀.1 e₀.2.1
  have en {i j o} : Entered s'.toChest i j o ↔ Entered s.toChest i j o := by simp only [Entered, a]
  have no {i j o rid} : s'.toChest.Noted i j o rid ↔ s.toChest.Noted i j o rid := by simp only [Chest.Noted, a, e, f]
  have ma {rid p} : Marked s'.toChest rid p ↔ Marked s.toChest rid p := by simp only [Marked, e, f]
  refine ⟨fun i j o R u x p r => ?_, fun i j o rid n t => h.true i j o rid (no.1 n) (e ▸ t), fun i j o rid n t => h.off i j o rid (no.1 n) (e ▸ t),
    fun i j o rid R x op n r ins m => ?_, fun rid a b n => h.ref rid a b (ma.1 n), fun rid a b op n => h.zero rid a b (e₁.2 ▸ op) (mt ma.2 n)⟩
  · rw [using_eq x, val_congr e₁ ⟨a, b, d⟩]; exact h.val (en.1 x) p (d ▸ e₁.2 ▸ r)
  · have := h.opened i j o rid R (en.1 x) (e₁.2 ▸ op) (mt no.2 n) (e₃.2.1 ▸ r) (ins.mono e₃.2.2.1) (e₃.2.2.2 m)
    simpa only [flowAt, streamAt, k, padded_eq x, padded_eq (en.1 x), pad_congr e₁ ⟨a, b, e₃.1⟩] using this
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
    lates := ⟨_, rfl, fun y m => by
      obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
      obtain ⟨l, ml, my⟩ := List.mem_flatten.1 mz; obtain ⟨x, mx, rfl⟩ := List.mem_map.1 ml
      have := mt opened_iff.2 (flowing_shut mx)
      simp only [Tbl.flows, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at my
      rcases my with rfl | rfl
      exacts [this, mt Or.symm this]⟩ }
theorem grows_cast {rid R} (n : ¬ ∃ y ∈ c.roles, y.1 = rid ∧ y.2 ≠ R) : Grows c (c.cast rid R) :=
  { Grows.refl c with
    roles := fun r R' e => by
      by_cases q : r = rid
      · subst q
        obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 e
        have : R' = R := by by_contra x; exact n ⟨(r, R'), by rw [u]; simp, rfl, x⟩
        simp [Chest.cast, List.lookup_cons, this]
      · simp [Chest.cast, List.lookup_cons, beq_false_of_ne q, e] }
section
variable [Bad]
theorem grows_does {ideal} (fl : ∀ i, i ∈ s.vault.fallen ↔ i ∈ G.corrupt) (hi : i ∉ G.corrupt) (x : Wish G) :
    Grows s.toChest (does W g true true ideal i x s).2.toChest := by
  have shut {j} (hj : j ∉ G.corrupt) : ¬ Opened s.vault.fallen (pairOf i j) := fun u => (opened_iff.1 u).elim (fun a => hi ((fl _).1 a)) fun a => hj ((fl _).1 a)
  have r := Grows.refl s.toChest
  cases x with
  | cts | context => exact { r with }
  | send u t j =>
    obtain ⟨a, b, e⟩ := posted_eq W g i s.toChest u t j
    rw [does_send, e]; cases s.sends.lookup _ <;> exact { r with }
  | flow j h rid out R =>
    have en := grows_enter (W := W) s.toChest i j h
    obtain ⟨a, b, e⟩ := s.toChest.enter_eq W i j h
    rw [does_flow]; dsimp only; split
    · exact en
    rename_i nb
    replace en := en.trans (grows_cast (rid := rid) (R := R) fun u => nb ⟨rfl, .inr (by rwa [e] at u)⟩)
    split
    · rename_i k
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
theorem grows_runs {ideal} (fl : ∀ i, i ∈ s.vault.fallen ↔ i ∈ G.corrupt) (hi : i ∉ G.corrupt) (p : Acts G α) (n : NoDraw p) :
    Grows s.toChest (runs W g true true ideal i p s).2.toChest := by
  induction p generalizing s with
  | ret a => exact .refl _
  | draw => exact n.elim
  | ask x k ih =>
    rw [runs_ask]
    refine (grows_does fl hi x).trans (ih _ (fun a => ?_) (n _))
    rw [(does_vault W g true true ideal i s x).1, ← fl]
    cases x with
    | old κ x => cases x <;> rfl
    | _ => rfl
theorem steady_runs (v : ∀ y ∈ s.opened, Opened s.vault.fallen y.1.1) (p : Acts G α) : Steady g s (lefts W g i p s).2 := by
  have k (s : Mid G) : let s' := (lefts W g i p s).2; s'.vault.keys = s.vault.keys ∧ s'.vault.fallen = s.vault.fallen ∧ s'.opened = s.opened ∧ s'.flows = s.flows := by
    induction p generalizing s with
    | ret a => exact ⟨rfl, rfl, rfl, rfl⟩
    | draw q k ih => exact ih _ s
    | ask x k ih =>
      obtain ⟨a, -, -, -, b, d, -⟩ := does_vault W g true true true i s x
      have := ih (does W g true true true i x s).1 (does W g true true true i x s).2
      have e : (noting s.vault i x).keys = s.vault.keys ∧ (noting s.vault i x).fallen = s.vault.fallen := by
        cases x with
        | old κ x => cases x <;> exact ⟨rfl, rfl⟩
        | _ => exact ⟨rfl, rfl⟩
      rw [a, b, d, e.1, e.2] at this; rw [lefts, runs_ask]; exact this
  exact .same v (k s).1 (k s).2.1 (k s).2.2.1 (k s).2.2.2 (holds_runs i p s).seen (holds_runs i p s).rks

/-! ## The books read the same values -/
theorem rights_own {b : Books W} (o R u σ) (h : ∀ rid p, u = .run rid p → (b.chest.names.lookup (rid, p)).isSome →
    rights g (shelved (.key rid p)) σ = .pure (cellAt g (.key rid p), σ)) :
    rights g (b.chest.own shelved extra true o R u) σ = .pure (ownAt g b.chest o R u, σ) := by
  obtain ⟨d, z, v, used⟩ := σ
  cases u with
  | run rid p =>
    simp only [Chest.own, ownAt, true_and]; split
    exacts [h rid p rfl (Option.isSome_iff_exists.2 ⟨_, ‹_ ∧ _›.1⟩), PMF.pure_map ..]
  | _ => exact PMF.pure_map ..
theorem rights_base (x : Spot G) (σ : Under G) : rights g (aid (.ask x)) σ = .pure (base g x, σ) := by
  obtain ⟨d, z, v, used⟩ := σ
  exact PMF.pure_map ..
theorem rights_value (z : Named G) (σ : Under G) : rights g (Chest.value extra z) σ = .pure (g.value z, σ) := by
  have one (x) : rights g (Chest.read extra x) σ = .pure (g.point x, σ) := by
    obtain ⟨d, z, v, used⟩ := σ; obtain ⟨k | n, y⟩ := x <;> exact PMF.pure_map ..
  exact (rights_then _ (one _)).trans ((rights_then _ (one _)).trans (rights_pure ..))
/-- The shelf gives the run keys of the pairs to which shown keys lead. -/
def Stocks (g : Fix G) (c : Chest G) (σ : Under G) : Prop := ∀ y z, c.route y = some z → ∀ rid, (c.names.lookup (rid, z.2)).isSome →
  rights g (shelved (.key rid z.2)) σ = .pure (cellAt g (.key rid z.2), σ)
theorem rights_keyed {b : Books W} (y u σ) (h : u matches .run .. → Stocks g b.chest σ) :
    rights g (b.ask (.keyed y u)) σ = .pure (keyedBy g b.chest y u, σ) := by
  unfold Books.ask Chest.ask Moves.Vault.ask keyedBy; dsimp only
  cases e : b.chest.route y with
  | none => exact rights_base ..
  | some z =>
    obtain ⟨d, x, v, used⟩ := σ
    cases u with
    | run rid n =>
      simp only [Option.elim, Chest.ownAt, ownBy, true_and]; split
      exacts [h rfl y z e rid (Option.isSome_iff_exists.2 ⟨_, ‹_ ∧ _›.1⟩), PMF.pure_map ..]
    | _ => exact PMF.pure_map ..
theorem rights_val {b : Books W} (e : Entered b.chest i j o) (R u σ)
    (h : ∀ rid p, u = .run rid p → ((b.chest.names.lookup (rid, p)).isSome → rights g (shelved (.key rid p)) σ = .pure (cellAt g (.key rid p), σ)) ∧ Stocks g b.chest σ) :
    rights g (b.under i j o R u) σ = .pure (valAt g b.chest i j o R u, σ) := by
  rw [Books.under, Chest.under_eq, e.found, valAt]
  have own := rights_own (b := b) o R u σ fun rid p q => (h rid p q).1
  cases entry b.chest i j o with
  | none => exact own
  | some z =>
    dsimp only [Option.elim]; split
    · exact own
    refine (rights_then _ (rights_value z σ)).trans ?_
    cases u
    exacts [rights_keyed _ (.run ..) σ fun _ => (h _ _ rfl).2, rights_keyed _ (.echo ..) σ nofun, rights_keyed _ (.mark ..) σ nofun]
/-- A call of the books for a stream under a run key, and for a late pad. -/
theorem rights_stream {b : Books W} (y n σ) : rights g (b.ask (.streams y n)) σ = .pure (streamAt g b.chest y n, σ) := by
  unfold Books.ask Chest.ask Moves.Vault.ask streamAt; dsimp only
  cases b.chest.flows.lookup _
  exacts [rights_base .., rights_pure ..]
theorem rights_pad (e : Entered c i j o) (R rid x σ) : rights g (c.padded W extra i j o R rid x) σ = .pure (padAt g c i j o R rid x, σ) := by
  have late (o x n) : rights g (c.late extra o rid x n) σ = .pure (lateAt g c o rid x n, σ) := by
    obtain ⟨d, z, v, used⟩ := σ
    unfold Chest.late lateAt; cases c.lates.lookup _
    exacts [PMF.pure_map .., rights_pure ..]
  rw [Chest.padded_eq, e.found, padAt]
  cases entry c i j o with
  | none => exact late ..
  | some z =>
    dsimp only [Option.elim]; split
    · exact late ..
    refine (rights_then _ (rights_value z σ)).trans ?_
    rw [Chest.more, padBy]; cases c.route _
    exacts [by obtain ⟨d, z, v, used⟩ := σ; exact PMF.pure_map .., late ..]
theorem stream_eq (y n) : s.askAt W g true true (.streams y n) = streamAt g s.toChest y n := by
  unfold Mid.askAt Mid.answer Chest.ask Moves.Vault.ask streamAt; dsimp only
  cases s.flows.lookup _ <;> rfl
theorem Fits.lit (h : Fits W g s K) {b : Books W} (e : b.chest = s.toChest) : Lit g b K := fun i j o R u en p n σ => by
  rw [h.val (e ▸ en) p fun _ _ q => by subst q; exact (n rfl).elim, ← e]
  exact rights_val en R u σ fun _ _ q => by subst q; exact (n rfl).elim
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
/-- The keys that falls have shown belong to ordered pairs with a fallen end. -/
def Unlocked (c : Chest G) : Prop := ∀ y ∈ c.opened, y.1.1.1 ≤ y.1.1.2 ∧ Opened c.vault.fallen y.1.1
theorem Unlocked.stocks (v : Unlocked c) {u} (st : Stocked (narrow g) c.names c.vault.fallen u) (d z used) : Stocks g c (d, z, u, used) := fun y x e rid n => by
  refine rights_shelved st n ?_ (route_opened (fun y m => (v y m).2) e) ..
  rcases Option.or_eq_some_iff.1 e with e | ⟨-, e⟩ <;> obtain ⟨x, f, q⟩ := Option.map_eq_some_iff.1 e <;> subst q
  · obtain ⟨a, -, m⟩ := List.mem_flatMap.1 (List.mem_of_find?_eq_some f)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 m
    exact min_le_max
  · exact (v x (List.mem_of_find?_eq_some f)).1
/-- The books read the run key of a pair with a fallen end, and the streams of a key run under it. -/
theorem Fits.runKey (h : Fits W g s K) (v : Unlocked s.toChest) {b : Books W} (ch : b.chest = s.toChest) {rid R u} (e : Entered s.toChest i j o) (op : Opened s.vault.fallen (pairOf i j))
    (st : Stocked (narrow g) s.names s.vault.fallen u) (d z used) :
    rights g (b.under i j o R (.run rid (pairOf i j))) (d, z, u, used) = .pure (K.tag i j o R (.run rid (pairOf i j)), d, z, u, used) := by
  rw [h.val e rfl fun _ _ q => by cases q; exact .inr op, ← ch]
  exact rights_val (ch ▸ e) _ _ _ fun _ _ q => by cases q; exact ⟨fun n => rights_shelved st (by rwa [ch] at n) min_le_max op .., ch ▸ v.stocks st d z used⟩
theorem Fits.flow (h : Fits W g s K) (v : Unlocked s.toChest) {b : Books W} (ch : b.chest = s.toChest) {rid R u} (e : Entered s.toChest i j o) (op : Opened s.vault.fallen (pairOf i j))
    (st : Stocked (narrow g) s.names s.vault.fallen u) (x d z used) : rights g (b.flow i j o R rid x) (d, z, u, used) =
      .pure (flowAt W g s.toChest i j o R rid (K.tag i j o R (.run rid (pairOf i j))) x, d, z, u, used) := by
  refine (rights_then _ (h.runKey v ch e op st ..)).trans ((rights_then _ (rights_stream ..)).trans ((rights_then _ (rights_pad (ch ▸ e) ..)).trans ?_))
  rw [flowAt, padded_eq e, ch]; exact rights_pure ..
theorem Both.Names.unlocked (h : w.Names) : Unlocked w.s.toChest := h.opened
theorem Both.Inv.runKey (h : w.Inv m) {rid R u} (e : Entered w.s.toChest i j o) (op : Opened w.s.vault.fallen (pairOf i j))
    (st : Stocked (narrow w.g) w.s.names w.s.vault.fallen u) (d z used) :
    rights w.g (w.B.under i j o R (.run rid (pairOf i j))) (d, z, u, used) = .pure (w.K.tag i j o R (.run rid (pairOf i j)), d, z, u, used) :=
  h.static.fits.runKey h.names.unlocked h.static.chest e op st ..
theorem Both.Static.lit (h : w.Static m) : Lit w.g w.B w.K := h.fits.lit h.chest
theorem Both.Names.veiled (h : w.Names) : Veiled w.s.toChest := fun z m => (h.named z m).1
theorem Both.Static.shut (h : w.Static m) (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) : ¬ Opened w.s.vault.fallen (pairOf i j) :=
  fun u => (opened_iff.1 u).elim (fun a => hi ((h.fallen _).1 a)) fun a => hj ((h.fallen _).1 a)
/-- Under a name of a pair with no fallen end the values are private. -/
theorem Veiled.own (v : Veiled c) (n : ¬ Opened c.vault.fallen (pairOf i j)) (R u) : valAt g c i j o R u = ownAt g c o R u := by
  unfold valAt
  cases f : entry c i j o with
  | none => rfl
  | some z =>
    obtain ⟨mz, rfl, rfl, -⟩ := entry_mem f
    exact if_pos (by by_contra q; exact n (v z mz (by simpa using q)))
/-- Two standing parties that hold one name read one private tag. -/
theorem Fits.hidden (h : Fits W g s K) (v : Veiled s.toChest) (n : ¬ Opened s.vault.fallen (pairOf i j)) (e : Entered s.toChest i j o) :
    (∀ R l a b x, pairOf a b = pairOf i j → K.tag i j o R (.mark l a b x) = extraAt g (.mark o l a b (nums o R a b) x)) ∧
    (∀ R a b v x, pairOf a b = pairOf i j → K.tag i j o R (.echo a b v x) = extraAt g (.echo o a b (marks o R a b) v x)) ∧
    ∀ rid, s.names.lookup (rid, pairOf i j) = some o → K.tag i j o ∅ (.run rid (pairOf i j)) = cellAt g (.key rid (pairOf i j)) :=
  ⟨fun R l a b x p => (h.val e (u := .mark l a b x) p nofun).trans (v.own n _ _), fun R a b y x p => (h.val e (u := .echo a b y x) p nofun).trans (v.own n _ _),
    fun rid q => (h.val e (u := .run rid _) rfl fun _ _ x => by cases x; exact .inl (Option.isSome_iff_exists.2 ⟨_, q⟩)).trans ((v.own n _ _).trans (if_pos ⟨q, rfl⟩))⟩
theorem Both.Inv.hidden (h : w.Inv m) (hi : i ∉ G.corrupt) (hj : j ∉ G.corrupt) (e : Entered w.s.toChest i j o) :
    (∀ R l a b v, pairOf a b = pairOf i j → w.K.tag i j o R (.mark l a b v) = extraAt w.g (.mark o l a b (nums o R a b) v)) ∧
    (∀ R a b v x, pairOf a b = pairOf i j → w.K.tag i j o R (.echo a b v x) = extraAt w.g (.echo o a b (marks o R a b) v x)) ∧
    ∀ rid, w.s.names.lookup (rid, pairOf i j) = some o → w.K.tag i j o ∅ (.run rid (pairOf i j)) = cellAt w.g (.key rid (pairOf i j)) :=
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
  f.back (grows_runs h.static.fallen hi p n) (steady_runs (fun y m => (h.names.opened y m).2) p)
end
/-- A name that a fall shows was read by a party of its run. -/
theorem flowing_origin [Bad] (h : w.Names) {x} (mx : x ∈ w.s.toChest.flowing j) :
    ∃ i' j' o', w.At i' o' o'.x.th [] ∧ ¬ isBatch o'.t ∧ (x.1, pairOf j x.2.1) = (o'.x.rid, pairOf i' j') ∧ x.2.2.1 = o'.ring j' := by
  have pr {u v k} (c : w.s.toChest.mate j (pairOf u v) = some k) : pairOf j k = pairOf u v := by
    rcases (mate_shut c).2 with c | c
    exacts [by rw [← pair_pair u v, c], by rw [← pair_pair u v, c, pair_comm]]
  rcases List.mem_append.1 mx with mx | mx <;> obtain ⟨z, mz, c⟩ := List.mem_filterMap.1 mx <;> obtain ⟨k, d, rfl⟩ := Option.map_eq_some_iff.1 c
  · obtain ⟨i', j', o', p₁, p₂, -, e, -⟩ := (h.truth z mz).2 fun u => by simp [Chest.mate, u] at d
    subst e; exact ⟨i', j', o', p₁, p₂, congrArg _ (pr d), rfl⟩
  · obtain ⟨i', j', o', p₁, p₂, -, e, -⟩ := (h.offs z mz).2 fun u => by simp [Chest.mate, u] at d
    subst e; exact ⟨i', j', o', p₁, p₂, congrArg _ (pr d), rfl⟩
/-- A fall keeps the values in the open, if it shows no key that was in use and no run key of another identifier. -/
theorem steady_fall (hG : G.Fit) (h : @Both.Inv (OnBytes.Core.at' w.s.vault.fallen) G W w m) (A : w.s.seen.Apart) (sd : (w.s.fellAt w.g true j).clashed = false)
    (cl : (w.s.fellAt w.g true j).Clean) : Steady w.g w.s (w.s.fellAt w.g true j) := by
  letI := OnBytes.Core.at' w.s.vault.fallen
  refine ⟨fun y m => (h.names.opened y m).2, fun z mz n => ?_, fun a b o rid R y op r ins m => ?_, List.Subset.refl _, List.subset_append_right ..⟩
  · by_contra q
    have := List.any_eq_false.1 (Bool.or_eq_false_iff.1 sd).2 (w.g.value z) (List.mem_map_of_mem (List.mem_filter.2 ⟨mz, by simp [n]⟩))
    exact this (decide_eq_true q)
  obtain ⟨t, nonces, mt, ok, ma, mb⟩ := ins
  have role {R'} (e : w.s.roles.lookup rid = some R') : R' = t.receivers := by
    obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 e
    obtain ⟨t', n', p, q⟩ := h.names.roles (rid, R') (by rw [u]; simp)
    exact q.trans (by rw [(Hashed.rid.inj (A.eq p mt)).1])
  suffices ∀ x : Party G × Party G, x = (a, b) ∨ x = (b, a) → streamAt w.g (w.s.fellAt w.g true j).toChest y (nums o R x.1 x.2) = streamAt w.g w.s.toChest y (nums o R x.1 x.2) from
    ⟨this _ (.inl rfl), this _ (.inr rfl)⟩
  intro x hx
  have f : (((w.s.toChest.flowing j).map (w.g.flows w.s.toChest.role j fun rid k => (w.g.extra (.flow rid j k), w.g.extra (.flow rid k j)))).flatten.map (·.1)).lookup
      (y, nums o R x.1 x.2) = none := List.lookup_eq_none_iff.2 fun z mz => bne_iff_ne.2 fun q => by
    obtain ⟨z', mz', rfl⟩ := List.mem_map.1 mz
    obtain ⟨l, ml, my⟩ := List.mem_flatten.1 mz'; obtain ⟨⟨rid', k, e, sure⟩, mx, rfl⟩ := List.mem_map.1 ml
    have shut := flowing_shut mx
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 my
    obtain ⟨q₁, q₂⟩ := Prod.mk.inj q
    obtain rfl : rid = rid' := cl _ (List.mem_append_right _ m) _ (List.mem_append_left _ (List.mem_map_of_mem mx)) q₁
    obtain ⟨i', j', o', at', nb, p, eh⟩ := flowing_origin h.names mx
    dsimp only at p eh
    obtain ⟨p₁, p₂⟩ := Prod.mk.inj p
    have fl := (at'.2.2.2.2.2 j').2
    rw [if_neg nb, at'.1, ← p₁, ← eh] at fl
    obtain ⟨⟨-, t', n', mt', -, ma', mb'⟩, -⟩ := fl
    obtain rfl := (Hashed.rid.inj (A.eq mt' mt)).1
    rw [show w.s.toChest.role rid = t'.receivers by rw [Chest.role, r]; exact role r, role r] at q₂
    have hv : v.1 = (i', j') ∨ v.1 = (j', i') := by
      have := pair_cases p₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mv
      rcases mv with rfl | rfl <;> rcases this with c | c <;> cases c <;> simp
    have := nums_inside (t := t') hG _ rfl (h := o) (h' := e) (a := x.1) (b := x.2) (a' := v.1.1) (b' := v.1.2)
      (by rcases hx with rfl | rfl; exacts [.inl ⟨everyone_sub ok ma, mb⟩, .inr ⟨everyone_sub ok ma, mb⟩])
      (by rcases hv with c | c <;> rw [c]; exacts [.inl ⟨everyone_sub ok ma', mb'⟩, .inr ⟨everyone_sub ok ma', mb'⟩]) q₂
    refine shut (p₂ ▸ opened_iff.2 ?_)
    have op' := opened_iff.1 op
    rcases hx with rfl | rfl <;> rcases hv with c | c <;> rw [c] at this <;> cases this <;> tauto
  simp only [streamAt, Mid.fellAt, Chest.fellAt, List.lookup_append, f, Option.or_none]
/-- The same for a fall. -/
theorem back_fall (hG : G.Fit) (h : @Both.Inv (OnBytes.Core.at' w.s.vault.fallen) G W w m) (A : w.s.seen.Apart) (sd : (w.s.fellAt w.g true j).clashed = false)
    (cl : (w.s.fellAt w.g true j).Clean) (f : Fits W w.g (w.s.fellAt w.g true j) K) : Fits W w.g w.s K :=
  f.back (s' := w.s.fellAt w.g true j) (grows_fell (g := w.g) w.s.toChest true j (fun rid k => (w.g.extra (.flow rid j k), w.g.extra (.flow rid k j)))
    fun u th => w.g.extra (.wide j u th)) (steady_fall hG h A sd cl)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
