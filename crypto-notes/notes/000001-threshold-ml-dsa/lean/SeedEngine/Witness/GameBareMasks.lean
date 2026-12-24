import SeedEngine.Witness.GameNoMask
import SeedEngine.Witness.GamePrivate
import SeedEngine.Main
/-! # Controls in the game: the masks of inputs and of kept places

The claim `HidesReal` rests on these masks. If parties leave out the mask of an input, the owner sends its private value as it is. If
they leave out the mask of a kept place, the messages of the honest parties add up to the value of its form. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting Proof.Promise
open scoped ENNReal

/-- The claim `HidesReal` for a variant. -/
def HidesRealWith (V : (G : Setting) → [G.Chosen] → G.Profile → Engine G) : Prop :=
  ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : G.Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking X b))) → A.Careful X M →
    statDist ((realWith X (V G X)).law (A.via (taking X false))) ((realWith X (V G X)).law (A.via (taking X true))) ≤
      2 * bound X N k link

theorem hidesRealWith_engine : HidesRealWith (fun _ _ X => engine X) ↔ HidesReal := Iff.rfl

section Tells
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

/-- The environment `A` meets all premises of `HidesReal` at counts for which the bound is under 1/100. Against the code `eng` its
event is sure in the first run and never comes in the second. -/
structure Tells (X : G.Profile) (M : G.Program → G.Matching) (eng : Engine G) (A : G.Testing Prop) : Prop where
  setting : G.Ok
  profile : X.Ok M
  unlinked : ∀ x y, X.parse x = some y → ¬ y.prog.Linked
  careful : A.Careful X M
  small : ∃ (N : Counts) (k : ℕ), (∀ b, N.Bound (A.via (taking X b))) ∧ 1 ≤ k ∧ (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) ∧
    2 * bound X N k 0 < 1 / 100
  first : (realWith X eng).law (A.via (taking X false)) True = 1
  second : (realWith X eng).law (A.via (taking X true)) True = 0

/-- The claim fails for the variant. -/
theorem Tells.not_hides {V : (G : Setting) → [G.Chosen] → G.Profile → Engine G} {A : G.Testing Prop} (h : Tells X M (V G X) A) :
    ¬ HidesRealWith V := fun k => by
  obtain ⟨N, n, b, one, res, lt⟩ := h.small
  have a := k G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ A N b h.careful
  have c := abs_apply_sub_le ((realWith X (V G X)).law (A.via (taking X false))) ((realWith X (V G X)).law (A.via (taking X true))) True
  rw [h.first, h.second] at c
  have := (c.trans a).trans_lt lt
  norm_num at this

/-- Against the true code the same environment has an advantage under 1/100. -/
theorem Tells.true_code {eng : Engine G} {A : G.Testing Prop} (h : Tells X M eng A) :
    statDist ((real X).law (A.via (taking X false))) ((real X).law (A.via (taking X true))) < 1 / 100 :=
  let ⟨N, n, b, one, res, lt⟩ := h.small
  (hidesReal G h.setting X M h.profile n 0 one res (.inr h.unlinked) _ A N b h.careful).trans_lt lt

theorem unsure {eng : Engine G} {A : Prog G.Call (Call.Ans G) Prop}
    (h : ∀ t, Runs eng A (begin t) (fun _ => none) fun a _ _ => ¬ a) : (realWith X eng).law A True = 0 := by
  rw [Env.law_true]
  refine le_antisymm (mean_le _ fun u hu => mean_le _ fun r hr => (ind_neg ?_).le) zero_le
  obtain ⟨t, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).1 hu
  obtain ⟨T, hT, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hT
  exact (h t).support r hr
end Tells

/-- The program with no mask at the places that meet `T`. -/
def stripped {G : Setting} (T : G.Program → G.Place → Prop) (P : G.Program) : G.Program :=
  { P with mask := fun p t => if T P p then 0 else P.mask p t }

/-- The profile in which these masks are left out. -/
abbrev unmasking {G : Setting} (T : G.Program → G.Place → Prop) (X : G.Profile) : G.Profile :=
  { X with parse := fun x => (X.parse x).map fun y => { y with prog := stripped T y.prog } }

/-- The place is an input. -/
def IsInput {G : Setting} (P : G.Program) (p : G.Place) : Prop := ∃ j value, P.role p = .input j value

/-- The place is kept. -/
def IsKept {G : Setting} (P : G.Program) (p : G.Place) : Prop := ∃ S φ, P.role p = .kept S φ

/-- **No masks at inputs.** Parties run each program with these masks left out. -/
def noInputMask (G : Setting) [G.Chosen] (X : G.Profile) : Engine G := engine (unmasking IsInput X)

/-- **No masks at kept places.** Parties run each program with these masks left out. -/
def noKeptMask (G : Setting) [G.Chosen] (X : G.Profile) : Engine G := engine (unmasking IsKept X)

namespace NoInputMask
open Small Private

/-- The profile of the program with one input of holder 1. -/
abbrev X : G.Profile := profile fun _ => input none

/-- A call that is handed on. -/
abbrev on' (c : G.Call) : G.Testing (Call.Ans G c) := call (R := Two (Call.Ans G) (Pick.Ans G)) (.inl c)

/-- What a party sends at the place. -/
def term : G.Sent → Z
  | .round m => m (.prog ())
  | _ => 0

/-- Holder 1 starts with one of the values 0 and 1, and sends its first round. The event: its message is zero. -/
def attack : G.Testing Prop := do
  let _ ← on' (.fix fun _ => zero)
  let a : Option Dg ← on' (.draw 1)
  let b : Option Dg ← on' (.draw 2)
  let _ ← call (R := Two (Call.Ans G) (Pick.Ans G)) (.inr (.inr (Private.choice (Shown.request a b))))
  let u : Option (Dg × (Fin 4 → G.Mac)) ← on' (.start 2 (Shown.request a b) 0)
  let s : G.Sent ← on' (.join 1 1 ((u.map fun r => r.2 1).getD 0) fun _ => ())
  pure (term s = 0)

theorem fair (x) : (Private.choice x).Fair X := (Private.hidden.2.2.2.1 x).1

/-- The request that a name holds in the variant. -/
abbrev req (n : Name) : G.Request := ⟨stripped IsInput (input none), n.salt, fun _ _ => n.source⟩

/-- The owner sends its private value. -/
theorem term_eq (K : G.Live) (n : Name) (rid : Dg) (hr : K.req = req n) (hv : K.view = ⟨rid, []⟩) (t : G.Table) :
    term (sending (unmasking IsInput X) K t 1 ()).1 = K.priv := by
  have lt : K.view.len < K.req.prog.last := by rw [hr, hv]; simp [Program.last, Program.span, View.len, stripped]
  have yes : IsInput (input none) () := ⟨_, _, rfl⟩
  rw [sending, if_pos lt]
  obtain ⟨y, priv, vals, car, las, view, sent, got⟩ := K
  cases hr
  cases hv
  simp [term, Live.message, Program.when, Program.owner, View.len, stripped, yes, Program.listed, Program.masked, Program.own,
    Points.at, without]

theorem plays (b : Bool) (t : G.Table) : Runs (noInputMask G X) (attack.via (taking X b)) (begin t) (fun _ => none)
    fun a _ _ => a ↔ (b.toNat : Z) = 0 := by
  simp only [attack, on', via_bind, via_call, taking, if_pos (fair _)]
  refine runs_call.2 (ends_fix (X := unmasking IsInput X) ?_)
  dsimp only [begin, Option.getD]
  refine runs_call.2 (ends_draw (X := unmasking IsInput X) (by decide) rfl fun a => ?_)
  dsimp only
  refine runs_call.2 (ends_draw (X := unmasking IsInput X) (by decide) rfl fun a' => ?_)
  dsimp only
  refine runs_call.2 (ends_start (X := unmasking IsInput X) (y := req _) rfl
    ⟨by simp [stripped, Private.choice], by simp [Shown.request, Private.choice], trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩
    fun rid T₁ k₁ _ => ?_)
  dsimp only
  refine runs_call.2 (ends_start (X := unmasking IsInput X) (y := req _) rfl
    ⟨by simp [stripped], by simp [Shown.request, Private.choice], trivial, fun _ l => l.elim, nofun, fun _ _ _ _ _ _ => rfl⟩
    fun rid' T₂ k₂ g₂ => ?_)
  dsimp only
  obtain rfl := g₂.eq k₁ k₂
  refine runs_call.2 (ends_join (X := unmasking IsInput X) (by simp [put, Private.choice]; rfl) rfl ?_ ?_)
  · dsimp only [Option.map, Real.table, Option.getD, opening]
    rw [if_pos (by simp [stripped]), show (stripped IsInput (input none)).targets.erase 1 = {0, 2} by
      ext j; fin_cases j <;> simp [stripped], sum_pair (by decide), join_mix t rid' 0, if_neg (by decide), zero_add]
  show term _ = 0 ↔ _
  rw [term_eq _ _ rid' rfl rfl]
  rfl

/-- **Without the masks of inputs,** the first message shows which of two private values a party holds. -/
theorem control : Tells X matching (noInputMask G X) attack where
  setting := ok
  profile := profile_ok fun _ => good none
  unlinked x y e := by obtain rfl := Option.some.inj e; simp [Program.Linked]
  careful := .inl (by simp [attack, on', Prog.Calls, call, bind, Prog.bind, pure])
  small := by
    have calls (b) : (attack.via (taking X b)).Calls (fun _ => true) 40 := by
      simp only [attack, on', via_bind, via_call, taking, if_pos (fair _)]
      simp [Prog.Calls, call, bind, Prog.bind, pure, Prog.via]
    refine ⟨⟨40, 40, 40, 40, 40⟩, q, fun b => by
      refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact (calls b).of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (G.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  first := sure fun t => (plays false t).mono fun _ _ _ k => k.2 (by simp)
  second := unsure fun t => (plays true t).mono fun _ _ _ k e => by simpa using k.1 e

/-- The claim fails for this variant. -/
theorem fails : ¬ HidesRealWith noInputMask := control.not_hides

end NoInputMask

namespace NoKeptMask
open Small Lasting
open NoMask (points points_share points_zero term quiet')

/-- The profile of the program whose one place keeps a lasting wire. -/
abbrev X : L.Profile := Lasting.profile false

/-- A call that is handed on. -/
abbrev on' (c : L.Call) : L.Testing (Call.Ans L c) := call (R := Two (Call.Ans L) (Pick.Ans L)) (.inl c)

/-- The offer of the values 0 and 1. -/
def offer : L.Offer := ⟨(), (), fun c => c.toNat, fun c => points c.toNat⟩

theorem fair : offer.Fair := ⟨fun _ => ⟨trivial, points_share _⟩, fun j hj => by
  obtain rfl := mem_singleton.1 hj
  exact (points_zero _).trans (points_zero _).symm⟩

/-- The request with the salts of holders 1, 2 and 3. -/
def request (a b c : Option Dg) : Name :=
  ⟨false, fun j => if j = 1 then a.getD default else if j = 2 then b.getD default else c.getD default, default, default, false⟩

/-- The MAC toward `j` in the answer to a start. -/
def mac (o : Option (Dg × (Fin 4 → L.Mac))) (j : Fin 4) : L.Mac := (o.map fun r => r.2 j).getD 0

/-- One of the values is stored. The honest holders form a name, and holders 1 and 2 send their first round. The event: their
messages add up to zero. -/
def attack : L.Testing Prop := do
  let _ ← call (R := Two (Call.Ans L) (Pick.Ans L)) (.inr (.inl offer))
  let _ ← on' (.fix fun _ => NoMask.zero)
  let a : Option Dg ← on' (.draw 1)
  let b : Option Dg ← on' (.draw 2)
  let c : Option Dg ← on' (.draw 3)
  let o : Option (Dg × (Fin 4 → L.Mac)) ← on' (.start 1 (request a b c) 0)
  let u : Option (Dg × (Fin 4 → L.Mac)) ← on' (.start 2 (request a b c) 0)
  let w : Option (Dg × (Fin 4 → L.Mac)) ← on' (.start 3 (request a b c) 0)
  let s : L.Sent ← on' (.join 1 1 (mac u 1 + mac w 1) fun _ => ())
  let s' : L.Sent ← on' (.join 2 1 (mac o 2 + mac w 2) fun _ => ())
  pure (term s + term s' = 0)

/-- The request that a name holds in the variant. -/
abbrev req (n : Name) : L.Request := ⟨stripped IsKept (Lasting.prog false), n.salt, fun _ _ => n.source⟩

theorem sum_join (t : L.Table) (rid : Dg) (n : Name) {i j : Fin 4} (h : i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 1) :
    (if i ∈ (req n).prog.targets ∧ i ≠ j then (t.mix NoMask.zero).join rid j i else 0) +
      (if i ∈ (req n).prog.targets ∧ i ≠ 3 then (t.mix NoMask.zero).join rid 3 i else 0) =
      ∑ l ∈ (req n).prog.targets.erase i, (t.mix NoMask.zero).join rid l i := by
  have z : (t.mix NoMask.zero).join rid 0 i = 0 := if_neg fun k => (quiet'.1 k).1 rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos (by simp [stripped]), if_pos (by simp [stripped]),
      show (req n).prog.targets.erase 1 = {0, 2, 3} by ext j; fin_cases j <;> simp [stripped],
      sum_insert (by decide), sum_pair (by decide), z, zero_add]
  · rw [if_pos (by simp [stripped]), if_pos (by simp [stripped]),
      show (req n).prog.targets.erase 2 = {0, 1, 3} by ext j; fin_cases j <;> simp [stripped],
      sum_insert (by decide), sum_pair (by decide), z, zero_add]

/-- The message of a sender is its weighted point and its pads. -/
theorem term_eq (K : L.Live) (n : Name) (rid : Dg) (hr : K.req = req n) (hv : K.view = ⟨rid, []⟩) (t : L.Table) {j : Fin 4}
    (hj : j ≠ 3) : term (sending (unmasking IsKept X) K t j ()).1 = res.pts.weight (res.slot ()) {0, 1, 2} j * K.las () () +
      ∑ l ∈ ({0, 1, 2} : Finset (Fin 4)).erase j, signed j l (t.pad 1 rid s(j, l) (.prog ())) := by
  have lt : K.view.len < K.req.prog.last := by rw [hr, hv]; simp [Program.last, Program.span, View.len, stripped]
  have mem : j ∈ ({0, 1, 2} : Finset (Fin 4)) := by fin_cases j <;> simp at hj ⊢
  have yes : IsKept (Lasting.prog false) () := ⟨_, _, rfl⟩
  rw [sending, if_pos lt]
  obtain ⟨y, priv, vals, car, las, view, sent, got⟩ := K
  cases hr
  cases hv
  simp [term, Live.message, Live.padded, Program.when, Program.owner, Program.senders, View.len, View.now, stripped, mem, yes,
    Program.cut, Program.term, Program.privately, padding, Program.form, Program.linear, Program.masked, Program.wire,
    Lasting.wire, Points.at, Points.point, weights, Live.world, Spot.IsBundle]

theorem plays (b : Bool) (t : L.Table) : Runs (noKeptMask L X) (attack.via (taking X b)) (begin t) (fun _ => none)
    fun a _ _ => a ↔ (b.toNat : Z) = 0 := by
  obtain ⟨v, hv⟩ : ∃ v : Z, v = b.toNat := ⟨_, rfl⟩
  have stored : Store.put (G := L) (fun _ _ => none) () () v (points v) = fun _ _ => some (v, points v) := by
    rw [Store.put, if_pos ⟨rfl, trivial, points_share v⟩]
    funext _ _
    simp
  simp only [attack, on', via_bind, via_call, taking, if_pos fair]
  rw [← hv]
  refine runs_call.2 (ends_pure.2 ?_)
  dsimp only [begin]
  rw [show Store.put (G := L) (fun _ _ => none) offer.s offer.l (offer.v b) (offer.y b) = fun _ _ => some (v, points v) by
    subst hv; exact stored]
  refine runs_call.2 (ends_fix (X := unmasking IsKept X) ?_)
  dsimp only [Option.getD]
  refine runs_call.2 (ends_draw (X := unmasking IsKept X) (by decide) rfl fun a => ?_)
  dsimp only
  refine runs_call.2 (ends_draw (X := unmasking IsKept X) (by decide) rfl fun a' => ?_)
  dsimp only
  refine runs_call.2 (ends_draw (X := unmasking IsKept X) (by decide) rfl fun a'' => ?_)
  dsimp only
  refine runs_call.2 (ends_start (X := unmasking IsKept X) (y := req _) rfl
    ⟨by simp [stripped], by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid T₁ k₁ _ => ?_)
  dsimp only
  refine runs_call.2 (ends_start (X := unmasking IsKept X) (y := req _) rfl
    ⟨by simp [stripped], by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid' T₂ k₂ g₂ => ?_)
  dsimp only
  obtain rfl := g₂.eq k₁ k₂
  refine runs_call.2 (ends_start (X := unmasking IsKept X) (y := req _) rfl
    ⟨by simp [stripped], by simp [request], trivial, fun _ _ _ => by simp, nofun, fun _ _ _ _ _ _ => rfl⟩ fun rid T₃ k₃ g₃ => ?_)
  dsimp only
  obtain rfl := g₃.eq k₂ k₃
  refine runs_call.2 (ends_join (X := unmasking IsKept X) (by simp [put]; rfl) rfl ?_ ?_)
  · dsimp only [mac, Option.map, Real.table, Option.getD, opening]
    convert sum_join t rid (request (some a) (some a') (some a'')) (.inl ⟨rfl, rfl⟩)
  dsimp only
  refine runs_call.2 (ends_join (X := unmasking IsKept X) (by simp [put]; rfl) rfl ?_ ?_)
  · dsimp only [mac, Option.map, Real.table, Option.getD, opening]
    convert sum_join t rid (request (some a) (some a') (some a'')) (.inr ⟨rfl, rfl⟩)
  show term _ + term _ = 0 ↔ _
  rw [term_eq _ _ rid rfl rfl _ (by decide), term_eq _ _ rid rfl rfl _ (by decide)]
  have all := Proof.interpolates _ _ res.pts (res.slot ()) {0, 1, 2} 1 _ v (by decide) ((points_share v).subset (Set.subset_univ _))
  rw [sum_insert (by decide), sum_pair (by decide), points_zero, mul_zero, zero_add] at all
  have z (l : Fin 4) : (t.mix NoMask.zero).pad 1 rid s(l, 0) = 0 := if_neg fun k => (quiet'.1 k).2 rfl
  rw [show ({0, 1, 2} : Finset (Fin 4)).erase 1 = {0, 2} by decide, show ({0, 1, 2} : Finset (Fin 4)).erase 2 = {0, 1} by decide,
    sum_pair (by decide), sum_pair (by decide)]
  dsimp only [Real.table, Option.getD]
  rw [z, z, Sym2.eq_swap (a := 2)]
  refine Eq.congr_left (Eq.trans ?_ all)
  simp [signed, opening, Store.at]
  ring

/-- **Without the masks of kept places,** the messages show which of two lasting values is stored. -/
theorem control : Tells X (fun _ => Lasting.matching) (noKeptMask L X) attack where
  setting := Lasting.ok
  profile := {
    good := fun x y e => by
      obtain rfl := Option.some.inj e
      refine ⟨Lasting.good, (card_union_le _ _).trans (add_le_add (a := _) (b := 4) (d := 1) (card_image_le.trans (card_le_univ _))
        (card_le_one.2 fun a ha b hb => ?_))⟩
      obtain ⟨_, _, -, rfl⟩ := (mem_filter.1 ha).2
      obtain ⟨_, _, -, rfl⟩ := (mem_filter.1 hb).2
      rfl
    two := show 2 ≤ 5 by decide
    used := singleton_nonempty _
    rowed := Subset.refl _ }
  unlinked x y e := by obtain rfl := Option.some.inj e; exact Lasting.not_linked
  careful := .inl (by simp [attack, on', Prog.Calls, call, bind, Prog.bind, pure])
  small := by
    have calls (b) : (attack.via (taking X b)).Calls (fun _ => true) 40 := by
      simp only [attack, on', via_bind, via_call, taking, if_pos fair]
      simp [Prog.Calls, call, bind, Prog.bind, pure, Prog.via]
    refine ⟨⟨40, 40, 40, 40, 40⟩, q, fun b => by
      refine ⟨?_, ?_, ?_, ?_, .taken ?_⟩ <;> exact (calls b).of_le fun _ _ => rfl, by decide,
      fun c hc => by rw [mem_singleton.1 hc]; exact residues_Z.ge, ?_⟩
    simp only [bound, Counts.all, Counts.calls, Profile.perCall, sum_singleton, Fintype.card_fin, card_Dg, ZMod.card, parts]
    rw [show residues (L.ring (.odd ())).Λ = q from residues_Z]
    norm_num
  first := sure fun t => (plays false t).mono fun _ _ _ k => k.2 (by simp)
  second := unsure fun t => (plays true t).mono fun _ _ _ k e => by simpa using k.1 e

/-- The claim fails for this variant. -/
theorem fails : ¬ HidesRealWith noKeptMask := control.not_hides

end NoKeptMask
end SeedEngine.Witness
