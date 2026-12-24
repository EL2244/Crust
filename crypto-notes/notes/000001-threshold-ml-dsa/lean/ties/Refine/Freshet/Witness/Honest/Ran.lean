import Refine.Freshet.Witness.Honest.Greets
import Refine.Freshet.Witness.Honest.Invites
import Refine.Freshet.Witness.Honest.Values
import Refine.Freshet.Witness.Honest.Lays
import Refine.Freshet.Witness.Honest.Checks
import Refine.Freshet.Witness.Honest.Spares
import Refine.Freshet.Witness.Honest.Shows
import Refine.Freshet.Witness.Honest.Plans
import Refine.Freshet.Witness.Honest.Tables
import Refine.Freshet.Witness.Honest.Holds
import Refine.Freshet.Witness.Honest.Votes
import Refine.Freshet.Witness.View.Votes
/-! # The honest run on the specification -/
noncomputable section
namespace Refine.Freshet.Prepare.Honest
open Common Rust Spec Classical
open Refine.RangeKeys.Spec (cut pack seedBytes)
variable {O : Oracles} {g : Group} {u : Inputs}

/-- The run that the inputs give. -/
def runOf (O : Oracles) (g : Group) (u : Inputs) : Run := ⟨O, g, u.S, shapeOf u.sh, fun l => bytes (u.lasting l).val,
  fun l k => bytes (u.seed l k).val, bytes u.salt.val, u.sign, u.shifts.val, u.count.val⟩
theorem fair_of (hs : Lawful O g) (h : Fair g u) : (runOf O g u).Fair :=
  ⟨hs, h.ok, h.rising, h.quorum, h.fits, h.shifts, h.count, by simp [runOf]⟩
/-- All facts on a run whose dealings are sealed and reach their receivers. -/
structure Facts [Lock] (R : Run) : Prop where
  (greets : R.Greets) (invites : R.Invites) (values : R.Values) (lays : R.Lays) (checks : R.Checks) (spares : R.Spares)
  (shows : R.Shows) (plans : R.Plans) (tables : R.Tables) (holds : R.Holds) (votes : R.Votes)
theorem facts [Lock] {R : Run} (h : R.Deals) : Facts R :=
  have G := greets h.toFair; have I := invites h.toJoins G; have V := values h.toFair; have L := lays h.toFair
  have C := checks h G I V; have P := plans h G V L C; have T := tables h V L C
  ⟨G, I, V, L, C, spares h G V C, shows h V C, P, T, holds h V L P T, votes h V L T⟩

theorem ends_iff {β : Type} {s : Except Spec.Abort β} {b : β} {c : Prop} [Decidable c]
    (hs : s = if c then .ok b else .error .Signature) : s ≠ .error .Signature ↔ c := by
  rw [hs]; split <;> simp [*]
theorem foldl_same {σ ι : Type} {f : σ → ι → σ} {x : σ} (S : List ι) (h : ∀ i, f x i = x) : S.foldl f x = x := by
  induction S with
  | nil => rfl
  | cons a S ih => rw [List.foldl_cons, h, ih]
theorem foldlM_congr {m : Type → Type} [Monad m] {σ ι : Type} {f f' : σ → ι → m σ} {S : List ι} (h : ∀ i ∈ S, ∀ x, f x i = f' x i)
    (x : σ) : S.foldlM f x = S.foldlM f' x := by
  induction S generalizing x with
  | nil => rfl
  | cons a S ih =>
    rw [List.foldlM_cons, List.foldlM_cons, h a List.mem_cons_self]
    exact congrArg _ (funext fun y => ih (fun i hi => h i (List.mem_cons_of_mem _ hi)) y)
theorem examined_eq {R : Run} (h : R.Spares) : (List.range R.S.length).map (R.judging.examine R.O R.g) = R.examined :=
  List.ext_getElem (by simp [Run.examined]) fun j h1 h2 => by
    rw [List.getElem_map, List.getElem_range, h.examine j (by simpa using h1), getElem!_pos _ j h2]
theorem entries_eq {R : Run} (h : R.Tables) : (List.range (R.tabling.nonces R.g)).map (R.tabling.entry R.O R.g · R.shifts) =
    (List.range R.supply).map fun v => (R.entry v).bytes := by
  rw [h.nonces]; exact List.map_congr_left fun v hv => (h.entry v (List.mem_range.1 hv)).1

theorem ran [Lock] (hs : Lawful O g) (hf : Fair g u) {given : Prop → Prop → Prop} {A : Prop}
    (join : ∀ c r : Prop, (c → r) → (A → c) → given c r) (hA : A → (runOf O g u).Vouches) {last : Ended → Prop}
    (fin : (runOf O g u).Vouches → last (runOf O g u).ended) : Ran O g u given last := by
  have fair := fair_of hs hf
  set R := runOf O g u with hR
  have mem : ∀ l ∈ u.S, l ∈ g.s.parties := fun l hl => rising_mem hf.rising hl
  have G := greets fair
  have i₁ := fun l hl => ends_iff (G.hello l hl)
  refine join _ _ (fun c₁ => ?_) fun a l hl => (i₁ l hl).2 ((hA a).once l hl)
  replace c₁ := fun l hl => (i₁ l hl).1 (c₁ l hl)
  refine ⟨fun l => (R.greeted l, R.life l), fun l hl => (G.hello l hl).trans (if_pos (c₁ l hl)),
    fun l => (R.joined l, R.joinKeys l, R.joinBody l), G.join, join _ _ (fun c₂ => ?_) fun a => (hA a).join⟩
  have joins : R.Joins := ⟨fair, c₁, c₂⟩
  have I := invites joins G
  have i₃ := fun l hl => ends_iff (I.seal l hl)
  refine ⟨(R.opened, R.all R.invite), I.opens, R.drawn, fun l hl => ?_, join _ _ (fun c₃ => ?_) fun a l hl => (i₃ l hl).2 ((hA a).sealed l hl)⟩
  · exact (congrArg (Joined.draw O g _ · _ _) (on_mem fair.rising R.invite [] hl)).trans (I.draw l hl)
  replace c₃ := fun l hl => (i₃ l hl).1 (c₃ l hl)
  have ct : ∀ i ∈ u.S, ∀ l ∈ u.S, l ≠ i → (R.drawn i).keys.ciphertexts[l - 1]! = (R.capsule i l).1 ∧
      (R.drawn i).keys.secrets[l - 1]! = R.secret i l := fun i _ l hl ne =>
    ⟨(on_at _ _ (mem l hl)).trans (if_pos (Run.mem_rest.2 ⟨hl, ne⟩)), parties_at _ (mem l hl)⟩
  refine ⟨fun l => (R.taken [l] l, R.deal l), fun l hl => (I.seal l hl).trans (if_pos (c₃ l hl)),
    join _ _ (fun c₄ => ?_) fun a i hi l hl ne => ?_⟩
  swap
  · rw [(ct i hi l hl ne).1, (ct i hi l hl ne).2]; exact (hA a).decaps i hi l (Run.mem_rest.2 ⟨hl, ne⟩)
  have deals : R.Deals := ⟨joins, c₃, fun i hi l hl => by
    obtain ⟨hl, ne⟩ := Run.mem_rest.1 hl
    have := c₄ i hi l hl ne
    rwa [(ct i hi l hl ne).1, (ct i hi l hl ne).2] at this⟩
  obtain ⟨-, -, V, L, C, S, -, P, T, H, -⟩ := facts deals
  have pc : ∀ i, ∀ l ∈ u.S, (R.deal i).parcels[l - 1]! = R.parcel i l := fun i l hl => parties_at _ (mem l hl)
  beta_reduce
  extract_lets c₃ parcel
  have e₃ : c₃ = R.checking := C.takes
  clear_value c₃
  subst e₃
  refine ⟨fun i hi l hl ne => ?_, fun l => (R.checked l, R.verdicts), fun l hl => ?_, (R.counted, R.dealReq), ?_,
    fun l => (R.echoed l, (R.links l).echo O R.dealt), C.echo,
    fun l => (R.spared l, R.spareReply l, g.s.parties.map (R.covered l)), S.spares, R.judging, S.opens, ?_⟩
  · simp only [parcel, pc i l hl]; exact C.fits i hi l hl ne
  · beta_reduce
    rw [foldlM_congr (f' := fun (x : Dealt) i => Prod.snd <$> x.take O g i (R.front i) (R.parcel i l)) fun i hi x => by
      simp only [parcel, pc i l hl]; rw [show R.checking.fronts[i - 1]! = R.front i from on_mem fair.rising _ _ hi]]
    exact (congrArg _ (C.receives l hl)).trans (congrArg Except.ok (C.check l))
  · exact (congrArg (Checking.count O g · _) (foldl_same u.S C.judge)).trans C.count
  have es : (List.range R.counted.dealers.length).map (R.judging.examine O g) = R.examined := examined_eq S
  simp only [es]
  refine ⟨(R.planned, R.planReq), P.plan, fun l => (R.planEchoed l, (R.links l).echo O R.planDigest), P.echo,
    fun l => (R.final l, pack (R.opening l)), P.opens, R.tabling, P.tabling, (R.table, R.lastReq), ?_, R.done, fun l hl => ?_,
    join _ _ (fun c₉ => ?_) fun a => (hA a).vouch⟩
  · exact (congrArg _ (entries_eq T)).trans T.close
  · beta_reduce
    rw [show among g u (fun i => (g.s.parties.map (R.covered i))[l - 1]!) = R.all (R.covered · l) from
      on_congr (R := R) _ fun i _ => parties_at _ (mem l hl)]
    exact H.vouch l hl
  have vouches : R.Vouches := ⟨deals, c₉⟩
  exact ⟨R.card, (cards vouches T).card, fin vouches⟩

/-! ## The end of the run -/
variable [Lock] {R : Run}
theorem ended_lot (V : R.Values) (i : ℕ) {a : ℕ} (ha : a < R.sh.lots R.g) : R.ended.lot R.O R.g i a = (R.lot i a).x := by
  rw [Run.lot, ← V.seeds i a ha, V.zero]; rfl
theorem ended_key (V : R.Values) (L : R.Lays) {κ : ℕ} (hκ : κ < R.sh.keys) : R.ended.key R.O R.g κ = R.key κ :=
  congrArg List.sum (List.map_congr_left fun i hi => by
    have := L.keyLot i κ hκ
    rw [show R.ended.tabling.planned.counted.sorted[i - 1]! = R.lots i from (V.sorted i).2 (L.makers.2.2.2 hi)]
    exact ended_lot V i (by unfold Shape.lots; exact Nat.lt_add_right _ (Nat.lt_add_right _ this)))
theorem ended_spun (V : R.Values) (L : R.Lays) {v : ℕ} (hv : v < R.supply) : R.ended.spun R.O R.g v = R.nonce v :=
  List.map_congr_left fun j hj => Prod.ext rfl (ended_lot V _ (L.spot v hv j (Nat.lt_succ_iff.1 (List.mem_range.1 hj))).2.2)
omit [Lock] in
theorem supply_pos (h : R.Fair) (L : R.Lays) : 0 < R.supply := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := h.sizes
  have v := L.sizes.1
  have k : 1 ≤ R.sh.kept R.g := (Nat.le_div_iff_mul_le (by omega)).2 (by
    have : 0 < R.sh.views * (R.g.s.f + 1) := Nat.mul_pos v (Nat.succ_pos _); omega)
  exact lt_min v (Nat.div_pos (le_trans (by omega) (Nat.le_mul_of_pos_right _ k)) (Nat.succ_pos _))
omit [Lock] in
theorem supply_ge (sh : Shape) (g : Group) {p : ℕ} (hn : 0 < g.s.n) (hp : p ≤ g.s.n) : sh.views * p / g.s.n ≤ sh.nonces g p := by
  refine le_min (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp)) ?_
  rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  have k : sh.views * (g.s.f + 1) ≤ sh.kept g * g.s.n := by
    have := Nat.lt_div_mul_add (a := sh.views * (g.s.f + 1) + g.s.n - 1) hn
    unfold Shape.kept; omega
  refine Nat.le_of_mul_le_mul_right (c := g.s.n) ?_ hn
  calc sh.views * p / g.s.n * (g.s.f + 1) * g.s.n = sh.views * p / g.s.n * g.s.n * (g.s.f + 1) := by ring
    _ ≤ sh.views * p * (g.s.f + 1) := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = p * (sh.views * (g.s.f + 1)) := by ring
    _ ≤ p * (sh.kept g * g.s.n) := Nat.mul_le_mul_left _ k
    _ = p * sh.kept g * g.s.n := by ring
theorem passed (h : (runOf O g u).Vouches) : (runOf O g u).ended.Passed O g u := by
  obtain ⟨-, -, V, L, -, -, -, -, T, -, -⟩ := facts h.toDeals
  refine ⟨fun _ _ => rfl, ⟨(List.map_map ..).trans (List.map_id _), fun x hx => ?_⟩, ⟨L.order, rfl⟩, ⟨fun _ _ => rfl, rfl⟩,
    ⟨List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (rising_nodup L.makers.2.1) L.makers.2.2.2) L.makers.2.1.1 h.rising.1,
    L.makers.1⟩, ?_, fun v hv => ?_,
    ⟨supply_pos h.toFair L, supply_ge _ g (Nat.lt_of_lt_of_le (by norm_num) h.ok.1) (rising_length h.rising), L.supply.2⟩,
    (cards h T).check.1⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact ⟨rfl, rfl, rfl⟩
  · exact congrArg (Shape.terms _) (List.flatMap_congr fun κ hκ =>
      congrArg (fun k => (PK.of g.a (image g.a.2 k)).encode) (ended_key V L (List.mem_range.1 hκ)).symm)
  · have := T.reads v hv
    by_cases c : v < (runOf O g u).supply
    · rw [if_pos c] at this
      rw [Ended.rounded, show (runOf O g u).ended.spun O g v = _ from ended_spun V L c]
      exact (if_pos c).mpr this.1
    · rw [if_neg c] at this
      exact (if_neg c).mpr this
omit [Lock] in
theorem needsQuorum : NeedsQuorum := by
  rintro _ O g u last ⟨-, x₁, -, x₂, -, -, c₂, h, -⟩
  unfold Checking.new at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i _ c
  refine (Nat.le_of_not_lt c).trans (List.Subperm.length_le (List.subperm_of_subset ((rising_nodup (parties_rising g.s)).filter _) ?_))
  intro l hl
  obtain ⟨m, k⟩ := List.mem_filter.1 hl
  by_contra n
  have e (x : ℕ → Bytes) : (among g u x)[l - 1]! = [] := (parties_at _ m).trans (if_neg n)
  rw [parties_at _ m, e] at k
  simp [admitted] at k

end Refine.Freshet.Prepare.Honest
