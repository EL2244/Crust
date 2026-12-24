import Block.Active.Proof.Played.LaterPath
/-! # The channel code of parties 0 and 1, with or without party 2 in the set -/
set_option maxRecDepth 8000
noncomputable section
namespace Block.Active.Played
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Suite MoulinBlock.Active
open Block.Joined (Params kit Members Job Entry rules keyingOf dealtOf pubOf Slot Lives Takes enrol handed taskOf Live layout)
open MoulinBlock.Engine (Crs Piece Kept Tossed scene)
open MoulinBlock.EngineWire (Limits)
open MoulinBlock.EngineWire.Played (nonces)
open Block.Joined.Layout (coinOf unlisted)
open IdealSigner (Oracle)
open MoulinUnaided.Played Block.Middle
open Block.Witness (mem_pure mem_unif One set_set set_runs lift_zero table sig0 accepts_table pick0)
open Block.Joined.Path (two two_zero two_one two_set shift_eq fixed_map' Tried)
open MoulinUnaided.Joined.Path (upto liftVec_neg phase_neg unpack_pack)
open MoulinTracked.Signer (row)
open MoulinBlock.EngineWire.Played (Ends Holds top trimmed)
set_option linter.unusedSectionVars false
variable [Params]
variable {T : Tools G₃} {σ : Streams T} {α β : Type} {i j n old : ℕ}

abbrev Lab := Label (Octets 64) Bits (Octets 64)
theorem pick_self (a : β) : pick a a a = fun _ => a := funext fun _ => by simp [pick]
/-- The sets on the path. -/
def Trio (S : Finset ℕ) : Prop := S = {0, 1} ∨ S = {0, 1, 2}
variable (σ) in
/-- The place has such sets, and the key of parties 0 and 1 may be read. -/
def Fits (p : Place) : Prop := Trio p.task.S ∧ (rounds.watchers p = ∅ ∨ Trio (rounds.watchers p)) ∧ σ.ok' ((p.sid, p.task), 0, 1)
variable (σ) in
def pair (x : T.suite.Input) : T.suite.Stream := σ.fl ((T.suite.keyOf x.2.2.2.1.1, 0, 1), x)
def sg {M : Type} [AddCommGroup M] (i : ℕ) (x : M) : M := if i = 0 then x else -x
def third (S : Finset ℕ) (x : β) : List β := if 2 ∈ S then [x] else []
theorem third_map (S) (x : α) (f : α → β) : (third S x).map f = third S (f x) := by unfold third; split_ifs <;> rfl
theorem all_sorted {S} (h : Trio S) : S.sort (· ≤ ·) = 0 :: 1 :: third S 2 := by
  rcases h with rfl | rfl
  · rw [sort_insert _ (by simp) (by simp), sort_singleton]; rfl
  · rw [sort_insert _ (by simp) (by simp), sort_insert _ (by simp) (by simp), sort_singleton]; rfl
theorem Trio.mem {S} (h : Trio S) (hi : i = 0 ∨ i = 1) : i ∈ S := by rcases h with rfl | rfl <;> rcases hi with rfl | rfl <;> simp
theorem Fits.member {p : Place} (h : Fits σ p) (hi : i = 0 ∨ i = 1) : rounds.Member i p.at :=
  ⟨h.1.mem hi, (card_le_card (t := {0, 1, 2}) fun x hx => by
    have sub {S} (h : Trio S) (m : x ∈ S) : x ∈ ({0, 1, 2} : Finset ℕ) := by rcases h with rfl | rfl <;> simp at m ⊢ <;> omega
    rw [@mem_union _ (_)] at hx
    exact hx.elim (sub h.1) fun m => h.2.1.elim (fun e => by rw [show rounds.watchers p.at.1 = ∅ from e] at m; cases m) (sub · m)).trans
      (show _ ≤ 256 by decide)⟩
variable (σ) in
/-- The zero-share of party `i`, and its tags to the set `S`. -/
def zs {M : Type} [AddCommGroup M] (i : ℕ) (read : T.suite.Stream → M) (lab : Lab) (v : T.suite.View) : M :=
  sg i (read (pair σ (lab, 0, 1, v))) + (third v.1.2 (read (known (lab, i, 2, v)))).sum
variable (σ) in
def tg (i : ℕ) (lab : Lab) (v : T.suite.View) (S : Finset ℕ) : List T.suite.Tag := (pair σ (lab, i, 1 - i, v)).2.2 :: third S (known (lab, i, 2, v)).2.2
/-- The part of party 2, if it is in the set. -/
def part2 {M : Type} [AddCommGroup M] (S : Finset ℕ) (x : M) : M := (third S x).sum
theorem zs_sum {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (lab v) (a b c : M) :
    a + zs σ 0 read lab v + (b + zs σ 1 read lab v) + part2 v.1.2 (c + side read lab v) = a + b + part2 v.1.2 c := by
  simp only [zs, sg, part2, third, side, if_true, one_ne_zero, if_false]; split_ifs <;> simp <;> abel
section
variable (hi : i = 0 ∨ i = 1)
include hi
theorem peers {S} (h : Trio S) : (S.erase i).sort (· ≤ ·) = (1 - i) :: third S 2 := by
  rcases h with rfl | rfl
  · rw [show ({0, 1} : Finset ℕ).erase i = {1 - i} by rcases hi with rfl | rfl <;> decide, sort_singleton]; rfl
  · rw [show ({0, 1, 2} : Finset ℕ).erase i = {1 - i, 2} by rcases hi with rfl | rfl <;> decide,
      sort_insert _ (by simp; omega) (by simp; omega), sort_singleton]; rfl
theorem cx_peers {S} (h : Trio S) {p : Place} (ok : σ.ok' ((p.sid, p.task), 0, 1)) (x : ℕ → T.suite.Input) (hx : ∀ j, (x j).2.2.2.1.1 = p)
    (f : ℕ → T.suite.Stream → β) : Cx σ i (((S.erase i).sort (· ≤ ·)).mapM fun j => f j <$> stream j (x j))
      (f (1 - i) (pair σ (x (1 - i))) :: third S (f 2 (known (x 2)))) := by
  have e : T.suite.handle i (1 - i) (x (1 - i)) = (T.suite.keyOf (x (1 - i)).2.2.2.1.1, 0, 1) := by rcases hi with rfl | rfl <;> rfl
  have := Walk.mapM (h := chan σ i) (s := ()) (f := fun j => f j <$> stream j (x j)) (v := fun j => f j (flow σ i j (x j))) ((1 - i) :: third S 2)
    fun j hj => Walk.map _ (Walk.call (x := Prim.stream j (x j)) ⟨rfl, fun q => by
      obtain rfl : j = 1 - i := by unfold third at hj; split_ifs at hj <;> simp_all
      rw [e, hx]; exact ok⟩)
  rw [List.map_cons, third_map, flow, if_neg (by omega), e, flow, if_pos rfl] at this
  rw [peers hi h]; exact this
variable {v : T.suite.View} (hv : Fits σ v.1.1) (hS : v.1.2 = v.1.1.task.S)
include hv
theorem cx_tags (lab) {S} (h : Trio S) : Cx σ i (tagsTo i lab v S) (tg σ i lab v S) :=
  cx_peers hi h hv.2.2 (fun j => (lab, i, j, v)) (fun _ => rfl) fun _ y => y.2.2
include hS
theorem cx_zero {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (lab) : Cx σ i (zeroShare i read lab v v.1.2) (zs σ i read lab v) := by
  have := (cx_peers hi (hS ▸ hv.1) hv.2.2 (fun j => (lab, min i j, max i j, v)) (fun _ => rfl) fun j y => if i < j then read y else -read y).map List.sum
  rcases hi with rfl | rfl <;> exact this
theorem cx_tagged {lab tags} (h : tags (1 - i) = (pair σ (lab (1 - i), 1 - i, i, v)).2.2) (h' : tags 2 = (known (lab 2, 2, i, v)).2.2) :
    Cx σ i (tagged i lab v tags) True := by
  have := (cx_peers hi (hS ▸ hv.1) hv.2.2 (fun j => (lab j, j, i, v)) (fun _ => rfl) fun _ y => y.2.2).map fun ts => ts = listOf (v.1.2.erase i) tags
  exact (congrArg (Cx σ i _) (eq_true (by rw [listOf, peers hi (hS ▸ hv.1), List.map_cons, third_map, h, h']))).mp this
end
def level (old : ℕ) (p : Place) : ℕ := (if p.sid = old then 0 else 16) + p.view.length + if p.attempt.isSome then 8 else 0
/-- Nothing is sent, used or held at the places from rank `k` on. -/
def Idle (old : ℕ) (l : T.suite.Local) (k : ℕ) : Prop := ∀ a : rounds.At, k ≤ level old a.1 →
  ¬ l.sent a ∧ l.own a = none ∧ l.got a = none ∧ ¬ l.dead a ∧ (a.1.attempt = none → ¬ l.used (rounds.ctx a.1))
theorem Idle.mono {l : T.suite.Local} {k k'} (U : Idle old l k) (h : k ≤ k') : Idle old l k' := fun a e => U a (h.trans e)
variable (σ) in
/-- The reply `e` lets party `i` pass the check at `p`, after which its runs have the histories `H`. -/
def Ready (old i n : ℕ) (p : Place) (l : T.suite.Local) (e : T.suite.Proof) (H : ℕ → T.suite.Hist) (k : ℕ) : Prop :=
  e.passes = some p.at ∧ Fits σ p ∧ ∃ ok l₁, ok ∧ Cx σ i (hear i l e) (ok, l₁) ∧
    (l₁.after i n e (.passes p.at : Act rounds Val F)).hist = H ∧ Idle old (l₁.after i n e (.passes p.at : Act rounds Val F)) k
variable {l : T.suite.Local} {e : T.suite.Proof} {p : Place} {h : T.suite.Hist}
theorem emit_send (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (v) :
    Cx σ i (emit i n e l (.send p.at v)) (.padded (v + zs σ i (·.1) .pad (p.at, l.hist n)), l.after i n e (.send p.at v : Act rounds Val F)) ∧
    Idle old (l.after i n e (.send p.at v : Act rounds Val F)) (j + 1) := by
  refine ⟨?_, fun a ha => ⟨fun x => x.elim (U a (by omega)).1 fun x => ?_, (U a (by omega)).2⟩⟩
  · rw [emit, if_pos ⟨hp.member hi, (U _ r.ge).1⟩]
    exact (cx_zero hi (v := (p.at, l.hist n)) hp rfl _ _).map _
  · rw [x] at ha; exact absurd (r ▸ ha : level old p + 1 ≤ level old p) (by omega)
theorem emit_passes (hi : i = 0 ∨ i = 1) (hp : Fits σ p) :
    ∃ y, Cx σ i (emit i n e l (.passes p.at)) (y, l.after i n e (.passes p.at : Act rounds Val F)) := by
  simp only [emit, if_pos (show i ∈ p.at.2 from hp.1.mem hi)]
  rcases hp.2.1 with q | q
  · rw [show p.at.1.task.receivers.elim ∅ (·.parties) = ∅ from q, tagsTo, erase_empty, sort_empty]; exact ⟨_, .ret _ _⟩
  · exact ⟨_, (cx_tags hi (v := (p.at, _)) hp _ q).map _⟩
theorem all_one {y r} (h : Cx σ i (emit i n e l y) r) : Cx σ i (emitAll (emit i n e) [y] l) ([r.1], r.2) := Walk.bind h (.ret _ _)
theorem all_two {y y' r r'} (h : Cx σ i (emit i n e l y) r) (h' : Cx σ i (emit i n e r.2 y') r') :
    Cx σ i (emitAll (emit i n e) [y, y'] l) ([r.1, r'.1], r'.2) := Walk.bind h (Walk.bind (all_one h') (.ret _ _))
variable (σ) in
/-- The commitment of party `i` to the share `δ`. -/
def sealed (p : Place) (h : T.suite.Hist) (i : ℕ) (δ : F) : T.suite.Com := (default, 0 + shareBits (δ + zs σ i (·.2.1) .check (p.at, h)))
theorem emit_commit (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (a : p.attempt = none) (hh : l.hist n = h) (δ) :
    Cx σ i (emit i n e l (.commit p.at δ)) (.commitment (sealed σ p h i δ) (tg σ i (.commitment (sealed σ p h i δ)) (p.at, h) p.at.2),
      l.vow n p.at (sealed σ p h i δ) default) := by
  rw [emit, if_pos ⟨hp.member hi, (U _ r.ge).2.2.2.2 a⟩, hh]
  refine Walk.bind (cx_zero hi (v := (p.at, h)) hp rfl _ _) (.draw default (mem_unif _) (.ask (default, 0) () rfl ?_))
  show Cx σ i (tagsTo i _ _ _ >>= _) _
  exact Walk.bind (cx_tags hi (v := (p.at, h)) hp _ hp.1) (.ret _ _)
/-- After its commitment a party releases on the true list, and the openings then let it pass. -/
theorem check (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (a : p.attempt = none) (hh : l.hist n = h) {δ δ' y : F}
    (sum : δ + δ' + part2 p.at.2 y = 0) : let c : T.suite.Com := (default, 0 + shareBits (y + side (·.2.1) .check (p.at, h)))
    let L := pick (sealed σ p h 0 δ) (sealed σ p h 1 δ') c; let h' := h ++ [.inl (listOf p.at.2 L)]
    let e := Proof.commitments p.at L (pick (pair σ (.commitment (L 0), 0, 1, p.at, h)).2.2 (pair σ (.commitment (L 1), 1, 0, p.at, h)).2.2
      (known (.commitment c, 2, i, p.at, h)).2.2)
    ∃ ok l₁ l₂, ok ∧ Cx σ i (hear i (l.vow n p.at (L i) default) e) (ok, l₁) ∧
      Cx σ i (emit i n e l₁ (.release p.at)) (.opening default (tg σ i (.opening default) (p.at, h') p.at.2), l₂) ∧
      Ready σ old i n p l₂ (.openings p.at (fun _ => default) (pick (pair σ (.opening default, 0, 1, p.at, h')).2.2
        (pair σ (.opening default, 1, 0, p.at, h')).2.2 (known (.opening default, 2, i, p.at, h')).2.2))
        (update l.hist n (h ++ [.inl (listOf p.at.2 L), .inr (listOf p.at.2 fun _ => default)])) (j + 1) := by
  intro c L h' e
  obtain ⟨-, -, got, dead, -⟩ := U p.at r.ge
  let l₀ := l.vow n p.at (L i) default
  have own : l₀.own p.at = some (h, L i, default) := by simp only [l₀, Local.vow, update_self, hh]
  let l₁ : T.suite.Local := { l₀ with dead := fun b => l₀.dead b ∨ b = p.at ∧ ¬ (True ∧ True) }
  let l₂ : T.suite.Local := { l₁ with got := update l₁.got p.at (some L), hist := update l₁.hist n h' }
  have after : l₁.after i n e (.release p.at : Act rounds Val F) = l₂ := by simp only [Local.after, show l₁.own p.at = _ from own, e]; rfl
  have basis (D) : ({ l₂ with dead := D } : T.suite.Local).basis i p.at (fun _ => default) = some (h, L) := by
    refine (if_neg (by convert not_lt.2 (hp.member hi).2)).trans ?_
    simp [l₂, show l₁.own p.at = _ from own]
  refine ⟨True ∧ True, l₁, l₂, ⟨trivial, trivial⟩, ?_, ?_, rfl, hp, ?_⟩
  · simp only [e, hear, show (l.vow n p.at (L i) default).own p.at = _ from own]
    have no : ¬ ((l.vow n p.at (L i) default).dead p.at ∨ ((l.vow n p.at (L i) default).got p.at).isSome) := fun q =>
      q.elim dead fun q => by rw [show (l.vow n p.at (L i) default).got p.at = none from got] at q; cases q
    rw [if_neg no]
    exact Walk.bind (cx_tagged hi (v := (p.at, h)) hp rfl (by rcases hi with rfl | rfl <;> rfl) rfl) (.ret _ _)
  · simp only [emit, show l₁.own p.at = _ from own, after]
    rw [show l₂.hist n = h' by simp only [l₂, update_self]]
    exact (cx_tags hi (v := (p.at, h')) hp _ hp.1).map _
  let x := pick (δ + zs σ 0 (·.2.1) .check (p.at, h)) (δ' + zs σ 1 (·.2.1) .check (p.at, h)) (y + side (·.2.1) .check (p.at, h))
  have xs : Cx σ i ((p.at.2.sort (· ≤ ·)).mapM fun j => Suite.opened p.at j (L j) default) ((p.at.2.sort (· ≤ ·)).map fun j => some (x j)) :=
    Walk.mapM _ fun j _ => by
      have q : L j = (default, 0 + shareBits (x j)) := by simp only [L, x, pick]; split_ifs <;> rfl
      refine .ask (default, 0) () rfl ((congrArg (fun u => Cx σ i (.ret u) (some (x j))) ?_).mp (Walk.ret (some (x j)) ()))
      rw [q]; refine ((if_pos rfl).trans ?_).symm; simp only [zero_add, sub_zero]; exact T.suite.dec_enc _
  refine ⟨_, _, ?_, (by
    simp only [hear, basis l₂.dead]
    rw [if_neg (fun q => q.elim dead fun q => q.2 ⟨trivial, trivial⟩)]
    exact Walk.bind (cx_tagged hi (v := (p.at, h')) hp rfl (by rcases hi with rfl | rfl <;> rfl) rfl) (Walk.bind xs (.ret _ _))), ?_, fun y hy => ?_⟩
  · refine ⟨trivial, by simp, ?_⟩
    rw [all_sorted (S := p.at.2) hp.1]
    simp only [List.map_cons, third_map, Option.getD_some, List.sum_cons, ← add_assoc]
    exact (zs_sum (σ := σ) (·.2.1) .check (p.at, h) δ δ' y).trans sum
  · simp only [Local.after, basis]
    exact update_idem ..
  · have ne : y ≠ p.at := fun e => by rw [e] at hy; exact absurd (r ▸ hy : level old p + 1 ≤ level old p) (by omega)
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := U y (by omega)
    simp only [Local.after, basis]
    refine ⟨g₁, (update_of_ne ne ..).trans g₂, (update_of_ne ne ..).trans g₃, fun q => q.elim (·.elim g₄ fun q => ne q.1) fun q => ne q.1,
      fun e u => u.elim (g₅ e) fun u => ?_⟩
    have h₁ : y.1.sid = p.sid := congrArg Prod.fst u
    have h₂ : y.1.view.length = p.view.length := congrArg Prod.snd u
    simp only [level, e, a, h₁, h₂] at hy r; omega
end Block.Active.Played
