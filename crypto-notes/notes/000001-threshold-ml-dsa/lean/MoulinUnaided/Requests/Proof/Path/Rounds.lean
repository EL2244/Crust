import MoulinUnaided.Requests.Proof.Path.Moves
/-! # The channel code of parties 0 and 1, with or without party 2 in the set -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Requests.Played
open MoulinUnaided.Lists (τ' rounds' State wide)
open OneKey.Played
set_option linter.unusedSectionVars false
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played
open MoulinUnaided.Witness (mem_unif)
variable {T : Tools G₃} {σ : Streams T} {α β : Type} {i j n old : ℕ}

theorem pick_self (a : β) : pick a a a = fun _ => a := funext fun _ => by simp [pick]
/-- Places are compared as in the channel code. -/
instance (priority := high) samePlace : DecidableEq (Place ⊕ Lists.Round) := fun _ _ => propDecidable _
/-- A place with the set of its task. -/
def site (p : rounds'.Pl) : rounds'.At := (p, (p.elim Place.task (·.task)).S)
/-- The place belongs to no attempt. -/
def Outer (p : rounds'.Pl) : Prop := p.elim (·.attempt = none) fun _ => False
variable (σ) in
/-- The place has such sets, and the key of parties 0 and 1 may be read. -/
def Fits (p : rounds'.Pl) : Prop := Trio (site p).2 ∧ (rounds'.watchers p = ∅ ∨ Trio (rounds'.watchers p)) ∧ σ.ok' (T.suite.keyOf p, 0, 1)
variable (σ) in
def pair (x : T.suite.Input) : T.suite.Stream := σ.fl ((T.suite.keyOf x.2.2.2.1.1, 0, 1), x)
theorem Fits.member {p : rounds'.Pl} (h : Fits σ p) (hi : i = 0 ∨ i = 1) : rounds'.Member i (site p) :=
  ⟨h.1.mem hi, (card_le_card (t := {0, 1, 2}) fun x hx => by
    have sub {S} (h : Trio S) (m : x ∈ S) : x ∈ ({0, 1, 2} : Finset ℕ) := by rcases h with rfl | rfl <;> simp at m ⊢ <;> omega
    rw [@mem_union _ (_)] at hx
    exact hx.elim (sub h.1) fun m => h.2.1.elim (fun e => by rw [show rounds'.watchers (site p).1 = ∅ from e] at m; cases m) (sub · m)).trans
      (show _ ≤ 256 by decide)⟩
variable (σ) in
/-- The zero-share of party `i`, and its tags to the set `S`. -/
def zs {M : Type} [AddCommGroup M] (i : ℕ) (read : T.suite.Stream → M) (lab : Lab) (v : T.suite.View) : M :=
  sg i (read (pair σ (lab, 0, 1, v))) + (third v.1.2 (read (known (lab, i, 2, v)))).sum
variable (σ) in
def tg (i : ℕ) (lab : Lab) (v : T.suite.View) (S : Finset ℕ) : List T.suite.Tag := (pair σ (lab, i, 1 - i, v)).2.2 :: third S (known (lab, i, 2, v)).2.2
theorem zs_sum {M : Type} [AddCommGroup M] (read : T.suite.Stream → M) (lab v) (a b c : M) :
    a + zs σ 0 read lab v + (b + zs σ 1 read lab v) + part2 v.1.2 (c + side read lab v) = a + b + part2 v.1.2 c := by
  simp only [zs, sg, part2, third, side, if_true, one_ne_zero, if_false]; split_ifs <;> simp <;> abel
section
variable (hi : i = 0 ∨ i = 1)
include hi
theorem cx_peers {S} (h : Trio S) {p : rounds'.Pl} (ok : σ.ok' (T.suite.keyOf p, 0, 1)) (x : ℕ → T.suite.Input) (hx : ∀ j, (x j).2.2.2.1.1 = p)
    (f : ℕ → T.suite.Stream → β) : Cx σ i (((S.erase i).sort (· ≤ ·)).mapM fun j => f j <$> stream j (x j))
      (f (1 - i) (pair σ (x (1 - i))) :: third S (f 2 (known (x 2)))) := by
  have e : T.suite.handle i (1 - i) (x (1 - i)) = (T.suite.keyOf (x (1 - i)).2.2.2.1.1, 0, 1) := by rcases hi with rfl | rfl <;> rfl
  have := Walk.mapM (h := chan σ i) (s := ()) (f := fun j => f j <$> stream j (x j)) (v := fun j => f j (flow σ i j (x j))) ((1 - i) :: third S 2)
    fun j hj => Walk.map _ (Walk.call (x := Prim.stream j (x j)) ⟨rfl, fun q => by
      obtain rfl : j = 1 - i := by unfold third at hj; split_ifs at hj <;> simp_all
      rw [e, hx]; exact ok⟩)
  rw [List.map_cons, third_map, flow, if_neg (by omega), e, flow, if_pos rfl] at this
  rw [peers hi h]; exact this
variable {v : T.suite.View} (hv : Fits σ v.1.1) (hS : v.1.2 = (site v.1.1).2)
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
def level (old : ℕ) (p : rounds'.Pl) : ℕ := p.elim (fun p => (if p.sid = old then 0 else 16) + p.view.length + if p.attempt.isSome then 8 else 0)
  fun r => (if r.order.sid = old then 0 else 16) + r.order.view.length + 9
/-- Nothing is sent, used or held at the places from rank `k` on. -/
def Idle (old : ℕ) (l : T.suite.Local) (k : ℕ) : Prop := ∀ a : rounds'.At, k ≤ level old a.1 →
  ¬ l.sent a ∧ l.own a = none ∧ l.got a = none ∧ ¬ l.dead a ∧ (Outer a.1 → ¬ l.used (rounds'.ctx a.1))
theorem Idle.mono {l : T.suite.Local} {k k'} (U : Idle old l k) (h : k ≤ k') : Idle old l k' := fun a e => U a (h.trans e)
variable (σ) in
/-- The reply `e` lets party `i` pass the check at `p`, after which its runs have the histories `H`. -/
def Ready (old i n : ℕ) (p : rounds'.Pl) (l : T.suite.Local) (e : T.suite.Proof) (H : ℕ → T.suite.Hist) (k : ℕ) : Prop :=
  e.passes = some (site p) ∧ Fits σ p ∧ ∃ ok l₁, ok ∧ Cx σ i (hear i l e) (ok, l₁) ∧
    (l₁.after i n e (.passes (site p) : Act rounds' rounds'.V F)).hist = H ∧ Idle old (l₁.after i n e (.passes (site p) : Act rounds' rounds'.V F)) k
variable {l : T.suite.Local} {e : T.suite.Proof} {p : rounds'.Pl} {h : T.suite.Hist}
theorem emit_send (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (v) :
    Cx σ i (emit i n e l (.send (site p) v)) (.padded (v + zs σ i (·.1) .pad ((site p), l.hist n)), l.after i n e (.send (site p) v : Act rounds' rounds'.V F)) ∧
    Idle old (l.after i n e (.send (site p) v : Act rounds' rounds'.V F)) (j + 1) := by
  refine ⟨?_, fun a ha => ⟨fun x => x.elim (U a (by omega)).1 fun x => ?_, (U a (by omega)).2⟩⟩
  · rw [emit, if_pos ⟨hp.member hi, (U _ r.ge).1⟩]
    exact (cx_zero hi (v := ((site p), l.hist n)) hp rfl _ _).map _
  · rw [x] at ha; exact absurd (r ▸ ha : level old p + 1 ≤ level old p) (by omega)
theorem emit_passes (hi : i = 0 ∨ i = 1) (hp : Fits σ p) :
    ∃ y, Cx σ i (emit i n e l (.passes (site p))) (y, l.after i n e (.passes (site p) : Act rounds' rounds'.V F)) := by
  simp only [emit, if_pos (show i ∈ (site p).2 from hp.1.mem hi)]
  rcases hp.2.1 with q | q
  · rw [show (Sum.elim Place.task Lists.Round.task (site p).1).receivers.elim ∅ (·.parties) = ∅ from q, tagsTo, erase_empty, sort_empty]; exact ⟨_, .ret _ _⟩
  · exact ⟨_, (cx_tags hi (v := ((site p), _)) hp _ q).map _⟩
theorem all_one {y r} (h : Cx σ i (emit i n e l y) r) : Cx σ i (emitAll (emit i n e) [y] l) ([r.1], r.2) := Walk.bind h (.ret _ _)
theorem all_two {y y' r r'} (h : Cx σ i (emit i n e l y) r) (h' : Cx σ i (emit i n e r.2 y') r') :
    Cx σ i (emitAll (emit i n e) [y, y'] l) ([r.1, r'.1], r'.2) := Walk.bind h (Walk.bind (all_one h') (.ret _ _))
variable (σ) in
/-- The commitment of party `i` to the share `δ`. -/
def sealed (p : rounds'.Pl) (h : T.suite.Hist) (i : ℕ) (δ : F) : T.suite.Com := (default, 0 + shareBits (δ + zs σ i (·.2.1) .check ((site p), h)))
theorem emit_commit (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (a : Outer p) (hh : l.hist n = h) (δ) :
    Cx σ i (emit i n e l (.commit (site p) δ)) (.commitment (sealed σ p h i δ) (tg σ i (.commitment (sealed σ p h i δ)) ((site p), h) (site p).2),
      l.vow n (site p) (sealed σ p h i δ) default) := by
  rw [emit, if_pos ⟨hp.member hi, (U _ r.ge).2.2.2.2 a⟩, hh]
  refine Walk.bind (cx_zero hi (v := ((site p), h)) hp rfl _ _) (.draw default (mem_unif _) (.ask (default, 0) () rfl ?_))
  show Cx σ i (tagsTo i _ _ _ >>= _) _
  exact Walk.bind (cx_tags hi (v := ((site p), h)) hp _ hp.1) (.ret _ _)
/-- After its commitment a party releases on the true list, and the openings then let it pass. -/
theorem check (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (a : Outer p) (hh : l.hist n = h) {δ δ' y : F}
    (sum : δ + δ' + part2 (site p).2 y = 0) : let c : T.suite.Com := (default, 0 + shareBits (y + side (·.2.1) .check ((site p), h)))
    let L := pick (sealed σ p h 0 δ) (sealed σ p h 1 δ') c; let h' := h ++ [.inl (listOf (site p).2 L)]
    let e := Proof.commitments (site p) L (pick (pair σ (.commitment (L 0), 0, 1, (site p), h)).2.2 (pair σ (.commitment (L 1), 1, 0, (site p), h)).2.2
      (known (.commitment c, 2, i, (site p), h)).2.2)
    ∃ ok l₁ l₂, ok ∧ Cx σ i (hear i (l.vow n (site p) (L i) default) e) (ok, l₁) ∧
      Cx σ i (emit i n e l₁ (.release (site p))) (.opening default (tg σ i (.opening default) ((site p), h') (site p).2), l₂) ∧
      Ready σ old i n p l₂ (.openings (site p) (fun _ => default) (pick (pair σ (.opening default, 0, 1, (site p), h')).2.2
        (pair σ (.opening default, 1, 0, (site p), h')).2.2 (known (.opening default, 2, i, (site p), h')).2.2))
        (update l.hist n (h ++ [.inl (listOf (site p).2 L), .inr (listOf (site p).2 fun _ => default)])) (j + 1) := by
  intro c L h' e
  obtain ⟨-, -, got, dead, -⟩ := U (site p) r.ge
  let l₀ := l.vow n (site p) (L i) default
  have own : l₀.own (site p) = some (h, L i, default) := by simp only [l₀, Local.vow, update_self, hh]
  let l₁ : T.suite.Local := { l₀ with dead := fun b => l₀.dead b ∨ b = (site p) ∧ ¬ (True ∧ True) }
  let l₂ : T.suite.Local := { l₁ with got := update l₁.got (site p) (some L), hist := update l₁.hist n h' }
  have after : l₁.after i n e (.release (site p) : Act rounds' rounds'.V F) = l₂ := by simp only [Local.after, show l₁.own (site p) = _ from own, e]; rfl
  have basis (D) : ({ l₂ with dead := D } : T.suite.Local).basis i (site p) (fun _ => default) = some (h, L) := by
    refine (if_neg (by convert not_lt.2 (hp.member hi).2)).trans ?_
    simp [l₂, show l₁.own (site p) = _ from own]
  refine ⟨True ∧ True, l₁, l₂, ⟨trivial, trivial⟩, ?_, ?_, rfl, hp, ?_⟩
  · simp only [e, hear, show (l.vow n (site p) (L i) default).own (site p) = _ from own]
    have no : ¬ ((l.vow n (site p) (L i) default).dead (site p) ∨ ((l.vow n (site p) (L i) default).got (site p)).isSome) := fun q =>
      q.elim dead fun q => by rw [show (l.vow n (site p) (L i) default).got (site p) = none from got] at q; cases q
    rw [if_neg no]
    exact Walk.bind (cx_tagged hi (v := ((site p), h)) hp rfl (by rcases hi with rfl | rfl <;> rfl) rfl) (.ret _ _)
  · simp only [emit, show l₁.own (site p) = _ from own, after]
    rw [show l₂.hist n = h' by simp only [l₂, update_self]]
    exact (cx_tags hi (v := ((site p), h')) hp _ hp.1).map _
  let x := pick (δ + zs σ 0 (·.2.1) .check ((site p), h)) (δ' + zs σ 1 (·.2.1) .check ((site p), h)) (y + side (·.2.1) .check ((site p), h))
  have xs : Cx σ i (((site p).2.sort (· ≤ ·)).mapM fun j => Suite.opened (site p) j (L j) default) (((site p).2.sort (· ≤ ·)).map fun j => some (x j)) :=
    Walk.mapM _ fun j _ => by
      have q : L j = (default, 0 + shareBits (x j)) := by simp only [L, x, pick]; split_ifs <;> rfl
      refine .ask (default, 0) () rfl ((congrArg (fun u => Cx σ i (.ret u) (some (x j))) ?_).mp (Walk.ret (some (x j)) ()))
      rw [q]; refine ((if_pos rfl).trans ?_).symm; simp only [zero_add, sub_zero]; exact T.suite.dec_enc _
  refine ⟨_, _, ?_, (by
    simp only [hear, basis l₂.dead]
    rw [if_neg (fun q => q.elim dead fun q => q.2 ⟨trivial, trivial⟩)]
    exact Walk.bind (cx_tagged hi (v := ((site p), h')) hp rfl (by rcases hi with rfl | rfl <;> rfl) rfl) (Walk.bind xs (.ret _ _))), ?_, fun y hy => ?_⟩
  · refine ⟨trivial, by simp, ?_⟩
    rw [all_sorted (S := (site p).2) hp.1]
    simp only [List.map_cons, third_map, Option.getD_some, List.sum_cons, ← add_assoc]
    exact (zs_sum (σ := σ) (·.2.1) .check ((site p), h) δ δ' y).trans sum
  · simp only [Local.after, basis]
    exact update_idem ..
  · have ne : y ≠ (site p) := fun e => by rw [e] at hy; exact absurd (r ▸ hy : level old p + 1 ≤ level old p) (by omega)
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := U y (by omega)
    simp only [Local.after, basis]
    refine ⟨g₁, (update_of_ne ne ..).trans g₂, (update_of_ne ne ..).trans g₃, fun q => q.elim (·.elim g₄ fun q => ne q.1) fun q => ne q.1,
      fun eo u => u.elim (g₅ eo) fun u => ?_⟩
    obtain ⟨y | y, _⟩ := y <;> rcases p with p | p <;> first | exact eo.elim | exact a.elim | skip
    have h₁ : y.sid = p.sid := congrArg Prod.fst u
    have h₂ : y.view.length = p.view.length := congrArg Prod.snd u
    simp only [level, Sum.elim_inl, show y.attempt = none from eo, show p.attempt = none from a, h₁, h₂] at hy r; omega
end MoulinUnaided.Requests.Played
