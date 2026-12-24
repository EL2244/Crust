import MoulinUnaided.Proof.Active.ResharedPath
/-! # The channel code of the old parties 0 and 1 beside party 2, and of the new party 3 -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.OneKey.Reshared
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Suite MoulinUnaided.Joined MoulinUnaided.Played
open MoulinUnaided.Witness (mem_unif)
open MoulinUnaided.Active.Reshared
open MoulinUnaided.OneKey.Played (pick pick_self Trio Trio.mem third third_map all_sorted peers sg level Lab)
variable {T : Tools G₅} {σ : Streams T} {α β : Type} {i j n old : ℕ}

variable (σ) in
/-- All three old parties compute, and the keys of the honest pairs may be read. -/
def Fits (p : Place) : Prop := p.task.S = {0, 1, 2} ∧ (rounds.watchers p = {0, 1, 2} ∨ rounds.watchers p = {2, 3} ∧
  σ.ok' ((p.sid, p.task), 0, 3) ∧ σ.ok' ((p.sid, p.task), 1, 3)) ∧ σ.ok' ((p.sid, p.task), 0, 1)
theorem Fits.trio {p : Place} (h : Fits σ p) : Trio p.task.S := .inr h.1
variable (σ) in
def pair (x : T.suite.Input) : T.suite.Stream := σ.fl ((T.suite.keyOf x.2.2.2.1.1, 0, 1), x)
theorem Fits.few {p : Place} (h : Fits σ p) {d} : #(@Union.union _ (@Finset.instUnion _ d) p.at.2 (rounds.watchers p.at.1)) ≤ rounds.N :=
  (card_le_card (t := {0, 1, 2, 3}) fun x hx => by
    rw [@mem_union _ (_), show p.at.2 = _ from h.1, show rounds.watchers p.at.1 = rounds.watchers p from rfl] at hx
    rcases h.2.1 with e | ⟨e, -⟩ <;> rw [e] at hx <;> simp at hx ⊢ <;> omega).trans (card_le_four.trans (show 4 ≤ 256 by decide))
theorem Fits.member {p : Place} (h : Fits σ p) (hi : i = 0 ∨ i = 1) : rounds.Member i p.at := ⟨h.trio.mem hi, h.few⟩
variable (σ) in
/-- The zero-share of party `i`, and its tags to the set `S`. -/
def zs {M : Type} [AddCommGroup M] (i : ℕ) (read : T.suite.Stream → M) (lab : Lab) (v : T.suite.View) : M :=
  sg i (read (pair σ (lab, 0, 1, v))) + (third v.1.2 (read (known (lab, i, 2, v)))).sum
variable (σ) in
def tg (i : ℕ) (lab : Lab) (v : T.suite.View) (S : Finset ℕ) : List T.suite.Tag := (pair σ (lab, i, 1 - i, v)).2.2 :: third S (known (lab, i, 2, v)).2.2
section
variable (hi : i = 0 ∨ i = 1)
include hi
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
  have := (cx_peers hi (hS ▸ hv.trio) hv.2.2 (fun j => (lab, min i j, max i j, v)) (fun _ => rfl) fun j y => if i < j then read y else -read y).map List.sum
  rcases hi with rfl | rfl <;> exact this
theorem cx_tagged {lab tags} (h : tags (1 - i) = (pair σ (lab (1 - i), 1 - i, i, v)).2.2) (h' : tags 2 = (known (lab 2, 2, i, v)).2.2) :
    Cx σ i (tagged i lab v tags) True := by
  have := (cx_peers hi (hS ▸ hv.trio) hv.2.2 (fun j => (lab j, j, i, v)) (fun _ => rfl) fun _ y => y.2.2).map fun ts => ts = listOf (v.1.2.erase i) tags
  exact (congrArg (Cx σ i _) (eq_true (by rw [listOf, peers hi (hS ▸ hv.trio), List.map_cons, third_map, h, h']))).mp this
end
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
variable (σ) in
/-- The tag of the empty echo from `i` to party 3. -/
def toNew (i : ℕ) (v : T.suite.View) : T.suite.Tag := (σ.fl ((T.suite.keyOf v.1.1, i, 3), .passed, i, 3, v)).2.2
theorem emit_passes (hi : i = 0 ∨ i = 1) (hp : Fits σ p) : let l' := l.after i n e (.passes p.at : Act rounds Val F)
    ∃ ts, Cx σ i (emit i n e l (.passes p.at)) (.passed ts, l') ∧ (rounds.watchers p = {2, 3} → ts.getLast? = some (toNew σ i (p.at, l'.hist n))) := by
  simp only [emit, if_pos (show i ∈ p.at.2 from hp.trio.mem hi)]
  rcases hp.2.1 with q | ⟨q, k₀, k₁⟩
  · exact ⟨_, (cx_tags hi (v := (p.at, _)) hp _ (.inr q)).map _, fun c => absurd (q.symm.trans c) (by decide)⟩
  · rw [show p.at.1.task.receivers.elim ∅ (·.parties) = {2, 3} from q, tagsTo,
      show ({2, 3} : Finset ℕ).erase i = {2, 3} by rcases hi with rfl | rfl <;> decide, sort_insert _ (by simp) (by simp), sort_singleton]
    generalize l.after i n e (.passes p.at : Act rounds Val F) = l'
    have := Walk.mapM (h := chan σ i) (s := ()) (f := fun j => (·.2.2) <$> stream j (.passed, i, j, p.at, l'.hist n))
      (v := fun j => (flow σ i j (.passed, i, j, p.at, l'.hist n)).2.2) [2, 3] fun j hj => Walk.map _ (Walk.call (x := Prim.stream j _) ⟨rfl, fun c => by
        obtain rfl : j = 3 := by simp_all
        rcases hi with rfl | rfl; exacts [k₀, k₁]⟩)
    exact ⟨_, this.map _, fun _ => by rcases hi with rfl | rfl <;> rfl⟩
/-- Party 3 takes the empty echo on the true tags. -/
theorem hear_passed (hp : Fits σ p) (q : rounds.watchers p = {2, 3}) (live : ¬ l.dead p.at) :
    ∃ l₁, Cx σ 3 (hear 3 l (.passed p.at (pick (toNew σ 0 (p.at, h)) (toNew σ 1 (p.at, h)) (known (.passed, 2, 3, p.at, h)).2.2) h)) (True, l₁) ∧
      l₁.dead = l.dead := by
  obtain ⟨-, k₀, k₁⟩ := hp.2.1.resolve_left fun c => absurd (q.symm.trans c) (by decide)
  have S : p.at.2 = {0, 1, 2} := hp.1
  have no : ¬ (3 ∈ p.at.2 ∨ 3 ∉ rounds.watchers p.at.1 ∨ rounds.N < #(p.at.2 ∪ rounds.watchers p.at.1) ∨ l.dead p.at) := by
    rintro (c | c | c | c)
    exacts [by rw [S] at c; revert c; decide, c (q ▸ by decide : 3 ∈ rounds.watchers p), not_lt.2 hp.few c, live c]
  have srt : (p.at.2.erase 3).sort (· ≤ ·) = [0, 1, 2] := by
    rw [S, show ({0, 1, 2} : Finset ℕ).erase 3 = {0, 1, 2} by decide, all_sorted (.inr rfl)]; rfl
  refine ⟨{ l with dead := fun b => l.dead b ∨ b = p.at ∧ ¬ True }, ?_, funext fun b => by simp⟩
  simp only [hear]
  erw [if_neg no]
  refine Walk.map (a := True) (fun ok => (ok, { l with dead := fun b => l.dead b ∨ b = p.at ∧ ¬ ok })) ?_
  have := (Walk.mapM (h := chan σ 3) (s := ()) (f := fun j => (·.2.2) <$> stream j (.passed, j, 3, p.at, h))
    (v := fun j => (flow σ 3 j (.passed, j, 3, p.at, h)).2.2) [0, 1, 2] fun j hj => Walk.map _ (Walk.call (x := Prim.stream j _) ⟨rfl, fun c => by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by simp_all
      exacts [k₀, k₁]⟩)).map fun ts => ts = [0, 1, 2].map (pick (toNew σ 0 (p.at, h)) (toNew σ 1 (p.at, h)) (known (.passed, 2, 3, p.at, h)).2.2)
  rw [tagged, listOf, srt]
  exact (congrArg (Cx σ 3 _) (eq_true rfl)).mp this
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
  exact Walk.bind (cx_tags hi (v := (p.at, h)) hp _ hp.trio) (.ret _ _)
/-- After its commitment a party releases on the true list, and the openings then let it pass. -/
theorem check (hi : i = 0 ∨ i = 1) (hp : Fits σ p) (U : Idle old l j) (r : level old p = j) (a : p.attempt = none) (hh : l.hist n = h) {δ δ' y : F}
    (sum : δ + zs σ 0 (·.2.1) .check (p.at, h) + (δ' + zs σ 1 (·.2.1) .check (p.at, h)) + y = 0) : let c : T.suite.Com := (default, 0 + shareBits y)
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
    exact (cx_tags hi (v := (p.at, h')) hp _ hp.trio).map _
  let x := pick (δ + zs σ 0 (·.2.1) .check (p.at, h)) (δ' + zs σ 1 (·.2.1) .check (p.at, h)) y
  have xs : Cx σ i ((p.at.2.sort (· ≤ ·)).mapM fun j => Suite.opened p.at j (L j) default) ((p.at.2.sort (· ≤ ·)).map fun j => some (x j)) :=
    Walk.mapM _ fun j _ => by
      have q : L j = (default, 0 + shareBits (x j)) := by simp only [L, x, OneKey.Played.pick]; split_ifs <;> rfl
      refine .ask (default, 0) () rfl ((congrArg (fun u => Cx σ i (.ret u) (some (x j))) ?_).mp (Walk.ret (some (x j)) ()))
      rw [q]; refine ((if_pos rfl).trans ?_).symm; simp only [zero_add, sub_zero]; exact T.suite.dec_enc _
  refine ⟨_, _, ?_, (by
    simp only [hear, basis l₂.dead]
    rw [if_neg (fun q => q.elim dead fun q => q.2 ⟨trivial, trivial⟩)]
    exact Walk.bind (cx_tagged hi (v := (p.at, h')) hp rfl (by rcases hi with rfl | rfl <;> rfl) rfl) (Walk.bind xs (.ret _ _))), ?_, fun y hy => ?_⟩
  · refine ⟨trivial, by simp, ?_⟩
    rw [show p.at.2 = _ from hp.1, all_sorted (.inr rfl)]
    exact (show x 0 + (x 1 + (x 2 + 0)) = _ by rw [add_zero, ← add_assoc]; rfl).trans sum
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
end MoulinUnaided.OneKey.Reshared
