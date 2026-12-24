import Ogive.Proof.Plan.PairsGood
import Ogive.Proof.Pairs.BaseSeats
import Common.Tools.Encoding
/-! # Names that rest on calls are unique on a clean trace, and they last -/
noncomputable section
namespace Ogive.Pairs.Sym
open Classical Function Common Common.Hop
open Ogive.Front (Shadow AllListed)
open Ogive.Pairs.Front (InB Hid)
variable {slots : Bool} {Γ : Setting} {a : Rho × Mat} {s rest : Pair} {g : Table slots Γ} {v : Vals slots Γ} {ℓ ℓ' : Trace slots Γ}
  {σ σ' : State slots Γ} {t t' : Shadow (.pairs slots) Γ}

/-! ## Longer traces -/
theorem Pooled.mono {pid S} (h : Pooled g ℓ pid S) (i : ℓ ⊆ ℓ') : Pooled g ℓ' pid S := ⟨h.1, let ⟨J, r, m, e⟩ := h.2; ⟨J, r, i m, e⟩⟩
theorem Content.mono {pid S b K cm sum ct} (h : Content g ℓ pid S b K cm sum ct) (i : ℓ ⊆ ℓ') : Content g ℓ' pid S b K cm sum ct := ⟨h.1.mono i, i h.2.1, h.2.2⟩
theorem Taken.mono {S x} (h : Taken g ℓ S x) (i : ℓ ⊆ ℓ') : Taken g ℓ' S x :=
  ⟨h.1, let ⟨b, K, cm, sum, sd, pad, u, c, l, j, m, e⟩ := h.2; ⟨b, K, cm, sum, sd, pad, u, c.mono i, l, j, fun p => i (m p), e⟩⟩
theorem Taken.pooled {S x} (h : Taken g ℓ S x) : Pooled g ℓ x.pid S := let ⟨_, _, _, _, _, _, _, c, _⟩ := h.2; c.1
theorem Listing.mono {d₁ r l} (h : Listing a s rest g ℓ d₁ r l) (i : ℓ ⊆ ℓ') : Listing a s rest g ℓ' d₁ r l :=
  ⟨h.pool.mono i, h.keys, h.nodup, h.size, h.slots, fun x m => (h.taken x m).mono i, i h.msg, i h.heard, h.name⟩
theorem Coined.mono {d d₁ r l coin} (h : Coined a s rest g ℓ d d₁ r l coin) (i : ℓ ⊆ ℓ') : Coined a s rest g ℓ' d d₁ r l coin := ⟨h.1.mono i, i h.2.1, h.2.2⟩
theorem Links.mono {d m ch} (h : Links g ℓ d m ch) (i : ℓ ⊆ ℓ') : Links g ℓ' d m ch := by
  induction h with
  | first m e => exact .first (i m) e
  | next _ m e ih => exact .next ih (i m) e
theorem Sent.mono {pid S p b K} (h : Sent a s v ℓ t pid S p b K) (i : ℓ ⊆ ℓ') (e : t'.sent (S p, pid, b) = t.sent (S p, pid, b)) :
    Sent a s v ℓ' t' pid S p b K := ⟨i h.1, let ⟨x, m, n⟩ := h.2.1; ⟨x, m, e.trans n⟩, h.2.2⟩
theorem Ready.mono {x} (h : Ready ℓ t x) (i : ℓ ⊆ ℓ') (e : t.ready ⊆ t'.ready) : Ready ℓ' t' x := ⟨e h.1, i h.2⟩
theorem Both.mono {pid S b K ct} (h : Both ℓ pid S b K ct) (i : ℓ ⊆ ℓ') : Both ℓ' pid S b K ct := fun e => i (h e)
theorem Done.mono {pid S b K} (h : Done g v ℓ t pid S b K) (i : ℓ ⊆ ℓ') (e : t.ready ⊆ t'.ready) : Done g v ℓ' t' pid S b K := by
  obtain ⟨cm, sum, ct, c, o, h⟩ := h
  refine ⟨cm, sum, ct, c.mono i, o.mono i, h.imp (fun ⟨sd, pad, h₁, h₂, h₃, h₄⟩ => ⟨sd, pad, fun x => i (h₁ x), h₂, h₃, fun j l => ⟨e (h₄ j l).1, i (h₄ j l).2⟩⟩)
    fun ⟨x, h⟩ => ⟨x, h.imp (i ·) fun ⟨sd, m, n⟩ => ⟨sd, i m, n⟩⟩⟩
theorem Chained.mono {d₁ r l lv n c node sym gone} (h : Chained a s rest g v ℓ d₁ r l lv n c node sym gone) (i : ℓ ⊆ ℓ') :
    Chained a s rest g v ℓ' d₁ r l lv n c node sym gone :=
  ⟨h.piece, fun e => ⟨(h.open e).1, (h.open e).2.1.mono i, (h.open e).2.2⟩, fun e m => ⟨(h.shut e m).1.mono i, (h.shut e m).2⟩,
    fun k y m => let ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.kept k y m; ⟨h₁, h₂, h₃, h₄, fun f => ⟨(h₅ f).1, fun e n => ((h₅ f).2 e n).mono i⟩⟩,
    fun k y m => let ⟨h₁, e, h₂, h₃⟩ := h.gone k y m; ⟨h₁, e, h₂, h₃.mono i⟩⟩
theorem Behind.mono {d n} (h : Behind σ d n) (e : ∀ d lv, σ.live d = some lv → σ'.live d = some lv) : Behind σ' d n :=
  let ⟨lv, m, l⟩ := h; ⟨lv, e _ _ m, l⟩
theorem Behind.le {d n n'} (h : Behind σ d n) (e : n ≤ n') : Behind σ d n' := let ⟨lv, m, l⟩ := h; ⟨lv, m, l.trans e⟩
/-- A use lasts if each list of the party under a name in the log either stood before and keeps its digest and Q, or is gone. -/
theorem Used.mono {i d Q Q'} (h : Used g ℓ σ i d Q) (m : ℓ ⊆ ℓ') (e : σ.log ⊆ σ'.log)
    (k : ∀ d₁ r l', ⟨i, d₁, r⟩ ∈ σ.log → (σ'.keepers i).lists d₁ = some l' → ∃ l, (σ.keepers i).lists d₁ = some l ∧
      ∀ c, l.more.chain = some c → Q l c → ∃ c', l'.more.chain = some c' ∧ c'.d = c.d ∧ Q' l' c') : Used g ℓ' σ' i d Q' := by
  obtain ⟨d₁, r, coin, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨d₁, r, coin, e h₁, m h₂, h₃, fun l' p => ?_⟩
  obtain ⟨l, p', q⟩ := k d₁ r l' h₁ p
  obtain ⟨c, c₁, c₂, c₃⟩ := h₄ l p'
  obtain ⟨c', x, y, z⟩ := q c c₁ c₃
  exact ⟨c', x, y.trans c₂, z⟩
theorem allListed_mono {log log' : List (Entry (.pairs slots) Γ)} {S d} (h : AllListed log S d) (e : log ⊆ log') : AllListed log' S d :=
  fun l n => let ⟨x, m, y⟩ := h l n; ⟨x, e m, y⟩
theorem Shut.anti {h : Hd slots Γ} (m : Shut ℓ' h) (i : ℓ ⊆ ℓ') (k : .make h ∈ ℓ) : Shut ℓ h := ⟨k, fun l u => m.2 l (i u)⟩

/-! ## Uniqueness -/
section
variable (c : Clean ℓ g v)
include c
/-- Two heard points with one digest are one point. -/
theorem Clean.point {x y : Point slots Γ} {d : Hash} (hx : Heard ℓ x) (hy : Heard ℓ y) (ex : markOf (onH x) (g (onH x)) = some (.inr d))
    (ey : markOf (onH y) (g (onH y)) = some (.inr d)) : x = y := by
  have := c.apart _ _ _ hx hy ex ey
  exact Sum.inl.inj (Sum.inr.inj this)
theorem Clean.fips {x y : Bytes} (hx : .pub (.inl x) ∈ ℓ) (hy : .pub (.inl y) ∈ ℓ) (e : take 64 (g (.inl x)) = take 64 (g (.inl y))) : x = y :=
  Sum.inl.inj (c.apart _ _ (.inl (take 64 (g (.inl x)))) hx hy rfl (congrArg (fun z => some (Sum.inl z)) e.symm))
theorem Pooled.unique {pid S S'} (h : Pooled g ℓ pid S) (h' : Pooled g ℓ pid S') : S = S' := by
  obtain ⟨-, J, r, m, e⟩ := h; obtain ⟨-, J', r', m', e'⟩ := h'
  have := c.point m m' (congrArg (fun z => some (Sum.inr z)) e) (congrArg (fun z => some (Sum.inr z)) e')
  injection this
theorem Content.unique {pid pid' S S' b b' K K' cm cm' sum sum' ct} (h : Content g ℓ pid S b K cm sum ct) (h' : Content g ℓ pid' S' b' K' cm' sum' ct) :
    pid = pid' ∧ S = S' ∧ b = b' ∧ K = K' ∧ cm = cm' ∧ sum = sum' := by
  have := c.point h.2.1 h'.2.1 (congrArg (fun z => some (Sum.inr z)) h.2.2) (congrArg (fun z => some (Sum.inr z)) h'.2.2)
  injection this with h₁ h₂ h₃ h₄ h₅ h₆
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩
theorem Clean.token {pid pid' b b' K K' i i'} (h : Heard ℓ (.token pid b K i)) (h' : Heard ℓ (.token pid' b' K' i'))
    (e : g (onH (.token pid b K i)) = g (onH (.token pid' b' K' i'))) : pid = pid' ∧ b = b' ∧ K = K' ∧ i = i' := by
  have := c.point h h' rfl (congrArg (fun z => some (Sum.inr z)) e.symm)
  injection this with h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩
/-- Two heard strings with one digest for a block and a party are one string. -/
theorem Clean.commit {pid b K i sd sd'} (h : Heard ℓ (.commit pid b K i sd)) (h' : Heard ℓ (.commit pid b K i sd'))
    (e : (g (onH (.commit pid b K i sd))).1 = (g (onH (.commit pid b K i sd'))).1) : sd = sd' := by
  have := c.point h h' rfl (congrArg (fun z => some (Sum.inr z)) e.symm)
  injection this
omit c in
theorem takenPads_digest {pid} {S : Seats slots Γ} {b K cm sd pad} (h : takenPads g pid S b K cm sd = some pad) (l : Fin 4) :
    (g (onH (.commit pid b K (S l) (sd l)))).1 = cm l ∧ padsOf K (g (onH (.commit pid b K (S l) (sd l)))).2 = some (pad l) := by
  have := whole_eq_some.1 h l
  dsimp only at this
  split_ifs at this with e
  exact ⟨e, this⟩
theorem Taken.unique {S S' x x'} (h : Taken g ℓ S x) (h' : Taken g ℓ S' x') (ct : x.ct = x'.ct) (j : x.j = x'.j) : x = x' ∧ S = S' := by
  obtain ⟨e, b, K, cm, sum, sd, pad, u, k, -, i, m, p, w⟩ := h
  obtain ⟨e', b', K', cm', sum', sd', pad', u', k', -, i', m', p', w'⟩ := h'
  obtain ⟨h₁, rfl, rfl, rfl, rfl, rfl⟩ := k.unique c (ct ▸ k')
  have hu : u = u' := Fin.ext (by omega)
  rw [← h₁] at m' p'
  have hs : sd = sd' := funext fun l => c.commit (m l) (m' l) ((takenPads_digest p l).1.trans (takenPads_digest p' l).1.symm)
  subst hu hs
  have hp : pad = pad' := Option.some.inj (p.symm.trans p')
  subst hp
  refine ⟨?_, rfl⟩
  cases x; cases x'
  simp only at *
  subst h₁ j ct e e' w w'; rfl
omit c in
theorem muOf_eq (msg : Bytes) : muOf a s rest g msg = take 64 (g (.inl (take 64 (g (.inl (keyOf a s rest).encode)) ++ msg))) := eval_digest g fips _ _
/-- Two heard messages with one μ are one message. -/
theorem Clean.msg {m m' : Bytes} (h : Op.pub (.inl (take 64 (g (.inl (keyOf a s rest).encode)) ++ m)) ∈ ℓ)
    (h' : Op.pub (.inl (take 64 (g (.inl (keyOf a s rest).encode)) ++ m')) ∈ ℓ) (e : muOf a s rest g m = muOf a s rest g m') : m = m' :=
  List.append_cancel_left (c.fips h h' (by rwa [muOf_eq, muOf_eq] at e))
theorem Listing.unique {d₁ r r' l l'} (h : Listing a s rest g ℓ d₁ r l) (h' : Listing a s rest g ℓ d₁ r' l') : r = r' ∧ l = l' := by
  have := c.point h.heard h'.heard (congrArg (fun z => some (Sum.inr z)) h.name) (congrArg (fun z => some (Sum.inr z)) h'.name)
  injection this with h₁ h₂ h₃ h₄ h₅ h₆
  have e : l = l' := by
    have k := h.taken; have k' := h'.taken
    clear h h'
    induction l generalizing l' with
    | nil => cases l' with
      | nil => rfl
      | cons _ _ => cases h₆
    | cons x l ih => cases l' with
      | nil => cases h₆
      | cons y l' =>
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h₆
        rw [((k x List.mem_cons_self).unique c (k' y List.mem_cons_self) h₆.1.2 h₆.1.1).1,
          ih h₆.2 (fun z m => k z (List.mem_cons_of_mem _ m)) fun z m => k' z (List.mem_cons_of_mem _ m)]
  have m := c.msg h.msg h'.msg h₅
  have p : r.places = r'.places := h.keys.symm.trans (e ▸ h'.keys)
  refine ⟨?_, e⟩
  cases r; cases r'
  simp only at *
  subst h₁ h₂ h₃ h₄ m p; rfl
theorem Clean.opened {d₁ d₁' coin coin'} (h : Heard ℓ (.opened d₁ coin)) (h' : Heard ℓ (.opened d₁' coin'))
    (e : g (onH (.opened d₁ coin)) = g (onH (.opened d₁' coin'))) : d₁ = d₁' ∧ coin = coin' := by
  have := c.point h h' rfl (congrArg (fun z => some (Sum.inr z)) e.symm)
  injection this with h₁ h₂
  exact ⟨h₁, h₂⟩
theorem Coined.unique {d d₁ d₁' r r' l l' coin coin'} (h : Coined a s rest g ℓ d d₁ r l coin) (h' : Coined a s rest g ℓ d d₁' r' l' coin') :
    d₁ = d₁' ∧ r = r' ∧ l = l' ∧ coin = coin' := by
  obtain ⟨rfl, rfl⟩ := c.opened h.2.1 h'.2.1 (h.2.2.trans h'.2.2.symm)
  exact ⟨rfl, (h.1.unique c h'.1).1, (h.1.unique c h'.1).2, rfl⟩
/-- No digest names a list and comes from a coin. -/
theorem Listing.not_opened {d r l d₁ coin} (h : Listing a s rest g ℓ d r l) (m : Heard ℓ (.opened d₁ coin)) : g (onH (.opened d₁ coin)) ≠ d := fun e => by
  have := c.point h.heard m (congrArg (fun z => some (Sum.inr z)) h.name) (congrArg (fun z => some (Sum.inr z)) e)
  cases this
/-- The witnesses of home name one pool. -/
theorem home_unique {d d₁ d₁' r r' l l'} (h : d = d₁ ∧ Listing a s rest g ℓ d₁ r l ∨ ∃ coin, Coined a s rest g ℓ d d₁ r l coin)
    (h' : d = d₁' ∧ Listing a s rest g ℓ d₁' r' l' ∨ ∃ coin, Coined a s rest g ℓ d d₁' r' l' coin) : r = r' := by
  rcases h with ⟨rfl, h⟩ | ⟨x, h⟩ <;> rcases h' with ⟨rfl, h'⟩ | ⟨y, h'⟩
  exacts [(h.unique c h').1, (h.not_opened c h'.2.1 h'.2.2).elim, (h'.not_opened c h.2.1 h.2.2).elim, (h.unique c h').2.1]
theorem Links.unique {d d' m m' ch} (h : Links g ℓ d m ch) (h' : Links g ℓ d' m' ch) : d = d' ∧ m = m' := by
  induction h generalizing m' with
  | first x e =>
    cases h' with
    | first y e' =>
      have := c.point x y (congrArg (fun z => some (Sum.inr z)) e) (congrArg (fun z => some (Sum.inr z)) e')
      injection this with h₁; exact ⟨h₁, rfl⟩
    | next _ y e' => cases c.point x y (congrArg (fun z => some (Sum.inr z)) e) (congrArg (fun z => some (Sum.inr z)) e')
  | next _ x e ih =>
    cases h' with
    | first y e' => cases c.point x y (congrArg (fun z => some (Sum.inr z)) e) (congrArg (fun z => some (Sum.inr z)) e')
    | next k y e' =>
      have := c.point x y (congrArg (fun z => some (Sum.inr z)) e) (congrArg (fun z => some (Sum.inr z)) e')
      injection this with h₁
      subst h₁
      exact ⟨(ih k).1, congrArg (· + 1) (ih k).2⟩
end

/-! ## Counts of picked places -/
section
variable {d₁ : Hash} {r : Ask (.pairs slots) Γ} {l : List Attempt} {coin : Fin 2 → Key} {m n k k' : ℕ}
theorem picked_self : picked a s rest g d₁ r l coin m m = 0 := by simp [picked]
theorem picked_add (h : m ≤ n) (h' : n ≤ k) : picked a s rest g d₁ r l coin m k = picked a s rest g d₁ r l coin m n + picked a s rest g d₁ r l coin n k := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le h; obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h'
  simp only [picked, Nat.add_sub_cancel_left, Nat.add_assoc]
  rw [← List.range'_append_1, List.filter_append, List.length_append, show m + (x + y) - (m + x) = y by omega]
theorem picked_one : picked a s rest g d₁ r l coin n (n + 1) = if (pickAt a s rest g d₁ r l coin n).isSome then 1 else 0 := by
  simp only [picked, Nat.add_sub_cancel_left, List.range'_one, List.filter_cons, List.filter_nil]; split_ifs <;> rfl
theorem picked_succ (h : m ≤ n) : picked a s rest g d₁ r l coin m (n + 1) =
    picked a s rest g d₁ r l coin m n + if (pickAt a s rest g d₁ r l coin n).isSome then 1 else 0 := by rw [picked_add h n.le_succ, picked_one]
/-- No place with a pick lies between. -/
theorem picked_zero (h : ∀ k, m ≤ k → k < n → pickAt a s rest g d₁ r l coin k = none) : picked a s rest g d₁ r l coin m n = 0 := by
  simp only [picked, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_range'_1]
  exact fun k x => by rw [h k x.1 (by omega)]; simp
theorem picked_skip (e : m ≤ n) (e' : n ≤ k) (h : ∀ j, n ≤ j → j < k → pickAt a s rest g d₁ r l coin j = none) :
    picked a s rest g d₁ r l coin m k = picked a s rest g d₁ r l coin m n := by rw [picked_add e e', picked_zero h, Nat.add_zero]
/-- The count fixes a place with a pick. -/
theorem picked_inj (h : m ≤ k) (h' : m ≤ k') (p : (pickAt a s rest g d₁ r l coin k).isSome) (p' : (pickAt a s rest g d₁ r l coin k').isSome)
    (e : picked a s rest g d₁ r l coin m k = picked a s rest g d₁ r l coin m k') : k = k' := by
  have key {x y : ℕ} (h : m ≤ x) (p : (pickAt a s rest g d₁ r l coin x).isSome) (c : x < y) :
      picked a s rest g d₁ r l coin m x < picked a s rest g d₁ r l coin m y := by
    rw [picked_add (h.trans x.le_succ) c, picked_succ h, if_pos p]; omega
  rcases lt_trichotomy k k' with c | c | c
  exacts [((key h p c).ne e).elim, c, ((key h' p' c).ne e.symm).elim]
theorem At.unique {e : Node} (h : At a s rest g d₁ r l coin e k) (h' : At a s rest g d₁ r l coin e k') (p : (pickAt a s rest g d₁ r l coin k).isSome)
    (p' : (pickAt a s rest g d₁ r l coin k').isSome) : k = k' := picked_inj h.1 h'.1 p p' (h.2.symm.trans h'.2)
theorem At.skip {e : Node} (h : At a s rest g d₁ r l coin e n) (i : n ≤ k) (z : ∀ j, n ≤ j → j < k → pickAt a s rest g d₁ r l coin j = none) :
    At a s rest g d₁ r l coin e k := ⟨h.1.trans i, h.2.trans (picked_skip h.1 i z).symm⟩
theorem At.next {e : Node} (h : At a s rest g d₁ r l coin e k) (p : (pickAt a s rest g d₁ r l coin k).isSome) (f : Bool) :
    At a s rest g d₁ r l coin (.next e f k) (k + 1) := ⟨h.1.trans k.le_succ, by
  show e.size + 1 = picked a s rest g d₁ r l coin e.start (k + 1)
  rw [picked_succ h.1, if_pos p, h.2]⟩
theorem at_root (x : Hash) : At a s rest g d₁ r l coin (.root x k) (k + 1) := ⟨le_rfl, picked_self.symm⟩
theorem at_first : At a s rest g d₁ r l coin .first 0 := ⟨le_rfl, picked_self.symm⟩
/-- A pick names the attempt at its place. -/
theorem pickAt_place {y} (h : pickAt a s rest g d₁ r l coin k = some y) : l[k]? = some y.1 := by
  rw [pickAt, eval_pick] at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, e, _, _, _, _, rfl⟩ := h; exact e
end
end Ogive.Pairs.Sym
