import LargeFew.Witness.Plays.Script
import LargeTables.Witness.Controls.Signer

/-! # A script for one list -/
noncomputable section
namespace LargeFew.Plays
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Item)
open MoulinTables.Witness (Steady)
open LargeTables (Long)
variable {p : Profile} (Cs : Finset p.Signer) (h : p.Signer) (n : Coin p) (msg : Bytes) (pairs : List (Name × Name)) (said : p.Said)

/-- The list, with the root zero and w* = 0. -/
def listOf : Listing p := ⟨n, msg, 0, pairs.map fun y => ⟨y.1, 0, y.2⟩⟩
def seedsOf (B : Book p) : Seeds p := ((B.records n).map (·.seeds)).getD 0
def pickOf (B : Book p) : Pick := ((B.lists h n).bind (·.picks[0]?)).getD ⟨[], 0, 0⟩
def numberOf (B : Book p) : Long := (((B.records n).bind (·.numbers 0)).map (·.2)).getD 0
/-- List with h last, the seeds, a look at the first shift, Mask on the first position, its number, Open, Answer, and the call for the verdict. -/
def serve : Steps p := let S := n.1.signers \ Cs
  (S.erase h).toList.map (fun j _ => .list j n msg 0 pairs 0) ++ ((fun _ => .list h n msg 0 pairs 0) ::
  (S.toList.map (fun j B => .seeds j n (seedsOf n B)) ++ ((fun B => .plus (seedsOf n B) (listOf n msg pairs) 0) ::
  (S.toList.map (fun j _ => .step j n [] 1 said) ++ ((fun B => .number n 0 (pickOf h n B)) ::
  (S.toList.map (fun j B => .step j n [numberOf n B] 0 said) ++ (S.toList.map (fun j _ => .step j n [] 0 said) ++
  [fun B => .ask ((B.lists h n).getD { list := listOf n msg pairs })])))))))
/-- The memory of a signer after a message on the view v. -/
def Own.sent (o : Own p) (v : View p) : Own p := { o with lists := update o.lists v.list.coin (some v), called := insert v o.called }
/-- The marks after List, and after Mask on the kit κ. -/
def Own.listed (o : Own p) (l : Listing p) : Own p :=
  { o with mark := fun y => if y ∈ l.items then .listed l.coin else o.mark y, coins := o.coins \ {l.coin} }
def Own.masked (o : Own p) (n : Coin p) (κ : Name) : Own p := { o with mark := fun y => if y = .kit κ then .masked n else o.mark y }

variable {Cs h n msg pairs said} {C : Finset p.Helper} {Q : ℕ} {H : Bytes → Out} {key : Key} {B : Book p} {V : Vault p} {c : Chal} {a κ : Name}
  {rest : List (Name × Name)}
theorem listing_eq {j} (t : B.took j = 0) : B.listing j n msg 0 pairs = listOf n msg pairs := by simp [Book.listing, listOf, t]
theorem lists_own {B' : Book p} {j l} (e : own B' j = own B j) (t : B.Lists j l) : B'.Lists j l := by
  simp only [own, Own.mk.injEq] at e
  simpa only [Book.Lists, e] using t

theorem listed (hh : h ∈ n.1.signers \ Cs) (hk : B.key = some key.pub) (took : ∀ j ∈ n.1.signers \ Cs, B.took j = 0)
    (ok : ∀ j ∈ n.1.signers \ Cs, B.Lists j (listOf n msg pairs)) (new : { list := listOf n msg pairs } ∉ B.called h) (shown : B.shown = 0)
    (barred : B.barred = fun _ => none) {l P} (next : ∀ B', B'.key = B.key → B'.shown = 0 → B'.barred = B.barred → B'.signed = msg :: B.signed →
      B'.records = update B.records n (some ⟨listOf n msg pairs, 0, fun _ => none, 0, none⟩) →
      (∀ j ∈ n.1.signers \ Cs, own B' j = ((own B j).listed (listOf n msg pairs)).sent { list := listOf n msg pairs }) → Leads H key C Cs Q l B' V P) :
    Leads H key C Cs Q (((n.1.signers \ Cs).erase h).toList.map (fun j _ => .list j n msg 0 pairs 0) ++ ((fun _ => .list h n msg 0 pairs 0) :: l)) B V P := by
  have zero (x : Ask p) : ((0 : Word), V) ∈ ((·, V) <$> unif Word).support := (PMF.mem_support_map_iff ..).2 ⟨0, PMF.mem_support_uniformOfFintype _, rfl⟩
  refine .append ((Leads.signers _ (fun j => ((own B j).listed (listOf n msg pairs)).sent { list := listOf n msg pairs }) _
    fun j hj B' s o out _ => ?_).mono fun B' V' ⟨e, s, o⟩ => ?_)
  · obtain ⟨ne, hj⟩ := mem_erase.1 hj
    have t := lists_own o (ok j hj); have oh := congrArg Own.called (out h (notMem_erase _ _))
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq] at s o oh
    rw [one_act (k := key.pub) (s.1.trans hk)]
    simp only [Book.act, listing_eq (o.2.2.2.2.1.trans (took j hj)), if_pos t]
    rw [if_neg fun g => new (by simpa [Book.send, Book.put, Book.setMarks, ne.symm, oh] using g h hh)]
    refine reaches_vault (r := (0, V)) (zero .seed) ⟨rfl, ?_, ?_, fun i hi => ?_⟩
    · simp [shared, Book.send, Book.put, Book.setMarks, s, shown]
    · simp [own, Own.sent, Own.listed, Book.send, Book.put, Book.setMarks, o, listOf]; congr!
    · simp [own, Book.send, Book.put, Book.setMarks, hi]
  · subst e
    have oh := (o h).trans (if_neg (notMem_erase _ _)); have t := lists_own oh (ok h hh)
    have others (j) (hj : j ∈ n.1.signers \ Cs) (ne : j ≠ h) := (o j).trans (if_pos (mem_erase.2 ⟨ne, hj⟩))
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq] at s oh
    refine .cons ?_
    rw [one_act (k := key.pub) (s.1.trans hk)]
    simp only [Book.act, listing_eq (oh.2.2.2.2.1.trans (took h hh)), if_pos t]
    rw [if_pos ?_, if_pos (by simp [Book.send, Book.put, Book.setMarks, s, barred])]
    · refine reaches_vault (r := (0, V')) (zero .seed) (next _ s.1 ?_ s.2.2.2.2.1 ?_ ?_ fun j hj => ?_)
      · simp [Book.note, Book.send, Book.put, Book.setMarks, s, shown]
      · simp [Book.send, Book.put, Book.setMarks, s]
      · simp [Book.note, Book.send, Book.put, Book.setMarks, s, shown, listOf]; rfl
      · by_cases ne : j = h
        · subst ne; simp [own, Own.sent, Own.listed, Book.note, Book.send, Book.put, Book.setMarks, oh, listOf]; congr!
        · rw [← others j hj ne]; simp [own, Book.note, Book.send, Book.put, Book.setMarks, ne]
    · intro j hj
      by_cases ne : j = h
      · simp [Book.send, ne]
      · have := congrArg Own.called (others j hj ne)
        simp only [own, Own.sent] at this
        simp [Book.send, Book.put, Book.setMarks, ne, this]

/-- A round of steps 2 to 4 in which all honest signers hold the view v and mask nothing. -/
theorem quiet (hk : B.key = some key.pub) {v : View p} {e} (seeds : v.seeds = some e) (coin : v.list.coin = n) (numbers : Book p → List Long) (D : List Long)
    (read : ∀ B', shared B' = shared B → numbers B' = D) (held : ∀ j ∈ n.1.signers \ Cs, B.lists j n = some v)
    (fit : v.told.length + D.length = v.picks.length ∧ v.picks.length ≤ v.list.positions.length ∧ v.answered < v.picks.length) :
    Leads H key C Cs Q ((n.1.signers \ Cs).toList.map fun j B => .step j n (numbers B) 0 said) B V fun B' V' => V' = V ∧ shared B' = shared B ∧
      ∀ j ∈ n.1.signers \ Cs, own B' j = (own B j).sent { v with steps := v.steps ++ [⟨D, [], said⟩] } := by
  refine (Leads.signers _ (fun j => (own B j).sent { v with steps := v.steps ++ [⟨D, [], said⟩] }) _ fun j hj B' s o _ _ => ?_).mono
    fun B' V' ⟨e, s, o⟩ => ⟨e, s, fun j hj => (o j).trans (if_pos hj)⟩
  rw [read B' s]
  simp only [shared, own, Prod.mk.injEq, Own.mk.injEq] at s o
  rw [one_act (k := key.pub) (s.1.trans hk)]
  simp only [Book.act, o, held j hj, Option.elim_some, seeds]
  rw [if_pos ⟨trivial, fit.1, Nat.zero_le _, fit.2.1, .inl fit.2.2⟩]
  refine reaches_pure ⟨rfl, rfl, ?_, fun i hi => ?_⟩
  · simp [own, Own.sent, Book.send, Book.put, Book.setMarks, o, seeds]
  · simp [own, Book.send, Book.put, Book.setMarks, hi]

/-- What a list leaves behind, with the pick π and the number D. -/
def served (o : Own p) (l : Listing p) (κ : Name) (said : p.Said) (π : Pick) (D : Long) : Own p :=
  let v (s : List (Step p)) : View p := ⟨l, some 0, s⟩; let s₁ : Step p := ⟨[], [π], said⟩; let s₂ : Step p := ⟨[D], [], said⟩
  ((((({ (o.listed l).sent { list := l } with lists := update o.lists l.coin (some (v [])) }).masked l.coin κ).sent (v [s₁])).sent (v [s₁, s₂])).sent
    (v [s₁, s₂, ⟨[], [], said⟩]))
theorem serves (hc : Steady H key msg c) (hh : h ∈ n.1.signers \ Cs) (hk : B.key = some key.pub) (took : ∀ j ∈ n.1.signers \ Cs, B.took j = 0)
    (ok : ∀ j ∈ n.1.signers \ Cs, B.Lists j (listOf n msg ((a, κ) :: rest))) (new : { list := listOf n msg ((a, κ) :: rest) } ∉ B.called h)
    (shown : B.shown = 0) (barred : B.barred = fun _ => none) (sure : (V.kits κ).coin.2 = 123) :
    Leads H key C Cs Q (serve Cs h n msg ((a, κ) :: rest) said) B V fun B' V' => V'.kits = V.kits ∧ B'.key = B.key ∧ B'.shown = 0 ∧ B'.barred = B.barred ∧
      B'.signed = msg :: B.signed ∧ ∃ π D f, B'.records = update B.records n (some ⟨listOf n msg ((a, κ) :: rest), 0, f, 1, some 0⟩) ∧
      ∀ j ∈ n.1.signers \ Cs, own B' j = served (own B j) (listOf n msg ((a, κ) :: rest)) κ said π D := by
  set l := listOf n msg ((a, κ) :: rest) with hl
  have coin : l.coin = n := rfl
  refine listed hh hk took ok new shown barred fun B₁ k₁ sh₁ ba₁ si₁ re₁ o₁ => ?_
  rw [← hl] at re₁ o₁
  -- The seeds.
  refine .append ((Leads.signers _ (fun j => { own B₁ j with lists := update (B.lists j) n (some ⟨l, some 0, []⟩) }) _ fun j hj B' s o _ _ => ?_).mono
    fun B₂ V₂ ⟨e, s₂, o₂⟩ => ?_)
  · have l₁ := congrArg Own.lists (o₁ j hj)
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq, Own.sent, Own.listed] at s o l₁
    have e : seedsOf n B' = 0 := by simp [seedsOf, s, re₁]
    have held : B'.lists j n = some { list := l } := by simp [o, l₁, coin]
    have g : B'.Lets C (.seeds j n 0) := by simp [Book.Lets, held, s, ba₁, barred, re₁, hl]
    rw [e, one_act (k := key.pub) (s.1.trans (k₁.trans hk))]
    simp only [Book.act, Book.onList, held, Option.elim_some, g, and_self, if_true]
    exact reaches_pure ⟨rfl, rfl, by simp [own, Book.put, o, l₁, coin], fun i hi => by simp [own, Book.put, hi]⟩
  subst e
  simp only [shared, Prod.mk.injEq] at s₂
  have k₂ := s₂.1.trans (k₁.trans hk)
  -- The shift.
  refine .cons ?_
  rw [show seedsOf n B₂ = 0 by simp [seedsOf, s₂, re₁], one_act k₂]
  obtain ⟨r, hr⟩ := (MoulinTables.lookUp V₂.shifts (0, l, 0)).support_nonempty
  have hy : r.2 (0, l, 0) = some r.1 := by
    unfold MoulinTables.lookUp at hr
    cases e : V₂.shifts (0, l, 0) with
    | none => rw [e] at hr; obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; simp
    | some y => rw [e] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact e
  refine reaches_vault (r := (r.1, { V₂ with shifts := r.2 })) ((PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩) ?_
  generalize hV : ({ V₂ with shifts := r.2 } : Vault p) = V₃
  have kits : V₃.kits = V₂.kits := hV ▸ rfl
  obtain ⟨π, pk⟩ := gives_pick (V := V₃) (l := l) hc (e := 0) (i := 0) (y := r.1) (hV ▸ hy)
  -- Mask.
  let s₁ : Step p := ⟨[], [π], said⟩
  refine .append ((Leads.signers _ (fun j => ((own B₂ j).masked n κ).sent ⟨l, some 0, [s₁]⟩) _ fun j hj B' s o _ _ => ?_).mono
    fun B₃ V₄ ⟨e, s₃, o₃⟩ => ?_)
  · have l₂ := congrArg Own.lists ((o₂ j).trans (if_pos hj))
    simp only [shared, own, Prod.mk.injEq, Own.mk.injEq] at s o l₂
    have held : B'.lists j n = some ⟨l, some 0, []⟩ := by simp [o, l₂]
    rw [one_act (k := key.pub) (s.1.trans k₂)]
    simp only [Book.act, held, Option.elim_some]
    rw [if_pos ⟨trivial, rfl, by norm_num, by simp [View.picks, hl, listOf], .inr one_pos⟩]
    refine reaches_bind (Gives.reaches (a := [some π]) (pk.bind (gives_pure _)) ?_)
    rw [if_neg (by simp)]
    refine reaches_pure ⟨rfl, rfl, ?_, fun i hi => by simp [own, Book.send, Book.put, Book.setMarks, hi]⟩
    simp [own, Own.sent, Own.masked, Book.send, Book.put, Book.setMarks, o, View.picks, Listing.at, hl, listOf, s₁]
  subst e
  replace o₃ (j) (hj : j ∈ n.1.signers \ Cs) := (o₃ j).trans (if_pos hj)
  have l₃ (j) (hj : j ∈ n.1.signers \ Cs) : B₃.lists j n = some ⟨l, some 0, [s₁]⟩ := by
    have := congrArg Own.lists (o₃ j hj); simp only [own, Own.sent] at this; simp [this, coin]
  simp only [shared, Prod.mk.injEq] at s₃
  have re₃ : B₃.records n = some ⟨l, 0, fun _ => none, 0, none⟩ := by simp [s₃, s₂, re₁, hl]
  -- The number.
  refine .cons ?_
  rw [show pickOf h n B₃ = π by simp [pickOf, l₃ h hh, View.picks, s₁], one_act (s₃.1.trans k₂)]
  simp only [Book.act, re₃, Option.elim_some]
  rw [if_pos ⟨trivial, fun j hj => ⟨⟨l, some 0, [s₁]⟩, by have := congrArg Own.called (o₃ j hj); simp only [own, Own.sent] at this; simp [this], rfl, rfl⟩⟩]
  refine reaches_vault (r := (_, V₄)) ((PMF.mem_support_pure_iff ..).2 rfl) ?_
  generalize LargeTables.statistic _ _ _ + _ = D
  generalize hB : B₃.note _ = B₄
  have o₄ (j) : own B₄ j = own B₃ j := hB ▸ rfl
  have re₄ : B₄.records = update B.records n (some ⟨l, 0, update (fun _ => none) 0 (some (π, D)), 0, none⟩) := by
    rw [← hB]; simp [Book.note, s₃, s₂, re₁, coin]
  have k₄ : B₄.key = some key.pub := hB ▸ s₃.1.trans k₂
  -- Open and Answer.
  refine .append ((quiet k₄ (v := ⟨l, some 0, [s₁]⟩) rfl coin _ [D] (fun B' s => ?_) (hB ▸ l₃) (by simp [View.told, View.picks, View.answered, s₁, hl, listOf])).mono
    fun B₅ V₅ ⟨e, s₅, o₅⟩ => ?_)
  · simp only [shared, Prod.mk.injEq] at s; simp [numberOf, s, re₄]
  subst e
  have k₅ : B₅.key = some key.pub := (congrArg (·.1) s₅).trans k₄
  refine .append ((quiet k₅ (v := ⟨l, some 0, [s₁, ⟨[D], [], said⟩]⟩) rfl coin (fun _ => []) [] (fun _ _ => rfl) (fun j hj => ?_)
    (by simp [View.told, View.picks, View.answered, s₁, hl, listOf])).mono fun B₆ V₆ ⟨e, s₆, o₆⟩ => ?_)
  · have := congrArg Own.lists (o₅ j hj); simp only [own, Own.sent] at this; simp [this, coin]
  subst e
  replace s₆ := s₆.trans s₅
  simp only [shared, Prod.mk.injEq] at s₆
  -- The verdict.
  let v : View p := ⟨l, some 0, [s₁, ⟨[D], [], said⟩, ⟨[], [], said⟩]⟩
  have l₆ : B₆.lists h n = some v := by have := congrArg Own.lists (o₆ h hh); simp only [own, Own.sent] at this; simp [this, coin, v]
  refine .cons ?_
  rw [l₆, Option.getD_some, one_act (s₆.1.trans k₄)]
  simp only [Book.act, v, coin, s₆, re₄, update_self, Option.elim_some]
  rw [if_pos ⟨trivial, fun j hj => by have := congrArg Own.called (o₆ j hj); simp only [own, Own.sent] at this; simp [this],
    by simp [View.answered, s₁], trivial, by simp [View.answered, View.told, s₁]⟩]
  have pass : (V₆.kits (l.at 0).kit).Passes (LargeTables.index D) := LargeTables.Witness.Controls.top_passes (kits ▸ sure) _
  refine reaches_vault (r := (_, V₆)) ((PMF.mem_support_pure_iff ..).2 rfl) (.nil ⟨kits, ?_, ?_, ?_, ?_, π, D, update (fun _ => none) 0 (some (π, D)), ?_, fun j hj => ?_⟩)
  · exact s₆.1.trans (k₄.trans hk.symm)
  · exact s₆.2.2.2.1.trans (hB ▸ s₃.2.2.2.1.trans (s₂.2.2.2.1.trans sh₁))
  · exact s₆.2.2.2.2.1.trans (hB ▸ s₃.2.2.2.2.1.trans (s₂.2.2.2.2.1.trans ba₁))
  · exact s₆.2.2.2.2.2.2.trans (hB ▸ s₃.2.2.2.2.2.2.trans (s₂.2.2.2.2.2.2.trans si₁))
  · simp [Book.note, s₆, re₄, coin, pass]
  · refine (o₆ j hj).trans ?_
    rw [o₅ j hj, o₄, o₃ j hj, (o₂ j).trans (if_pos hj), o₁ j hj]; rfl

end LargeFew.Plays
