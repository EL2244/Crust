import Rime.Mldsa87.Witness.Live.KeyWin
import Rime.Mldsa87.Witness.Live.SignToy
open Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Live.Sign
open Classical Function Common Finset
open Shared.Games Shared.GamesRime
open Shared.Games.Lifted (fixed_bind fixed_pure fixed_map fixed_sample)
open Rime.Live (Play Plays Goes onGame plays_of wins_of fixed_lower toyScheme toyKem toyScheme_binds)
open Rime.Live.Sign (any any_mem ev ev_mem ev_pure ev_bind ev_map ev_call ev_sample ev_each ev_ite fixed_via nd_call nd_bind nd_map nd_each nd_ite all_bind all_pure mem_bind mem_ev mem_unif mem_each scale_zero modq_zero goes_lower free)
open Rime.Mldsa87.Box
attribute [local irreducible] keyCheckOne gaussianSample cells admissible accept narrow
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))
def boxTable (o : Out) : (z : Cell ρ W) → z.Ans
  | .f _ => o | .gm _ => 0 | .ct .. => 0 | .digits .. => calm ρ | .offset .. => Classical.arbitrary _
theorem boxTable_support (o : Out) (z : Cell ρ W) : boxTable o z ∈ z.law.support := by cases z <;> exact mem_unif _
def box0 (ρ : Row) (W : World ρ.n) : Box.State ρ W := ⟨0, 0, none, none, fun _ => none, false, .empty, fun _ => body0 ρ, 0⟩
def boxed (l : List (Fin ρ.n)) (b : Book ρ W) (z : Fin W.qC → Fin ρ.K → Vec 7 Fq) : Box.State ρ W :=
  ⟨0, 0, some (some (0, 0)), some fun _ => 0, fun i => if i ∈ l then some fun _ => 0 else none, false, b, fun _ => body0 ρ, z⟩
theorem box_first (tb : (z : Cell ρ W) → z.Ans) : ((0, 0), box0 ρ W) ∈ (fixed (onGame tb) ((box ρ W C').first ())).support :=
  mem_bind (by rw [fixed_sample]; exact mem_unif (0, 0)) (mem_ev rfl)
theorem box_key (z : Zero (Gs ρ W)) (tb) :
    Goes tb (Box.answer C') (box0 ρ W) [⟨.tries, some 0⟩, ⟨.deal fun _ => 0, some 0⟩] (boxed [] .empty 0) := by
  refine .cons (s' := { box0 ρ W with star := some (some (0, 0)) }) ?_ (.cons (mem_ev ?_) (.nil _))
  · simp only [Box.answer, box0, if_true, fixed_map, fixed_sample]
    exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, zero_mem_pieceLaw z.piece z.redraw, rfl⟩
  · simp [Box.answer, box0, boxed, image_zero]
theorem box_wins (z : Zero (Gs ρ W)) : ∃ B, 0 < (box ρ W C').chance B := by
  refine wins_of (box ρ W C') (boxTable 0) (boxTable_support 0) (0, forged 0) (box_first C' _) (goes_lower (box_key C' z _)) ?_
  refine (congrArg PMF.support (fixed_lower (boxTable 0) _)).ge (mem_ev ?_)
  simp [boxed, accepted, forged, (forged_exists 0).choose_spec, cell, boxTable, size, centred, Book.empty]
theorem box_loads (z : Zero (Gs ρ W)) (tb) (l l' : List (Fin ρ.n)) (h : ∀ i ∈ l', i ∉ W.C) (n : (l ++ l').Nodup) :
    Goes tb (Box.answer C') (boxed l .empty 0) (l'.map fun i => ⟨.load i fun _ => 0, true⟩) (boxed (l ++ l') .empty 0) := by
  induction l' generalizing l with
  | nil => rw [List.append_nil]; exact .nil _
  | cons i l' ih =>
    have := ih (l ++ [i]) (fun j hj => h j (List.mem_cons_of_mem _ hj)) (by simpa using n)
    rw [List.append_assoc] at this
    refine .cons (mem_ev ?_) this
    have hi : i ∉ l := fun m => List.disjoint_of_nodup_append n m List.mem_cons_self
    have e : (if i ∈ C'.1 then fun _ => 0 else update (fun _ : PieceSet (Gs ρ W) => (0 : Pair)) C' 0) = fun _ => 0 := by
      split <;> simp
    have k : keyCheckOne ρ.nb ρ.nom ρ.off ρ.filt 0 = true := z.check i ∅
    simp only [Box.answer, boxed, ev_pure, h i List.mem_cons_self, hi, if_false, and_self, if_true, e, not_false_eq_true,
      image_zero, shareOf_zero, k, implies_true, Prod.mk.injEq, true_and, Box.State.mk.injEq, and_true]
    funext j; by_cases e : j = i <;> simp [e]
variable (hl : Rowed ρ) {l : List (Fin ρ.n)} {b : Book ρ W} {z : Fin W.qC → Fin ρ.K → Vec 7 Fq}
include hl
theorem box_commit (tb) (all : ∀ j ∉ W.C, j ∈ l) {n i S} (hn : b.fresh = some n) (hi : i ∈ Box.honest S) :
    (some (shown 0 (body0 ρ)), boxed l (b.made n (some (i, S))) z) ∈
      (fixed tb (Box.answer C' (.commit i S) (boxed l b z))).support := by
  simp only [Box.answer, boxed, hn]
  erw [if_pos ⟨hi, fun j hj => by simp [all j hj]⟩]
  rw [fixed_map, fixed_sample]
  refine (PMF.mem_support_map_iff _ _ _).2 ⟨some (body0 ρ), (PMF.mem_support_map_iff _ _ _).2
    ⟨fun j => zeroStr (slotWidth ρ j), mem_unif _, by simp only [draw_zero hl, body_of]⟩, ?_⟩
  simp only [update_eq_self]
theorem box_ask {n tk i a} (h₀ : tk.val = 0) (hm : b.may n tk 0 = some (i, a)) (hi : i ∈ l) : ∃ x z' o,
    (some (some o), boxed l (b.give n a (.inl (tk, 0)) (fun _ => true) x) z') ∈
      (fixed (boxTable fine) (Box.answer C' (.ask n tk 0) (boxed l b z))).support ∧
    ∀ k, (b.give n a (.inl (tk, 0)) (fun _ => true) x).Released a (.inl (tk, 0)) k → (o k).2.isSome := by
  have named : Named tk 0 0 := by rw [Named, h₀]; funext j; simp [tail, tag, B.slice]
  have p (x) : ev (boxTable (W := W) fine) (pick (fun y => cell (.f y)) ρ.filt x) = some ⟨x, take 64 fine, sampleInBall fine⟩ := by
    simp [pick, cell, boxTable, challenge, hl.filt]
  let x (k : Fin ρ.K) := pointAt 0 ρ.hidden 0 (aim 0 a.total k (Classical.arbitrary _) (calm ρ))
  let z' := update z n fun k => bare (body0 ρ) k (calm ρ) (sampleInBall fine) 0
  refine ⟨x, z', fun k => (true, if (b.give n a (.inl (tk, 0)) (fun _ => true) x).Released a (.inl (tk, 0)) k then
    some (a.sum (z' · k)) else none), ?_, fun k e => by simp only [e, if_true, Option.isSome_some]⟩
  simp only [Box.answer, boxed, hm]
  refine mem_bind (mem_ev rfl) (mem_bind (mem_ev rfl) (mem_bind (mem_ev (x := fun _ => calm ρ) (by rw [ev_each]; rfl)) ?_))
  erw [if_pos ⟨named, low_zero _, narrow_calm hl.lam⟩]
  refine mem_bind (x := false) (by
    rw [fixed_sample]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨1, mem_unif _, by rw [hl.eb, low_one_stop]⟩) ?_
  rw [if_neg Bool.false_ne_true]
  refine mem_bind (mem_ev (x := x) (by rw [ev_each]; rfl)) (mem_bind (mem_ev (x := fun k => some ⟨x k, take 64 fine, sampleInBall fine⟩)
    (by rw [ev_each]; exact funext fun k => p _)) (mem_bind (x := fun _ _ => 0) (by rw [fixed_sample]; exact mem_unif _) (mem_ev ?_)))
  have x0 (k) : (body0 ρ).x k = 0 := rfl
  simp only [ev_pure, hi, if_true, Option.getD_some, shareOf_zero, Option.any_some, x0, hl.accepts, Option.elim_some]
  rfl
omit hl
theorem may_of {n tk : Fin W.qC} {i S a} (h₁ : b.toks n = some (i, S)) (h₂ : b.slots tk = some a) (h₃ : a.mates i = some n)
    (h₄ : n ∉ b.asked) (h₅ : b.Room (.inl (tk, 0))) : b.may n tk 0 = some (i, a) := by
  simp [Book.may, h₁, h₂, h₃, h₄, h₅]
theorem act_eq {tk : Fin W.qC} {i S} (total lists) (h₁ : b.toks tk = some (i, S)) (h₂ : Leads i S) (h₃ : b.slots tk = none) :
    b.activate tk total lists = (true, { b with slots := update b.slots tk (some
      ⟨S, total, fun j => if j = i then some tk else (lists j).filter (b.toks · = some (j, S))⟩) }) := by
  simp only [Book.activate, h₁]; rw [if_pos ⟨h₂, h₃⟩]
include hl
variable (hQ : W.qC = 99 ∧ W.qS = 99) (S : SignerSet (Gs ρ W)) (i : Fin ρ.n) (lead : Leads i S)
include hQ lead
theorem box_plays (j : Fin ρ.n) (hj : j ∈ Box.honest S) (two : ∀ x ∈ Box.honest S, x = i ∨ x = j) :
    ∃ y, Plays (box ρ W C') y ∧ ∃ n tk mu o k, ⟨.ask n tk mu, some (some o)⟩ ∈ y ∧ (o k).2.isSome := by
  let l := (List.finRange ρ.n).filter (· ∉ W.C)
  have all : ∀ x ∉ W.C, x ∈ l := fun x hx => by simp [l, hx]
  have li : i ∈ l := all _ (mem_sdiff.1 lead.1).2
  have lj : j ∈ l := all _ (mem_sdiff.1 hj).2
  let t₀ : Fin W.qC := ⟨0, by omega⟩
  let t₁ : Fin W.qC := ⟨1, by omega⟩
  have ne : t₀ ≠ t₁ := fun e => absurd (congrArg Fin.val e) Nat.zero_ne_one
  let b₁ := (Book.empty.made t₀ (some (i, S)) : Book ρ W).made t₁ (some (j, S))
  let a : Slot ρ W := ⟨S, 0, fun x => if x = i then some t₀ else (some t₁).filter (b₁.toks · = some (x, S))⟩
  let b₂ : Book ρ W := { b₁ with slots := update b₁.slots t₀ (some a) }
  have k₀ : b₁.toks t₀ = some (i, S) := by simp [b₁, Book.made, ne]
  have k₁ : b₁.toks t₁ = some (j, S) := by simp [b₁, Book.made]
  have m₀ : a.mates i = some t₀ := if_pos rfl
  have g₀ := (box_key C' (hl.zero W) (boxTable fine)).append (box_loads C' (hl.zero W) _ [] l (fun x hx => by simpa [l] using hx)
    ((List.nodup_finRange _).filter _))
  have g₁ : Goes (boxTable fine) (Box.answer C') (boxed l .empty 0) _ (boxed l b₂ 0) :=
    .cons (box_commit C' hl _ all (n := t₀) (dif_pos t₀.2) lead.1) (.cons (box_commit C' hl _ all (n := t₁) (dif_pos t₁.2) hj)
      (.cons (s := boxed l b₁ 0) (x := .activate t₀ 0 fun _ => some t₁) (r := true) (mem_ev (by
        simp only [Box.answer, boxed, ev_pure]; rw [act_eq 0 _ k₀ lead rfl])) (.nil _)))
  have room : b₂.Room (.inl (t₀, 0)) := .inr (by
    rw [show b₂.contents = ∅ from eq_empty_of_forall_notMem (by simp [b₂, b₁, Book.contents, Book.made, Book.empty]), hQ.2]; simp)
  have fin {s : Box.State ρ W} {y o} (go : Goes (boxTable fine) (Box.answer C') (boxed l b₂ 0) y s)
      (m : ⟨.ask t₀ t₀ 0, some (some o)⟩ ∈ y) (r : ∀ k, (o k).2.isSome) :
      ∃ y, Plays (box ρ W C') y ∧ ∃ n tk mu o k, ⟨.ask n tk mu, some (some o)⟩ ∈ y ∧ (o k).2.isSome :=
    ⟨_, plays_of (box ρ W C') _ (boxTable_support fine) (box_first C' _) (goes_lower (g₀.append (g₁.append go))), _, _, _, _,
      ⟨0, hl.pos⟩, List.mem_append_right _ (List.mem_append_right _ m), r _⟩
  by_cases e : j = i
  · obtain ⟨x, z, o, q, r⟩ := box_ask C' hl (z := 0) rfl (may_of (b := b₂) k₀ (update_self ..) m₀ (by simp [b₂, b₁, Book.made, Book.empty]) room) li
    exact fin (.cons q (.nil _)) List.mem_cons_self fun k => r k fun x hx => by
      obtain rfl : x = i := (two x hx).elim id (·.trans e)
      exact ⟨t₀, m₀, fun _ => true, by simp [Book.give, Book.note], rfl⟩
  · have m₁ : a.mates j = some t₁ := by simp [a, e, k₁]
    obtain ⟨x, z, o, q, -⟩ := box_ask C' hl (z := 0) rfl (may_of (b := b₂) k₁ (update_self ..) m₁ (by simp [b₂, b₁, Book.made, Book.empty]) room) lj
    obtain ⟨x', z', o', q', r⟩ := box_ask C' hl (z := z) rfl (may_of (b := b₂.give t₁ a (.inl (t₀, 0)) (fun _ => true) x) (n := t₀) (tk := t₀) k₀
      (by simp [Book.give, Book.note, b₂]) m₀ (by simp [Book.give, Book.note, b₂, b₁, Book.made, Book.empty, ne])
      (.inl (mem_biUnion.2 ⟨t₁, mem_univ _, by simp [Book.give, Book.note]⟩))) li
    refine fin (.cons q (.cons q' (.nil _))) (List.mem_cons_of_mem _ List.mem_cons_self) fun k => r k fun x hx => ?_
    rcases two x hx with rfl | rfl
    · exact ⟨t₀, m₀, fun _ => true, by simp [Book.give, Book.note], rfl⟩
    · exact ⟨t₁, m₁, fun _ => true, by simp [Book.give, Book.note, ne.symm], rfl⟩
end Rime.Mldsa87.Live.Sign
