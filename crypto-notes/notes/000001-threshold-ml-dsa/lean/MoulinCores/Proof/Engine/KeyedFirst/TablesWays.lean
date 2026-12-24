import MoulinCores.Proof.Engine.KeyedFirst.Plan
import MoulinCores.Proof.Engine.KeyedFirst.TablesTools
import MoulinCores.Proof.Engine.KeyedFirst.TablesTerms

/-! # First kind on keys: ways to form messages, under other calls -/
noncomputable section
namespace MoulinCores.Run.First.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Rings Tested)
open MoulinCores.Wire.First (Label Lot Twin Tag Named Hidden Table With look cover joined tagOf tagKey testing)
open Frame.Supply (Port Post moves quiet)
open Run.Keyed (Below passed starPr)
open Run.Stack (keysOf)
variable {p : Profile} {F : Frame p} (panel : p.Crew → Finset p.Party) {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C')
  (L : Later K) {B α : Type} {RB : B → Type} (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z)
  (ν : Vec 5 Short → PMF Pair) (N : Counts)
variable {Q Q' σ : Type} {A : Q → Type} {A' : Q' → Type} (g : (c : Q) → Prog Q' A' (A c))
/-- The calls of code, answered in another way. -/
abbrev lower : (c : (Q ⊕ Bytes) ⊕ Table F.rings) → First.Code F Q' A' (Two (Two A fun _ => Out) Table.Val c) := raise (raise g)
theorem port_lower (x : Prog Q A α) : (port (F := F) x).via (lower g) = port (x.via g) := by
  simp only [port, via_via]
  congr; funext c
  simp only [outer, via_call, raise, via_via]
theorem lifted_lower (emb) (x : First.Code F (F.setting C C').Both (Both.Ans _) α) :
    (lifted emb x).via (lower g) = lifted (fun c => (emb c).via g) x := by
  rw [lifted, lifted, via_via]; congr; funext c
  rcases c with (_ | _) | _
  exacts [port_lower .., rfl, rfl]
variable {Z} in
/-- The way, with its calls answered by `g`. -/
def Way.below (W : Way Z Q A) : Way Z Q' A' where
  emb c := (W.emb c).via g
  peek j m := (W.peek j m).via g
  send key u r j l := (W.send key u r j l).via (lower g)
  give key u c j y := (W.give key u c j y).via (lower g)
theorem host_lower (W : Way Z Q A) (key c u) :
    (hostBy (RB := RB) panel X L opens Z w ν N key W c u).via (lower g) = hostBy panel X L opens Z w ν N key (W.below g) c u := by
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, _⟩ | _ | _ | _) | _
  case inr.inl.late =>
    simp only [hostBy, lateBy, via_ite, via_bind, via_via]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    congr 1
    · congr; funext c; rcases c with _ | _ <;> rfl
    · funext r
      split
      · rw [via_bind]; rfl
      · rfl
      · rfl
  case inr.inl.answer =>
    simp only [hostBy, answerBy]
    split
    · split
      exacts [rfl, via_map ..]
    · rfl
  case inr.inl.deposit =>
    simp only [hostBy, depositBy]
    split
    exacts [via_map .., rfl]
  case inr.inl.collect =>
    simp only [hostBy, collectBy, via_bind, lifted_lower, via_ite, port_lower]; rfl
  all_goals simp only [hostBy, via_map, lifted_lower]; rfl
variable {Y : Type} (show' : Vec 5 ℤ → PMF Y) (P : Y → Caller K B RB (Bytes × Sig))
theorem inner_lower (W : Way Z Q A) :
    (inner panel X L opens Z w ν N W show' P).via (lower g) = inner panel X L opens Z w ν N (W.below g) show' P := by
  simp only [inner, via_bind, via_sample, via_serve, via_accepts', via_pure, host_lower]
  rfl
theorem inner_blurs {H : (c : (Q ⊕ Bytes) ⊕ Table F.rings) → σ → PMF (Two (Two A fun _ => Out) Table.Val c × σ)} {W W' : Way Z Q A} (emb : W.emb = W'.emb)
    (peek : W.peek = W'.peek) (send : ∀ key u r j l, Blurs H (W.send key u r j l) (W'.send key u r j l))
    (give : ∀ key u c j y, Blurs H (W.give key u c j y) (W'.give key u c j y)) :
    Blurs H (inner panel X L opens Z w ν N W show' P) (inner panel X L opens Z w ν N W' show' P) := by
  refine .right _ fun key => .right _ fun o => .left (.serve (fun c u => ?_) _ _) _
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, _⟩ | _ | _ | _) | _
  case inr.inl.late =>
    simp only [hostBy, lateBy]
    split
    · refine .right _ fun r => ?_
      split
      exacts [Blurs.left (send _ _ _ _ _) _, .refl _, .refl _]
    · exact .refl _
  case inr.inl.answer =>
    simp only [hostBy, answerBy]
    split
    · split
      exacts [.refl _, Blurs.left (send _ _ _ _ _) _]
    · exact .refl _
  case inr.inl.deposit =>
    simp only [hostBy, depositBy]
    split
    exacts [Blurs.left (give _ _ _ _ _) _, .refl _]
  case inr.inl.collect => simp only [hostBy, collectBy, emb, peek]; exact .refl _
  all_goals simp only [hostBy, emb]; exact .refl _

variable (pad : (z : Pad p F.Dg) → Prog Q A (z.Val F.rings)) (points : Full Z → p.Party → Name → First.Code F Q A (Held F.rings))
theorem asked_lower (s j i z) : (asked L Z w pad s j i z).via (lower g) = asked L Z w (fun z => (pad z).via g) s j i z := by
  unfold asked; split
  exacts [port_lower .., rfl]
theorem cover_lower (c ξ j) (l : Label F.rings) (m) : (cover c ξ j l m : First.Code F Q A _).via (lower g) = cover c ξ j l m := by cases l <;> rfl
/-- The keys of an answer. -/
def keysFor (keys : First.Code F Q A (Twin F.rings)) : Label F.rings → First.Code F Q A (Twin F.rings) | .answer .. => keys | _ => pure 0
/-- The sum of the hand pads of all helpers. -/
def summed (c : p.Crew) {M : Type} [AddCommMonoid M] (hand : p.Party → First.Code F Q A M) : First.Code F Q A M :=
  (fun h => ∑ i, h i) <$> each p.N fun i => if i ∈ panel c \ p.signers c then hand i else pure 0
/-- The pads with all other holders, and the message. -/
def padded (c : p.Crew) (t : Twin F.rings → (l : Label F.rings) → Finset p.Party → l.Msg) (j : p.Party) (l : Label F.rings)
    (pad : p.Party → First.Code F Q A l.Msg) (h : l.Msg) (ξ : Twin F.rings) : First.Code F Q A l.Msg :=
  (each p.N fun i => if i = j then pure 0 else pad i) >>= fun pads => cover c ξ j l (l.gather c j fun O => t ξ l O + h + ∑ i ∈ O.erase j, signed j i (pads i))
/-- The terms of `j`, for the tag keys `T` and the points `b`. -/
def termOf (key : Key) (s : First.Home F C C') (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) (T : p.Party → F.rings.Weights) (b : Held F.rings)
    (ξ : Twin F.rings) : (l : Label F.rings) → Finset p.Party → l.Msg :=
  term panel ((desk s.base.toFront s.more).crew r l) (s.base.slots r l.attempt l.kit) b (fun O i k => let h := s.more.key.sigma i k
    F.F.pts.weight (F.F.slot h.1) O j * F.rings.pointOf C'.1 j .low h
      (-16 * (tagOf (tagKey C'.1 s.more.key.tagKey T i) 0 (scale (n := 6) (Pi.single k 1) fun x => F.embQ (key.2.2 x))).1))
    (s.base.points key j l.attempt (r.nonce l.attempt.2) l.kit) (s.masks j l.attempt) (s.base.noise l.attempt j) ξ j
/-- The sum of the hand pads toward `j` for a lot. -/
def handSum (s : K.Memory Z) (j : p.Party) (c : p.Crew) (d : ℕ → Option F.Dg) (n : ℕ) (y : Lot) : First.Code F Q A (y.Msg F.rings) :=
  summed panel c fun i => handFor (m := First.Code F Q A) (asked L Z w pad s j i) i j c d n y
theorem sendOn_early (key u r j) {l : Label F.rings} (h : ¬ Ends l) : sendOn panel L Z w pad points key u r j l = look .tagKeys >>= fun T =>
    let c := (desk u.1.1.base.toFront u.1.1.more).crew r l
    (· - extra panel L Z w u.1.2 j l) <$> padded c (termOf panel key u.1.1 r j l T ⟨0, 0, 0⟩) j l
      (fun i => padFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) s(j, i) c (L.digest (title (digests u.1.1 j) l)) l) 0 0 := by
  cases l <;> first | rfl | exact absurd trivial h
theorem sendOn_ends (key u r j) {l : Label F.rings} (h : Ends l) : sendOn panel L Z w pad points key u r j l = look .tagKeys >>= fun T =>
    points u j l.kit >>= fun b =>
    let c := (desk u.1.1.base.toFront u.1.1.more).crew r l; let d := L.digest (title (digests u.1.1 j) l)
    let hand := handSum panel L Z w pad u.1.2.1 j c (digests u.1.1 j) l.kit.1
    (· - extra panel L Z w u.1.2 j l) <$> (hand (.pool l.kit.1) >>= fun h₁ => hand (.kit l.kit) >>= fun h₂ => hand (.nonce (r.nonce l.attempt.2)) >>= fun h₃ =>
      keysFor (port (pad (.own j d))) l >>= fun ξ => padded c (termOf panel key u.1.1 r j l T b) j l
        (fun i => padFor (m := First.Code F Q A) (asked L Z w pad u.1.2.1 j i) s(j, i) c d l) (handed (joined h₁ h₂ h₃) l) ξ) := by
  cases l <;> first | rfl | exact h.elim
theorem padFor_lower (f : (z : Pad p F.Dg) → First.Code F Q A (z.Val F.rings)) (a c d l) : (padFor (m := First.Code F Q A) f a c d l).via (lower g) =
    padFor (m := First.Code F Q' A') (fun z => (f z).via (lower g)) a c d l := by cases l <;> rfl
theorem handFor_lower (f : (z : Pad p F.Dg) → First.Code F Q A (z.Val F.rings)) (j i c d n y) : (handFor (m := First.Code F Q A) f j i c d n y).via (lower g) =
    handFor (m := First.Code F Q' A') (fun z => (f z).via (lower g)) j i c d n y := by cases y <;> rfl
theorem handSum_lower (s j c d n y) : (handSum panel L Z w pad s j c d n y).via (lower g) = handSum panel L Z w (fun z => (pad z).via g) s j c d n y := by
  simp only [handSum, summed, handFor_lower, via_map, via_each, via_ite, via_pure, asked_lower]
theorem keysFor_lower (x : First.Code F Q A (Twin F.rings)) (l) : (keysFor x l).via (lower g) = keysFor (x.via (lower g)) l := by cases l <;> rfl
theorem sendOn_lower (key u r j l) : (sendOn panel L Z w pad points key u r j l).via (lower g) =
    sendOn panel L Z w (fun z => (pad z).via g) (fun u j κ => (points u j κ).via (lower g)) key u r j l := by
  have look' : (look .tagKeys : First.Code F Q A _).via (lower g) = look .tagKeys := rfl
  by_cases h : Ends l
  · rw [sendOn_ends (h := h), sendOn_ends (h := h)]
    have h₁ (s j c d n m) := handSum_lower panel L Z w g pad s j c d n (.pool m)
    have h₂ (s j c d n m) := handSum_lower panel L Z w g pad s j c d n (.kit m)
    have h₃ (s j c d n m) := handSum_lower panel L Z w g pad s j c d n (.nonce m)
    simp only [padded, keysFor_lower, padFor_lower, via_bind, via_map, via_each, via_ite, via_pure, asked_lower, port_lower, cover_lower, look', h₁, h₂, h₃]
  · rw [sendOn_early (h := h), sendOn_early (h := h)]
    simp only [padded, padFor_lower, via_bind, via_map, via_each, via_ite, via_pure, asked_lower, cover_lower, look']
theorem giveOn_lower (key u c j y) : (giveOn panel L Z w pad points key u c j y).via (lower g) =
    giveOn panel L Z w (fun z => (pad z).via g) (fun u j κ => (points u j κ).via (lower g)) key u c j y := by
  simp only [giveOn, handFor_lower, via_bind, via_each, via_ite, via_pure, asked_lower]
variable {H : (c : (Q ⊕ Bytes) ⊕ Table F.rings) → σ → PMF (Two (Two A fun _ => Out) Table.Val c × σ)} {points}
  {points' : Full Z → p.Party → Name → First.Code F Q A (Held F.rings)}
  (e : ∀ u j κ, Blurs H (points u j κ) (points' u j κ))
include e
theorem sendOn_blurs (key u r j l) : Blurs H (sendOn panel L Z w pad points key u r j l) (sendOn panel L Z w pad points' key u r j l) := by
  refine .right _ fun T => ?_
  cases l
  exacts [.refl _, .refl _, Blurs.left (e _ _ _) _, Blurs.left (e _ _ _) _]
theorem giveOn_blurs (key u c j y) : Blurs H (giveOn panel L Z w pad points key u c j y) (giveOn panel L Z w pad points' key u c j y) := Blurs.left (e _ _ _) _

end MoulinCores.Run.First.Keyed
