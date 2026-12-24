import MoulinCores.Proof.Engine.KeyedFirst.TablesTall

/-! # First kind on keys: both messages as a few reads of cells in one order -/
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

/-! ## On keys -/
/-- The pad of `j` with `i`, from a row and from the known keys. -/
def padsOf (s : K.Memory Z) (j : p.Party) (c : p.Crew) (d : F.Dg) (l : Label F.rings) (ρ : Sym2 p.Party → l.Msg) (i : p.Party) : l.Msg :=
  if s(j, i) ∈ quiet C then ρ s(j, i) else padFor (m := Id) (L.pad (keysOf Z w L.toLayer s j i)) s(j, i) c d l
/-- The hand pad from `a` toward `b`, as `j` gets it with `i`. -/
def handsOf (s : K.Memory Z) (j i a b : p.Party) (c : p.Crew) (g : ℕ → Option F.Dg) (n : ℕ) (y : Lot) (ρ : p.Party → p.Party → y.Msg F.rings) : y.Msg F.rings :=
  if s(a, b) ∈ quiet C then ρ a b else handFor (m := Id) (L.pad (keysOf Z w L.toLayer s j i)) a b c g n y
/-- The rows, as pads, hand pads and keys. -/
def padsAt (c : p.Crew) (d : F.Dg) (l : Label F.rings) : First.Code F _ (Tall F C C') (Sym2 p.Party → l.Msg) := padRow c d l <$> row (.round (use l) c d)
@[inherit_doc padsAt] def handsAt (c : p.Crew) (g : ℕ → Option F.Dg) (n : ℕ) (y : Lot) : First.Code F _ (Tall F C C') (p.Party → p.Party → y.Msg F.rings) :=
  handRow c g n y <$> row (handSheet c g n y)
@[inherit_doc padsAt] def ownAt (d : F.Dg) : First.Code F _ (Tall F C C') (p.Party → Twin F.rings) :=
  (fun (ρ : Row (Seated F.rings F.Dg) (.own d)) j => ρ (.inr (.inr j))) <$> row (.own d)
/-- The message on keys. -/
def sendT (key : Key) (u : Full Z) (r : MoulinCores.Request p) (j : p.Party) (l : Label F.rings) : First.Code F _ (Tall F C C') l.Msg :=
  let s := u.1.1; let m := u.1.2.1; let κ := l.kit; let c := (desk s.base.toFront s.more).crew r l; let g := digests s j; let d := L.digest (title g l)
  look .tagKeys >>= fun T => if Ends l then
    blindAt (ridOf u.1.2.2 κ.1) >>= fun bl => screenAt (ridOf u.1.2.2 κ.1) κ.2 >>= fun sc => handsAt c g κ.1 (.pool κ.1) >>= fun ρ₁ =>
      handsAt c g κ.1 (.kit κ) >>= fun ρ₂ => handsAt c g κ.1 (.nonce (r.nonce l.attempt.2)) >>= fun ρ₃ => keysFor ((· j) <$> ownAt d) l >>= fun ξ =>
      padsAt c d l >>= fun ρ => (· - extra panel L Z w u.1.2 j l) <$>
        formed panel c (termOf panel key s r j l T (held (piecesAt X u.1.2.2 j κ (bl, sc)) j)) j l (padsOf L Z w m j c d l ρ)
          (fun i => handsOf L Z w m j i i j c g κ.1 (.pool κ.1) ρ₁) (fun i => handsOf L Z w m j i i j c g κ.1 (.kit κ) ρ₂)
          (fun i => handsOf L Z w m j i i j c g κ.1 (.nonce (r.nonce l.attempt.2)) ρ₃) ξ
  else padsAt c d l >>= fun ρ => (· - extra panel L Z w u.1.2 j l) <$>
    formed panel c (termOf panel key s r j l T ⟨0, 0, 0⟩) j l (padsOf L Z w m j c d l ρ) 0 0 0 0
/-- Code for a kit alone. -/
def forKit {Q β : Type} {A : Q → Type} [Zero β] (x : Name → First.Code F Q A β) : Lot → First.Code F Q A β | .kit κ => x κ | _ => pure 0
/-- The deposit on keys. -/
def giveT (key : Key) (u : Full Z) (c : p.Crew) (j : p.Party) (y : Lot) : First.Code F _ (Tall F C C') (y.Msg F.rings) :=
  let s := u.1.1; let x := lot (desk s.base.toFront s.more) y
  blindAt (ridOf u.1.2.2 x.2.1) >>= fun bl => forKit (fun κ => screenAt (ridOf u.1.2.2 κ.1) κ.2) y >>= fun sc => handsAt c (helps s j) x.2.1 y >>= fun ρ =>
    pure ((products (panel c) (s.base.slots ⟨.kits, c, 0, 0, fun _ _ => none⟩ 0 x.2) (held (piecesAt X u.1.2.2 j x.2 (bl, sc)) j)
      (Frame.Home.points { s.base with results := s.helped } key j 0 x.1 x.2) j).part y +
      ∑ l ∈ p.signers c, handsOf L Z w u.1.2.1 j l j l c (helps s j) x.2.1 y ρ - gift L Z w u.1.2 j y)
def wayT : Way Z _ (Tall F C C') := ⟨tallCall, fun _ _ => pure none, sendT panel X L Z w, giveT panel X L Z w⟩

variable {σ : Type} (h : (c : (F.setting C C').Both) → σ → PMF (Both.Ans _ c × σ))
theorem cells_tall : Cells (coded F (tall h)) (Sum.elim (Sum.elim (Sum.elim (Sum.elim (fun _ => False) fun _ => True) fun _ => True) fun _ => True)
    fun _ => True) := cells_coded (((cells_none (H := h)).below _).below _)
theorem hidden_inl (a : Sym2 p.Party) : (.inl a : Sym2 p.Party ⊕ p.Party) ∈ hidden C ↔ a ∈ quiet C := inl_mem_disjSum
theorem asked_has {s j i z t ρ} (e : Has (coded F (tall h)) t (.inl (.inl (.inl (.inr (seat z).2)))) ρ) :
    lawWith (coded F (tall h)) (asked L Z w padT s j i z) t =
      .pure (if z.key ∈ hidden C then unseat z (ρ (seat z).1) else L.pad (keysOf Z w L.toLayer s j i) z, t) := by
  unfold asked
  split
  exacts [e.map fun ρ : Row (Seated F.rings F.Dg) _ => unseat z (ρ (seat z).1), rfl]
theorem pads_blurs (s j c d) (l : Label F.rings) : Blurs (coded F (tall h))
    (each p.N fun i => if i = j then pure 0 else padFor (m := First.Code F _ (Tall F C C')) (asked L Z w padT s j i) s(j, i) c d l)
    ((fun ρ i => if i = j then 0 else padsOf L Z w s j c d l ρ i) <$> padsAt c d l) := by
  rw [padsAt, Functor.map_map]
  refine .of_idle ((cells_tall h).idle (.inl (.inl (.inl (.inr _)))) trivial) fun t r hr => each_fixed fun i => ?_
  have has := ((cells_tall h).sets (.inl (.inl (.inl (.inr _)))) t r trivial hr).1
  split
  · rfl
  · cases l <;> exact (asked_has L Z w h has).trans (congrArg (fun x => PMF.pure (x, r.2)) (if_congr (hidden_inl _) rfl rfl))
theorem hands_blurs (s j c g n y) (S : Finset p.Party) (a b : p.Party → p.Party) : Blurs (coded F (tall h))
    (each p.N fun i => if i ∈ S then handFor (m := First.Code F _ (Tall F C C')) (asked L Z w padT s j i) (a i) (b i) c g n y else pure 0)
    ((fun ρ i => if i ∈ S then handsOf L Z w s j i (a i) (b i) c g n y ρ else 0) <$> handsAt c g n y) := by
  rw [handsAt, Functor.map_map]
  refine .of_idle ((cells_tall h).idle (.inl (.inl (.inl (.inr _)))) trivial) fun t r hr => each_fixed fun i => ?_
  have has := ((cells_tall h).sets (.inl (.inl (.inl (.inr _)))) t r trivial hr).1
  split
  · cases y <;> exact (asked_has L Z w h has).trans (congrArg (fun x => PMF.pure (x, r.2)) (if_congr (hidden_inl _) rfl rfl))
  · rfl
theorem handSum_blurs {β : Type} (s j c g n y) (k : y.Msg F.rings → First.Code F _ (Tall F C C') β) : Blurs (coded F (tall h))
    (handSum panel L Z w padT s j c g n y >>= k) (handsAt c g n y >>= fun ρ => k (∑ i ∈ panel c \ p.signers c, handsOf L Z w s j i i j c g n y ρ)) := by
  have := (hands_blurs L Z w h s j c g n y (panel c \ p.signers c) id fun _ => j).left fun v => k (∑ i, v i)
  simpa only [handSum, summed, bind_map_left, sum_ite_mem, univ_inter, id] using this
theorem padded_blurs (s j c d t) (l : Label F.rings) (x ξ) : Blurs (coded F (tall h))
    (padded c t j l (fun i => padFor (m := First.Code F _ (Tall F C C')) (asked L Z w padT s j i) s(j, i) c d l) x ξ)
    (padsAt c d l >>= fun ρ => cover c ξ j l (l.gather c j fun O => t ξ l O + x + ∑ i ∈ O.erase j, signed j i (padsOf L Z w s j c d l ρ i))) := by
  refine ((pads_blurs L Z w h s j c d l).left _).trans (.of_eq ?_)
  rw [bind_map_left]
  congr; funext ρ; congr; funext O; congr 1
  exact sum_congr rfl fun i m => congrArg _ (if_neg (ne_of_mem_erase m))
theorem sendT_blurs (key u r j l) : Blurs (coded F (tall h)) (sendOn panel L Z w padT (pointsT X Z) key u r j l) (sendT panel X L Z w key u r j l) := by
  by_cases e : Ends l
  · rw [sendOn_ends (h := e)]
    refine .right _ fun T => ?_
    simp only [if_pos e, pointsT, LawfulMonad.bind_assoc, pure_bind, map_bind]
    have hs := @handSum_blurs p F panel C C' K L B RB Z w σ h
    refine .right _ fun bl => .right _ fun sc => Blurs.trans (hs _ _ _ _ _ _ _) (.right _ fun ρ₁ => Blurs.trans (hs _ _ _ _ _ _ _) (.right _ fun ρ₂ =>
      Blurs.trans (hs _ _ _ _ _ _ _) (.right _ fun ρ₃ => .bind (.of_eq ?_) fun ξ => Blurs.trans (Blurs.left (padded_blurs L Z w h _ _ _ _ _ _ _ _) _) (.of_eq ?_))))
    · cases l <;> rfl
    · exact LawfulMonad.bind_assoc ..
  · rw [sendOn_early (h := e)]
    refine .right _ fun T => ?_
    rw [if_neg e]
    refine Blurs.trans (Blurs.left (padded_blurs L Z w h _ _ _ _ _ _ _ _) _) (.of_eq ((LawfulMonad.bind_assoc ..).trans ?_))
    cases l <;> first | rfl | exact absurd trivial e
theorem held_blind {P P' : Sets p.Party p.f → Twin F.rings × Twin F.rings × (p.Party → Twin F.rings)} (e : ∀ U, (P U).1 = (P' U).1) (j) :
    (held P j).blind = (held P' j).blind := by simp only [held, e]
theorem part_blind {R : Rings p} {b b' : Held R} (e : b.blind = b'.blind) (O holds x j) {y : Lot} (k : ∀ κ, y ≠ .kit κ) :
    (products O holds b x j).part y = (products O holds b' x j).part y := by
  cases y
  case kit => exact absurd rfl (k _)
  all_goals simp only [products, MoulinCores.Wire.First.Products.part, e]
theorem giveT_blurs (key u c j y) : Blurs (coded F (tall h)) (giveOn panel L Z w padT (pointsT X Z) key u c j y) (giveT panel X L Z w key u c j y) := by
  have last (f : y.Msg F.rings → y.Msg F.rings) (n) : Blurs (coded F (tall h)) ((each p.N fun l => if l ∈ p.signers c then
      handFor (m := First.Code F _ (Tall F C C')) (asked L Z w padT u.1.2.1 j l) j l c (helps u.1.1 j) n y else pure 0) >>= fun pads => pure (f (∑ l, pads l)))
      (handsAt c (helps u.1.1 j) n y >>= fun ρ => pure (f (∑ l ∈ p.signers c, handsOf L Z w u.1.2.1 j l j l c (helps u.1.1 j) n y ρ))) := by
    have := (hands_blurs L Z w h u.1.2.1 j c (helps u.1.1 j) n y (p.signers c) (fun _ => j) id).left fun v => pure (f (∑ i, v i))
    simpa only [bind_map_left, sum_ite_mem, univ_inter, id] using this
  simp only [giveOn, giveT, pointsT, LawfulMonad.bind_assoc, pure_bind]
  refine .right _ fun bl => ?_
  by_cases k : ∃ κ, y = .kit κ
  · obtain ⟨κ, rfl⟩ := k
    exact .right _ fun sc => last (fun v => _ + v - _) _
  have e : forKit (fun κ => screenAt (C := C) (C' := C') (ridOf u.1.2.2 κ.1) κ.2) y = pure 0 := by
    cases y <;> first | rfl | exact absurd ⟨_, rfl⟩ k
  have same (sc) := part_blind (held_blind (P := piecesAt X u.1.2.2 j (lot (desk u.1.1.base.toFront u.1.1.more) y).2 (bl, sc))
    (P' := piecesAt X u.1.2.2 j (lot (desk u.1.1.base.toFront u.1.1.more) y).2 (bl, 0)) (fun U => by unfold piecesAt; split_ifs <;> rfl) j)
    (k := fun κ q => k ⟨κ, q⟩)
  rw [e, pure_bind]
  simp only [same]
  refine .trans ?_ (last (fun v => _ + v - _) _)
  unfold screenAt
  split
  · exact (BlursOn.skip (cells_tall h) (c := .inl (.inl (.inr _))) trivial lasts_true fun _ => .of_eq rfl).all
  · exact .refl _

end MoulinCores.Run.First.Keyed
