import MoulinCores.Proof.Engine.Keyed.Plan
import MoulinCores.Proof.Engine.Keyed.Terms

/-! # Second kind on keys: the middle game on rows of pads -/
noncomputable section
namespace MoulinCores.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Common.Prog Tabled
open MoulinCores.Wire (Label Tested Rings With look Message Table)
open GyreHelped.Links (eachOf)
open Run.Frame Frame.Supply
open scoped ENNReal

section Labels
variable {p : Profile} {R : Rings p} {D : Type}
/-- The use of the pads under a label. -/
def use : Label → Use | .top .. => .top | .stage _ s _ => .stage s | .release .. => .release
/-- A row of pads, as the pads of a label. -/
def asPads (d : D) : (l : Label) → Row (Pad.Val (p := p) (D := D) R) (use l, d) ≃ (Sym2 p.Party → l.Msg R) | .top .. | .stage .. | .release .. => .refl _
theorem coupled_pads (d : D) (l : Label) :
    Coupled (fun a b => asPads d l a = b) 1 0 (rowLaw (Pad.Val (p := p) (D := D) R) (use l, d)) (Table.law (R := R) (.pads l)) := by
  cases l <;> exact coupled_row _
theorem send_raise {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} (g : (c : Q) → Prog Q' A' (A c)) (c holds lead x y j) (l : Label) (pad seed) :
    (send (R := R) c holds lead x y j l pad seed).via (raise g) = send c holds lead x y j l (fun i => (pad i).via (raise g)) fun U => (seed U).via (raise g) := by
  cases l <;> simp only [send, via_bind, via_each, via_ite, via_pure, eachOf, via_map]
  refine congrArg _ (funext fun P => congrArg (Prog.ask _) (funext fun χ => congrArg _ (funext fun m => ?_)))
  split <;> rfl
end Labels

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {K : F.Supply C C'} (X : F.Rules C C') (L : Later K) {B α : Type} {RB : B → Type}
  (opens : B → Option (K.setup.Id × K.setup.H × K.setup.Terms)) (Z : K.setup.Simulator B RB) (w : K.Lots Z) (ν : Vec 5 Short → PMF Pair) (N : Counts)
variable (F C C') in
/-- The answers to calls of the functionality, of rows of pads and of pieces of the hidden seed. -/
abbrev Tall : ((F.setting C C').Both ⊕ Use × F.Dg × p.Crew) ⊕ F.Dg → Type :=
  Two (Two (Both.Ans _) (Row (Pad.Val (p := p) (D := F.Dg × p.Crew) F.rings))) fun _ => F.rings.Secrets
variable (F) in
/-- The tables for `H` and for the oracles after the message, above a host. -/
def coded {Q σ : Type} {A : Q → Type} (h : (c : Q) → σ → PMF (A c × σ)) := under (under h (keeps fun _ : Bytes => unif Out)) (keeps (Table.law (R := F.rings)))
/-- The tables of rows and of pieces, above a host for the functionality. -/
def tall {σ : Type} (h : (c : (F.setting C C').Both) → σ → PMF (Both.Ans _ c × σ)) :=
  under (under h (keeps (rowLaw (Pad.Val (p := p) (D := F.Dg × p.Crew) F.rings)))) (keeps fun _ : F.Dg => unif F.rings.Secrets)
/-- A call from code. -/
abbrev cell {Q : Type} {A : Q → Type} (c : Q) : F.Code Q A (A c) := call (R := Two (Two A fun _ => Out) Table.Val) (.inl (.inl c))
/-- The pads of `j`, from a row and from the known keys. -/
def padsOf (s : K.Memory Z) (j : p.Party) (d : F.Dg × p.Crew) (l : Label) (ρ : Sym2 p.Party → l.Msg F.rings) (i : p.Party) : l.Msg F.rings :=
  if s(j, i) ∈ quiet C then ρ s(j, i) else padFor (m := Id) (L.pad (layerKey L Z w s s(j, i))) s(j, i) d l
/-- The message that reads one cell for the hidden pieces and one row of pads. -/
def sendT (key : Key) (u : St Z) (req : MoulinCores.Request p) (j : p.Party) (l : Label) : F.Code _ (Tall F C C') (l.Msg F.rings) :=
  let a := l.attempt; let t := title p (digests u.1 j) l; let P := pieces L Z w u.2.1 (L.name t)
  secretsBy ((fun v : F.rings.Secrets => v + sums req.crew P) <$> cell (A := Tall F C C') (.inr (L.name t))) l >>= fun sχ =>
    cell (A := Tall F C C') (.inl (.inr (use l, L.digest t, req.crew))) >>= fun ρ =>
      formed C' ⟨req.crew, u.1.slots req a l.kit, marks req.crew P, u.1.lead j a⟩ (u.1.points key j a (req.nonce a.2) l.kit) (u.1.noise a j) j l sχ
        (padsOf L Z w u.2.1 j (L.digest t, req.crew) l (asPads _ l ρ))
/-- The run inside its tables. -/
def inner {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c))
    (snd : Key → St Z → MoulinCores.Request p → p.Party → (l : Label) → F.Code Q A (l.Msg F.rings)) (P : Opened → Player K B RB (Bytes × Sig)) :
    F.Code Q A (Prop × List (Title F.Dg)) := do
  let key ← sample (ideal Stock.key); let o ← sample (opened key.2.1)
  let r ← (P o).serve (hostBy X L opens Z w ν N key emb (snd key)) (({}, K.first Z w, {}), [])
  pure ((← accepts hashed 55 key.pub.pk r.1.1 r.1.2) ∧ r.2.1.1.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.1.1.desk.book.signed, r.2.2)
theorem playBy_eq {Q : Type} {A : Q → Type} (emb : (c : (F.setting C C').Both) → Prog Q A (Both.Ans _ c)) (snd) (P : Opened → Player K B RB (Bytes × Sig)) :
    playBy X L opens Z w ν N emb snd P = aside (fun _ => unif Out) (aside Table.law (inner X L opens Z w ν N emb snd P)) := rfl
/-- The calls of the middle game, on rows. -/
abbrev onRows : (c : ((((F.setting C C').Both ⊕ Pad p (F.Dg × p.Crew)) ⊕ F.Dg) ⊕ Bytes) ⊕ Table F.rings) →
    F.Code _ (Tall F C C') (Two (Two (Mid F C C') fun _ => Out) Table.Val c) := raise (raise (raise byRow))

theorem law_star (x : Prog (F.setting C C').Both (Both.Ans _) α) : (func X.profile X.matching).law (x.via (Enters.passing fun _ => ())) =
    (func X.profile X.matching).start.bind fun f => (lawWith (passed X) x f).map Prod.fst := by
  simp only [Env.law, lawWith_via]; rfl
variable {σ : Type} (h : (c : (F.setting C C').Both) → σ → PMF (Both.Ans _ c × σ))
theorem at_piece (d T TH TD v) : coded F (tall h) (.inl (.inl (.inr d))) (T, TH, TD, v) =
    (ro (fun _ : F.Dg => unif F.rings.Secrets) d TD).map fun r => (r.1, T, TH, r.2, v) := by
  rw [coded, tall, under_inl, under_inl, under_inr, PMF.map_comp, PMF.map_comp]; rfl
theorem at_row (d T TH TD TR v) : coded F (tall h) (.inl (.inl (.inl (.inr d)))) (T, TH, TD, TR, v) =
    (ro (rowLaw (Pad.Val (p := p) (D := F.Dg × p.Crew) F.rings)) d TR).map fun r => (r.1, T, TH, TD, r.2, v) := by
  rw [coded, tall, under_inl, under_inl, under_inl, under_inr, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
theorem sendM_blurs (slots : Slotted F.rings) (key u req j l) :
    Blurs (coded F (tall h)) ((sendM L Z w key u req j l).via onRows) (sendT L Z w key u req j l) := by
  unfold sendM sendT
  dsimp only
  rw [send_raise]
  refine send_blurs (R := F.rings) (H := coded F (tall h)) (P₀ := pieces L Z w u.2.1 (L.name (title p (digests u.1 j) l))) slots (if_pos rfl) _ _ _ _ l (cD := Sum.inl (Sum.inr (L.name (title p (digests u.1 j) l)))) (cR := Sum.inl (Sum.inl (Sum.inr (use l, L.digest (title p (digests u.1 j) l), req.crew))))
    (Idle.below _ (Idle.below _ (idle_cell _ _ _))) (Idle.below _ (Idle.below _ (Idle.below _ (idle_cell _ _ _)))) id (fun ρ => padsOf L Z w u.2.1 j _ l (asPads _ l ρ)) ?_ ?_
  · rintro ⟨T, TH, TD, v⟩ r hr U
    rw [at_piece, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    split
    · refine (lawWith_call _ _ _).trans ((at_piece ..).trans ?_)
      rw [ro_some _ (ro_set _ hy), PMF.pure_map]; rfl
    · rfl
  · rintro ⟨T, TH, TD, TR, v⟩ r hr i
    rw [at_row, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have row : coded F (tall h) (.inl (.inl (.inl (.inr (use l, L.digest (title p (digests u.1 j) l), req.crew))))) (T, TH, TD, y.2, v) = .pure (y.1, T, TH, TD, y.2, v) := by
      rw [at_row, ro_some _ (ro_set _ hy), PMF.pure_map]
    unfold padsOf
    cases l <;> simp only [padFor] <;> split <;> first
      | rfl | exact (congrArg (fun m => PMF.bind m fun r => PMF.pure (r.1 s(j, i), r.2)) row).trans (PMF.pure_bind _ _)
theorem host_blurs (slots : Slotted F.rings) (key c u) : Blurs (coded F (tall h))
    ((hostBy X L opens Z w ν N key (fun c => call (R := Mid F C C') (.inl (.inl c))) (sendM L Z w key) c u).via onRows)
    (hostBy X L opens Z w ν N key (fun c => call (R := Tall F C C') (.inl (.inl c))) (sendT L Z w key) c u) := by
  have plain {β : Type} (x : F.Code (F.setting C C').Both (Both.Ans _) β) : (lifted (fun c => call (R := Mid F C C') (.inl (.inl c))) x).via onRows =
      lifted (fun c => call (R := Tall F C C') (.inl (.inl c))) x := by
    rw [lifted, lifted, via_via]; congr; funext c; rcases c with (_ | _) | _ <;> rfl
  rcases c with _ | (_ | _ | _ | _ | _ | _ | ⟨x, _⟩ | _) | _
  case inr.inl.late =>
    simp only [hostBy, lateBy, via_ite, via_bind, via_via]
    split
    · refine .bind (.of_eq (by congr; funext c; rcases c with _ | _ <;> rfl)) fun r => ?_
      split
      · rw [via_bind]; exact Blurs.left (sendM_blurs L Z w h slots _ _ _ _ _) _
      · exact .refl _
    · exact .refl _
  all_goals simp only [hostBy, via_map, plain]; exact .refl _
/-- **The middle game, on one host with all tables.** -/
theorem closed_law (slots : Slotted F.rings) (P : Opened → Player K B RB (Bytes × Sig)) (f : σ) :
    (lawWith h (closed X L opens Z w ν N P) f).map Prod.fst = ((lawWith (coded F (tall h))
      (inner X L opens Z w ν N (fun c => call (R := Tall F C C') (.inl (.inl c))) (sendT L Z w) P)
      (fun _ => none, fun _ => none, fun _ => none, fun _ => none, f)).map Prod.fst).map (Clean L) := by
  rw [closed, by_rows, law_aside, lawWith_via, law_aside, under_raise, law_map]
  refine congrArg _ ?_
  rw [middle, playBy_eq, law_aside, law_aside, under_raise, under_raise, ← lawWith_via]
  refine Blurs.law ?_ _
  simp only [inner, via_bind, via_sample, via_serve, via_accepts', via_pure]
  refine Blurs.right _ fun key => Blurs.right _ fun o => Blurs.bind ?_ fun r => Blurs.of_eq ?_
  · exact Blurs.serve (host_blurs X L opens Z w ν N h slots key) _ _
  · congr 2
theorem right_law (P : Opened → Player K B RB (Bytes × Sig)) (f : σ) :
    (lawWith h (Prod.fst <$> playBy X L opens Z w ν N call (sendR L Z w) P) f).map Prod.fst =
      ((lawWith (coded F h) (inner X L opens Z w ν N call (sendR L Z w) P) (fun _ => none, fun _ => none, f)).map Prod.fst).map Prod.fst := by
  rw [law_map, playBy_eq, law_aside, law_aside]; rfl

end MoulinCores.Run.Keyed
