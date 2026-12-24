import MoulinTables.Proof.Two.Engine.Layer.Defs

/-! # The moves that all three games share, behind the shield -/
noncomputable section
namespace MoulinTables.Two.Run.Keying
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting SeedEngine.Specified Opened
open _root_.MoulinTables.Two.Wire _root_.MoulinTables.Two.Run.Frame Layer
open Late (law_each law_look)
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {V : Build (F.setting C C')} {L : Layers V}
variable {α β σ : Type} (a : (c : V.Call) → σ → PMF (c.Ans V.O.Ans × σ)) (κ : (F.setting C C').KeyName → L.Secret)

/-- The honest preparers. -/
abbrev S (p : Profile) (C : Finset p.Party) : Finset p.Party := p.preparers \ C
/-- The host behind the shield. -/
def sh : (c : V.Call) → Set p.Party × σ → PMF (c.Ans V.O.Ans × Set p.Party × σ) := under a (shield V L.label (S p C) κ)
/-- The calls that the shield changes. -/
def watched : V.Call → Bool | .inl (.inr (.draw ..)) | .inl (.inr (.stream ..)) | .inl (.inr (.run (.result ..))) => true | _ => false
theorem sh_plain {c : V.Call} (h : watched c = false) (D : Set p.Party) (s : σ) : sh a κ c (D, s) = (a c s).map fun r => (r.1, D, r.2) := by
  have e : shield V L.label (S p C) κ c D = (·, D) <$> call (R := Outer.Ans V.O.Ans) c := by
    rcases c with (c | (c | _ | _ | _ | _)) | c
    case inl.inr.run => cases c <;> first | rfl | cases h
    all_goals first | rfl | cases h
  rw [sh, Common.under, e, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem sh_draw (j z) (D : Set p.Party) (s : σ) : sh a κ (.inl (.inr (.draw j z))) (D, s) =
    (a (.inl (.inr (.draw j z))) s).map fun r => (r.1, if Option.isSome r.1 then insert j D else D, r.2) := by
  rw [sh, Common.under, shield, lawWith_map, Build.top, lawWith_call, PMF.map_comp]; rfl
theorem sh_stream (j b x) (D : Set p.Party) (s : σ) : sh a κ (.inl (.inr (.stream j b x))) (D, s) =
    (a (.inl (.inr (.stream j b x))) s).map fun r => (Layer.shown V L.label κ D j b x r.1, D, r.2) := by
  rw [sh, Common.under, shield, lawWith_map, Build.top, lawWith_call, PMF.map_comp]; rfl
theorem sh_result (j n) (D : Set p.Party) (s : σ) : sh a κ (.inl (.inr (.run (.result j n)))) (D, s) =
    (a (.inl (.inr (.run (.result j n)))) s).map fun r => (if ↑(S p C) ⊆ D then r.1 else none, D, r.2) := by
  rw [sh, Common.under, shield, lawWith_map, Build.top, lawWith_call, PMF.map_comp]; rfl
theorem law_plain {x : V.Game α} (h : x.Calls watched 0) (D : Set p.Party) (s : σ) :
    lawWith (sh a κ) x (D, s) = (lawWith a x s).map fun r => (r.1, D, r.2) := by
  induction x generalizing s with
  | ret y => exact (PMF.pure_map (fun r : α × σ => (r.1, D, r.2)) (y, s)).symm
  | draw l k ih => exact (congrArg l.bind (funext fun b => ih b (h b) s)).trans (PMF.map_bind ..).symm
  | ask c k ih =>
    rw [lawWith, lawWith, sh_plain a κ (by simpa using h.1), PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 (by simpa using h.2 r.1) r.2)
theorem hidden_pair (j l : p.Party) : Layers.pair (F := F) (C := C) (C' := C') j l ∈ hiddenKeys {(F.setting C C').plus} ↔ Both C j l :=
  mem_filter.trans ⟨fun h => ⟨h.2.1 j (Sym2.mem_mk_left ..), h.2.1 l (Sym2.mem_mk_right ..), fun e => h.2.2 (Sym2.mk_isDiag_iff.2 e)⟩,
    fun h => ⟨mem_univ _, h.mates⟩⟩
/-- What a party that has drawn reads toward another one. -/
theorem shown_pair {D : Set p.Party} {j : p.Party} (h : j ∈ D) (l r) :
    Layer.shown V L.label κ D j (Layers.pair j l) L.label r = if Both C j l then some (κ (Layers.pair j l)) else r := by
  unfold Layer.shown
  by_cases b : Both C j l
  · rw [dif_pos ⟨rfl, (hidden_pair j l).2 b⟩, if_pos b, if_pos ⟨h, Sym2.mem_mk_left .., fun e => b.2.2 (Sym2.mk_isDiag_iff.1 e)⟩]
  · rw [dif_neg fun e => b ((hidden_pair j l).1 e.2), if_neg b]
/-- The reads of layer keys. -/
def reads (L : Layers V) (j : p.Party) : V.Game L.Ring := each p.N fun l => V.top (.stream j (Layers.pair j l) L.label)
def fill (j : p.Party) (r : L.Ring) : L.Ring := fun l => if Both C j l then some (κ (Layers.pair j l)) else r l
theorem law_reads {D : Set p.Party} {j : p.Party} (h : j ∈ D) (s : σ) :
    lawWith (sh a κ) (reads L j) (D, s) = (lawWith a (reads L j) s).map fun r => (fill κ j r.1, D, r.2) := by
  have all (n : ℕ) (f : Fin n → p.Party) (s : σ) : lawWith (sh a κ) (each n fun i => V.top (.stream j (Layers.pair j (f i)) L.label)) (D, s) =
      (lawWith a (each n fun i => V.top (.stream j (Layers.pair j (f i)) L.label)) s).map fun r =>
        (fun i => if Both C j (f i) then some (κ (Layers.pair j (f i))) else r.1 i, D, r.2) := by
    induction n generalizing s with
    | zero => rw [each_zero, lawWith_pure, lawWith_pure, PMF.pure_map]; exact congrArg (fun v => PMF.pure (v, D, s)) (Subsingleton.elim ..)
    | succ n ih =>
      rw [each_succ, lawWith_seq, lawWith_seq, Build.top, lawWith_call, lawWith_call, sh_stream, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun r => ?_)
      rw [comp_apply, lawWith_seq, lawWith_seq, ih, PMF.bind_map, PMF.map_bind]
      refine congrArg _ (funext fun u => ?_)
      rw [comp_apply, lawWith_pure, lawWith_pure, PMF.pure_map, shown_pair κ h]
      exact congrArg (fun v => PMF.pure (v, D, u.2)) (funext fun i => by cases i using Fin.cases <;> rfl)
  exact all _ id s
theorem sh_post {z : V.Post} (h : L.Allows (.engine (.inl z))) (D : Set p.Party) (s : σ) : sh a κ z.call (D, s) = (a z.call s).map fun r => (r.1, D, r.2) := by
  cases z
  case stream j b x =>
    refine (sh_stream a κ j b x D s).trans (congrArg (PMF.map · _) (funext fun r => ?_))
    rw [Layer.shown, dif_neg fun e => h.elim (fun n => n e.1.symm) fun n => n e.2]; rfl
  all_goals exact sh_plain a κ rfl D s

/-! ## The moves -/
variable (N : ℕ) (key : Key)
/-- The calls that store the key. -/
def stores (ring : F.R.Slot × Entry → p.Party → F.words.R) (gram : Fin 128 → p.Party → F.L) : V.Game Unit := do
  (univ : Finset (F.R.Slot × Entry)).toList.forM fun l => (keyedPorts V).store (.ring p.row.wideTop) l (coefficient key l.2 : F.words.R)
    (F.words.pts.fill (F.words.slot l.1) C'.1 (coefficient key l.2 : F.words.R) (ring l))
  (List.finRange 128).forM fun i => (keyedPorts V).store .wide i (F.up (gained p key i)) (F.ptsL.fill 0 C'.1 (F.up (gained p key i)) (gram i))
theorem stores_plain (ring gram) : (stores (V := V) key ring gram).Calls watched 0 := by
  have z {ι : Type} (l : List ι) {f : ι → V.Game Unit} (h : ∀ i, (f i).Calls watched 0) : (l.forM f).Calls watched 0 := by
    induction l with
    | nil => trivial
    | cons i l ih => exact (h i).bind (b := 0) fun _ => ih
  exact (z _ fun _ => Prog.Calls.call_zero rfl 0).bind (b := 0) fun _ => z _ fun _ => Prog.Calls.call_zero rfl 0
def pub : Option Public := if KeyTest key.2 then some key.pub else none
variable (C') in
def keyed (s : F.Home) (named : Option Public → Named F.R) : F.Home := { s with
  desk := { s.desk with book := { s.desk.book with key := pub key, keyed := True } }
  mine := fun j => { s.mine j with s₁ := fun t l => F.R.ptsQ.fill (F.R.lanes.x t) C'.1 (key.2.1 l) ((named (pub key)).s₁ t · l) j } }
def drew (s : F.Home) (j : p.Party) (g : Option F.Dg) : F.Home := if g.isSome then { s with salts := update s.salts j (s.salts j + 1) } else s
def began (s : F.Home) (j : p.Party) : Option (F.Dg × (p.Party → F.Mac)) → F.Order ⊕ Bytes → F.Home
  | some b, .inl o => { s with runs := update s.runs j (update (s.runs j) (s.salts j) (some (b.1, o))) }
  | _, _ => s
def took (s : F.Home) (j : p.Party) (r : F.Dg × F.Order) (out : (F.setting C C').Result) (ρ : F.Index → Pairs F.R) : F.Home := { s with
  desk := { s.desk with book := (r.2.items r.1).foldl (fun B y => still C C'.1 N B (.hold j y)) s.desk.book }
  pairs := update s.pairs r.1 (some ((s.pairs r.1).getD ρ))
  mine := update s.mine j (learn (s.mine j) r.1 out ((s.pairs r.1).getD ρ)) }
variable (C) in
def showed (s : F.Home) (j : p.Party) (n i : ℕ) (k : Bunch F.R) : Prop × F.Home := if ∃ a ∈ s.desk.sentAt j n i, k = (s.mine j).keys a true then
  (True, { s with desk := { s.desk with book := still C univ N s.desk.book (.reclaim j n i) } }) else (False, s)

variable {Q Z : Type} {A : Q → Type} {B : Z → Type} (lf : {γ : Type} → V.Game γ → Prog Q A γ) (pass : (z : Z) → Prog Q A (B z))
/-- The ports of `keyedPorts`, through `lf`. -/
def behind : Ports F C C' Q A Z (p.Party → F.Mac) B := let E := keyedPorts V
  { store s l v y := lf (E.store s l v y), fix k := lf (E.fix k), draw j := lf (E.draw j), start j x := lf (E.start j x)
    result j n := lf (E.result j n), pass := pass }
variable {H : (x : (Q ⊕ Bytes) ⊕ Wire.Table F.R) → Set p.Party × σ → PMF (Two (Two A fun _ => Out) Table.Val x × Set p.Party × σ)}
  (hp : ∀ {γ : Type} (y : V.Game γ) t, lawWith H (port (lf y)) t = lawWith (sh a κ) y t) (υ : F.Dg → F.Rounds) (s : F.Home) (D : Set p.Party) (u : σ)
include hp
theorem law_key (named ring gram) : lawWith H (Frame.turn N (behind lf pass) key υ (.key named ring gram) s) (D, u) =
    if s.desk.book.keyed then .pure ((s.desk.book.key, s), D, u) else
      (if (pub key).isSome then (lawWith a (stores key (ring (pub key)) (gram (pub key))) u).map (·.2) else .pure u).map fun u =>
        ((pub key, keyed C' key s named), D, u) := by
  have z {ι : Type} (l : List ι) (f : ι → V.Game Unit) (t) : lawWith H (l.forM fun i => port (lf (f i))) t = lawWith (sh a κ) (l.forM f) t := by
    induction l generalizing t with
    | nil => rfl
    | cons i l ih =>
      show lawWith H (_ >>= fun _ => l.forM _) t = lawWith _ (f i >>= fun _ => l.forM f) t
      rw [lawWith_seq, lawWith_seq, hp]; exact congrArg _ (funext fun r => ih _)
  simp only [Frame.turn]
  by_cases e : s.desk.book.keyed
  · rw [if_pos e, if_pos e]; rfl
  rw [if_neg e, if_neg e]
  by_cases t : (pub key).isSome
  · rw [if_pos t, PMF.map_comp]
    refine (congrArg (lawWith H · _) (if_pos t)).trans ?_
    have := law_plain a κ (stores_plain key (ring (pub key)) (gram (pub key))) D u
    refine Eq.trans ?_ ((congrArg (PMF.map fun r => ((pub key, keyed C' key s named), r.2)) this).trans (PMF.map_comp ..))
    rw [stores, lawWith_seq, lawWith_seq, PMF.map_bind]
    refine (congrArg (PMF.bind · _) (z ..)).trans (congrArg _ (funext fun r => ?_))
    rw [lawWith_seq]
    exact congrArg (PMF.bind · _) (z ..)
  · rw [if_neg t, PMF.pure_map]
    exact congrArg (lawWith H · _) (if_neg t)
theorem law_draw (j) : lawWith H (Frame.turn N (behind lf pass) key υ (.draw j) s) (D, u) =
    if s.desk.book.key = none then .pure ((none, s), D, u) else (a (.inl (.inr (.draw j (V.beside j)))) u).map fun r =>
      ((r.1, drew s j r.1), if Option.isSome r.1 then insert j D else D, r.2) := by
  simp only [Frame.turn]; split_ifs
  · rfl
  · rw [lawWith_map]; refine (congrArg (PMF.map _) (hp _ _)).trans ?_
    exact (congrArg (PMF.map _) ((lawWith_call ..).trans (sh_draw a κ ..))).trans (PMF.map_comp ..)
theorem law_start (j x) : lawWith H (Frame.turn N (behind lf pass) key υ (.start j x) s) (D, u) =
    if s.fixed ∧ s.desk.book.key ≠ none then (a (.inl (.inr (.run (.start j x ())))) u).map fun r => ((r.1, began s j r.1 x), D, r.2)
    else .pure ((none, s), D, u) := by
  simp only [Frame.turn]; split_ifs
  · rw [lawWith_map]; refine (congrArg (PMF.map _) (hp _ _)).trans ?_
    refine (congrArg (PMF.map _) ((lawWith_call ..).trans (sh_plain a κ rfl ..))).trans ((PMF.map_comp ..).trans ?_)
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    rcases r with ⟨_ | b, u⟩ <;> cases x <;> rfl
  · rfl
theorem law_collect (j n ρ) : lawWith H (Frame.turn N (behind lf pass) key υ (.collect j n ρ) s) (D, u) =
    (s.runs j n).elim (.pure ((False, s), D, u)) fun r => (a (.inl (.inr (.run (.result j n)))) u).map fun o =>
      (Option.elim (if ↑(S p C) ⊆ D then o.1 else none) (False, s) fun out => (True, took N s j r out ρ), D, o.2) := by
  simp only [Frame.turn]
  cases s.runs j n
  · rfl
  · rw [Option.elim, Option.elim, lawWith_map]; refine (congrArg (PMF.map _) (hp _ _)).trans ?_
    exact (congrArg (PMF.map _) ((lawWith_call ..).trans (sh_result a κ ..))).trans (PMF.map_comp ..)
omit hp in
theorem law_show (j n i k) (t) : lawWith H (Frame.turn N (behind lf pass) key υ (.show j n i k) s) t = .pure (showed C N s j n i k, t) := rfl

end MoulinTables.Two.Run.Keying
