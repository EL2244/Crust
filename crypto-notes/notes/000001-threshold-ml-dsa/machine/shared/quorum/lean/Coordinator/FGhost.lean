import Coordinator.FPit
import Coordinator.FLook
import Coordinator.JPlay
import Coordinator.KKeys
import MoulinProg.OPick
/-! Hashes of view tags, private values and the keys of stored shares. -/
namespace Threshold.Moulin.Out.F
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical Lang
open Skel (Prog)
variable {code : Entry → Lang.Proc} {Rep : (Num → Com) → Setup → Ops → Option SP → Store → Prop}
  {Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop} {W : Num → Com} {hW : ∀ d, (W d).Fit} {O : Oracle} {o : Ops} {c : Docket × Octets}
  {w : World Store} {G : Nat → Option SP} {k : Key} {Ω : Pt → Big} {E : Env} {σ : Shadow} {t : RWorld K} {b : BK}
  {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim} {U : Setup}
variable {z : Store} {D : PhaseCoord}

/-- The store of the coordinator fixes the first messages. -/
def Firsts (Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop) : Prop := ∀ o o' s D s' D' z, Rep' o (some (s, D)) z → Rep' o' (some (s', D')) z →
  ∀ i ∈ s.S, (D.partySlot i).m1 = (D'.partySlot i).m1
noncomputable def ghostD (Rep' : Ops → Option (Sheet × PhaseCoord) → Store → Prop) (c : Docket) (w : World Store) (z : Store) : PP Unit :=
  let s := sheetOf c ⟨0, []⟩; let x : Pt := .ro (.pub (.sign s.th s.I (s.ms ++ s.M))); let S := s.S.take 128
  thenG [x] fun Ω₁ => let y := (Ω₁ x).y; thenG (S.flatMap fun i => S.map (tagPt c w s y i)) fun Ω₂ =>
    thenG (S.flatMap fun i => S.flatMap fun j => [vtag s (phaseCoordOf Rep' z) j i, (Ω₂ (tagPt c w s y i j)).take 64].map
      fun v => .ro (.key v (.thash y j i))) fun _ => ghost Rep' c w z
theorem ghostD_small : (ghostD Rep' c.1 w z).Budget (fun _ => 1) (2 ^ 23) := by
  unfold ghostD
  dsimp only
  generalize sheetOf c.1 ⟨0, []⟩ = s
  have l : (s.S.take 128).length ≤ 128 := List.length_take_le ..
  generalize s.S.take 128 = S at l
  refine (budget_then (n := 2 ^ 22) _ (fun Ω₁ => (budget_then (n := 2 ^ 21) _ (fun Ω₂ => (budget_then (n := 2 ^ 20) _ (fun _ => ghost_budget) _).mono ?_)
    _).mono ?_) _).mono (by rw [List.length_singleton]; omega)
  · refine Nat.le_trans (Nat.add_le_add_right (flat_le (m := 256) (fun i => Nat.le_trans (flat_le (m := 2) (fun _ => Nat.le_refl _) _) ?_) _) _) ?_ <;> omega
  · refine Nat.le_trans (Nat.add_le_add_right (flat_le (m := 128) (fun i => ?_) _) _) (by omega)
    rw [List.length_map]; exact l
theorem ghostD_budget : (ghostD Rep' c.1 w z).Budget (fun _ => 1) (2 ^ 30) := ghostD_small.mono (by decide)
theorem gh_asks (Ω : Pt → Big) (k : Key) : let s := sheetOf c.1 k; let y := (Ω (.ro (.pub (.sign s.th s.I (s.ms ++ s.M))))).y
    let l := asks Ω (ghostD Rep' c.1 w z)
    asks Ω (ghost Rep' c.1 w z) ⊆ l ∧ ∀ i ∈ s.S.take 128, ∀ j ∈ s.S.take 128,
      ∀ v ∈ [vtag s (phaseCoordOf Rep' z) j i, (Ω (tagPt c.1 w s y i j)).take 64], Pt.ro (.key v (.thash y j i)) ∈ l := by
  show let s := sheetOf c.1 ⟨0, []⟩; let y := (Ω (.ro (.pub (.sign s.th s.I (s.ms ++ s.M))))).y; let l := asks Ω (ghostD Rep' c.1 w z)
    asks Ω (ghost Rep' c.1 w z) ⊆ l ∧ ∀ i ∈ s.S.take 128, ∀ j ∈ s.S.take 128,
      ∀ v ∈ [vtag s (phaseCoordOf Rep' z) j i, (Ω (tagPt c.1 w s y i j)).take 64], Pt.ro (.key v (.thash y j i)) ∈ l
  unfold ghostD
  dsimp only
  generalize sheetOf c.1 ⟨0, []⟩ = s
  generalize s.S.take 128 = S
  generalize ghost Rep' c.1 w z = g
  generalize phaseCoordOf Rep' z = D
  generalize (Pt.ro (.pub (.sign s.th s.I (s.ms ++ s.M)))) = x
  obtain ⟨Ω₁, a1, e1⟩ := asks_then Ω [x] _ _
  rw [e1, a1 x (.inl List.mem_cons_self)]
  generalize (Ω x).y = y
  obtain ⟨Ω₂, a2, e2⟩ := asks_then Ω (S.flatMap fun i => S.map (tagPt c.1 w s y i)) _ _
  rw [e2]
  obtain ⟨_, -, e3⟩ := asks_then Ω (S.flatMap fun i => S.flatMap fun j => [vtag s D j i, (Ω₂ (tagPt c.1 w s y i j)).take 64].map
    fun v => .ro (.key v (.thash y j i))) (fun _ => g) _
  rw [e3]
  refine ⟨fun v m => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m)), fun i hi j hj v m => ?_⟩
  rw [← a2 _ (.inl (List.mem_flatMap.2 ⟨i, hi, List.mem_map_of_mem hj⟩))] at m
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.2 ⟨i, hi, List.mem_flatMap.2 ⟨j, hj, List.mem_map_of_mem m⟩⟩)))
theorem ghostD_sub (nc : ¬ Clash Ω (asks Ω (ghostD Rep' c.1 w z))) : ¬ Clash Ω (asks Ω (ghost Rep' c.1 w z)) :=
  fun e => nc (e.mono (gh_asks Ω ⟨0, []⟩).1)
variable (hL : Laid code Rep) (hs : c.1.Has (sheetOf c.1 k)) (ag : c.1.Agreed W w)
include hL hs ag
theorem hashes_from (hF : Firsts Rep') (h : Cast c.1 (Rep W U (opsOf Ω E)) (opsOf Ω E) U w G) (nc : ¬ Clash Ω (asks Ω (ghostD Rep' c.1 w z)))
    (hz : Rep' (opsOf Ω E) (some (sheetOf c.1 k, D)) z) (hon : Place → Prop) :
    Hashes (opsOf Ω E) U (sheetOf c.1 k) hon D (atPlace (sheetOf c.1 k) G) := by
  intro i hi Q _ a _ j hj
  obtain ⟨_, _, _, -, -, -, a3, -⟩ := held_at hL hs h ag hi a
  have g := (gh_asks (Rep' := Rep') (c := c) (w := w) (z := z) Ω k).2
  rw [List.take_of_length_le (has_facts hs).2.1] at g
  generalize sheetOf c.1 k = s at *
  have m : j ∈ s.S ∧ j ≠ i := ⟨(List.mem_filter.1 hj).1, of_decide_eq_true (List.mem_filter.1 hj).2⟩
  have ex : ∃ x : Ops × Sheet × PhaseCoord, Rep' x.1 (some x.2) z := ⟨(_, _, _), hz⟩
  have one := hF _ _ _ _ _ _ _ hz (choose_spec ex) j m.1
  rw [show (choose ex).2.2 = phaseCoordOf Rep' z by rw [phaseCoordOf, dif_pos ex]] at one
  have g := g i hi j m.1
  rw [show vtag s (phaseCoordOf Rep' z) j i = vtag s D j i by rw [vtag, vtag, one], tagPt, a3 j m.1 m.2] at g
  exact fun e => Classical.byContradiction fun n => nc ⟨_, g _ List.mem_cons_self, .inr ⟨_, g _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun v => n (by injection v with v; injection v), .inl e⟩⟩
theorem extras_from (hO : Tied O o) (h : Cast c.1 (Rep W U o) o U w G) (hon : Place → Prop) :
    Extras o U (sheetOf c.1 k) hon (atPlace (sheetOf c.1 k) G) := by
  refine ⟨fun i hi Q _ a _ => ?_, fun y => ?_⟩
  · obtain ⟨_, _, _, l, -⟩ := held_at hL hs h ag hi a
    exact l.priv
  · have := Code.sib_tern O (bytesOf (Vecs.cut48 y))
    rw [hO.sib, JPf.take_cut] at this
    intro n hn
    have : ((o.E.chal y).coeff n).natAbs ≤ 1 := this n hn
    omega
/-- The processes at the places hold the keys of the newest stored shares with the name. -/
theorem files_from (r : Rel (setup W hW) E W Ω (Rep W (setup W hW) (opsOf Ω E)) w σ t b gs fs u)
    (h : Cast c.1 (Rep W (setup W hW) (opsOf Ω E)) (opsOf Ω E) (setup W hW) w G)
    (f : ∀ n Q, G n = some Q → From W (setup W hW) E Ω (Rep W (setup W hW) (opsOf Ω E)) c.1 w σ t b n Q) (nm : Named c w)
    (ky : Keyed W (setup W hW) (opsOf Ω E) w gs fs (c.1.hs.take 128)) {i : Place} {Q : SP} (hi : i ∈ (sheetOf c.1 k).S)
    (a : atPlace (sheetOf c.1 k) G i = some Q) : ∃ (y : Y) (x : File), c.2.nat = bytesOf y ∧ fileAt fs (c.1.d, i.val) (bytesOf y) = some x ∧
      ∀ j ∈ (sheetOf c.1 k).S, j.val < (W c.1.d).N ∧ (j ≠ i → Q.pk j = x.pk j) := by
  obtain ⟨_, _, _, l, qi, qs, -⟩ := held_at hL hs h ag hi a
  obtain ⟨-, f1, -, f2, -, -, -, f3, -, f5, -⟩ := has_facts hs
  obtain ⟨-, -, u3, -, u5⟩ := h.up _ Q a
  obtain ⟨n, P, P₀, x, e1, e2, e3, -, e5, lk, eq⟩ := f _ Q a
  have v := (f3 _ (f5 i hi).1).1
  rw [(f5 i hi).2] at v
  have wh : P.who = (c.1.d, i.val) := e3.trans (Prod.ext rfl v)
  have m : n ∈ c.1.hs.take 128 := List.mem_of_getElem? (by rw [List.getElem?_take, if_pos (Nat.lt_of_lt_of_le (f5 i hi).1 f1)]; exact e1)
  obtain ⟨rp, r1, r2⟩ := lk.box
  rw [← eq] at r2
  cases g : gs.getD n none with
  | none => have := (r.procs n P e2).2; rw [g] at this; rw [this.1] at e5; cases e5
  | some P₁ =>
  obtain ⟨-, -, x', rp', a1, a2, -, a4, -, a6, a7⟩ := in_model r e2 g
  cases e5.symm.trans a1
  cases r1.symm.trans a2
  have eh : P₁.hd = Q.hd := a4.symm.trans r2.same.2.1
  have ei : P₁.i = i := a6.symm.trans (r2.same.2.2.2.1.trans qi)
  have kb : P₁.hd.kind = .batch := eh ▸ l.up.1
  obtain ⟨y, y1, -, y3⟩ := ky n m P P₁ e2 g kb
  have en := (fileAt_ok r y1).2.2
  rw [wh] at y1 y3
  refine ⟨y.name, y, (en.trans (nm n (List.mem_of_getElem? e1) P e2)).symm, ?_, fun j hj => ?_⟩
  · rw [← y1, fileAt, fileAt, ← en, List.take_of_length_le (Nat.le_of_eq (length_bytesOf _))]
  have lt : j.val < (W c.1.d).N := by
    have := u5 j (qs ▸ hj)
    rwa [← l.up.2.2.2.2.2.2.1, u3, st_com_at] at this
  have pl : j ∈ ((setup W hW).par Q.hd).places := List.mem_append_left _ (qs ▸ hj)
  refine ⟨lt, fun ne => ?_⟩
  rw [← (r2.pk j pl (qi ▸ ne) (.inl (by rw [l.up.2.2.2.1]; rfl))).val, (a7 kb j (eh ▸ pl) (ei ▸ ne)).val]
  exact y3 ⟨j.val, f2 j hj⟩ lt (fun e => ne (Fin.ext e)) (eh ▸ pl)
end Threshold.Moulin.Out.F
