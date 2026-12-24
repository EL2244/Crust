import QuantumEngine.RunToHashGames
import QuantumLedger.MainLemmas
import QuantumLedger.RealWidthInstance
/-! The engine, block proof, payment proof and ledger joined. -/
open Finset Classical
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace LedgerJoin
open QuantumRewinding QueryEngine BindingLedger BindingLedger.Par

section link
variable {σ : Sig} {Wd Mx : Type}
/-- Labels, witnesses and calls of the engine read as those of the ledger P a, a the matrix that Z holds. -/
structure Led (M : Data σ) (P : Mx → Par Wd) where
  mx : M.Lab → Mx
  ty : M.Lab → Prop
  x : ∀ Z, (P (mx Z)).Stmt
  Z : ∀ Z, List (P (mx Z)).Item
  q : ∀ Z, M.Msg → (P (mx Z)).Ports
  wit : ∀ Z, M.Msg → M.Wit → (P (mx Z)).Wit
  enc : ∀ a, (P a).Cl → M.Msg
  /-- Soundness of the rows, on sound labels -/
  rows : ∀ z m w, Label.Sound ⟨x z, q z m, Z z, ty z⟩ → M.Rel z m w → Rel (x z) (q z m) (wit z m w)
  enc_inj : ∀ a c d, Rng c → Rng d → enc a c = enc a d → c = d
  hw : ∀ a c d, Rng c → Rng d → (P a).cut ((P a).h c) = (P a).cut ((P a).h d) → M.hw (enc a c) = M.hw (enc a d)
namespace Led
variable {M : Data σ} {P : Mx → Par Wd} (L : Led M P)
def lbl (u : M.U) : (P (L.mx u.2.2)).Label := ⟨L.x u.2.2, L.q u.2.2 u.2.1, L.Z u.2.2, L.ty u.2.2⟩
/-- Search the inputs of the calls C for a collision. -/
def find (u : M.U) (C : List (P (L.mx u.2.2)).Cl) : M.Msg × M.Msg :=
  (TapeTheorems.search M.hw (C.map (L.enc _))).getD (u.2.1, u.2.1)
theorem found (u : M.U) {C} (h : Col (P (L.mx u.2.2)).cut C) : M.Coll M.hw (L.find u C) := by
  obtain ⟨a, ha, b, hb, ra, rb, ne, e⟩ := h
  obtain ⟨x, hx, c⟩ := TapeTheorems.search_spec M.hw (C.map (L.enc _)) fun n => ne (L.enc_inj _ a b ra rb
    (n _ (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb) (L.hw _ a b ra rb e)))
  rw [find, hx]; exact c
/-- For the existential use: om parses a word; tied: the cross equations of the layout. -/
structure All (om : ∀ Z, (Fin σ.k → σ.K) → (P (L.mx Z)).Omega) : Prop where
  tied : ∀ u w, (L.lbl u).Sound → M.Rel u.2.2 u.2.1 w → om u.2.2 (M.Om u.2.2 w) = (L.wit u.2.2 u.2.1 w).omega
  valid : ∀ u Ω, Ω ∈ M.valid u ↔ Val (L.lbl u) (om u.2.2 Ω)
  brk : ∀ u b w, M.Brk u b w = L.find u ((L.wit u.2.2 u.2.1 w).calls (L.lbl u).x.f ++ (L.lbl u).calls)
/-- A selected form has a charge with Ref; no word is valid. -/
structure One (s : Bool) (χ : ∀ u : M.U, σ.Bs → (P (L.mx u.2.2)).Charge) : Prop where
  sel : ∀ u b, M.has u b → Ref s (L.lbl u) (χ u b)
  valid : ∀ u, M.valid u = ∅
  brk : ∀ u b w, M.Brk u b w =
    L.find u ((L.wit u.2.2 u.2.1 w).calls (L.lbl u).x.f ++ (χ u b).calls ++ (L.lbl u).calls)
variable {L}
theorem All.W {om} (a : L.All om) (u) : M.W u := fun b w _ r nv =>
  have s : (L.lbl u).Sound := by_contra fun c => nv ((a.valid u _).2 (.inl fun p => c p.1))
  a.brk u b w ▸ L.found u (invalid_col (l := L.lbl u) (L.rows _ _ _ s r) fun v => nv ((a.valid u _).2 ((a.tied _ _ s r).symm ▸ v)))
theorem One.W {s χ} (a : L.One s χ) (u) (bd : (P (L.mx u.2.2)).Bind) : M.W u := fun b w h r _ =>
  a.brk u b w ▸ L.found u (charge_collides bd (a.sel u b h) (L.rows _ _ _ (a.sel u b h).sound r))
end Led

/-- The first n bits. -/
def cutTo (n : ℕ) (x : BitVec 512) : BitVec 512 := (x.setWidth n).setWidth 512
/-- At real widths: messages are strings, and h, h_d, h_* are the ledger's H on 512, d and 456 bits. -/
structure LedH {m : ℕ} (M : Data σ) (D : RealWidths.Free m) where
  mx : M.Lab → Fin 16 → RealWidths.G
  ty : M.Lab → Prop
  x : ∀ Z, (D.par (mx Z)).Stmt
  Z : ∀ Z, List (D.par (mx Z)).Item
  q : ∀ Z, M.Msg → (D.par (mx Z)).Ports
  wit : ∀ Z, M.Msg → M.Wit → (D.par (mx Z)).Wit
  rows : ∀ z m w, Label.Sound ⟨x z, q z m, Z z, ty z⟩ → M.Rel z m w → Rel (x z) (q z m) (wit z m w)
  str : M.Msg ↪ RealWidths.Str
  put : RealWidths.Str → M.Msg
  put_str : ∀ s, s.length ≤ 12000 + 16 * m → str (put s) = s
  dg : BitVec 512 ↪ M.Dg
  d : ℕ
  h : ∀ s, M.h s = dg (RealWidths.win 512 0 (D.H (str s)))
  hd : ∀ s, M.hd s = dg (cutTo d (RealWidths.win 512 0 (D.H (str s))))
  hw : ∀ s, M.hw s = dg (cutTo 456 (RealWidths.win 512 0 (D.H (str s))))
namespace LedH
variable {m : ℕ} {M : Data σ} {D : RealWidths.Free m} (L : LedH M D)
def led : Led M D.par :=
  { L with
    enc := fun _ c => L.put (RealWidths.enc D.pid c)
    enc_inj := fun a c d r r' e => RealWidths.enc_inj D a c d r r' (by
      rw [← L.put_str _ (RealWidths.enc_len D a c r), e, L.put_str _ (RealWidths.enc_len D a d r')])
    hw := fun a c d r r' e => by
      rw [L.hw, L.hw, L.put_str _ (RealWidths.enc_len D a c r), L.put_str _ (RealWidths.enc_len D a d r')]
      exact congrArg (fun y : BitVec 456 => L.dg (y.setWidth 512)) e }
/-- What Find outputs is a collision of H, on 512 or 456 bits. -/
theorem finds {y : M.Msg × M.Msg} : (M.Coll M.h y ↔ L.str y.1 ≠ L.str y.2 ∧ RealWidths.win 512 0 (D.H (L.str y.1)) =
    RealWidths.win 512 0 (D.H (L.str y.2))) ∧ (M.Coll M.hw y ↔ L.str y.1 ≠ L.str y.2 ∧
    cutTo 456 (RealWidths.win 512 0 (D.H (L.str y.1))) = cutTo 456 (RealWidths.win 512 0 (D.H (L.str y.2)))) := by
  simp [Data.Coll, L.h, L.hw]
end LedH

/-- What the run outputs or logs: chain, accounts, log, named openings; named slots (form, input, opening, account). -/
structure Out (P : Par Wd) where
  len : ℕ
  ch : List P.Mined
  U : ℕ
  A : ℕ → P.Acct
  lg : Log P
  named : List P.Opening
  slots : List (ℕ × ℕ × P.Opening × Option ℕ)
namespace Out
variable {P : Par Wd} (O : Out P)
/-- The view with the ports that the reader returns. -/
def view (items : List P.Item) : View P := ⟨O.len, items, O.U, O.A, O.lg, O.named⟩
def Astray (x : P.Mined) (i : ℕ) (o : P.Opening) : Prop := ∃ z ∈ O.lg,
  P.tid x.f.sd = P.tid (z.2.sd (O.A z.1)) ∧ Shows x.f i o ∧ (z.2.plan (O.A z.1)).c i ≠ some o.cm
/-- The events excluded by no_equal_cm_no_sup. -/
def EvA : Prop := ¬ (O.ch.flatMap (·.f.cms)).Nodup ∨ ¬ (O.ch.map fun x => P.tid x.f.sd).Nodup ∨ (∃ c ⊆ O.named, Sup O.ch c) ∨
  (Dev O.A O.lg O.ch O.named ∧ ¬ ∃ x ∈ O.ch, ∃ o ∈ O.named, ∃ i, O.Astray x i o) ∨ (Lost O.A O.lg O.ch ∧ ¬ Miss O.A O.lg)
/-- The rest of Dbl and Dev, at named slots. -/
def EvB : Prop := ∃ k i o a x, (k, i, o, a) ∈ O.slots ∧ o ∈ O.named ∧ O.ch[k]? = some x ∧ (O.Astray x i o ∨
  ∃ k' i' a' x', (k', i', o, a') ∈ O.slots ∧ O.ch[k']? = some x' ∧ (k, i) ≠ (k', i') ∧ Shows x.f i o ∧ Shows x'.f i' o)
/-- Theft at a named slot, from an unrevealed account. -/
def EvT (Rev : ℕ → Prop) : Prop := ∃ k i o a x, (k, i, o, some a) ∈ O.slots ∧ o ∈ O.named ∧ O.ch[k]? = some x ∧ a < O.U ∧
  ¬ Rev a ∧ ThfAt O.A O.lg a o x.f i
/-- A charge of the run has Ref. -/
def Flag (s : Bool) (items : List P.Item) : Prop :=
  ∃ k i o a u, (k, i, o, a) ∈ O.slots ∧ items[k]? = some u ∧ (O.view items).Flag s u i o a
/-- χ is a charge of the run at a position in pos, and has Ref on the label l. -/
def Charged (s : Bool) (pos : ℕ → Prop) (l : P.Label) (χ : P.Charge) : Prop := ∃ k i o a x, (k, i, o, a) ∈ O.slots ∧ O.ch[k]? = some x ∧
  pos k ∧ (O.view []).charge x.f i o a = some χ ∧ Ref s l χ
/-- Sup, Dbl, Dev are covered once two slots at most are named. -/
theorem three (h : (∃ c ⊆ O.named, Sup O.ch c) ∨ Dbl O.ch O.named ∨ Dev O.A O.lg O.ch O.named) :
    O.EvA ∨ ∃ sl, sl.length ≤ 2 ∧ EvB { O with slots := sl } := by
  rcases h with h | (⟨o, ho, k, k', i, i', ne, s, s'⟩ | ⟨k, k', ne, e⟩ | h) | h
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inr ⟨[(k, i, o, none), (k', i', o, none)], le_rfl, k, i, o, none, _, by simp, ho, List.getElem?_eq_getElem k.2,
      .inr ⟨k', i', none, _, by simp, List.getElem?_eq_getElem k'.2, by simpa [Fin.ext_iff] using ne, s, s'⟩⟩
  · exact .inl (.inr (.inl fun nd => ne (Fin.ext ((nd.getElem_inj_iff (hi := by simp)
      (hj := by simp)).mp (by simpa using e)))))
  · exact .inl (.inl h)
  · by_cases c : ∃ x ∈ O.ch, ∃ o ∈ O.named, ∃ i, O.Astray x i o
    · obtain ⟨x, hx, o, ho, i, a⟩ := c
      obtain ⟨k, hk⟩ := List.getElem?_of_mem hx
      exact .inr ⟨[(k, i, o, none)], by simp, k, i, o, none, x, by simp, ho, hk, .inl a⟩
    · exact .inl (.inr (.inr (.inr (.inl ⟨h, c⟩))))
/-- The naming rule: two slots at most, and they show the rest of Dbl or Dev if any two do. -/
def Names : Prop := O.slots.length ≤ 2 ∧ ((∃ sl, sl.length ≤ 2 ∧ EvB { O with slots := sl }) → O.EvB)
theorem names_exist : ∃ sl, Names { O with slots := sl } := by
  by_cases h : ∃ sl, sl.length ≤ 2 ∧ EvB { O with slots := sl }
  exacts [h.imp fun _ z => ⟨z.1, fun _ => z.2⟩, ⟨[], Nat.zero_le _, fun c => absurd c h⟩]
def Three : Prop := (∃ c ⊆ O.named, Sup O.ch c) ∨ Dbl O.ch O.named ∨ Dev O.A O.lg O.ch O.named
variable {O} {items : List P.Item} (e : chain items = O.ch) (b : P.Bind) (cl : (O.view items).Clean)
  (nc : ¬ (O.view items).Clr [] [])
include e b cl nc
theorem evA (h : O.EvA) : (O.view items).Fls := by
  by_contra nf
  obtain ⟨_, X⟩ := View.ex b cl nc nf
  unfold EvA at h
  rw [← e] at h
  rcases h with h | h | ⟨c, hc, h⟩ | ⟨h, c⟩ | h
  · exact h X.no_equal
  · exact h X.one_m
  · exact X.no_sup hc h
  · obtain ⟨u, hu, z, hz, o, ho, i, a⟩ := X.dev_at h
    exact c ⟨_, List.mem_map_of_mem hu, o, ho, i, z, hz, a⟩
  · exact X.no_lost h.2 h.1
omit b cl nc in
theorem item {k : ℕ} {x} (h : O.ch[k]? = some x) : ∃ hk : k < items.length, items[k].1 = x := by
  rw [← e, List.getElem?_map, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hu
  exact ⟨hk, rfl⟩
theorem evB (s) (h : O.EvB) : (O.view items).Fls ∨ O.Flag s items := by
  refine or_iff_not_imp_left.mpr fun nf => ?_
  obtain ⟨_, X⟩ := View.ex b cl nc nf
  obtain ⟨k, i, o, a, x, m, ho, hx, h⟩ := h
  obtain ⟨hk, rfl⟩ := item e hx
  rcases h with ⟨z, hz, em, sh, ne⟩ | ⟨k', i', a', x', m', hx', ne, sh, sh'⟩
  · exact ⟨k, i, o, a, _, m, List.getElem?_eq_getElem hk, by_contra fun c =>
      ne ((X.right b (List.getElem_mem hk) ho sh c).logged z hz em)⟩
  · obtain ⟨hk', rfl⟩ := item e hx'
    exact (X.dbl_at (k := ⟨k, hk⟩) (k' := ⟨k', hk'⟩) ho (fun c => ne (congrArg (Prod.map Fin.val id) c)) sh sh' s a a').elim
      (fun f => ⟨k, i, o, a, _, m, List.getElem?_eq_getElem hk, f⟩) fun f => ⟨k', i', o, a', _, m', List.getElem?_eq_getElem hk', f⟩
theorem evT (s) {Rev} (h : O.EvT Rev) : O.Flag s items ∨ (O.view items).Forge Rev := by
  obtain ⟨k, i, o, a, x, m, ho, hx, ha, nr, h⟩ := h
  obtain ⟨hk, rfl⟩ := item e hx
  exact ((View.clear cl ⟨.nil, .nil⟩ nc).thf_at b (List.getElem_mem hk) ho h s).imp
    (fun f => ⟨k, i, o, _, _, m, List.getElem?_eq_getElem hk, f⟩) fun f => ⟨a, ha, nr, o, ho, _, List.getElem_mem hk, i, h.2.1.1, f⟩
end Out
/-- A slot in N shows a name of an input of the job. -/
def _root_.BindingLedger.Par.Job.Shown {P : Par Wd} (J : Job P) (V : View P) (N : ℕ × ℕ × P.Opening × Option ℕ → Prop) : Prop :=
  ∃ i < J.r.n, ∃ z, J.r.ins i = some z ∧ ∃ m u, V.items[m]? = some u ∧ ∃ j, Shows u.1.f j ((V.A J.b).op z) ∧
    N (m, j, (V.A J.b).op z, some J.b)
end link
end LedgerJoin
