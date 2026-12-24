import Graupel.Adaptive.Keygen.Proof.Wire.Plan
import Graupel.Keygen.Links.Proof.Lays
import Graupel.Keygen.Links.Proof.Tidy
/-! # Real messages under adaptive corruption: the real key store over the three real parts -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Laying
open Classical Finset Function Common Common.Threshold
open Common.Channels (Cp Only)
open Graupel.Keygen.Whole (Stream)
open Graupel.Keygen.Links (Tools Ring Seat Steps Vow Coins Base)
open Graupel.Keygen.Links.Laying (Shows Off value_eq unif_opening)
open Graupel.Keygen.Links.Counts (Weighs)
open MoulinUnaided (Bits shareBits)
variable {Λ : Tools} {N : ℕ} (h : Party) {α β : Type}

/-! ## The tables -/
abbrev Big (Λ : Tools) := Tab (Cell.Ans Λ)
abbrev Three (Λ : Tools) := Answers × Keygen.Links.Vows.State Digest Party Digest Digest Bits ×
  Tab (Tools.Secret.Ans Λ (S := Λ.Name) (D := Λ.Hist))
abbrev reals : (x : Piece Λ) → Three Λ → PMF (x.Ans × Three Λ) :=
  Keygen.Links.both (ro dist) (Keygen.Links.both (Keygen.Links.Vows.host true) Keygen.Links.Plant.real)
/-- The part that holds a cell. No part holds the streams of the opening of h. -/
def place : Cell Λ → ℕ
  | .inl _ => 0 | .inr (.inl _) => 1 | .inr (.inr (.inr (.opening _ i ..))) => if i = h then 3 else 2 | _ => 2
structure Tied (t : Big Λ) (u : Three Λ) : Prop where
  asks : Shows (place h) 0 .inl (fun _ => id) t u.1
  hash : Shows (W := fun _ => Vow) (place h) 1 (fun x => .inr (.inl x)) (fun _ => id) t u.2.1.1
  reads : Shows (place h) 2 (fun z => .inr (.inr z)) (fun _ => id) t u.2.2
/-- The tables are tied, and neither the commitments nor the cells of the opening of h have changed. -/
def Kept (t₀ : Big Λ) (u₀ : Three Λ) (t : Big Λ) (u : Three Λ) : Prop :=
  Tied h t u ∧ u.2.1.2 = u₀.2.1.2 ∧ ∀ z, place h z = 3 → t z = t₀ z
variable {h}
theorem place_secret (z : Secret Λ) : place h (.inr (.inr z)) = 2 ∨ place h (.inr (.inr z)) = 3 := by
  rcases z with z | z
  · exact .inl rfl
  · cases z <;> simp only [place, true_or]
    split_ifs <;> simp
theorem cell_cp {t₀ u₀} (z : Cell Λ) (t u) (hz : place h z ≠ 3) (k : Kept h t₀ u₀ t u) :
    Cp (fun r r' => r.1 = r'.1 ∧ Kept h t₀ u₀ r.2 r'.2) (ro (Cell.law Λ) z t) (lawWith reals (plain z) u) := by
  obtain ⟨o, ⟨g, v⟩, c⟩ := u
  have far {n} {t' : Big Λ} (e : Off (place h) n t t') (ne : n ≠ 3) (z) (hz : place h z = 3) : t' z = t₀ z :=
    (e z (hz ▸ ne.symm)).trans (k.2.2 z hz)
  rw [← PMF.map_id (ro ..)]
  rcases z with z | z | z
  · refine (lawWith_call reals (.inl z) _).symm ▸ Coupled.map ?_
    exact (k.1.asks.ro Sum.inl_injective (Cell.law Λ) dist z rfl (PMF.map_id _)).imp fun r r' e =>
      ⟨e.1.symm, ⟨e.2.1, k.1.hash.off e.2.2, k.1.reads.off e.2.2⟩, k.2.1, far e.2.2 (by decide)⟩
  · refine ((lawWith_call reals (.inr (.inl (.G z))) _).trans ((PMF.map_comp ..).trans (PMF.map_comp ..))).symm ▸ Coupled.map ?_
    rw [value_eq]
    exact (k.1.hash.ro (fun _ _ e => by simpa using e) (Cell.law Λ) (fun _ => unif Vow) z rfl (PMF.map_id _)).imp fun r r' e =>
      ⟨e.1.symm, ⟨k.1.asks.off e.2.2, e.2.1, k.1.reads.off e.2.2⟩, k.2.1, far e.2.2 (by decide)⟩
  · refine ((lawWith_call reals (.inr (.inr ⟨z, none⟩)) _).trans (PMF.map_comp ..)).symm ▸ Coupled.map ?_
    exact (k.1.reads.ro (fun _ _ e => by simpa using e) (Cell.law Λ) (fun _ => unif _) z ((place_secret z).resolve_right hz)
      (by rcases z with z | z <;> exact PMF.map_id _)).imp fun r r' e =>
      ⟨e.1.symm, ⟨k.1.asks.off e.2.2, k.1.hash.off e.2.2, e.2.1⟩, k.2.1, far e.2.2 (by decide)⟩
/-- Code that reads no cell of the opening of h runs alike on both sides. -/
theorem code_cp {p : Code Λ α} (hp : Only (place h · ≠ 3) p) {t u} (k : Tied h t u) :
    Cp (fun r r' => r.1 = r'.1 ∧ Kept h t u r.2 r'.2) (lawWith (ro (Cell.law Λ)) p t) (lawWith reals (p.via plain) u) := by
  rw [lawWith_via]
  exact Cp.run (I := Kept h t u) cell_cp hp ⟨k, rfl, fun _ _ => rfl⟩

/-! ## The store -/
abbrev Asked (Λ : Tools) := (Oracle ⊕ Stream) ⊕ Keygen.Links.Prim Λ
abbrev Told (Λ : Tools) : Asked Λ → Type := Two (Two Oracle.Ans Stream.Ans) (Keygen.Links.Prim.Ans Λ)
section
variable {Q : Type} {R : Q → Type} (read : (z : Cell Λ) → Prog Q R z.Ans)
/-- The calls of the store, as cells. -/
def cells (O : Finset Party) : (z : Keygen.Links.Public ⊕ Secret Λ) → Prog Q R (Two Keygen.Links.Public.Ans (Tools.Secret.Ans Λ) z)
  | .inl (.inl (.inl z)) => read (.inl (.inl (.inl z))) | .inl (.inl (.inr z)) => read (.inl (.inr z))
  | .inl (.inr z) => read (.inr (.inl z)) | .inr (.inl z) => read (.inr (.inr (.inl (turned O z))))
  | .inr (.inr z) => read (.inr (.inr (.inr z)))
variable (N) in
/-- One call of the real store. -/
def keeper (C : Finset Party) : (x : Asked Λ) → Store Λ → Prog Q R (Told Λ x × Store Λ)
  | .inl (.inl z), w => (·, w) <$> read (.inl (.inl (.inl z)))
  | .inl (.inr z), w => (·, w) <$> read (.inl (.inr z))
  | .inr x, w => (fun r => (r.1, r.2, match x with | .link i _ keys => update w.2 i {j ∈ C | keys j ≠ 0} | _ => w.2)) <$>
      (Ring.answer N ∅ x w.1).via (cells read (w.2 (caller x)))
theorem running_eq (C : Finset Party) (p : Steps Λ α) (w : Store Λ) : running N read C p w = p.serve (keeper N read C) w := rfl
end
theorem plain_keeper (C : Finset Party) (x : Asked Λ) (w : Store Λ) :
    running N plain C (call x) w = (keeper N (call (R := Cell.Ans Λ)) C x w).via plain := by
  rw [running_eq, serve_call]
  rcases x with (z | z) | x
  · rfl
  · rfl
  rw [keeper, keeper, via_map, via_via]
  refine congrArg (_ <$> Prog.via · _) (funext ?_)
  rintro (((z | z) | z) | z | z) <;> simp only [cells, via_call]
variable (h) in
/-- The store with no commitment of h. -/
def bare (w : Store Λ) : Store Λ := ({ w.1 with vowed := update w.1.vowed h none }, w.2)
variable (h) in
def Plain : Asked Λ → Prop | .inr (.vow i ..) | .inr (.reveal i) => i ≠ h | _ => True
theorem only_each {Q : Type} {R : Q → Type} {G : Q → Prop} : ∀ {n : ℕ} {f : Fin n → Prog Q R α}, (∀ i, Only G (f i)) → Only G (each n f)
  | 0, _, _ => trivial
  | _ + 1, _, e => (e 0).bind fun _ => (only_each fun i => e i.succ).bind fun _ => trivial
theorem only_keeper (C : Finset Party) {x : Asked Λ} (p : Plain h x) (w : Store Λ) :
    Only (place h · ≠ 3) (keeper N (call (R := Cell.Ans Λ)) C x w) := by
  let G : Keygen.Links.Public ⊕ Secret Λ → Prop := Sum.elim (fun _ => True) fun z => place h (.inr (.inr z)) ≠ 3
  have two : (2 : ℕ) ≠ 3 := by decide
  rcases x with (z | z) | x
  · exact ⟨(by decide : (0 : ℕ) ≠ 3), fun _ => trivial⟩
  · exact ⟨(by decide : (0 : ℕ) ≠ 3), fun _ => trivial⟩
  refine .map _ (Only.via (G' := G) ?_ ?_)
  · rintro (((z | z) | z) | z | z) e
    exacts [⟨(by decide : (0 : ℕ) ≠ 3), fun _ => trivial⟩, ⟨(by decide : (0 : ℕ) ≠ 3), fun _ => trivial⟩,
      ⟨(by decide : (1 : ℕ) ≠ 3), fun _ => trivial⟩, ⟨two, fun _ => trivial⟩, ⟨e, fun _ => trivial⟩]
  generalize (∅ : Finset Party) = C'
  have st (i j y) : Only G (w.1.stream C' i j y) := by unfold Ring.stream; split_ifs; exacts [trivial, ⟨two, fun _ => trivial⟩]
  have zs (i ι d) : Only G (w.1.zeroShare N C' i ι d) := .map _ (only_each fun j => by split_ifs; exacts [.map _ (st ..), trivial])
  cases x with
  | link | reveal => trivial
  | pad => exact .map _ (zs ..)
  | tag | test | point | encrypt | decrypt | stored => exact .map _ (st ..)
  | masks | errors | coinKey => exact ⟨two, fun _ => trivial⟩
  | G => exact ⟨trivial, fun _ => trivial⟩
  | vow i d y =>
    rw [Ring.answer]; split
    · trivial
    · exact (zs ..).bind fun _ => ⟨(if_neg p).trans_ne two, fun _ => ⟨trivial, fun _ => trivial⟩⟩
theorem keeper_bare (C : Finset Party) {x : Asked Λ} (p : Plain h x) (w : Store Λ) :
    keeper N (call (R := Cell.Ans Λ)) C x (bare h w) = (fun r => (r.1, bare h r.2)) <$> keeper N call C x w ∧
      Leaves (fun r => r.2.1.vowed h = w.1.vowed h) (keeper N (call (R := Cell.Ans Λ)) C x w) := by
  rcases x with (z | z) | x
  · exact ⟨rfl, fun _ => rfl⟩
  · exact ⟨rfl, fun _ => rfl⟩
  have main : Ring.answer N ∅ x (bare h w).1 = (fun r => (r.1, (bare h (r.2, w.2)).1)) <$> Ring.answer N ∅ x w.1 ∧
      Leaves (fun r => r.2.vowed h = w.1.vowed h) (Ring.answer N ∅ x w.1) := by
    cases x with
    | link => exact ⟨rfl, rfl⟩
    | reveal i => exact ⟨congrArg (fun o : Option (Vow × Digest) => (pure (o.elim 0 (·.2), _) : Base Λ _)) (update_of_ne p ..), rfl⟩
    | vow i d y =>
      rw [Ring.answer, Ring.answer, show (bare h w).1.vowed i = w.1.vowed i from update_of_ne p ..]
      split
      · exact ⟨rfl, rfl⟩
      · refine ⟨?_, Hop.leaves_bind (Hop.leaves_true _) fun _ _ _ _ => update_of_ne (Ne.symm p) ..⟩
        simp only [_root_.map_bind, map_pure, bare, update_comm p]
        rfl
    | _ => exact ⟨by rw [Ring.answer, Ring.answer, Functor.map_map] <;> rfl, Hop.leaves_map _ fun _ => rfl⟩
  refine ⟨?_, Hop.leaves_bind (Plays.leaves_via _ main.2) fun _ e => e⟩
  rw [keeper, keeper, show (bare h w).2 = w.2 from rfl, main.1, via_map, Functor.map_map, Functor.map_map]
  cases x <;> rfl
theorem unturned {w : Store Λ} {i j : Party} (a : i ∉ w.2 i) (b : j ∉ w.2 i) {x} : turned (w.2 i) (cell w i j x) = cell w i j x :=
  if_neg (by rcases le_total i j with e | e <;> simp [cell, e, a, b])
/-- The real part for the streams does not read the classes. -/
theorem laying_plain (C B : Finset Party) {x : Asked Λ} (p : Plain h x) (w : Store Λ) (own : h ∉ w.2 h) (u : Three Λ) :
    lawWith reals (laying N h C B x w) u = lawWith reals (keeper N plain C x w) u := by
  have real (x) : lawWith reals (running N plain C (call x) w) u = lawWith reals (keeper N plain C x w) u :=
    congrArg (lawWith reals · u) (serve_call ..)
  rcases x with z | x
  · exact real _
  cases x with
  | point i j s d =>
    rw [laying]; split_ifs with a
    · obtain ⟨rfl, rfl, n, a⟩ := a
      rw [keeper, Ring.answer, if_pos rfl, Ring.stream, if_neg (notMem_empty _), ← unturned own a]; rfl
    · exact real _
  | encrypt i j d y =>
    rw [laying]; split_ifs with a
    · obtain ⟨rfl, n, a⟩ := a
      rw [keeper, Ring.answer, Ring.stream, if_neg (notMem_empty _), ← unturned own a]; rfl
    · exact real _
  | stored i j s => rw [laying, keeper, Ring.answer, Ring.stream, if_neg (notMem_empty _)]; rfl
  | masks | errors | coinKey => rfl
  | vow i d y => rw [laying, if_pos (show i ≠ h from p)]; exact real _
  | reveal i => rw [laying, if_pos (show i ≠ h from p)]; exact real _
  | _ => exact real _

/-! ## One call of the store -/
variable (h) in
/-- The commitment of h on both sides. -/
def Vowed (w : Store Λ) (t : Big Λ) (u : Three Λ) : Prop :=
  w.1.vowed h = none ∧ u.2.1.2 h = none ∧ (∀ z, place h z = 3 → t z = none) ∨
    ∃ y r s x, w.1.vowed h = some (y, r) ∧ u.2.1.2 h = some (s, y, some x, some r)
variable (h) in
def Stores (w : Store Λ) (t : Big Λ) (w' : Store Λ) (u : Three Λ) : Prop := w' = bare h w ∧ Tied h t u ∧ Vowed h w t u ∧ h ∉ w.2 h
theorem plain_cp (C : Finset Party) {x : Asked Λ} (p : Plain h x) {w t u} (k : Tied h t u) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = bare h r.1.2 ∧ r.1.2.1.vowed h = w.1.vowed h ∧ Kept h t u r.2 r'.2)
      (lawWith (ro (Cell.law Λ)) (keeper N call C x w) t) (lawWith reals (keeper N plain C x (bare h w)) u) := by
  rw [← serve_call (keeper N plain C), ← running_eq, plain_keeper, (keeper_bare C p w).1, via_map, lawWith_map, ← PMF.map_id (lawWith (ro _) ..)]
  exact Coupled.map (((code_cp (only_keeper C p w) k).left (lawWith_leaves (keeper_bare C p w).2 t)).imp fun r r' e =>
    ⟨(congrArg Prod.fst e.1.1 :), congrArg (bare h ·.2) e.1.1.symm, e.2, e.1.2⟩)
theorem Vowed.kept {w w' : Store Λ} {t u t' u'} (v : Vowed h w t u) (e : w'.1.vowed h = w.1.vowed h) (k : Kept h t u t' u') :
    Vowed h w' t' u' := by
  unfold Vowed at v ⊢
  rw [e, k.2.1]
  exact v.imp_left fun a => ⟨a.1, a.2.1, fun z hz => (k.2.2 z hz).trans (a.2.2 z hz)⟩
variable (h) in
/-- The commitment of h weighs 1. -/
def vows : Asked Λ → ℕ | .inr (.vow i ..) => if i = h then 1 else 0 | _ => 0
theorem keeper_own {C : Finset Party} (safe : h ∉ C) (x : Asked Λ) {w : Store Λ} (own : h ∉ w.2 h) :
    Leaves (fun r => h ∉ r.2.2 h) (keeper N (call (R := Cell.Ans Λ)) C x w) := by
  rcases x with (z | z) | x
  · exact fun _ => own
  · exact fun _ => own
  refine Hop.leaves_map _ fun _ => ?_
  cases x <;> try exact own
  rename_i i _ _ _
  show h ∉ update w.2 i _ h
  rw [update_apply]; split_ifs
  exacts [fun m => safe (mem_filter.1 m).1, own]
theorem call_cp {C : Finset Party} (safe : h ∉ C) (B : Finset Party) (x : Asked Λ) {w t w' u} (k : Stores h w t w' u) (fresh : vows h x = 1 → w.1.vowed h = none) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Stores h r.1.2 r.2 r'.1.2 r'.2 ∧ (vows h x = 0 → r.1.2.1.vowed h = w.1.vowed h))
      (lawWith (ro (Cell.law Λ)) (keeper N call C x w) t) (lawWith reals (laying N h C B x w') u) := by
  obtain ⟨rfl, tied, v, own⟩ := k
  by_cases p : Plain h x
  · rw [laying_plain C B p (bare h w) own]
    exact ((plain_cp C p tied).left (lawWith_leaves (keeper_own safe x own) t)).imp fun r r' ⟨e, o⟩ =>
      ⟨e.1, ⟨e.2.1, e.2.2.2.1, v.kept e.2.2.1 e.2.2.2, o⟩, fun _ => e.2.2.1⟩
  rcases x with z | x
  · exact (p trivial).elim
  cases x <;> try exact (p trivial).elim
  case reveal i =>
    obtain rfl : i = h := not_not.1 p
    obtain ⟨o, ⟨g, s⟩, c⟩ := u
    rw [laying, if_neg (not_not.2 rfl), lawWith_map]
    refine ((congrArg _ ((lawWith_call reals (.inr (.inl (.reveal i 0))) _).trans (PMF.map_comp ..))).trans (PMF.map_comp ..)).symm ▸ ?_
    rcases v with a | ⟨y, r, z, x, a⟩
    · simp only [Keygen.Links.Vows.host, show s i = _ from a.2.1, PMF.pure_map]
      exact Coupled.pure ⟨by simp only [a.1]; rfl, ⟨rfl, tied, .inl a, own⟩, fun _ => rfl⟩
    · simp only [Keygen.Links.Vows.host, show s i = _ from a.2, PMF.pure_map]
      exact Coupled.pure ⟨by simp only [a.1]; rfl, ⟨rfl, tied, .inr ⟨y, r, z, x, a⟩, own⟩, fun _ => rfl⟩
  case vow i d y =>
    obtain rfl : i = h := not_not.1 p
    have none := fresh (if_pos rfl)
    obtain ⟨-, un, cells0⟩ := v.resolve_right fun ⟨_, _, _, _, a⟩ => nomatch none.symm.trans a.1
    have e : keeper N (call (R := Cell.Ans Λ)) C (.inr (.vow i d y)) w = keeper N call C (.inr (.pad i 31 d 0)) w >>= fun a =>
        call (R := Cell.Ans Λ) (.inr (.inr (.inr (.opening d.1 i d (shareBits (y + a.1).2.2.2))))) >>= fun b =>
        call (R := Cell.Ans Λ) (.inr (.inl (Λ.sid d.1, i, b.2.2.1))) >>= fun g =>
        pure ((g.1, g.2 + shareBits (y + a.1).2.2.2), { w.1 with
          vowed := update w.1.vowed i ((g.1, g.2 + shareBits (y + a.1).2.2.2), b.2.2.1) }, w.2) := by
      rw [keeper, keeper, Ring.answer, Ring.answer, none]
      simp only [via_bind, via_map, _root_.map_bind, bind_map_left, zero_add]
      rfl
    rw [e, laying, if_neg (not_not.2 rfl)]
    dsimp only
    rw [running_eq, serve_call]
    have still : Leaves (fun r => r.2 = w) (keeper N (call (R := Cell.Ans Λ)) C (.inr (.pad i 31 d 0)) w) := by
      rw [keeper, Ring.answer, via_map, Functor.map_map]; exact Hop.leaves_map _ fun _ => rfl
    refine ((plain_cp (N := N) C (x := .inr (.pad i 31 d 0)) trivial tied).left (lawWith_leaves still t)).seq ?_
    rintro ⟨⟨a, _⟩, t₁⟩ ⟨⟨_, _⟩, o, ⟨g, s⟩, c⟩ ⟨⟨rfl, rfl, -, k₁, same, off⟩, rfl⟩
    dsimp only at same off ⊢
    generalize shareBits _ = x'
    rw [lawWith_map]
    refine ((congrArg _ ((lawWith_call reals (.inr (.inl (.vow (Λ.sid d.1) i (some x')))) _).trans (PMF.map_comp ..))).trans
      (PMF.map_comp ..)).symm ▸ ?_
    simp only [Keygen.Links.Vows.host, show s i = _ from (congrFun same i).trans un, PMF.map_bind, PMF.map_comp]
    have fresh₁ : t₁ (.inr (.inr (.inr (.opening d.1 i d x')))) = Option.none :=
      have at3 : place i (.inr (.inr (.inr (.opening d.1 i d x')))) = 3 := if_pos rfl
      (off _ at3).trans (cells0 _ at3)
    rw [lawWith_call_seq, ro_none _ fresh₁, ← unif_opening, PMF.bind_map, PMF.bind_map]
    refine Cp.same (unif Coins) fun b => ?_
    have f : Off (place i) 3 t₁ (@update _ _ (fun a b => propDecidable (a = b)) t₁ (.inr (.inr (.inr (.opening d.1 i d x')))) (some b)) :=
      fun z hz => @update_of_ne _ _ (fun a b => propDecidable (a = b)) _ _ (by rintro rfl; exact hz (if_pos rfl)) _ _
    rw [comp_apply, comp_apply, lawWith_call_seq, PMF.map, value_eq]
    have one := (k₁.hash.off f).ro (fun _ _ e => by simpa using e) (Cell.law Λ) (fun _ => unif Vow) (Λ.sid d.1, i, b.2.2.1) rfl (PMF.map_id _)
    dsimp only at one ⊢
    refine Cp.bind one ?_
    rintro ⟨r, t₂⟩ ⟨_, g'⟩ ⟨rfl, a₁, a₂⟩
    exact Coupled.pure ⟨rfl, ⟨by simp only [bare, update_idem, comp_apply], ⟨(k₁.asks.off f).off a₂, a₁, (k₁.reads.off f).off a₂⟩,
      .inr ⟨_, _, Λ.sid d.1, x', update_self .., by simp only [comp_apply, update_self]⟩, own⟩, fun n => by simp [vows] at n⟩
/-- A program that asks for the commitment of h once at most. -/
theorem steps_cp {C : Finset Party} (safe : h ∉ C) (B : Finset Party) {p : Steps Λ α} {n : ℕ} (hp : Weighs (vows h) p n) (one : n ≤ 1) {w t w' u} (k : Stores h w t w' u)
    (fresh : n = 1 → w.1.vowed h = none) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Stores h r.1.2 r.2 r'.1.2 r'.2 ∧ (n = 0 → r.1.2.1.vowed h = w.1.vowed h))
      (lawWith (ro (Cell.law Λ)) (p.serve (keeper N call C) w) t) (lawWith reals (p.serve (laying N h C B) w') u) := by
  induction p generalizing n w t w' u with
  | ret a => exact Coupled.pure ⟨rfl, k, fun _ => rfl⟩
  | draw l f ih => exact Keygen.Whole.Mirror.bind_same l fun a m => ih a (hp a m) one k fresh
  | ask x f ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call]
    have le := hp.1
    refine (call_cp safe B x k fun e => fresh (by omega)).seq fun r r' e => ?_
    rw [← e.1]
    exact (ih r.1.1 (hp.2 _) (by omega) e.2.1 fun a => (e.2.2 (by omega)).trans (fresh (by omega))).imp fun _ _ b =>
      ⟨b.1, b.2.1, fun z => (b.2.2 (by omega)).trans (e.2.2 (by omega))⟩
end Graupel.Adaptive.Keygen.Wire.Laying
