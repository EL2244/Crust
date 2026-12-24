import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.Plan
import Graupel.Adaptive.Keygen.Proof.Wire.Lays
/-! # Part (b) on real messages: the store of the real code over the three real parts -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard.Laying
open Classical Finset Function Common Common.Threshold
open Common.Channels (Cp Only)
open Graupel.Keygen.Whole (Padded Public)
open Graupel.Keygen.Links (Tools Ring Seat Steps Vow Coins)
open Graupel.Keygen.Links.Laying (unif_opening)
open Graupel.Keygen.Links.Counts (Weighs)
open Wire (Spare Vault Store Secret Notes Note note noting reading running)
open Wire.Guard (law_secret)
open Wire.Laying (place keeper running_eq Plain only_keeper keeper_bare unturned vows keeper_own cells)
open Back.Gather (Low)
open MoulinUnaided (shareBits)
variable {Λ : Tools} {T N : ℕ} {h : Party} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public} {o : Padded} {e : Spare}
  {α β : Type}

/-! ## The hosts -/
abbrev reals (U : Back.Under T N F) := parts (Λ := Λ) U true none
theorem sheets_low (x) (t : Tables Λ U) : sheets U (.inl x) t = (Back.Gather.low U x t.2).map fun r => (r.1, t.1, r.2) := by
  simp only [sheets, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem sheets_read (z) (t : Tables Λ U) : sheets U (.inr (.read z)) t =
    (ro (fun z => Wire.Cell.law Λ (.inr z)) z t.1).map fun r => (r.1, r.2, t.2) := by
  simp only [sheets, under, noting]
  rcases m : t.1 z with _ | u
  · rw [ro_none _ m, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
  · rw [ro_some _ m, Option.elim_some, lawWith_pure, PMF.pure_map, PMF.pure_map]
theorem sheets_write (z u) (t : Tables Λ U) : sheets U (.inr (.write z u)) t = .pure ((), update t.1 z u, t.2) := by
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map]
theorem sheets_fill (z u) (t : Tables Λ U) : sheets U (.inr (.fill z u)) t =
    .pure ((t.1 (.inr (.inl z))).getD u, update t.1 (.inr (.inl z)) (some ((t.1 (.inr (.inl z))).getD u)), t.2) := by
  simp only [sheets, under, noting, lawWith_pure, PMF.pure_map]
theorem reals_vow (c) (u : Ground Λ U) : reals U (.inr (.inl c)) u =
    (Keygen.Links.Vows.host true c u.2.1).map fun r => (r.1, u.1, r.2, u.2.2) := PMF.map_comp ..
theorem reals_shelf (c) (u : Ground Λ U) : reals U (.inr (.inr c)) u = (shelf none c u.2.2).map fun r => (r.1, u.1, u.2.1, r.2) :=
  PMF.map_comp ..

/-! ## The tables -/
variable (h) in
/-- The cells of the opening of h, which no part holds. -/
def Own (z : Secret Λ) : Prop := place h (.inr (.inr z)) = 3
variable (h) in
structure Tied (t : Tables Λ U) (u : Ground Λ U) : Prop where
  low : t.2 = u.1
  hash : ∀ z, t.1 (.inl z) = u.2.1.1 z
  reads : ∀ z, ¬ Own h z → t.1 (.inr z) = u.2.2.1 z
variable (h) in
/-- The tables are tied, and neither the commitments nor the cells of the opening of h have changed. -/
def Kept (t₀ : Tables Λ U) (u₀ : Ground Λ U) (t : Tables Λ U) (u : Ground Λ U) : Prop :=
  Tied h t u ∧ u.2.1.2 = u₀.2.1.2 ∧ ∀ z, Own h z → t.1 (.inr z) = t₀.1 (.inr z)
variable (h) in
/-- The calls that the parts serve. -/
def Mild : Deep T N F ⊕ Note Λ → Prop
  | .inl _ | .inr (.read (.inl _)) | .inr (.fill ..) => True
  | .inr (.read (.inr z)) | .inr (.write (.inr z) _) => ¬ Own h z
  | .inr (.write (.inl _) _) | .inr (.search _) => False
theorem Kept.put {t₀ t : Tables Λ U} {u₀ u : Ground Λ U} (k : Kept h t₀ u₀ t u) {z : Secret Λ} (n : ¬ Own h z) (v) {d d'} :
    Kept h t₀ u₀ (@update _ _ d t.1 (.inr z) (some v), t.2) (u.1, u.2.1, @update _ _ d' u.2.2.1 z (some v), u.2.2.2) := by
  refine ⟨⟨k.1.low, fun c => (Wire.Guard.put_ne (f := t.1) Sum.inl_ne_inr).trans (k.1.hash c), fun c m => ?_⟩, k.2.1, fun c m => ?_⟩
  · by_cases q : c = z
    · subst q; exact (Wire.Guard.put_self t.1 ..).trans (Wire.Guard.put_self u.2.2.1 ..).symm
    · exact (Wire.Guard.put_ne (f := t.1) fun a => q (Sum.inr.inj a)).trans ((k.1.reads c m).trans (Wire.Guard.put_ne (f := u.2.2.1) q).symm)
  · exact (Wire.Guard.put_ne (f := t.1) (by rintro ⟨⟩; exact n m)).trans (k.2.2 c m)
theorem hash_cp {t : Tables Λ U} {g : Wire.Spot → Option Vow} (s : ∀ z, t.1 (.inl z) = g z) (z) :
    Cp (fun r r' => r.1 = r'.1 ∧ r.2.2 = t.2 ∧ (∀ c, r.2.1 (.inl c) = r'.2 c) ∧ ∀ c, r.2.1 (.inr c) = t.1 (.inr c))
      (sheets U (.inr (.read (.inl z))) t) (MoulinUnaided.EngineWire.value (unif Vow) g z) := by
  rw [sheets_read, Keygen.Links.Laying.value_eq]
  rcases m : g z with _ | v
  · rw [ro_none _ ((s z).trans m), ro_none (V := fun _ => Vow) _ m, PMF.map_comp]
    refine Cp.maps (unif Vow) fun v _ => ⟨rfl, rfl, fun c => ?_, fun c => Wire.Guard.put_ne (f := t.1) Sum.inr_ne_inl⟩
    dsimp only [comp_apply]
    by_cases q : c = z
    · subst q; rw [Wire.Guard.put_self, Wire.Guard.put_self]
    · rw [Wire.Guard.put_ne q, Wire.Guard.put_ne fun a => q (Sum.inl.inj a), s]
  · rw [ro_some _ ((s z).trans m), ro_some (V := fun _ => Vow) _ m, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, s, fun _ => rfl⟩
theorem call_tied {t₀ : Tables Λ U} {u₀ : Ground Λ U} (x : Deep T N F ⊕ Note Λ) (t u) (m : Mild h x) (k : Kept h t₀ u₀ t u) :
    Cp (fun r r' => r.1 = r'.1 ∧ Kept h t₀ u₀ r.2 r'.2) (sheets U x t) (lawWith (reals U) (down x) u) := by
  rcases x with x | ((z | z) | ⟨z | z, v⟩ | ⟨z, v⟩ | z) <;> try exact m.elim
  · refine (lawWith_call (reals U) (.inl x) u).symm ▸ ?_
    rw [sheets_low, k.1.low]
    exact Cp.maps _ fun r _ => ⟨rfl, ⟨rfl, k.1.hash, k.1.reads⟩, k.2⟩
  · refine (lawWith_call (reals U) (.inr (.inl (.G z))) u).symm ▸ ?_
    rw [reals_vow, Keygen.Links.Vows.host, PMF.map_comp, ← PMF.map_id (sheets ..)]
    exact Coupled.map ((hash_cp k.1.hash z).imp fun r r' a => ⟨a.1, ⟨a.2.1.trans k.1.low, a.2.2.1, fun c q => (a.2.2.2 c).trans (k.1.reads c q)⟩,
      k.2.1, fun c q => (a.2.2.2 c).trans (k.2.2 c q)⟩)
  · refine (lawWith_call (reals U) (.inr (.inr (.read ⟨z, none⟩))) u).symm ▸ ?_
    rw [reals_shelf, sheets_read]
    simp only [shelf, Option.elim_none, PMF.map_comp]
    show Cp _ _ ((ro (fun x => unif (Value Λ x)) z u.2.2.1).map _)
    rcases q : u.2.2.1 z with _ | v
    · rw [ro_none _ ((k.1.reads z m).trans q), ro_none _ q, law_secret, PMF.map_comp, PMF.map_comp]
      exact Cp.maps _ fun v _ => ⟨rfl, by dsimp only [comp_apply]; exact k.put m v⟩
    · rw [ro_some _ ((k.1.reads z m).trans q), ro_some _ q, PMF.pure_map, PMF.pure_map]
      exact Coupled.pure ⟨rfl, k⟩
  · refine (lawWith_call (reals U) (.inr (.inr (.write z v))) u).symm ▸ ?_
    rw [reals_shelf, sheets_write, shelf, PMF.pure_map]
    exact Coupled.pure ⟨rfl, k.put m v⟩
  · refine (lawWith_call (reals U) (.inr (.inr (.fill z v))) u).symm ▸ ?_
    have n : ¬ Own h (.inl z : Secret Λ) := (by decide : (2 : ℕ) ≠ 3)
    rw [reals_shelf, sheets_fill, shelf, PMF.pure_map, k.1.reads _ n]
    exact Coupled.pure ⟨rfl, k.put n _⟩
/-- Code that makes such calls alone runs alike on both sides. -/
theorem code_cp {p : Lower Λ T N F α} (hp : Only (Mild h) p) {t : Tables Λ U} {u} (k : Tied h t u) :
    Cp (fun r r' => r.1 = r'.1 ∧ Kept h t u r.2 r'.2) (lawWith (sheets U) p t) (lawWith (reals U) (p.via down) u) := by
  rw [lawWith_via]
  exact Cp.run (I := Kept h t u) call_tied hp ⟨k, rfl, fun _ _ => rfl⟩
theorem only_lower (p : Below T N F α) : Only (Mild (Λ := Λ) h) (lower N p) := by
  unfold lower
  refine Only.via (fun _ _ => ?_) (Only.all p)
  exact ⟨trivial, fun _ => trivial⟩

/-! ## The store -/
abbrev plainly (w : Store Λ) : Vault Λ := ⟨w, 0, 0, 0⟩
theorem real_eq {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans) (C : Finset Party) (x) (V : Vault Λ) : V.real N ask C x =
    (fun r => (r.1, { V with store := r.2 })) <$> (keeper N (call (R := Wire.Cell.Ans Λ)) C x V.store).via (reading ask) := by
  rw [Vault.real, running_eq, serve_call]
  refine congrArg _ ?_
  rcases x with (z | z) | x
  · simp only [keeper, via_map, via_call]
  · simp only [keeper, via_map, via_call]
  rw [keeper, keeper, via_map, via_via]
  refine congrArg (_ <$> Prog.via · _) (funext ?_)
  rintro (((z | z) | z) | z | z) <;> simp only [cells, via_call]
theorem only_real (C : Finset Party) {x} (p : Plain h x) (V : Vault Λ) : Only (Mild h) (V.real N (relay T N F P) C x) := by
  rw [real_eq]
  refine .map _ (Only.via ?_ (only_keeper C p V.store))
  rintro (z | z | z) m
  exacts [only_lower _, ⟨trivial, fun _ => trivial⟩, ⟨m, fun _ => trivial⟩]
/-- What a call keeps of the store. -/
def Same (h : Party) (w : Store Λ) (V : Vault Λ) : Prop := V = plainly V.store ∧ V.store.1.vowed h = w.1.vowed h ∧ h ∉ V.store.2 h
theorem leaves_and {Q : Type} {R : Q → Type} {A A' : α → Prop} {p : Prog Q R α} (a : Leaves A p) (a' : Leaves A' p) :
    Leaves (fun x => A x ∧ A' x) p := by
  induction p with
  | ret => exact ⟨a, a'⟩
  | draw _ _ ih => exact fun b => ih b (a b) (a' b)
  | ask _ _ ih => exact fun b => ih b (a b) (a' b)
theorem real_bare {C : Finset Party} (safe : h ∉ C) {x} (p : Plain h x) {w : Store Λ} (own : h ∉ w.2 h) :
    (fun r => (r.1, r.2.store)) <$> (plainly (Wire.Laying.bare h w)).real N (relay T N F P) C x =
      (fun r => (r.1, Wire.Laying.bare h r.2.store)) <$> (plainly w).real N (relay T N F P) C x ∧
    Leaves (fun r => Same h w r.2) ((plainly w).real N (relay T N F P) C x) := by
  rw [real_eq, real_eq, (keeper_bare C p w).1, via_map, Functor.map_map, Functor.map_map, Functor.map_map]
  exact ⟨rfl, Hop.leaves_bind (Plays.leaves_via _ (leaves_and (keeper_bare C p w).2 (keeper_own safe x own))) fun _ a => ⟨rfl, a⟩⟩
theorem keeping_bare {C : Finset Party} (safe : h ∉ C) {x} (p : Plain h x) {w : Store Λ} (own : h ∉ w.2 h) :
    Only (Mild h) (keeping (T := T) (F := F) N P o e C h x (plainly w)) ∧
    (fun r => (r.1, r.2.store)) <$> keeping (T := T) (F := F) N P o e C h x (plainly (Wire.Laying.bare h w)) =
      (fun r => (r.1, Wire.Laying.bare h r.2.store)) <$> keeping N P o e C h x (plainly w) ∧
    Leaves (fun r => Same h w r.2) (keeping (T := T) (F := F) N P o e C h x (plainly w)) := by
  rcases x with z | x
  · exact ⟨only_real C p _, real_bare safe p own⟩
  cases x with
  | pad i ι s x => exact ⟨only_real C (x := .inr (.pad ..)) trivial _, real_bare safe (x := .inr (.pad ..)) trivial own⟩
  | stored i j s =>
    rw [keeping, keeping]; split_ifs
    exacts [⟨⟨trivial, fun _ => trivial⟩, rfl, fun _ => ⟨rfl, rfl, own⟩⟩, ⟨trivial, rfl, rfl, rfl, own⟩]
  | coinKey => exact ⟨trivial, rfl, rfl, rfl, own⟩
  | _ => exact ⟨only_real C p _, real_bare safe p own⟩
/-- The real part for the streams does not read the names of parties. -/
theorem laying_plain (C : Finset Party) {x} (p : Plain h x) (w : Store Λ) (own : h ∉ w.2 h) (u : Ground Λ U) :
    lawWith (reals U) (laying h P o e C x w) u =
      lawWith (reals U) ((fun r => (r.1, r.2.store)) <$> (keeping N P o e C h x (plainly w)).via down) u := by
  rcases x with z | x
  · rfl
  cases x with
  | point i j s d =>
    rw [laying]; split_ifs with a
    · obtain ⟨rfl, rfl, n, a⟩ := a
      rw [show keeping N P o e C i (.inr (.point i j true d)) (plainly w) = (plainly w).real N (relay T N F P) C (.inr (.point i j true d)) from rfl,
        real_eq, keeper, Ring.answer, if_pos rfl, Ring.stream, if_neg (notMem_empty _), ← unturned own a]; rfl
    · rfl
  | encrypt i j d y =>
    rw [laying]; split_ifs with a
    · obtain ⟨rfl, n, a⟩ := a
      rw [show keeping N P o e C i (.inr (.encrypt i j d y)) (plainly w) = (plainly w).real N (relay T N F P) C (.inr (.encrypt i j d y)) from rfl,
        real_eq, keeper, Ring.answer, Ring.stream, if_neg (notMem_empty _), ← unturned own a]; rfl
    · rfl
  | vow i d y => rw [laying, if_pos (show i ≠ h from p)]
  | reveal i => rw [laying, if_pos (show i ≠ h from p)]
  | _ => rfl

/-! ## One call of the store -/
variable (h) in
/-- The commitment of h on both sides. -/
def Vowed (w : Store Λ) (t : Tables Λ U) (u : Ground Λ U) : Prop :=
  w.1.vowed h = none ∧ u.2.1.2 h = none ∧ (∀ z, Own h z → t.1 (.inr z) = none) ∨
    ∃ y r s x, w.1.vowed h = some (y, r) ∧ u.2.1.2 h = some (s, y, some x, some r)
variable (h) in
def Stores (V : Vault Λ) (t : Tables Λ U) (w' : Store Λ) (u : Ground Λ U) : Prop :=
  V = plainly V.store ∧ w' = Wire.Laying.bare h V.store ∧ Tied h t u ∧ Vowed h V.store t u ∧ h ∉ V.store.2 h
theorem Vowed.kept {w w' : Store Λ} {t t' : Tables Λ U} {u u'} (v : Vowed h w t u) (a : w'.1.vowed h = w.1.vowed h) (k : Kept h t u t' u') :
    Vowed h w' t' u' := by
  unfold Vowed at v ⊢
  rw [a, k.2.1]
  exact v.imp_left fun a => ⟨a.1, a.2.1, fun z hz => (k.2.2 z hz).trans (a.2.2 z hz)⟩
theorem plain_cp {C : Finset Party} (safe : h ∉ C) {x} (p : Plain h x) {w : Store Λ} (own : h ∉ w.2 h) {t : Tables Λ U} {u} (k : Tied h t u) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ r'.1.2 = Wire.Laying.bare h r.1.2.store ∧ Same h w r.1.2 ∧ Kept h t u r.2 r'.2)
      (lawWith (sheets U) (keeping N P o e C h x (plainly w)) t)
      (lawWith (reals U) ((fun r => (r.1, r.2.store)) <$> (keeping N P o e C h x (plainly (Wire.Laying.bare h w))).via down) u) := by
  obtain ⟨a₁, a₂, a₃⟩ := keeping_bare (T := T) (N := N) (F := F) (P := P) (o := o) (e := e) safe p own
  rw [← via_map, a₂, via_map, lawWith_map, ← PMF.map_id (lawWith (sheets U) ..)]
  exact Coupled.map (((code_cp a₁ k).left (lawWith_leaves a₃ t)).imp fun r r' a =>
    ⟨(congrArg Prod.fst a.1.1 :), congrArg (Wire.Laying.bare h ·.2.store) a.1.1.symm, a.2, a.1.2⟩)
theorem call_cp {C : Finset Party} (safe : h ∉ C) (x) {V : Vault Λ} {t : Tables Λ U} {w' u} (k : Stores h V t w' u)
    (fresh : vows h x = 1 → V.store.1.vowed h = none) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Stores h r.1.2 r.2 r'.1.2 r'.2 ∧ (vows h x = 0 → r.1.2.store.1.vowed h = V.store.1.vowed h))
      (lawWith (sheets U) (keeping N P o e C h x V) t) (lawWith (reals U) (laying h P o e C x w') u) := by
  obtain ⟨w, _, _, _⟩ := V
  obtain ⟨⟨⟩, rfl, tied, v, own⟩ := k
  dsimp only at v own fresh ⊢
  by_cases p : Plain h x
  · rw [laying_plain C p (Wire.Laying.bare h w) own]
    exact (plain_cp safe p own tied).imp fun r r' a => ⟨a.1, ⟨a.2.2.1.1, a.2.1, a.2.2.2.1, v.kept a.2.2.1.2.1 a.2.2.2, a.2.2.1.2.2⟩,
      fun _ => a.2.2.1.2.1⟩
  rcases x with z | x
  · exact (p trivial).elim
  cases x <;> try exact (p trivial).elim
  case reveal i =>
    obtain rfl : i = h := not_not.1 p
    rw [laying, if_neg (not_not.2 rfl), lawWith_map]
    rw [show vowing _ = call (R := Piece.Ans) (.inr (.inl (.reveal i 0))) from rfl, lawWith_call, reals_vow]
    rcases v with a | ⟨y, r, z, x, a⟩
    · simp only [Keygen.Links.Vows.host, a.2.1, PMF.pure_map]
      exact Coupled.pure ⟨by simp only [a.1]; rfl, ⟨rfl, rfl, tied, .inl a, own⟩, fun _ => rfl⟩
    · simp only [Keygen.Links.Vows.host, a.2, PMF.pure_map]
      exact Coupled.pure ⟨by simp only [a.1]; rfl, ⟨rfl, rfl, tied, .inr ⟨y, r, z, x, a⟩, own⟩, fun _ => rfl⟩
  case vow i d y =>
    obtain rfl : i = h := not_not.1 p
    have none := fresh (if_pos rfl)
    obtain ⟨-, un, cells0⟩ := v.resolve_right fun ⟨_, _, _, _, a⟩ => nomatch none.symm.trans a.1
    have q : keeping (T := T) (F := F) N P o e C i (.inr (.vow i d y)) (plainly w) = keeping N P o e C i (.inr (.pad i 31 d 0)) (plainly w) >>= fun a =>
        note (.read (.inr (.inr (.opening d.1 i d (shareBits (y + a.1).2.2.2))))) >>= fun b =>
        note (.read (.inl (Λ.sid d.1, i, b.2.2.1))) >>= fun g =>
        pure ((g.1, g.2 + shareBits (y + a.1).2.2.2), plainly ({ w.1 with
          vowed := update w.1.vowed i ((g.1, g.2 + shareBits (y + a.1).2.2.2), b.2.2.1) }, w.2)) := by
      rw [show keeping N P o e C i (.inr (.vow i d y)) (plainly w) = (plainly w).real N (relay T N F P) C (.inr (.vow i d y)) from rfl,
        keeping, if_neg (fun c => absurd c.2 (by decide)), real_eq, real_eq, keeper, keeper, Ring.answer, Ring.answer, none]
      simp only [via_bind, via_map, _root_.map_bind, bind_map_left, zero_add]
      rfl
    have still : Leaves (fun r => r.2 = plainly w) (keeping (T := T) (F := F) N P o e C i (.inr (.pad i 31 d 0)) (plainly w)) := by
      rw [keeping, real_eq, keeper, Ring.answer, via_map, via_map, via_map, Functor.map_map, Functor.map_map]
      exact Hop.leaves_map _ fun _ => rfl
    rw [q, laying, if_neg (not_not.2 rfl)]
    refine ((plain_cp safe (x := .inr (.pad i 31 d 0)) trivial own tied).left (lawWith_leaves still t)).seq ?_
    rintro ⟨⟨a, _⟩, t₁⟩ ⟨⟨_, _⟩, l, ⟨g, s⟩, c⟩ ⟨⟨rfl, rfl, -, k₁, same, off⟩, rfl⟩
    dsimp only at same off ⊢
    generalize shareBits _ = x'
    rw [lawWith_map]
    rw [show vowing _ = call (R := Piece.Ans) (.inr (.inl (.vow (Λ.sid d.1) i (some x')))) from rfl, lawWith_call, reals_vow]
    simp only [Keygen.Links.Vows.host, show s i = _ from (congrFun same i).trans un, PMF.map_bind, PMF.map_comp]
    have at3 : Own i (.inr (.opening d.1 i d x') : Secret Λ) := if_pos rfl
    rw [note, lawWith_call_seq, sheets_read, ro_none _ ((off _ at3).trans (cells0 _ at3)), ← unif_opening, PMF.map_comp, PMF.bind_map, PMF.bind_map]
    refine Cp.same (unif Coins) fun b => ?_
    simp only [comp_apply]
    rw [note, lawWith_call_seq]
    refine Cp.bind (hash_cp (g := g) (fun z => by dsimp only; exact (Wire.Guard.put_ne (f := t₁.1) Sum.inl_ne_inr).trans (k₁.hash z)) _) ?_
    rintro ⟨r, t₂⟩ ⟨_, g'⟩ ⟨rfl, a₁, a₂, a₃⟩
    refine Coupled.pure ⟨rfl, ⟨rfl, by simp only [Wire.Laying.bare, update_idem, comp_apply], ⟨a₁.trans k₁.low, a₂, fun z m => (a₃ z).trans
      ((Wire.Guard.put_ne (f := t₁.1) (by rintro ⟨⟩; exact m at3)).trans (k₁.reads z m))⟩,
      .inr ⟨_, _, Λ.sid d.1, x', update_self .., by simp only [comp_apply, update_self]⟩, own⟩, fun n => by simp [vows] at n⟩
/-- A program that asks for the commitment of h once at most. -/
theorem steps_cp {C : Finset Party} (safe : h ∉ C) {p : Steps Λ α} {n : ℕ} (hp : Weighs (vows h) p n) (one : n ≤ 1) {V : Vault Λ}
    {t : Tables Λ U} {w' u} (k : Stores h V t w' u) (fresh : n = 1 → V.store.1.vowed h = none) :
    Cp (fun r r' => r.1.1 = r'.1.1 ∧ Stores h r.1.2 r.2 r'.1.2 r'.2 ∧ (n = 0 → r.1.2.store.1.vowed h = V.store.1.vowed h))
      (lawWith (sheets U) (p.serve (keeping N P o e C h) V) t) (lawWith (reals U) (p.serve (laying h P o e C) w') u) := by
  induction p generalizing n V t w' u with
  | ret a => exact Coupled.pure ⟨rfl, k, fun _ => rfl⟩
  | draw l f ih => exact Keygen.Whole.Mirror.bind_same l fun a m => ih a (hp a m) one k fresh
  | ask x f ih =>
    rw [Prog.ask_eq, serve_seq, serve_seq, serve_call, serve_call]
    have le := hp.1
    refine (call_cp safe x k fun e => fresh (by omega)).seq fun r r' e => ?_
    rw [← e.1]
    exact (ih r.1.1 (hp.2 _) (by omega) e.2.1 fun a => (e.2.2 (by omega)).trans (fresh (by omega))).imp fun _ _ b =>
      ⟨b.1, b.2.1, fun z => (b.2.2 (by omega)).trans (e.2.2 (by omega))⟩
end Graupel.Adaptive.Keygen.RoundsBack.Guard.Laying
