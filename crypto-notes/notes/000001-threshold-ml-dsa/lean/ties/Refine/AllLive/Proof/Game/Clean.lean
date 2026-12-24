import Refine.AllLive.Proof.Base
import Refine.AllLive.Statement.Game
import Common.Hops.Proof.LawVia
/-! # A step of the model draws nothing, and reads the tables at points that fit their byte form -/
noncomputable section
namespace AllLive.Tie
open Classical Common
open AllLive

/-- The program draws nothing, calls points of E alone, and returns a value that meets P, on all answers. -/
def Clean {Z α : Type} {V : Z → Type} (E : Z → Prop) : Prog Z V α → (α → Prop) → Prop
  | .ret a, P => P a
  | .draw .., _ => False
  | .ask z k, P => E z ∧ ∀ v, Clean E (k v) P
section
variable {Z α β : Type} {V : Z → Type} {E : Z → Prop} {p : Prog Z V α} {P P' : α → Prop} {Q : β → Prop}
theorem Clean.law {f g : (z : Z) → V z} (h : ∀ z, E z → f z = g z) (hp : Clean E p P) :
    fixed g p = PMF.pure (value f p) ∧ P (value f p) := by
  induction p with
  | ret a => exact ⟨rfl, hp⟩
  | draw l k ih => exact hp.elim
  | ask z k ih => show fixed g (k (g z)) = _ ∧ _; rw [← h z hp.1]; exact ih _ (hp.2 _)
theorem Clean.bind {k : α → Prog Z V β} (hp : Clean E p P) (hk : ∀ a, P a → Clean E (k a) Q) : Clean E (p >>= k) Q := by
  induction p with
  | ret a => exact hk a hp
  | draw l c ih => exact hp.elim
  | ask z c ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Clean.map {f : α → β} (hp : Clean E p P) (hf : ∀ a, P a → Q (f a)) : Clean E (f <$> p) Q := hp.bind hf
theorem Clean.mono (hp : Clean E p P) (h : ∀ a, P a → P' a) : Clean E p P' := by
  induction p with
  | ret a => exact h a hp
  | draw l c ih => exact hp.elim
  | ask z c ih => exact ⟨hp.1, fun v => ih v (hp.2 v)⟩
theorem Clean.top (hp : Clean E p P) : Clean E p fun _ => True := hp.mono fun _ _ => trivial
theorem clean_pure {a : α} (h : P a) : Clean E (pure a : Prog Z V α) P := h
theorem clean_ite {c : Prop} [Decidable c] {p' : Prog Z V α} (h : Clean E p P) (h' : Clean E p' P) :
    Clean E (if c then p else p') P := by split <;> assumption
theorem clean_each : ∀ {n : ℕ} {f : Fin n → Prog Z V α}, (∀ i, Clean E (f i) P) → Clean E (Common.each n f) fun v => ∀ i, P (v i)
  | 0, _, _ => fun i => i.elim0
  | _ + 1, _, h => (h 0).bind fun _ ha => (clean_each fun i => h i.succ).bind fun _ hv => Fin.cases ha hv
theorem each_top {n : ℕ} (f : Fin n → Prog Z V α) (h : ∀ i, Clean E (f i) fun _ => True) : Clean E (Common.each n f) fun _ => True :=
  (clean_each h).top
end

variable {r : Row} {φ : Fns}
/-- The steps are clean at the points that fit their byte form. -/
abbrev Tidy {α : Type} (p : Code r φ.kem α) (P : α → Prop) : Prop := Clean (Encodable (r := r) (φ := φ)) p P
theorem tidy_H (x : Point r φ.kem) (h : Encodable (r := r) (φ := φ) (.inr x)) : Tidy (H x) fun _ => True := ⟨h, fun _ => trivial⟩
theorem tidy_fips (y : Bytes) : Tidy (fips y : Code r φ.kem Out) fun _ => True := ⟨trivial, fun _ => trivial⟩
theorem length_take {m : ℕ} (h : m ≤ 256) (o : Out) : (take m o).length = m := by
  rw [take, List.length_take, List.length_ofFn]; omega

theorem tidy_drawPiece (s : Dig) (i : r.Party) (n : Fin 32) : Tidy (drawPiece (dealt φ r s) i n) fun _ => True := by
  unfold drawPiece
  split
  · next e => exact (tidy_H (.deal s (.bytes i n)) e).map fun _ _ => trivial
  · next e => exact (tidy_H (.deal s (.seed i n)) e).bind fun _ _ => (tidy_H (.expandS _) trivial).map fun _ _ => trivial
theorem tidy_firstPiece (s : Dig) (i : r.Party) : ∀ l, Tidy (firstPiece (dealt φ r s) i l) fun _ => True
  | [] => trivial
  | n :: l => (tidy_drawPiece s i n).bind fun _ _ => clean_ite trivial (tidy_firstPiece s i l)
theorem fits_low (rho : Rho) (t : Vec 6 Fq) : Fits ⟨rho, high t, low t⟩ := fun i => by
  simp only [low_form, modpm]; split_ifs <;> omega
theorem tidy_deal (s : Dig) (ek : r.Party → Rime.B 1568) :
    Tidy (deal (dealt φ r s) (encapsulate (dealt φ r s) ek) ek) fun o => ∀ d ∈ o, Fits d.record.toHead := by
  refine clean_ite ((tidy_H (.deal s .rho) trivial).bind fun rho _ =>
    (each_top _ fun i => tidy_firstPiece s i _).bind fun x _ => clean_ite ?_ (fun _ h => nomatch h)) fun _ h => nomatch h
  refine (each_top _ fun i => each_top _ fun j => tidy_H (.deal s (.key (min i j) (max i j))) trivial).bind fun keys _ =>
    (tidy_H (.expandA rho) trivial).bind fun A _ => Clean.bind (each_top _ fun i => ?_) fun parcels _ =>
    Clean.bind (each_top _ fun i => tidy_H (.parcel (parcels i)) trivial) fun _ _ => clean_pure ?_
  · exact ((tidy_H (.deal s (.coins i)) trivial).map (Q := fun _ => True) fun _ _ => trivial).bind fun c _ =>
      (tidy_H (.parcelPad _) trivial).bind fun _ _ => (tidy_H (.parcelTag _ _ _ _) (fits_low _ _)).bind fun _ _ => trivial
  · intro d h; cases h; exact fits_low _ _
theorem tidy_load {rec : Record r} (h : Fits rec.toHead) (i : r.Party) (dk : Dig) (p : Parcel r φ.kem) :
    Tidy (load rec i dk p) fun o => ∀ a ∈ o, a.i = i :=
  (tidy_H (.parcel p) trivial).bind fun _ _ => clean_ite ((tidy_H (.parcelTag _ _ _ _) h).bind fun _ _ =>
    clean_ite ((tidy_H (.parcelPad _) trivial).bind fun _ _ => clean_ite
      (Clean.map (P := fun _ => True) ((tidy_H (.group rec) h).bind fun _ _ => (tidy_H (.expandA _) trivial).bind fun _ _ => trivial)
        fun _ _ _ e => by cases e; rfl) fun _ e => nomatch e) fun _ e => nomatch e) fun _ e => nomatch e
theorem tidy_commit (a : Signer r) (fresh : Seed) : Tidy (commit a fresh : Code r φ.kem _) fun _ => True := by
  unfold commit
  refine (tidy_H (.token _ _ _ _) trivial).bind fun tk _ => (tidy_H (.seed tk) trivial).bind fun sd _ =>
    (tidy_H (.commit _ _ sd) trivial).bind fun _ _ => ?_
  refine (each_top _ fun k => (tidy_H (.nonce tk k) trivial).map fun _ _ => trivial).bind fun _ _ => ?_
  exact Clean.bind (each_top _ fun k => tidy_H (.commitPad a.g.gid a.i sd k) trivial) fun _ _ => clean_pure trivial
theorem tidy_digest (k : PK) (M : Bytes) : Tidy (digest (M := Code r φ.kem) fips k M) fun mu => mu.length = 64 :=
  (tidy_fips _).bind fun _ _ => (tidy_fips _).bind fun _ _ => length_take (by omega) _
theorem tidy_reveal (a : Signer r) (c : Committed r) (ctx msg : Bytes) (cms sum) :
    Tidy (reveal a c ctx msg cms sum : Code r φ.kem _) fun _ => True :=
  clean_ite ((tidy_digest _ _).bind fun _ h => (tidy_H (.session ..) h).bind fun _ _ => trivial) trivial
theorem tidy_steer (A t mu w) : Tidy (r.steer (fips : Bytes → Code r φ.kem Out) A t mu w) fun o => ∀ p ∈ o, p.ctilde.length = 48 :=
  (clean_each (P := fun c : Bytes => c.length = 48) fun _ => (tidy_fips _).map fun _ _ => length_take (by omega) _).bind fun _ h =>
    (each_top _ fun _ => (tidy_fips _).map fun _ _ => trivial).bind fun _ _ p e => by
      obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 e
      exact h j
theorem tidy_flag (a : Signer r) (c : Committed r) (e : Session r) (sds) : Tidy (flag a c e sds : Code r φ.kem _) fun _ => True := by
  unfold flag
  refine Clean.bind (each_top _ fun j => tidy_H (.commit a.g.gid j (sds j)) trivial) fun _ _ => clean_ite ?_ (clean_pure trivial)
  refine Clean.bind (each_top _ fun j => each_top _ fun k => tidy_H (.commitPad a.g.gid j (sds j) k) trivial) fun _ _ => ?_
  refine (clean_each fun _ => tidy_steer _ _ _ _).bind fun picks h => ?_
  refine (tidy_H (.label e.ssid fun k => (picks k).map (·.ctilde)) fun k x hx => ?_).bind fun lb _ => ?_
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h k p hp
  refine (each_top _ fun n => (tidy_H (.scorePad c.tk lb n) trivial).map fun _ _ => trivial).bind fun _ _ => ?_
  exact (tidy_H (.coin c.tk lb) trivial).bind fun _ _ => clean_pure trivial
theorem tidy_masks (a : Signer r) (lb : Dig) (k : Fin r.K) : Tidy (masks a lb k : Code r φ.kem _) fun _ => True :=
  (each_top _ fun j => clean_ite (clean_pure trivial)
    ((tidy_H (.mask (a.keys j) lb k) trivial).map fun _ _ => trivial)).bind fun _ _ => clean_pure trivial
theorem tidy_respond (a : Signer r) (f : Flagged r) (want) : Tidy (respond a f want : Code r φ.kem _) fun _ => True := by
  refine clean_ite ((each_top _ fun k => ?_).map fun _ _ => trivial) trivial
  split
  · exact clean_ite ((tidy_masks a _ k).map fun _ _ => trivial) trivial
  · trivial
end AllLive.Tie
