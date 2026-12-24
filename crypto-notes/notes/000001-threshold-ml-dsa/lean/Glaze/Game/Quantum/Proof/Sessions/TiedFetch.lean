import Glaze.Game.Quantum.Proof.Sessions.TiedSeq
/-! # The translator reads the commitment and the pads of a seed -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
open Sess (update_off update_on Widens)
variable {F : Ctx Γ} {md : Made Γ} {st : Stand Γ} {tw tw' : Twins Γ} {N : Notes Γ} {led : Party Γ.ρ → Ledger Γ} {u : LSt Γ} {v v' : RSt Γ}

/-- An invariant of a fold over a list with no repeats may read the set of the passes that are done. -/
theorem fold_inv {Q σ ι γ : Type} [DecidableEq ι] {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} (f : γ → ι → Prog Q R γ) (I : Finset ι → γ → σ → Prop)
    (step : ∀ m J c s, m ∉ J → I J c s → ∀ r ∈ (lawWith h (f c m) s).support, I (insert m J) r.1 r.2) (l : List ι) (hl : l.Nodup)
    {J c s} (hJ : ∀ m ∈ l, m ∉ J) (hs : I J c s) : ∀ r ∈ (lawWith h (l.foldlM f c) s).support, I (J ∪ l.toFinset) r.1 r.2 := by
  induction l generalizing J c s with
  | nil => intro r hr; rw [mem_lawWith_pure.1 hr]; simpa using hs
  | cons m l ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    have := ih (List.nodup_cons.1 hl).2 (J := insert m J) (fun x hx => by
      rw [mem_insert]; rintro (rfl | h); exacts [(List.nodup_cons.1 hl).1 hx, hJ x (by simp [hx]) h]) (step m J c s (hJ m (by simp)) hs y hy) r hr
    convert this using 1; ext x; simp
/-- The point lies under the seed. -/
def Beneath (a : Site Γ) (sd : B32) (z : Ora Γ) : Prop := z = .padCommit a.1 a.2.2 a.2.1 sd ∨ ∃ n, z = .cellPad a.1 a.2.2 a.2.1 sd n
/-- The right side after reads under one seed. -/
structure Read (a : Site Γ) (sd : B32) (v v' : RSt Γ) : Prop where
  real : v'.1.1 = v.1.1
  cm : v'.1.2.cm = v.1.2.cm
  view : v'.1.2.view = v.1.2.view
  table : Widens (V := Ora.Ans) (Beneath a sd) v.2 v'.2
  seen : ∀ z, v'.1.2.seen z = v.1.2.seen z ∨ Beneath a sd z ∧ v'.1.2.seen z = v'.2 z ∧ v'.2 z ≠ none
theorem asked_on {z r} : (asked F v z r).1.2.seen z = some r.1 := by
  simp only [Sess.Watch.asked, update_self]
theorem asked_off {z y r} (c : y ≠ z) : (asked F v z r).1.2.seen y = v.1.2.seen y := update_of_ne c ..
theorem Read.ask {a sd v₀ z} (h : Read a sd v₀ v) (hz : Beneath a sd z) {r} (hr : r ∈ (ro Ora.law z v.2).support) :
    Read a sd v₀ (asked F v z r) := by
  obtain ⟨W, e⟩ := Sess.widens_ro _ hr
  refine ⟨h.real, h.cm, h.view, h.table.trans (W.mono fun _ k => k ▸ hz), fun y => ?_⟩
  by_cases c : y = z
  · subst c; exact .inr ⟨hz, asked_on.trans e.symm, e.trans_ne (Option.some_ne_none _)⟩
  · exact (h.seen y).imp (asked_off c).trans fun k => ⟨k.1, ((asked_off c).trans k.2.1).trans (W.off c).symm, (W.off c).trans_ne k.2.2⟩
theorem mem_fetch (id b l sd) (v : RSt Γ) : ∀ r ∈ (lawWith (side F) (fetch id b l sd) v).support, r.2.1.2.stop ≠ none ∨
    r.1.1 = sd ∧ Read (id, b, l) sd v r.2 ∧ Has r.2.2 (id, b, l) r.1 ∧ r.2.1.2.seen (.padCommit id l b sd) = some r.1.2.1 ∧
    ¬ Sess.Secret F.U v.1.1 v.1.2.cm v.1.2.view (.padCommit id l b sd) ∧
    (v.1.2.seen (.padCommit id l b sd) = none → ¬ Sess.Meets v.1.2.seen v.1.2.cm v.1.2.view id l b r.1.2.1) := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, hx', rfl⟩ := (PMF.mem_support_map_iff ..).1 (side_theirs F _ v ▸ hx)
  rw [mem_lawWith_pure.1 hr]
  refine or_iff_not_imp_left.2 fun calm => ?_
  have c := asked_calm fun k => calm (lawWith_inv (Inv := fun v : RSt Γ => v.1.2.stop ≠ none) (stop_side F) _ k y hy)
  have R0 : Read (id, b, l) sd v v := ⟨rfl, rfl, rfl, .refl _ _, fun _ => .inl rfl⟩
  have := Sess.each_inv _ (fun D (w : RSt Γ) => Read (id, b, l) sd v w ∧ w.2 (.padCommit id l b sd) = some x.1 ∧
    w.1.2.seen (.padCommit id l b sd) = some x.1 ∧ ∀ n p, D n = some p → w.2 (.cellPad id l b sd n) = some p) (fun m D w _ k q hq => ?_)
    ⟨R0.ask (.inl rfl) hx', (Sess.widens_ro _ hx').2, asked_on, nofun⟩ y hy
  · exact ⟨rfl, this.1, ⟨this.2.1, fun n => this.2.2.2 n _ rfl⟩, this.2.2.1, c.2.1, c.2.2⟩
  obtain ⟨q, hq', rfl⟩ := (PMF.mem_support_map_iff ..).1 (side_theirs F _ w ▸ hq)
  obtain ⟨W, e⟩ := Sess.widens_ro _ hq'
  refine ⟨k.1.ask (.inr ⟨m, rfl⟩) hq', (W.off (z := .padCommit id l b sd) nofun).trans k.2.1,
    (asked_off (z := .cellPad id l b sd m) (y := .padCommit id l b sd) nofun).trans k.2.2.1, fun n p hp => ?_⟩
  by_cases c : n = m
  · subst c; rw [update_self] at hp; cases hp; exact e
  · exact (W.off fun k => c (by cases k; rfl)).trans (k.2.2.2 n p (by rwa [update_of_ne c] at hp))
/-- A seed whose points the table holds is read with no change but in the watch. -/
theorem fetch_again {id b l y} (h : Has v.2 (id, b, l) y) (H : Good F N led u v) :
    ∀ r ∈ (lawWith (side F) (fetch id b l y.1) v).support, r.1 = y ∧ r.2.2 = v.2 ∧ (r.2.1.2.stop ≠ none ∨ Good F N led u r.2) := by
  have one {z a} {w : RSt Γ} (e : v.2 z = some a) (k : w.2 = v.2 ∧ (w.1.2.stop ≠ none ∨ Good F N led u w)) :
      ∀ q ∈ (lawWith (side F) (theirs z) w).support, q.1 = a ∧ q.2.2 = v.2 ∧ (q.2.1.2.stop ≠ none ∨ Good F N led u q.2) := fun q hq => by
    have e' : w.2 z = some a := k.1 ▸ e
    refine ⟨?_, ?_, k.2.elim (fun s => .inl (lawWith_inv (Inv := fun v : RSt Γ => v.1.2.stop ≠ none) (stop_side F) _ s q hq)) fun G => ?_⟩ <;>
      rw [side_theirs_some F e'] at hq <;> rw [(PMF.mem_support_pure_iff ..).1 hq]
    exacts [k.1, G.reread e']
  intro r hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨w, hw, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 hr]
  obtain ⟨e, k⟩ := one h.1 ⟨rfl, .inr H⟩ x hx
  have := Sess.each_inv _ (fun D (w : RSt Γ) => (w.2 = v.2 ∧ (w.1.2.stop ≠ none ∨ Good F N led u w)) ∧ ∀ n p, D n = some p → p = y.2.2 n)
    (fun m D w _ k q hq => ⟨(one (h.2 m) k.1 q hq).2, fun n p hp => ?_⟩) ⟨k, nofun⟩ w hw
  · exact ⟨Prod.ext rfl (Prod.ext e (funext fun n => this.2 n _ rfl)), this.1⟩
  by_cases c : n = m
  · subst c; rw [update_self] at hp; cases hp; exact (one (h.2 n) k.1 q hq).1
  · exact k.2 n p (by rwa [update_of_ne c] at hp)

/-! ## Frames -/
theorem Contents.read {spare looked a sd} (C : Contents F md st tw spare looked v.1.2.seen) (R : Read a sd v v') :
    Contents F md st tw spare looked v'.1.2.seen := by
  have e (id tag b mu cms sums) : v'.1.2.seen (.content id tag b mu cms sums) = v.1.2.seen (.content id tag b mu cms sums) :=
    (R.seen _).resolve_right fun k => k.1.elim nofun nofun
  refine ⟨fun id b i ct ct' k => ?_, C.value, C.left, fun _ _ _ _ _ _ _ _ _ _ _ _ _ k k' => C.right _ _ _ _ _ _ _ _ _ _ _ _ _
    ((e ..).symm.trans k) ((e ..).symm.trans k'), (e ..).trans C.spare⟩
  obtain ⟨tag, mu, cms, sums, h1, h2, h3, h4⟩ := C.twin id b i ct ct' k
  exact ⟨tag, mu, cms, sums, h1, h2, (e ..).trans h3, h4⟩
theorem Masks.read {mk a sd} (M : Masks F tw mk v.2) (R : Read a sd v v') : Masks F tw mk v'.2 :=
  M.widen (R.table.mono fun _ k _ _ _ _ _ _ _ e => by subst e; exact k.elim nofun nofun)
variable {op sl sh listed listed' seed cm view sn T}
theorem Seeds.relist (S : Seeds F md op st tw sl sh listed seed cm view sn T) (h : listed ⊆ listed') (h' : ∀ a, tw a ≠ none → tw' a ≠ none) :
    Seeds F md op st tw' sl sh listed' seed cm view sn T :=
  { S with stand := fun a c x e =>
      let k := S.stand a c x e; ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, fun s => h (k.2.2.2.2.1 s), k.2.2.2.2.2.imp fun _ j => ⟨j.1, h' _ j.2⟩⟩ }
/-- A sealed seed is shown. -/
theorem Seeds.shows (S : Seeds F md op st tw sl sh listed seed cm view sn T) {a y} (h : sl a = some y) (w) :
    Seeds F md (update op a (some y)) st tw sl (insert a sh) listed seed cm (update view a (some w)) sn T :=
  { S with
    opened := fun a' => by
      by_cases c : a' = a
      · subst c; simp [h]
      · simp [c, S.opened]
    shown := fun a' => by
      by_cases c : a' = a
      · subst c; simp [h]
      · simpa [c] using S.shown a' }
/-- A new stand-in. -/
theorem Seeds.stands (S : Seeds F md op st tw sl sh listed seed v.1.2.cm v.1.2.view v.1.2.seen v.2) {a c x} (R : Read a x.1 v v')
    (has : Has v'.2 a x) (seen : v'.1.2.seen (.padCommit a.1 a.2.2 a.2.1 x.1) = some x.2.1) (free : st (a, c) = none)
    (new : ¬ Sess.Meets v.1.2.seen v.1.2.cm v.1.2.view a.1 a.2.2 a.2.1 x.2.1) (other : md a ≠ some c) (list : sl a = none → (a, c) ∈ listed)
    (name : ∃ i : Party Γ.ρ, x.1 0 = .ofNat _ i ∧ tw (a.1, a.2.1, i) ≠ none) :
    Seeds F md op (update st (a, c) (some x)) tw sl sh listed seed v'.1.2.cm v'.1.2.view v'.1.2.seen v'.2 := by
  have old {a' c' x'} (e : update st (a, c) (some x) (a', c') = some x') : (a', c') = (a, c) ∧ x' = x ∨ st (a', c') = some x' := by
    by_cases k : (a', c') = (a, c)
    · rw [k, update_self] at e; exact .inl ⟨k, (Option.some.inj e).symm⟩
    · exact .inr ((update_of_ne k ..).symm.trans e)
  have keep {z w} (e : v.1.2.seen z = some w) : v'.1.2.seen z = some w := (R.seen z).elim (·.trans e) fun k =>
    k.2.1.trans ((R.table.keep (by simp [S.seen z w e])).trans (S.seen z w e))
  have far {c' x'} (e : st (a, c') = some x') : x.2.1 ≠ x'.2.1 := fun k => new (.inl ⟨_, k ▸ (S.stand a c' x' e).2.1⟩)
  refine ⟨S.made, R.cm.trans S.watch, S.opened, R.view ▸ S.shown, fun a y e => ⟨(S.sealed a y e).1, (S.sealed a y e).2.1,
    (S.sealed a y e).2.2.widen R.table⟩, fun z w e => ?_, fun a' sd h => ?_, fun a' c' x' e => ?_, fun a' c₁ x₁ c₂ x₂ e₁ e₂ e => ?_⟩
  · rcases R.seen z with k | k
    · exact (R.table.keep (by simp [S.seen z w (k ▸ e)])).trans (S.seen z w (k ▸ e))
    · exact k.2.1.symm.trans e
  · by_cases k : a' = a ∧ sd = x.1
    · exact .inl ⟨c, x, k.1 ▸ update_on, k.2.symm⟩
    have far {z} (hz : Beneath a' sd z) : v'.2 z = v.2 z := R.table.off fun j => k (by
      obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := a'
      rcases hz with rfl | ⟨_, rfl⟩ <;> rcases j with j | ⟨_, j⟩ <;> cases j <;> exact ⟨rfl, rfl⟩)
    refine (S.table a' sd (h.imp (fun j e => j ((far (.inl rfl)).trans e)) (.imp fun n j e => j ((far (.inr ⟨n, rfl⟩)).trans e)))).imp_left ?_
    rintro ⟨c', x', e, e'⟩
    exact ⟨c', x', (update_off fun j => by rw [j, free] at e; cases e).trans e, e'⟩
  · rcases old e with ⟨k, rfl⟩ | e
    · cases k; exact ⟨has, seen, other, fun j => new (.inr (.inl (S.watch ▸ j))), list, name⟩
    · exact ⟨(S.stand a' c' x' e).1.widen R.table, keep (S.stand a' c' x' e).2.1, (S.stand a' c' x' e).2.2⟩
  · rcases old e₁ with ⟨k, j⟩ | f₁ <;> rcases old e₂ with ⟨k', j'⟩ | f₂
    · exact (Prod.mk.inj (k.trans k'.symm)).2
    · cases k; exact absurd (j ▸ e) (far f₂)
    · cases k'; exact absurd (j' ▸ e.symm) (far f₁)
    · exact S.apart a' c₁ x₁ c₂ x₂ f₁ f₂ e

end Glaze.Game.Quantum.Sessions.Pairing
