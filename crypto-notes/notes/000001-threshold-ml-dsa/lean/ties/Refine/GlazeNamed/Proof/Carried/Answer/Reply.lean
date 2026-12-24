import Refine.GlazeNamed.Proof.Carried.Tree
import Refine.GlazeNamed.Proof.Carried.Plain
import Refine.Glaze.Proof.Honest.Reply
import Refine.GlazeNamed.Proof.Game.Answer
import Refine.GlazeNamed.Proof.Game.Across
import Refine.GlazeNamed.Proof.Lists
/-! # One reply to Prove, in the text and in the game -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
namespace Answer
variable {Y : Setup} {α : Type}

/-! ## Bytes -/
theorem exists_leaf (l : List F) (h : l.length = 1035) : ∃ x, leafList x = l := by
  have nd : Argument.leafPlaces.Nodup := Argument.places_nodup.of_append_left
  refine ⟨fun c => l.getD (Argument.leafPlaces.idxOf (c.1.1.val, c.1.2.val)) 0, List.ext_getElem (by
    rw [leafList, Argument.listed, List.length_map, Argument.lengths.1, h]) fun n h1 h2 => ?_⟩
  have hn : n < Argument.leafPlaces.length := by rw [Argument.lengths.1]; omega
  have ins := List.getElem_mem hn
  generalize hp : Argument.leafPlaces[n] = pl at ins
  rw [Argument.leaf_eq, Argument.mem_places] at ins
  subst hp
  obtain ⟨c, hc⟩ : ∃ c : Spot, Argument.leafPlaces[n] = (c.1.val, c.2.val) := ⟨(⟨_, ins.1⟩, ⟨_, ins.2.1⟩), rfl⟩
  have hl : IsLeaf c := (Argument.mem_leaf c).1 (hc ▸ List.getElem_mem hn)
  simp only [leafList, Argument.listed, List.getElem_map, hc, Argument.spot_of, dif_pos hl]
  rw [← hc, nd.idxOf_getElem, List.getD_eq_getElem _ _ h2]
theorem leaf_length (x) : (leafList x).length = 1035 := by rw [leafList, Argument.listed, List.length_map, Argument.lengths.1]
theorem exists_digs {n : ℕ} : ∀ (l : List Bytes), (∀ b ∈ l, b.length = n) → ∃ x : List (Fin n → Fin 256), x.map str = l
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨x, rfl⟩ := exists_str (h a (by simp))
    obtain ⟨y, rfl⟩ := exists_digs l fun b hb => h b (by simp [hb])
    exact ⟨x :: y, rfl⟩
theorem view_inj {ct ct' : Dig} {k k' : ℕ} {o o' : Score} (hk : k < 2 ^ 16) (hk' : k' < 2 ^ 16)
    (e : Pool.view (str ct) k (field o) = Pool.view (str ct') k' (field o')) : ct = ct' ∧ k = k' ∧ o = o' := by
  obtain ⟨e, e3⟩ := List.append_inj' e (by simp [Honest.putF_len])
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp [two])
  have a := congrArg number e2
  rw [two, two, number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at a
  have b := (Honest.all_elements (x := [field o]) rfl).symm.trans (e3 ▸ Honest.all_elements (x := [field o']) rfl)
  exact ⟨str_inj.1 e1, a, field.injective (by simpa using b)⟩

abbrev Heard (Y : Setup) := ((Dig × ℕ × Score) × Glaze.Game.Four) × Opening
def readAs (x : Heard Y) (π : Bytes) : Pool.Proved :=
  ⟨four x.1.2, leafList x.2.leaf, str x.2.salt, x.2.path.reverse.map str, str x.2.block, x.2.blockPath.reverse.map str, π⟩
theorem read_of {Γ : Setting} (hs : Γ.salt = 24) (x : Heard Y) {d π} (h1 : x.2.path.length = d) (h2 : x.2.blockPath.length = d)
    (h3 : π.length < 2 ^ 32) : let raw := viewBytes x.1 ++ openingBytes x.2 π
    (Pool.readProved Γ d).all raw = .ok (readAs x π) ∧ raw.take 72 = Pool.view (str x.1.1.1) x.1.1.2.1 (field x.1.1.2.2) := by
  have v : (Pool.view (str x.1.1.1) x.1.1.2.1 (field x.1.1.2.2)).length = 72 := Honest.view_length (by simp)
  refine ⟨Parse.all_ok.2 ?_, by simp only [viewBytes, List.append_assoc]; exact List.take_left' v⟩
  simp only [viewBytes, openingBytes, List.append_assoc, Pool.readProved, hs, Parse.bind_some, Parse.pure_some]
  refine ⟨_, _, Honest.take_app v, _, _, Honest.elements_app (by simp), _, _, Honest.elements_app (leaf_length _), _, _,
    Honest.take_app (by simp), _, _, Honest.many_app (by simpa using h1) (by simp), _, _, Honest.take_app (by simp), _, _,
    Honest.many_app (by simpa using h2) (by simp), π, [], by simpa using Honest.string_app (s := []) h3, ?_, rfl⟩
  rw [Honest.four_ofFn]; rfl
theorem of_read {Γ : Setting} (hs : Γ.salt = 24) {d raw r} (h : (Pool.readProved Γ d).all raw = .ok r) (v : Dig × ℕ × Score)
    (hv : raw.take 72 = Pool.view (str v.1) v.2.1 (field v.2.2)) (pf : Proof) : ∃ x : Heard Y, x.1.1 = v ∧ x.2.path.length = d ∧
      x.2.blockPath.length = d ∧ x.2.proof = pf ∧ r.proof.length < 2 ^ 32 ∧ raw = viewBytes x.1 ++ openingBytes x.2 r.proof := by
  rw [Parse.all_ok, Pool.readProved] at h
  simp only [Parse.bind_some, Parse.pure_some, hs] at h
  obtain ⟨a, _, a1, es, _, a2, vs, _, a3, sa, _, a4, pa, _, a5, bl, _, a6, bp, _, a7, π, _, a8, rfl, rfl⟩ := h
  obtain ⟨ℓ, hℓ⟩ := exists_four (Glaze.four es)
  obtain ⟨lf, rfl⟩ := exists_leaf vs (Parse.elements_shape a3)
  obtain ⟨sa, rfl⟩ := exists_str (Parse.take_le a4).1
  obtain ⟨bl, rfl⟩ := exists_str (Parse.take_le a6).1
  obtain ⟨pa', e5⟩ := exists_digs pa (Parse.many_shape a5).2.1
  obtain ⟨bp', e7⟩ := exists_digs bp (Parse.many_shape a7).2.1
  have l8 : π.length < 2 ^ 32 := by
    obtain ⟨n, _, b1, b2⟩ := Parse.bind_some.1 a8
    rw [(Parse.take_le b2).1]; exact Parse.num_lt b1
  refine ⟨((v, ℓ), ⟨lf, sa, pa'.reverse, bl, bp'.reverse, pf⟩), rfl, by simpa [← e5] using (Parse.many_shape a5).1,
    by simpa [← e7] using (Parse.many_shape a7).1, rfl, l8, ?_⟩
  simp only [viewBytes, openingBytes, List.reverse_reverse, e5, e7, hℓ, ← hv, (Parse.take_some.1 a1).2.1,
    show List.ofFn (Glaze.four es) = es.take 4 from ofFn_get es 4 (Parse.elements_shape a2).ge,
    List.take_of_length_le (Parse.elements_shape a2).le, List.append_assoc]
  rw [Parse.take_eq a1, Parse.elements_eq a2, Parse.elements_eq a3, Parse.take_eq a4, Parse.many_eq a5, Parse.take_eq a6, Parse.many_eq a7,
    Parse.string_eq a8]
  simp

/-! ## The check of an opening -/
theorem det {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : Prog Z V α) (h : Common.NoDraw p) : ∃ a, fixed g p = .pure a := by
  induction p with
  | ret a => exact ⟨a, rfl⟩
  | draw p k ih => exact h.elim
  | ask x k ih => exact ih _ (h _)
theorem pure_true {P : Prop} : (PMF.pure P = PMF.pure True) ↔ P :=
  ⟨fun e => by simpa using (PMF.mem_support_pure_iff True P).1 (e ▸ (PMF.mem_support_pure_iff P P).2 rfl), fun h => by rw [eq_true h]⟩
theorem noDraw_climb {δ : Type} (node : δ → δ → Code₃ Y.G δ) (hn : ∀ a b, Common.NoDraw (node a b)) :
    ∀ d p x s, Common.NoDraw (HashTree.climb node d p x s)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, [] => trivial
  | d + 1, _, x, y :: s => noDraw_bind (noDraw_climb node hn d _ x s) fun
    | none => trivial
    | some z => noDraw_bind (by split <;> exact hn _ _) fun _ => trivial
theorem noDraw_ora (z : Ora₃ Y.G) : Common.NoDraw (ora₃ z) := fun _ => trivial
theorem noDraw_proof (π : Proof) (b : Name Y.G) (s d x) : Common.NoDraw (π.check b s d x) := by
  unfold Proof.check
  refine noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun _ =>
    noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_ora _) fun w => noDraw_bind (noDraw_each _ _ fun p => ?_) fun _ => trivial
  cases (if p ∈ w.2 then π.shown p else none)
  · trivial
  · exact noDraw_bind (noDraw_ora _) fun _ => noDraw_climb _ (fun l r => noDraw_ora (.node l r)) _ _ _ _
theorem noDraw_check (o : Opening) (r : Root Y.G) (B s) : Common.NoDraw (o.check r B s) := by
  unfold Opening.check
  exact noDraw_bind (noDraw_ora _) fun _ => noDraw_bind (noDraw_climb _ (fun l r => noDraw_ora (.tree l r)) _ _ _ _) fun _ =>
    noDraw_bind (noDraw_climb _ (fun l r => noDraw_ora (.tree l r)) _ _ _ _) fun _ => noDraw_bind (noDraw_proof _ _ _ _ _) fun _ => trivial
def Checks (g : Y.Tables) (o : Opening) (r : Root Y.G) (B : Glaze.Game.Shape) (s : Shown) : Prop := fixed (argued g) (o.check r B s) = .pure True
theorem checks_iff (g : Y.Tables) {H : Hash} (hT : ∀ l r, str (argued g (.tree l r)) = node H (str l) (str r)) (o : Opening) (r : Root Y.G)
    {B} (s : Shown) (h1 : o.path.length = Glaze.Game.depth B) (h2 : o.blockPath.length = Glaze.Game.depth B) :
    let b : Name Y.G := (r.1, r.2.1, s.1 / B.K)
    Checks g o r B s ↔ s.1 < B.size ∧
      Leads H (str r.2.2) (str (widen (argued g (.entries b (s.1 % B.K) o.leaf o.salt)))) (B.blocks + s.1) (o.path.reverse.map str) ∧
      Leads H (str r.2.2) (str o.block) b.2.2 (o.blockPath.reverse.map str) ∧
      fixed (argued g) (o.proof.check b s (narrow o.block) o.leaf) = .pure True := by
  intro b
  obtain ⟨x, e1, l1⟩ := leads_climb (argued g) hT o.path (B.blocks + s.1) (widen (argued g (.entries b (s.1 % B.K) o.leaf o.salt))) r.2.2
  obtain ⟨y, e2, l2⟩ := leads_climb (argued g) hT o.blockPath b.2.2 o.block r.2.2
  obtain ⟨P, e3⟩ := det (argued g) _ (noDraw_proof o.proof b s (narrow o.block) o.leaf)
  rw [h1] at e1
  rw [h2] at e2
  have : fixed (argued g) (o.check r B s) = .pure (s.1 < B.size ∧ x = some r.2.2 ∧ y = some r.2.2 ∧ P) := by
    unfold Opening.check
    rw [fix_bind]
    refine (PMF.pure_bind _ _).trans ?_
    rw [fix_bind, e1, PMF.pure_bind, fix_bind, e2, PMF.pure_bind, fix_bind, e3, PMF.pure_bind]; rfl
  rw [Checks, this, pure_true, e3, pure_true, l1, l2]
theorem ev_proving (g : Y.Tables) (i : Party Y.ρ) (p : Code₃ Y.G α) (z) :
    ev g i (Streams.raised Y.N (proving p)) z = (fixed (argued g) p).map (·, z) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, z) a).symm
  | draw p k ih => exact (congrArg p.bind (funext ih)).trans (PMF.map_bind _ _ _).symm
  | ask x k ih => exact ih _
theorem noDraw_proving (p : Code₃ Y.G α) (h : Common.NoDraw p) : Common.NoDraw (proving p) := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact h.elim
  | ask x k ih => exact fun r => ih r (h r)
theorem ev₂_verify (g : Y.Tables) (i : Party Y.ρ) (u os) (r : Root Y.G) (c : FullClaim Y.G) (k z) : ev₂ g i u os (ask₂ (.verify r c)) k z =
    .pure ((decide (∃ o ∈ os r.2.1, Checks g o r (k.1.1 r.1) c.shown), k), z) := by
  rw [ev₂, ask₂, Common.serve_call, Streams.argue, Glaze.Game.argue]
  · rcases os r.2.1 with _ | o
    · simp only [Option.elim_none, Option.not_mem_none, false_and, exists_false, decide_false]; rfl
    obtain ⟨P, e⟩ := det (argued g) _ (noDraw_check o r (k.1.1 r.1) c.shown)
    rw [Option.elim_some, feed_map, feed_still _ _ (noDraw_proving _ (noDraw_check o r (k.1.1 r.1) c.shown)), Streams.raised, Common.via_map, ev_map,
      ← Streams.raised, ev_proving, e, PMF.pure_map, PMF.pure_map]
    simp [Checks, e, pure_true]
  · nofun
end Answer

end Refine.Glaze.Play
