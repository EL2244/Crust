import Refine.OgiveGame.Proof.Frame
import Refine.OgiveGame.Proof.Picks
import Refine.Ogive.Proof.Lists.Read
/-! # List: the notes, mu and the model's tests -/
noncomputable section
namespace Refine.Ogive.Play.Lists
open Classical Finset Common Common.Hop
open Rust (le)
open _root_.Ogive (Hash Key Seats Ask Admits eval_digest)
open Single (bind_ok need_ok must_ok pure_ok pool_ok found_ids)
variable {f : Shape} {Y : Setup f}

/-! ## Notes -/
theorem found_bare (free : List Attempt) (S : ℕ) (l : List (Bytes × ℕ)) :
    l.mapM (fun y => must .refused ((free.map bareA).find? (Names S y ·))) =
      List.map bareA <$> l.mapM fun y => must .refused (free.find? (Names S y ·)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.mapM_cons, List.mapM_cons, ih, List.find?_map, show ((fun x => decide (Names S y x)) ∘ bareA) = fun x => decide (Names S y x) from rfl]
    cases free.find? _
    · rfl
    · generalize (List.mapM _ l : Step _) = z; cases z <;> rfl

/-! ## mu -/
theorem mu_is (g : Y.Tables) (a : Rho × Mat) (t) (ctx msg : Bytes) : @muOf (shake g) (@Group.tr (Y.group a t) (shake g)) ctx msg =
    eval g (digest _root_.Ogive.fips (.of a t) (Rime.format ctx msg)) := by
  unfold muOf Group.tr
  rw [eval_digest, read_shake g _ (by decide), read_shake g _ (by decide), Group.pk, group_t]
  rw [show (Rust.fix 32 (Y.group a t).rho, (Y.group a t).A) = a from Prod.ext (Rust.fix_ofFn a.1) rfl]; rfl
theorem mu_length (g : Y.Tables) (k msg) : (eval g (digest (_root_.Ogive.fips (f := f) (Γ := Y.Γ)) k msg)).length = 64 := by
  rw [eval_digest, take, List.length_take, List.length_ofFn]; rfl

/-! ## Pools by name -/
variable {W : World Y} {i : Y.Party} {K : Keeper} {k : Kept Y}
theorem find_pool (T : Tidy K) {x : Pool} (h : x ∈ K.pools) : K.pools.find? (·.id = x.id) = some x := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, h, by simp⟩ : (K.pools.find? (·.id = x.id)).isSome)
  rw [e, List.inj_on_of_nodup_map T.base.ids (List.mem_of_find?_eq_some e) h (by simpa using List.find?_some e)]
theorem pidIn_has (T : Tidy K) {id pid P} (h : Has W i K k id pid P) : pidIn K id = pid := by
  obtain ⟨-, x, hx, rfl, p⟩ := h
  rw [pidIn, find_pool T hx, Option.elim_some, p.names.2.2.1, hashOf_bits]
theorem id_has {id pid P} (h : Has W i K k id pid P) : id = nameOf (bits pid) := by
  obtain ⟨-, x, -, rfl, p⟩ := h
  rw [Pool.id, p.names.2.2.1]
theorem seated_has {id pid P} (h : Has W i K k id pid P) : _root_.Ogive.Seated f P.S := let ⟨_, _, _, _, p⟩ := h; p.set.1
theorem approvers (fit : Y.Fit) {G : Finset Y.Party} {A : ℕ} (hA : A < 2 ^ 16) (h : ∀ j, has A j → has (setOf G) j) :
    setOf ({v | has A (v + 1)} : Finset Y.Party) = A ∧ #({v | has A (v + 1)} : Finset Y.Party) = size A := by
  have e : setOf ({v | has A (v + 1)} : Finset Y.Party) = A := setOf_filter fit.small hA fun j hj => by
    obtain ⟨v, -, rfl⟩ := (has_setOf' fit.small G j).1 (h j hj)
    exact v.2
  exact ⟨e, by rw [← size_setOf fit.small, e]⟩
theorem left_of {α β : Type} {r : α → β → Prop} {l : List α} {m : List β} (h : List.Forall₂ r l m) {y} (hy : y ∈ m) : ∃ x, r x y := by
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hy
  exact ⟨_, h.get (h.length_eq ▸ hn) hn⟩
/-- The attempts that a request names are free in the model too. -/
theorem got_free (H : Holds W i K k) (T : Tidy K) {S : ℕ} {named : List (Bytes × ℕ)} {got}
    (e : named.mapM (fun y => must .refused (K.free.find? (Names S y ·))) = .ok got) :
    ∃ l, (named.map fun y => (pidIn K y.1, y.2)).mapM k.free = some l ∧ List.Forall₂ (AttemptIs W i K k) got l ∧ (∀ x ∈ got, x.set = S) ∧
      l.map (fun y => (y.pid, y.j)) = named.map fun y => (pidIn K y.1, y.2) := by
  induction named generalizing got with
  | nil => obtain rfl := pure_ok.1 e; exact ⟨[], rfl, .nil, by simp, rfl⟩
  | cons y l ih =>
    simp only [List.mapM_cons, bind_ok, must_ok, pure_ok] at e
    obtain ⟨x, h1, r, h2, rfl⟩ := e
    have na : Names S y x := by simpa using List.find?_some h1
    obtain ⟨z, fz, az⟩ := H.free x (List.mem_of_find?_eq_some h1)
    obtain ⟨l', e1, e2, e3, e4⟩ := ih h2
    have : (pidIn K y.1, y.2) = (z.pid, z.j) := by
      obtain ⟨P, hP, -, j, -⟩ := az
      rw [← na.1, pidIn_has T hP, ← na.2.1, j]
    refine ⟨z :: l', by simp only [List.map_cons, List.mapM_cons, this, fz, e1]; rfl, .cons az e2, ?_, by rw [List.map_cons, List.map_cons, this, e4]⟩
    simpa [na.2.2] using e3
end Refine.Ogive.Play.Lists
