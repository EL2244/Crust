import Refine.FrazilRobust.Proof.Safe.Served.Live
import Refine.FrazilRobust.Proof.Safe.Served.Dense
import Refine.SeedEngineFirm.Proof.Sheet
import Refine.FrazilRobust.Proof.Items
/-! # Rows on the sheet of a shadow -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
open Refine.SeedEngineFirm.Proof.Sheet (size_rows size_products plain_cases shelfK shelfF shelfP shelfA shelfB shelfG)
variable [X : Ext] {aes : Cipher} {g : Group} {t : Terms} {j n c : ℕ} {s : Sheet}

omit X in
theorem Sheeted.mono (h : Sheeted t j n s) {m} (k : n ≤ m) : Sheeted t j m s :=
  let ⟨p, a, b, c, e, f⟩ := h; ⟨p, a, b, c, e.trans k, f.trans k⟩
omit X in
/-- The sheet after a call that names and adds rows. -/
theorem added {p : Page} {title y r m} (h : Added p title y r s) (e : p.terms = t ∧ p.j = j)
    (a : entries (y.getD p.book) ≤ m) (b : p.named.length + title.length ≤ m) : Sheeted t j m s :=
  ⟨_, h.2, e.1, e.2, a, by simpa [Page.note] using b⟩
omit X in
theorem size_append {R : Type} [CommRing R] (r : Prove.Rows R) (a b : List R) (z : R) :
    Proof.Sheet.size (r.append (a.zip b, z)) ≤ Proof.Sheet.size r + a.length + 1 := by
  have := size_products r (a.zip b)
  simp only [Prove.Rows.append, Proof.Sheet.size, Prove.Rows.row, List.length_append, List.length_singleton, List.length_zip] at this ⊢
  omega
variable (W : Words64)
include W
omit X in
theorem plain_le (ht : Valid t) {ring d v} (h : AreRows (degreeOf t) ring c d v) (y) : entries ((plainRows ring v y).getD y) ≤ entries y + c := by
  obtain ⟨-, e⟩ | ⟨-, R, T, _, C, get, set, see, put, l, S, hl, e, -⟩ :=
    plain_cases W SeedEngineFirm.Proof.wholes_holds (SeedEngine.Proof.degree_of ht).1 h <;> rw [e]
  · exact Nat.le_add_right ..
  · have k := S.count y (rowsOn (see y) l)
    rw [(size_rows ..).1] at k
    show entries (put ..) ≤ _
    omega
theorem new_ends (hj : j < 32) (k) : Ends (ask (Sheet.new t (word j) k)) (Sheeted t j 0) :=
  .ask (spec_mono ((SeedEngineFirm.Proof.plains_holds W).1 t (word j) k) fun _ h =>
    ⟨_, h, rfl, word_val (by omega), by simp [entries, Prove.Book.empty, Prove.Book.sizes], Nat.le_refl _⟩)
variable (ht : Valid t) (h : Sheeted t j n s) (hn : n + c < 2 ^ 28)
include ht h hn
theorem plain_ends {ring d} (hd : (∃ v, AreRows (degreeOf t) ring c d v) ∨ ¬ SeedEngineFirm.Sized (degreeOf t) ring c d) :
    Ends (Entry.on s (.plain ring c d)) (Sheeted t j (n + c + 8)) := by
  obtain ⟨p, hp, rfl, e2, a, b⟩ := h
  have e : (word c).val = c := word_val (by omega)
  have k := ((SeedEngineFirm.Proof.plains_holds W).2 s p (word c) hp ⟨ht, by omega, by omega⟩).1 ring d
  rw [e] at k
  refine .changed ?_
  obtain ⟨v, hv⟩ | hd := hd
  · exact spec_mono (k.1 v hv) fun _ r _ => added r ⟨rfl, e2⟩ ((plain_le W ht hv _).trans (by omega)) (by simp; omega)
  · exact spec_mono (k.2 hd) fun _ r _ => added r ⟨rfl, e2⟩ (by simp; omega) (by simp; omega)
theorem lowered_ends (m R x) : Ends (Entry.on s (.lowered m R c x)) (Sheeted t j (n + c + 8)) := by
  obtain ⟨p, hp, rfl, e2, a, b⟩ := h
  have e : (word c).val = c := word_val (by omega)
  refine .changed (spec_mono (((SeedEngineFirm.Proof.plains_holds W).2 s p (word c) hp ⟨ht, by omega, by omega⟩).2.1 (word m) (word R) _) ?_)
  rintro ⟨r, s'⟩ k rfl
  dsimp only [uncurry'] at k
  split at k
  swap; · cases k.1
  refine added k ⟨rfl, e2⟩ ?_ (by simp; omega)
  rw [Option.getD_some]
  split
  · have := ((shelfA 2).count p.book (rowsOn p.book.a ((pointsZ (degreeOf p.terms) 17 (degreeOf p.terms) (word c).val
      (sliceOf (wordsOf x)).val).map (2 ^ (17 - (word m).val) * ·)))).1
    rw [(size_rows ..).1, List.length_map, pointsZ_length, e] at this
    rw [e]; omega
  · have := (shelfB.count p.book (rowsOn p.book.b ((pointsZ (degreeOf p.terms) 22 (degreeOf p.terms) (word c).val
      (sliceOf (wordsOf x)).val).map (2 ^ (22 - (word m).val) * ·)))).1
    rw [(size_rows ..).1, List.length_map, pointsZ_length, e] at this
    rw [e]; omega
theorem row_ends {ring a b z x y w} (ha : IsVec (degreeOf t) 1 ring c a x ∧ x.There) (hb : IsVec (degreeOf t) 1 ring c b y ∧ y.There)
    (hz : IsVec (degreeOf t) 1 ring 1 z w ∧ w.There) : Ends (Entry.on s (.row ring a b z)) (Sheeted t j (n + c + 8)) := by
  obtain ⟨p, hp, rfl, e2, u, v⟩ := h
  have e : (word c).val = c := word_val (by omega)
  refine .changed (spec_mono (((SeedEngineFirm.Proof.plains_holds W).2 s p (word c) hp ⟨ht, by omega, by omega⟩).2.2 ring a b z x y w
    (e.symm ▸ ha.1) (e.symm ▸ hb.1) hz.1 ha.2 hb.2 hz.2) ?_)
  rintro ⟨r, s'⟩ k rfl
  dsimp only [uncurry'] at k
  split at k
  swap; · cases k.1
  rename_i m
  refine added k ⟨rfl, e2⟩ ?_ (by simp; omega)
  have l := (ha.1.has ha.2 (.inl rfl)).2
  rw [Option.getD_some]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · have := (shelfK.count p.book (p.book.k.append (x.ks.zip y.ks, w.ks.getD 0 0))).1
    have := size_append p.book.k x.ks y.ks (w.ks.getD 0 0)
    have := l.2; unfold productRow; dsimp only at *; omega
  · have := (shelfF.count p.book (p.book.f.append (x.fs.zip y.fs, w.fs.getD 0 0))).1
    have := size_append p.book.f x.fs y.fs (w.fs.getD 0 0)
    have := l.2; unfold productRow; dsimp only at *; omega
  · have := (shelfP.count p.book (p.book.p.append (x.ts.zip y.ts, w.ts.getD 0 0))).1
    have := size_append p.book.p x.ts y.ts (w.ts.getD 0 0)
    have := l.2; unfold productRow; dsimp only at *; omega
  · have := (shelfG.count p.book (p.book.g.append (x.large6s.zip y.large6s, w.large6s.getD 0 0))).1
    have := size_append p.book.g x.large6s y.large6s (w.large6s.getD 0 0)
    have := l.2; unfold productRow; dsimp only at *; omega
omit W X in
theorem Sheeted.shadowed : Shadowed t j s := let ⟨p, a, b, e, u, v⟩ := h; ⟨p, a, ⟨b ▸ ht, by omega, by omega⟩, e, b⟩
omit h hn in
/-- A new sheet after calls that add up to c entries each. -/
theorem sheet_ends (hj : j < 32) {k} {l : List Entry} (hl : l.length * (c + 8) < 2 ^ 27)
    (h : ∀ e ∈ l, ∀ n s, Sheeted t j n s → n + c < 2 ^ 28 → Ends (Entry.on s e) (Sheeted t j (n + c + 8))) :
    Ends (sheetOn t j k l) (Shadowed t j) := by
  refine (new_ends W hj k).bind fun s hs => (Ends.fold (fun d s => Sheeted t j (d.length * (c + 8)) s) l (by simpa using hs) ?_).mono
    fun s k => k.shadowed (c := 0) ht (by omega)
  rintro d a r u rfl k
  simp only [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, List.length_nil, Nat.zero_mul] at hl ⊢
  exact (h a (by simp) _ u k (by omega)).mono fun _ q => q.mono (by omega)
omit W ht h hn X

/-! ## Vectors of values -/
theorem vec_K {m k} {l : List K} (h : l.length < 2 ^ 32) : IsVec m k .K l.length (dataK l) (.k l) ∧ (Vec.k l).There :=
  ⟨⟨rfl, by simp [toVec_val (l := l.map asK) (by simpa)], by simp [toVec_val (l := l.map asK) (by simpa), elsK, Function.comp_def]⟩, nofun⟩
theorem vec_F {m k} {l : List F} (h : l.length < 2 ^ 32) : IsVec m k .F l.length (dataF l) (.f l) ∧ (Vec.f l).There := by
  refine ⟨⟨rfl, ?_⟩, nofun⟩
  rw [toVec_val (l := l.map asF) (by simpa)]
  exact ⟨by simp, fun a m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact (isF_asF y).1,
    by simp [elsF, Function.comp_def, (isF_asF _).2]⟩
theorem vec_six {m k} {l : List Large.Six} (h : l.length < 2 ^ 32) : IsVec m k .Large6 l.length (dataSix l) (.large6 l) ∧ (Vec.large6 l).There := by
  refine ⟨⟨rfl, ?_⟩, nofun⟩
  rw [toVec_val (l := l.map asSix) (by simpa)]
  exact ⟨by simp, fun a m => by obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact (isSix_asSix y).1,
    by simp [Large.elsSix, Function.comp_def, (isSix_asSix _).2]⟩
theorem pairs_le (l : List ℕ) : (pairsOf l).length ≤ l.length * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [pairsOf, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.mul_add]; omega
theorem flat_le {α β : Type} {f : α → List β} {k : ℕ} {l : List α} (h : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  rw [List.length_flatMap]
  simpa using List.sum_le_card_nsmul (l.map fun a => (f a).length) k fun x m => by obtain ⟨a, k, rfl⟩ := List.mem_map.1 m; exact h a k
theorem from_left {α β : Type} {R : α → β → Prop} {l y} (h : List.Forall₂ R l y) {b} (m : b ∈ y) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases m
  | cons r _ ih => exact (List.mem_cons.1 m).elim (fun e => ⟨_, by simp, e ▸ r⟩) fun m => let ⟨a, k, q⟩ := ih m; ⟨a, by simp [k], q⟩

variable [X : Ext] (O : Outside aes) (hg : FirmGroup g) (ht : Valid t) (hj : j < 32) {u : items.Source} (hu : IsSource g u) {K : List ℕ}
  (hK : K.length ≤ 8)
include O hg ht hj hu hK
theorem sums_ends {last v : Bytes} (hl : last.length = 64) (texts sent) : Ends (sumsShadow g t j u last v K texts sent) (Cased t j) := by
  have W := O.1.words
  refine (Ends.test _ _).bind fun _ k => (Ends.each (R := fun _ r => r.length = 4 ∧ ∀ e ∈ r, ∀ n s, Sheeted t j n s → n + 64 < 2 ^ 28 →
    Ends (Entry.on s e) (Sheeted t j (n + 64 + 8))) _ fun a _ => (Ends.some (blend_some O.2.2.1 ..)).bind fun w _ => .pure ⟨rfl, ?_⟩).bind fun rows hr => ?_
  · simp only [auditRows, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl) n s h hn
    · exact lowered_ends W ht h hn ..
    · exact lowered_ends W ht h hn ..
    · exact (plain_ends (c := 1) (ring := .F) W ht h (by omega) (.inl ⟨_, vec_F (l := [_]) (by simp)⟩)).mono fun _ q => q.mono (by omega)
    · exact (plain_ends (c := 1) (ring := .K) W ht h (by omega) (.inl ⟨_, vec_K (l := [_]) (by simp)⟩)).mono fun _ q => q.mono (by omega)
  have all := fun r (m : r ∈ rows) => (from_left hr m).choose_spec.2
  refine (sheet_ends (c := 64) W ht hj ?_ fun e m => let ⟨r, a, b⟩ := List.mem_flatten.1 m; (all r a).2 e b).bind fun s hs => .pure ⟨?_, hs⟩
  · have := flat_le (f := id) (k := 4) fun r m => (all r m).1.le
    have := hr.length_eq
    simp only [List.flatMap_id, List.length_zipIdx, List.length_zip] at *
    omega
  · have := hu.body.1.1
    simp [headOf, besideOf, setBytes, digest, IsSource.bytes_length hu, hl, k.2.2]; omega
theorem keys_ends (sent) : Ends (keysShadow g t j u K sent) (Cased t j) := by
  refine (Ends.test _ _).bind fun _ k => ?_
  have : sent.length ≤ 8 * 1056 := k ▸ (flat_le (k := 1056) fun y _ => by
    have := rising_le (siteOf g.profile u y).members
    have := (pairs_le (rising (siteOf g.profile u y).members)).trans (Nat.mul_le_mul this this)
    simp only [Site.keys, List.length_append, List.length_map]; omega).trans (Nat.mul_le_mul_right _ hK)
  refine (sheet_ends (c := sent.length) O.1.words ht hj (by simp; omega) fun e m n s h hn => ?_).bind fun s hs => .pure ⟨?_, hs⟩
  · rw [List.mem_singleton.1 m]
    exact plain_ends O.1.words ht h hn (.inl ⟨_, vec_K (by omega)⟩)
  · have := hu.body.1.1
    simp [headOf, setBytes, IsSource.bytes_length hu]; omega

end Refine.FrazilRobust.Proof.Served
