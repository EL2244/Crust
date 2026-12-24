import Refine.FrazilRobust.Proof.Ahead.Base
/-! # The end of a batch, and Join -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Rust hiding vec
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open seed_engine.run (Run)
open seed_engine.run.firm (Phase)
open Common (Bytes)
open Refine.SeedEngine.Large (P)
open frazil_robust.holder (Holder)
open frazil_robust.ahead (Ahead Nonce)
open frazil_robust.batch (Layout Opening)
open Refine.Frazil.Script (word vec)
open Refine.Frazil.Batch (passed_on)

/-! ## Memory -/
theorem set_modify {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (f : α → α) : l.set i (f l[i]) = l.modify i f :=
  List.ext_getElem? fun j => by
    by_cases c : i = j
    · subst c; simp [h]
    · simp [c]
theorem mem_modify {α : Type} {l : List α} {i : ℕ} {f : α → α} {a} (h : a ∈ l.modify i f) : a ∈ l ∨ ∃ x ∈ l[i]?, a = f x := by
  obtain ⟨j, e⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_modify] at e
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 e
  split
  · subst i; exact .inr ⟨x, hx, rfl⟩
  · exact .inl (List.mem_of_getElem? hx)
theorem map_modify {α β : Type} (l : List α) (i : ℕ) {f : α → α} {g : α → β} (h : ∀ x, g (f x) = g x) : (l.modify i f).map g = l.map g :=
  List.ext_getElem? fun j => by
    simp only [List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
    congr 1; funext x; simp only [Function.comp]; split <;> simp [h]
theorem batch_lt {m : Shelf} {first i} (h : m.batch first = some i) : i < m.length := (List.findIdx?_eq_some_iff_getElem.1 h).1
theorem held_of {m : Shelf} {first i} (h : m.batch first = some i) : m.held first = some (m[i]'(batch_lt h)) := by simp [Shelf.held, h, batch_lt h]
theorem batch_modify (m : Shelf) (first i) {f : stock.Held → stock.Held} (h : ∀ x, (f x).digest = x.digest) : Shelf.batch (m.modify i f) first = m.batch first := by
  have e (l : Shelf) : l.batch first = (l.map (·.digest)).findIdx? fun d => first <+: bytes d.val := by rw [List.findIdx?_map]; rfl
  rw [e, e, map_modify m i h]
theorem fit_modify {g} {m : Shelf} (h : FitShelf g m) (i) {f : stock.Held → stock.Held} (hd : ∀ x, (f x).digest = x.digest) (hs : ∀ x, (f x).source = x.source)
    (hf : ∀ x ∈ m[i]?, FitHeld g (f x)) : FitShelf g (m.modify i f) := by
  have src : ∀ a ∈ m.modify i f, ∃ x ∈ m, a.source = x.source := fun a ha => by
    obtain c | ⟨x, hx, rfl⟩ := mem_modify ha
    exacts [⟨a, c, rfl⟩, ⟨x, List.mem_of_getElem? hx, hs x⟩]
  refine ⟨by simpa using h.1, fun a ha => ?_, by rw [map_modify m i fun x => by rw [hd]]; exact h.2.2.1, fun a ha b hb => ?_⟩
  · obtain c | ⟨x, hx, rfl⟩ := mem_modify ha
    exacts [h.2.1 a c, hf x hx]
  · obtain ⟨x, hx, e⟩ := src a ha
    obtain ⟨y, hy, e'⟩ := src b hb
    rw [e, e']; exact h.2.2.2 x hx y hy
theorem fit_change {g} {m : Shelf} (h : FitShelf g m) (first) {f : stock.Held → stock.Held} (hd : ∀ x, (f x).digest = x.digest)
    (hs : ∀ x, (f x).source = x.source) (hf : ∀ x ∈ m.held first, FitHeld g (f x)) : FitShelf g (m.change first f) := by
  unfold Shelf.change
  cases e : m.batch first with
  | none => exact h
  | some i => exact fit_modify h i hd hs fun x hx => hf x (by simpa [Shelf.held, e] using hx)
theorem fit_sweep {g} {m : Shelf} (h : FitShelf g m) : FitShelf g m.sweep :=
  ⟨(List.length_filter_le ..).trans h.1, fun a ha => h.2.1 a (List.mem_of_mem_filter ha), h.2.2.1.sublist (List.filter_sublist.map _),
    fun a ha b hb => h.2.2.2 a (List.mem_of_mem_filter ha) b (List.mem_of_mem_filter hb)⟩
theorem held_mem {m : Shelf} {first x} (h : x ∈ m.held first) : x ∈ m := by
  obtain ⟨i, -, e⟩ := Option.bind_eq_some_iff.1 h
  exact List.mem_of_getElem? e

/-! ## States -/
/-- What a state meets at each stage. -/
def off (b : Bench) : Bench := { b with work.stage := .Over }
def Core (b : Bench) : Prop := FitBench (off b)
theorem recalls_to {m} {A A' : Ahead} (h : Recalls m (some A)) (e : A'.nonces = A.nonces) : Recalls m (some A') := by
  rintro _ ⟨⟩; rw [e]; exact h A rfl
theorem core_of {b : Bench} (h : FitBench b) : Core b := ⟨h.shelf, ⟨h.source.1, recalls_to h.source.2 rfl⟩, h.nonces, h.kits, h.audited, trivial⟩
theorem held_nil {A : Ahead} (h : A.nonces.val = []) (y) : heldNonce A y = none := by simp [heldNonce, h]
theorem vec_nil {α : Type} : (vec ([] : List α)).val = [] := toVec_val (by simp)
theorem ended_fit {b : Bench} (h : Core b) : FitBench b.ended :=
  ⟨fit_sweep (fit_change h.shelf _ (fun _ => rfl) (fun _ => rfl) fun x hx => let z := h.shelf.2.1 x (held_mem hx); ⟨z.1, z.2, z.3, z.4⟩),
    ⟨h.source.1, by rintro _ ⟨⟩; simp [Bench.ended, vec_nil]⟩, ⟨.inl vec_nil, fun y n hn => by rw [held_nil vec_nil] at hn; cases hn⟩,
    by simp [Bench.ended, vec_nil], h.audited, trivial⟩

theorem source_of {g b s} (h : sourceOf g b = .ok s) : IsSource g s := by
  unfold sourceOf at h
  rcases e : orderIn (bytes b.body.val) with _ | o <;> rw [e] at h
  · cases h
  · change dite _ _ _ = _ at h
    split at h
    · rename_i c; cases h; exact c.choose_spec.1
    · cases h

variable [X : Ext] [L : Laws]
theorem batch_spec (st : stock.Stock) (d : Digest) : stock.Stock.batch st d.to_slice ⦃ r => r.map (·.val) = Shelf.batch st.val (bytes d.val) ⦄ := by
  simpa using (L.stocks.2.2.2.2.2 st).1 d.to_slice (by simp)
theorem end_spec (b : Bench) (st : stock.Stock) (hs : st.val = b.shelf) :
    Ahead.end b.work st ⦃ A' st' => A' = b.ended.work ∧ st'.val = b.ended.shelf ⦄ := by
  obtain ⟨A, h, _⟩ := b
  subst hs
  unfold Ahead.end
  simp only [lift_eq, bind_tc_ok, wipe_kits]
  refine spec_bind (batch_spec st A.digest) fun o ho => ?_
  refine spec_bind (Pₘ := fun v : stock.Stock => v.val = Shelf.change st.val (bytes A.digest.val) ({ · with waits := false })) ?_ fun v hv => ?_
  · rw [Shelf.change, ← ho]
    rcases o with _ | i
    · exact (spec_ok _).2 rfl
    · have hi := batch_lt ho.symm
      simp only [at_mut st i hi, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact (alloc.vec.Vec.set_val_eq ..).trans (set_modify hi fun x => { x with waits := false })
  · refine spec_bind (L.stocks.2.2.2.2.2 v).2.2.2 fun u hu => (spec_ok _).2 ⟨by rw [← toVec_nil]; rfl, ?_⟩
    rw [hu, hv]; rfl

omit X L in
theorem give_plan (r : Run) (w x r') (h : Run.give_wide r w x = .ok r') : r'.plan = r.plan := by
  unfold Run.give_wide at h
  obtain ⟨n, -, h⟩ := ok_of_bind h
  split at h <;> try simp at h
  iterate 7 obtain ⟨_, -, h⟩ := ok_of_bind h
  obtain ⟨⟨_, _⟩, -, h⟩ := ok_of_bind h
  rw [← ok_inj h]

omit X L in
theorem coins_rule {γ β : Type} {code : Result γ} {Q} {f : Array U8 64#usize → Acts Holder β} {h : Holder}
    (k : ∀ a s, seed_engine.firm.claims.Signer.impl.coins h.signer = ok (a, s) → Follows code Q (f a) { h with signer := s }) :
    Follows code Q (nextCoins >>= f) h :=
  .bind (fun _ _ e => by obtain ⟨⟨a, s⟩, u, ⟨⟩⟩ := thenMap_ok e; exact k a s u) fun _ _ e => by obtain ⟨_, _, ⟨⟩⟩ := thenMap_ok e

theorem join_spec (W : Words64) (h : Holder) (H : FitHolder h) (salt request) :
    Does (fun a y => a.1 = y.1 ∧ bytes a.2.val = y.2 ∧ ∀ m : Shelf, FitShelf h.share.group m → m.length < 64 → FitBench ⟨y.1, h, m⟩)
      (fun h' y => h' = y ∧ y = { h with signer := y.signer, crew := y.crew }) (Ahead.join h salt request) (joins salt request) h := by
  have R := H.holds.share.group.row
  rw [does_iff]
  unfold joins Ahead.join
  refine .get (.call (fun r e => ?_) fun e u => ?_)
  swap; · simp only [u, bind_tc_ok, stop_at, passed_on]; exact (spec_ok _).2 ⟨rfl, by trivial⟩
  rw [e, bind_tc_ok, go_on, bind_tc_ok]
  refine .call (fun _ e => ?_) fun e u => ?_
  swap; · simp only [u, bind_tc_ok, stop_at, passed_on]; exact (spec_ok _).2 ⟨rfl, by trivial⟩
  simp only [e, bind_tc_ok, go_on]
  refine .test (fun c => ?_) fun c => ?_
  swap; · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨rfl, by trivial⟩
  rw [if_neg (by scalar_tac)]
  simp only [group_eq, lift_eq, bind_tc_ok, none_slice]
  refine .ask fun birth e => .demand fun c => ?_
  rw [e, bind_tc_ok]
  refine .step (((L.sources W).2.2.2 _ R).1 birth c) fun x hx => .clear (fun s es => ?_) fun e u => ?_
  swap; · rw [u] at hx; rw [matches_err' hx]; simp only [bind_tc_ok, stop_at, passed_on]; exact (spec_ok _).2 ⟨rfl, by trivial⟩
  rw [es] at hx
  obtain ⟨s', rfl, e'⟩ := matches_ok' hx
  obtain rfl : s = s' := e'.symm
  have S := source_of es
  simp only [bind_tc_ok, go_on]
  refine .call (fun ⟨Y, G⟩ e => ?_) fun e u => ?_
  swap; · simp only [u, bind_tc_ok, stop_at, passed_on]; exact (spec_ok _).2 ⟨rfl, by trivial⟩
  have shaped := (L.programs W _ _ s R S).2.2.1 Y G e
  simp only [e, bind_tc_ok, go_on, uncurry_apply_pair, share_group, wrap_eq, unwrap_eq, whole_eq, none_slice, Ahead.of, ← zero_digest, ← toVec_nil]
  have fit (r) (m : Shelf) (f : FitShelf h.share.group m) (l : m.length < 64) :
      FitBench ⟨⟨s, .Batch r Y, digestOf (zeros 64), digestOf (zeros 64), vec [], ⟨vec []⟩, vec [], none, false, false⟩, h, m⟩ :=
    ⟨f, ⟨S, by rintro _ ⟨⟩; simp [vec_nil]⟩, ⟨.inl vec_nil, fun y n hn => by rw [held_nil vec_nil] at hn; cases hn⟩, by simp [vec_nil],
      by simp [vec_nil, nats], shaped, l, by simp [vec_nil], by simp [vec_nil]⟩
  by_cases c : h.crew.preparers = r.preparers
  · rw [if_pos c, if_neg (by simp [c])]
    refine .value (.becomes (coins_rule fun a s' e => .call (fun ⟨run, out⟩ u => .pure ?_) fun _ u => ?_))
    · simp only [e, u, bind_tc_ok, go_on, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨⟨rfl, rfl, fit run⟩, by trivial⟩
    · simp only [e, u, bind_tc_ok, stop_at, uncurry_apply_pair, passed_on]
      exact (spec_ok _).2 ⟨rfl, by trivial⟩
  · rw [if_neg c, if_pos (by simp [c])]
    refine .call (fun crew e => ?_) fun e u => ?_
    swap; · simp only [u, bind_tc_ok, stop_at, passed_on]; exact (spec_ok _).2 ⟨rfl, by trivial⟩
    simp only [e, bind_tc_ok, go_on]
    refine .becomes (coins_rule fun a s' e => .call (fun ⟨run, out⟩ u => .pure ?_) fun _ u => ?_)
    · simp only [e, u, bind_tc_ok, go_on, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨⟨rfl, rfl, fit run⟩, by trivial⟩
    · simp only [e, u, bind_tc_ok, stop_at, uncurry_apply_pair, passed_on]
      exact (spec_ok _).2 ⟨rfl, by trivial⟩

end Refine.FrazilRobust.Proof.Ahead
