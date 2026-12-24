import Refine.Serac.Proof.Joined.Wide
import Refine.Serac.Proof.Profile.Facts
import Refine.NunatakCores.Proof.Circuit.Total
/-! # The program of nonces returns, and what its plan holds -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Form)
open Refine.SeedEngine.Batch (Ring node step IsWire IsShown RunOk FlowOk StandsBy)
open Refine.SeedEngine.Batch.Build (word vec Built Extends word_val set_val calls_holds Keeps)
open Refine.NunatakCores (Build Build.call Build.look Build.times latest word32 Serves Source Wired Disclosed Replies)
open Refine.NunatakCores.Proof
open nunatak_cores.circuit (Builder)
attribute [local instance] anyRing
open Nonces (mask)

/-- The wires of k nonces in one slot. -/
structure NonceSlot (P : Plan) (k : ℕ) (l : nonces.Slot) : Prop where
  lifted : l.lifted.val.length = 6 ∧ ∀ y ∈ l.lifted.val, ∃ b, Source P y.1 (.Z b) (1280 * k) .All ∧ Disclosed P y.2 (.Z b) (1280 * k) ∧
    (Batch.shown P y.2.val).ready.val = 1
  x : ∃ t, NunatakCores.Given P l.x (.Z 17#usize) (1280 * k) t 0 ∧ 1 ≤ t ∧ t ≤ latest P ∧
    ∀ u ∈ l.kept.val, Stores P u (1280 * k) ∧ (Batch.shown P u.val).ready.val ≤ t
  key : NunatakCores.Given P l.key (.Z 17#usize) 1280 0 0
  mask : Source P (mask l 0) (.Z 17#usize) (256 * k) .All ∧ Wired P (mask l 1) .P (256 * k) 0 0 ∧ NunatakCores.Given P (mask l 2) (.Z 17#usize) (256 * k) 0 0
  shown : Disclosed P l.shown (.Z 17#usize) (256 * k)
theorem NonceSlot.grows {P P' k l} (h : NonceSlot P k l) (g : Grows P P') : NonceSlot P' k l := by
  obtain ⟨t, a, b, c, d⟩ := h.x
  refine ⟨⟨h.lifted.1, fun y hy => ?_⟩, ⟨t, g.given a, b, c.trans g.latest, fun u hu => ⟨stores_grows g (d u hu).1, ?_⟩⟩, g.given h.key,
    ⟨g.source h.mask.1, g.wired h.mask.2.1, g.given h.mask.2.2⟩, g.opened h.shown⟩
  · obtain ⟨b, u, v, w⟩ := h.lifted.2 y hy
    exact ⟨b, g.source u, g.opened v, shown_grows g v.choose_spec.1.1 ▸ w⟩
  · exact shown_grows g (d u hu).1.choose_spec.1.1 ▸ (d u hu).2

theorem le_most {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := Batch.Proof.Safe.le_foldr_max h
theorem nonceSlot_total (W : Words64) {M n k A : ℕ} {c : Builder} (h : St M c n) (hM : 10000 ≤ M) (h0 : 0 < k) (hk : 1280 * k ≤ M) (hn : n + 800 * M < 2 ^ 31) :
    Nonces.slot A k c ⦃ l c' => St M c' (n + 800 * M) ∧ Any c c' ∧ NonceSlot c'.P k l ∧ Alive c' l.x ∧ Alive c' (mask l 1) ⦄ := by
  have T := sum_steady W hk (show 62 ≤ M by omega)
  set a := 1280 * k with ea
  unfold Nonces.slot
  refine seq (times_each 65 (2 * a + 3) _ (fun w d => Bits a d w) h (by omega) (fun _ _ _ e b => e.bits b) fun d m _ u hm =>
    spec_mono (source_ok W u hm (.inl rfl) trivial) fun ⟨w, d'⟩ ⟨x, y, z, s⟩ => ⟨x, y, Source.bits z s⟩) fun fair c1 ⟨u1, v1, l1, f1⟩ => ?_
  refine seq ((countedJ M fun _ => True).mapM (List.range 6) _ (fun _ (y : Wire × Public) d => Alive d y.1 ∧ ∃ b, Source d.P y.1 (.Z b) a .All ∧
      Disclosed d.P y.2 (.Z b) a ∧ (Batch.shown d.P y.2.val).ready.val = 1) (16 * a + 11 + M) u1 (by simp; omega)
    (fun _ _ _ _ e ⟨x, b, y, z, s⟩ => ⟨e.live x, b, e.grows.source y, e.grows.opened z, shown_grows e.grows z.choose_spec.1.1 ▸ s⟩)
    fun i _ d m _ u hm => spec_mono (square_total W u hm (by omega) (by omega)) fun ⟨y, d'⟩ ⟨x, e, z, s⟩ => ⟨x, e, z, _, s⟩)
    fun lifted c2 ⟨u2, v2, f2⟩ => ?_
  have l2 : lifted.length = 6 := by simpa using f2.length_eq.symm
  replace f2 := forall₂_out (Q := fun y => Alive c2 y.1 ∧ ∃ b, Source c2.P y.1 (.Z b) a .All ∧ Disclosed c2.P y.2 (.Z b) a ∧
    (Batch.shown c2.P y.2.val).ready.val = 1) f2 fun _ _ x => x
  simp only [List.length_range] at u2
  refine seq (sourceUp_ok W u2 (by omega)) fun r c3 ⟨u3, v3, _, r1, r2, r3⟩ => ?_
  refine item_then (by omega) ?_
  obtain ⟨a5, _, s5, -⟩ := f2 _ (List.getElem_mem (show 5 < lifted.length by omega))
  refine seq (low_ok W u3 (by omega) (v3.live a5) (v3.grows.source s5)) fun s c4 ⟨u4, v4, s4⟩ => ?_
  have e4 := (v2.trans v3).trans v4
  refine seq (draw_total T nonce_usable u4 (by norm_num) (by norm_num; omega) (by omega) (by simp) (fun w m => e4.bits (f1 w m))
    (by simpa using s4)) fun forms c5 ⟨u5, v5, l5, f5⟩ => ?_
  have e5 := (v3.trans v4).trans v5
  refine seq ((countedJ M fun _ => True).mapM (forms.zip lifted) _ (fun _ (y : Public × ℕ) d => Stores d.P y.1 a ∧ (Batch.shown d.P y.1.val).ready.val = y.2 ∧
      1 ≤ y.2 ∧ y.2 ≤ latest d.P) (5 * M + 9) u5 (by simp [l5, l2]; omega)
    (fun _ _ _ _ e ⟨x, y, z, s⟩ => ⟨stores_grows e.grows x, shown_grows e.grows x.choose_spec.1.1 ▸ y, z, s.trans e.grows.latest⟩)
    fun x m d j e u hj => ?_) fun kept c6 ⟨u6, v6, f6⟩ => ?_
  · obtain ⟨b1, b2, b3⟩ := f5 _ (List.of_mem_zip m).1
    refine seq (keepUnder_ok W u hk hj (e.bits b1) (e.bits b2) (fun w q => e.bits (b3 w q)) ((e5.trans e).live (f2 _ (List.of_mem_zip m).2).1)
      ((e5.trans e).grows.source (f2 _ (List.of_mem_zip m).2).2.choose_spec.1).1.2.1)
      fun p d1 ⟨x1, y1, z1, o1, t1⟩ => ?_
    refine seq (ready_public_ok W x1 z1.choose_spec.1.1.1) ?_
    rintro _ _ ⟨rfl, rfl⟩
    exact .ret ⟨x1, y1, z1, rfl, o1, t1⟩
  have l6 : kept.length = 5 := by simpa [l5, l2] using f6.length_eq.symm
  replace f6 := forall₂_out (Q := fun y => Stores c6.P y.1 a ∧ (Batch.shown c6.P y.1.val).ready.val = y.2 ∧ 1 ≤ y.2 ∧ y.2 ≤ latest c6.P) f6
    fun _ _ x => x
  simp only [List.length_zip, l5, l2, show min 5 6 = 5 from rfl] at u6
  set t := (kept.map (·.2)).foldr max 0 with et
  have t1 : t ≤ latest c6.P := Batch.Build.most_le fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact (f6 z hz).2.2.2
  have t2 := u6.latest_le hM (by omega)
  have t0 : 1 ≤ t := let z := List.getElem_mem (show 0 < kept.length by omega); (f6 _ z).2.2.1.trans (le_most (List.mem_map_of_mem z))
  have z17 : Ringed (.Z 17#usize) := .inr (.inr (.inr (.inr (.inr ⟨_, rfl, by simp⟩))))
  refine seq (given_wide W u6 (by omega) z17 (by simp)) fun x c7 ⟨u7, v7, x1, x2⟩ => ?_
  refine seq (given_wide W u7 (by omega) z17 (by simp)) fun key c8 ⟨u8, v8, k1, k2⟩ => ?_
  refine seq (given_wide W u8 (by omega) z17 (by simp)) fun minus c9 ⟨u9, v9, m1, m2⟩ => ?_
  have x3 := (v8.trans v9).grows.given x2
  have k3 := v9.grows.given k2
  have e9 := (v7.trans v8).trans v9
  refine seq (open_wide W u9 (t := t) (by omega) (by omega) (by have := e9.grows.latest; omega) ⟨m1, m2.1.1, by rw [m2.1.2.1]; omega⟩ ?_)
    fun o c10 ⟨u10, v10, o1, _⟩ => ?_
  · rintro _ ⟨⟩ w m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact ⟨(v8.trans v9).live x1, by rw [x3.1.1.2.2]; omega, x3.1.2.1.le⟩
    · exact ⟨v9.live k1, by rw [k3.1.1.2.2]; omega, by rw [k3.1.2.1]; omega⟩
  have e10 := e9.trans v10
  have g2 := (((e5.trans v6).trans e10)).grows
  have g3 := ((((v4.trans v5).trans v6).trans e10))
  refine .ret ⟨u10.mono (by omega), (v1.any.trans e4).trans ((v5.trans v6).trans e10), ⟨⟨by simp [vec_val, l2], fun y hy => ?_⟩,
    ⟨t, v10.grows.given x3, t0, t1.trans e10.grows.latest, fun u hu => ?_⟩, v10.grows.given k3, ⟨g3.grows.source r1, g3.grows.wired r3, v10.grows.given m2⟩, o1⟩,
    ((v8.trans v9).trans v10).live x1, g3.live r2⟩
  · obtain ⟨-, b, y1, y2, y3⟩ := f2 y (mem_vec hy)
    exact ⟨b, g2.source y1, g2.opened y2, shown_grows g2 y2.choose_spec.1.1 ▸ y3⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_vec hu)
    obtain ⟨y1, y2, -⟩ := f6 y hy
    exact ⟨stores_grows e10.grows y1, by rw [shown_grows e10.grows y1.choose_spec.1.1, y2]; exact le_most (List.mem_map_of_mem hy)⟩

/-- The wire outlasts the check. -/
def Outlasts (P : Plan) (w : Wire) : Prop := StandsBy P w.val (node P w.val).ready.val ∧ w.val < P.own_wires.val
theorem outlasts_of {c : Builder} {P w} (h : Alive c w) (k : Keeps c.program P) (F : FlowOk P) : Outlasts P w :=
  ⟨Lives.stands h k F, k.fixed.2.2 ▸ h.1.1⟩
/-- The layout names these wires of the plan. -/
structure NonceLays (p : profile.Profile) (L : nonces.Layout) (P : Plan) : Prop where
  terms : Valid P.terms ∧ Serves P.terms p.cores
  slots : List.Forall₂ (fun s l => NonceSlot P (inSlot p L.count.val s) l ∧ Outlasts P l.x ∧ Outlasts P (mask l 1)) (filled p L.count.val) L.slots.val

variable [X : serac.Ext]
theorem nonces_plan (W : Words64) {p t S A count} (hp : Row p) (ht : Valid t) : ∃ r, Nonces.program p t S A count = .ok r ∧ ∀ a, r = .Ok a →
    RunOk a.2 ∧ FlowOk a.2 ∧ a.2.parties.outsiders = 0#u32 ∧ NonceLays p a.1 a.2 ∧ a.1.count = count ∧ a.1.sets.1 = S ∧ Guarded p S.val a.2 := by
  unfold Nonces.program
  split
  swap
  · exact ⟨.Err .Order, rfl, fun _ z => nomatch z⟩
  rename_i tk
  have z := hp.sizes
  obtain ⟨sv, -, -, -, -, -, most⟩ := tk
  obtain ⟨r, e, k⟩ := planned_total (M := 163840) (K := 1 + slots p * (800 * 163840 + 1)) (p := p) (S := S) (A := A) W
    (script := (fun l => ⟨(S, A), count, vec l⟩) <$> bySlot p count.val (Nonces.slot A.val))
    (fun (L : nonces.Layout) c => L.count = count ∧ L.sets.1 = S ∧ List.Forall₂ (fun s l => NonceSlot c.P (inSlot p count.val s) l ∧ Alive c l.x ∧
      Alive c (mask l 1)) (filled p count.val) L.slots.val) ht sv.2.2 fun c u et _ => by
    refine map_spec (bySlot_total W (p := p) (count := count.val) (K := 800 * 163840)
      (fun k l c => NonceSlot c.P k l ∧ Alive c l.x ∧ Alive c (mask l 1)) u (by rw [et, sv.2.2]) (by omega)
      (fun _ _ _ _ e x => ⟨x.1.grows e.grows, e.live x.2.1, e.live x.2.2⟩) fun k h0 h1 d m _ u hm => nonceSlot_total W u (by omega) h0 (by omega) hm) ?_
    rintro l d ⟨x, y, f⟩
    have : l.length ≤ 128 := f.length_eq ▸ (by simp [filled]; omega)
    exact ⟨x, y, rfl, rfl, by show List.Forall₂ _ _ (vec l).val; rwa [vec_val (by omega)]⟩
  refine ⟨r, e, fun a ea => ?_⟩
  obtain ⟨R, F, et, -, no, gd, c, ⟨c1, c2, c3⟩, keeps⟩ := k a ea
  exact ⟨R, F, no, ⟨et ▸ ⟨ht, sv⟩, c1 ▸ c3.imp fun _ _ x => ⟨x.1.grows (grows_of_keeps keeps), outlasts_of x.2.1 keeps F, outlasts_of x.2.2 keeps F⟩⟩, c1, c2, gd⟩

end Refine.Serac.Proof.Joined
