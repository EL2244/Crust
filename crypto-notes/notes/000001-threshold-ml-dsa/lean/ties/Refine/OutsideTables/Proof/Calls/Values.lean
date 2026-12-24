import Refine.OutsideTables.Proof.Calls.Profile
import Refine.OutsideTables.Proof.Values
import Refine.OutsideTables.Proof.Forms
/-! # The calls on vectors, streams, forms and digests, one by one -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp IsP RedP)
open Refine.Frazil (signed IsPick)

variable (W : Words64)
include W
section
variable {l : Lens} (h₁ : l.1 < 2 ^ 32) (h₂ : l.2 < 2 ^ 32)
include h₁ h₂
theorem zeros_spec (a) (ha : IsLens a l) : Both.zeros a ⦃ r => Has l r 0 ⦄ := (vectors_holds W l h₁ h₂).2.1 a ha
theorem add_spec {x y v v' r w l'} (hx : Has l x v) (hy : Has l' y v') (a : l'.1 ≤ l.1) (b : l'.2 ≤ l.2) (hw : IsWeight r w) :
    Both.add x y r ⦃ z => Has l z (v + upTo l' v' * scalar (w.1 0) (w.2 0)) ⦄ := (vectors_holds W l h₁ h₂).2.2.1 x y v v' r w l' hx hy a b hw
end
theorem times_spec (a b : Slice U64) (ha : RedP a.val) (hb : RedP b.val) (la : 4 ≤ a.val.length) (lb : 4 ≤ b.val.length) :
    four.times a b ⦃ r => Holds 4 r.val (times4 (cast (nats a.val)) (cast (nats b.val))) ⦄ :=
  ((vectors_holds W (0, 0) (by simp) (by simp)).2.2.2 a b ha hb lb).1 la
theorem circ_spec (a b : Slice U64) (ha : RedP a.val) (hb : RedP b.val) (la : 8 ≤ a.val.length) (lb : 4 ≤ b.val.length) :
    four.circ a b ⦃ r => Holds 6 r.val (circ (cast (nats a.val)) (cast (nats b.val))) ⦄ :=
  ((vectors_holds W (0, 0) (by simp) (by simp)).2.2.2 a b ha hb lb).2 la
theorem item_inj : Function.Injective item := (streams_holds W).1.1
theorem name_bytes_spec (x) : view.Name.bytes x ⦃ r => bytes r.val = (item x).title ⦄ := ((streams_holds W).1.2 x).1
theorem short_spec (x) : view.Name.short x ⦃ r => bytes r.val = (item x).short ⦄ := ((streams_holds W).1.2 x).2
theorem stream_spec (key : Array U8 32#usize) (z) (v : U8) (a j : Usize) :
    streams.stream key z v a j ⦃ r => Gives r (stream (bytes key.val) (home z) v.val a.val j.val) 0 ⦄ := (streams_holds W).2.1 key z v a j
theorem mix_p_spec {st t i} (g : Gives st t i) (x : Slice U64) (add : Bool) {v y} (hx : Holds x.val.length x.val v)
    (e : drawP t x.val.length i = some y) : streams.mix_p st x add ⦃ st' r => Holds x.val.length r.val (v + signed add y.1) ∧ Gives st' t y.2 ⦄ :=
  ((streams_holds W).2.2.1 st t i add g).1 x v y hx e
theorem mix_k_spec {st t i} (g : Gives st t i) (x : Slice seed_engine.k.K) : streams.mix_k st x ⦃ st' r =>
    elsK r.val = (elsK x.val).mapIdx (fun c y => y + drawK t i c) ∧ Gives st' t (i + 32 * x.val.length) ⦄ :=
  ((streams_holds W).2.2.1 st t i true g).2.1 x
theorem mix_q_spec {st t i} (g : Gives st t i) (x : Slice U32) (add : Bool) {v y} (hx : Holds x.val.length x.val v)
    (e : drawQ t x.val.length i = some y) : streams.mix_q st x add ⦃ st' r => Holds x.val.length r.val (v + signed add y.1) ∧ Gives st' t y.2 ⦄ :=
  ((streams_holds W).2.2.1 st t i add g).2.2 x v y hx e
theorem tokens_spec (key : Array U8 32#usize) (x) (a j : Usize) (without) (u : Slice U64) (k : Slice seed_engine.k.K) {v y : Vals}
    (hu : Holds 6 u.val v.1) (hk : elsK k.val = [v.2 0, v.2 1]) (e : tokenOf (bytes key.val) (item x) a.val j.val = some y) :
    streams.tokens key x (a, j) without u k ⦃ u' k' => Holds 6 u'.val (v + y).1 ∧ elsK k'.val = [(v + y).2 0, (v + y).2 1] ⦄ :=
  (streams_holds W).2.2.2.1 key x a j without u k v y hu hk e
theorem mac_spec (key : Array U8 32#usize) (s) (x : Slice U8) (d : Digest) (a j : Usize) (hs : Label s) :
    streams.mac key (toStr s) x d a j ⦃ r => bytes r.val = mac (bytes key.val) s (bytes x.val ++ bytes d.val) a.val j.val ⦄ :=
  (streams_holds W).2.2.2.2 key s x d a j hs
theorem show_spec (kid : Digest) (x) (a b : Usize) (κ) (hb : b.val < 2) :
    streams.show kid x a b κ ⦃ r => bytes r.val = showing (bytes kid.val) (item x) a.val b.val (elK κ) ⦄ := (oracles_holds W kid x a).1 b κ hb
theorem commit_spec (kid : Digest) (x) (a : Usize) (seed : Slice U8) :
    streams.commit kid x a seed ⦃ r => bytes r.val = commitTo (bytes kid.val) (item x) a.val (bytes seed.val) ⦄ := (oracles_holds W kid x a).2.1 seed
theorem wrap_spec (kid : Digest) (x) (a : Usize) (u : Slice U64) {κ} (hu : Holds 6 u.val κ) :
    streams.wrap kid x a u ⦃ r => Gives r (wrapTape (bytes kid.val) (item x) a.val κ) 0 ⦄ := ((oracles_holds W kid x a).2.2 u κ hu).1
theorem cover_spec (kid : Digest) (x) (a : Usize) (u : Slice U64) (k without) {κ} (hu : Holds 6 u.val κ) :
    streams.cover kid x a (u, k) without ⦃ r => Gives r (coverTape (bytes kid.val) (item x) a.val κ (elK k)) 0 ⦄ :=
  ((oracles_holds W kid x a).2.2 u κ hu).2 k without
theorem phi_spec (U : U32) (j s : Usize) (hj : j.val < 32) (hs : s.val ≤ 32) :
    streams.phi U j s ⦃ r => IsP r (phi Large.pointP (-(s.val : Fp)) U.val j.val) ⦄ := (weights_holds W).1 U j s hj hs
section
variable {p : Profile} (h : Row p)
include h
theorem indicator_spec (s a : Usize) (ha : a.val < p.m.val) (hs : s.val < slots p) :
    streams.indicator p s a ⦃ r => IsWeight r (indicator p s.val a.val) ⦄ := ((weights_holds W).2 p h a s ha hs).1
theorem weight_spec (U : U32) (a s : Usize) {O} (ha : a.val < p.m.val) (hs : s.val < slots p) (e : U.val = setOf O) (hO : ∀ l ∈ O, l < p.m.val) :
    streams.weight p U a s ⦃ r => IsWeight r (weightAt p O a.val s.val) ⦄ := ((weights_holds W).2 p h a s ha hs).2 U O e hO
theorem answer_spec {e v kit y} (he : Has (4, 1) e v) (hw : HasKit p kit y) :
    forms.answer p e kit ⦃ z => Has (6 * keepers p, 2 * keepers p) z (answerForm v y.1 y.2) ⦄ := (forms_holds W p h).1 e v kit y he hw
variable {r x} (hr : Picked r x)
include hr
theorem mask_spec {key v û w y} (u : Slice U64) (hk : HasKey key v) (hu : Holds 256 u.val û) (hw : Has (wireLens p) w y) :
    forms.mask r u key w ⦃ z => z.val = (maskForm x.pick.c v û y).val ⦄ := (((forms_holds W p h).2 r x hr).1 key v u û hk).1 w y hu hw
theorem open_spec {key v û kit y} (D : U64) (u : Slice U64) (hk : HasKey key v) (hD : D.val < P) (hu : Holds 1024 u.val û) (hw : HasKit p kit y) :
    forms.open p r D u key kit ⦃ z => Has (4, 1) z (openForm p x.pick.c v D.val û y.1 y.2) ⦄ :=
  (((forms_holds W p h).2 r x hr).1 key v u û hk).2 D kit y hD hu hw
theorem respond_spec (s z : Slice U32) {s₁ v} (hs : Holds 1280 s.val s₁) (hz : Holds 1280 z.val v) :
    forms.respond r s z ⦃ y => Holds 1280 y.val (v + scaledBy x.pick.c s₁) ⦄ := ((forms_holds W p h).2 r x hr).2 s z s₁ v hs hz
end
theorem attempt_spec (x) (w : Slice U8) : view.attempt x w ⦃ r => bytes r.val = attemptDigest (item x) (bytes w.val) ⦄ := (digests_holds W).1 x w
theorem list_spec (g) (S : U64) (μ : Digest) (coin) (b : Slice U8) (l : Slice (Digest × view.Name)) (hl : l.val.length < 2 ^ 32) :
    view.list g (S, μ) (coin, b) l ⦃ r => bytes r.val = listDigest (bytes g.«name».val) S.val (bytes μ.val) (item coin) (bytes b.val)
      (l.val.map fun x => (bytes x.1.val, item x.2)) ⦄ := (digests_holds W).2.1 g S μ coin b l hl
theorem coin_spec (g x) (b : Slice U8) (hb : b.val.length < 2 ^ 32) :
    view.coin g x b ⦃ r => bytes r.val = bytes g.kid.val ++ (item x).title ++ bytes b.val ⦄ := (digests_holds W).2.2.1 g x b hb
theorem masked_spec (d : Digest) (i : Usize) {r x} (hr : IsPick r x) : view.masked d i r ⦃ y => bytes y.val = maskDigest (bytes d.val) i.val x ⦄ :=
  ((digests_holds W).2.2.2 d).1 i r x hr
theorem told_spec (kind : U8) (d : Digest) (b : Slice U8) : view.told kind d b ⦃ y => bytes y.val = toldDigest kind.val (bytes d.val) (bytes b.val) ⦄ :=
  ((digests_holds W).2.2.2 d).2 kind b

end Refine.OutsideTables.Proof
