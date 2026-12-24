import LargeFew.Proof.Wire.Fresh.Pads

/-! # From streams to rows -/
noncomputable section
namespace LargeFew.Wire.Fresh
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables (Name)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (g : Outer R) {C : Finset p.Helper} {C' : Finset p.Helper} {Cs : Finset p.Signer} {k : ℕ} {x : p.Req}

variable (R) in
abbrev Three := Of R .rows × Of R .streams × (Fin p.most × Slot R → Of R .share)
theorem three_law (x : p.Req) (T : Bits R) : ∃ fill : Three R → Bits R, lawOf (three x) T = (unif (Three R)).map (fun y =>
      (((T ⟨.rows, x⟩).getD y.1, (T ⟨.streams, x⟩).getD y.2.1, fun z => (T ⟨.share, x, nameOf x.kits z.1 z.2⟩).getD (y.2.2 z)), fill y)) ∧
    ∀ y, fill y ⟨.rows, x⟩ = some ((T ⟨.rows, x⟩).getD y.1) ∧ fill y ⟨.streams, x⟩ = some ((T ⟨.streams, x⟩).getD y.2.1) ∧
      (∀ z : Fin p.most × Slot R, fill y ⟨.share, x, nameOf x.kits z.1 z.2⟩ = some ((T ⟨.share, x, nameOf x.kits z.1 z.2⟩).getD (y.2.2 z))) ∧
      ∀ x', x' ≠ x → fill y ⟨.rows, x'⟩ = T ⟨.rows, x'⟩ ∧ fill y ⟨.streams, x'⟩ = T ⟨.streams, x'⟩ ∧ ∀ κ, fill y ⟨.share, x', κ⟩ = T ⟨.share, x', κ⟩ := by
  let U (a : Of R .rows) (b : Of R .streams) : Bits R := put (put T ⟨.rows, x⟩ ((T ⟨.rows, x⟩).getD a)) ⟨.streams, x⟩ ((T ⟨.streams, x⟩).getD b)
  choose fill h₁ h₂ using fun a b => many_law .share (fun _ => True) (fun z : Fin p.most × Slot R => (x, nameOf x.kits z.1 z.2)) (fun _ _ _ _ q =>
    Prod.ext (Fin.ext (name_inj (Prod.mk.inj q).2).1) (Fin.ext (name_inj (Prod.mk.inj q).2).2)) (U a b)
  have sh (a b x' κ) : U a b ⟨.share, x', κ⟩ = T ⟨.share, x', κ⟩ := (put_ne (by simp)).trans (put_ne (by simp))
  have gt (a b c) : got (k := .share) (U a b) (fun _ => True) (fun z : Fin p.most × Slot R => (x, nameOf x.kits z.1 z.2)) c =
      fun z => (T ⟨.share, x, nameOf x.kits z.1 z.2⟩).getD (c z) := funext fun z => by rw [got, if_pos trivial, sh]
  refine ⟨fun y => fill y.1 y.2.1 y.2.2, ext_mean fun φ => ?_, fun y => ⟨?_, ?_, fun z => ?_, fun x' ne => ⟨?_, ?_, fun κ => ?_⟩⟩⟩
  · rw [mean_map, mean_unif_prod]
    simp only [three, one, mean_lawWith_seq, lawWith_call, ro_one, mean_map, mean_lawWith_pure]
    refine mean_congr _ fun a _ => Eq.trans ?_ (mean_unif_prod _).symm
    refine mean_congr _ fun b _ => ?_
    rw [put_ne (show (⟨.streams, x⟩ : Bit p) ≠ ⟨.rows, x⟩ by simp), h₁, mean_map]
    simp only [gt]
    exact congrArg (mean · _) unif_same
  · exact ((h₂ _ _ _).2 _ fun _ _ => by simp).trans ((put_ne (by simp)).trans (put_self ..))
  · exact ((h₂ _ _ _).2 _ fun _ _ => by simp).trans (put_self ..)
  · exact ((h₂ _ _ _).1 z trivial).trans (by rw [gt])
  · exact ((h₂ _ _ _).2 _ fun _ _ => by simp).trans ((put_ne (by simp)).trans (put_ne (by simpa using ne)))
  · exact ((h₂ _ _ _).2 _ fun _ _ => by simp).trans ((put_ne (by simpa using ne)).trans (put_ne (by simp)))
  · exact ((h₂ _ _ _).2 _ fun _ _ => by simp [ne]).trans (sh ..)

variable (C C' Cs x) in
/-- The streams r give the rows and the shares of y, where h takes what the others leave. -/
structure Link (J : Job R) (G : Fin p.most → Slot R → Guards R) (r : Of R .streams) (y : Three R) : Prop where
  rows : ∀ a, points C' x J G a - ∑ j ∈ x.signers \ Cs, r a j = y.1 a
  shares : ∀ j ∈ x.signers \ Cs, (x.signers \ Cs).min ≠ j → ∀ s : Slot R, s.val < x.slots → weigh x C (r · j) s = laid C x y.2.1 y.2.2 j s
theorem hon_ne (ok : Fine R C Cs C') (sz : Sized x) : (x.signers \ Cs).Nonempty :=
  card_pos.1 (by have := le_card_sdiff Cs x.signers; have := sz.1; have := ok.few; omega)
theorem exists_link (ok : Fine R C Cs C') (sz : Sized x) (J : Job R) (G) : ∃ Ψ : Three R → Of R .streams, (unif (Three R)).map Ψ = unif _ ∧
    ∀ y, Link C C' Cs x J G (Ψ y) y := by
  let H := x.signers \ Cs
  let h := H.min' (hon_ne ok sz)
  have hh : h ∈ H := min'_mem ..
  let σ : (Fin p.most × Slot R → Of R .share) →+ Of R .streams := .mk' (fun y a j => fun
      | .factorScreen o l => through R.gridP {s | s.val < x.slots} C' (fun s => y (o, s) j l) 0 a | _ => 0) fun y y' => by
    funext a j z
    cases z with
    | factorScreen o l =>
      simp only [Pi.add_apply, through, ← sum_add_distrib, ← smul_add]
      exact sum_congr rfl fun u _ => by rcases u with u | u <;> simp
    | _ => exact (add_zero _).symm
  let φ : Of R .streams →+ Fin p.most × Slot R → Of R .share := .mk' (fun r z j l => weigh x C (r · j) z.2 (.factorScreen z.1 l)) fun r r' => by
    funext z j l; exact congrFun (congrFun (map_add (weighH x C) (r · j) (r' · j)) z.2) _
  let t : Three R →+ Of R .streams := .mk' (fun y => y.2.1 + σ (y.2.2 - φ y.2.1)) fun y y' => by
    simp only [Prod.snd_add, Prod.fst_add, map_add, map_sub]; abel
  let L : Three R →+ Of R .streams := .mk' (fun y a j => if j = h then -y.1 a - ∑ l ∈ H.erase h, t y a l else t y a j) fun y y' => by
    funext a j; simp only [Prod.fst_add, map_add, Pi.add_apply, sum_add_distrib]; split_ifs <;> abel
  let c : Of R .streams := fun a j => if j = h then points C' x J G a else 0
  have onto : Surjective L := fun r => ⟨(fun a => -r a h - ∑ l ∈ H.erase h, r a l, r, φ r), by
    funext a j; simp only [L, t, AddMonoidHom.mk'_apply, sub_self, map_zero, add_zero]; split_ifs with q; exacts [by rw [q]; abel, rfl]⟩
  have off (y a j) (q : j ≠ h) : (c + L y) a j = t y a j := by simp only [Pi.add_apply, c, L, AddMonoidHom.mk'_apply, if_neg q, zero_add]
  refine ⟨fun y => c + L y, unif_affine L onto c, fun y => ⟨fun a => ?_, fun j hj ne s hs => ?_⟩⟩
  · rw [← add_sum_erase _ _ hh, sum_congr rfl fun j hj => off y a j (ne_of_mem_erase hj)]
    simp only [Pi.add_apply, c, L, AddMonoidHom.mk'_apply, if_true]; abel
  · have q : j ≠ h := fun e => ne (by rw [e]; exact (coe_min' _).symm)
    simp only [off y _ j q]
    have e : weigh x C (fun a => t y a j) s = weigh x C (y.2.1 · j) s + weigh x C (σ (y.2.2 - φ y.2.1) · j) s :=
      congrFun (map_add (weighH x C) (y.2.1 · j) (σ (y.2.2 - φ y.2.1) · j)) s
    rw [e]
    funext z
    by_cases u : z.Used x; swap
    · cases z <;> simp only [Pi.add_apply, laid, weigh, if_neg u, add_zero]
      exact (if_neg u).symm
    have zero (n : ∀ a, σ (y.2.2 - φ y.2.1) a j z = 0) : weigh x C (σ (y.2.2 - φ y.2.1) · j) s z = 0 :=
      (weigh_congr (r' := 0) (fun _ a _ _ => n a) s).trans (congrFun (congrFun (map_zero (weighH x C)) s) z)
    cases z with
    | factorScreen o l =>
      rw [Pi.add_apply, weigh_onto (r := (σ (y.2.2 - φ y.2.1) · j)) ok sz (fun s => (y.2.2 - φ y.2.1) (o, s) j l) u hs fun a => rfl, laid, if_pos (show o ∈ x.wires ∧ l ∈ x.signers from u)]
      exact add_sub_cancel ..
    | _ => rw [Pi.add_apply, zero fun _ => rfl, add_zero]; rfl
variable {J : Job R} {G : Fin p.most → Slot R → Guards R} {r : Of R .streams} {y : Three R} {v : View p}
theorem Link.sum (ok : Fine R C Cs C') (sz : Sized x) (hJ : J.Ok C x) (h : Link C C' Cs x J G r y) {s : Slot R} (hs : s.val < x.slots) :
    (∑ l ∈ x.signers \ Cs, weigh x C (r · l)) s = (held x J G - restOf C x J y.1) s := by
  rw [Pi.sub_apply, ← weigh_rows ok sz hJ G y.1 hs]
  simp only [weigh_eq, ← map_sum]
  refine congrArg (weighH x C · s) (funext fun a => ?_)
  rw [Finset.sum_apply, Pi.sub_apply, ← h.rows a, sub_sub_cancel]
theorem split_eq {A : Type} [AddCommGroup A] {H : Finset p.Signer} {j l} {T : A} {t u : p.Signer → A} (hl : l ∈ H) (sum : ∑ i ∈ H, u i = T)
    (e : ∀ i ∈ H, H.min ≠ i → t i = u i) : Sums.split H (H.min.getD j) T t l = u l := by
  have m : H.min = H.min' ⟨l, hl⟩ := (coe_min' _).symm
  have e' (i) (hi : i ∈ H) (ne : i ≠ H.min' ⟨l, hl⟩) : t i = u i := e i hi fun q => ne (WithTop.coe_injective (q.symm.trans m))
  rw [m, show (((H.min' ⟨l, hl⟩ : p.Signer) : WithTop _).getD j) = H.min' ⟨l, hl⟩ from rfl, Sums.split]
  split_ifs with q
  · rw [sum_congr rfl fun i hi => e' i (mem_of_mem_erase hi) (ne_of_mem_erase hi), ← sum, ← q, ← add_sum_erase _ _ hl, add_sub_cancel_right]
  · exact e' l hl q
theorem link_close (ok : Fine R C Cs C') (sd : Sound R v) (fit : Fits v.list.coin.1) (hJ : J.Ok C v.list.coin.1) (h : Link C C' Cs v.list.coin.1 J G r y) (j) :
    ∑ l ∈ hon Cs v, termOf g C r v l = mix Cs v ((hon Cs v).min.getD j) (terms (held v.list.coin.1 J G - restOf C v.list.coin.1 J y.1) v + ∑ l ∈ hon Cs v, kv g v l)
      fun l => (terms (laid C v.list.coin.1 y.2.1 y.2.2 l) v + kv g v l).2.2.1 := by
  have sum : ∑ l ∈ hon Cs v, (terms (weigh v.list.coin.1 C (r · l)) v + kv g v l) =
      terms (held v.list.coin.1 J G - restOf C v.list.coin.1 J y.1) v + ∑ l ∈ hon Cs v, kv g v l := by
    rw [sum_add_distrib, ← terms_congr ok sd fit fun s hs => h.sum ok fit.1 hJ hs]
    simp only [terms_eq, map_sum]; rfl
  rw [← sum]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun o => ?_) ?_)) <;> simp only [mix, termOf, clip, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]
  refine sum_congr rfl fun l hl => ?_
  rw [split_eq hl rfl fun i hi ne => by rw [terms_congr ok sd fit fun s hs => h.shares i hi ne s hs]]
theorem link_resp (ok : Fine R C Cs C') (sd : Sound R v) (fit : Fits v.list.coin.1) (hJ : J.Ok C v.list.coin.1) (h : Link C C' Cs v.list.coin.1 J G r y) {j i}
    (hj : j ∈ hon Cs v) (hi : i < v.list.positions.length) : response (weigh v.list.coin.1 C (r · j)) v i =
    Sums.split (hon Cs v) ((hon Cs v).min.getD j) (modq (∑ t, J.vault.noise v.list.coin.1 (v.list.at i).attempt t).1 + modq (scale (chal v i) J.key.2.1) -
      response (restOf C v.list.coin.1 J y.1) v i) (fun l => response (weigh v.list.coin.1 C (y.2.1 · l)) v i) j := by
  refine (split_eq (u := fun l => response (weigh v.list.coin.1 C (r · l)) v i) hj ?_ fun l hl ne => response_congr ok sd fit hi fun s hs z hz => ?_).symm
  · rw [← response_held ok sd fit J G hi]
    simp only [response_eq, ← map_sum, ← map_sub]
    exact response_congr ok sd fit hi fun s hs z _ => congrFun (h.sum ok fit.1 hJ hs) z
  · rw [h.shares l hl ne s hs]
    cases z <;> first | rfl | exact (hz _ _ rfl).elim

def isStream : Sort' → Prop | .streams => True | _ => False
def isRow : Sort' → Prop | .streams | .rows | .share => True | _ => False
/-- The cells of x are read and hold y. -/
def Holds (T : Bits R) (x : p.Req) (y : Three R) : Prop :=
  T ⟨.rows, x⟩ = some y.1 ∧ T ⟨.streams, x⟩ = some y.2.1 ∧ ∀ z : Fin p.most × Slot R, T ⟨.share, x, nameOf x.kits z.1 z.2⟩ = some (y.2.2 z)
variable (C C' Cs) in
def Linked (h : Full R) (B : Sum.Rec R) (T T' : Bits R) : Prop := ∀ x, match B.jobs x with
  | none => T ⟨.streams, x⟩ = none ∧ T' ⟨.rows, x⟩ = none ∧ T' ⟨.streams, x⟩ = none ∧ ∀ κ, T' ⟨.share, x, κ⟩ = none
  | some J => ∃ r y, T ⟨.streams, x⟩ = some r ∧ Holds T' x y ∧ Link C C' Cs x J (guardsOf x (gdOf h)) r y
theorem law_one {k x} {T : Bits R} {y} (e : T ⟨k, x⟩ = some y) : lawWith (ro (fair R)) (α := no_index (Of R k)) (one k x) T = .pure (y, T) :=
  (lawWith_call ..).trans (ro_some _ e)
theorem three_held {T : Bits R} (h : Holds T x y) : ∃ fill : Three R → Bits R, lawOf (three x) T = (unif (Three R)).map (fun w => (y, fill w)) ∧
    ∀ w, Holds (fill w) x y ∧ ∀ x', x' ≠ x → fill w ⟨.rows, x'⟩ = T ⟨.rows, x'⟩ ∧ fill w ⟨.streams, x'⟩ = T ⟨.streams, x'⟩ ∧ ∀ κ, fill w ⟨.share, x', κ⟩ = T ⟨.share, x', κ⟩ := by
  obtain ⟨fill, a, b⟩ := three_law x T
  simp only [h.1, h.2.1, h.2.2, Option.getD_some] at a b
  exact ⟨fill, a, fun w => ⟨⟨(b w).1, (b w).2.1, (b w).2.2.1⟩, (b w).2.2.2⟩⟩
theorem Linked.move {h : Full R} {B B' : Sum.Rec R} {T T' U U' : Bits R} (e : Linked C C' Cs h B T T') (jobs : ∀ x', x' ≠ x → B'.jobs x' = B.jobs x')
    (a : ∀ x', x' ≠ x → U ⟨.streams, x'⟩ = T ⟨.streams, x'⟩)
    (b : ∀ x', x' ≠ x → U' ⟨.rows, x'⟩ = T' ⟨.rows, x'⟩ ∧ U' ⟨.streams, x'⟩ = T' ⟨.streams, x'⟩ ∧ ∀ κ, U' ⟨.share, x', κ⟩ = T' ⟨.share, x', κ⟩)
    (hJ : B'.jobs x = some J) (hr : U ⟨.streams, x⟩ = some r) (hy : Holds U' x y) (l : Link C C' Cs x J (guardsOf x (gdOf h)) r y) : Linked C C' Cs h B' U U' := by
  intro x'
  by_cases q : x' = x
  · subst q; rw [hJ]; exact ⟨r, y, hr, hy, l⟩
  · simpa only [jobs x' q, Holds, a x' q, (b x' q).1, (b x' q).2.1, (b x' q).2.2] using e x'
theorem via_three (h : Full R) (x : p.Req) : Prog.via (α := no_index (Three R)) (pin (fun z => isRow z.1) h) (three x) = three x := by
  simp only [three, via_bind, via_pure, one_in isRow h (k := .rows) trivial, one_in isRow h (k := .streams) trivial, many_in isRow h (k := .share) trivial]
theorem streams_le (ok : Fine R C Cs C') {D} (fr : Sum.Always C Cs k D {}) : run g C Cs (code₁ g C C' Cs) D ≤ run g C Cs (code₂ g C Cs) D := by
  refine run_le_of_pin g isStream isRow fun h => boards_le g (fun B _ _ => Linked C C' Cs h B) ?_ (fun _ _ _ _ _ _ _ _ _ _ _ e => e) ?_ ?_ (fun _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩) fr
  · intro B a x J Ω done _ _ T T' _ gd al e
    simp only [Code.via, code₁, code₂, via_bind, via_map, via_guardsFor isStream h id id id id, pure_bind, one_in isStream h (k := .streams) trivial, via_three h,
      lawOf, _root_.Common.lawWith_map]
    have ex := e x
    have jobs (x') (q : x' ≠ x) : update B.jobs x ((B.jobs x).or (some J)) x' = B.jobs x' := update_of_ne q ..
    cases q : B.jobs x with
    | none =>
      rw [q] at ex
      obtain ⟨Ψ, law, lk⟩ := exists_link ok al.2.2.1.1 J (guardsOf x (gdOf h))
      obtain ⟨fill, a, b⟩ := three_law x T'
      simp only [ex.2.1, ex.2.2.1, ex.2.2.2, Option.getD_none] at a b
      rw [one, lawWith_call, ro_one, ex.1, lawOf] at *
      rw [a, PMF.map_comp, PMF.map_comp]
      refine Coupled.map ((couple_map' Ψ (law.trans unif_same)).mono ?_ le_rfl le_rfl)
      rintro _ y rfl
      exact ⟨congrArg (sentBy x _) ((lk y).rows _), e.move jobs (fun x' n => put_ne (by simpa using n)) (b y).2.2.2 (by simp [Sum.Rec.after, q]) (put_self ..)
        ⟨(b y).1, (b y).2.1, (b y).2.2.1⟩ (lk y)⟩
    | some J' =>
      rw [q] at ex
      obtain ⟨r, y, hr, hy, lk⟩ := ex
      obtain ⟨fill, a, b⟩ := three_held hy
      rw [law_one hr, show lawWith _ (three x) T' = _ from a, PMF.pure_map, PMF.map_comp]
      refine fun F F' _ hF => ?_
      rw [mean_map, mean_pure, one_mul, add_zero]
      exact le_mean _ fun w _ => hF _ _ ⟨(sentBy_agree al.2.2.1 (al.2.2.2.2.1 J' q) _ _ _).trans (congrArg (sentBy x _) (lk.rows _)),
        e.move jobs (fun _ _ => rfl) (b w).2 (by simp [Sum.Rec.after, q]) hr (b w).1 lk⟩
  · intro B j v y d J m m' T T' _ gd al hJ e
    have ex := e v.list.coin.1
    rw [hJ] at ex
    obtain ⟨r, y, hr, hy, lk⟩ := ex
    obtain ⟨fill, a, b⟩ := three_held hy
    simp only [Code.via, code₁, code₂, via_bind, via_map, via_guardsFor isRow h id id id id, pure_bind, one_in isStream h (k := .streams) trivial, via_three h,
      lawOf, _root_.Common.lawWith_map]
    rw [law_one hr, show lawWith _ (three _) T' = _ from a, PMF.pure_map, PMF.map_comp]
    refine fun F F' _ hF => ?_
    rw [mean_map, mean_pure, one_mul, add_zero]
    exact le_mean _ fun w _ => hF _ _ ⟨congrArg (only v) (link_close g ok al.2.2.1 (gd.jobs _ J hJ).1 (gd.jobs _ J hJ).2 lk j),
      e.move (fun _ _ => rfl) (fun _ _ => rfl) (b w).2 hJ hr (b w).1 lk⟩
  · intro B j v i J m m' T T' gd al hJ e
    have ex := e v.list.coin.1
    rw [hJ] at ex
    obtain ⟨r, y, hr, hy, lk⟩ := ex
    have w := gd.who v j al.1
    simp only [Code.via, code₁, code₂, late, via_bind, via_map, via_pure, one_in isStream h (k := .streams) trivial, one_in isRow h (k := .streams) trivial,
      one_in isRow h (k := .rows) trivial, lawOf, _root_.Common.lawWith_map, lawWith_seq, law_one hr, law_one hy.1, law_one hy.2.1, PMF.pure_map, PMF.pure_bind,
      lawWith_pure]
    exact .pure ⟨congrArg (· + _) (link_resp ok w.2.1 (gd.jobs _ J hJ).1 (gd.jobs _ J hJ).2 lk w.1 (lt_positions w.2.1 (.inr (.inr al.2)))), e⟩

end LargeFew.Wire.Fresh
