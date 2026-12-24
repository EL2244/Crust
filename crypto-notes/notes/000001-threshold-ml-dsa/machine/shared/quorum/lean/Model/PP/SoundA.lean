import Model.PP.FactsPass
set_option linter.unusedSectionVars false
namespace E2E.PP.Snd
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay
open E2E.PE (Amt Sh Quiet mem_hon mem_cor nodup_of_sorted S_nodup)

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β} (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  simp only [List.flatMap]; rw [List.map_congr_left h]

structure Tk (R : Par) : Prop where
  m : R.task.m = R.places.length
  f : R.task.f = R.f
  κ : R.task.κ = R.kap
  w : R.task.w = R.S.length
  m128 : R.task.m ≤ 128
  k8 : R.task.k ≤ 8
section
variable {R : Par} (h : R.Ok) (k : R.pk)
include h k
theorem old_places {i : Id} (hi : i ∈ R.places) : i.val < 128 := by
  rcases List.mem_append.1 hi with x | x
  · exact h.S_old i x
  · exact (h.P_ok k).2.2.2 i x
theorem places_nodup : R.places.Nodup := nodup_of_sorted (h.P_ok k).2.2.1
theorem places_len : R.places.length ≤ 128 := by
  have := List.Nodup.length_le_of_subset (l₂ := List.range 128) ((places_nodup h k).map (f := Fin.val) fun _ _ x y => x (Fin.ext y))
    fun x hx => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (old_places h k hi)
  simpa using this
theorem tk : Tk R := by
  have p := h.P_ok k
  have hK := h.K_ok k.1
  have c : 1 ≤ R.f ∧ 1 ≤ R.kap ∧ 2 * (R.f + R.kap - 1) + 1 ≤ R.places.length ∧ 2 * R.f + 1 ≤ R.S.length ∧ R.K / 4 = 8 :=
    ⟨h.f_pos, p.1, p.2.1, h.S_len, by omega⟩
  have l := places_len h k
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Par.task, dif_pos c] <;> omega
theorem dist {p : Nat} [FermatPrime p] (hp : 256 < p) {l : List Id} (hl : l.Nodup) (hs : l ⊆ R.places) :
    Distinct (placePt : Id → Zp p) l := placePt_distinct hp hl (.inl fun _ hi => old_places h k (hs hi))
theorem in_cOld {i : Id} (hi : i ∈ R.places) (hc : R.C i = true) : i ∈ R.cOld := by
  have := old_places h k hi; simp [Par.cOld, Par.cor, hc, this]
theorem hon_ge {l : List Id} (hl : l.Nodup) (hs : l ⊆ R.places) : l.length ≤ (R.hon l).length + R.f := by
  have a := List.length_eq_countP_add_countP (l := l) R.C
  have b : (R.cor l).length ≤ R.cOld.length := List.Nodup.length_le_of_subset (hl.filter _) fun i hi =>
    in_cOld h k (hs (mem_cor.1 hi).1) (mem_cor.1 hi).2
  have c := h.S_cor
  simp only [Par.hon, Par.cor, ← List.countP_eq_length_filter] at b ⊢
  have e : l.countP (fun a => decide ¬ R.C a = true) = l.countP fun i => !R.C i := List.countP_congr fun _ _ => by simp
  omega
theorem lens : R.task.fb + 1 ≤ (R.hon R.places).length ∧ R.f + 1 ≤ (R.hon R.S).length ∧ R.f + 1 ≤ (R.hon R.D).length ∧
    R.task.wd ≤ (R.hon R.places).length ∧ R.task.fb + 1 ≤ R.places.length ∧ R.f + 1 ≤ R.D.length ∧ R.kap ≤ R.task.fb + 1 := by
  have z := tk h k
  have a := hon_ge h k (places_nodup h k) fun _ x => x
  have b := hon_ge h k (S_nodup h) S_sub
  have c := hon_ge h k (E2E.PE.D_nodup h) fun _ x => S_sub (D_subS k x)
  have d := E2E.PE.D_len h
  have e := h.S_len; have p := h.P_ok k; have := h.f_pos
  have := z.m; have := z.f; have := z.κ
  unfold Index.Task.fb Index.Task.wd; omega
end

theorem live_ok (R : Par) (cs : List Common) : R.task.Live (R.live cs) := by
  have n : ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1)).Nodup := List.nodup_range.filter _
  have l : R.task.K ≤ ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1)).length := by
    have a := List.length_eq_countP_add_countP (l := List.range R.task.Kc) fun x => decide (x ∈ (R.pDraw cs).1)
    have b : ((List.range R.task.Kc).filter fun x => decide (x ∈ (R.pDraw cs).1)).length ≤ (R.pDraw cs).1.length :=
      List.Nodup.length_le_of_subset (List.nodup_range.filter _) fun x hx => by simpa using (List.mem_filter.1 hx).2
    have c : (R.pDraw cs).1.length ≤ R.task.Ka := by
      unfold Par.pDraw; split
      · split
        · rename_i x; exact Nat.le_of_eq x.2.1
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    have e : (List.range R.task.Kc).countP (fun a => decide ¬ decide (a ∈ (R.pDraw cs).1) = true)
        = (List.range R.task.Kc).countP fun x => decide (x ∉ (R.pDraw cs).1) := List.countP_congr fun _ _ => by simp
    simp only [← List.countP_eq_length_filter, List.length_range] at a b ⊢
    unfold Index.Task.Kc at a b e ⊢; omega
  have g : ∀ i (hi : i < R.task.K), R.live cs i = ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1))[i]'(by omega) := fun i hi => by
    unfold Par.live; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  exact ⟨fun i hi => by rw [g i hi]; exact List.mem_range.1 (List.mem_filter.1 (List.getElem_mem _)).1,
    fun i j hi hj e => by rw [g i hi, g j hj] at e; exact (List.getElem_inj n).1 e⟩

structure ProgOk (R : Par) (cs : List Common) : Prop where
  ok : (R.lay cs).P.Ok (R.lay []).Φ
  prods : (R.lay cs).P.ReadsW (¬ Layout.isCoin R.task ·)
  nc : ∀ k g, ((R.lay cs).P.nc k g).on (¬ Layout.isCoin R.task ·) ∧ ((R.lay cs).P.td k g).on (¬ Layout.isCoin R.task ·)
  up : ∀ k, ((R.lay cs).P.up k).on (¬ Layout.isCoin R.task ·) ∧ ((R.lay cs).P.h1 k).on (¬ Layout.isCoin R.task ·) ∧
    ((R.lay cs).P.h2 k).on (¬ Layout.isCoin R.task ·)
  x0 : (R.lay cs).P.x0'.on (¬ Layout.isCoin R.task ·) ∧ (R.lay cs).P.y0'.on (¬ Layout.isCoin R.task ·)
  M1 : (R.lay []).Φ.M1 = R.task.M1
theorem tail129 : ∀ i ∈ (List.finRange 129).tail, 1 ≤ i.1 := by decide +kernel
theorem progOk {R : Par} (h : R.Ok) (k : R.pk) (cs : List Common) : ProgOk R cs := by
  have z := tk h k
  have n : ((List.finRange 129).tail.take R.task.m).Nodup :=
    ((List.nodup_finRange 129).sublist (List.tail_sublist _)).sublist (List.take_sublist _ _)
  have l : ((List.finRange 129).tail.take R.task.m).length = R.task.m := by have := z.m128; simp; omega
  have o : ∀ i ∈ (List.finRange 129).tail.take R.task.m, 1 ≤ i.1 := fun i hi => tail129 i (List.mem_of_mem_take hi)
  generalize (List.finRange 129).tail.take R.task.m = S at n l o
  have fm : R.task.f ≤ R.task.m := by have := R.task.hm; have := R.task.hκ; omega
  have c : (S.take R.task.f).Nodup ∧ (∀ i ∈ S.take R.task.f, 1 ≤ i.1) ∧ (S.take R.task.f).length = R.task.f :=
    ⟨n.sublist (List.take_sublist _ _), fun i hi => o i (List.mem_of_mem_take hi), by simp; omega⟩
  have m12 := R.task.M2_le z.m128
  have hu := Less.uspReal_ok R.task om
  have a := True'.lay_ok R.task z.m128 (H := S) n l o ⟨c.1, c.2.1, c.2.2, fun _ x y => absurd x y⟩
    ⟨c.1, c.2.1, c.2.2, fun _ x y => absurd (List.mem_of_mem_take x) y⟩ (live_ok R cs) (usp := (R.lay cs).usp)
    (fun t => ⟨(hu t).1, fun p hp x hx => by
      have := (hu t).2 p hp x hx
      generalize x.2 = y at this ⊢
      cases y <;> exact this⟩) (fun _ => IsPoly.zero _) (fun _ => IsPoly.zero _) (R.opened cs) (Par.uSum cs) (ς := 1)
    Field.zero_ne_one.symm 0 0 (γ2 := 0) (fun j h1 h2 e => XP.hom.ne_zero
      (nat_ne_zero (p := P) h1 (by have : P = 16291530649 := rfl; omega)) e.symm) (fun _ => 0) fun _ => 0
  have b := Layout.P_ok a.1 a.2.1 a.2.2
  have nc := Layout.noCoin a.1
  exact ⟨b, nc.1, nc.2.1, nc.2.2.1, nc.2.2.2, rfl⟩

theorem openSet_ok {G : List Id} (hG : G.Nodup) {dg : Nat} (h : dg + 2 ≤ G.length) (x : Nat) : Open G (openSet G dg x) dg := by
  have lt : ∀ j ∈ Index.run G.length x (G.length - dg - 1), j < G.length := fun j hj => ((Index.mem_run x (by omega)).1 hj).1
  have g : ∀ j (hj : j < G.length), G.getD j 0 = G[j] := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have len : (openSet G dg x).length = G.length - dg - 1 := by simp only [openSet, List.length_map, Index.run_length]
  refine ⟨hG, nodup_map_of_injOn _ (Index.run_nodup x (by omega)) fun a ha b hb e => ?_, fun y hy => ?_,
    fun e => by rw [e] at len; simp at len; omega, by omega⟩
  · rw [g a (lt a ha), g b (lt b hb)] at e
    exact (List.getElem_inj hG).1 e
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    rw [g j (lt j hj)]; exact List.getElem_mem _

section Move
variable {p : Nat} [FermatPrime p] (R : Par)
local notation "pt" => (placePt : Id → Zp p)
def H0 : List Id := (R.hon R.places).take R.task.wd
noncomputable def vinv (p : Nat) [FermatPrime p] : Nat → Id → Zp p :=
  if e : ∃ u, VInv (placePt : Id → Zp p) (H0 R) u then choose e else fun _ _ => 0
noncomputable def dU (c : Nat → Zp p) (ι : Nat) (a : Id) (x : Zp p) : Zp p :=
  spread (H0 R) (vinv R p) (fun g => c (R.task.wd * ι + g) * ell pt R.cOld x) a
noncomputable def amt (c : Nat → Zp p) : Amt (Zp p) := fun l a b ι =>
  if l = .point true ∧ ι < 2 ^ 22 then (if b ∈ R.S then dU R c ι a (pt b) else 0) else 0
variable {R} (h : R.Ok) (k : R.pk) (hp : 256 < p) (c : Nat → Zp p)
theorem dU_zero {ι : Nat} (hz : ∀ g, g < R.task.wd → c (R.task.wd * ι + g) = 0) (a : Id) (x : Zp p) : dU R c ι a x = 0 :=
  spread_zero _ _ (fun g hg => by
    rw [hz g (by simp only [H0, List.length_take] at hg; omega)]; grind) a
include h k
theorem amt_quiet : Quiet R.C (amt R c) := fun l a b n x => by
  unfold amt; split
  · rename_i y; split
    · rename_i hb
      rcases x with x | x | x
      · exact spread_out (H := R.hon R.places) (List.take_subset _ _) _ _ fun z => by rw [(mem_hon.1 z).2] at x; cases x
      · exact spread_zero _ _ (fun g _ => by rw [ell_pt _ (in_cOld h k (S_sub hb) x)]; grind) a
      · omega
    · rfl
  · rfl
theorem dU_poly (ι : Nat) (a : Id) : IsPoly (R.f + 1) (dU R c ι a) :=
  spread_isPoly _ _ (fun _ _ => ((ell_isPoly _ _).mono (by have := h.S_cor; omega)).smul _) a
include hp
theorem dU_sum (ι : Nat) {g : Nat} (hg : g < R.task.wd) (x : Zp p) :
    lsum R.places (fun a => pt a ^ g * dU R c ι a x) = c (R.task.wd * ι + g) * ell pt R.cOld x := by
  have n : (H0 R).Nodup := ((places_nodup h k).filter _).sublist (List.take_sublist _ _)
  have s : H0 R ⊆ R.places := fun _ y => (mem_hon.1 (List.take_subset _ _ y)).1
  have e := exists_vinv (dist h k hp n s)
  have l : (H0 R).length = R.task.wd := by have := (lens h k).2.2.2.1; simp only [H0, List.length_take]; omega
  exact spread_sum (places_nodup h k) n s (by unfold vinv; rw [dif_pos e]; exact choose_spec e) _ (by omega)
variable {st st' : Amt (Zp p)} {i : Id} (hs : Sh (fun _ => True) i (amt R c) st st')
include hs
theorem poly_mv {ι : Nat} (hι : ι < 2 ^ 22) (x : Zp p) :
    dealPoly pt R.S (openSet R.S R.f ι) i (fun b => st' (.point true) i b ι) x
      = dealPoly pt R.S (openSet R.S R.f ι) i (fun b => st (.point true) i b ι) x + dU R c ι i x := by
  rw [← dealPoly_move (dist h k hp (S_nodup h) S_sub) (openSet_ok (S_nodup h) (by have := h.S_len; have := h.f_pos; omega) ι) i _
    (dU_poly h k c ι i)]
  congr 1; funext b
  rw [hs _ trivial, if_pos (.inl rfl)]; simp only [amt, hι, and_self, if_true]
theorem corrs_mv {cnt : Nat} (hc : Index.cdiv cnt R.task.wd ≤ 2 ^ 22) :
    corrs pt R.S R.f R.task.wd cnt (st' (.point true)) i = corrs pt R.S R.f R.task.wd cnt (st (.point true)) i := by
  unfold corrs
  refine flatMap_congr' fun j hj => List.map_congr_left fun ι hι => ?_
  have hι : ι < 2 ^ 22 := Nat.lt_of_lt_of_le (List.mem_range.1 (List.mem_filter.1 hι).1) hc
  unfold corr
  dsimp only
  rw [poly_mv h k hp c hs hι, hs _ trivial, if_pos (.inl rfl)]
  simp only [amt, hι, and_self, if_true, hj]; grind
theorem pshare_mv (hi : i ∈ R.S) (cnt : Nat) (got : List (Zp p)) {n : Nat} (hn : n / R.task.wd < 2 ^ 22 ∨ c n = 0) :
    pshare pt R.places R.S R.f R.task.wd cnt (st' (.point true)) got i n
      = pshare pt R.places R.S R.f R.task.wd cnt (st (.point true)) got i n + c n * ell pt R.cOld (pt i) := by
  unfold pshare share
  by_cases hι : n / R.task.wd < 2 ^ 22
  · have s := dU_sum h k hp c (n / R.task.wd) (Nat.mod_lt n R.task.wd_pos) (pt i)
    rw [Nat.div_add_mod, lsum_split_at (places_nodup h k) (S_sub hi)] at s
    rw [poly_mv h k hp c hs hι, ← s, lsum_congr (g := fun a => pt a ^ (n % R.task.wd) * st (.point true) a i (n / R.task.wd)
      + pt a ^ (n % R.task.wd) * dU R c (n / R.task.wd) a (pt i)) (fun a _ => by
        dsimp only
        rw [hs _ trivial, if_pos (.inr rfl)]; simp only [amt, hι, and_self, if_true, hi]; grind), lsum_add]
    grind
  · have e : ∀ a b, st' (.point true) a b (n / R.task.wd) = st (.point true) a b (n / R.task.wd) := fun a b => by
      rw [hs _ trivial]; simp only [amt, hι, and_false, if_false]; split <;> grind
    simp only [e, hn.resolve_left hι]; grind
omit h k hp in
theorem other_mv {l : Lab} (hl : l ≠ .point true) : st' l = st l := by
  funext a b n; rw [hs _ trivial]; simp only [amt, hl, false_and, if_false]; split <;> grind
omit h k hp in
theorem low_mv {ι : Nat} (hz : ∀ g, g < R.task.wd → c (R.task.wd * ι + g) = 0) (a b : Id) :
    st' (.point true) a b ι = st (.point true) a b ι := by
  rw [hs _ trivial]; simp only [amt, dU_zero c hz]; repeat' split
  all_goals grind
end Move

end E2E.PP.Snd
