import Model.Lighter.StDef
import Model.Lighter.Ana
import Model.Lighter.GaPlant
import Model.Lighter.GaSim
import Model.Lighter.GaFlat
/-! One nonce is opened, tested and released. -/
namespace Lighter.Layer
open Skel Skel.Dist Skel.Prog Sig E2E Classical
attribute [local irreducible] unifNat draws prodF sumTo unif
variable {K : Layer} {sb : Ball} {A : Mat} {k : Key}
namespace Low
theorem take_mu (y : Y) (n : Nat) : (bytesOf (muAt y n)).take 55 = (bytesOf y).take 55 := by
  apply List.ext_getElem
  · simp [PF.bytesOf_length]
  · intro i h1 h2
    have hi : i < 55 := by simp [PF.bytesOf_length] at h1; omega
    simp [bytesOf, muAt, hi]
theorem pre_app (y μ : Y) (z : Bytes) : Pre55 y (bytesOf μ ++ z) ↔ Pre55 y (bytesOf μ) := by
  unfold Pre55
  rw [List.take_append_of_le_length (by rw [PF.bytesOf_length]; omega)]
theorem pre_mu (y : Y) (n : Nat) (z : Bytes) : Pre55 y (bytesOf (muAt y n) ++ z) := (pre_app y _ z).2 (take_mu y n)
theorem mu_inj {y : Y} {n n' : Nat} (h1 : n < 2 ^ 72) (h2 : n' < 2 ^ 72) {z z' : Bytes}
    (h : bytesOf (muAt y n) ++ z = bytesOf (muAt y n') ++ z') : n = n' := by
  have e := PF.bytesOf_inj (List.append_inj h (by rw [PF.bytesOf_length, PF.bytesOf_length])).1
  refine Ent.eq_of_digits 9 n n' (by omega) (by omega) fun i hi => ?_
  have := congrArg Fin.val (congrFun e ⟨55 + i, by omega⟩)
  have g : ¬ 55 + i < 55 := by omega
  simpa [muAt, g, Fin.ofNat] using this
def Has (τ : Table Bytes Y) : List Bytes → List Y → Prop
  | [], [] => True
  | x :: l, y :: ys => look τ x = some y ∧ Has τ l ys
  | _, _ => False
theorem has_plant : ∀ (l : List Bytes) (ys : List Y) (τ : Table Bytes Y), l.length = ys.length → l.Nodup → (∀ x ∈ l, look τ x = none) →
    Has (plant l ys τ) l ys
  | [], [], _, _, _, _ => trivial
  | [], _ :: _, _, h, _, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | x :: l, y :: ys, τ, h, hn, hx => by
    have hn' := List.nodup_cons.1 hn
    rw [plant, if_pos (hx x List.mem_cons_self)]
    refine ⟨SimA.plant_some l ys _ (by simp [look]), has_plant l ys _ (by simpa using h) hn'.2 fun z hz => ?_⟩
    have : ¬ x = z := fun e => hn'.1 (e ▸ hz)
    simp only [look, this, if_false]
    exact hx z (List.mem_cons_of_mem _ hz)
theorem plant_look (x : Bytes) (l : List Bytes) (ys : List Y) (τ : Table Bytes Y) :
    look (plant l ys τ) x = look τ x ∨ (look τ x = none ∧ x ∈ l) := by
  cases e : look τ x with
  | some v => exact Or.inl (SimA.plant_some l ys τ e)
  | none =>
    by_cases g : look (plant l ys τ) x = none
    · exact Or.inl g
    · rcases SimA.plant_new l ys τ g with g | g
      · exact absurd e g
      · exact Or.inr ⟨rfl, g⟩
theorem E_hashC' (x : Bytes) (σ : St) (G : Y × St → Rat) :
    ((hashC x).run (K.step sb A k) σ).E G = (lazy (MM.univ Y) σ.tbl x).E fun r => G (r.1, { σ with tbl := r.2 }) := by
  simp only [hashC, Prog.run, step, E_bind, E_map, E_pure]
theorem ask_known (σ : St) : ∀ (l : List Bytes) (ys : List Y) (G : List Y × St → Rat), Has σ.tbl l ys →
    ((askAll l).run (K.step sb A k) σ).E G = G (ys, σ)
  | [], [], G, _ => by simp only [askAll, run, E_pure]
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim
  | x :: l, y :: ys, G, h => by
    rw [askAll, E_run_bind, E_hashC', E_lazy_some h.1]
    show (((askAll l).map (y :: ·)).run (K.step sb A k) σ).E G = _
    rw [E_run_map, ask_known σ l ys _ h.2]
theorem get_put {σ : St} {i a : Nat} (hi : i < σ.blocks.length) (ha : a < 32) (p : Pre) : St.get (St.put σ i a p) i a = p := by
  simp [St.get, St.put, ha, List.getElem?_modify, List.getElem?_eq_getElem hi]
theorem get_put_ne (σ : St) (i : Nat) {a a' : Nat} (h : a' ≠ a) (p : Pre) : St.get (St.put σ i a p) i a' = St.get σ i a' := by
  unfold St.get St.put
  simp only [List.getElem?_modify]
  cases σ.blocks[i]? <;> simp [setAt, h]
theorem put_len (σ : St) (i a : Nat) (p : Pre) : (St.put σ i a p).blocks.length = σ.blocks.length := by simp [St.put]
theorem points_nodup (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (μ : Y) (w : Vq) : (K.points A μ w).Nodup := by
  have key : ∀ b, bitlength (K.m - 1) = b → 0 < K.m → K.m ≤ 2 ^ b → (K.points A μ w).Nodup := fun b hb h0 h1 => by
    unfold points
    refine List.pairwise_map.2 ((List.Pairwise.and_mem.1 (hF.2 A w).2).imp fun {ν ν'} h e => h.2.2 ?_)
    exact hA w ν ν' ((hK.2 A w).2 ν h.1) ((hK.2 A w).2 ν' h.2.1) (Ent.enc_inj K.toLevel hb
      (fun n => Nat.lt_of_lt_of_le (Ent.cand_lt h0 _ ν n) h1) (fun n => Nat.lt_of_lt_of_le (Ent.cand_lt h0 _ ν' n) h1) (List.append_cancel_left e))
  rcases hL.2.2.2.2.2.2.2 with ⟨h, _⟩ | h
  · have hm : K.m = 16 := by unfold Level.m; rw [h]
    exact key 4 (by rw [hm]; decide +kernel) (by omega) (by omega)
  · have hm : K.m = 44 := by unfold Level.m; rw [h]
    exact key 6 (by rw [hm]; decide +kernel) (by omega) (by omega)
theorem points_len (hF : K.Full) (μ : Y) (w : Vq) : (K.points A μ w).length = 32 := by
  unfold points; rw [List.length_map]; exact (hF.2 A w).1
theorem points_pre {μ : Y} {w : Vq} {x : Bytes} (h : x ∈ K.points A μ w) : ∃ z, x = bytesOf μ ++ z := by
  obtain ⟨ν, _, e⟩ := List.mem_map.1 h
  exact ⟨_, e.symm⟩
def Post (μ : Y) (i a : Nat) (L L' : St) : Prop := L'.stage = L.stage ∧ L'.blocks.length = L.blocks.length ∧ L'.used = μ :: L.used ∧
  (∀ x, (∀ z, x ≠ bytesOf μ ++ z) → look L'.tbl x = look L.tbl x) ∧ ∀ a', a' ≠ a → St.get L' i a' = St.get L i a'
theorem Post.put {μ : Y} {i a : Nat} {L L' : St} (h : Post μ i a L L') (p : Pre) : Post μ i a L (St.put L' i a p) :=
  ⟨h.1, (put_len ..).trans h.2.1, h.2.2.1, h.2.2.2.1, fun a' e => (get_put_ne _ _ e _).trans (h.2.2.2.2 a' e)⟩
theorem E_open {L : St} {i a : Nat} {R f x xa} (hg : St.get L i a = .fresh R f x xa) (μ : Y) (wa : Vq) (G : Ans × St → Rat) :
    (K.step sb A k L (.opn i a μ wa)).E G = (R.rounded f x xa).E fun y =>
      ((hashAll (K.points A μ fun i => K.abar A y i + wa i)).run (lazy (MM.univ Y)) L.tbl).E fun r => G (.w (K.abar A y),
        St.put { L with tbl := r.2, used := μ :: L.used } i a
          (.opened R x y (if (K.points A μ fun i => K.abar A y i + wa i).Nodup then K.select sb r.1 else none))) := by
  simp only [step, hg, E_bind, E_map]
theorem E_test {L : St} {i a : Nat} {R x y sel} (hg : St.get L i a = .opened R x y sel) {c : Two} (hc : K.Good c) (G : Ans × St → Rat) :
    (K.step sb A k L (.test i a c)).E G = (R.trial (R.expo k.s x c.1) (R.expo k.s x c.2)).E fun r =>
      G (.scalars r.1.1 r.1.2, St.put L i a (.tested y sel c r.2)) := by
  simp only [step, hg, hc, if_true, E_map]
theorem E_release {L : St} {i a : Nat} {y c j} (hg : St.get L i a = .tested y (some c) c j) (G : Ans × St → Rat) :
    (K.step sb A k L (.release i a)).E G = G (.out (K.outOf k.s y c j), St.put L i a .done) := by
  simp only [step, hg, if_true, E_pure, outOf]
theorem hash_eq' (l : List Bytes) (τ : Table Bytes Y) (G : List Y × Table Bytes Y → Rat) (h : l.length ≤ 32) :
    ((hashAll l).run (lazy (MM.univ Y)) τ).E G = (iid (unif (MM.univ Y)) 32).E fun ys => G (Pl.vals l ys τ, plant l ys τ) :=
  Pl.hash_eq l 32 τ (fun u τ => G (u, τ)) h
theorem fetch_le (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (y0 : Y) {L : St} {i a : Nat} (ha : a < 32) {R f x xa}
    (hg : St.get L i a = .fresh R f x xa) (hf : ∀ z, look L.tbl (bytesOf (muAt y0 (32 * i + a)) ++ z) = none) {g : Got → Rat} {G : Got × St → Rat}
    (h : ∀ u L', Post (muAt y0 (32 * i + a)) i a L L' → g u ≤ G (u, L')) :
    ((R.rounded f x xa).bind fun y => K.gotOf sb A k ⟨R, x, y, true⟩).E g ≤ ((K.fetch sb A y0 i a).run (K.step sb A k) L).E G := by
  have hi : i < L.blocks.length := get_lt (a := a) (by rw [hg]; nofun)
  generalize hμ : muAt y0 (32 * i + a) = μ at hf h
  simp only [fetch, hμ, run, E_bind]
  rw [E_open hg]
  refine E_mono _ fun y => ?_
  have hn := points_nodup hK hF hL hA μ fun i => K.abar A y i + 0
  have hl := points_len (A := A) hF μ fun i => K.abar A y i + 0
  have hp : ∀ x ∈ K.points A μ fun i => K.abar A y i + 0, ∃ z, x = bytesOf μ ++ z := fun x => points_pre
  generalize hq : (K.points A μ fun i => K.abar A y i + 0) = pts at hn hl hp
  have h0 : ∀ x ∈ pts, look L.tbl x = none := fun x hx => by obtain ⟨z, rfl⟩ := hp x hx; exact hf z
  simp only [hq, hn, if_true]
  rw [hash_eq' pts L.tbl _ (by omega)]
  unfold gotOf ysLaw
  rw [E_bind]
  refine E_mono_supp fun ys hy => ?_
  have hy := iid_length _ _ hy
  simp only []
  rw [Pl.vals_take pts ys _ hn h0, hl, List.take_of_length_le (by omega), E_run_bind,
    ask_known _ pts ys _ (has_plant pts ys L.tbl (by omega) hn h0)]
  have P0 : Post μ i a L { L with tbl := plant pts ys L.tbl, used := μ :: L.used } := ⟨rfl, rfl, rfl, fun x hx => by
    rcases plant_look x pts ys L.tbl with e | e
    · exact e
    · obtain ⟨z, e'⟩ := hp x e.2
      exact absurd e' (hx z), fun _ _ => rfl⟩
  have P1 := P0.put (.opened R x y (K.select sb ys))
  have g1 := get_put (σ := { L with tbl := plant pts ys L.tbl, used := μ :: L.used }) hi ha (.opened R x y (K.select sb ys))
  generalize St.put { L with tbl := plant pts ys L.tbl, used := μ :: L.used } i a (.opened R x y (K.select sb ys)) = L1 at P1 g1
  cases hs : K.select sb ys with
  | none => simp only [run, E_pure]; exact h _ _ P1
  | some c =>
    rw [hs] at g1
    simp only [run, E_bind, E_map]
    rw [E_test g1 (K.select_good sb hs)]
    refine E_mono _ fun r => ?_
    simp only [run, E_bind]
    rw [E_release (get_put (P1.2.1 ▸ hi) ha _)]
    simp only [run, E_pure]
    exact h _ _ ((P1.put _).put _)
def Post2 (y0 : Y) (i : Nat) (L L' : St) : Prop := L'.stage = L.stage ∧ L'.blocks.length = L.blocks.length ∧
  (∀ μ ∈ L'.used, μ ∈ L.used ∨ ∃ n, μ = muAt y0 n) ∧ ∀ x, (∀ a, a < 32 → ∀ z, x ≠ bytesOf (muAt y0 (32 * i + a)) ++ z) → look L'.tbl x = look L.tbl x
theorem turn_le (hK : K.Fit) (hF : K.Full) (hL : K.toLevel.Ok) (hA : K.Apart A) (y0 : Y) {i : Nat} (hi : i < 2 ^ 61) {R f} (x xa : Nat → Nat → Int) :
    ∀ (l : List Nat) (L : St) (g : List Got → Rat) (G : List Got × St → Rat), l.Nodup →
      (∀ a ∈ l, a < 32 ∧ St.get L i a = .fresh R f (x a) (xa a) ∧ ∀ z, look L.tbl (bytesOf (muAt y0 (32 * i + a)) ++ z) = none) →
      (∀ u L', Post2 y0 i L L' → g u ≤ G (u, L')) →
      (each (fun a => (R.rounded f (x a) (xa a)).bind fun y => K.gotOf sb A k ⟨R, x a, y, true⟩) l).E g
        ≤ ((inTurn (K.fetch sb A y0 i) l).run (K.step sb A k) L).E G
  | [], L, g, G, _, _, h => by
    simp only [each, inTurn, run, E_pure]
    exact h _ _ ⟨rfl, rfl, fun _ m => Or.inl m, fun _ _ => rfl⟩
  | a :: l, L, g, G, hn, hl, h => by
    have hn' := List.nodup_cons.1 hn
    obtain ⟨a1, a2, a3⟩ := hl a List.mem_cons_self
    rw [each, inTurn, E_bind, E_run_bind]
    refine fetch_le hK hF hL hA y0 a1 a2 a3 fun u L' P => ?_
    rw [E_map, E_run_map]
    refine turn_le hK hF hL hA y0 hi x xa l L' _ _ hn'.2 (fun b hb => ?_) fun v L'' Q => h _ _ ⟨Q.1.trans P.1, Q.2.1.trans P.2.1, fun μ m => ?_, fun z hz => ?_⟩
    · obtain ⟨b1, b2, b3⟩ := hl b (List.mem_cons_of_mem _ hb)
      have ne : b ≠ a := fun e => hn'.1 (e ▸ hb)
      refine ⟨b1, (P.2.2.2.2 b ne).trans b2, fun z => (P.2.2.2.1 _ fun z' e => ?_).trans (b3 z)⟩
      have := mu_inj (by omega) (by omega) e
      omega
    · rcases Q.2.2.1 μ m with m | m
      · rw [P.2.2.1] at m
        rcases List.mem_cons.1 m with m | m
        · exact Or.inr ⟨_, m⟩
        · exact Or.inl m
      · exact Or.inr m
    · exact (Q.2.2.2 z hz).trans (P.2.2.2.1 z (hz a a1))
end Low
end Lighter.Layer
