import Refine.OgiveGame.Proof.Score.Enter
import Refine.OgiveGame.Proof.Picks
/-! # The new stage -/
noncomputable section
namespace Refine.Ogive.Play.Scores
open Classical Finset Function Common
open Common.Hop
open Rust (le)
open _root_.Ogive (Hash Key Counts Listed below picks stream eval_picks)
open _root_.Ogive.Three (staged pieces veils count triple)
variable {Y : Three.Setup} {W : World Y} {i : Y.Party} {φ : Fns} {a : Pool} {l : Listing} {d : Hash}
  {L : Listed (Ogive.Three.After Y.Γ)} {P : Ogive.Three.Pool Y.Γ} {K : Keeper} {k : Kept Y}

theorem val_count (m : Y.Γ.ρ.Circle) (z : ℤ) : (((m.val : ℕ) + z) % Y.ρ.G).toNat = (m + (z : Y.Γ.ρ.Circle)).val := by
  have := ZMod.val_intCast (n := Y.Γ.ρ.G) ((m.val : ℕ) + z)
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at this
  exact (congrArg Int.toNat this).symm.trans (Int.toNat_natCast _)
/-- The counts of both own groups at an attempt of the list. -/
theorem counts_of (ha : PoolIs W i a L.pid P) {x y} (h : AttemptIs W i K k x y) (set : x.set = seats P.S) (c) :
    Y.ρ.count x.drawn[0]!.y c a.shares[0]! x.drawn[0]!.noise = eval W.g (count W.a.2 W.s P.S y c P.p) ∧
    Y.ρ.count x.drawn[1]!.y c a.shares[1]! x.drawn[1]!.noise = eval W.g (count W.a.2 W.s P.S y c (P.p + 2)) := by
  obtain ⟨Q, ⟨-, z, -, -, hz⟩, h1, -, -, -, -, h2, h3⟩ := h
  have eS : Q.S = P.S := seats_inj W.fit hz.set.1 ha.set.1 (h1.symm.trans set)
  have ep : Q.p = P.p := seated_injective ha.set.1 ((eS ▸ hz.set.2.2.2.2).trans ha.set.2.2.2.2.symm)
  rw [DrawnIs, eS, ep, ← h2] at h3
  have one {u : Fin 3} {e : Ogive.Drawn} (n1 : eval W.g (_root_.Ogive.nonce W.a.2 y.pid P.S y.toss y.j u) = some e.y)
      (n2 : ∃ ξ ∈ eval W.g (stream y.pid P.S u (.noise y.toss y.j)), ∀ y c X, Y.ρ.count y c X e.noise = Y.Γ.D.count ξ y c X) :
      Y.ρ.count e.y c (triple W.s P.S u) e.noise = eval W.g (count W.a.2 W.s P.S y c u) := by
    obtain ⟨ξ, n2, n3⟩ := n2
    simp only [count, eval_bind, eval_pure, n1, show eval W.g (stream y.pid P.S u (.noise y.toss y.j)) = some ξ from n2]
    exact n3 ..
  rw [ha.more.1]
  generalize x.drawn = v at h3
  rcases h3 with _ | ⟨⟨n1, n2, -⟩, _ | ⟨⟨n3, n4, -⟩, _ | _⟩⟩
  exact ⟨one n1 (n2 rfl), one n3 (n4 rfl)⟩

variable (W P L) in
/-- The stage that the model makes. -/
def made (d : Hash) (coin : Fin 3 → Key) (done n kit : ℕ) : Ogive.Three.Stage Y.Γ :=
  let places := eval W.g (picks W.a.2 W.t d L coin done n)
  ⟨places, kit, eval W.g (Ogive.Three.own P.p fun u => staged places fun m x => do
    pure ((← Ogive.Three.mask L.pid P.S P.more.named (kit + m) u) + (← count W.a.2 W.s P.S x.2.1 x.2.2.c u)))⟩
variable [S : Shake] {coin : Fin 3 → Key} {d₂ e pb : Hash} {n kit : ℕ}
/-- Steps 4 to 10 of the text against the model. -/
theorem entered (hS : S = shake W.g) (hφ : Reads φ 0 W.g) (ha : PoolIs W i a L.pid P) (att : List.Forall₂ (AttemptIs W i K k) l.attempts L.places)
    (set : ∀ x ∈ l.attempts, x.set = seats P.S) (mu : l.mu = L.mu) (len : L.places.length ≤ 64) (h1 : l.d1 = bits d) (h2 : l.coin = joined coin)
    (h3 : l.opened = bits d₂) (h4 : l.stage.d = bits e) (h5 : l.stage.pb = bits pb) (h6 : l.stage.called = 0) (h7 : l.slots = 0 ∧ l.chain = .new)
    (t1 : l.done + n ≤ L.places.length) (t2 : P.more.next ≤ kit) (t3 : kit + n ≤ P.more.count) :
    let y := enter φ (Y.group W.a W.t) a l n kit; let st := made W L P d coin l.done n kit; let s := st.places.length
    let e' := W.g (.inr (.inl (.stage e n kit (st.places.map (·.2.2.ctilde)))))
    let P' : Ogive.Three.Pool Y.Γ := { P with more.next := kit + s }
    PoolIs W i y.1 L.pid P' ∧ ListMore W { y.2 with last := .tested } d { L with more := ⟨pb, .scored coin d₂ e' (l.done + n) st⟩ } P' ∧
    y.2.stage.places = st.places.map (·.1) ∧ tables φ Y.ρ y.1 y.2 kit = Three.scoreBytes s
      (st.o P.p + eval W.g (veils L.pid P d₂ st.places kit P.p), eval W.g (veils L.pid P d₂ st.places kit (P.p + 2)),
        Ogive.Three.tables s P.p st.o (eval W.g (pieces L.pid P st))
          (eval W.g (Ogive.Three.own P.p fun u => stream L.pid P.S u (.stage e')))) := by
  intro y st s e' P'
  have hw : l.attempts.map (·.w) = L.places.map (·.w) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact att.imp fun _ _ ⟨_, h⟩ => h.2.2.2.2.2.1
  have pk := picks_is W.a W.t hφ hS h1 h2 mu hw t1 (by omega)
  set found := (List.range' l.done n).filterMap fun k => (l.pick φ (Y.group W.a W.t) k).map (k, ·) with ef
  have pk : List.Forall₂ (fun x y => x.1 = y.1 ∧ PickIs x.2 y.2.2 ∧ L.places[y.1]? = some y.2.1) found st.places := pk
  have ls : found.length = s := pk.length_eq
  have sn : s ≤ n := by rw [← ls]; exact (List.length_filterMap_le ..).trans (by simp)
  obtain ⟨-, -, k1, k2, k3, k4, k5⟩ := id ha.more
  have small (x) (hx : x ∈ st.places) : L.places[x.1]? = some x.2.1 := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact (pk.get (ls ▸ hj) hj).2.2
  have pl : found.map (·.1) = st.places.map (·.1) := by
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact pk.imp fun _ _ h => h.1
  have ct : found.flatMap (·.2.ctilde) = (st.places.map (·.2.2.ctilde)).flatten := by
    rw [List.flatMap_def]; congr 1
    rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact pk.imp fun _ _ h => h.2.1.1
  have kits : (upTo found.length fun m => a.kits[kit + m]!) = upTo s fun m => Three.kit W.g L.pid P.S P.more.named P.p (kit + m) := by
    rw [ls]; exact List.map_congr_left fun m hm => k4 _ (by omega) (by have := List.mem_range.1 hm; omega)
  have own (u) (hu : u ≠ P.p + 1) (m : Fin 64) (hm : m.val < s) : st.o u m = eval W.g (Ogive.Three.mask L.pid P.S P.more.named (kit + m) u) +
      (eval W.g (count W.a.2 W.s P.S st.places[m.val].2.1 st.places[m.val].2.2.c u) : ℤ) := by
    refine (congrFun ((ev_own W.g P.p _ u).trans (if_neg hu)) m).trans ?_
    exact (ev_staged ..).trans ((dif_pos hm).trans (by rw [eval_bind, eval_bind]; rfl))
  have stage : StageIs W.g L.pid P y.2.stage e' st := by
    refine ⟨?_, ⟨by omega, (List.length_map _).trans ls⟩, kits, ?_, fun u => funext fun m => ?_⟩
    · show φ.H .three "stage" [l.stage.d, le 2 n, le 2 kit, found.flatMap _] = _
      rw [h4, ct]
      refine hφ.1 (.stage e n kit _) (by omega) (by omega) (by rw [List.length_map]; omega) fun c hc => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact (pk.get (ls ▸ hj) hj).2.1.2.2
    · show upTo found.length _ = _
      rw [ls]
      refine (first_upTo (by omega) _ _ fun m hm => ?_).symm
      obtain ⟨f1, f2, f3⟩ := Tools.rel_get' pk (ls ▸ hm) hm
      obtain ⟨f4, f5⟩ := List.getElem?_eq_some_iff.1 f3
      have f6 : st.places[m.val].1 < l.attempts.length := att.length_eq ▸ f4
      obtain ⟨c1, c2⟩ := counts_of ha (Tools.rel_get' att f6 f4) (set _ (List.getElem_mem _)) st.places[m.val].2.2.c
      rw [own _ (ne_one _).1 m hm, own _ (ne_one _).2 m hm, ← f5, ← c1, ← c2, ← val_count, ← val_count, k4 _ (by omega) (by omega)]
      have f7 : found[m.val]! = found[m.val]'(ls ▸ hm) := getElem!_pos ..
      dsimp only
      rw [← ef, f7, f1, f2.2.1, getElem!_pos l.attempts _ f6]
      rfl
    · rw [below]
      split
      · rfl
      · refine (congrFun (ev_own W.g P.p _ u) m).trans ?_
        split
        · rfl
        · exact (ev_staged ..).trans (dif_neg ‹_›)
  have tb := tables_same (a := y.1) (l := y.2) (d₂ := d₂) hφ stage (links_of (a := a) ha) ha.set.2.2.2.1 h3 pl (fun x hx => by
    have := (List.getElem?_eq_some_iff.1 (small x hx)).1
    omega) (show kit ≤ 4096 by omega)
  refine ⟨⟨ha.names, ha.set, ha.counts, ha.links, ha.more.1, ha.more.2.1, ?_, k2, congrArg (kit + ·) ls, fun m m1 m2 => ?_, k5⟩,
    ⟨h7.1, h7.2, rfl, h2, h3, rfl, stage.d, h5, stage.len.1, pl, ?_, small, kits, stage.o, stage.zero, h6⟩, pl, tb⟩
  · exact (List.length_mapIdx ..).trans k1
  · have m1 : kit + found.length ≤ m := m1
    have m2 : m < a.kits.length := k1 ▸ m2
    rw [← k4 m (by omega) (k1 ▸ m2), getElem!_pos a.kits _ m2, getElem!_pos y.1.kits _ (show m < y.1.kits.length by simpa [y, enter] using m2)]
    exact (List.getElem_mapIdx ..).trans (if_neg fun c => Nat.not_lt.2 m1 c.2)
  · show List.Forall₂ _ (found.map _) _
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]; exact pk.imp fun _ _ h => h.2.1
end Refine.Ogive.Play.Scores
