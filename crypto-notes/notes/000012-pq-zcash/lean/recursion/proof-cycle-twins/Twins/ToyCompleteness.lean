import Twins.ToyRare
import Twins.ExtractionStep
/-! Completeness: honest derivations of the toy are accepted, at any depth. -/
open Classical
noncomputable section
namespace LazyTwins
theorem call_ok {C V α} {B : C → Option V} {c v} {k : V → Prog C V α} (e : B c = some v) :
    run B (.call c k) = run B (k v) := by simp [e]
section
variable {T : Ty} (S : Sys T)
/-- a set of links with records that passes every test of a visit -/
def Sys.Filed (B : T.C → Option T.V) (X : List (Link T × T.Rec)) : Prop := ∀ x ∈ X,
  (∃ v, run B (S.ask none (.rcd x.1.id x.2)) = some v ∧ S.dg v = x.1.lam) ∧ x.1.v0 = S.ev x.2 x.1.xi ∧
  (∀ q ∈ S.pairs x.1.id x.2, ∃ w, B q.1 = some w ∧ S.ok q.2 w) ∧ ∀ l ∈ S.links x.1.id x.2, ∃ R, (l, R) ∈ X
variable {S}
theorem Sys.Filed.mono {B B' X} (m : ∀ c v, B c = some v → B' c = some v) (h : S.Filed B X) : S.Filed B' X :=
  fun x hx => let ⟨⟨v, a, b⟩, c, d, e⟩ := h x hx
    ⟨⟨v, run_mono m a, b⟩, c, fun q hq => let ⟨w, y, z⟩ := d q hq; ⟨w, m _ _ y, z⟩, e⟩
theorem Sys.visit_ok {B X Rs} (h : S.Filed B X) (f : ∀ x ∈ X, Rs x.1.lam = some x.2) (A ls)
    (m : ∀ l ∈ ls, ∃ R, (l, R) ∈ X) : run B (S.visit Rs A ls) = some () := by
  induction A, ls using Sys.visit.induct S Rs with
  | case1 A => simp [Sys.visit]
  | case2 A l ls e => obtain ⟨R, x⟩ := m l List.mem_cons_self; rw [f _ x] at e; cases e
  | case3 A l ls R e ih1 ih2 =>
    obtain ⟨R', x⟩ := m l List.mem_cons_self
    obtain rfl : R' = R := Option.some.inj ((f _ x).symm.trans e)
    obtain ⟨⟨v, a, b⟩, c, d, g⟩ := h _ x
    rw [Sys.visit]; simp only [e]
    refine run_bind_some.2 ⟨v, a, run_bind_some.2 ⟨(), run_test.2 ⟨b, c⟩, ?_⟩⟩
    have m' := fun l hl => m l (List.mem_cons_of_mem _ hl)
    split_ifs with i
    · refine run_bind_some.2 ⟨(), run_each.2 fun q hq => ?_, ih1 i fun l hl => (List.mem_append.1 hl).elim (g l) (m' l)⟩
      obtain ⟨w, y, z⟩ := d q hq
      simp [y, z]
    · exact ih2 m'
/-- the records, filed by digest -/
def file (X : List (Link T × T.Rec)) : Log T.G T.Rec := X.map fun x => (x.1.lam, x.2)
theorem Sys.TV_ok {B X u o R} (h : S.Filed B X) (f : ∀ x ∈ X, ∀ y ∈ X, x.1.lam = y.1.lam → x.2 = y.2)
    (a : run B (S.ver S.reg u) = some o) (t : S.True' u o.2) (m : (S.link u o.2, R) ∈ X) :
    run B (S.TV u (file X)) = some () := by
  refine run_bind_some.2 ⟨o, a, run_bind_some.2 ⟨(), run_test.2 t, Sys.visit_ok h (fun x hx => ?_) _ _ (by simpa using ⟨R, m⟩)⟩⟩
  cases e : get (file X) x.1.lam with
  | none => exact (get_none e x.2 (List.mem_map.2 ⟨x, hx, rfl⟩)).elim
  | some R =>
    obtain ⟨y, hy, z⟩ := List.mem_map.1 (get_mem e)
    obtain ⟨z1, z2⟩ := Prod.mk.inj z
    rw [← z2, f y hy x hx z1]
end
namespace Toy
open Sys
variable {K : Type} [Field K] {a : Par K} {D D' : L (T K)} {B : (T K).C → Option (K × K)}
def proj : L (T K) → List (C0 K × K × K)
  | [] => []
  | (.inl c, v) :: D => (c, v) :: proj D
  | (.inr _, _) :: D => proj D
/-- the log without its record calls -/
abbrev B0 (D : L (T K)) := get (lift (proj D))
def Sub (D D' : L (T K)) : Prop := ∀ c v, get D c = some v → get D' c = some v
theorem Sub.trans {E} (h : Sub D D') (g : Sub D' E) : Sub D E := fun c v e => g c v (h c v e)
theorem B0_inl (c) : B0 D (.inl c) = get D (.inl c) := by
  induction D with
  | nil => rfl
  | cons p D ih => rcases p with ⟨_ | _, v⟩ <;> simp_all [B0, proj, lift, LazyTwins.get]
theorem proj_mem {q} (h : q ∈ lift (proj D)) : q ∈ D ∧ ∃ c, q.1 = .inl c := by
  induction D with
  | nil => cases h
  | cons p D ih =>
    rcases p with ⟨_ | _, v⟩
    · rcases List.mem_cons.1 h with rfl | h
      exacts [⟨List.mem_cons_self, _, rfl⟩, ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩]
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩
theorem Sub.le (h : Sub D D') (c v) (e : B0 D c = some v) : get D' c = some v := by
  obtain ⟨_, rfl⟩ : ∃ x, c = .inl x := (proj_mem (get_mem e)).2
  exact h _ _ (B0_inl (D := D) _ ▸ e)
theorem Sub.b0 (h : Sub D D') (c v) (e : B0 D c = some v) : B0 D' c = some v := by
  obtain ⟨_, rfl⟩ : ∃ x, c = .inl x := (proj_mem (get_mem e)).2
  exact (B0_inl _).trans (h.le _ _ e)
theorem Sub.inl (h : Sub D D') {c v} (e : get D (.inl c) = some v) : B0 D' (.inl c) = some v := (B0_inl _).trans (h _ _ e)
theorem Sub.rfl : Sub D D := fun _ _ e => e
theorem key_ok (h : Sub (D0 a) D) (d) : run (B0 D) ((S a).key a.reg d) = some ((S a).ks d) := by
  have h1 := h.inl (c := .kdf a.reg false) (v := a.k1) (by simp [D0, LazyTwins.get])
  have h2 := h.inl (c := .kdf a.reg true) (v := a.k2) (by simp [D0, LazyTwins.get])
  rcases d with (_ | _) | _
  · exact call_ok h1
  · rfl
  · exact call_ok h2
/-- a proof in format -/
def nd (i : I) (root : K) (acc : Cl K) (lam v0 h : K) (x : K ⊕ K) (rt g w : K) : Node (T K) :=
  ⟨i, 0, root, acc, lam, v0, h, [.com rt, .one i 0 x lam], fun _ => [g, 0], fun _ => (w, [0])⟩
theorem ver_ok {i root acc lam v0 h x w k v1 v2 v3 v4 v5} (hk : run B ((S a).key a.reg (.inl (i = .hist))) = some k)
    (hx : run B ((S a).stm a.reg i 0 root acc) = some x) (h1 : B (.inl (.leaf k w)) = some v1)
    (h2 : B (.inl (.node k 0 v1.1 0)) = some v2) (h3 : B (.inl (.root k [v2.1, 0])) = some v3)
    (h4 : B (.inl (.step k 0 0 (.one i 0 x lam))) = some v4) (h5 : B (.inl (.step k 1 v4.1 (.com v3.1))) = some v5)
    (e : (if i = .hist then a.mu i else h) * w = v0) :
    run B ((S a).ver a.reg (nd i root acc lam v0 h x v3.1 v2.1 w)) = some (v5.1, [(.com v3.1, v5), (.one i 0 x lam, v4)]) := by
  have c : ∀ {c v}, B c = some v → run B (.call c .ret) = some v := fun e => by simp [e]
  refine run_bind_some.2 ⟨k, hk, run_bind_some.2 ⟨x, hx, run_bind_some.2 ⟨(), run_test.2 ⟨rfl, rfl⟩,
    run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨v4, c h4, rfl⟩⟩,
      run_bind_some.2 ⟨v5, c h5, rfl⟩⟩, run_bind_some.2 ⟨(), run_each.2 fun q hq => ?_,
      run_bind_some.2 ⟨(), run_test.2 ⟨w, rfl, e⟩, rfl⟩⟩⟩⟩⟩⟩
  obtain rfl := List.mem_singleton.1 hq
  exact run_bind_some.2 ⟨v3, c h3, run_bind_some.2 ⟨v2, run_bind_some.2 ⟨v1, c h1, c h2⟩, run_test.2 ⟨rfl, rfl, rfl⟩⟩⟩
theorem fcl_len (S : Sys (T K)) (h : ∀ i t h, (S.claims i t h).length ≤ 1) (ks hs) : (S.fcl ks hs).length ≤ 2 * ks.length := by
  unfold fcl
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (List.length_zip ▸ min_le_left _ hs.length))
  induction ks.zip hs with
  | nil => simp
  | cons k l ih => have := h k.1.1 k.1.2.2 k.2; simp only [List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢; omega
def fm (ks : List (Node (T K))) (out : Node (T K) → K × Ct (T K)) (g k : K) : Msg K :=
  .fld (ks.map fun c => (c.id, c.rk, (out c).1, c.h)) g k
def facc (a : Par K) (ks : List (Node (T K))) (out : Node (T K) → K × Ct (T K)) (ρ : K) : Cl K :=
  comb ρ ((S a).fcl (ks.map fun c => (c.id, c.acc, (out c).2)) (ks.map (·.h)))
theorem fold_ok {i root kids ks out π v w s} (l : ks.length ≤ 2) (hk : run B ((S a).key a.reg (.inr ())) = some (some a.k2))
    (h1 : B (.inl (.fp π)) = some w) (h2 : B (.inl (.fc 0)) = some v)
    (h3 : B (.inl (.step (some a.k2) 0 0 (fm ks out v.1 w.1))) = some s) :
    run B ((S a).fold i 0 ⟨a.reg, root, facc a ks out (s.2 + π), kids, [fm ks out v.1 w.1], 0, π⟩ ks out) = some () := by
  have c : ∀ {c v}, B c = some v → run B (.call c .ret) = some v := fun e => by simp [e]
  have t : kidsIn (fm ks out v.1 w.1) = ks.map fun c => (c.id, c.rk, (out c).1, c.h) := List.take_of_length_le (by simpa)
  refine run_bind_some.2 ⟨_, hk, run_bind_some.2 ⟨_, run_bind_some.2 ⟨_, rfl, run_bind_some.2 ⟨s, c h3, rfl⟩⟩,
    run_bind_some.2 ⟨some π, run_bind_some.2 ⟨v, c h2, run_bind_some.2 ⟨w, c h1,
      run_bind_some.2 ⟨(), run_test.2 ⟨rfl, (zero_add _).symm⟩, rfl⟩⟩⟩, run_test.2 ⟨?_, ?_, _, _, _, rfl, rfl, ?_, rfl⟩⟩⟩⟩
  · change (kidsIn (fm ks out v.1 w.1)).map _ = _
    rw [t, List.map_map]; rfl
  · change (kidsIn (fm ks out v.1 w.1)).map _ = _
    rw [t, List.map_map]; rfl
  · refine (fcl_len _ (fun i t h => ?_) _ _).trans (by simp; omega)
    change (if _ then _ else _ : List _).length ≤ 1
    split_ifs <;> simp
theorem cvF_cvF (w : Frame (T K)) : cvF (cvF w : Frame (ty K Unit Unit)) = w := by
  cases w; simp only [cvF, List.map_map]; congr; exact List.map_id _
end Toy
end LazyTwins
