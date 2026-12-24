import Gyre.Keyed.Quantum.Proof.ShiftTest
/-! # Parts of honest code that read hidden values, in the two runs

A member's tags, a dealer's check of tags and a member's share of a pad read keys that the shift may move. The invariant says
that these keys are the dealers' keys, so each read is exact and the two runs read alike. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
open scoped BigOperators
variable {p : Setup} {π : Primitives} {α β : Type}
attribute [local irreducible] column

namespace Sim
variable {T T' : Table p π} {z z' : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {m m' : Mem p π}
  {P : Book p.N π → Log p π → Prop}
theorem dmapM {ι : Type} {f' : ι → Code p π β} {f : ι → Code p π α} (L : List ι) {R : β → α → Prop}
    (h : ∀ i ∈ L, Sim T T' z z' ν inlaid m m' P (f' i) (f i) fun a' a b l => R a' a ∧ P b l) :
    Sim T T' z z' ν inlaid m m' P (L.mapM f') (L.mapM f) fun v' v b l => List.Forall₂ R v' v ∧ P b l := by
  induction L with
  | nil => exact Sim.pure fun b l hb => ⟨.nil, hb⟩
  | cons a L ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine (h a List.mem_cons_self).bind fun a₁' a₁ b l ⟨r0, hb⟩ => ?_
    refine ((ih fun i hi => h i (List.mem_cons_of_mem _ hi)).mono (fun b₁ l₁ (e : b₁ = b ∧ l₁ = l) => e.1 ▸ e.2 ▸ hb) fun _ _ _ _ q => q).bind
      fun v' v b₂ l₂ ⟨rv, hb₂⟩ => Sim.pure fun b₃ l₃ (e : b₃ = b₂ ∧ l₃ = l₂) => ⟨.cons r0 rv, e.1 ▸ e.2 ▸ hb₂⟩
theorem dfoldlM {ι : Type} {f' : β → ι → Code p π β} {f : β → ι → Code p π β} (L : List ι) (a₀ : β)
    (h : ∀ a, ∀ i ∈ L, Sim T T' z z' ν inlaid m m' P (f' a i) (f a i) fun a' a b l => a' = a ∧ P b l) :
    Sim T T' z z' ν inlaid m m' P (L.foldlM f' a₀) (L.foldlM f a₀) fun a' a b l => a' = a ∧ P b l := by
  induction L generalizing a₀ with
  | nil => exact Sim.pure fun b l hb => ⟨rfl, hb⟩
  | cons i L ih =>
    rw [List.foldlM_cons, List.foldlM_cons]
    refine (h a₀ i List.mem_cons_self).bind fun a₁' a₁ b l ⟨e, hb⟩ => ?_
    subst e
    exact (ih a₁' fun a j hj => h a j (List.mem_cons_of_mem _ hj)).mono (fun b₁ l₁ (e : b₁ = b ∧ l₁ = l) => e.1 ▸ e.2 ▸ hb) fun _ _ _ _ q => q
/-- A read that leaves the book and the list. -/
theorem dask {x' x : In p π} {R : x'.Out → x.Out → Prop} (hx' : NotHash x') (hx : NotHash x)
    (h : ∀ b l, P b l → R (rd T' z' ν inlaid m' x') (rd T z ν inlaid m x)) :
    Sim T T' z z' ν inlaid m m' P (Typed.ask x') (Typed.ask x) fun a' a b l => R a' a ∧ P b l :=
  Sim.ask hx' hx fun b l hb => ⟨h b l hb, hb⟩
end Sim

section Facts
variable {T : Table p π} {z : Seeds p.N π} {ν : ℕ → Digest} {inlaid : Prop} {enc : Use × Digest → Bytes} {m : Mem p π}
  {l₀ : Log p π}
theorem Sound.dealer_keys (S : Sound T z ν inlaid enc m l₀) {sid : Digest} {i : Party p} {y : Proc p π}
    (hy : Dealer m.state sid i y) : (T.keys (sid, i)).1 = y.out := by
  obtain ⟨hm, hp, hs⟩ := hy
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hm
  have F := S.procs n y hn
  cases hb : y.batch with
  | none => rw [hb] at hs; cases hs
  | some b =>
    rw [hb] at hs; simp only [Option.map_some, Option.some.injEq] at hs
    have := (F.dealt b hb).1
    rw [← hs, ← hp]; exact (congrArg Prod.fst this).symm
theorem Sound.own_keys (S : Sound T z ν inlaid enc m l₀) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) : (T.keys (b.sid, x.party)).1 = x.out :=
  (congrArg Prod.fst ((S.procs n x hx).dealt b hb).1).symm
theorem Sound.member_keys (S : Sound T z ν inlaid enc m l₀) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) {i : Party p} {k : Key} (hi : i ∉ p.C) (hk : x.keys i = some k) :
    (T.keys (b.sid, i)).1 x.party = k := by
  obtain ⟨y, hy, e⟩ := (S.procs n x hx).keys b hb i hi k hk
  rw [S.dealer_keys hy, e]
end Facts

/-- No condition on the book and the list. -/
def Any (_ : Book p.N π) (_ : Log p π) : Prop := True

section Parts
variable {δ : Shift p} {z₀ : Seeds p.N π} {T : Table p π} {u : Party p → Party p → Key} {ν : ℕ → Digest} {inlaid : Prop}
  {enc : Use × Digest → Bytes} {m : Mem p π} {l₀ : Log p π} {P : Book p.N π → Log p π → Prop}
/-- The claim `Sim` for the tables and the shifted tables. -/
abbrev SimS (δ : Shift p) (z₀ : Seeds p.N π) (T : Table p π) (u : Party p → Party p → Key) (ν : ℕ → Digest) (inlaid : Prop)
    (m : Mem p π) := @Sim p π α β T (δ.table z₀ T) (withU z₀ u) (withU z₀ (δ.uni u)) ν inlaid m (δ.mem m)
/-- Code that touches no hidden value gives one value. -/
theorem plainE {c : Code p π α} (hc : PlainC c) : SimS δ z₀ T u ν inlaid m P c c fun a' a bk l => a' = a ∧ Any bk l :=
  (sim_plain δ z₀ T u ν inlaid m (δ.mem m) hc).mono (fun _ _ h => h) fun _ _ _ _ q => ⟨q, trivial⟩
/-- Code that gives one value, then related code. -/
theorem eqB {α' β' : Type} {c' c : Code p π α} {f' : α → Code p π β'} {f : α → Code p π α'} {P' : Book p.N π → Log p π → Prop}
    {Q : β' → α' → Book p.N π → Log p π → Prop} (h : SimS δ z₀ T u ν inlaid m P c' c fun a' a bk l => a' = a ∧ P' bk l) (k : ∀ a, SimS δ z₀ T u ν inlaid m Any (f' a) (f a) Q) :
    SimS δ z₀ T u ν inlaid m P (c' >>= f') (c >>= f) Q :=
  h.bind fun a' a _ _ q => by obtain ⟨rfl, -⟩ := q; exact (k a').mono (fun _ _ _ => trivial) fun _ _ _ _ q => q
/-- Code that gives one value, under two maps. -/
theorem eqM {α' β' : Type} {c' c : Code p π α} {f' : α → β'} {f : α → α'} {P' : Book p.N π → Log p π → Prop}
    {Q : β' → α' → Book p.N π → Log p π → Prop} (h : SimS δ z₀ T u ν inlaid m P c' c fun a' a bk l => a' = a ∧ P' bk l) (k : ∀ a bk l, Q (f' a) (f a) bk l) :
    SimS δ z₀ T u ν inlaid m P (f' <$> c') (f <$> c) Q :=
  h.map fun a' a _ _ q => by obtain ⟨rfl, -⟩ := q; exact k ..
/-- A tag on a key that is the dealer's key wherever the shift moves something. -/
theorem sim_tagAt {sid : Digest} {i l : Party p} {k : Key} (y : Digest)
    (ex : (δ.D sid i l ≠ 0 ∨ δ.dt (sid, i) l ≠ 0) → i ∉ p.C ∧ (T.keys (sid, i)).1 l = k) :
    SimS δ z₀ T u ν inlaid m P (do Typed.ask (.tag (← Typed.ask (.tagKey (k + δ.D sid i l) sid i l)) sid i l y))
      (do Typed.ask (.tag (← Typed.ask (.tagKey k sid i l)) sid i l y)) fun a' a bk l => a' = a ∧ P bk l := by
  refine (Sim.dask (x' := .tagKey (k + δ.D sid i l) sid i l) (x := .tagKey k sid i l)
    (R := fun a' a => a' = a + δ.dt (sid, i) l ∧ a = rd T (withU z₀ u) ν inlaid m (.tagKey k sid i l))
    trivial trivial fun _ _ _ => ⟨rd_move_tagKey δ z₀ T u ν inlaid m (δ.mem m) rfl ex, rfl⟩).bind fun tk' tk bk l₁ ⟨⟨e, etk⟩, hp⟩ => ?_
  refine (Sim.dask (x' := .tag tk' sid i l y) (x := .tag tk sid i l y) (R := Eq) trivial trivial fun _ _ _ =>
    rd_move_tag δ z₀ T u ν inlaid m (δ.mem m) e fun hd => ?_).mono
    (fun b₁ l₂ (e : b₁ = bk ∧ l₂ = l₁) => e.1 ▸ e.2 ▸ hp) fun _ _ _ _ q => q
  obtain ⟨hi, hkk⟩ := ex (.inr hd)
  refine ⟨hi, ?_⟩
  rw [etk, rd_tagKey, if_pos ⟨hi, hkk⟩, hkk]
/-- A tag of a member on its dealer's key. -/
theorem sim_tag (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (hL : δ.Live m) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) {l : Party p} {k : Key} (hk : x.keys l = some k) (y : Digest) :
    SimS δ z₀ T u ν inlaid m P (do Typed.ask (.tag (← Typed.ask (.tagKey (k + δ.D b.sid l x.party) b.sid l x.party)) b.sid l x.party y))
      (do Typed.ask (.tag (← Typed.ask (.tagKey k b.sid l x.party)) b.sid l x.party y)) fun a' a bk l => a' = a ∧ P bk l :=
  sim_tagAt y fun h => by
    have hl : l ∉ p.C := (hL.1 (b.sid, l) x.party (h.elim .inl fun h => .inr (.inl h))).1
    exact ⟨hl, S.member_keys hx hb hl hk⟩
/-- A member's tags. -/
theorem sim_tagsOn (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (hL : δ.Live m) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (y : Digest) :
    SimS δ z₀ T u ν inlaid m P (tagsOn (δ.proc x) b.sid y) (tagsOn x b.sid y) fun t' t bk l => t' = t ∧ P bk l := by
  unfold tagsOn
  rw [δ.proc_of_some hb]
  refine (Sim.each (Q := fun _ => Eq) fun l => ?_).mono (fun _ _ h => h) fun t' t _ _ q => ⟨funext q.1, q.2⟩
  dsimp only
  cases hk : x.keys l with
  | none => exact Sim.pure fun _ _ hp => ⟨rfl, hp⟩
  | some k =>
    simp only [Option.map_some, Option.elim_some]
    exact (sim_tag S hL hx hb hk y).map fun a' a _ _ q => ⟨congrArg some q.1, q.2⟩
/-- A dealer's check of its members' tags. -/
theorem sim_valid (S : Sound T (withU z₀ u) ν inlaid enc m l₀) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) (y : Party p → Digest) (τ : Proofs p π) :
    SimS δ z₀ T u ν inlaid m Any (valid enc (δ.proc x) b y τ) (valid enc x b y τ) fun v' v bk l => v' = v ∧ Any bk l := by
  unfold valid
  rw [δ.proc_of_some hb]
  refine Sim.map (Q₂ := fun v' v bk l => v' = v ∧ Any bk l) (Sim.each (Q := fun _ => Eq) fun i => ?_)
    fun v' v _ _ q => ⟨by rw [funext q.1], q.2⟩
  dsimp only
  split
  · rename_i a _
    have ex : (δ.D b.sid x.party i ≠ 0 ∨ δ.dt (b.sid, x.party) i ≠ 0) → x.party ∉ p.C ∧ (T.keys (b.sid, x.party)).1 i = x.out i :=
      fun _ => ⟨(S.procs n x hx).honest.1, by rw [S.own_keys hx hb]⟩
    exact (sim_tagAt (y i) ex).map fun a' a _ _ q => ⟨by rw [q.1], q.2⟩
  · exact plainE (PlainC.check ..)
  · exact Sim.pure fun _ _ hp => ⟨rfl, hp⟩
theorem Live.member (hL : δ.Live m) {a : Address p} {l : Party p} (h : δ.dk a l ≠ 0 ∨ δ.dt a l ≠ 0 ∨ δ.dh a l ≠ 0)
    {x : Proc p π} (hxm : x ∈ m.state.procs) (hp : x.party = a.2) (hb : x.batch.map (·.sid) = some a.1) : l ∉ p.C := fun hl =>
  (hL.1 a l h).2.2 hl |>.2 x hxm hp hb
/-- A member's share of the pads of a group. -/
theorem sim_part (S : Sound T (withU z₀ u) ν inlaid enc m l₀) (hL : δ.Live m) {n : ℕ} {x : Proc p π} {b : Batch p π}
    (hx : m.state.procs[n]? = some x) (hb : x.batch = some b) {G : Finset (Party p)}
    (hG : ∀ i ∈ G, i ≠ x.party → ∃ k, x.keys i = some k) {k : ℕ} (hk : k < p.N + 1) (d : Digest) (a : List Fq) :
    SimS δ z₀ T u ν inlaid m P (part (δ.proc x) b.sid d G k a) (part x b.sid d G k a) fun r' r bk l => r' = r ∧ P bk l := by
  have hj : x.party ∉ p.C := (S.procs n x hx).honest.1
  have hxm : x ∈ m.state.procs := List.mem_of_getElem? hx
  have hxb : x.batch.map (·.sid) = some b.sid := by rw [hb]; rfl
  unfold part
  rw [δ.proc_of_some hb]
  dsimp only
  refine Sim.dfoldlM _ _ fun acc i hi => ?_
  have hi' : i ∈ G.erase x.party := Finset.mem_toList.1 hi
  obtain ⟨ki, hki⟩ := hG i (Finset.mem_of_mem_erase hi') (Finset.ne_of_mem_erase hi')
  have hij : i ≠ x.party := Finset.ne_of_mem_erase hi'
  have own : (T.keys (b.sid, x.party)).1 i = x.out i := by rw [S.own_keys hx hb]
  have ex1 : (δ.D b.sid x.party i ≠ 0 ∨ δ.dh (b.sid, x.party) i ≠ 0) → x.party ∉ p.C ∧ (T.keys (b.sid, x.party)).1 i = x.out i :=
    fun _ => ⟨hj, own⟩
  have ex2 : (δ.D b.sid i x.party ≠ 0 ∨ δ.dh (b.sid, i) x.party ≠ 0) → i ∉ p.C ∧ (T.keys (b.sid, i)).1 x.party = ki := fun h => by
    have hi : i ∉ p.C := (hL.1 (b.sid, i) x.party (h.elim .inl fun h => .inr (.inr h))).1
    exact ⟨hi, S.member_keys hx hb hi hki⟩
  refine (Sim.dask (x' := .half (x.out i + δ.D b.sid x.party i) b.sid x.party i) (x := .half (x.out i) b.sid x.party i)
    (R := fun h' h => h' = h + δ.dh (b.sid, x.party) i ∧ h = rd T (withU z₀ u) ν inlaid m (.half (x.out i) b.sid x.party i))
    trivial trivial fun _ _ _ => ⟨rd_move_half δ z₀ T u ν inlaid m (δ.mem m) rfl ex1, rfl⟩).bind fun h1' h1 bk l₁ ⟨⟨e1, v1⟩, hp₁⟩ => ?_
  have e0 : ((x.keys i).map fun k => k + δ.D b.sid i x.party).getD 0 = (x.keys i).getD 0 + δ.D b.sid i x.party := by rw [hki]; rfl
  have ex2' : (δ.D b.sid i x.party ≠ 0 ∨ δ.dh (b.sid, i) x.party ≠ 0) → i ∉ p.C ∧ (T.keys (b.sid, i)).1 x.party = (x.keys i).getD 0 := by
    rw [hki]; exact ex2
  refine ((Sim.dask (x' := .half (((x.keys i).map fun k => k + δ.D b.sid i x.party).getD 0) b.sid i x.party)
    (x := .half ((x.keys i).getD 0) b.sid i x.party)
    (R := fun h' h => h' = h + δ.dh (b.sid, i) x.party ∧ h = rd T (withU z₀ u) ν inlaid m (.half ((x.keys i).getD 0) b.sid i x.party))
    trivial trivial fun _ _ _ => ⟨rd_move_half δ z₀ T u ν inlaid m (δ.mem m) e0 ex2', rfl⟩).mono
      (fun b₁ l₂ (e : b₁ = bk ∧ l₂ = l₁) => e.1 ▸ e.2 ▸ hp₁) fun _ _ _ _ q => q).bind fun h2' h2 bk₂ l₂ ⟨⟨e2, v2⟩, hp₂⟩ => ?_
  have pk1 : (T.pv (.half ((T.keys (b.sid, x.party)).1 i) b.sid x.party i) : Key) = h1 := by
    rw [v1, rd_half, if_pos ⟨hj, own⟩]; exact eq_of_heq (T.pv_congr (by rw [own]))
  have pk2 (hi : i ∉ p.C) : (T.pv (.half ((T.keys (b.sid, i)).1 x.party) b.sid i x.party) : Key) = h2 := by
    have e : (T.keys (b.sid, i)).1 x.party = (x.keys i).getD 0 := by rw [hki]; exact S.member_keys hx hb hi hki
    rw [v2, rd_half, if_pos ⟨hi, e⟩]; exact eq_of_heq (T.pv_congr (by rw [e]))
  have hk' : h1' + h2' = (h1 + h2) + δ.dh (b.sid, min i x.party) (max i x.party) + δ.dh (b.sid, max i x.party) (min i x.party) := by
    rw [e1, e2]
    rcases le_total i x.party with h | h
    · rw [min_eq_left h, max_eq_right h]; abel
    · rw [min_eq_right h, max_eq_left h]; abel
  have hi (h : δ.dh (b.sid, min i x.party) (max i x.party) ≠ 0 ∨ δ.dh (b.sid, max i x.party) (min i x.party) ≠ 0) : i ∉ p.C := by
    have a1 : δ.dh (b.sid, i) x.party ≠ 0 → i ∉ p.C := fun h => (hL.1 (b.sid, i) x.party (.inr (.inr h))).1
    have a2 : δ.dh (b.sid, x.party) i ≠ 0 → i ∉ p.C := fun h => Live.member hL (.inr (.inr h)) hxm rfl hxb
    rcases le_total i x.party with h' | h'
    · rw [min_eq_left h', max_eq_right h'] at h; exact h.elim a1 a2
    · rw [min_eq_right h', max_eq_left h'] at h; exact h.elim a2 a1
  have hx' : (δ.dh (b.sid, min i x.party) (max i x.party) ≠ 0 ∨ δ.dh (b.sid, max i x.party) (min i x.party) ≠ 0) →
      k < p.N + 1 ∧ min i x.party ≠ max i x.party ∧ min i x.party ∉ p.C ∧ max i x.party ∉ p.C ∧
        h1 + h2 = T.padKey b.sid (min i x.party) (max i x.party) := fun h => by
    have hi := hi h
    refine ⟨hk, ?_, ?_, ?_, ?_⟩
    · rcases le_total i x.party with h' | h'
      · rw [min_eq_left h', max_eq_right h']; exact hij
      · rw [min_eq_right h', max_eq_left h']; exact hij.symm
    · rcases le_total i x.party with h' | h'
      · rw [min_eq_left h']; exact hi
      · rw [min_eq_right h']; exact hj
    · rcases le_total i x.party with h' | h'
      · rw [max_eq_right h']; exact hj
      · rw [max_eq_left h']; exact hi
    · unfold Table.padKey
      rcases le_total i x.party with h' | h'
      · rw [min_eq_left h', max_eq_right h', pk1, pk2 hi, add_comm]
      · rw [min_eq_right h', max_eq_left h', pk1, pk2 hi]
  refine ((Sim.dask (x' := .pad (h1' + h2') b.sid (min i x.party) (max i x.party) d k)
    (x := .pad (h1 + h2) b.sid (min i x.party) (max i x.party) d k) (R := Eq) trivial trivial fun _ _ _ =>
    rd_move_pad δ z₀ T u ν inlaid m (δ.mem m) hk' hx').mono (fun b₁ l₃ (e : b₁ = bk₂ ∧ l₃ = l₂) => e.1 ▸ e.2 ▸ hp₂)
      fun _ _ _ _ q => q).bind fun y' y bk₃ l₃ ⟨ey, hp₃⟩ => ?_
  subst ey
  exact Sim.pure fun b₄ l₄ (e : b₄ = bk₃ ∧ l₄ = l₃) => ⟨rfl, e.1 ▸ e.2 ▸ hp₃⟩
end Parts
end Gyre.Keyed.Typed.Lifted
