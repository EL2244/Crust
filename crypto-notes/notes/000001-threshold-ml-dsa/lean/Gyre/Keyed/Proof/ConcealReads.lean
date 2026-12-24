import Gyre.Keyed.Proof.ConcealShift
/-! # Shifting hidden keys: the reads of honest code -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Function
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {T₀ : Tab₂ p π}
  {m m' : Mem p π} {P : Pocket p π → Prop}

theorem runs_grows {g} {c : Code p π α} {t a u} (h : (readerAt z keys g m).Runs c t a u) {w v} (e : t.2 w = some v) : u.2 w = some v := by
  have : ((a, u.1), u.2) ∈ (lawWith (ro law₂) (inside g z keys { m with book := t.1 } c) t.2).support := by
    rw [lawWith_inside]; exact (PMF.mem_support_map_iff ..).2 ⟨(a, u), h, rfl⟩
  exact table_grows _ this e
theorem runs_half {k sid i l t v u} (hd : drawn keys sid i l = some k) (h : (readerAt z keys 1 m).Runs (ask (.half k sid i l)) t v u) :
    u.2 (.inr (.half k sid i l)) = some v := by
  simp only [Reader.Runs, ask, lawWith_call, readerAt, under, look, hd, true_or, and_self, if_true, lawWith_map, priv] at h
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  cases e
  simp [(mem_ro _ hw).1]
theorem runs_tagKey {k sid i l t v u} (hd : drawn keys sid i l = some k) (h : (readerAt z keys 1 m).Runs (ask (.tagKey k sid i l)) t v u) :
    u.2 (.inr (.tagKey k sid i l)) = some v := by
  simp only [Reader.Runs, ask, lawWith_call, readerAt, under, look, hd, true_or, and_self, if_true, lawWith_map, priv] at h
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff ..).1 h
  obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  cases e
  simp [(mem_ro _ hw).1]
theorem D_corrupt {sid : Batch p π} {i l} (h : i ∈ p.C) : δ.D sid i l = 0 := if_pos h
theorem drawn_corrupt {sid : Batch p π} {i l} (h : i ∈ p.C) : drawn keys sid i l = none := if_pos h
theorem drawn_moved {sid : Batch p π} {i l k} (h : drawn keys sid i l = some k) :
    drawn (δ.drawn keys) sid i l = some (k + δ.D sid i l) := by rw [drawn_shift, h]; rfl
namespace Sim₂
theorem open_read {x : In p π} (hx : look 1 z keys True m x = pub x) (hx' : look 1 (δ.seeds z) (δ.drawn keys) True m' x = pub x)
    (zone : ¬ Zone z x) : Sim₂ δ z keys T₀ m m' P (Keyed.ask x) (Keyed.ask x) Eq :=
  ask (y := .inl x) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id (hx.trans (id_map _).symm) (hx'.trans (id_map _).symm)
    (fun _ hw e => zone (Sum.inl.inj e ▸ hw)) fun _ => rfl
/-- The key is the dealer's own, or the dealer is corrupt. -/
def Legit (keys : ℕ → Party p → Key) (k : Key) (sid : Batch p π) (i l : Party p) : Prop := i ∈ p.C ∨ drawn keys sid i l = some k
theorem kappa {k sid i l} (h : Legit keys k sid i l) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.kappa k sid i l)) (Keyed.ask (.kappa (k + δ.D sid i l) sid i l)) Eq := by
  rcases h with h | h
  · rw [D_corrupt h, add_zero]
    exact open_read (by simp [look, drawn_corrupt h]) (by simp [look, drawn_corrupt h]) fun z => z h
  · exact ask (y := .inr (.kappa k sid i l)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) (fun _ _ => nofun) fun _ => rfl
theorem stream {k sid i l} (h : Legit keys k sid i l) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.stream k sid i l)) (Keyed.ask (.stream (k + δ.D sid i l) sid i l)) Eq := by
  rcases h with h | h
  · rw [D_corrupt h, add_zero]
    exact open_read (by simp [look, drawn_corrupt h]) (by simp [look, drawn_corrupt h]) fun z => z h
  · exact ask (y := .inr (.stream k sid i l)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) (fun _ _ => nofun) fun _ => rfl
theorem tagKey {k sid i l} (h : Legit keys k sid i l) (h0 : i ∈ p.C → δ.dt sid i l = 0) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.tagKey k sid i l)) (Keyed.ask (.tagKey (k + δ.D sid i l) sid i l))
      fun (a b : Key) => b = a + δ.dt sid i l := by
  by_cases hi : i ∈ p.C
  · rw [D_corrupt hi, add_zero, h0 hi]
    exact (open_read (by simp [look, drawn_corrupt hi]) (by simp [look, drawn_corrupt hi]) (x := .tagKey k sid i l) fun z => z hi).mono
      (fun _ => id) fun a b e => by simp [e]
  · have h := h.resolve_left hi
    exact ask (y := .inr (.tagKey k sid i l)) (fun (v : Key) => v - δ.dt sid i l) (fun _ => rfl)
      (unif_map_equiv (Equiv.subRight (δ.dt sid i l))) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) (fun _ _ => nofun) fun v => (sub_add_cancel (G := Key) v _).symm
theorem look_tag {z : Seeds p.N π} {keys m sid i l y a} {u : Key} {T : Tab₂ p π} (ha : drawn keys sid i l = some a)
    (e1 : T (.inr (.tagKey a sid i l)) = some u) :
    lawWith (ro law₂) (look 1 z keys True m (.tag u sid i l y)) T = ro law₂ (.inr (.tag 0 sid i l y)) T := by
  simp only [look, ha, true_or, if_true, priv, lawWith_call_seq, ro_some _ e1, PMF.pure_bind, lawWith_call]
theorem tag_own {sid i l y a} {u : Key} (ha : drawn keys sid i l = some a) :
    Sim₂ δ z keys T₀ m m' (fun t => t.2 (.inr (.tagKey a sid i l)) = some u)
      (Keyed.ask (.tag u sid i l y)) (Keyed.ask (.tag (u + δ.dt sid i l) sid i l y)) Eq := by
  intro t t' r h
  have b1 : t'.2 (.inr (.tagKey (a + δ.D sid i l) sid i l)) = some (u + δ.dt sid i l : Key) := by
    rw [r.2.1, back] at h
    obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [e1]
  simp only [Keyed.ask, lawWith_call, readerAt, under, lawWith_map, PMF.map_comp, look_tag ha h, look_tag (drawn_moved ha) b1]
  refine Coupled.map ((coupled_on (coupled_of_map (Rel := fun r r' => r = (r'.1, back δ z r'.2)) _
    (r.2.1 ▸ read_moved δ z (.inr (.tag 0 sid i l y)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) t'.2)
    fun _ _ => rfl)).mono ?_ le_rfl le_rfl)
  rintro _ r' ⟨rfl, hs⟩
  refine ⟨rfl, r.1, rfl, fun w hw => ?_⟩
  have := (mem_ro _ hs).1
  dsimp only [comp] at this ⊢
  rw [this]
  simpa using r.2.2 w hw
/-- A tag under the tag key of a dealer's key. -/
theorem tag {k sid i l y} {g : Key → α} (h : Legit keys k sid i l) (h0 : i ∈ p.C → δ.dt sid i l = 0) : Sim₂ δ z keys T₀ m m' P
    (Keyed.ask (.tagKey k sid i l) >>= fun (u : Key) => g <$> Keyed.ask (.tag u sid i l y))
    (Keyed.ask (.tagKey (k + δ.D sid i l) sid i l) >>= fun (u : Key) => g <$> Keyed.ask (.tag u sid i l y)) Eq := by
  by_cases hi : i ∈ p.C
  · refine (tagKey h h0).any fun u _ e => ?_
    rw [e, h0 hi, add_zero]
    exact (open_read (x := .tag u sid i l y) (by simp [look, drawn_corrupt hi]) (by simp [look, drawn_corrupt hi]) fun z => z hi).map
      fun _ _ e => by rw [e]
  · refine (tagKey h h0).bind (P' := fun u t => t.2 (.inr (.tagKey k sid i l)) = some u)
      (fun _ _ _ _ r => runs_tagKey (h.resolve_left hi) r) fun u _ e => ?_
    subst e
    exact (tag_own (h.resolve_left hi)).map fun _ _ e => by rw [e]
theorem half {k sid i l} (h : Legit keys k sid i l) (h0 : i ∈ p.C → δ.dh sid i l = 0) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.half k sid i l)) (Keyed.ask (.half (k + δ.D sid i l) sid i l))
      fun (a b : Key) => b = a + δ.dh sid i l := by
  by_cases hi : i ∈ p.C
  · rw [D_corrupt hi, add_zero, h0 hi]
    exact (open_read (by simp [look, drawn_corrupt hi]) (by simp [look, drawn_corrupt hi]) (x := .half k sid i l) fun z => z hi).mono (fun _ => id)
      fun a b e => by simp [e]
  · have h := h.resolve_left hi
    exact ask (y := .inr (.half k sid i l)) (fun (v : Key) => v - δ.dh sid i l) (fun _ => rfl)
      (unif_map_equiv (Equiv.subRight (δ.dh sid i l))) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) (fun _ _ => nofun) fun v => (sub_add_cancel (G := Key) v _).symm
theorem mask_link {K ct sid i l κ} (hl : l ∉ p.C) (h : uniformKey p.C True z l ct = some K) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.mask false K ct sid i l κ)) (Keyed.ask (.mask false (K + δ.U z false l ct) ct sid i l κ))
      fun (a b : Key) => a = b + δ.D sid i l :=
  ask (y := .inr (.mask false K ct sid i l κ)) (fun (v : Key) => v + δ.D sid i l) (fun _ => rfl)
    (unif_map_equiv (Equiv.addRight (δ.D sid i l))) id id
    (by simp [look, h, hl, priv]) (by simp [look, uniformKey_shift δ z hl, h, hl, priv, moved]) (fun _ _ => nofun) fun _ => rfl
theorem mask_open {b K ct sid i l κ} (h : b = true ∨ l ∈ p.C ∨ uniformKey p.C True z l ct = none) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.mask b K ct sid i l κ)) (Keyed.ask (.mask b K ct sid i l κ)) Eq := by
  by_cases hl : l ∈ p.C
  · exact open_read (by simp [look, hl]) (by simp [look, hl]) fun z => z.2.1 hl
  · refine open_read ?_ ?_ ?_ <;> rcases h with h | h | h <;> simp_all [look, Zone, uniformKey_shift δ z hl]
theorem deal {sid i w} : Sim₂ δ z keys T₀ m m' P (Keyed.ask (.deal sid i w)) (Keyed.ask (.deal sid i w)) Eq := open_read rfl rfl id
theorem coin {sid V} : Sim₂ δ z keys T₀ m m' P (Keyed.ask (.coin sid V)) (Keyed.ask (.coin sid V)) Eq := open_read rfl rfl id
theorem pad_open {k sid V G v i l} (h : i ∈ p.C ∨ l ∈ p.C) :
    Sim₂ δ z keys T₀ m m' P (Keyed.ask (.pad k sid V G v i l)) (Keyed.ask (.pad k sid V G v i l)) Eq := by
  refine open_read ?_ ?_ fun z => h.elim z.1 z.2 <;> rcases h with h | h <;> simp [look, drawn_corrupt h]
theorem look_pad {z : Seeds p.N π} {keys m k sid V G v i l a b} {u w : Key} {T : Tab₂ p π} (n : i ≠ l) (ha : drawn keys sid i l = some a)
    (hb : drawn keys sid l i = some b) (e1 : T (.inr (.half a sid i l)) = some u) (e2 : T (.inr (.half b sid l i)) = some w)
    (hk : k = u + w) : lawWith (ro law₂) (look 1 z keys True m (.pad k sid V G v i l)) T = ro law₂ (.inr (.pad k sid V G v i l)) T := by
  simp only [look, if_neg n, ha, hb, true_or, if_true, priv, lawWith_call_seq, ro_some _ e1, ro_some _ e2, PMF.pure_bind, if_pos hk,
    lawWith_call]
theorem pad_pair {sid V G v i l a b} {u w : Key} (n : i ≠ l) (ha : drawn keys sid i l = some a) (hb : drawn keys sid l i = some b) :
    Sim₂ δ z keys T₀ m m' (fun t => t.2 (.inr (.half a sid i l)) = some u ∧ t.2 (.inr (.half b sid l i)) = some w)
      (Keyed.ask (.pad (u + w) sid V G v i l)) (Keyed.ask (.pad (u + w + δ.dh sid i l + δ.dh sid l i) sid V G v i l)) Eq := by
  intro t t' r h
  have b1 {a sid i l u} (e : t.2 (.inr (.half a sid i l)) = some u) :
      t'.2 (.inr (.half (a + δ.D sid i l) sid i l)) = some (u + δ.dh sid i l : Key) := by
    rw [r.2.1, back] at e
    obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [e1]
  simp only [Keyed.ask, lawWith_call, readerAt, under, lawWith_map, PMF.map_comp, look_pad n ha hb h.1 h.2 rfl,
    look_pad n (drawn_moved ha) (drawn_moved hb) (b1 h.1) (b1 h.2) (k := u + w + δ.dh sid i l + δ.dh sid l i) (by abel)]
  refine Coupled.map ((coupled_on (coupled_of_map (Rel := fun r r' => r = (r'.1, back δ z r'.2)) _
    (r.2.1 ▸ read_moved δ z (.inr (.pad (u + w) sid V G v i l)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) t'.2)
    fun _ _ => rfl)).mono ?_ le_rfl le_rfl)
  rintro _ r' ⟨rfl, hs⟩
  refine ⟨rfl, r.1, rfl, fun w hw => ?_⟩
  have := (mem_ro _ hs).1
  dsimp only [comp] at this ⊢
  rw [this]
  simpa using r.2.2 w hw
/-! ## The service -/
theorem sign {i t} : Sim₂ δ z keys T₀ m m' P (Keyed.use (.sign i t)) (Keyed.use (.sign i t)) Eq :=
  use id (fun _ => id_map' _) fun _ => rfl
theorem enrol {i a b} : Sim₂ δ z keys T₀ m m' P (Keyed.use (.enrol i a b)) (Keyed.use (.enrol i a b)) Eq :=
  use id (fun _ => id_map' _) fun _ => rfl
theorem signedBy {enc : Text p π → Bytes} {i t s} : Sim₂ δ z keys T₀ m m' P (signedBy enc i t s) (signedBy enc i t s) Eq := by
  cases s with
  | none => exact pure rfl
  | some s => exact use id (fun _ => id_map' _) fun _ => rfl
theorem link {i l} : Sim₂ δ z keys T₀ m m' P (Keyed.use (.link i l)) (Keyed.use (.link i l))
    fun a b => b = a.map fun c => (c.1, c.2 + δ.U z false l c.1) := by
  refine use (fun a => a.map fun c => (c.1, c.2 - δ.U z false l c.1)) (fun b => ?_) fun a => by cases a <;> simp
  simp only [service, serveWith]
  split
  · rfl
  next hi =>
  split
  · next hl =>
    have : (uniformKey p.C True z l (z.link i l).1).isSome := by
      rw [uniformKey, Option.isSome_map, List.find?_isSome]
      exact ⟨i, List.mem_finRange _, by simp [hi]⟩
    obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 this
    have e : (δ.seeds z).link = z.link := rfl
    simp [e, uniformKey_shift δ z hl, hK]
  · next hl => cases b.links l <;> simp [Shift.U, not_not.1 hl]
theorem decaps {l c} (hl : l ∉ p.C) : Sim₂ δ z keys T₀ m m' P (Keyed.use (.decaps l c)) (Keyed.use (.decaps l c))
    fun (a b : Key) => b = a + δ.U z false l c := by
  refine use (fun (a : Key) => a - δ.U z false l c) (fun b => ?_) fun a => by simp
  simp only [service, serveWith, if_neg hl, uniformKey_shift δ z hl]
  cases h : uniformKey p.C True z l c with
  | some K => simp
  | none =>
    have : owner z l c = none := by
      have b : uniformKey p.C True z l c = (owner z l c).map (z.uniform · l) := by simp only [uniformKey, owner]; congr!
      simpa [b] using h
    simp [Shift.U, this, Shift.seeds]
end Sim₂
end Gyre.Keyed
