import Gyre.Records.Proof.ConcealShift
/-! # Shifting hidden keys: the reads of honest code -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay coupled_of_map)
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key}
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
/-- An encapsulation to `ek` in the shifted run: the key moves if it is the uniform key of a link. -/
def Shift.lift (δ : Shift p π) (z : Seeds p.N π) (ek : π.kem.EK) (y : π.kem.CT × Key) : π.kem.CT × Key :=
  (y.1, if secret z ek y.1 = some y.2 then y.2 + δ.U z ek y.1 else y.2)
/-- The key is the uniform key in both runs or in neither. -/
def Shift.Plain (δ : Shift p π) (z : Seeds p.N π) (ek : π.kem.EK) (y : π.kem.CT × Key) : Prop :=
  secret z ek y.1 = some y.2 ∨ secret (δ.seeds z) ek y.1 ≠ some y.2
theorem lift_link {ek ct K} (h : secret z ek ct = some K) : δ.lift z ek (ct, K) = (ct, K + δ.U z ek ct) := by simp [Shift.lift, h]
theorem lift_open {ek ct K} (h : secret z ek ct ≠ some K) : δ.lift z ek (ct, K) = (ct, K) := by simp [Shift.lift, h]
namespace Sim₂
theorem open_read {x : In p π} (hx : look 1 z keys True m x = pub x) (hx' : look 1 (δ.seeds z) (δ.drawn keys) True m' x = pub x) :
    Sim₂ δ z keys m m' P (Records.ask x) (Records.ask x) Eq :=
  ask (y := .inl x) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id (hx.trans (id_map _).symm) (hx'.trans (id_map _).symm)
    fun _ => rfl
/-- The key is the dealer's own, or the dealer is corrupt. -/
def Legit (keys : ℕ → Party p → Key) (k : Key) (sid : Batch p π) (i l : Party p) : Prop := i ∈ p.C ∨ drawn keys sid i l = some k
theorem kappa {k sid i l} (h : Legit keys k sid i l) :
    Sim₂ δ z keys m m' P (Records.ask (.kappa k sid i l)) (Records.ask (.kappa (k + δ.D sid i l) sid i l)) Eq := by
  rcases h with h | h
  · rw [D_corrupt h, add_zero]
    exact open_read (by simp [look, drawn_corrupt h]) (by simp [look, drawn_corrupt h])
  · exact ask (y := .inr (.kappa k sid i l)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) fun _ => rfl
theorem stream {k sid i l} (h : Legit keys k sid i l) :
    Sim₂ δ z keys m m' P (Records.ask (.stream k sid i l)) (Records.ask (.stream (k + δ.D sid i l) sid i l)) Eq := by
  rcases h with h | h
  · rw [D_corrupt h, add_zero]
    exact open_read (by simp [look, drawn_corrupt h]) (by simp [look, drawn_corrupt h])
  · exact ask (y := .inr (.stream k sid i l)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) fun _ => rfl
theorem tagKey {k sid i l} (h : Legit keys k sid i l) (h0 : i ∈ p.C → δ.dt sid i l = 0) :
    Sim₂ δ z keys m m' P (Records.ask (.tagKey k sid i l)) (Records.ask (.tagKey (k + δ.D sid i l) sid i l))
      fun (a b : Key) => b = a + δ.dt sid i l := by
  by_cases hi : i ∈ p.C
  · rw [D_corrupt hi, add_zero, h0 hi]
    exact (open_read (by simp [look, drawn_corrupt hi]) (by simp [look, drawn_corrupt hi]) (x := .tagKey k sid i l)).mono
      (fun _ => id) fun a b e => by simp [e]
  · have h := h.resolve_left hi
    exact ask (y := .inr (.tagKey k sid i l)) (fun (v : Key) => v - δ.dt sid i l) (fun _ => rfl)
      (unif_map_equiv (Equiv.subRight (δ.dt sid i l))) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) fun v => (sub_add_cancel (G := Key) v _).symm
theorem look_tag {z : Seeds p.N π} {keys m sid i l y a} {u : Key} {T : Tab₂ p π} (ha : drawn keys sid i l = some a)
    (e1 : T (.inr (.tagKey a sid i l)) = some u) :
    lawWith (ro law₂) (look 1 z keys True m (.tag u sid i l y)) T = ro law₂ (.inr (.tag 0 sid i l y)) T := by
  simp only [look, ha, true_or, if_true, priv, lawWith_call_seq, ro_some _ e1, PMF.pure_bind, lawWith_call]
theorem tag_own {sid i l y a} {u : Key} (ha : drawn keys sid i l = some a) :
    Sim₂ δ z keys m m' (fun t => t.2 (.inr (.tagKey a sid i l)) = some u)
      (Records.ask (.tag u sid i l y)) (Records.ask (.tag (u + δ.dt sid i l) sid i l y)) Eq := by
  intro t t' r h
  have b1 : t'.2 (.inr (.tagKey (a + δ.D sid i l) sid i l)) = some (u + δ.dt sid i l : Key) := by
    rw [r.2, back] at h
    obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [e1]
  simp only [Records.ask, lawWith_call, readerAt, under, lawWith_map, PMF.map_comp, look_tag ha h, look_tag (drawn_moved ha) b1]
  refine Coupled.map ((coupled_of_map (Rel := fun r r' => r = (r'.1, back δ z r'.2)) _
    (r.2 ▸ read_moved δ z (.inr (.tag 0 sid i l y)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) t'.2)
    fun _ _ => rfl).mono ?_ le_rfl le_rfl)
  rintro _ r' rfl
  exact .inl ⟨rfl, r.1, rfl⟩
/-- A tag under the tag key of a dealer's key. -/
theorem tag {k sid i l y} {g : Key → α} (h : Legit keys k sid i l) (h0 : i ∈ p.C → δ.dt sid i l = 0) : Sim₂ δ z keys m m' P
    (Records.ask (.tagKey k sid i l) >>= fun (u : Key) => g <$> Records.ask (.tag u sid i l y))
    (Records.ask (.tagKey (k + δ.D sid i l) sid i l) >>= fun (u : Key) => g <$> Records.ask (.tag u sid i l y)) Eq := by
  by_cases hi : i ∈ p.C
  · refine (tagKey h h0).any fun u _ e => ?_
    rw [e, h0 hi, add_zero]
    exact (open_read (x := .tag u sid i l y) (by simp [look, drawn_corrupt hi]) (by simp [look, drawn_corrupt hi])).map
      fun _ _ e => by rw [e]
  · refine (tagKey h h0).bind (P' := fun u t => t.2 (.inr (.tagKey k sid i l)) = some u)
      (fun _ _ _ _ r => runs_tagKey (h.resolve_left hi) r) fun u _ e => ?_
    subst e
    exact (tag_own (h.resolve_left hi)).map fun _ _ e => by rw [e]
theorem half {k sid i l} (h : Legit keys k sid i l) (h0 : i ∈ p.C → δ.dh sid i l = 0) :
    Sim₂ δ z keys m m' P (Records.ask (.half k sid i l)) (Records.ask (.half (k + δ.D sid i l) sid i l))
      fun (a b : Key) => b = a + δ.dh sid i l := by
  by_cases hi : i ∈ p.C
  · rw [D_corrupt hi, add_zero, h0 hi]
    exact (open_read (by simp [look, drawn_corrupt hi]) (by simp [look, drawn_corrupt hi]) (x := .half k sid i l)).mono (fun _ => id)
      fun a b e => by simp [e]
  · have h := h.resolve_left hi
    exact ask (y := .inr (.half k sid i l)) (fun (v : Key) => v - δ.dh sid i l) (fun _ => rfl)
      (unif_map_equiv (Equiv.subRight (δ.dh sid i l))) id id
      (by simp [look, h, priv]) (by simp [look, drawn_moved h, priv, moved]) fun v => (sub_add_cancel (G := Key) v _).symm
theorem mask_link {K ct sid i l κ} (h : secret z (sid.1.record.keys l) ct = some K) :
    Sim₂ δ z keys m m' P (Records.ask (.mask false K ct sid i l κ))
      (Records.ask (.mask false (K + δ.U z (sid.1.record.keys l) ct) ct sid i l κ)) fun (a b : Key) => a = b + δ.D sid i l :=
  ask (y := .inr (.mask false K ct sid i l κ)) (fun (v : Key) => v + δ.D sid i l) (fun _ => rfl)
    (unif_map_equiv (Equiv.addRight (δ.D sid i l))) id id
    (by simp [look, h, priv]) (by simp [look, secret_shift, h, priv, moved]) fun _ => rfl
theorem mask_spare {K ct sid i l κ} :
    Sim₂ δ z keys m m' P (Records.ask (.mask true K ct sid i l κ)) (Records.ask (.mask true K ct sid i l κ)) Eq :=
  open_read (by simp [look]) (by simp [look])
/-- A mask for a key of a dealer that is not shifted. -/
theorem mask_any {y sid i l κ} (h : δ.Plain z (sid.1.record.keys l) y) (h0 : δ.D sid i l = 0) :
    Sim₂ δ z keys m m' P (Records.ask (.mask false y.2 y.1 sid i l κ))
      (Records.ask (.mask false (δ.lift z (sid.1.record.keys l) y).2 y.1 sid i l κ)) Eq := by
  obtain ⟨ct, K⟩ := y
  by_cases k : secret z (sid.1.record.keys l) ct = some K
  · rw [lift_link k]
    exact (mask_link k).mono (fun _ => id) fun _ _ e => by rw [e, h0, add_zero]
  · rw [lift_open k]
    exact open_read (by simp [look, k]) (by simp [look, show _ ≠ some K from h.resolve_left k])
theorem give {y sid V i j} (h : δ.Plain z (sid.1.taker j) y) :
    Sim₂ δ z keys m m' P (Records.ask (.give y.2 y.1 sid V i j)) (Records.ask (.give (δ.lift z (sid.1.taker j) y).2 y.1 sid V i j)) Eq := by
  obtain ⟨ct, K⟩ := y
  by_cases k : secret z (sid.1.taker j) ct = some K
  · rw [lift_link k]
    exact ask (y := .inr (.give K ct sid V i j)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) id id
      (by simp [look, k, priv]) (by simp [look, secret_shift, k, priv, moved]) fun _ => rfl
  · rw [lift_open k]
    exact open_read (by simp [look, k]) (by simp [look, show _ ≠ some K from h.resolve_left k])
theorem deal {sid i w} : Sim₂ δ z keys m m' P (Records.ask (.deal sid i w)) (Records.ask (.deal sid i w)) Eq := open_read rfl rfl
theorem coin {sid V} : Sim₂ δ z keys m m' P (Records.ask (.coin sid V)) (Records.ask (.coin sid V)) Eq := open_read rfl rfl
theorem pad_open {k sid V G v i l} (h : i ∈ p.C ∨ l ∈ p.C) :
    Sim₂ δ z keys m m' P (Records.ask (.pad k sid V G v i l)) (Records.ask (.pad k sid V G v i l)) Eq := by
  refine open_read ?_ ?_ <;> rcases h with h | h <;> simp [look, drawn_corrupt h]
theorem look_pad {z : Seeds p.N π} {keys m k sid V G v i l a b} {u w : Key} {T : Tab₂ p π} (n : i ≠ l) (ha : drawn keys sid i l = some a)
    (hb : drawn keys sid l i = some b) (e1 : T (.inr (.half a sid i l)) = some u) (e2 : T (.inr (.half b sid l i)) = some w)
    (hk : k = u + w) : lawWith (ro law₂) (look 1 z keys True m (.pad k sid V G v i l)) T = ro law₂ (.inr (.pad k sid V G v i l)) T := by
  simp only [look, if_neg n, ha, hb, true_or, if_true, priv, lawWith_call_seq, ro_some _ e1, ro_some _ e2, PMF.pure_bind, if_pos hk,
    lawWith_call]
theorem pad_pair {sid V G v i l a b} {u w : Key} (n : i ≠ l) (ha : drawn keys sid i l = some a) (hb : drawn keys sid l i = some b) :
    Sim₂ δ z keys m m' (fun t => t.2 (.inr (.half a sid i l)) = some u ∧ t.2 (.inr (.half b sid l i)) = some w)
      (Records.ask (.pad (u + w) sid V G v i l)) (Records.ask (.pad (u + w + δ.dh sid i l + δ.dh sid l i) sid V G v i l)) Eq := by
  intro t t' r h
  have b1 {a sid i l u} (e : t.2 (.inr (.half a sid i l)) = some u) :
      t'.2 (.inr (.half (a + δ.D sid i l) sid i l)) = some (u + δ.dh sid i l : Key) := by
    rw [r.2, back] at e
    obtain ⟨y, e1, rfl⟩ := Option.map_eq_some_iff.1 e
    simp [e1]
  simp only [Records.ask, lawWith_call, readerAt, under, lawWith_map, PMF.map_comp, look_pad n ha hb h.1 h.2 rfl,
    look_pad n (drawn_moved ha) (drawn_moved hb) (b1 h.1) (b1 h.2) (k := u + w + δ.dh sid i l + δ.dh sid l i) (by abel)]
  refine Coupled.map ((coupled_of_map (Rel := fun r r' => r = (r'.1, back δ z r'.2)) _
    (r.2 ▸ read_moved δ z (.inr (.pad (u + w) sid V G v i l)) id (fun _ => (Option.map_id_fun ▸ rfl)) (PMF.map_id _) t'.2)
    fun _ _ => rfl).mono ?_ le_rfl le_rfl)
  rintro _ r' rfl
  exact .inl ⟨rfl, r.1, rfl⟩
/-! ## The service -/
theorem sign {i t} : Sim₂ δ z keys m m' P (Records.use (.sign i t)) (Records.use (.sign i t)) Eq := use fun _ => rfl
theorem enrol {i a} : Sim₂ δ z keys m m' P (Records.use (.enrol i a)) (Records.use (.enrol i a)) Eq := use fun _ => rfl
theorem key {b} : Sim₂ δ z keys m m' P (Records.use (.key b)) (Records.use (.key b)) Eq := use fun _ => rfl
theorem signedBy {enc : Text p π → Bytes} {i t s} : Sim₂ δ z keys m m' P (signedBy enc i t s) (signedBy enc i t s) Eq := by
  cases s with
  | none => exact pure rfl
  | some s => exact use fun _ => rfl
theorem uniform_shift (ap : z.Apart) (b c) :
    uniformKey True (δ.seeds z) b c = (uniformKey True z b c).map (· + δ.U z (z.kem b).1 c) := by
  rw [← secret_slot (z := δ.seeds z) ap, ← secret_slot ap]; exact secret_shift ..
theorem link (ap : z.Apart) {t b} : Sim₂ δ z keys m m' P (Records.use (.link t b)) (Records.use (.link t b))
    fun a a' => a' = a.map (δ.lift z (z.kem b).1) ∧ ∀ y ∈ a, δ.Plain z (z.kem b).1 y := by
  obtain ⟨K, hK⟩ := Option.isSome_iff_exists.1 (uniform_link (z := z) t b)
  have e : (δ.seeds z).link = z.link := rfl
  refine use' (fun _ => some ((z.link t b).1, K)) (fun _ => ?_) fun _ => ?_ <;>
    simp only [service, serveWith, e, uniform_shift ap, hK, Option.map_some, Option.getD_some]
  · rfl
  · rw [← secret_slot ap] at hK
    exact .inl ⟨by rw [lift_link hK], fun y hy => by cases hy; exact .inl hK⟩
theorem wrap {a ek} : Sim₂ δ z keys m m' P (Records.use (.wrap a ek)) (Records.use (.wrap a ek))
    fun r r' => r' = r.map (δ.lift z ek) ∧ ∀ y ∈ r, δ.Plain z ek y := by
  have one {y} {b : Book p.N π} (h : b.made a ek = some y) :
      (some y = (some y).map (δ.lift z ek) ∧ ∀ w ∈ some y, δ.Plain z ek w) ∨ Broken δ z b b := by
    obtain ⟨ct, K⟩ := y
    by_cases h0 : δ.U z ek ct = 0
    · refine .inl ⟨by simp [Shift.lift, h0], fun w hw => ?_⟩
      cases hw
      simpa [Shift.Plain, secret_shift, h0] using Classical.em _
    by_cases h1 : secret z ek ct = some K
    · exact .inr (.inl ⟨a, ek, _, h, h0, h1⟩)
    by_cases h2 : secret (δ.seeds z) ek ct = some K
    · exact .inr (.inr ⟨a, ek, _, h, h0, h2⟩)
    · exact .inl ⟨by rw [Option.map_some, lift_open h1], fun w hw => by cases hw; exact .inr h2⟩
  refine use' id (fun _ => id_map' _) fun b => ?_
  simp only [service, serveWith]
  refine lv_ite (fun _ => .inl ⟨rfl, nofun⟩) fun _ => ?_
  split
  · next y hy => exact one (by rw [Book.made, hy]; rfl)
  · exact lv_map _ fun y => one (by simp [Book.made])
theorem decaps (ap : z.Apart) {b c ek} (h : (z.kem b).1 = ek) : Sim₂ δ z keys m m' P (Records.use (.decaps b c)) (Records.use (.decaps b c))
    fun (a a' : Key) => a' = (δ.lift z ek (c, a)).2 ∧ δ.Plain z ek (c, a) ∧ ∀ K ∈ secret z ek c, a = K := by
  subst h
  cases hK : uniformKey True z b c with
  | none =>
    have k := (secret_slot ap b c).trans hK
    refine use' id (fun _ => ?_) fun _ => ?_ <;> simp only [service, serveWith, uniform_shift ap, hK, Option.map_none, Option.elim]
    · rfl
    · exact .inl ⟨by rw [lift_open (by simp [k])]; rfl, .inr (by simp [secret_shift, k]), by simp [k]⟩
  | some K =>
    have k := (secret_slot ap b c).trans hK
    refine use' (fun _ => K) (fun _ => ?_) fun _ => ?_ <;> simp only [service, serveWith, uniform_shift ap, hK, Option.map_some, Option.elim]
    · rfl
    · exact .inl ⟨by rw [lift_link k], .inl k, by simp [k]⟩
/-- The link keys differ, and the drawn keys are those of their slots. -/
def Slots (z : Seeds p.N π) (σ : Drawn p π) : Prop := z.Apart ∧ ∀ (b : Slot π) x, σ[b.val]? = some x → (z.kem b).1 = x.2.2
theorem linkTo {σ a i u ek} (h : Slots z σ) : Sim₂ δ z keys m m' P (linkTo σ a i u ek) (linkTo σ a i u ek)
    fun r r' => r' = r.map (δ.lift z ek) ∧ ∀ y ∈ r, δ.Plain z ek y := by
  rcases linkTo_cases σ a i u ek with ⟨g, b, x, c, rfl, -, e⟩ | ⟨-, e⟩ <;> rw [e]
  · rcases linkAt_cases u.2.2 i g b with e | ⟨_, -, e⟩ <;> rw [e]
    · exact pure ⟨rfl, nofun⟩
    · rw [← h.2 b x c]; exact link h.1
  · exact wrap
end Sim₂
end Gyre.Records
