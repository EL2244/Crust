import Frm.SelRfc
import Frm.SelGame
import Frm.SigCurve
import Frm.ArrWorld
import Frm.UovCond
namespace Frm.Pre.Lms
open Skel
variable {h p w : Nat} {V V' In In' HX HY : Type} (L : Lms h p w V In HX HY) (enc : V → V') (dec : V' → V) (msg : In' → In)
  (seeds : Dist (Fin (2 ^ h) → Fin p → V')) (rand : Dist V')
/-- The scheme L with its values written in V'. -/
def recode : Lms h p w V' In' HX HY where
  v0 := enc L.v0
  seeds := seeds
  rand := rand
  step j i s y := enc (L.step j i s (dec y))
  leaf j y := enc (L.leaf j fun i => dec (y i))
  node l r a b := enc (L.node l r (dec a) (dec b))
  num j := enc (L.num j)
  pt pk j α m := L.pt (dec pk) (dec j) (dec α) (msg m)
  dig := L.dig
def read (σ : LSig h p V') : LSig h p V := ⟨σ.j, dec σ.α, fun i => dec (σ.ys i), fun l => dec (σ.path l)⟩
variable {L enc dec} (h0 : dec (enc L.v0) = L.v0) (hs : ∀ j i s y, dec (enc (L.step j i s y)) = L.step j i s y)
  (hl : ∀ j y, dec (enc (L.leaf j y)) = L.leaf j y) (hn : ∀ l r a b, dec (enc (L.node l r a b)) = L.node l r a b)
include hs in
theorem recode_chain (j i) : ∀ n s y, dec ((L.recode enc dec msg seeds rand).chain j i s n y) = L.chain j i s n (dec y)
  | 0, _, _ => rfl
  | n + 1, s, y => by rw [chain, chain, recode_chain j i n]; exact congrArg _ (hs ..)
include hn in
theorem recode_climb (j) (a : Nat → V') {z} (hz : dec (enc z) = z) : ∀ l, (L.recode enc dec msg seeds rand).climb j a (enc z) l =
    enc (L.climb j (fun l => dec (a l)) z l) ∧ dec (enc (L.climb j (fun l => dec (a l)) z l)) = L.climb j (fun l => dec (a l)) z l
  | 0 => ⟨rfl, hz⟩
  | l + 1 => by
    obtain ⟨e, e'⟩ := recode_climb j a hz l
    rw [climb, climb, e]
    split <;> exact ⟨by simp only [recode, e'], hn ..⟩
include h0 hs hl hn in
theorem recode_top (σ : LSig h p V') (y : HY) {pk : V} (hk : dec (enc pk) = pk) :
    (L.recode enc dec msg seeds rand).top σ y = enc pk ↔ L.top (read dec σ) y = pk := by
  have c := recode_climb msg seeds rand hn σ.j (fun l => if e : l < h then σ.path ⟨l, e⟩ else enc L.v0)
    (hl σ.j fun i => L.chain σ.j i (L.dig y i) (w - L.dig y i) (dec (σ.ys i))) h
  have a : (fun l => dec (if e : l < h then σ.path ⟨l, e⟩ else enc L.v0)) = fun l => if e : l < h then dec (σ.path ⟨l, e⟩) else L.v0 :=
    funext fun l => by split; rfl; exact h0
  rw [a] at c
  have t : (L.recode enc dec msg seeds rand).top σ y = enc (L.top (read dec σ) y) := by
    refine Eq.trans ?_ c.1
    show climb _ _ _ (enc (L.leaf _ fun i => dec _)) _ = _
    simp only [recode_chain msg seeds rand hs]; rfl
  rw [t]
  exact ⟨fun e => c.2.symm.trans ((congrArg dec e).trans hk), congrArg enc⟩
end Frm.Pre.Lms

namespace Frm.Vec
open Skel Skel.Dist Arith Frm.Pre Frm.Arr Standards.Sp800186

/-- A value of 32 bytes as two elements of a prime field, one for each half. -/
abbrev Half := Zp P256.n
def enc (y : Nat) : Half × Half := (res _ (y / 2 ^ 128 % 2 ^ 128), res _ (y % 2 ^ 128))
def dec (v : Half × Half) : Nat := (v.1 : Fin _).val % 2 ^ 128 * 2 ^ 128 + (v.2 : Fin _).val % 2 ^ 128
theorem dec_enc (y : Nat) : dec (enc y) = y % 256 ^ 32 := by
  have n : 2 ^ 128 < P256.n := by decide
  simp only [dec, enc, res, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt (a := y / 2 ^ 128 % 2 ^ 128) (b := P256.n) (by omega), Nat.mod_eq_of_lt (a := y % 2 ^ 128) (b := P256.n) (by omega)]
  omega
/-- Byte strings, each written in one way. -/
abbrev Msg : Type := {m : Bytes // m.val < 256 ^ m.len}
/-- **LMS_SHA256_M32_H5 with LMOTS_SHA256_N32_W2 on a finite vector space**, with uniform chain starts and randomizers of 32 bytes. -/
noncomputable def lmsFin (I : Bytes) : Lms 5 133 3 (Half × Half) Msg Bytes Nat :=
  (lms I).recode enc dec (·.1) ((Unif.unifT (Fin (2 ^ 5) → Fin 133 → Fin (256 ^ 32))).map fun x j i => enc (x j i).val)
    ((Unif.unifT (Fin (256 ^ 32))).map fun α => enc α.val)

/-- **Its verifier is that of lms**, which is the verifier of RFC 8554 (rfc8554_verify), on each key and signature, and each value of
32 bytes is written in it. -/
theorem lmsFin_verify (I : Bytes) {pk : Nat} (hk : pk < 256 ^ 32) (m : Msg) (σ : LSig 5 133 (Half × Half)) :
    (lmsFin I).verify (enc pk) m σ = (lms I).verify pk m.1 (Lms.read dec σ) ∧ ∀ y, y < 256 ^ 32 → dec (enc y) = y := by
  have r : ∀ y, y < 256 ^ 32 → dec (enc y) = y := fun y l => (dec_enc y).trans (Nat.mod_eq_of_lt l)
  refine ⟨?_, r⟩
  have e : (lmsFin I).pt (enc pk) ((lmsFin I).num σ.j) σ.α m = (lms I).pt pk ((lms I).num σ.j) (dec σ.α) m.1 := by
    show I ++ ⟨4, dec (enc σ.j)⟩ ++ _ ++ _ ++ _ = I ++ ⟨4, σ.j⟩ ++ _ ++ _ ++ _
    have : I ++ ⟨4, dec (enc σ.j)⟩ = I ++ ⟨4, σ.j⟩ :=
      congrArg (fun z => (⟨I.len + 4, I.val * 256 ^ 4 + z⟩ : Bytes)) (by
        rw [dec_enc]; exact Nat.mod_mod_of_dvd _ (show 256 ^ 4 ∣ 256 ^ 32 by decide))
    rw [this]
  unfold Lms.verify
  rw [e]
  refine congrArg _ (funext fun y => congrArg _ (decide_eq_decide.2 (and_congr Iff.rfl ?_)))
  exact Lms.recode_top _ _ _ (r 0 (by decide)) (fun _ _ _ _ => r _ (sha_lt _)) (fun _ _ => r _ (sha_lt _))
    (fun _ _ _ _ => r _ (sha_lt _)) σ y (r pk hk)

/-- On bytes, it is the verifier that agrees with RFC 8554. -/
theorem lmsFin_bytes (pk σ : Bytes) (m : Msg) (t : pk.get 0 4 = 5 ∧ pk.get 4 4 = 2 ∧ σ.get 4 4 = 2 ∧ σ.get 4296 4 = 5) :
    (lmsFin ⟨16, pk.get 8 16⟩).verify (enc (pk.get 24 32)) m
      ⟨σ.get 0 4, enc (σ.get 8 32), fun i => enc (σ.get (40 + 32 * i) 32), fun l => enc (σ.get (4300 + 32 * l) 32)⟩ =
      lmsBytes pk m.1 σ := by
  have r : ∀ (a : Bytes) i, dec (enc (a.get i 32)) = a.get i 32 := fun a i => (dec_enc _).trans (Nat.mod_eq_of_lt (get_lt ..))
  rw [(lmsFin_verify _ (get_lt ..) _ _).1, lmsBytes, if_pos t]
  simp only [Lms.read, r]
/-- Different messages have different points of H, which is the premise of Lms.reuse. -/
theorem lmsFin_pt (I : Bytes) (pk q r) (a b : Msg) (e : (lmsFin I).pt pk q r a = (lmsFin I).pt pk q r b) : a = b := by
  obtain ⟨⟨la, va⟩, ha⟩ := a
  obtain ⟨⟨lb, vb⟩, hb⟩ := b
  obtain ⟨l, v⟩ := Bytes.mk.inj e
  obtain rfl : la = lb := Nat.add_left_cancel l
  obtain rfl : va = vb := by
    have := Nat.add_left_cancel v
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  rfl

theorem lists_tables {h p w : Nat} {V : Type} {u : List V} (hu : ∀ x, x ∈ u) : ∃ l : List (Pl h p w → V), Lists l := by
  obtain ⟨a, ha⟩ := lists_fun hu p
  obtain ⟨a, ha⟩ := lists_fun ha.2 (2 ^ h)
  obtain ⟨b, hb⟩ := lists_fun hu (w + 1)
  obtain ⟨b, hb⟩ := lists_fun hb.2 p
  obtain ⟨c, hc⟩ := lists_fun hu h
  obtain ⟨d, hd⟩ := lists_prod hu hu
  obtain ⟨d, hd⟩ := lists_prod hd.2 hc.2
  obtain ⟨d, hd⟩ := lists_prod hd.2 hb.2
  obtain ⟨d, hd⟩ := lists_prod hd.2 ha.2
  obtain ⟨l, n, k⟩ := exists_cover (d.map fun x (q : Pl h p w) => match q with
    | .seed j i => x.2 j i | .rand => x.1.1.1.1 | .idx => x.1.1.1.2 | .link i s => x.1.2 i s | .path l => x.1.1.2 l)
  exact ⟨l, n, fun t => k t (List.mem_map.2 ⟨((((t .rand, t .idx), fun l => t (.path l)), fun i s => t (.link i s)),
    fun j i => t (.seed j i)), hd.2 _, funext fun q => by cases q <;> rfl⟩)⟩
theorem tables_env {p : Nat} [FermatPrime p] (a : Arr) (hN : a.N < p) :
    ∃ (u : List (Pl 5 133 3 → Zp p × Zp p)) (E : Env a (Zp p) (Pl 5 133 3 → Zp p × Zp p) (Pl 5 133 3 → Zp p × Zp p)),
      Lists u ∧ E.Total ∧ (∀ l, E.eps l = ((p : Rat)⁻¹) ^ l) ∧ ∀ l, Mac.Indep (E.keys l) l := by
  obtain ⟨u, hu⟩ := lists_tables (h := 5) (p := 133) (w := 3) (mem_univ (α := Zp p × Zp p))
  have len : (univ (Zp p)).length = p := List.length_finRange
  obtain ⟨E, t, -, -, -, e, d⟩ := env_exists (K := Zp p) a ⟨nodup_univ, mem_univ⟩ (by rw [len]; exact hN) hu hu 0 0
  rw [len] at e
  exact ⟨u, E, hu, t, e, d⟩
/-- **Lms.dealt applies to it**, in each configuration of that theorem with fewer parties than the field has elements. Keys and
randomizers are drawn with probability 1. -/
theorem lmsFin_dealt (I : Bytes) {a : Arr} (hv : a.valid = true) (ho : a.cls.once = true) (hf : a.form ≠ .gated)
    (hd : a.cls.depthOne = false) (hN : a.N < P256.n) (W : World a) (n : Nat) {uY : List Nat} (hY : uY ≠ []) :
    let L := lmsFin I
    L.seeds.mass = 1 ∧ L.rand.mass = 1 ∧
    ∃ (u : List (Pl 5 133 3 → Half × Half)) (E : Env a Half (Pl 5 133 3 → Half × Half) (Pl 5 133 3 → Half × Half)),
      Lists u ∧ E.Total ∧ (∀ l, Mac.Indep (E.keys l) l) ∧ (∀ l, E.eps l = ((P256.n : Rat)⁻¹) ^ l) ∧ ∀ T,
      let s := Dl.onDealer W E (L.sel.src _ n) (Dl.preBorn (L.sel.two (Fin a.N)) mkS n) (L.sel.prg (Fin a.N)) uY u (fun e => (hf e).elim)
        fun e => (hf e).elim
      forge (target a W) true (Lms.vf L.verify) s.R T ≤
        L.euf L.verify uY (L.toEuf (toPre ((s.σ.comp (simPre (L.sel.prg _) (target a W) mkS n selSim)).absorb T))) + (err a E 0 + 0) := by
  have i : Nonempty (Fin (256 ^ 32)) := ⟨⟨0, Nat.pow_pos (by decide)⟩⟩
  obtain ⟨u, E, hu, t, e, d⟩ := tables_env (p := P256.n) a hN
  have k : ∀ {α β : Type} [FinT α] [Nonempty α] (f : α → β), ((Unif.unifT α).map f).mass = 1 := fun f =>
    (Unif.map_mass _ _).trans (Unif.unifT_mass _)
  exact ⟨by simp only [lmsFin, Lms.recode]; exact k _, by simp only [lmsFin, Lms.recode]; exact k _, u, E, hu, t, d, e,
    (lmsFin I).dealt _ hv ho hf hd W n (by simp only [lmsFin, Lms.recode, lms]; decide +kernel) E hY hu.1 hu.2 fun l _ _ => d l⟩

end Frm.Vec
