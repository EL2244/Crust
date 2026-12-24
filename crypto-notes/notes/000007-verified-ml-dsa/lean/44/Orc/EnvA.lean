import Orc.Route
import Orc.Plant
import Orc.Hat
/-! Laws of the streams of ExpandA and SampleInBall, and tables made of groups of points. -/
namespace MlDsa.Orc
open Skel Skel.Prog Skel.Dist Classical
open Problems (Y Env Rho Mat Sb envLaw xaLaw matLaw bytesOf rhoBytes tab unifT unifNat)
open FinSum (univ)

theorem foldr_digits (n x : Nat) :
    (tab n fun i => x / 256 ^ i % 256).foldr (fun b a => b + 256 * a) 0 = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [tab, Nat.mod_one]
  | succ n ih =>
    have e : (tab (n + 1) fun i => x / 256 ^ i % 256) = x % 256 :: tab n fun i => x / 256 / 256 ^ i % 256 := by
      simp only [tab, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    rw [e, List.foldr_cons, ih, Nat.pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]
theorem rhoBytes_len (ρ : Rho) : (rhoBytes ρ).length = 32 := by simp [rhoBytes, tab]
theorem rho_decode (ρ : Rho) : (Fin.ofNat _ ((rhoBytes ρ).foldr (fun b a => b + 256 * a) 0) : Rho) = ρ := by
  have h : ρ.val < 256 ^ 32 := ρ.isLt
  apply Fin.ext
  rw [rhoBytes, foldr_digits, Nat.mod_eq_of_lt h]
  exact Nat.mod_eq_of_lt ρ.isLt
theorem rhoBytes_inj {ρ ρ' : Rho} (h : rhoBytes ρ = rhoBytes ρ') : ρ = ρ' := by rw [← rho_decode ρ, h, rho_decode]
theorem bytes_decode {n : Nat} (c : Fin n → Fin 256) : (fun j : Fin n => Fin.ofNat 256 ((bytesOf c).getD j 0)) = c :=
  funext fun i => by rw [Problems.PF.bytesOf_getD c i.isLt]; exact Fin.ext (Nat.mod_eq_of_lt (c i).isLt)
theorem bytesOf_small {n : Nat} (c : Fin n → Fin 256) : ∀ x ∈ bytesOf c, x < 256 := fun x hx => by
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
  exact (c i).isLt

section Tables
variable {X A G : Type}
theorem nodup_groups {P : G → List X} {gs : List G} (hg : gs.Nodup) (hn : ∀ g, (P g).Nodup)
    (hd : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g') : (gs.flatMap P).Nodup :=
  List.pairwise_flatMap.2 ⟨fun g _ => hn g, hg.imp fun {a b} (h : a ≠ b) x hx y hy (e : x = y) => h (hd a b x hx (e ▸ hy))⟩
theorem zip_map_self (l : List X) (f : X → A) : l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, ih]
theorem groups_graph (P : G → List X) (gs : List G) (f : X → A) :
    gs.flatMap (fun c => (P c).zip ((P c).map f)) = (gs.flatMap P).map fun x => (x, f x) := by
  simp only [zip_map_self, List.map_flatMap]
variable [DecidableEq X]
theorem look_graph (l : List X) (f : X → A) (τ : Table X A) (x : X) :
    look (l.map (fun x => (x, f x)) ++ τ) x = if x ∈ l then some (f x) else look τ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.cons_append, look, ih, List.mem_cons]
    by_cases h : a = x
    · subst h; simp
    · have h' : ¬ x = a := fun e => h e.symm
      simp only [h, h', if_false, false_or]
theorem look_groups_none {P : G → List X} {gs : List G} (F : G → List A) {x : X} (h : ∀ g, x ∉ P g) :
    look (gs.flatMap (fun c => (P c).zip (F c)) ++ []) x = none := by
  rw [List.append_nil]
  refine Classical.byContradiction fun hx => ?_
  obtain ⟨⟨a, b⟩, he, rfl⟩ := look_ne_none hx
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.1 he
  exact h g (List.of_mem_zip hg).1
end Tables

theorem prodF_map_all {J α β : Type} [DecidableEq J] {u : List J} (hn : u.Nodup) (hu : ∀ j, j ∈ u) (d : Dist α) (f : J → α → β)
    (a : J → α) (b : J → β) (G : (J → β) → Rat) :
    (prodF (fun j => d.map (f j)) b u).E G = (prodF (fun _ => d) a u).E fun v => G fun j => f j (v j) := by
  have := prodF_bind (fun _ => d) (fun j x => Dist.pure (f j x)) a b hn G
  rw [E_bind] at this
  refine this.trans (E_congr _ fun v => ?_)
  rw [Problems.PF.prodF_pure]
  simp only [hu, if_true]

/-- The 256 chunks that ExpandA reads, from a matrix and 16 strings. -/
def streamA (A : Mat) (ps : List Bytes) : List Y :=
  (List.range 16).flatMap fun n => chunks (plant (ps.getD n []) (hats A n)) 16

theorem zipWith_tab {α β γ : Type} (f : α → β → γ) (h : Nat → α) (b : β) (bs : List β) :
    List.zipWith f (tab bs.length h) bs = tab bs.length fun n => f (h n) (bs.getD n b) := by
  apply List.ext_getElem
  · simp [tab]
  · intro i h1 h2
    have hi : i < bs.length := by simpa [tab] using h2
    simp [tab, List.getD_eq_getElem?_getD, hi]

theorem law_entry : Eqv (iid (unif (univ Y)) 16)
    ((iid (unifNat 8380417) 256).bind fun vs => (octets 1024).map fun s => chunks (plant s vs) 16) := fun G => by
  rw [iid_chunks, E_bind, plant_law (64 * 16) 256]
  simp only [E_map]

theorem law_rho : Eqv (iid (unif (univ Y)) 256) (matLaw.bind fun A => (iid (octets 1024) 16).map (streamA A)) := fun G => by
  rw [show iid (unif (univ Y)) 256 = iid (unif (univ Y)) (16 * 16) from rfl, iid_mul, iid_congr law_entry 16,
    iid_bind (iid (unifNat 8380417) 256) (octets 1024) (fun vs s => chunks (plant s vs) 16), ← matLaw_hats, E_bind]
  refine E_congr _ fun A => ?_
  rw [E_map]
  refine E_congr_supp fun ps hp => ?_
  have l := (iid_supp hp).1
  have := zipWith_tab (fun vs s => chunks (plant s vs) 16) (hats A) [] ps
  rw [l] at this
  rw [this, streamA, List.flatMap_def]
  rfl

theorem law_xa (G : (Rho → List Y) → Rat) :
    (prodF (fun _ => iid (unif (univ Y)) 256) (fun _ => []) (univ Rho)).E G =
      xaLaw.E fun xa => padLaw.E fun pad => G fun ρ => streamA (xa ρ) (pad ρ) := by
  rw [prodF_congr (k' := fun _ => matLaw.bind fun A => (iid (octets 1024) 16).map (streamA A)) _ (fun _ _ => law_rho),
    prodF_bind (fun _ => matLaw) (fun _ A => (iid (octets 1024) 16).map (streamA A)) (fun _ _ _ => 0) _ FinSum.nodup_univ, E_bind]
  exact E_congr _ fun xa => prodF_map_all FinSum.nodup_univ FinSum.mem_univ _ (fun ρ => streamA (xa ρ)) _ _ G

theorem law_sb [DecidableEq (Fin 32 → Fin 256)] (G : ((Fin 32 → Fin 256) → List Y) → Rat) :
    (prodF (fun _ => iid (unif (univ Y)) 4) (fun _ => []) (univ (Fin 32 → Fin 256))).E G =
      (unifT Sb).E fun sb => G fun c => chunks (bytesOf (sb c)) 4 := by
  have e : Eqv (iid (unif (univ Y)) 4) ((unifT (Fin 256 → Fin 256)).map fun s => chunks (bytesOf s) 4) := fun G => by
    rw [iid_chunks, E_map, unifT_bytes 256 fun b => G (chunks b 4)]
  rw [prodF_congr (k' := fun _ => (unifT (Fin 256 → Fin 256)).map fun s => chunks (bytesOf s) 4) _ (fun _ _ => e),
    prodF_map_all FinSum.nodup_univ FinSum.mem_univ _ (fun _ s => chunks (bytesOf s) 4) (fun _ _ => 0),
    unifT_fun (ι := Fin 32 → Fin 256) (fun _ => 0)]
end MlDsa.Orc
