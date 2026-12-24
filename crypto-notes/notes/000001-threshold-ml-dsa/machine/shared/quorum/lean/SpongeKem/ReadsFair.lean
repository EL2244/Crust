import SpongeKem.ReadsBox
/-! The guard on fair calls does not read the KEM. -/
namespace E2E.AO
open MM Fields Classical Skel E2E E2E.RO E2E.AK
variable {K : Kem1} (Z : Alt K) (cd : Codec)

def bC : Call Z.kem → Call K | .pub c => .pub c | .key k c => .key k (bK Z c)
def bQ : BQ Z.kem → BQ K
  | .hash x => .hash x | .ro c => .ro (bC Z c) | .ek p => .ek p | .hedge p => .hedge p | .derive h c => .derive h (bK Z c)
  | .enc a b c d e => .enc a b c d e | .encTo a b c d e => .encTo a b c d e | .dec p c => .dec p c | .pair a b c d e f g => .pair a b c d e f g
  | .eval h c => .eval h (bK Z c) | .check h c n t => .check h (bK Z c) n t | .vkey a b c d => .vkey a b c d
  | .seal a b c d e f => .seal a b c d e f | .sum a b => .sum a b | .mention y => .mention y | .tell h => .tell h
theorem bQ_tQ (q) : bQ Z (tQ Z q) = q := by
  cases q with
  | ro c => cases c <;> simp only [tQ, bQ, tC, bC, bK_tK]
  | _ => simp only [tQ, bQ, bK_tK]
theorem mem_hist {h : List (BQ K × BA K)} {q' a'} (m : (q', a') ∈ tT (tQ Z) (fA Z) h) : (bQ Z q', bA Z a') ∈ h := by
  obtain ⟨x, m, e⟩ := List.mem_map.1 m
  cases e
  rwa [bQ_tQ, bA_fA]
theorem hist_mem {h : List (BQ K × BA K)} {q a} (m : (q, a) ∈ h) : (tQ Z q, fA Z a) ∈ tT (tQ Z) (fA Z) h := List.mem_map.2 ⟨_, m, rfl⟩
theorem makers_t : ∀ h : List (BQ K × BA K), makers (tT (tQ Z) (fA Z) h) = (makers h).map (tQ Z)
  | [] => rfl
  | (q, a) :: h => by
    cases a <;> simp only [makers, List.map_append, ← makers_t h] <;> rfl
theorem kindAt_t (h : List (BQ K × BA K)) (n : Nat) : kindAt (tT (tQ Z) (fA Z) h) n = kindAt h n := by
  rw [kindAt, kindAt, makers_t, List.getElem?_map]
  cases (makers h)[n]? with
  | none => rfl
  | some q => cases q <;> first | rfl | exact congrArg (Option.map _) (makes_tK ..)
theorem chain_t (l : List (BQ K)) : ∀ f n, chain (l.map (tQ Z)) f n = (chain l f n).map fun x => (x.1, x.2.map (tK Z))
  | 0, _ => rfl
  | f + 1, n => by
    rw [chain, chain, List.getElem?_map]
    cases l[n]? with
    | none => rfl
    | some q =>
      cases q with
      | derive h c => simp only [Option.map_some, tQ, chain_t l f h, Option.map_map]; rfl
      | _ => rfl
theorem chain_iff (h : List (BQ K × BA K)) (a b : Nat) :
    chain (makers (tT (tQ Z) (fA Z) h)) 4 a = chain (makers (tT (tQ Z) (fA Z) h)) 4 b ↔ chain (makers h) 4 a = chain (makers h) 4 b := by
  rw [makers_t, chain_t, chain_t]
  exact Option.map_inj_right fun x y e => Prod.ext (congrArg (·.1) e) (map_inj (inj_K Z) _ _ (congrArg (·.2) e))
theorem fair_iff (h : List (BQ K × BA K)) (q : BQ K) : Fair cd (tT (tQ Z) (fA Z) h) (tQ Z q) ↔ Fair cd h q := by
  cases q with
  | derive k c => simp only [tQ, Fair, makes_tK, kindAt_t]
  | enc sv tk i j p =>
    simp only [tQ, Fair, kindAt_t, ne_eq, chain_iff]
    exact and_congr_right fun _ => and_congr ⟨fun x _ e _ m => x _ e _ (hist_mem Z m), fun x _ e _ m => x _ e _ (mem_hist Z m)⟩
      ⟨fun x _ e _ m => x _ e _ (hist_mem Z m), fun x _ e _ m => x _ e _ (mem_hist Z m)⟩
  | encTo sv tk i j e =>
    simp only [tQ, Fair, kindAt_t, ne_eq, chain_iff]
    exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun x _ e _ m => x _ e _ (hist_mem Z m), fun x _ e _ m => x _ e _ (mem_hist Z m)⟩
  | pair a b i j cx lo hi =>
    simp only [tQ, Fair, kindAt_t]
    exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr
      ⟨fun ⟨_, m⟩ => ⟨_, mem_hist Z m⟩, fun ⟨_, m⟩ => ⟨_, hist_mem Z m⟩⟩ ⟨fun ⟨p, m⟩ => ⟨p, mem_hist Z m⟩, fun ⟨p, m⟩ => ⟨p, hist_mem Z m⟩⟩
  | eval k c => simp only [tQ, Fair, kind_tK, kindAt_t]
  | check k c n t => cases c <;> simp only [tQ, tK, Fair, kindAt_t]
  | «seal» sk th i w m hs =>
    simp only [tQ, Fair, kindAt_t, makers_t, List.getElem?_map]
    refine and_congr_left fun _ => exists_congr fun l => ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
    have := congrArg (Option.map (bQ Z)) e
    rwa [Option.map_map, show bQ Z ∘ tQ Z = id from funext (bQ_tQ Z), Option.map_id] at this
  | _ => simp only [tQ, Fair, kindAt_t]
theorem fair_sim (T : BP K Bool) :
    SimK Z Eq ((T.via (fairE Z.enc cd) ([], {})).map Prod.fst) (((tp Z T).via (fairBox cd false) ([], {})).map Prod.fst) := by
  refine (Sim.via (I := fun t t' => t' = (tT (tQ Z) (fA Z) t.1, tI Z t.2)) (fun t t' q q' i r => ?_) (sim_tp Z T) rfl).map fun _ _ e => e.1
  subst i r
  refine .ite (fair_iff Z cd t.1 q) (fun _ => (box_sim Z cd t.2 q).map fun x y e => ?_) fun _ => .fail
  subst e
  exact ⟨(bA_fA ..).symm, rfl⟩
end E2E.AO
