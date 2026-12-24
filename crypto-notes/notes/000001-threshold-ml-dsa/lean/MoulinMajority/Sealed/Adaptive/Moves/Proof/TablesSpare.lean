import MoulinMajority.Sealed.Adaptive.Moves.Proof.TablesKeeps
/-! # Spare keys are not read before a fall shows them, so they may be drawn again at each call -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (avg_swap avg_unif_set)
open MoulinMajority.Linking.Name (rest rest_ask rest_draw rest_ret avg_lazy_map avg_lazy_draw)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α Z A : Type} {V : Z → Type} {W : Gear G} {s : Trunk G} {x : Svc G}

abbrev Spares (G : Setup) := Party G × Party G → Dig
variable {κ : Spares G}
def rekey (s : Trunk G) (κ : Spares G) : Trunk G := { s with vault := { s.vault with keys := (κ, s.vault.keys.2) } }
/-- The fallen parties after the call. -/
def downed (s : Trunk G) : Svc G → List (Party G) | .fall j => s.vault.fallen ++ [j] | _ => s.vault.fallen
def Agree (F : List (Party G)) (κ κ' : Spares G) : Prop := ∀ p, OnBytes.Opened F p → κ p = κ' p
theorem find_congr {l : List α} {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.find?_cons, List.find?_cons, h a (.head _), ih fun b m => h b (.tail _ m)]
theorem spare_congr {k k' : Vault G} (f : k'.fallen = k.fallen) (a : Agree k.fallen k'.keys.1 k.keys.1) : Vault.spare k' = Vault.spare k := funext fun y => by
  rw [Vault.spare, Vault.spare, f]
  refine find_congr fun p m => ?_
  obtain ⟨i, d, u⟩ := List.mem_flatMap.1 m
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 u
  rw [a _ (pair_opened (.inl d))]
theorem Agree.down (a : Agree (downed s x) κ s.vault.keys.1) : Agree s.vault.fallen κ s.vault.keys.1 := fun p o => a p (by
  cases x <;> first | exact o | exact o.imp (List.mem_append_left _) (List.mem_append_left _))
theorem lock_rekey (a : Agree s.vault.fallen κ s.vault.keys.1) : lock (rekey s κ).vault = lock s.vault := by
  funext y u; rw [lock, lock, spare_congr (k := s.vault) (k' := (rekey s κ).vault) rfl a]
theorem pub_rekey (a : Agree s.vault.fallen κ s.vault.keys.1) : pub (rekey s κ).vault = pub s.vault := by
  funext y; cases y with
  | keyed y u => exact congrFun (congrFun (lock_rekey a) y) (.keyed u)
  | _ => rfl
theorem more_rekey (a : Agree s.vault.fallen κ s.vault.keys.1) : more (rekey s κ).vault = more s.vault := by
  funext y; cases y with
  | pad y rid n => exact congrFun (congrFun (lock_rekey a) y) (.pad rid n)
  | _ => rfl
theorem entered_rekey (i j o) : (rekey s κ).entered W i j o = rekey (s.entered W i j o) κ := by
  cases o with
  | none => rfl
  | some h =>
    by_cases c : ∃ z ∈ s.named, (z.i, z.j, z.h) = (i, j, h)
    · rw [entered_known W s c]; exact entered_known W _ c
    · rw [Trunk.entered, Trunk.entered, Chest.enter, Chest.enter, if_neg c, if_neg (by exact c)]; rfl
theorem key_rekey (a : Agree s.vault.fallen κ s.vault.keys.1) : key W (rekey s κ) = key W s := by
  funext i j o u
  have : (rekey s κ).found W i j o = s.found W i j o :=
    congrArg (fun t : Trunk G => o.bind fun h => t.named.find? fun z : Named G => (z.i, z.j, z.h) = (i, j, h)) (entered_rekey (W := W) (s := s) (κ := κ) i j o)
  rw [key, key, this, lock_rekey a]
theorem code_rekey (a : Agree (downed s x) κ s.vault.keys.1) : code W x (rekey s κ) = (fun r => (r.1, rekey r.2 κ)) <$> code W x s := by
  have b := a.down
  cases x with
  | ora | side | pk => rfl
  | ask y => rw [code, code, pub_rekey b, Functor.map_map]
  | more y => rw [code, code, more_rekey b, Functor.map_map]
  | fall j =>
    have e : (rekey s κ).store W j = s.store W j :=
      congrArg (fun f => ((f, s.vault.keys.2 j), _)) (funext fun k => a _ (pair_opened (.inl (List.mem_append_right _ (.head _)))))
    rw [code, code, e]
    by_cases f : j ∈ s.vault.fallen
    · rw [if_pos f, if_pos (by exact f)]; rfl
    · rw [if_neg f, if_neg (by exact f), Vault.fell, Vault.fell]; simp only [_root_.map_bind, map_pure]; rfl
  | wish i y =>
    rw [code, code]
    by_cases f : Refused s.vault i y
    · rw [if_pos f, if_pos (by exact f)]; rfl
    rw [if_neg f, if_neg (by exact f)]
    cases y with
    | cts | context | wide => rfl
    | old k y => rw [wishing, wishing, pub_rekey b, key_rekey b, Functor.map_map]; cases y <;> rfl
    | flow j h rid out R => simp only [wishing, pub_rekey b, key_rekey b, entered_rekey, _root_.map_bind, Functor.map_map]
    | send u t j =>
      rw [wishing, wishing, Chest.send, Chest.send, show (rekey s κ).sends = s.sends from rfl]
      cases s.sends.lookup (i, u, t, j) with
      | some => rfl
      | none =>
        refine congrArg (Prog.ask _) (funext fun m => congrArg Prog.ret ?_)
        by_cases d : j ∈ s.vault.fallen
        · simp only [if_pos d, if_pos (show j ∈ (rekey s κ).vault.fallen from d)]; rfl
        · simp only [if_neg d, if_neg (show j ∉ (rekey s κ).vault.fallen from d)]; rfl
/-- The game reads no spare key but those that falls have shown. -/
structure Way.Blind (c : Way G V A) : Prop where
  run : ∀ s κ a, c.run (rekey s κ) a = c.run s a
  pre : ∀ x s κ a, Agree (downed s x) κ s.vault.keys.1 → c.pre x (rekey s κ) a = c.pre x s a
variable {c : Way G V A} {ν : (z : Z) → PMF (V z)}
theorem host_rekey (b : c.Blind) (a : Agree (downed s x) κ s.vault.keys.1) (u : A) :
    c.host W x (rekey s κ, u) = (fun r => (r.1, rekey r.2.1 κ, r.2.2)) <$> c.host W x (s, u) := by
  simp only [Way.host, b.pre x s κ u a, b.run, code_rekey a, Hop.via_map, _root_.map_bind, Functor.map_map]
theorem host_after (u : A) : Leaves (fun r => After W s x r.2.1) (c.host W x (s, u)) :=
  leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_via (ends W s x) _) fun _ e => after_of e
theorem After.down {s'} (h : After W s x s') (i) : i ∈ s'.vault.fallen ↔ i ∈ downed s x := by
  cases x with
  | fall j => exact (h.fell j rfl i).trans (by simp [downed])
  | _ => rw [h.stand nofun]; rfl
/-- The spare keys of pairs that stand are those of κ. -/
def mix (s : Trunk G) (κ : Spares G) : Trunk G := rekey s fun p => if OnBytes.Opened s.vault.fallen p then s.vault.keys.1 p else κ p
theorem avg_piece {X : Type} [Fintype X] [Nonempty X] (f : X → X → X) (h : ∀ a b, f (f a b) (f b a) = a) (Φ : X → ℝ≥0∞) :
    avg (unif X) Φ = avg (unif X) fun a => avg (unif X) fun b => Φ (f a b) := by
  let e : X × X ≃ X × X := Function.Involutive.toPerm (fun p => (f p.1 p.2, f p.2 p.1)) fun p => by simp [h]
  have u (Ψ : X → X → ℝ≥0∞) : avg (unif X) (fun x => avg (unif X) (Ψ x)) =
      ∑' p : X × X, (Fintype.card X : ℝ≥0∞)⁻¹ * ((Fintype.card X : ℝ≥0∞)⁻¹ * Ψ p.1 p.2) := by
    simp only [avg, unif, PMF.uniformOfFintype_apply, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
  rw [u, ← e.tsum_eq]
  refine ((congrArg _ (funext fun x => (avg_const ..).symm)).trans (u fun x _ => Φ x)).trans (tsum_congr fun p => ?_)
  show _ = _ * (_ * Φ (f (f p.1 p.2) (f p.2 p.1))); rw [h]
variable (W c) in
/-- The game that draws the spare keys of standing pairs again at each call. -/
def Way.anew (x : Svc G) (s : Trunk G × A) : Prog Z V (x.Ans × Trunk G × A) := .draw (unif (Spares G)) fun κ => c.host W x (mix s.1 κ, s.2)
theorem rest_anew (b : c.Blind) {l : Bool → Trunk G × A → Bool} (e : ∀ y s κ a, l y (rekey s κ, a) = l y (s, a)) (p : Served G Bool) : ∀ s a T,
    avg (unif (Spares G)) (fun κ => rest ν (c.host W) l p (mix s κ, a) T) = rest ν (c.anew W) l p (s, a) T := by
  induction p with
  | ret y => intro s a T; simp only [rest_ret, mix, e, avg_const]
  | draw q k ih => intro s a T; simp only [rest_draw, ← ih]; exact avg_swap ..
  | ask x k ih =>
    intro s a T
    rw [rest_ask, Way.anew, avg_lazy_draw, avg_piece (fun κ κ' p => if OnBytes.Opened (downed s x) p then κ p else κ' p)
      fun _ _ => funext fun p => by split <;> simp [*]]
    refine congrArg _ (funext fun κ => ?_)
    simp only [← ih]
    rw [← avg_swap]
    refine congrArg _ (funext fun κ' => ?_)
    have d : downed (mix s κ) x = downed s x := by cases x <;> rfl
    rw [rest_ask, show mix s _ = rekey (mix s κ) _ from rfl, host_rekey b (fun p o => by rw [d] at o; dsimp only [mix, rekey]; rw [if_pos o]), avg_lazy_map]
    have same (y) (m : y ∈ (lazyT ν (c.host W x (mix s κ, a)) T).support) : rekey y.1.2.1 (fun p => if OnBytes.Opened s.vault.fallen p then s.vault.keys.1 p else
        if OnBytes.Opened (downed s x) p then κ p else κ' p) = mix y.1.2.1 κ' := by
      have h := leaves_of_path (host_after a) y m
      refine congrArg _ (funext fun p => ?_)
      have o : OnBytes.Opened y.1.2.1.vault.fallen p ↔ OnBytes.Opened (downed s x) p := d ▸ or_congr (h.down _) (h.down _)
      rw [if_congr o rfl rfl, h.keys, (ahead_both x).2]
      dsimp only [mix, rekey]
      by_cases u : OnBytes.Opened (downed s x) p
      · rw [if_pos u, if_pos u]
      · rw [if_neg u, if_neg u, if_neg fun w => u (by cases x <;> first | exact w | exact w.imp (List.mem_append_left _) (List.mem_append_left _))]
    exact le_antisymm (avg_le_avg fun y m => by rw [same y m]) (avg_le_avg fun y m => by rw [same y m])
theorem worth_anew (b : c.Blind) {l : Bool → Trunk G × A → Bool} (e : ∀ y s κ a, l y (rekey s κ, a) = l y (s, a)) (a : A) (B : Caller (Svc.Ans (G := G))) :
    c.worth W ν l a B = starts fun s => rest ν (c.anew W) l (B ()) (s, a) fun _ => none := by
  simp only [← rest_anew b e, Way.worth, starts]
  rw [avg_unif_set (X := Keys G) Prod.fst (fun k κ => (κ, k.2)) (fun _ _ => rfl) fun _ _ => rfl]
  refine congrArg _ (funext fun k => (avg_swap ..).trans (congrArg _ (funext fun x => congrArg _ (funext fun κ => ?_))))
  rw [show mix (first k x) κ = first (κ, k.2) x from congrArg (rekey _) (funext fun p => if_neg (by simp [OnBytes.Opened, first]))]
theorem plain_blind : (plain (G := G) true).Blind := ⟨fun _ _ _ => funext fun y => by cases y <;> rfl, fun x _ _ _ _ => by cases x <;> rfl⟩
theorem flagged_blind : (flagged (G := G)).Blind := ⟨fun _ _ _ => plain_blind.run .., fun x s κ a h => by
  cases x with
  | fall j =>
    have u : routed (rekey s κ).vault = routed s.vault := by
      funext a y; rw [routed, routed, spare_congr (k := s.vault) (k' := (rekey s κ).vault) rfl h.down]
    have v : routed { (rekey s κ).vault with fallen := (rekey s κ).vault.fallen ++ [j] } = routed { s.vault with fallen := s.vault.fallen ++ [j] } := by
      funext a y; rw [routed, routed, spare_congr (k := { s.vault with fallen := s.vault.fallen ++ [j] })
        (k' := { (rekey s κ).vault with fallen := (rekey s κ).vault.fallen ++ [j] }) rfl h]
    dsimp only [flagged]; rw [u, v]; rfl
  | _ => rfl⟩
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Veiled
