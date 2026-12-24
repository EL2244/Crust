import Graupel.Adaptive.Whole.Proof.SumSound
/-! # Graupel under adaptive corruption: the coins of a sum are fresh, and a corruption writes them -/
noncomputable section
namespace Graupel.Falls.Sums
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up (Reads still maskOf yields_mask yields_forges val_yields)
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open scoped ENNReal
variable {k : Kind}
attribute [local irreducible] each

theorem Kind.use_ne (k : Kind) : k.use ≠ .unlock := by cases k <;> nofun
theorem places_law (y : Family k) : (each 128 fun j => (y.place j).law) =
    (unif (Party → Fin k.n → NoiseBytes)).map fun u j => k.coins (u j) := by
  cases k <;> exact (Lock.unif_each ..).symm.trans (PMF.map_id _).symm
/-- The table T of the real game, against the table T', the written coins W, the strings K and the vectors l, where P
marks the points that are taken and C the corrupted parties. -/
structure Core (P : Place → Prop) (C : Finset Party) (T T' W : Tab Place.Ans) (K : Place → Option Key) (l : List Given) : Prop where
  free : ∀ z, ¬ P z → T z = T' z ∧ W z = none ∧ K z = none ∧ (z.j ∉ C → T z = none)
  given : ∀ a ∈ l, ∀ j ∈ a.H, j ∉ C ∧ T (a.y.place j) = some (a.k.coins (a.u j)) ∧ P (a.y.place j)
  noise : ∀ z, P z → z.u ≠ .unlock → (z.j ∈ C ∧ (T z).isSome ∧ W z = T z) ∨ ∃ a ∈ l, z.j ∈ a.H ∧ a.y.place z.j = z
  keys : ∀ j s x, P ⟨j, s, .unlock, x⟩ → W ⟨j, s, .unlock, x⟩ = none ∧ ∃ k, K ⟨j, s, .unlock, x⟩ = some k ∧ T ⟨j, s, .unlock, x⟩ = some k
variable {P P' : Place → Prop} {C H : Finset Party} {T T' T₁ W : Tab Place.Ans} {K : Place → Option Key} {l : List Given}
  (c : Core P C T T' W K l)
include c
theorem Core.congr (e : ∀ z, P' z ↔ P z) : Core P' C T T' W K l := (funext fun z => propext (e z) : P' = P) ▸ c
theorem Core.grow {e : Party → Place} {K' l'} (new : ∀ j ∈ H, ¬ P (e j)) (b : ∀ z, (∀ j ∈ H, e j ≠ z) → T₁ z = T z)
    (b' : ∀ z, (∀ j ∈ H, e j ≠ z) → K' z = K z) (sub : ∀ a ∈ l, a ∈ l')
    (given : ∀ a ∈ l', a ∈ l ∨ ∀ j ∈ a.H, j ∉ C ∧ T₁ (a.y.place j) = some (a.k.coins (a.u j)) ∧ ∃ i ∈ H, e i = a.y.place j)
    (noise : ∀ j ∈ H, (e j).u ≠ .unlock → ∃ a ∈ l', (e j).j ∈ a.H ∧ a.y.place (e j).j = e j)
    (keys : ∀ i ∈ H, ∀ j s x, e i = ⟨j, s, .unlock, x⟩ → ∃ k, K' ⟨j, s, .unlock, x⟩ = some k ∧ T₁ ⟨j, s, .unlock, x⟩ = some k) :
    Core (fun z => (∃ j ∈ H, e j = z) ∨ P z) C T₁ T' W K' l' := by
  have old {z} (p : P z) : ∀ j ∈ H, e j ≠ z := fun j hj a => new j hj (a ▸ p)
  refine ⟨fun z n => ?_, fun a ha j hj => ?_, ?_, fun j s x p => ?_⟩
  · have o : ∀ j ∈ H, e j ≠ z := fun j hj a => n (.inl ⟨j, hj, a⟩)
    rw [b z o, b' z o]; exact c.free z fun p => n (.inr p)
  · rcases given a ha with m | m
    · obtain ⟨a1, a2, a3⟩ := c.given a m j hj
      exact ⟨a1, (b _ (old a3)).trans a2, .inr a3⟩
    · exact ⟨(m j hj).1, (m j hj).2.1, .inl (m j hj).2.2⟩
  · rintro z (⟨j, hj, rfl⟩ | p) n
    · exact .inr (noise j hj n)
    · rw [b z (old p)]; exact (c.noise z p n).imp_right fun ⟨a, ha, m⟩ => ⟨a, sub a ha, m⟩
  · rcases p with ⟨i, hi, a⟩ | p
    · exact ⟨(c.free _ (a ▸ new i hi)).2.1, keys i hi j s x a⟩
    · rw [b _ (old p), b' _ (old p)]; exact c.keys j s x p
omit c in
theorem shows_eq (i : Party) : ∀ (l : List Given) (W : Tab Place.Ans),
    (∀ a ∈ l, i ∈ a.H → T (a.y.place i) = some (a.k.coins (a.u i))) → ∀ z,
    shows i l W z = if ∃ a ∈ l, i ∈ a.H ∧ a.y.place i = z then T z else W z
  | [], _, _, _ => (if_neg (by simp)).symm
  | a :: l, W, h, z => by
    rw [shows, shows_eq i l _ fun b hb => h b (List.mem_cons_of_mem _ hb)]
    by_cases e : ∃ a ∈ l, i ∈ a.H ∧ a.y.place i = z
    · rw [if_pos e, if_pos (e.imp fun _ m => ⟨List.mem_cons_of_mem _ m.1, m.2⟩)]
    rw [if_neg e]
    by_cases d : i ∈ a.H ∧ a.y.place i = z
    · obtain ⟨d, rfl⟩ := d
      rw [if_pos d, if_pos ⟨a, List.mem_cons_self, d, rfl⟩, update_self, h a List.mem_cons_self d]
    · have no : ¬ ∃ b ∈ a :: l, i ∈ b.H ∧ b.y.place i = z :=
        fun ⟨b, hb, m⟩ => (List.mem_cons.1 hb).elim (fun q => d (q ▸ m)) fun q => e ⟨b, q, m⟩
      rw [if_neg no]
      split_ifs with m
      exacts [update_of_ne (fun q => d ⟨m, q.symm⟩) .., rfl]
theorem Core.fall (i : Party) : Core P (insert i C) T T' (shows i l W) K (l.map fun a => { a with H := a.H.erase i }) := by
  have e := shows_eq (T := T) i l W fun a ha m => (c.given a ha i m).2.1
  refine ⟨fun z n => ?_, ?_, fun z p n => ?_, fun j s x p => ?_⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c.free z n
    exact ⟨a1, (e z).trans ((if_neg fun ⟨a, ha, m, q⟩ => n (q ▸ (c.given a ha i m).2.2)).trans a2), a3,
      fun m => a4 fun q => m (mem_insert_of_mem q)⟩
  · refine List.forall_mem_map.2 fun a ha j hj => ?_
    obtain ⟨a1, a2⟩ := c.given a ha j (mem_of_mem_erase hj)
    exact ⟨fun m => (mem_insert.1 m).elim (ne_of_mem_erase hj) a1, a2⟩
  · rcases c.noise z p n with ⟨a1, a2, a3⟩ | ⟨a, ha, a1, a2⟩
    · exact .inl ⟨mem_insert_of_mem a1, a2, (e z).trans (by rw [a3, ite_self])⟩
    by_cases q : z.j = i
    · subst q
      exact .inl ⟨mem_insert_self .., by rw [← a2, (c.given a ha _ a1).2.1]; rfl, (e z).trans (if_pos ⟨a, ha, a1, a2⟩)⟩
    · exact .inr ⟨_, List.mem_map_of_mem ha, mem_erase.2 ⟨q, a1⟩, a2⟩
  · exact ⟨(e _).trans ((if_neg fun ⟨a, _, _, q⟩ => a.k.use_ne (congrArg Place.u q)).trans (c.keys j s x p).1), (c.keys j s x p).2⟩
theorem Core.look {z} (n : ¬ P z) (m : z.j ∈ C) (v) : Core P C (update T z (some v)) (update T' z (some v)) W K l := by
  have old {w} (p : P w) : update T z (some v) w = T w := update_of_ne (fun e : w = z => n (e ▸ p)) ..
  refine ⟨fun w q => ?_, fun a ha j hj => ?_, fun w p q => old p ▸ c.noise w p q, fun j s x p => old p ▸ c.keys j s x p⟩
  · obtain ⟨a1, a2, a3, a4⟩ := c.free w q
    by_cases e : w = z
    · subst e; exact ⟨by rw [update_self, update_self], a2, a3, (absurd m ·)⟩
    · rw [update_of_ne e, update_of_ne e]; exact ⟨a1, a2, a3, a4⟩
  · obtain ⟨a1, a2, a3⟩ := c.given a ha j hj
    exact ⟨a1, (old a3).trans a2, a3⟩
omit c

variable (g : (z : Top) → z.Ans engine) (E : Evaluator) (κ : Up.Keys engine) (n : ℕ) (rel : Bool) (f : Party → RQ)
/-- The real code at the oracles of the game on sums. -/
abbrev plain := real E (.above κ.table) f (R := Cell.Ans) (fun z => call (Sum.inr z)) κ.x' fun z => call (Sum.inl z)
theorem reads_plain : Reads g (withCoins (still g)) fun z => call (Sum.inl z) := fun _ _ => by
  rw [lawWith_call]; exact (congrArg _ (lawWith_map ..)).trans (by rw [lawWith_call, still, PMF.pure_map, PMF.pure_map])
variable {g E κ n f}
include c in
theorem close_le {key : RQ} {y : Family k} {t} (good : Good n key k y t) (new : ∀ j ∈ y.S \ C, ¬ P (y.place j)) {F F'}
    (go : ∀ r u T₁, Core (fun z => (∃ j ∈ y.S \ C, y.place j = z) ∨ P z) C T₁ T' W K (⟨k, y, y.S \ C, u⟩ :: l) →
      F r (T₁, ()) ≤ F' (fun i => r i % k.m) (T', C, ⟨k, y, y.S \ C, u⟩ :: l, W)) :
    val (withCoins (still g)) F (total E f (fun z => call (Sum.inr z)) y (y.S \ C)) (T, ()) ≤
      val (withCoins (realBox E n key f)) F' (ask (.close k y t)) (T', C, l, W) := by
  refine le_of_le_of_eq ?_ (val_left ..).symm
  rw [realBox, if_pos good, total, val_map]
  refine (read_new _ k.use () 0 id y.who (fun _ => y.x) (· ∈ y.S \ C) _ (fun j u i => smudge E k.noise k.m (y.part j (f j) i)
    (k.coins.symm u i)) T _ (fun v => F' (fun i => (∑ j ∈ y.S \ C, smudge E k.noise k.m (y.part j (f j) i) (k.coins.symm (v j) i)) % k.m)
      (T', C, ⟨k, y, y.S \ C, fun j => k.coins.symm (v j)⟩ :: l, W)) injective_id (fun _ _ _ => val_map ..)
    (fun j hj => (c.free _ (new j hj)).2.2.2 (mem_sdiff.1 hj).2) fun v T₁ a b => ?_).trans_eq ?_
  · refine (go _ (fun j => k.coins.symm (v j)) T₁ (c.grow new b (fun _ _ => rfl) (fun _ => List.mem_cons_of_mem _) (List.forall_mem_cons.2
      ⟨.inr fun j hj => ⟨(mem_sdiff.1 hj).2, (a j hj).trans (by simp), j, hj, rfl⟩, fun _ => .inl⟩)
      (fun j hj _ => ⟨_, List.mem_cons_self, hj, rfl⟩) fun _ _ _ _ _ e => (k.use_ne (congrArg Place.u e)).elim)).trans_eq ?_
    congr 1; funext i
    simp only [Finset.sum_apply, ite_apply, Pi.zero_apply, sum_ite_mem, univ_inter]
  · erw [places_law]
    simp only [Common.avg_eq_mean, mean_map, Equiv.symm_apply_apply]
theorem cast_mod {m : ℕ} (a : ℤ) : ((a % m : ℤ) : ZMod m) = a := ZMod.intCast_mod a m
theorem lock_place {Y} (E T) (h : Kept Y) (j l' B x) : (h.lock E T j l' 0 x).place = (h.lock E T j l' B x).place :=
  funext fun _ => by simp only [Family.place, Kept.lock]
theorem mem_one {Y} {t : Tries Y} {H p z} : z ∈ (t.taking H [p]).taken ↔ (∃ j ∈ H, p j = z) ∨ z ∈ t.taken := by simp [mem_taking]
theorem mem_two {Y} {t : Tries Y} {H p p' z} :
    z ∈ (t.taking H [p, p']).taken ↔ (∃ j ∈ H, p' j = z) ∨ (∃ j ∈ H, p j = z) ∨ z ∈ t.taken := by
  simp only [mem_taking, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, or_assoc]; exact or_left_comm
variable (g E κ n f)
/-- One request in the real game and over the real box, where the rest of the run keeps the order on related states. -/
def Step (x : Call) : Prop := ∀ t fr T W K T' l F F', Sound E (.above κ.table) n t → Core (· ∈ t.taken) t.fallen T T' W K l →
  (∀ r t fr T W K T' l, Sound E (.above κ.table) n t → Core (· ∈ t.taken) t.fallen T T' W K l →
    F (r, t, fr) (T, ()) ≤ F' (r, t, ⟨W, K, fr⟩) (T', t.fallen, l, W)) →
  val (withCoins (still g)) F ((plain E κ f).serve E (.above κ.table) n x (t, fr)) (T, ()) ≤
    val (withCoins (realBox E n (ringElement κ.x') f)) F' ((boxed g E κ).serve E (.above κ.table) n x (t, ⟨W, K, fr⟩)) (T', t.fallen, l, W)
theorem reads_boxed {τ : Type} (h : (x : Ask) → τ → PMF (x.Reply × τ)) : Reads g (withCoins h) (boxed g E κ).up := fun _ _ => rfl
variable {E κ n f} (n1 : 1 ≤ n) (n2 : n ≤ 128) (ex : (setup E n 128 ∅).Exact κ)
theorem step_fall (i) : Step g E κ n f (.fall i) := fun t fr T W K T' l F F' sound c go => by
  simp only [Code.serve]; split_ifs with a
  swap; · rw [val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ sound c
  refine ((val_map ..).trans (val_pure ..)).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans ((val_map ..).trans
    ((val_left ..).trans (avg_pure ..)))).symm)
  exact go _ { t with fallen := insert i t.fallen } _ _ _ _ _ _ (sound.fall a) (c.fall i)
theorem step_look (z) : Step g E κ n f (.look z) := fun t fr T W K T' l F F' sound c go => by
  have same (r) := go r _ fr _ _ _ _ _ sound c
  simp only [Code.serve]; split_ifs with a
  swap; · rw [val_pure, val_pure]; exact same _
  rw [val_map, val_map]
  refine (val_right ..).trans_le ?_
  simp only [boxed]
  by_cases p : z ∈ t.taken
  · by_cases d : z.u = .unlock
    · obtain ⟨j, s, _, x⟩ := z
      cases d
      obtain ⟨e0, v, e, e'⟩ := c.keys j s x p
      rw [e0, e, e']; exact le_of_le_of_eq (same _) (Eq.symm (val_pure _ _ v _))
    · obtain ⟨-, a2, a3⟩ | ⟨b, hb, a1, -⟩ := c.noise z p d
      · obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 a2
        rw [a3, e]; exact le_of_le_of_eq (same _) (Eq.symm (val_pure _ _ v _))
      · exact ((c.given b hb _ a1).1 a).elim
  · obtain ⟨a1, a2, a3, -⟩ := c.free z p
    rw [a2, a3, a1]
    refine le_of_le_of_eq ?_ (val_right ..).symm
    cases T' z
    exacts [avg_le_avg fun v _ => go _ _ _ _ _ _ _ _ sound (c.look p a v), same _]
include n1 n2 ex
theorem step_moment (x) : Step g E κ n f (.moment x) := fun t fr T W K T' l F F' sound c go => by
  by_cases a : ∃ α, Ready E (.above κ.table) n x t α
  swap; · rw [no_moment _ (not_exists.1 a), no_moment _ (not_exists.1 a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ sound c
  obtain ⟨α, a⟩ := a
  obtain ⟨g1, g2⟩ := good_nonce n1 n2 ex a.2.2.2.2.2.1 a.2.2.2.2.2.2
  rw [val_moment (c := plain E κ f) (reads_plain g) _ _ a, val_moment (reads_boxed g E κ _) _ _ a]
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c g1 (a.2.1 _ (by simp)) fun y _ _ c => ?_) (val_bind ..).symm)
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c g2 (fun j hj p => ?_) fun y' _ _ c => ?_) (val_bind ..).symm)
  · exact p.elim (fun ⟨_, _, e⟩ => nomatch congrArg Place.u e) (a.2.1 _ (by simp) j hj)
  have e {m} (v : Vec m ℤ) : modq (fun i => v i % q) = modq v := funext fun _ => cast_mod _
  have e' : Common.image κ.table.A (fun i => y i % q, fun i => y' i % q) = Common.image κ.table.A (y, y') := by
    simp only [Common.image]; rw [e, e]
  rw [val_pure, val_pure]
  refine (go _ (t.after g E _ x α _ _) _ _ _ _ _ _ (sound.after a _ _) (c.congr fun _ => mem_two)).trans_eq ?_
  exact congrArg₂ (fun w v => F' (some w, t.after g E (.above κ.table) x α w v, _) _) e'.symm (e y).symm
theorem step_tell (τ j x) : Step g E κ n f (.tell τ j x) := fun t fr T W K T' l F F' sound c go => by
  by_cases a : ∃ h, Tells E (.above κ.table) t τ j x h
  swap; · rw [no_tell _ (not_exists.1 a), no_tell _ (not_exists.1 a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  rw [val_tell _ _ a, val_tell _ _ a]
  refine (val_map ..).trans_le (le_of_le_of_eq (close_le c (good_value n1 n2 ex (sound.kept τ h a.1).1 j x) (a.2.1 _ (by simp))
    fun y _ _ c => ?_) (val_map ..).symm)
  exact (go _ (t.telling E _ τ j x h) _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m))
    (c.congr fun _ => mem_one)).trans_eq (congrArg (fun v => F' (some v, _) _) (cast_mod _).symm)
theorem step_seal (τ x keys) : Step g E κ n f (.seal τ x keys) := fun t fr T W K T' l F F' sound c go => by
  by_cases a : ∃ h, Seals (.above κ.table) t τ x keys h
  swap; · rw [no_seal _ (not_exists.1 a), no_seal _ (not_exists.1 a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, a⟩ := a
  rw [val_seal _ _ a, val_seal _ _ a]
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c (good_response n1 n2 ex (sound.kept τ h a.1).1 x) (a.2.2 _ (by simp))
    fun y u T₁ c => ?_) (val_bind ..).symm)
  have new : ∀ j ∈ t.honest h.x.S, ¬ ((∃ i ∈ t.honest h.x.S, (h.response (.above κ.table) x).place i = h.string keys j) ∨
      h.string keys j ∈ t.taken) := fun j hj p => p.elim (fun ⟨_, _, e⟩ => nomatch congrArg Place.u e) (a.2.2 _ (by simp) j hj)
  refine (val_bind ..).trans_le (le_of_le_of_eq ?_ ((val_bind ..).trans ((val_sample ..).trans
    (congrArg (avg · _) (Lock.unif_each ..)))).symm)
  refine read_new _ .unlock () 0 id h.x.who keys (· ∈ t.honest h.x.S) _ (maskOf g h.x.τ) T₁ _ _ injective_id
    (fun _ _ _ => (val_bind ..).trans (congrArg (val _ · _ _) (funext₂ fun _ _ =>
      val_yields (yields_mask ((reads_plain g).yields _ _) _ _ _))))
    (fun j hj => (c.free _ (new j hj)).2.2.2 (mem_sdiff.1 hj).2) fun sd T₂ a1 a2 => ?_
  have e : Up.fine (fun i => y i % Kind.response.m) = Up.fine y := funext fun _ => cast_mod _
  rw [val_pure, val_pure, e]
  refine go _ (t.sealing _ τ x keys h) _ _ _ _ _ _ (sound.sealing a) ((c.grow new a2 (fun z m => if_neg fun d => m _ d.1 d.2.symm)
    (fun _ => id) (fun _ => .inl) (fun _ _ d => (d rfl).elim) fun i hi _ _ _ e => ?_).congr fun _ => mem_two)
  cases e; exact ⟨sd i, if_pos ⟨hi, rfl⟩, a1 i hi⟩
theorem step_lock (τ j l' x) : Step g E κ n f (.lock τ j l' x) := fun t fr T W K T' l F F' sound c go => by
  by_cases a : ∃ h keys, Locks E (.above κ.table) t τ j l' x h keys
  swap; · rw [no_lock _ (by simpa using a), no_lock _ (by simpa using a), val_pure, val_pure]; exact go _ _ _ _ _ _ _ _ sound c
  obtain ⟨h, keys, a⟩ := a
  obtain ⟨ok, -, -, held⟩ := sound.kept τ h a.1
  rw [val_lock (c := plain E κ f) (reads_plain g) _ _ a, val_lock (reads_boxed g E κ _) _ _ a]
  refine (val_bind ..).trans_le (le_of_le_of_eq (close_le c (good_lock n1 n2 ex ok j l' _ x)
    (lock_place E _ h j l' _ x ▸ a.2.2.1 _ List.mem_cons_self)
    fun y u T₁ c => ?_) (val_map ..).symm)
  refine (Sign.Yields.each (ev := (val _ _ · (T₁, ()))) (w := fun j => if j ∈ t.honest h.x.S then (K (h.string keys j)).getD 0 else 0)
    (fun j k => ?_) _).trans_le ((val_pure ..).trans_le ?_)
  · split_ifs with m
    swap; · rfl
    obtain ⟨-, v, e, e'⟩ := c.keys j _ _ (.inr (held keys a.2.1 j m))
    show val _ _ _ _ = _
    rw [val_bind]
    refine (val_right _ (h.string keys j) ..).trans ?_
    rw [e', e]; rfl
  refine (go _ (t.locking E _ τ j l' x h) _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ m => mem_taking.2 (.inr m))
    (c.congr fun _ => lock_place E _ h j l' _ x ▸ mem_one)).trans_eq (congrArg (fun v => F' (some v, _) _) (funext fun π => ?_))
  exact if_congr .rfl (congrArg₂ _ (cast_mod _).symm (congrArg _ (sum_congr rfl fun j m => congrArg (encodeString _ j · π) (if_pos m)))) rfl
theorem step_all : ∀ x, Step g E κ n f x
  | .ora z => fun _ _ _ _ _ _ _ _ _ sound c go => by
    rw [val_ora (c := plain E κ f) (reads_plain g), val_ora (reads_boxed g E κ _)]; exact go _ _ _ _ _ _ _ _ sound c
  | .more pre nb => fun t _ _ _ _ _ _ _ _ sound c go => by
    rw [val_more (c := plain E κ f) (reads_plain g), val_more (reads_boxed g E κ _)]; split_ifs
    · refine (val_sample ..).trans_le (le_of_le_of_eq ?_ (val_sample ..).symm)
      exact avg_le_avg fun v _ => go _ (t.grown g pre nb v) _ _ _ _ _ _ (sound.grows rfl rfl rfl rfl fun _ => id) c
    · exact go _ _ _ _ _ _ _ _ sound c
  | .moment x => step_moment g n1 n2 ex x
  | .tell .. => step_tell g n1 n2 ex _ _ _
  | .seal .. => step_seal g n1 n2 ex _ _ _
  | .lock .. => step_lock g n1 n2 ex _ _ _ _
  | .fall i => step_fall g i
  | .look z => step_look g z
theorem fresh_le (B : Public engine → Prog Call Call.Reply Output) : val (withCoins (still g)) (fun b _ => indB b)
      ((B κ.table.toPublic).serve ((plain E κ f).serve E (.above κ.table) n) (.start, []) >>= fun r =>
        Up.forges κ.table (fun z => call (Sum.inl z)) r.1 (if rel then r.2.2 else r.2.1.mus)) (fun _ => none, ()) ≤
    val (realBox E n (ringElement κ.x') f) (fun b _ => indB b) (middle g E κ n rel B) (∅, [], fun _ => none) := by
  rw [middle, val_aside, inner, val_bind, val_bind]
  refine serve_le (fun s u s' u' => ∃ t fr T W K T' l, s = (t, fr) ∧ u = (T, ()) ∧ s' = (t, ⟨W, K, fr⟩) ∧ u' = (T', t.fallen, l, W) ∧
    Sound E (.above κ.table) n t ∧ Core (· ∈ t.taken) t.fallen T T' W K l) ?_ ?_ _ _ _ _ _ ⟨_, _, _, _, _, _, [], rfl, rfl, rfl, rfl,
      .start n1, fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩, nofun, nofun, nofun⟩
  · rintro x _ _ _ _ F F' ⟨t, fr, T, W, K, T', l, rfl, rfl, rfl, rfl, sound, c⟩ go
    exact step_all g n1 n2 ex x _ _ _ _ _ _ _ _ _ sound c fun _ _ _ _ _ _ _ _ s c => go _ _ _ _ _ ⟨_, _, _, _, _, _, _, rfl, rfl, rfl, rfl, s, c⟩
  · rintro o _ _ _ _ ⟨t, fr, T, W, K, T', l, rfl, rfl, rfl, rfl, -⟩
    rw [val_yields (yields_forges ((reads_plain g).yields _ _) _ _ _), val_pure]
end Graupel.Falls.Sums
