import Graupel.Proof.Resharing.KeyTag
import Graupel.Proof.Resharing.KeyTie
open Common Common.Hop
/-! # Graupel across resharing: the keys of the set-up, the coin keys of new shares and the stored pair keys -/
noncomputable section
namespace Graupel.Reshare.Keys
open Classical Function Common Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure Ext)
open Common (Game)
open Graupel.Proof.Text (leaves_then fixed_sample)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem} {CT Z : Type} {V : Z → Type} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## The first step -/
abbrev Pairs (L : Line) (kem : Kem) := L.Place → Party → kem.EK × kem.DK
def mkRings (k : Pairs L kem) (hk : Seat L → Key) (K : Party × Party → Key) : Lasts L kem :=
  (fun s => (k s.1 s.2).1, fun s => ⟨(k s.1 s.2).2, hk s, fun j => if s.1 = 0 then K (min s.2 j, max s.2 j) else hk s,
    fun _ _ => none, fun _ _ => 0⟩)
variable (L kem) in
def pairsLaw : PMF (Pairs L kem) :=
  fixed (V := Nothing) (fun _ => ()) (each (L.last + 1) fun _ => each 128 fun _ => sample kem.keygen)
theorem avg_rings (φ : Lasts L kem → ℝ≥0∞) : avg (fixed (fun _ => ()) (rings L kem)) φ = avg (pairsLaw L kem) fun k =>
    avg (unif (Seat L → Key)) fun hk => avg (unif (Party × Party → Key)) fun K => φ (mkRings k hk K) := by
  simp only [rings, fixed_bind, fixed_sample, fixed_pure, Hyb.avg_bind', avg_pure]; rfl
def plant {ι : Type} (T : TR L CT) (e : ι → Name L CT) (g : ι → Key) : TR L CT
  | .inl n => if h : ∃ i, e i = n then some (g h.choose) else T (.inl n)
  | .inr c => T (.inr c)
theorem plant_at {ι : Type} (T : TR L CT) {e : ι → Name L CT} (inj : Injective e) (g i) : plant T e g (.inl (e i)) = some (g i) := by
  have : ∃ j, e j = e i := ⟨i, rfl⟩
  rw [plant, dif_pos this, inj this.choose_spec]
theorem wins_plant {ι : Type} [Fintype ι] [all : Fintype (ι → Key)] {T : TR L CT} {e : ι → Name L CT} (inj : Injective e) (new : ∀ i, T (.inl (e i)) = none)
    (p : Prog _ _ Bool) : wins lawR p T = avg (unif (ι → Key)) fun g => wins lawR p (plant T e g) := by
  have := @Moment.fill_all _ _ _ Both.Ans lawR (fun i => .inl (e i)) T _ all
    (inferInstanceAs (Nonempty (ι → Key))) (fun _ => inferInstanceAs (Fintype Key)) (fun _ => inferInstanceAs (Nonempty Key))
    (fun _ _ h => inj (Sum.inl.inj h)) (fun _ => rfl) new (plant T e) (plant_at T inj) (fun g z h => by
      rcases z with n | c
      · exact dif_neg fun ⟨i, u⟩ => h i (congrArg _ u)
      · rfl) p
  exact (congrArg (fun q : PMF Bool => q true) this.symm).trans (bind_true ..)
theorem toReal_le {ν : (z : Z) → PMF (V z)} {x : ℝ≥0∞} {p T} (h : x ≤ wins ν p T) : x.toReal ≤ (wins ν p T).toReal :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
theorem uses (H : Hop L kem) {k k' : Lasts L kem} (e : k.1 = k'.1) : H.Uses F (means k H.use) (means k' (useR F H.level)) := ⟨rfl, rfl, e⟩

/-! ## The keys of the set-up -/
def hopOne : Hop L kem := ⟨1, fun _ => False, fun _ _ x => sample x.dist, nofun, True, True, False, False⟩
theorem step_one (k : Pairs L kem) (hk hk' K K') (x v T v' T') (r : hopOne.Tie T' v v' ∧ Agree (fun _ => False) T T') :
    Le lawL lawR (vault F C 0 false (means (mkRings k hk K) hopOne.use) x v) T
      (vault F C 1 false (means (mkRings k hk' K') (useR F 1)) x v') T'
      fun a U b U' => a.1 = b.1 ∧ (hopOne.Tie U' a.2 b.2 ∧ Agree (fun _ => False) U U') ∨ False := by
  have M := uses F hopOne (k := mkRings k hk K) (k' := mkRings k hk' K') rfl
  obtain ⟨s, x⟩ := x
  cases x
  case send =>
    exact Le.mono (send_old (P := fun _ => True) M r.1 r.2 (fun _ => ⟨id, trivial⟩) (by omega) (by omega))
      fun _ _ _ _ u => .inl ⟨u.1, u.2.1, u.2.2.1.agree⟩
  case link =>
    exact Le.mono (link_same (P := fun _ => True) M r.1 r.2 (by omega) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => by omega)
      (fun _ _ _ => by omega) fun _ _ _ _ => ⟨fun _ _ => ⟨id, trivial⟩, fun _ _ => ⟨id, trivial⟩⟩)
      fun _ _ _ _ u => .inl ⟨rfl, u.1, u.2.agree⟩
  case keep =>
    exact Le.mono (keep_same (P := fun _ => True) M r.1 r.2 (by omega) (by omega) (by omega) (by omega) (fun _ => id)
      (fun _ _ => ⟨id, trivial⟩) fun _ _ _ _ => ⟨id, trivial⟩) fun _ _ _ _ u => .inl ⟨rfl, u.1, u.2.1.agree⟩
  all_goals
    exact Le.mono (plain_le (P := fun _ => True) M r.1 r.2 (fun _ _ _ => ⟨id, trivial⟩) _ (by trivial))
      fun _ _ _ _ u => .inl ⟨u.1, u.2.1, u.2.2.1.agree⟩
theorem lasting_one (B : Asker L kem) : Game.chance (real F C fitting) B ≤ (prfs F true).chance ((toPrf F C 1).run B) := by
  rw [real_eq, prfs_true]
  refine toReal_le ?_
  rw [storeRun, storeRun, wins_first, wins_first, avg_rings, avg_rings]
  refine avg_le_avg fun k _ => ?_
  rw [← Out.avg_mix (· ∉ C)]
  refine avg_le_avg fun hk _ => ?_
  let P (c : Party × Party) : Prop := ((0 : L.Place), c.1) ∉ C ∧ ((0 : L.Place), c.2) ∉ C
  simp only [← Out.avg_mix P (fun K => wins lawL (ran _ _ (B (issued C (mkRings k _ K))) _) _)]
  rw [Hyb.avg_comm]
  refine avg_le_avg fun K _ => ?_
  have i₁ : Injective (Name.hk : Seat L → Name L kem.CT) := fun _ _ h => Name.hk.inj h
  have i₂ : Injective fun c : Party × Party => (Name.dealt c.1 c.2 : Name L kem.CT) := fun _ _ h => Prod.ext_iff.2 (Name.dealt.inj h)
  refine le_of_le_of_eq (avg_le_avg fun g _ => ?_) (wins_plant (T := fun _ => none) i₁ (fun _ => rfl) _).symm
  have fresh (c : Party × Party) : plant (fun _ => none) Name.hk g (.inl (.dealt c.1 c.2 : Name L kem.CT)) = none :=
    dif_neg fun ⟨_, u⟩ => by cases u
  rw [wins_plant i₂ fresh]
  refine avg_le_avg fun G _ => ?_
  have pair (i j : Party) : P (min i j, max i j) ↔ ((0 : L.Place), i) ∉ C ∧ ((0 : L.Place), j) ∉ C := by
    rcases le_total i j with h | h <;> simp [P, h, and_comm]
  suffices ∀ (hk₁ : Seat L → Key) (K₁ : Party × Party → Key), (∀ c ∉ C, hk₁ c = g c) → (∀ c, ¬ c ∉ C → hk₁ c = hk c) →
      (∀ c, P c → K₁ c = G c) → (∀ c, ¬ P c → K₁ c = K c) → wins lawL (ran (vault F C 0 false (means (mkRings k hk₁ K₁) hopOne.use))
        fitting (B (issued C (mkRings k hk₁ K₁))) (.start C 0 (mkRings k hk₁ K₁).2)) (fun _ => none) ≤ _ from
    this _ _ (fun _ u => if_pos u) (fun _ u => if_neg u) (fun _ u => if_pos u) fun _ u => if_neg u
  intro hk₁ K₁ a₁ a₂ b₁ b₂
  have same : issued C (mkRings k hk₁ K₁) = issued C (mkRings k hk K) := by
    refine Prod.ext rfl (funext fun s => ite_congr rfl (fun c => ?_) fun _ => rfl)
    simp only [mkRings, a₂ s (not_not.2 c)]
    congr 2; funext j
    refine ite_congr rfl (fun z => b₂ _ fun u => ((pair ..).1 u).1 ?_) fun _ => rfl
    rwa [← z]
  rw [same]
  have own (s) : plant (plant (fun _ => none) Name.hk g) (fun c : Party × Party => Name.dealt c.1 c.2) G (.inl (.hk s)) = some (g s) :=
    (dif_neg fun ⟨_, u⟩ => by cases u).trans (plant_at _ i₁ g s)
  refine ran_le (fun v T v' T' => hopOne.Tie T' v v' ∧ Agree (fun _ => False) T T') (fun _ => False) (fun _ _ => False.elim)
    (fun _ _ => False.elim) (fun a _ _ _ _ r => (r.1.fin a).1) (step_one F C k _ _ _ _) _ _ _ _ _
    ⟨⟨fun s => ⟨?_, fun j => ?_, rfl, fun _ _ => .none, fun _ _ => .value _⟩, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  · simp only [Vault.start, mkRings, true_or, if_true, one_ne_zero, false_or]
    by_cases c : s ∈ C
    · rw [if_pos c, a₂ s (not_not.2 c)]; exact .value _
    · rw [if_neg c, a₁ s c]; exact .inr ⟨trivial, _, _, rfl, rfl, own s, rfl⟩
  · simp only [Vault.start, mkRings, true_or, if_true, one_ne_zero, false_or]
    by_cases c : s ∈ C ∨ s.1 = 0 ∧ (0, j) ∈ C
    · rw [if_pos c]
      by_cases z : s.1 = 0
      · rw [if_pos z, if_pos z, b₂ _ fun u => c.elim (fun w => ((pair ..).1 u).1 (by rwa [← z])) fun w => ((pair ..).1 u).2 w.2]
        exact .value _
      · rw [if_neg z, if_neg z, a₂ s (not_not.2 (c.resolve_right fun w => z w.1))]; exact .value _
    · rw [if_neg c]
      push Not at c
      by_cases z : s.1 = 0
      · rw [if_pos z, if_pos z, b₁ _ ((pair ..).2 ⟨by rw [← z]; exact c.1, c.2 z⟩)]
        exact .inr ⟨trivial, _, _, rfl, rfl, plant_at _ i₂ G (_, _), rfl⟩
      · rw [if_neg z, if_neg z, a₁ s c.1]; exact .inr ⟨trivial, _, _, rfl, rfl, own s, rfl⟩

/-! ## Keys that are the value of one cell -/
/-- The start of both sides at levels from 1 on. -/
theorem tie_start (H : Hop L kem) (ok : ∀ n, n.level = 1 → H.Ok n) {a a'} (l : a ≠ 0) (l' : a' ≠ 0) (T') (g : Seat L → Ring kem) :
    H.Tie T' (.start C a g) (.start C a' g) := by
  refine ⟨fun s => ⟨?_, fun j => ?_, rfl, fun _ _ => .none, fun _ _ => .value _⟩, rfl, rfl, rfl, rfl⟩ <;>
    simp only [Vault.start, l, l', false_or] <;> split_ifs <;> first | exact .value _ | exact .name (ok _ rfl)
theorem hk_kept (level strict) (m : Means L kem V) (x v) :
    Leaves (fun y => ∀ s, (y.2.ring s).hk = (v.ring s).hk) (vault F C level strict m x v) := by
  obtain ⟨s, x⟩ := x
  have up (g : Named L kem.CT) (e : g.hk = (v.ring s).hk) (s') : (update v.ring s g s').hk = (v.ring s').hk := by
    by_cases c : s' = s
    · subst c; rw [update_self, e]
    · rw [update_of_ne c]
  cases x
  case link r me k tid got =>
    rw [vault_link]
    cases ((v.ring s).sent r k).filter fun _ => s ∉ C
    · exact fun _ => rfl
    · exact leaves_then (leaves_true _) fun _ _ => up _ rfl
  case test => rw [vault_test]; split_ifs; exacts [fun _ => rfl, leaves_then (leaves_true _) fun _ _ _ => rfl]
  case send => exact leaves_then (leaves_true _) fun _ _ => up _ rfl
  case keep => exact leaves_then (leaves_true _) fun _ _ => up _ rfl
  all_goals exact leaves_then (leaves_true _) fun _ _ _ => rfl
/-- Off S the tables agree, and the key named e i is the value of the cell c i. -/
def Linked {ι : Type} (S : PrfAsk L CT → Prop) (c : ι → Name L CT × PrfIn CT) (w : ∀ i, (c i).2.Ans = Key) (e : ι → Name L CT)
    (T : TL L CT) (T' : TR L CT) : Prop := Agree S T T' ∧ ∀ i, (T (c i)).map (cast (w i)) = T' (.inl (e i))
section
variable {ι : Type} {S P : PrfAsk L kem.CT → Prop} {c : ι → Name L kem.CT × PrfIn kem.CT} {w : ∀ i, (c i).2.Ans = Key}
  {e : ι → Name L kem.CT} {T U : TL L kem.CT} {T' U' : TR L kem.CT}
theorem Linked.reads (j : Linked S c w e T T') (s : ∀ i, S (c i)) (r : Reads S P T T' U U') : Linked S c w e U U' :=
  ⟨r.agree, fun i => by rw [r.left _ (.inr (s i)), r.keys, j.2]⟩
theorem Linked.read (j : Linked S c w e T T') (s : ∀ i, S (c i)) (ic : Injective c) (ie : Injective e) (i : ι)
    (law : (lawL (c i)).map (cast (w i)) = unif Key) : Le lawL lawR (call (c i)) T (pure ()) T' fun y U _ U' =>
      Linked S c w e U U' ∧ _root_.Common.Ext T' U' ∧ U' (.inl (e i)) = some (cast (w i) y) := by
  cases h : T (c i) with
  | some y => exact .callL h ⟨j, .refl _, by rw [← j.2, h]; rfl⟩
  | none =>
    have h' : T' (.inl (e i)) = none := by rw [← j.2, h]; rfl
    refine .fill (z' := Sum.inl (e i)) h h' (cast (w i)) law fun y => .callL (set_self ..) ⟨⟨fun z u => ?_, fun i' => ?_⟩, ext_set h' _, set_self ..⟩
    · exact (set_ne _ _ (by rintro rfl; exact u (s i))).trans ((j.1 z u).trans (set_ne _ _ Sum.inr_ne_inl).symm)
    · by_cases q : i' = i
      · subst q; rw [set_self, set_self]; rfl
      · rw [set_ne _ _ (ic.ne q), set_ne _ _ fun u => q (ie (Sum.inl.inj u))]; exact j.2 i'
end

/-! ## The coin keys of new shares -/
def hopTwo : Hop L kem := ⟨2, (·.level = 1), useL, fun _ h => ⟨by omega, fun _ _ => rfl⟩, False, True, False, False⟩
def isCoinKey (c : PrfAsk L CT) : Prop := match c.2 with | .coinKey .. => True | _ => False
/-- No coin key of a machine outside K was drawn. -/
def Undrawn (K : List (Seat L)) (T : TL L CT) (T' : TR L CT) : Prop := Agree isCoinKey T T' ∧
  ∀ s ∉ K, (∀ h x, T (.hk s, .coinKey h x) = none) ∧ ∀ h, T' (.inl (.coin s h)) = none
theorem Undrawn.reads {K} {P : PrfAsk L kem.CT → Prop} {T U : TL L kem.CT} {T' U' : TR L kem.CT} (j : Undrawn K T T')
    (r : Reads isCoinKey P T T' U U') : Undrawn K U U' :=
  ⟨r.agree, fun s n => ⟨fun h x => (r.left (.hk s, .coinKey h x) (.inr trivial)).trans ((j.2 s n).1 h x), fun h => (r.keys _).trans ((j.2 s n).2 h)⟩⟩
def RelTwo (v : Vault L kem.CT) (T : TL L kem.CT) (v' : Vault L kem.CT) (T' : TR L kem.CT) : Prop :=
  hopTwo.Tie T' v v' ∧ Undrawn v.kept T T' ∧ ∀ s, (s ∉ C → (v.ring s).hk = .inr (.hk s)) ∧ (s ∈ C → (v.ring s).hk.isLeft)
theorem step_two (k : Lasts L kem) (x v T v' T') (r : RelTwo C v T v' T') :
    Le lawL lawR (vault F C 1 false (means k useL) x v) T (vault F C 2 false (means k (useR F 2)) x v') T'
      fun a U b U' => a.1 = b.1 ∧ RelTwo C a.2 U b.2 U' ∨ Lost 2 a.2 := by
  have M := uses F hopTwo (k := k) rfl
  obtain ⟨t, j, hk⟩ := r
  refine ((Le.leaves (P := fun a U b U' => a.1 = b.1 ∧ hopTwo.Tie U' a.2 b.2 ∧ (Undrawn v.kept U U' ∨ Undrawn a.2.kept U U') ∨
    Lost 2 a.2) ?_ (hk_kept F C _ _ _ x v) (leaves_true _)).leaves (vault_grows F C _ _ _ x v) (leaves_true _)).mono
    fun _ _ _ _ u => u.1.1.imp_left fun w => ⟨w.1, w.2.1, w.2.2.elim (fun i => ⟨i.1, fun s n => i.2 s fun m =>
      n (u.2.1.2.2.2.subset m)⟩) id, fun s => u.1.2.1 s ▸ hk s⟩
  obtain ⟨s, x⟩ := x
  cases x
  case send =>
    exact Le.mono (send_old (P := fun _ => True) M t j.1 (fun _ => ⟨id, trivial⟩) (by omega) (by omega))
      fun _ _ _ _ u => .inl ⟨u.1, u.2.1, .inl (j.reads u.2.2.1)⟩
  case link =>
    exact Le.mono (link_same (P := fun _ => True) M t j.1 (by omega) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ _ => by omega)
      (fun _ _ _ => by omega) fun _ _ _ _ => ⟨fun _ _ => ⟨id, trivial⟩, fun _ _ => ⟨id, trivial⟩⟩)
      fun _ _ _ _ u => .inl ⟨rfl, u.1, .inl (j.reads u.2)⟩
  case keep r rid handle share N =>
    by_cases old : s ∈ v.kept
    · exact .all (D := fun y => Lost 2 y.2) (leaves_then (leaves_true _) fun _ _ => .inl fun u => (List.nodup_cons.1 u.2.2).1 old)
        fun _ _ _ _ => .inr
    let z : PrfAsk L kem.CT := (.hk s, .coinKey handle ((v.ring s).record F C s r rid share N))
    refine Le.mono (keep_le t (fun U U' => Undrawn (s :: v.kept) U U' ∧ U z = U' (.inl (.coin s handle)))
      ⟨⟨j.1, fun s' n => j.2 s' fun m => n (List.mem_cons_of_mem _ m)⟩, ((j.2 s old).1 ..).trans ((j.2 s old).2 _).symm⟩
      fun i U U' u e => ?_) fun _ _ _ _ ⟨a, b, _, _, c, _⟩ => .inl ⟨rfl, a, .inr (c ▸ b.1)⟩
    have t' := (t.mono e).ring s
    by_cases c : i = s.2
    swap
    · exact Le.mono (pair_le (P := fun _ => True) M t' u.1.1 c (by omega) (by omega) fun _ _ _ _ => ⟨id, trivial⟩)
        fun _ _ _ _ w => ⟨⟨u.1.reads w.1, by rw [w.1.left z (.inr trivial), w.1.keys, u.2]⟩, w.1.ext', w.2⟩
    subst c
    rw [keepKey, keepKey, if_pos rfl, if_pos rfl, if_neg (by omega)]
    by_cases bad : s ∈ C
    · obtain ⟨y, h⟩ := Sum.isLeft_iff.1 ((hk s).2 bad)
      rw [if_neg fun w => w.2 bad, ← t'.hk.eq id, ← t'.record fun _ => id, h]
      exact .pure ⟨u, .refl _, .value _⟩
    rw [if_pos ⟨le_rfl, bad⟩, (hk s).1 bad]
    refine Le.map (p := call z) (p' := pure ()) (f' := fun _ => _) ?_
    cases h : U z with
    | some y => exact .callL h ⟨u, .refl _, .inr ⟨trivial, _, _, rfl, rfl, u.2.symm.trans h, rfl⟩⟩
    | none =>
      have h' := u.2.symm.trans h
      refine .fill (z' := Sum.inl (.coin s handle)) h h' id (PMF.map_id _) fun y => .callL (set_self ..)
        ⟨⟨⟨fun c n => ?_, fun s' n => ⟨fun _ _ => ?_, fun _ => ?_⟩⟩, (set_self ..).trans (set_self U' (.inl (.coin s handle)) y).symm⟩,
          ext_set h' _, .inr ⟨trivial, _, _, rfl, rfl, set_self .., rfl⟩⟩
      · exact (set_ne _ _ (by rintro rfl; exact n trivial)).trans ((u.1.1 c n).trans (set_ne _ _ Sum.inr_ne_inl).symm)
      · exact (set_ne _ _ fun w => n (List.mem_cons.2 (.inl (Name.hk.inj
          (congrArg (fun c : PrfAsk L kem.CT => c.1) w))))).trans ((u.1.2 s' n).1 ..)
      · exact (set_ne _ _ fun w => n (by cases w; exact List.mem_cons_self)).trans ((u.1.2 s' n).2 _)
  all_goals
    exact Le.mono (plain_le (P := fun _ => True) M t j.1 (fun _ x h => ⟨by cases x <;> first | exact id | exact h.elim, trivial⟩) _
      (by trivial)) fun _ _ _ _ u => .inl ⟨u.1, u.2.1, .inl (j.reads u.2.2.1)⟩
theorem lasting : Lasting := fun _ L kem F C B => by
  refine ⟨lasting_one F C B, ?_⟩
  rw [prfs_false, prfs_true]
  refine toReal_le ?_
  rw [storeRun, storeRun, wins_first, wins_first]
  refine avg_le_avg fun k _ => ran_le (RelTwo C) (Lost 2) (lost_stays F C _ _ _ 2) (lost_fin 2)
    (fun a _ _ _ _ r => (r.1.fin a).1) (step_two F C k) _ _ _ _ _
    ⟨tie_start C _ (fun _ => id) (by omega) (by omega) .., ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ => rfl, fun _ => rfl⟩⟩, fun s => ?_⟩
  constructor <;> intro c <;> simp [Vault.start, c]

/-! ## The stored pair keys -/
def hopSix : Hop L kem := ⟨6, (·.level ≤ 5), useL, fun _ h => ⟨by omega, fun _ _ => rfl⟩, False, True, False, False⟩
def isStored (c : PrfAsk L CT) : Prop := match c.2 with | .stored .. => True | _ => False
def RelSix (v : Vault L kem.CT) (T : TL L kem.CT) (v' : Vault L kem.CT) (T' : TR L kem.CT) : Prop :=
  hopSix.Tie T' v v' ∧ Linked isStored (fun i : Name L kem.CT × Digest × Party × Party => (i.1, .stored i.2.1 i.2.2.1 i.2.2.2))
    (fun _ => rfl) (fun i => .stored i.1 i.2.1 i.2.2.1 i.2.2.2) T T'
theorem step_six (k : Lasts L kem) (x v T v' T') (r : RelSix v T v' T') :
    Le lawL lawR (vault F C 5 false (means k useL) x v) T (vault F C 6 false (means k (useR F 6)) x v') T'
      fun a U b U' => a.1 = b.1 ∧ RelSix a.2 U b.2 U' ∨ False := by
  have M := uses F hopSix (k := k) rfl
  obtain ⟨t, j⟩ := r
  obtain ⟨s, x⟩ := x
  cases x
  case send r me fresh i tid dest =>
    by_cases c : s ∉ C ∧ dest ∉ C
    · refine Le.mono (send_new t (fun _ => show 4 ≤ 5 by omega) (by omega) (by omega) c rfl rfl) ?_
      rintro _ _ _ _ ⟨a, b, rfl, rfl, -⟩; exact .inl ⟨a, b, j⟩
    · exact Le.mono (send_old (P := fun _ => True) M t j.1 (fun _ => ⟨id, trivial⟩) (fun u => c u.2) fun u => c u.2)
        fun _ _ _ _ u => .inl ⟨u.1, u.2.1, j.reads (fun _ => trivial) u.2.2.1⟩
  case link =>
    exact Le.mono (link_same (P := fun _ => True) M t j.1 (by omega) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ w => by rw [w.2.1.eq id]; simp) (fun _ _ => id)
      fun _ _ _ _ => ⟨fun _ _ => ⟨id, trivial⟩, fun _ _ => ⟨id, trivial⟩⟩)
      fun _ _ _ _ u => .inl ⟨rfl, u.1, j.reads (fun _ => trivial) u.2⟩
  case keep r rid handle share N =>
    refine Le.mono (keep_le t _ j fun i U U' u e => ?_) fun _ _ _ _ u => .inl ⟨rfl, u.1, u.2.1⟩
    have t' := (t.mono e).ring s
    by_cases c : i = s.2
    · subst c
      exact (own_le (P := fun _ => True) M t' u.1 (by omega) (fun _ => show 2 ≤ 5 by omega) (fun _ => id)
        fun _ _ => ⟨id, trivial⟩).mono
        fun _ _ _ _ w => ⟨u.reads (fun _ => trivial) w.1, w.1.ext', w.2⟩
    rw [keepKey_low (by omega) c, keepKey, if_neg c, ← (t'.made ..).eq id]
    cases (v.ring s).made r (newNo i) with
    | inl y => exact .pure ⟨u, .refl _, .value _⟩
    | inr n =>
      exact Le.map (f' := fun _ => _) ((u.read (fun _ => trivial) (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl)
        (fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by cases h; rfl) (n, rid, min s.2 i, max s.2 i) (PMF.map_id _)).mono
        fun _ _ _ _ w => ⟨w.1, w.2.1, .inr ⟨trivial, _, _, rfl, rfl, w.2.2, rfl⟩⟩)
  all_goals
    exact Le.mono (plain_le (P := fun _ => True) M t j.1 (fun _ x h => ⟨by cases x <;> first | exact id | exact h.elim, trivial⟩) _
      (by trivial)) fun _ _ _ _ u => .inl ⟨u.1, u.2.1, j.reads (fun _ => trivial) u.2.2.1⟩
theorem stored_le (B : Asker L kem) : (prfs F false).chance ((toPrf F C 5).run B) ≤ (prfs F true).chance ((toPrf F C 6).run B) := by
  rw [prfs_false, prfs_true]
  refine toReal_le ?_
  rw [storeRun, storeRun, wins_first, wins_first]
  exact avg_le_avg fun k _ => ran_le RelSix (fun _ => False) (fun _ _ => False.elim) (fun _ _ => False.elim)
    (fun a _ _ _ _ r => (r.1.fin a).2) (step_six F C k) _ _ _ _ _
    ⟨tie_start C _ (fun _ h => h.trans_le (by omega)) (by omega) (by omega) .., fun _ _ => rfl, fun _ => rfl⟩
end Graupel.Reshare.Keys
