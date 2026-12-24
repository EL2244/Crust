import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.NamesHide
/-! # Names: no program names a handle that is not released -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Naming
open Classical Finset Function Common Common.Hop
open MoulinMajority.Adaptive.Sessions (pairOf)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open Common.Hop.Key (avg_comm avg_mono)
variable {G : Setup} {M : ℕ} {α β : Type}

theorem Coarser.same {u u' : Pub G} (s : u'.sown = u.sown) (r : ∀ (k : Fin M) y, u.rids[k]? = some y → u'.rids[k]? = some y)
    (a : u.released ⊆ u'.released) (b : u.shown ⊆ u'.shown) (c : u.fallen ⊆ u'.fallen) : Coarser M u u' := by
  have : ∀ h : Handle G M, u'.grp h = u.grp h := fun h => by cases h <;> simp only [Pub.grp, s]
  refine ⟨fun h h' e => by rw [this, this, e], ?_⟩
  rintro (h | h)
  exacts [fun ⟨x, m, w⟩ => ⟨x, r _ _ m, b w⟩, fun ⟨x, m, i, w⟩ => ⟨x, s ▸ m, i, w.imp (a ·) (c ·)⟩]
theorem Coarser.refl (u : Pub G) : Coarser M u u := .same rfl (fun _ _ e => e) (fun _ m => m) (fun _ m => m) fun _ m => m
theorem Coarser.sow (u : Pub G) (x : Sown G) : Coarser M u { u with sown := enter M u.sown x } := by
  have one (h : Handle G M) : (∃ γ, u.grp h = .inl γ ∧ Pub.grp { u with sown := enter M u.sown x } h = .inl γ) ∨ u.grp h = .inr h := by
    rcases h with h | h
    · exact .inr rfl
    · simp only [Pub.grp]
      cases w : (u.sown[h.1]?).filter (·.i = h.2.1) with
      | none => exact .inr rfl
      | some y =>
        obtain ⟨w₁, w₂⟩ := Option.filter_eq_some_iff.1 w
        exact .inl ⟨_, rfl, by rw [enter_at w₁, Option.filter_some, if_pos w₂]; rfl⟩
  refine ⟨fun h h' e => ?_, ?_⟩
  · rcases one h with ⟨γ, a, b⟩ | a <;> rcases one h' with ⟨γ', a', b'⟩ | a' <;> rw [a, a'] at e <;> cases e
    exacts [b.trans b'.symm, rfl]
  · rintro (h | h)
    exacts [id, fun ⟨y, m, w⟩ => ⟨y, enter_at m, w⟩]
theorem mix_out {u : Pub G} {h : Handle G M} (o : u.Out h) (g δ) : mix u g δ h = g h := if_pos o
theorem reader_mix (u : Pub G) (g : Names G M) (δ n r) : reader false (mix u g δ, u) n r = reader false (g, u) n r := by
  have : (fun h : Handle G M => u.Out h ∧ mix u g δ h = n ∧ may h r) = fun h => u.Out h ∧ g h = n ∧ may h r :=
    funext fun h => propext (and_congr_right fun o => by rw [mix_out o])
  simp only [reader, Bool.false_eq_true, false_and, dif_neg not_false]
  congr! 3
theorem rd_map {σ τ : Type} (n : Dig) (r : Rest G) (s : σ) (t : τ) (o : Option (Handle G M)) :
    rd n r t o = (rd n r s o).map fun y => (y.1, t) := by cases o <;> rfl
/-- The answer at shifted names is the answer at the names g, and the public state moves to a coarser one. -/
def Steady (o : Names G M → Op (Wide G M) (β × Kept G M)) (u : Pub G) : Prop := ∃ u', Coarser M u u' ∧
  ∀ g δ, o (mix u' g δ) = (o g).map fun r => (r.1, mix u' g δ, u')
/-- A run key that was shown is released. -/
theorem runKey_mix (rid p) (u : Pub G) (g : Names G M) (δ) :
    veiled false (.aid (.runKey rid p)) (mix u g δ, u) = (veiled false (.aid (.runKey rid p)) (g, u)).map fun r => (r.1, mix u g δ, u) := by
  simp only [veiled]
  split_ifs with a b c <;> try rfl
  cases e : num M u.rids rid with
  | none => rfl
  | some k => simp only [Option.elim_some, mix_out (u := u) (h := .inl (k, p)) ⟨rid, num_at e, b⟩]; rfl
/-- The seeds of a fallen party are released. -/
theorem seedsOf_mix (i r th) (u : Pub G) (g : Names G M) (δ) :
    veiled false (.aid (.seedsOf i r th)) (mix u g δ, u) = (veiled false (.aid (.seedsOf i r th)) (g, u)).map fun r => (r.1, mix u g δ, u) := by
  simp only [veiled]
  split_ifs with a
  swap; · rfl
  cases e : sownAt M u.sown i r th with
  | none => rfl
  | some k =>
    obtain ⟨x, m, w⟩ := sownAt_some e
    obtain rfl : x.i = i := (Prod.mk.inj w).1
    simp only [Option.elim_some, fun c => mix_out (u := u) (h := .inr (k, x.i, c)) ⟨x, m, rfl, .inr a⟩]; rfl
theorem steady_send (x : Ser G) (u : Pub G) : Steady (fun f : Names G M => veiled false x (f, u)) u := by
  rcases x with x | ⟨rid, a, b⟩ | rid | x | z | z
  · cases x with
    | cell c => exact ⟨u, .refl u, fun _ _ => rfl⟩
    | ask x =>
      refine ⟨u, .refl u, fun g δ => ?_⟩
      cases x <;> first | rfl | (simp only [veiled, reader_mix]; exact rd_map ..)
    | list rid S => exact ⟨_, .same (u' := { u with rids := enter M u.rids rid, listed := listing u.listed u.fallen rid S }) rfl (fun _ _ => enter_at)
        (fun _ m => m) (fun _ m => m) fun _ m => m, fun _ _ => rfl⟩
    | bindKey rid p =>
      refine ⟨u, .refl u, fun g δ => ?_⟩
      simp only [veiled]; split
      · cases num M u.rids rid <;> rfl
      · rfl
    | showKey rid p =>
      by_cases s : Within u.listed rid p
      · cases e : num M u.rids rid with
        | none => exact ⟨u, .refl u, fun g δ => by simp only [veiled, s, if_true, e]; rfl⟩
        | some k =>
          refine ⟨{ u with shown := (rid, p) :: u.shown }, .same rfl (fun _ _ e => e) (fun _ m => m) (List.subset_cons_self ..) fun _ m => m, fun g δ => ?_⟩
          simp only [veiled, s, if_true, e, Option.elim_some, Op.map]
          rw [mix_out (u := { u with shown := (rid, p) :: u.shown }) (h := .inl (k, p)) ⟨rid, num_at e, .head _⟩]
      · exact ⟨u, .refl u, fun g δ => by simp only [veiled, s, if_false]; rfl⟩
    | runKey rid p => exact ⟨u, .refl u, runKey_mix rid p u⟩
    | bindSeed x c =>
      by_cases s : u.Free x ∧ x.i ∉ u.fallen
      · cases e : num M (enter M u.sown x) x with
        | none => exact ⟨u, .refl u, fun g δ => by simp only [veiled, if_pos s, e]; rfl⟩
        | some k => exact ⟨_, .sow u x, fun g δ => by simp only [veiled, if_pos s, e]; rfl⟩
      · exact ⟨u, .refl u, fun g δ => by simp only [veiled, if_neg s]; rfl⟩
    | showSeed x c =>
      cases e : num M u.sown x with
      | none => exact ⟨u, .refl u, fun g δ => by simp only [veiled, e]; rfl⟩
      | some k =>
        refine ⟨{ u with released := (x.i, x.rid, c) :: u.released },
          .same rfl (fun _ _ e => e) (List.subset_cons_self ..) (fun _ m => m) fun _ m => m, fun g δ => ?_⟩
        simp only [veiled, e, Option.elim_some, Op.map]
        rw [mix_out (u := { u with released := (x.i, x.rid, c) :: u.released }) (h := .inr (k, x.i, c)) ⟨x, num_at e, rfl, .inl (.head _)⟩]
    | addSeeds x y c =>
      refine ⟨u, .refl u, fun g δ => ?_⟩
      simp only [veiled, Op.map]
      cases e : num M u.sown x <;> cases e' : num M u.sown y <;> try rfl
      rename_i k k'
      dsimp only
      split
      swap; · rfl
      next w =>
      have same : u.grp (.inr (k, x.i, c) : Handle G M) = u.grp (.inr (k', y.i, c)) := by
        simp only [Pub.grp, num_at e, num_at e', Option.filter_some, decide_true, if_true, Option.elim_some, (Prod.mk.inj w).1, (Prod.mk.inj w).2]
      have : plus (mix u g δ (.inr (k, x.i, c))) (mix u g δ (.inr (k', y.i, c))) = plus (g (.inr (k, x.i, c))) (g (.inr (k', y.i, c))) := by
        by_cases o : u.Out (.inr (k, x.i, c) : Handle G M)
        · rw [mix_out o, mix_out (out_grp u same o)]
        · simp only [mix, o, if_false, show ¬ u.Out (.inr (k', y.i, c) : Handle G M) from fun w => o (out_grp u same.symm w), same]
          rw [plus_comm (g (.inr (k', y.i, c))), plus_assoc, ← plus_assoc (δ _), plus_self, plus_comm 0, plus_zero]
      exact congrArg (fun z => Op.now (z, mix u g δ, u)) this
    | seedsOf i r th => exact ⟨u, .refl u, seedsOf_mix i r th u⟩
    | dither x salt c => exact ⟨u, .refl u, fun g δ => by simp only [veiled]; cases num M u.sown x <;> rfl⟩
    | setStreams => exact ⟨u, .refl u, fun _ _ => rfl⟩
    | setDither => exact ⟨u, .refl u, fun _ _ => rfl⟩
    | fall j => exact ⟨_, .same (u' := { u with fallen := u.fallen ++ [j] }) rfl (fun _ _ e => e) (fun _ m => m) (fun _ m => m)
        (List.subset_append_left ..), fun _ _ => rfl⟩
  · refine ⟨u, .refl u, fun g δ => ?_⟩
    simp only [veiled]; split_ifs
    exacts [by cases num M u.rids rid <;> rfl, rfl, rfl]
  all_goals exact ⟨u, .refl u, fun _ _ => rfl⟩
theorem probe_mix (x : Ser G) (u : Pub G) (g : Names G M) (δ) : probe false (mix u g δ, u) x = probe false (g, u) x := by
  have fst {β σ τ : Type} (t : τ) (o : Op (Wide G M) (β × σ)) : (o.map fun r => (r.1, t)).map Prod.fst = o.map Prod.fst := by cases o <;> rfl
  rcases x with x | ⟨rid, a, b⟩ | rid | x | z | z <;> try rfl
  · cases x with
    | ask x => cases x <;> first | rfl | (simp only [probe, veiled, reader_mix]; cases reader false (g, u) _ _ <;> rfl)
    | bindKey rid p =>
      simp only [probe, veiled]; split
      · cases num M u.rids rid <;> rfl
      · rfl
    | runKey rid p => exact (congrArg (·.map Prod.fst) (runKey_mix rid p u g δ)).trans (fst ..)
    | bindSeed x c =>
      simp only [probe, veiled]; split
      · cases num M (enter M u.sown x) x <;> rfl
      · rfl
    | seedsOf i r th => exact (congrArg (·.map Prod.fst) (seedsOf_mix i r th u g δ)).trans (fst ..)
    | dither x salt c => simp only [probe, veiled]; cases num M u.sown x <;> rfl
    | _ => rfl
  · simp only [probe, veiled]; split_ifs
    exacts [by cases num M u.rids rid <;> rfl, rfl, rfl]
theorem steady_face (c : Hide.Call (Ser G) (Ser G)) (u : Pub G) : Steady (fun f : Names G M => face false c (f, u)) u := by
  rcases c with x | x | x
  · exact steady_send x u
  all_goals exact ⟨u, .refl u, fun g δ => by simp only [face, probe_mix]; cases probe false (g, u) x <;> rfl⟩
theorem shifted_le (fin : α → Kept G M → ℝ≥0∞) {c : ℝ≥0∞} (last : ∀ a u g, avg (unif (Grp G M → Dig)) (fun δ => fin a (mix u g δ, u)) ≤ c)
    (p : Hide.Player (Ser.Ans (G := G)) (Ser.Ans (G := G)) α) : ∀ u g T,
    avg (unif (Grp G M → Dig)) (fun δ => worth (wideLaw G M) (face false) fin p (mix u g δ, u) T) ≤ c := by
  induction p with
  | ret a => exact fun u g T => by simp only [worth_ret]; exact last a u g
  | draw q k ih => exact fun u g T => by simp only [worth_draw]; rw [avg_comm]; exact (avg_mono _ fun b => ih b u g T).trans_eq (Key.avg_const _ _)
  | ask x k ih =>
    intro u g T
    obtain ⟨u', C, e⟩ := steady_face (M := M) x u
    refine regroup C g (fun f => worth (wideLaw G M) (face false) fin (.ask x k) (f, u) T) fun g' => ?_
    simp only [worth_ask, e, Op.val_map]
    rw [Op.avg_val]
    exact (Op.val_le _ _ (Op.all_true _) fun r T _ => ih r.1 u' g' T).trans_eq (Op.val_const ..)
theorem few_may (r : Rest G) : #(univ.filter fun h : Handle G M => may h r) ≤ M := by
  have (e : Fin M → Handle G M) (u : ∀ h, may h r → ∃ k, e k = h) : #(univ.filter fun h : Handle G M => may h r) ≤ M :=
    (card_le_card (t := univ.image e) fun h m => mem_image.2 ((u h (mem_filter.1 m).2).imp fun _ w => ⟨mem_univ _, w⟩)).trans
      (card_image_le.trans_eq (by simp))
  rcases r with ⟨a, b⟩ | ⟨_, p⟩ | ⟨_, i, c⟩ | ⟨_, _, i, c⟩
  · exact this (fun k => .inl (k, pairOf a b)) (by rintro (⟨k, _⟩ | _) w; exacts [⟨k, by rw [← w]⟩, w.elim])
  · exact this (fun k => .inl (k, p)) (by rintro (⟨k, _⟩ | _) w; exacts [⟨k, by rw [← w]⟩, w.elim])
  · exact this (fun k => .inr (k, i, c)) (by rintro (_ | ⟨k, _⟩) w; exacts [w.elim, ⟨k, by rw [← w]⟩])
  · exact this (fun k => .inr (k, i, c)) (by rintro (_ | ⟨k, _⟩) w; exacts [w.elim, ⟨k, by rw [← w]⟩])
theorem hit_le (x : Ser G) (u : Pub G) (g : Names G M) :
    avg (unif (Grp G M → Dig)) (fun δ => indB (decide (Waits (mix u g δ, u) x))) ≤ .ofReal (M / Fintype.card Dig) := by
  cases e : x.split with
  | none => simp [Waits, e, indB, Key.avg_const]
  | some z =>
    calc _ ≤ avg (unif (Grp G M → Dig)) fun δ => ∑ h ∈ univ.filter (fun h : Handle G M => may h z.2),
            indB (decide (δ (u.grp h) = plus z.1 (g h))) := by
          refine avg_mono _ fun δ => ?_
          by_cases w : Waits (mix u g δ, u) x
          · obtain ⟨z', m, h, o, n, y⟩ := w
            cases e.symm.trans m
            refine le_trans ?_ (single_le_sum (f := fun h => indB (decide (δ (u.grp h) = plus z.1 (g h)))) (fun _ _ => zero_le)
              (mem_filter.2 ⟨mem_univ h, y⟩))
            have : δ (u.grp h) = plus z.1 (g h) := by
              rw [← n, show (mix u g δ, u).1 h = plus (g h) (δ (u.grp h)) from if_neg o, plus_comm (g h), plus_cancel]
            simp only [indB, this, decide_true, if_true]; split <;> simp
          · simp [indB, w]
      _ ≤ _ := by
          rw [Key.avg_sum]
          simp only [avg_name, sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, div_eq_mul_inv]
          exact mul_le_mul' (by exact_mod_cast few_may z.2) le_rfl
theorem cloak_hidden : Hide.Hidden (cloak G M) (M / Fintype.card Dig) := fun P => by
  let out (o : Option (Ser G)) (s : Kept G M) : Bool := o.any fun x => decide (Waits s x)
  have e : (fun (o : Option (Ser G)) s => o.elim (pure false) ((cloak G M).hit s)) = fun o s => .ret (out o s) := by
    funext o s; cases o <;> rfl
  unfold Hide.names
  rw [e, cloak_chance]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have start (g : Names G M) (δ) : mix {} g δ = fun h => plus (g h) (δ (.inr h)) := funext fun h => by
    rcases h with h | h <;> simp [mix, Pub.Out, Pub.grp]
  refine avg_shifts (p := unif (Grp G M → Dig)) (fun δ h => δ (.inr h)) _ fun g => ?_
  simp only [← start]
  refine shifted_le _ (fun o u g => ?_) P {} g _
  cases o with
  | none => simp [out, indB, Key.avg_const]
  | some x => exact hit_le x u g
end MoulinMajority.Adaptive.Sealed.OnBytes.Naming
