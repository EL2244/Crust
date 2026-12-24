import EarnedProperties.Proof.SetsRun
import RimeEarned.Main
/-! # Any signer set: the union over sets, the counts of calls and the bounds -/
noncomputable section
namespace EarnedProperties.Sets
open Classical Finset Function Common RimeCapped Row RimeCapped.Counts
open RimeEarned (Price Purse Answer Rise rises)
open RimeCapped.Any (Party PieceSet Signers Masked Tag Key Checks Keyed nearest)
open RimeEarned.AnySet (Request Purses turned after)
open scoped ENNReal
variable {G : Sharing} {pr : Price} {D : Any.Draws G} {V : PieceSet G} {late : Bool} {a : Rho × Mat} {key : Key G} {checks : Checks G} {o : Party G}
  {C₀ : Finset (Party G)} {e : ℕ} {𝒜 : Attacker D} {α : Type}

/-! ## The union -/
variable (pr D late C₀ 𝒜) in
def playWith (new : Key G → Checks G → Forgery → State G → Prop) : Any.Code D Prop := do
  let a ← sample (unif (Rho × Mat)); let key ← sample D.key; let checks ← sample D.checks
  (𝒜 (a, checks)).serve (answer pr D late a key checks) (start C₀) >>= endA D a (new key checks)
def Sized (late : Bool) (e : ℕ) (key : Key G) (checks : Checks G) (o : Forgery) (s : State G) : Prop :=
  #{i | i ∈ s.down ∨ o.1 ∈ (s.seats i).state.approved} ≤ e ∧ (¬ late → ∀ i ∉ s.down, ∀ S : Signers G, i ∈ S.1 → G.check (key.rest i S) (checks i))
theorem chance_eq : chance pr D late C₀ e 𝒜 = (worth (lawOf D) (playWith pr D late C₀ 𝒜 (Sized late e)) fun _ => none).toReal :=
  pr_aside _ (lawOf D) (fun _ => rfl) (by rintro (_ | _) <;> rfl) _
theorem covered (he : e < G.ρ.T) (hT : G.ρ.T ≤ G.N) : Covered (holding G.N G.ρ.T e) {V : PieceSet G | C₀ ⊆ V.1} (playWith pr D late C₀ 𝒜 (Sized late e))
    fun V => playWith pr D late C₀ 𝒜 fun key checks => Serves late key checks V := by
  have any {α : Type} (d : Any.Code D α) : Leaves (fun _ => True) d := leaves_all (fun _ => trivial) d
  refine .bind (any _) fun a _ => .bind (any _) fun key _ => .bind (any _) fun checks _ =>
    .bind (Counts.leaves_serve (I := fun s : State G => C₀ ⊆ s.fallen) (fun m s h => leaves_mono (answer_grows m s) fun _ z => h.trans z.1) _ (Subset.refl _)) fun r h => ?_
  simp only [endA]
  cases r.2.key with
  | none => exact .pure False.elim
  | some t =>
    simp only [Option.elim_some]
    refine .forged _ _ _ fun _ _ c => ?_
    obtain ⟨W, hW, le⟩ : ∃ W : Finset (Party G), (∀ i, i ∈ W ↔ i ∈ r.2.down ∨ r.1.1 ∈ (r.2.seats i).state.approved) ∧ #W ≤ e :=
      ⟨_, fun i => by simp only [mem_filter, mem_univ, true_and], c.1⟩
    refine ⟨univ.filter fun V : PieceSet G => W ⊆ V.1, ?_, fun V hV => ?_⟩
    · rw [card_holding W (by omega)]; exact holding_anti le (by omega) (by omega)
    · have hV := (mem_filter.1 hV).2
      exact ⟨mem_filter.2 ⟨mem_univ _, fun l hl => hV ((hW l).2 (.inl (mem_down.2 (.inl (h hl)))))⟩, fun l hl => hV ((hW l).2 hl), c.2⟩
theorem key_at (F : Key G → ℝ≥0∞) : mean D.key F = mean (drawsAt D V).key fun k => F (keyOf V k) := by
  simp only [Any.Draws.key, Any.keys, mean_bind', mean_pure']
  rfl
theorem served (hT : G.ρ.T ≤ G.N) : worth (lawOf D) (playWith pr D late C₀ 𝒜 fun key checks => Serves late key checks V) (fun _ => none) ≤
    worth (lawOf (drawsAt D V)) (RimeEarned.AnySet.play pr (drawsAt D V) late 0 .approval (toStatic pr D late V o C₀ 𝒜)) fun _ => none := by
  simp only [playWith, RimeEarned.AnySet.play, worth_sample]
  refine mean_mono _ fun a _ => ?_
  rw [key_at (V := V)]
  exact mean_mono _ fun key _ => mean_mono _ fun checks _ => run_le hT C₀ _ _

/-! ## The calls of the layer -/
theorem calls_elim {Q β : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} (y : Option β) {p : Prog Q R α} {f : β → Prog Q R α} (h : p.Calls c n)
    (h' : ∀ b, (f b).Calls c n) : (y.elim p f).Calls c n := by cases y; exacts [h, h' _]
section
variable {c : Request (moved G V) Bytes → Bool} {k j : ℕ} (h : ∀ m, (c m).toNat ≤ if m.isOracle then k else j)
include h
theorem down_calls (m) : (down D V m).Calls (onLeft _ c) (if m.isOracle then k else j) := ⟨h m, fun _ => trivial⟩
/-- The calls of hashes in code that runs inside the layer. -/
def hashed : Call G → Bool | .inr (.inr _) => false | _ => true
theorem marks : Marks (G := G) hashed 1 fun _ => True := ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ _ _ _ => rfl⟩
theorem route_calls {p : Any.Code D α} {n : ℕ} (hp : p.Calls hashed n) : (p.via (route D V o)).Calls (onLeft _ c) (k * n) := by
  refine .via (fun z => ?_) hp
  rcases z with _ | _ | _
  exacts [(down_calls h _).mono (Nat.mul_one k).ge, ((down_calls h _).mono (Nat.mul_one k).ge).map, .call_zero rfl _]
theorem holder_calls (hT : G.ρ.T ≤ G.N) (m : Request G Bytes) (d : Desk G) :
    (toHolder D a V o m d).Calls (onLeft _ c) (if m.isOracle then k else j + k * (2 * G.N + 3 * G.ρ.K + 7)) := by
  have M := marks (G := G) h
  have after {β : Type} {m'} {f : _ → Above D V β} (e : m'.isOracle = false) (n : ℕ) (hf : ∀ r, (f r).Calls (onLeft _ c) (k * n))
      (l : n ≤ 2 * G.N + 3 * G.ρ.K + 7 := by omega) : (down D V m' >>= f).Calls (onLeft _ c) (j + k * (2 * G.N + 3 * G.ρ.K + 7)) :=
    (down_calls h m').bind_le hf (by rw [e]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _)
  rcases m with ⟨u, m⟩ | ⟨u, x, js⟩ | ⟨u, v⟩
  · cases m with
    | hash y => exact (down_calls h _).map
    | ask z => exact (down_calls h _).map.map
    | deal => trivial
    | name => trivial
    | respond => trivial
    | commit => exact ((down_calls h _).mono le_self_add).map
    | expire => exact ((down_calls h _).mono le_self_add).map
    | «open» => exact after rfl 1 fun _ => .ite trivial (route_calls h (M.ask _)).map
    | refine =>
      refine after rfl (G.ρ.T * 1 + (G.ρ.K * 1 + 1)) fun _ => .ite trivial (route_calls h ((Prog.Calls.each fun _ => (M.ask _).map).bind fun _ =>
        (Prog.Calls.each fun i => ?_).bind fun _ => (M.ask _).bind (b := 0) fun _ => trivial))
      rename_i es _ _
      cases es i; exacts [trivial, (M.ask _).map]
    | reveal =>
      refine after rfl (2 * 1 + (1 + G.N * 1)) fun r => ?_
      cases r
      exacts [trivial, route_calls h ((Prog.Calls.digest M.hashed ..).bind fun _ => (M.ask _).bind fun _ =>
        (Prog.Calls.each fun _ => .ite (M.tag trivial (.inl rfl) _) (by trivial)).bind (b := 0) fun _ => by trivial)]
    | sign =>
      refine (route_calls h (n := G.N * 1) (.each fun _ => .ite (M.tag trivial (.inl rfl) _) (by trivial))).bind_le (b := j + k * (G.ρ.T * 1 + G.ρ.K * (2 * 1)))
        (fun _ => .ite ((down_calls h _).mono le_self_add).map ((down_calls h _).bind fun _ => .ite trivial (route_calls h
          ((Prog.Calls.each fun _ => (M.ask _).map).bind fun _ => Prog.Calls.bind_le (a := G.ρ.K * (2 * 1)) (b := 0) (.each fun i => ?_) (fun _ => trivial) le_rfl)))) ?_
      · exact calls_elim _ trivial fun _ => .challengeOf M.hashed ..
      · have := Nat.mul_le_mul_left k hT
        simp only [RimeEarned.AnySet.Request.isOracle, Any.Move.isOracle, Bool.false_eq_true, if_false]; nlinarith
  · refine after rfl G.ρ.K fun r => ?_
    cases r with
    | sent z => exact route_calls h (((RimeEarned.calls_mapM (k := 1) (fun _ => (M.masks trivial ..).map) _).mono
        ((Nat.one_mul _).trans_le (List.length_take_le ..))).bind (b := 0) fun _ => by trivial)
    | _ => trivial
  · exact ((down_calls h _).mono le_self_add).map
theorem layer_calls (hT : G.ρ.T ≤ G.N) (m : Move G) (d : Desk G) :
    (layer pr D late a key checks V o m d).Calls (onLeft _ c) (if m.isOracle then k else j + k * (2 * G.N + 3 * G.ρ.K + 7)) := by
  cases m with
  | ask m =>
    refine .ite (Prog.Calls.map (Prog.Calls.mono (route_calls h (Prog.Calls.map (.serve (k := 1) (fun z _ => ((Prog.Calls.call z).mono (Nat.one_mul _).ge).map)
      ((marks h).party hT m trivial _ (fun _ _ => trivial) _) _))) ?_)) (holder_calls h hT m d)
    cases e : m.isOracle <;> simp [Move.isOracle, e]
  | deal => exact ((down_calls h _).mono le_self_add).map
  | name => exact (down_calls h _).bind_le (b := 0) (fun _ => trivial) le_self_add
  | corrupt => trivial
  | keyed z => exact Prog.Calls.map ((route_calls h (n := 0) (.ite (Prog.Calls.call_zero (by rfl) 0).map (by trivial))).mono (Nat.zero_le _))
end
theorem counted (hT : G.ρ.T ≤ G.N) {q n : ℕ} (c : Counted D 𝒜 q n) :
    RimeEarned.AnySet.Counted (drawsAt D V) (toStatic pr D late V o C₀ 𝒜) (calls G q n) n := by
  rintro ⟨a, shown, cs⟩
  have all (b : Request (moved G V) Bytes → Bool) (k j : ℕ) (h : ∀ m, (b m).toNat ≤ if m.isOracle then k else j) :
      Law.Calls b (toStatic pr D late V o C₀ 𝒜 (a, shown, cs)) (k * q + (j + k * (2 * G.N + 3 * G.ρ.K + 7)) * n) :=
    calls_aside _ (Law.calls_map.2 (calls_serve_two (fun m d => (layer_calls h hT m d).law) (c _).1 (c _).2 _))
  exact ⟨Law.calls_mono (all _ 1 0 fun m => by cases m.isOracle <;> simp) (by simp [calls]), Law.calls_mono (all _ 0 1 fun m => by cases m.isOracle <;> simp) (by simp)⟩

/-! ## The claims -/
theorem keeps {i : Party G} (m : Move G) (s : State G) : Leaves (fun r => Rise (m.opens i) G.ρ.K ((s.seats i).state.books i).att ((r.2.seats i).state.books i).att ∧
    Rise (m.copies i) 1 (s.seats i).purse.copies (r.2.seats i).purse.copies) (answer pr D late a key checks m s) := by
  cases m with
  | ask m =>
    refine leaves_map (leaves_mono (leaves_logged _ (party_keeps (Good := fun _ => True) m trivial (s.at (target m)) (fun _ _ => trivial) _) _) fun r k => ?_)
    by_cases e : i = target m
    · subst e
      simp only [update_self, Move.opens, Move.copies, decide_true, Bool.and_true]
      exact ⟨k.1.2 _, k.2⟩
    · simp only [update_of_ne e]; exact ⟨.inl rfl, .inl rfl⟩
  | deal => rw [answer]; split_ifs <;> exact ⟨.inl rfl, .inl rfl⟩
  | name => rw [answer]; split_ifs <;> exact ⟨.inl rfl, .inl rfl⟩
  | corrupt l => exact ⟨.inl rfl, .inl rfl⟩
  | keyed z => rw [answer]; split_ifs; exacts [leaves_map (leaves_all (fun _ => ⟨.inl rfl, .inl rfl⟩) _), ⟨.inl rfl, .inl rfl⟩]
theorem rationed : Rationed := fun G pr D late a key checks C₀ B i n hn c1 c2 _ g t r hr c => by
  have k (m s) := keeps (pr := pr) (D := D) (late := late) (a := a) (key := key) (checks := checks) (i := i) m s
  have a1 := rises (I := fun _ => True) (μ := fun s : State G => ((s.seats i).state.books i).att) (fun m s _ => leaves_mono (k m s) fun _ z => ⟨trivial, z.1⟩) c1
    trivial rfl g t r hr
  have a2 := rises (I := fun _ => True) (μ := fun s : State G => (s.seats i).purse.copies) (fun m s _ => leaves_mono (k m s) fun _ z => ⟨trivial, z.2⟩) c2
    trivial rfl g t r hr
  exact (mem_down.1 c).resolve_right (by omega)
theorem toStatic_holds : ToStatic := fun G pr D late C₀ e o 𝒜 he hT => by
  refine ⟨?_, fun _ _ c _ => counted hT c⟩
  rw [chance_eq]
  refine (toReal_covered (y := fun V => worth (lawOf (drawsAt D V)) (RimeEarned.AnySet.play pr (drawsAt D V) late 0 .approval (toStatic pr D late V o C₀ 𝒜))
    fun _ => none) (fun _ => worth_le_one ..) ((covered he hT _ _).trans (sum_le_sum fun V _ => served hT))).trans_eq (sum_congr rfl fun V _ => ?_)
  exact (pr_aside _ (lawOf _) (fun _ => rfl) (by rintro (_ | _) <;> rfl) _).symm
theorem guess : Guess := fun G pr D late C₀ e o 𝒜 B he hT h0 hB => by
  have h := le_factor (Nat.choose_pos (by omega)) (toStatic_holds G pr D late C₀ e o 𝒜 he hT).1 fun V hV => hB V (mem_filter.1 hV).2
  rw [card_holding C₀ (by omega)] at h
  refine ⟨h, fun z => ?_⟩
  rw [← holding_ratio (by omega) (by omega)]
  simpa only [z, card_empty, Nat.sub_zero] using h
theorem fit_at {κ ℓ} (F : Any.Fit G κ ℓ) : Any.Fit (moved G V) κ ℓ := ⟨F.row, F.sizes, F.widths, F.pieces, F.joint, F.levels, F.check⟩
theorem near_at {κ} (N : D.Near κ) : (drawsAt D V).Near κ := ⟨N.piece, N.nonce, N.finer, N.accept, N.pair⟩
theorem unforgeable : Unforgeable := fun G κ ℓ F pr E D N C₀ e o 𝒜 q n he c => by
  have h := (toStatic_holds G pr D false C₀ e o 𝒜 he F.sizes.2.1.le).1
  have b (V) := RimeEarned.Main.unforgeableAny (moved G V) κ ℓ (fit_at F) pr 0 E (drawsAt D V) (near_at N) Bytes .approval _ _ n
    (counted (pr := pr) (late := false) (V := V) (o := o) (C₀ := C₀) F.sizes.2.1.le c)
  exact ⟨h.trans (sum_le_sum fun V _ => (b V).1), fun g => h.trans (sum_le_sum fun V _ => (b V).2 g)⟩
theorem noCheck : NoCheck := fun G κ ℓ U F hp hc pr E D N C₀ e o 𝒜 q n he c => by
  have h := (toStatic_holds _ pr D true C₀ e o 𝒜 he F.sizes.2.1.le).1
  have b (V : PieceSet G) := RimeEarned.Main.noCheckAny (moved G V) κ ℓ U (fit_at (G := RimeEarned.AnySet.above G G.ρ.Z) (V := V) F) hp hc pr 0 E (drawsAt D V) (near_at N) Bytes .approval _ _ n
    (counted (D := D) (pr := pr) (late := true) (V := V) (o := o) (C₀ := C₀) F.sizes.2.1.le c)
  exact ⟨h.trans (sum_le_sum fun V _ => (b V).1), fun g => h.trans (sum_le_sum fun V _ => (b V).2 g)⟩
theorem figures : Figures := fun r hr t ht C pr E n' f hn D N e o 𝒜 q n x y he c h1 h2 hx => by
  have F := RimeCapped.Any.Main.rows.1 r hr t ht C n' f
  refine (guess _ pr D false ∅ e o 𝒜 _ he F.sizes.2.1.le (Nat.zero_lt_of_lt he) fun V _ => ?_).2 rfl
  refine (RimeEarned.Main.figures r hr t ht V pr 0 E n' f hn (drawsAt D V) (near_at N) Bytes .approval _ _ n (counted F.sizes.2.1.le c) h1 h2).trans ?_
  have p : 0 ≤ r.power := by
    obtain ⟨-, -, -, -, a, -⟩ := Any.Rows.shown_ok r hr
    rw [Any.Rows.power_eq]
    exact_mod_cast mul_nonneg (le_trans (by norm_num) a) (by norm_num)
  have k0 : 0 ≤ Any.keyTerm (drawsAt D V) .approval (Any.front (drawsAt D V) (RimeEarned.AnySet.toCounts pr _ (toStatic pr D false V o ∅ 𝒜))) := by
    unfold Any.keyTerm; split_ifs <;> exact abs_nonneg _
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow k0 (hx V).1 p) ?_) (by positivity))
  exact (one_mul _).trans_le (Real.rpow_le_rpow ENNReal.toReal_nonneg (hx V).2 p)
end EarnedProperties.Sets
