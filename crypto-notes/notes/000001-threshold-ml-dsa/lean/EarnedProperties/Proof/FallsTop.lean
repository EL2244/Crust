import EarnedProperties.Proof.Falls
import RimeEarned.Main
/-! # One signer set: the union over parties, the counts of calls and the bound -/
noncomputable section
namespace EarnedProperties.Fixed
open Classical Finset Function Common RimeCapped Row RimeEarned RimeCapped.Counts
open scoped ENNReal
variable {ρ : Row} {pr : Price} {D : RimeCapped.Draws ρ} {i : Fin ρ.T} {a : Rho × Mat} {x : Fin ρ.T → Pair} {cp : ℕ} {w : Win} {C₀ : Finset (Fin ρ.T)}
  {e : ℕ} {𝒜 : Attacker D}

variable (pr D C₀ 𝒜) in
def playWith (new : Forgery → State ρ → Bytes → Prop) : Code D Prop := do
  let a ← sample (unif (Rho × Mat))
  (every (← each ρ.T fun _ => sample (D.search 64))).elim (pure False) fun y =>
    (𝒜 (a, fun l => (y l).2)).serve (answer pr D a fun l => (y l).1) (start C₀) >>= endA D a new
theorem chance_eq : chance pr D cp w C₀ e 𝒜 =
    (worth (lawA D) (playWith pr D C₀ 𝒜 fun o s y => #(s.clear cp w o.1 y)ᶜ ≤ e) fun _ => none).toReal :=
  pr_aside _ (lawA D) (fun _ => rfl) (by rintro (_ | _) <;> rfl) _
theorem covered : Covered (ρ.T - e) C₀ᶜ (playWith pr D C₀ 𝒜 fun o s y => #(s.clear cp w o.1 y)ᶜ ≤ e)
    fun i => playWith pr D C₀ 𝒜 fun o s y => i ∈ s.clear cp w o.1 y := by
  have any {α : Type} (d : Code D α) : Leaves (fun _ => True) d := leaves_all (fun _ => trivial) d
  refine .bind (any _) fun a _ => .bind (any _) fun v _ => ?_
  cases every v with
  | none => exact .pure False.elim
  | some y =>
    refine .bind (Counts.leaves_serve (I := fun s : State ρ => C₀ ⊆ s.fallen) (fun m s h => leaves_mono (fallen_grows m s) fun _ => h.trans) _ (Subset.refl _))
      fun r h => ?_
    simp only [endA]
    cases r.2.key with
    | none => exact .pure False.elim
    | some t =>
      simp only [Option.elim_some]
      refine .forged _ _ _ fun _ y c => ⟨r.2.clear cp w r.1.1 y, ?_, fun l hl => ⟨mem_compl.2 fun q => (mem_clear.1 hl).1 (h q), hl⟩⟩
      have := card_add_card_compl (r.2.clear cp w r.1.1 y)
      rw [Fintype.card_fin] at this; omega
theorem every_update {α : Type} [Inhabited α] {n : ℕ} (v : Fin n → Option α) (i : Fin n) (r : Option α) :
    every (update v i r) = r.bind fun b => (every (update v i (some default))).map (update · i b) := by
  have all (b : α) : (∀ j, (update v i (some b) j).isSome) ↔ ∀ j, (update v i (some default) j).isSome :=
    forall_congr' fun j => by by_cases h : j = i <;> simp [h]
  rcases r with _ | b
  · exact if_neg fun h => by simpa using h i
  · simp only [every, all b, Option.bind_some]
    split_ifs
    · refine congrArg some (funext fun j => ?_)
      by_cases h : j = i <;> simp [h]
    · rfl
theorem served : worth (lawA D) (playWith pr D C₀ 𝒜 fun o s y => i ∈ s.clear cp w o.1 y) (fun _ => none) ≤
    worth (law0 D) (RimeEarned.play pr D i cp w (toStatic pr D i C₀ 𝒜)) fun _ => none := by
  rw [playWith, RimeEarned.play, worth_sample, worth_sample]
  refine mean_mono _ fun a _ => ?_
  rw [worth_bind, Draws.each (fun _ => .sample _), mean_each_update _ i, worth_sample]
  refine mean_mono _ fun r _ => ?_
  rcases r with _ | ⟨y, cs⟩
  · refine (mean_le _ fun v _ => ?_).trans zero_le
    rw [every_update]; exact (worth_dead id _).le
  have d : Draws (each ρ.T fun l => if l = i then pure (some (0, cs)) else sample (D.search 64) : Prog (Request ρ Bytes) (Request.Reply D) _)
      (each ρ.T fun l => if l = i then pure (some (0, cs)) else D.search 64) := .each fun l => by split_ifs; exacts [.pure _, .sample _]
  simp only [Option.elim_some, toStatic, serve_seq, LawfulMonad.bind_assoc]
  rw [worth_bind (Prog.serve ..), mean_lawWith_serve, d, mean_each_plant]
  refine mean_mono _ fun v _ => ?_
  rw [every_update v i (some (y, cs)), every_update v i (some (0, cs))]
  rcases every (update v i (some default)) with _ | z
  · exact (worth_dead id _).le.trans zero_le
  simp only [Option.bind_some, Option.map_some, Option.elim_some]
  have e1 : (fun l => (update z i (y, cs) l).2) = fun l => (update z i (0, cs) l).2 := funext fun l => by by_cases h : l = i <;> simp [h]
  have := run_le (pr := pr) (a := a) (i := i) (x := fun l => (update z i (y, cs) l).1) (x' := fun l => (update z i (0, cs) l).1)
    (fun l h => by simp [h]) cp w C₀ (𝒜 (a, fun l => (update z i (0, cs) l).2))
  rw [update_self] at this
  rw [e1]
  exact this

theorem route_calls (o : Request ρ Bytes → Bool) (k : ℕ) (h : ∀ m, m.isOracle → (o m).toNat ≤ k) (c) : Law.Calls (onLeft _ o) (route D c) k := by
  rcases c with _ | _ | _
  exacts [Hop.calls_call _ (h _ rfl), Hop.calls_call _ (h _ rfl), Hop.calls_call _ (Nat.zero_le _)]
theorem answer_calls (m : Move ρ) (s : State ρ) : Law.Calls (fun _ => true) (answer pr D a x m s) (if m.isOracle then 1 else Keygen.stepCalls ρ) := by
  have one (l c) : Law.Calls (fun _ => true) (asParty D l c) 1 := by rcases c with _ | _ | _ <;> exact Hop.calls_one _
  cases m with
  | ask l m =>
    rw [answer]
    cases barred D m with
    | some no => trivial
    | none =>
      refine Law.calls_map.2 (Law.calls_mono (calls_serve_all (fun c k => Law.calls_map.2 (one l c)) ?_ _) (Nat.one_mul _).le)
      split_ifs with h
      · rcases m with ⟨u, m⟩ | _ | _ <;> try cases h
        cases m <;> first | exact Law.calls_map.2 (Law.calls_map.2 (Hop.calls_one _)) | cases h
      · exact Keys.party_calls ..
  | own l d => exact Hop.calls_ite (Law.calls_map.2 (one ..)) trivial
  | _ => trivial
theorem layer_calls (o : Request ρ Bytes → Bool) (k j : ℕ) (h : ∀ m, (o m).toNat ≤ if m.isOracle then k else j) (m : Move ρ) (s : State ρ) :
    Law.Calls (onLeft _ o) (layer pr D a x i m s) (if m.isOracle then k else j + k * Keygen.stepCalls ρ) := by
  have inside (m : Move ρ) : Law.Calls (onLeft _ o) ((answer pr D a x m s).via (route D)) (if m.isOracle then k else k * Keygen.stepCalls ρ) := by
    have := Hop.calls_via (k := k) (answer_calls (pr := pr) (a := a) (x := x) m s) fun c => by
      simpa using route_calls (D := D) o k (fun m e => by simpa [e] using h m) c
    split_ifs at this ⊢ <;> simpa using this
  have down (m) : Law.Calls (onLeft _ o) (down D m) (if m.isOracle then k else j) := Hop.calls_call _ (h m)
  cases m with
  | ask l m =>
    rw [layer]
    refine Hop.calls_ite (Law.calls_map.2 ?_) (Law.calls_mono (inside _) (by split_ifs <;> omega))
    cases barred D m with
    | some no => trivial
    | none => exact Law.calls_mono (down m) (by cases h : m.isOracle <;> simp [Move.isOracle, h])
  | deal extra => exact Law.calls_map.2 (Law.calls_mono (down _) le_self_add)
  | name gid => exact Hop.calls_add (down _) fun _ => inside (.name gid)
  | corrupt l => trivial
  | own l d => exact inside (.own l d)
theorem counted {q n : ℕ} (c : Counted D 𝒜 q n) : RimeEarned.Counted D (toStatic pr D i C₀ 𝒜) (calls ρ q n) n := by
  rintro ⟨a, cs⟩
  have all (o : Request ρ Bytes → Bool) (k j : ℕ) (h : ∀ m, (o m).toNat ≤ if m.isOracle then k else j) :
      Law.Calls o (toStatic pr D i C₀ 𝒜 (a, cs)) (k * q + (j + k * Keygen.stepCalls ρ) * n) := by
    refine Law.calls_mono (Hop.calls_add (Hop.calls_each (n := 0) fun l => Hop.calls_ite trivial (Hop.calls_sample _)) fun v => ?_) (by rw [Nat.mul_zero, Nat.zero_add])
    cases every v with
    | none => trivial
    | some y => exact calls_aside _ (Law.calls_map.2 (calls_serve_two (layer_calls o k j h) (c _).1 (c _).2 _))
  refine ⟨Law.calls_mono (all _ 1 0 fun m => by cases m.isOracle <;> simp) ?_, Law.calls_mono (all _ 0 1 fun m => by cases m.isOracle <;> simp) (by simp)⟩
  unfold calls Keygen.stepCalls
  simp only [one_mul, zero_add]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem toStatic_holds : ToStatic := fun ρ pr D cp w C₀ e 𝒜 => by
  refine ⟨?_, fun _ _ c _ => counted c⟩
  rw [chance_eq]
  refine (toReal_covered (y := fun i => worth (law0 D) (RimeEarned.play pr D i cp w (toStatic pr D i C₀ 𝒜)) fun _ => none) (fun _ => worth_le_one ..)
    ((covered _ _).trans (sum_le_sum fun i _ => served))).trans_eq (sum_congr rfl fun i _ => ?_)
  exact (pr_aside _ (law0 D) (fun _ => rfl) (by rintro (_ | _) <;> rfl) _).symm
theorem guess : Guess := fun ρ pr D cp w C₀ e 𝒜 B he hB => by
  have h := le_factor (Nat.sub_pos_of_lt he) (toStatic_holds ρ pr D cp w C₀ e 𝒜).1 fun i hi => hB i (mem_compl.1 hi)
  rw [card_compl, Fintype.card_fin] at h
  refine ⟨h, fun z => ?_⟩
  have r := holding_ratio (N := ρ.T) (t := ρ.T - 1) (e := e) (by omega) (by omega)
  obtain ⟨k, hk⟩ : ∃ k, ρ.T - e = k + 1 := ⟨ρ.T - e - 1, by omega⟩
  obtain ⟨T, hT⟩ : ∃ T, ρ.T = T + 1 := ⟨ρ.T - 1, by omega⟩
  rw [show ρ.T - 1 - e = k by omega, hk, Nat.choose_succ_self_right] at r
  rw [z, card_empty, Nat.sub_zero, hk] at h
  rw [← r]
  convert h using 3
  rw [hT, Nat.add_sub_cancel, Nat.choose_succ_self_right]
theorem unforgeable : Unforgeable := fun ρ κ F pr cp E D N w C₀ e 𝒜 q n c => by
  have h := (toStatic_holds ρ pr D cp w C₀ e 𝒜).1
  have b (i) := RimeEarned.Main.unforgeable ρ κ F pr cp E D N Bytes i w _ _ n (counted (pr := pr) (i := i) (C₀ := C₀) c)
  exact ⟨h.trans (sum_le_sum fun i _ => (b i).1), fun g => h.trans (sum_le_sum fun i _ => (b i).2 g)⟩
theorem noCheck : NoCheck := fun ρ κ U F hp pr cp E D N w C₀ e 𝒜 q n c => by
  have h := (toStatic_holds _ pr D cp w C₀ e 𝒜).1
  have b (i) := RimeEarned.Main.noCheck ρ κ U F hp pr cp E D N Bytes i w _ _ n (counted (pr := pr) (i := i) (C₀ := C₀) c)
  exact ⟨h.trans (sum_le_sum fun i _ => (b i).1), fun g => h.trans (sum_le_sum fun i _ => (b i).2 g)⟩
theorem keeps (m : Move ρ) (s : State ρ) (h : ∀ l, RimeEarned.Fixed.Inv pr (s.seats l).state (s.seats l).purse) :
    Leaves (fun r => (∀ l, RimeEarned.Fixed.Inv pr (r.2.seats l).state (r.2.seats l).purse) ∧
      Rise (m.opens i) ρ.K (s.seats i).state.books.att (r.2.seats i).state.books.att ∧ Rise (m.copies i) 1 (s.seats i).purse.copies (r.2.seats i).purse.copies)
      (answer pr D a x m s) := by
  cases m with
  | ask l m =>
    rw [answer]
    cases barred D m with
    | some no => exact ⟨h, .inl rfl, .inl rfl⟩
    | none =>
      refine leaves_map (leaves_mono (leaves_logged _ (RimeEarned.Fixed.keep m ({ (s.seats l).state with key := s.key, gid := s.gid }, _) (h l)) _)
        fun r k => ⟨fun l' => ?_, ?_, ?_⟩)
      · by_cases e : l' = l
        · subst e; simpa only [update_self] using k.1
        · simpa only [update_of_ne e] using h l'
      all_goals by_cases e : i = l
      · subst e; simpa only [update_self, Move.opens, decide_true, Bool.and_true] using k.2.1
      · exact .inl (by simp only [update_of_ne e])
      · subst e; simpa only [update_self, Move.copies, decide_true, Bool.and_true] using k.2.2
      · exact .inl (by simp only [update_of_ne e])
  | deal => rw [answer]; split_ifs <;> exact ⟨h, .inl rfl, .inl rfl⟩
  | name => rw [answer]; split_ifs <;> exact ⟨h, .inl rfl, .inl rfl⟩
  | corrupt l => exact ⟨h, .inl rfl, .inl rfl⟩
  | own l d => rw [answer]; split_ifs; exacts [leaves_map (leaves_all (fun _ => ⟨h, .inl rfl, .inl rfl⟩) _), ⟨h, .inl rfl, .inl rfl⟩]
theorem rationed : Rationed := fun ρ pr D a x C₀ B i n cp c1 c2 _ g t r hr => by
  let I (s : State ρ) := ∀ l, RimeEarned.Fixed.Inv pr (s.seats l).state (s.seats l).purse
  have s0 : I (start C₀) := fun _ => RimeEarned.Fixed.inv_start
  have k (m s) (h : I s) := keeps (D := D) (i := i) (a := a) (x := x) m s h
  exact ⟨rises (I := I) (μ := fun s => (s.seats i).state.books.att) (fun m s h => leaves_mono (k m s h) fun _ z => ⟨z.1, z.2.1⟩) c1 s0 rfl g t r hr,
    (rises (I := I) (μ := fun s => (s.seats i).purse.copies) (fun m s h => leaves_mono (k m s h) fun _ z => ⟨z.1, z.2.2⟩) c2 s0 rfl g t r hr).trans_eq
      (Nat.one_mul _)⟩
end EarnedProperties.Fixed
