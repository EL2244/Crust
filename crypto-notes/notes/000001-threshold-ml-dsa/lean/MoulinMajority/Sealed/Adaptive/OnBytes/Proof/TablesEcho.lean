import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.TablesBase
/-! # A tag between standing parties passes only if it was made -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Thin
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open MoulinMajority.Sealed (via_mapM both_only Only.mapM')
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {α β : Type}
attribute [local irreducible] pairOf
set_option exponentiation.threshold 600

theorem mem_fallen {F : List (Party G)} {j : Party G} : j ∈ @Setup.corrupt (Bad.of F.toFinset) G ↔ j ∈ F := by
  simp [Setup.corrupt, Bad.mem, Fin.val_inj]
theorem opened_pair {F : List (Party G)} {a b : Party G} (h : Opened F (pairOf a b)) : a ∈ F ∨ b ∈ F := by
  unfold pairOf at h
  rcases le_total a b with u | u <;> simp only [Opened, u, min_eq_left, max_eq_right, min_eq_right, max_eq_left] at h
  exacts [h, h.symm]
abbrev Tags (G : Setup) := List (Party G × Party G × Dig × Tagged)
/-- The cell is no tag between standing parties that was not made. -/
def Safe (F : List (Party G)) (made : Tags G) : At G → Prop | .inl (.echo a b v e) => a ∈ F ∨ b ∈ F ∨ (a, b, v, e) ∈ made | _ => True
def Unread (F : List (Party G)) (made : Tags G) (T : Tab (Below G)) : Prop := ∀ z, ¬ Safe F made z → T z = none
theorem Unread.put {F made} (T : Tab (Below G)) (z v) (n : Safe F made z) (h : Unread F made T) : Unread F made (put T z v) := fun y m => by
  rw [put_ne _ _ fun (u : y = z) => m (u ▸ n)]; exact h y m
theorem Unread.mono {F F' made made'} {T : Tab (Below G)} (h : Unread F made T) (a : F ⊆ F') (b : made ⊆ made') : Unread F' made' T := fun z u =>
  h z fun w => u (by
    rcases z with z | z
    · cases z <;> first | exact w.imp (a ·) (.imp (a ·) (b ·)) | trivial
    · trivial)
section
variable [Bad] (s : Mid G)
theorem ask_base : s.ask false = s.vault.ask look base := by
  refine congrArg (s.vault.ask look) (funext fun x => ?_)
  cases x with
  | cover l y v i => dsimp only; split <;> simp [base]
  | markHash v j i y => dsimp only; split <;> simp [base]
  | _ => rfl
/-- The state after a first close without ideal seals. -/
def closedBy (i : Party G) (l : Label) (v : Dig) (S : Finset (Party G)) : Mid G := if s.Gave l v i then s else
  { s with formed := ((l, v, i), S) :: s.formed, fresh := ((others S i).filter fun j => j ∉ G.corrupt ∧ ¬ s.Gave l v j).map (v, ·, i) ++ s.fresh }
theorem close_plain (e : s.held = []) (i l v S last m) : s.close false i l v S last m =
    (·, closedBy s i l v S) <$> (primOf i (.close l v S last m)).via ((open₃ G).plain s.vault) := by
  simp only [primOf, Mid.close, Hop.via_bind, via_mapM, _root_.map_bind]
  refine congrArg _ (funext fun give => congrArg _ (funext fun due => ?_))
  by_cases g : s.Gave l v i <;> cases last <;>
    simp only [closedBy, g, if_true, if_false, pure_bind, e, Bool.false_eq_true, false_and, List.lookup_nil, Option.elim_none, List.append_nil,
      Hop.via_bind, via_mapM, _root_.map_bind] <;> rfl
end
theorem safe_close {F made} (K : Vault G) (i l v S last m) : Only (Safe F made) ((primOf i (.close l v S last m)).via ((open₃ G).plain K)) := by
  simp only [primOf, Hop.via_bind, via_mapM]
  refine (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ?_
  cases last
  · exact ⟨trivial, fun _ => trivial⟩
  · simp only [if_true, Hop.via_bind, via_mapM]
    exact (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _).bind fun _ => ⟨trivial, fun _ => trivial⟩
theorem safe_ask {made} (K : Vault G) (x : Point G) : Only (Safe K.fallen made) (K.ask look base x) :=
  ask_both K (rd := look) (rest := base) (rd' := look) (rest' := base) (fun _ p _ => Only (Safe K.fallen made) p) x
    (fun c u => by cases u <;> first | exact ⟨(opened_pair ‹_›).imp id .inl, fun _ => trivial⟩ | exact ⟨trivial, fun _ => trivial⟩) ⟨trivial, fun _ => trivial⟩
def checking : Svc G → Bool := (· matches .want _ (.check ..))
def Alike (s : Rings G × Vault G) (T : Tab (Below G)) (t : Mid G) (T' : Tab (Below G)) : Prop :=
  T = T' ∧ s.1 = shown s.2 ∧ t.vault = s.2 ∧ t.held = [] ∧ Unread s.2.fallen t.made T
theorem echo_step : Priced (belowLaw G) (belowLaw G) (Law.nest thinning (open₃ G).host) (mid false false) Alike checking (.ofReal (1 / 2 ^ 256)) := by
  rintro x ⟨F₀, K⟩ T t _ W W' d ⟨rfl, e₁, e₂, e, u⟩ h
  obtain ⟨rfl, rfl⟩ : F₀ = shown K ∧ t.vault = K := ⟨e₁, e₂⟩
  have same {γ : Type} (p : Low G γ) (f : γ → x.Ans × Mid G) (F made) (a : Only (Safe F made) p) (u : Unread F made T)
      (hf : ∀ r, (f r).2.held = [] ∧ (f r).2.vault.fallen = F ∧ (f r).2.made = made)
      (l : Law.nest thinning (open₃ G).host x (shown t.vault, t.vault) = (fun r => ((f r).1, shown (f r).2.vault, (f r).2.vault)) <$> p)
      (r : mid false false x t = f <$> p) :
      lazy (belowLaw G) (Law.nest thinning (open₃ G).host x (shown t.vault, t.vault) >>= W) T true ≤
        lazy (belowLaw G) (mid false false x t >>= W') T true + (d + (checking x).toNat * .ofReal (1 / 2 ^ 256)) := by
    rw [l, r, bind_map_left, bind_map_left]
    exact (both_only Unread.put a (fun r T v => h _ _ T _ T ⟨rfl, rfl, rfl, (hf r).1, by rw [(hf r).2.1, (hf r).2.2]; exact v⟩) T u).trans
      (add_le_add le_rfl le_self_add)
  have one : t.held = [] ∧ t.vault.fallen = t.vault.fallen ∧ t.made = t.made := ⟨e, rfl, rfl⟩
  cases x with
  | ora z | side z => exact same (.ask (.inr z) .ret) (·, t) _ _ ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl rfl
  | ask x =>
    exact same _ (·, t) _ _ (safe_ask t.vault x) u (fun _ => one) ((congrArg _ (bind_map_left ..)).trans (_root_.map_bind ..)) (by rw [mid, @ask_base _ (Bad.of _)])
  | fall j =>
    rw [nest_fall] at same; rw [nest_fall]
    by_cases c : j ∈ t.vault.fallen
    · exact same (pure ()) (fun _ => (t.vault.ring j, t)) _ _ trivial u (fun _ => one) (if_pos c) (if_pos c)
    refine same ((t.vault.sources.filter (·.1 = j)).mapM fun x => (open₃ G).opened t.vault.keys j x.2)
      (fun l => (t.vault.ring j, { t with vault := { t.vault with fallen := t.vault.fallen ++ [j], draws := t.vault.draws ++ l } })) _ _
      (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩) _) (u.mono (List.subset_append_left ..) fun _ => id)
      (fun _ => ⟨e, rfl, rfl⟩) ((if_neg c).trans ((pure_bind ..).trans (congrFun (congrArg _ (funext fun l => ?_)) _))) ((if_neg c).trans (_root_.map_bind ..))
    exact congrArg (fun v => (t.vault.ring j, v, _)) (shown_fell rfl rfl)
  | want i x =>
    rw [nest_want] at same; rw [nest_want]
    by_cases c : t.vault.Refuses i x
    · exact same (pure ()) (fun _ => (x.junk, t)) _ _ trivial u (fun _ => one) (if_pos c) (if_pos c)
    have hi : i ∉ t.vault.fallen := fun v => c (.inl v)
    let := Bad.of t.vault.fallen.toFinset
    have r : mid false false (.want i x) t = t.want false false i x := if_neg c
    rw [if_neg c, r] at same ⊢
    cases x with
    | ora z => exact same (.ask (.inr z) .ret) (·, t) _ _ ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl rfl
    | hash x => exact same (base (.hash x.raw)) (fun y => (y, { t with seen := (.inl x, y) :: t.seen })) _ _ ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl rfl
    | nonce w =>
      exact same (look (.nonce i w)) (fun y => (y, { t with seen := (.inr (i, w), y) :: t.seen, vault := t.vault.noted i (.nonce w) })) _ _
        ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl rfl
    | seeds w th => exact same (look (.seeds i w th)) (·, t) _ _ ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl rfl
    | pub x => exact same _ (·, t) _ _ (safe_ask t.vault x) u (fun _ => one) (congrArg _ (bind_pure (t.vault.ask look base x))) (by rw [Mid.want, ask_base])
    | runKey j rid => exact same (look (.key rid (pairOf i j))) (·, t) _ _ ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl rfl
    | tag j v y =>
      exact same (look (.echo i j v y)) (·, { t with made := (i, j, v, y) :: t.made }) _ _ ⟨.inr (.inr (.head _)), fun _ => trivial⟩
        (u.mono (fun _ => id) (List.subset_cons_self ..)) (fun _ => ⟨e, rfl, rfl⟩) rfl rfl
    | close l v S last m =>
      have k : (closedBy t i l v S).vault = t.vault ∧ (closedBy t i l v S).held = [] ∧ (closedBy t i l v S).made = t.made := by
        unfold closedBy; split_ifs <;> exact ⟨rfl, e, rfl⟩
      exact same _ (·, closedBy t i l v S) _ _ (safe_close t.vault i l v S last m) u (fun _ => ⟨k.2.1, by rw [k.1], k.2.2⟩) (by simp only [k.1]; rfl)
        (by rw [Mid.want, if_neg (by simp), close_plain t e])
    | due v S y =>
      exact same ((others S i).mapM fun j => look (.mark .view j i v)) (fun l => (decide (y = total l), t)) _ _
        (Only.mapM' (fun _ => by exact ⟨trivial, fun _ => trivial⟩) _) u (fun _ => one)
        (by simp only [primOf, Hop.via_map, via_mapM, Functor.map_map]; rfl) (by rw [Mid.want, if_neg (by simp)]; rfl)
    | expects v j y =>
      exact same (look (.mark .view j i v)) (fun w => (decide (y = w), t)) _ _ ⟨trivial, fun _ => trivial⟩ u (fun _ => one) rfl (by rw [Mid.want, if_neg (by simp)]; rfl)
    | check j v x y =>
      by_cases m : j ∈ G.corrupt ∨ (j, i, v, x) ∈ t.made
      · exact same (look (.echo j i v x)) (fun w => (decide (y = w), t)) _ _ ⟨m.imp mem_fallen.1 .inr, fun _ => trivial⟩ u (fun _ => one) rfl
          (by rw [Mid.want, if_pos m]; rfl)
      have n := u (.inl (.echo j i v x)) fun w => w.elim (fun w => m (.inl (mem_fallen.2 w))) fun w => w.elim hi fun w => m (.inr w)
      rw [Mid.want, if_neg m]
      refine (lazy_new (z := .inl (.echo j i v x)) (fun w : Mac => W (decide (y = w), shown t.vault, t.vault)) n).trans_le
        (le_trans ?_ (le_trans (add_le_add (h false (shown t.vault, t.vault) T t T ⟨rfl, rfl, rfl, e, u⟩) le_rfl) (add_assoc ..).le))
      rw [← fill_true (W (false, shown t.vault, t.vault)) n]
      have price : avg (unif Mac) (fun v => if y = v then 1 else 0) ≤ (checking (G := G) (.want i (.check j v x y))).toNat * .ofReal (1 / 2 ^ 256) := by
        simp only [avg, unif, PMF.uniformOfFintype_apply, mul_ite, mul_one, mul_zero, checking, Bool.toNat_true, Nat.cast_one, one_mul]
        rw [tsum_eq_single y fun b u => if_neg (Ne.symm u), if_pos rfl]
        simp only [Fintype.card_fun, Fintype.card_fin]
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), one_div]
        norm_num
      refine le_trans ?_ (add_le_add le_rfl price)
      refine le_of_le_of_eq (avg_le_avg fun w _ => ?_) (avg_sum (unif Mac) _ _)
      by_cases q : y = w
      · rw [if_pos q]; exact (PMF.coe_le_one _ _).trans le_add_self
      · rw [if_neg q, add_zero, decide_eq_false q]
theorem tables_le (B : Caller (Svc.Ans (G := G))) (c : ℕ) (h : Law.Calls checking (B ()) c) :
    worth (open₃ G) ((thin G).run B) ≤ (tables G).chance B + c * (1 / 2 ^ 256) := by
  rw [worth_thin]
  exact counted_chance (by positivity) echo_step (l := fun b _ => b) (l' := fun b s => b && decide (false → s.Apart)) (fun _ _ _ _ _ _ => by simp)
    (unif (Keys G)) (fun _ => ()) (fun κ => ((fun _ => none), { keys := κ })) (fun κ => { vault := { keys := κ } })
    (fun _ => ⟨rfl, funext fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩) B c fun _ => h
end MoulinMajority.Adaptive.Sealed.OnBytes.Thin
